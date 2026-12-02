import Mathlib
import Theorems.KruskalTree.B
import Theorems.KruskalTree.Equiv

/-!
# Kruskal's tree theorem: proof

Euler, TuriMath/kruskal-tree-theorem#1. We prove statement B (address trees, `B.Embeds`) by the
Nash-Williams minimal-bad-sequence argument, using Mathlib's Higman lemma
(`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`) and bad-sequence tools, then
transport to statement A with the locked `equiv`.

Plan: `Embeds le` is reflexive and transitive; a tree embeds in a tree above one of its child
subtrees (`embeds_node_of_mem`); `node x cs` embeds in `node y ds` when `le x y` and `cs` embeds
into a sublist of `ds` childwise (`embeds_node_glue`). Then the minimal bad sequence argument.
-/

namespace TuriMath.KruskalTree.B

universe u
variable {X : Type u}

section basic
variable {le : X → X → Prop}

theorem isVertex_node_cons (x : X) (cs : List (LTree X)) (i : ℕ) (p : List ℕ) :
    IsVertex (.node x cs) (i :: p) ↔ ∃ c, cs[i]? = some c ∧ IsVertex c p := by
  simp only [IsVertex, labelAt]
  cases h : cs[i]? <;> simp

theorem labelAt_node_cons (x : X) (cs : List (LTree X)) (i : ℕ) (c : LTree X) (p : List ℕ)
    (h : cs[i]? = some c) : labelAt (.node x cs) (i :: p) = labelAt c p := by
  simp [labelAt, h]

theorem isVertex_nil (t : LTree X) : IsVertex t [] := by
  cases t; simp [IsVertex, labelAt]

theorem isVertex_prefix : ∀ (p : List ℕ) (t : LTree X) (q : List ℕ),
    p <+: q → IsVertex t q → IsVertex t p
  | [], t, _, _, _ => isVertex_nil t
  | i :: p, .node x cs, q, hpq, hq => by
    obtain ⟨q', rfl⟩ : ∃ q', q = i :: q' := by
      obtain ⟨r, hr⟩ := hpq
      exact ⟨p ++ r, by simp [← hr]⟩
    obtain ⟨c, hc, hv⟩ := (isVertex_node_cons ..).1 hq
    exact (isVertex_node_cons ..).2 ⟨c, hc, isVertex_prefix p c q' (List.cons_prefix_cons.1 hpq).2 hv⟩

theorem embeds_refl (hrefl : ∀ x, le x x) (t : LTree X) : Embeds le t t := by
  refine ⟨id, fun v hv => hv, fun v w _ _ h => h, fun v x hx => ⟨x, hx, hrefl x⟩,
    fun v w _ h => h, fun v a b _ _ hab => ⟨a, b, hab, List.prefix_refl _, List.prefix_refl _⟩⟩

theorem embeds_trans (htrans : ∀ x y z, le x y → le y z → le x z) {S T U : LTree X}
    (h1 : Embeds le S T) (h2 : Embeds le T U) : Embeds le S U := by
  obtain ⟨F, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨G, b1, b2, b3, b4, b5⟩ := h2
  refine ⟨G ∘ F, fun v hv => b1 _ (a1 v hv), fun v w hv hw h => a2 v w hv hw
    (b2 _ _ (a1 v hv) (a1 w hw) h), fun v x hx => ?_, fun v w hw hvw => ?_,
    fun v a b ha hb hab => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := a3 v x hx
    obtain ⟨z, hz, hyz⟩ := b3 _ y hy
    exact ⟨z, hz, htrans _ _ _ hxy hyz⟩
  · exact b4 _ _ (a1 w hw) (a4 v w hw hvw)
  · obtain ⟨c, d, hcd, hc, hd⟩ := a5 v a b ha hb hab
    have vc : IsVertex T (F v ++ [c]) := isVertex_prefix _ _ _ hc (a1 _ ha)
    have vd : IsVertex T (F v ++ [d]) := isVertex_prefix _ _ _ hd (a1 _ hb)
    obtain ⟨c', d', hcd', hc', hd'⟩ := b5 (F v) c d vc vd hcd
    exact ⟨c', d', hcd', hc'.trans (b4 _ _ (a1 _ ha) hc), hd'.trans (b4 _ _ (a1 _ hb) hd)⟩

theorem embeds_node_of_mem {ds : List (LTree X)} {s d : LTree X} (hd : d ∈ ds)
    (h : Embeds le s d) : ∀ y, Embeds le s (.node y ds) := by
  intro y
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hd
  obtain ⟨F, a1, a2, a3, a4, a5⟩ := h
  refine ⟨fun p => k :: F p, fun v hv => ?_, fun v w hv hw h => a2 v w hv hw (List.cons.inj h).2,
    fun v x hx => ?_, fun v w hw hvw => ?_, fun v a b ha hb hab => ?_⟩
  · exact (isVertex_node_cons ..).2 ⟨d, hk, a1 v hv⟩
  · obtain ⟨z, hz, hz'⟩ := a3 v x hx
    exact ⟨z, by rw [labelAt_node_cons _ _ _ d _ hk]; exact hz, hz'⟩
  · exact List.cons_prefix_cons.2 ⟨rfl, a4 v w hw hvw⟩
  · obtain ⟨c, e, hce, hc, he⟩ := a5 v a b ha hb hab
    exact ⟨c, e, hce, by simpa using hc, by simpa using he⟩


theorem sublistForall₂_idx {α β : Type*} {R : α → β → Prop} {cs : List α} {ds : List β}
    (h : List.SublistForall₂ R cs ds) :
    ∃ g : ℕ → ℕ, (∀ i c, cs[i]? = some c → ∃ d, ds[g i]? = some d ∧ R c d) ∧
      ∀ i j c c', cs[i]? = some c → cs[j]? = some c' → g i = g j → i = j := by
  induction h with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | @cons a₁ a₂ l₁ l₂ hR _ ih =>
    obtain ⟨g, hg1, hg2⟩ := ih
    refine ⟨fun i => match i with | 0 => 0 | i + 1 => g i + 1, fun i c hc => ?_, fun i j c c' hi hj hij => ?_⟩
    · cases i with
      | zero => simp at hc; subst hc; exact ⟨a₂, by simp, hR⟩
      | succ i => simpa using hg1 i c (by simpa using hc)
    · cases i <;> cases j <;> simp at hij hi hj ⊢
      exact hg2 _ _ _ _ hi hj hij
  | @cons_right a l₁ l₂ _ ih =>
    obtain ⟨g, hg1, hg2⟩ := ih
    refine ⟨fun i => g i + 1, fun i c hc => ?_, fun i j c c' hi hj hij => ?_⟩
    · simpa using hg1 i c hc
    · exact hg2 _ _ _ _ hi hj (by simpa using hij)

theorem embeds_node_glue {x y : X}
    {cs ds : List (LTree X)} (hxy : le x y) (h : List.SublistForall₂ (Embeds le) cs ds) :
    Embeds le (.node x cs) (.node y ds) := by
  obtain ⟨g, hg1, hg2⟩ := sublistForall₂_idx h
  -- choose the child embeddings
  have : ∀ i : ℕ, ∃ F : List ℕ → List ℕ, ∀ c, cs[i]? = some c → ∀ d, ds[g i]? = some d →
      Embeds le c d → (∀ v, IsVertex c v → IsVertex d (F v)) ∧
        (∀ v w, IsVertex c v → IsVertex c w → F v = F w → v = w) ∧
        (∀ v x, labelAt c v = some x → ∃ y, labelAt d (F v) = some y ∧ le x y) ∧
        (∀ v w, IsVertex c w → v <+: w → F v <+: F w) ∧
        (∀ v a b, IsVertex c (v ++ [a]) → IsVertex c (v ++ [b]) → a ≠ b →
          ∃ c' d', c' ≠ d' ∧ F v ++ [c'] <+: F (v ++ [a]) ∧ F v ++ [d'] <+: F (v ++ [b])) := by
    intro i
    by_cases hex : ∃ c d, cs[i]? = some c ∧ ds[g i]? = some d ∧ Embeds le c d
    · obtain ⟨c, d, hc, hd, F, hF⟩ := hex
      refine ⟨F, fun c' hc' d' hd' _ => ?_⟩
      rw [hc] at hc'; rw [hd] at hd'
      cases hc'; cases hd'
      exact hF
    · exact ⟨id, fun c hc d hd e => absurd ⟨c, d, hc, hd, e⟩ hex⟩
  choose Fi hFi using this
  let F : List ℕ → List ℕ := fun p => match p with | [] => [] | i :: p => g i :: Fi i p
  have hFnil : F [] = [] := rfl
  have hFcons : ∀ i p, F (i :: p) = g i :: Fi i p := fun _ _ => rfl
  -- data for a child vertex
  have child : ∀ i p, IsVertex (.node x cs) (i :: p) → ∃ c d, cs[i]? = some c ∧ ds[g i]? = some d ∧
      IsVertex c p ∧ Embeds le c d := by
    intro i p hv
    obtain ⟨c, hc, hp⟩ := (isVertex_node_cons ..).1 hv
    obtain ⟨d, hd, hcd⟩ := hg1 i c hc
    exact ⟨c, d, hc, hd, hp, hcd⟩
  refine ⟨F, fun v hv => ?_, fun v w hv hw h => ?_, fun v z hz => ?_, fun v w hw hvw => ?_,
    fun v a b ha hb hab => ?_⟩
  · cases v with
    | nil => exact isVertex_nil _
    | cons i p =>
      obtain ⟨c, d, hc, hd, hp, hcd⟩ := child i p hv
      exact (isVertex_node_cons ..).2 ⟨d, hd, (hFi i c hc d hd hcd).1 p hp⟩
  · cases v with
    | nil =>
      cases w with
      | nil => rfl
      | cons j q => simp [hFnil, hFcons] at h
    | cons i p =>
      cases w with
      | nil => simp [hFnil, hFcons] at h
      | cons j q =>
        obtain ⟨c, d, hc, hd, hp, hcd⟩ := child i p hv
        obtain ⟨c', d', hc', hd', hq, hcd'⟩ := child j q hw
        simp only [hFcons, List.cons.injEq] at h
        obtain rfl := hg2 i j c c' hc hc' h.1
        have h2 := h.2
        have hFc := hFi i c hc d hd hcd
        rw [hc] at hc'; cases hc'
        rw [hd] at hd'; cases hd'
        rw [hFc.2.1 p q hp hq h.2]
  · cases v with
    | nil =>
      simp only [labelAt] at hz
      cases hz
      exact ⟨y, by simp [hFnil, labelAt], hxy⟩
    | cons i p =>
      obtain ⟨c, hc, hp⟩ := (isVertex_node_cons ..).1 (show IsVertex (.node x cs) (i :: p) by simp [IsVertex, hz])
      obtain ⟨d, hd, hcd⟩ := hg1 i c hc
      rw [labelAt_node_cons _ _ _ c _ hc] at hz
      obtain ⟨z', hz', hle⟩ := (hFi i c hc d hd hcd).2.2.1 p z hz
      exact ⟨z', by rw [hFcons, labelAt_node_cons _ _ _ d _ hd]; exact hz', hle⟩
  · cases w with
    | nil =>
      rw [List.prefix_nil.1 hvw]
    | cons j q =>
      rcases List.prefix_cons_iff.1 hvw with rfl | ⟨l, rfl, hl⟩
      · simp [hFnil]
      · obtain ⟨c, d, hc, hd, hq, hcd⟩ := child j q hw
        rw [hFcons, hFcons]
        exact List.cons_prefix_cons.2 ⟨rfl, (hFi j c hc d hd hcd).2.2.2.1 l q hq hl⟩
  · cases v with
    | nil =>
      simp only [List.nil_append] at ha hb
      obtain ⟨c, d, hc, hd, -, hcd⟩ := child a [] ha
      obtain ⟨c', d', hc', hd', -, hcd'⟩ := child b [] hb
      refine ⟨g a, g b, fun e => hab (hg2 a b c c' hc hc' e), ?_, ?_⟩ <;> simp [hFcons, hFnil]
    | cons i p =>
      simp only [List.cons_append] at ha hb
      obtain ⟨c, d, hc, hd, hp, hcd⟩ := child i _ ha
      obtain ⟨c', d', hc', hd', hq, hcd'⟩ := child i _ hb
      rw [hc] at hc'; cases hc'
      rw [hd] at hd'; cases hd'
      obtain ⟨e, f, hef, he, hf⟩ := (hFi i c hc d hd hcd).2.2.2.2 p a b hp hq hab
      refine ⟨e, f, hef, ?_, ?_⟩
      · simpa [hFcons] using he
      · simpa [hFcons] using hf

end basic

/-- The root label. -/
def rootLabel : LTree X → X
  | .node x _ => x

/-- The list of child subtrees. -/
def kids : LTree X → List (LTree X)
  | .node _ cs => cs

theorem node_rootLabel_kids (t : LTree X) : t = .node (rootLabel t) (kids t) := by cases t; rfl

theorem sizeOf_lt_of_mem_kids {c t : LTree X} (h : c ∈ kids t) : sizeOf c < sizeOf t := by
  cases t with
  | node x cs =>
    have := List.sizeOf_lt_of_mem h
    simp only [kids] at this
    simp; omega

open Set.PartiallyWellOrderedOn in
/-- **Kruskal's tree theorem**, statement B. -/
theorem statement : Statement.{u} := by
  intro X le hrefl htrans hwqo T
  by_contra hcon
  push Not at hcon
  have : IsPreorder X le := { refl := hrefl, trans := htrans }
  have : IsPreorder (LTree X) (Embeds le) :=
    { refl := embeds_refl hrefl, trans := fun _ _ _ => embeds_trans htrans }
  obtain ⟨t, ht, hmin⟩ := exists_min_bad_of_exists_bad (Embeds le) (fun t => sizeOf t) Set.univ
    ⟨T, fun _ => trivial, fun i j hij => hcon i j hij⟩
  -- subtrees of the sequence are well-quasi-ordered
  have hS : {s : LTree X | ∃ n, s ∈ kids (t n)}.PartiallyWellOrderedOn (Embeds le) := by
    rw [iff_forall_not_isBadSeq]
    rintro g ⟨hgS, hgbad⟩
    choose m hm using hgS
    obtain ⟨K0, hK0⟩ : ∃ K0, ∀ k, m K0 ≤ m k := ⟨Function.argmin m, fun k => Function.argmin_le m k⟩
    set n := m K0 with hn
    let g' : ℕ → LTree X := fun k => if k < n then t k else g (K0 + (k - n))
    have hlt : sizeOf (g' n) < sizeOf (t n) := by
      simp only [g', lt_irrefl, ite_false, Nat.sub_self, add_zero]
      exact sizeOf_lt_of_mem_kids (hm K0)
    refine hmin n g' (fun k hk => by simp [g', hk]) hlt ⟨fun _ => trivial, fun a b hab hr => ?_⟩
    by_cases hb : b < n
    · exact ht.2 a b hab (by simpa [g', hb, hab.trans hb] using hr)
    · by_cases ha : a < n
      · simp only [g', ha, hb, ite_true, ite_false] at hr
        have h1 : Embeds le (g (K0 + (b - n))) (t (m (K0 + (b - n)))) := by
          have := embeds_node_of_mem (le := le) (hm (K0 + (b - n))) (embeds_refl hrefl _)
            (rootLabel (t (m (K0 + (b - n)))))
          rwa [← node_rootLabel_kids] at this
        exact ht.2 a _ (lt_of_lt_of_le ha (hK0 _)) (embeds_trans htrans hr h1)
      · simp only [g', ha, hb, ite_false] at hr
        exact hgbad _ _ (by omega) hr
  have hL := partiallyWellOrderedOn_sublistForall₂ (Embeds le) hS
  obtain ⟨φ, hφ⟩ := (show WellQuasiOrdered le from hwqo).exists_monotone_subseq (fun n => rootLabel (t n))
  obtain ⟨a, b, hab, hr⟩ := (Set.partiallyWellOrderedOn_iff_exists_lt.1 hL) (fun n => kids (t (φ n)))
    (fun n x hx => ⟨φ n, hx⟩)
  have := embeds_node_glue (hφ a b hab.le) hr
  rw [← node_rootLabel_kids, ← node_rootLabel_kids] at this
  exact ht.2 _ _ (φ.lt_iff_lt.2 hab) this

end TuriMath.KruskalTree.B

namespace TuriMath.KruskalTree

universe u

/-- **Kruskal's tree theorem** (statement A, labeled trees as finite graph trees). -/
theorem main : A.Statement.{u} := equiv.2 B.statement

end TuriMath.KruskalTree
