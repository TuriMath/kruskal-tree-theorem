import Theorems.KruskalTree.A
import Theorems.KruskalTree.B

/-!
# Kruskal's tree theorem: statements A and B are equivalent

Euler, TuriMath/kruskal-tree-theorem#1.  Statement A is about finite graph trees (`SimpleGraph.IsTree`)
with a root, B about address-based trees `LTree`.  The two are linked by `Rep T L`: a map `e` from the
vertices of `T` to the addresses of the vertices of `L` that is injective, onto the vertices, respects
labels and sends descendants to prefixes and children to one-step extensions.

* `rep_embed`: if `T₁ ~ L₁` and `T₂ ~ L₂` then `InfEmbeddable T₁ T₂ ↔ Embeds L₁ L₂`
  (translating the map `F` through `e₁`, `e₂`, clause by clause).
* `rep_ofLTree`: every `L` has a graph tree `T` with `Rep T L`
  (vertices: addresses of `L`; `p` joined to `p ++ [a]`; the graph is a tree because every edge is a bridge).
* `exists_rep`: every graph tree `T` has an `L` with `Rep T L`
  (address of `w` = child indices along the unique root path, children numbered by an arbitrary bijection
  onto `0..k-1`; then `exists_ltree` builds `L` from the address labelling).

The final theorem `TuriMath.KruskalTree.equiv` transports a counterexample sequence across `Rep`; it never
proves `A.Statement` or `B.Statement` on its own.
-/

universe u
namespace TuriMath.KruskalTree.EquivProof
open TuriMath.KruskalTree

variable {X : Type u}

theorem isVertex_prefix (L : B.LTree X) (q : List ℕ) :
    ∀ (p : List ℕ), B.IsVertex L q → p <+: q → B.IsVertex L p := by
  induction q generalizing L with
  | nil => intro p h hp; rw [List.prefix_nil.1 hp]; exact h
  | cons i q ih =>
    intro p h hp
    rcases p with _ | ⟨j, p⟩
    · cases L; simp [B.IsVertex, B.labelAt]
    · cases L with
      | node x cs =>
        rcases List.prefix_cons_iff.1 hp with h0 | ⟨t, ht, hp'⟩
        · exact absurd h0 (by simp)
        obtain ⟨hji, rfl⟩ := List.cons.inj ht
        have key : ∀ (k : ℕ) (r : List ℕ), B.IsVertex (.node x cs) (k :: r) ↔ ∃ c, cs[k]? = some c ∧ B.IsVertex c r := by
          intro k r
          simp only [B.IsVertex, B.labelAt]
          cases hc : cs[k]? <;> simp
        obtain ⟨c, hc, hv⟩ := (key _ _).1 h
        exact (key _ _).2 ⟨c, (by rw [hji]; exact hc), ih c p hv hp'⟩

/-- `e` names the vertices of the graph tree `T` by the addresses of the vertices of `L`. -/
def Rep (T : A.RootedTree X) (L : B.LTree X) : Prop :=
  ∃ e : T.V → List ℕ, Function.Injective e ∧
    (∀ v, B.labelAt L (e v) = some (T.label v)) ∧
    (∀ p, B.IsVertex L p → ∃ v, e v = p) ∧
    (∀ v w, T.IsDescendant v w ↔ e v <+: e w) ∧
    (∀ v w, T.IsChild v w ↔ ∃ a, e w = e v ++ [a])

theorem rep_embed [Preorder X] {T₁ T₂ : A.RootedTree X} {L₁ L₂ : B.LTree X}
    (h₁ : Rep T₁ L₁) (h₂ : Rep T₂ L₂) :
    A.InfEmbeddable T₁ T₂ ↔ B.Embeds (· ≤ ·) L₁ L₂ := by
  obtain ⟨e₁, i₁, l₁, s₁, d₁, c₁⟩ := h₁
  obtain ⟨e₂, i₂, l₂, s₂, d₂, c₂⟩ := h₂
  have v₁ : ∀ v, B.IsVertex L₁ (e₁ v) := fun v => by simp [B.IsVertex, l₁]
  have v₂ : ∀ v, B.IsVertex L₂ (e₂ v) := fun v => by simp [B.IsVertex, l₂]
  constructor
  · rintro ⟨F, hinj, hlab, hdesc, hchild⟩
    classical
    let F' : List ℕ → List ℕ := Function.extend e₁ (fun v => e₂ (F v)) (fun _ => [])
    have hF' : ∀ v, F' (e₁ v) = e₂ (F v) := fun v => i₁.extend_apply _ _ v
    refine ⟨F', ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨v, rfl⟩ := s₁ p hp
      rw [hF']; exact v₂ _
    · intro p q hp hq h
      obtain ⟨v, rfl⟩ := s₁ p hp
      obtain ⟨w, rfl⟩ := s₁ q hq
      rw [hF', hF'] at h
      rw [hinj (i₂ h)]
    · intro p x hx
      obtain ⟨v, rfl⟩ := s₁ p (by simp [B.IsVertex, hx])
      rw [l₁] at hx
      obtain rfl := Option.some.inj hx
      exact ⟨_, by rw [hF', l₂], hlab v⟩
    · intro p q hq hpq
      obtain ⟨w, rfl⟩ := s₁ q hq
      obtain ⟨v, rfl⟩ := s₁ p (isVertex_prefix L₁ _ _ hq hpq)
      rw [hF', hF']
      exact (d₂ _ _).1 (hdesc _ _ ((d₁ _ _).2 hpq))
    · intro p a b ha hb hab
      obtain ⟨w₁, hw₁⟩ := s₁ _ ha
      obtain ⟨w₂, hw₂⟩ := s₁ _ hb
      obtain ⟨v, rfl⟩ := s₁ p (isVertex_prefix L₁ _ _ ha (List.prefix_append _ _))
      have hc1 : A.RootedTree.IsChild T₁ v w₁ := (c₁ _ _).2 ⟨a, hw₁⟩
      have hc2 : A.RootedTree.IsChild T₁ v w₂ := (c₁ _ _).2 ⟨b, hw₂⟩
      have hne : w₁ ≠ w₂ := by
        rintro rfl
        rw [hw₁] at hw₂
        exact hab (List.append_cancel_left hw₂ |> List.singleton_inj.1)
      obtain ⟨u₁, u₂, hu₁, hu₂, hu, hd₁', hd₂'⟩ := hchild v w₁ w₂ hc1 hc2 hne
      obtain ⟨c, hc⟩ := (c₂ _ _).1 hu₁
      obtain ⟨d, hd⟩ := (c₂ _ _).1 hu₂
      refine ⟨c, d, ?_, ?_, ?_⟩
      · rintro rfl
        exact hu (i₂ (hc.trans hd.symm))
      · rw [hF', ← hc, ← hw₁, hF']; exact (d₂ _ _).1 hd₁'
      · rw [hF', ← hd, ← hw₂, hF']; exact (d₂ _ _).1 hd₂'
  · rintro ⟨F', hV, hI, hL, hD, hC⟩
    have hex : ∀ v, ∃ u, e₂ u = F' (e₁ v) := fun v => s₂ _ (hV _ (v₁ v))
    choose F hF using hex
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro v w h
      have := hF v; rw [h, hF w] at this
      exact i₁ (hI _ _ (v₁ v) (v₁ w) this.symm)
    · intro v
      obtain ⟨y, hy, hle⟩ := hL _ _ (l₁ v)
      rw [← hF, l₂] at hy
      have := Option.some.inj hy; subst this; exact hle
    · intro v w h
      have := (d₁ _ _).1 h
      exact (d₂ _ _).2 (by rw [hF, hF]; exact hD _ _ (v₁ w) this)
    · intro v w₁ w₂ h₁ h₂ hne
      obtain ⟨a, ha⟩ := (c₁ _ _).1 h₁
      obtain ⟨b, hb⟩ := (c₁ _ _).1 h₂
      have hab : a ≠ b := by
        rintro rfl
        exact hne (i₁ (ha.trans hb.symm))
      have va : B.IsVertex L₁ (e₁ v ++ [a]) := ha ▸ v₁ w₁
      have vb : B.IsVertex L₁ (e₁ v ++ [b]) := hb ▸ v₁ w₂
      obtain ⟨c, d, hcd, hc, hd⟩ := hC _ a b va vb hab
      rw [← ha, ← hF w₁, ← hF v] at hc
      rw [← hb, ← hF w₂, ← hF v] at hd
      obtain ⟨u₁, hu₁⟩ := s₂ _ (isVertex_prefix L₂ _ _ (v₂ _) hc)
      obtain ⟨u₂, hu₂⟩ := s₂ _ (isVertex_prefix L₂ _ _ (v₂ _) hd)
      refine ⟨u₁, u₂, (c₂ _ _).2 ⟨c, hu₁⟩, (c₂ _ _).2 ⟨d, hu₂⟩, ?_, ?_, ?_⟩
      · rintro rfl
        exact hcd (List.singleton_inj.1 (List.append_cancel_left (hu₁.symm.trans hu₂)))
      · exact (d₂ _ _).2 (hu₁ ▸ hc)
      · exact (d₂ _ _).2 (hu₂ ▸ hd)


theorem vertex_bound (L : B.LTree X) :
    ∃ N, ∀ p, B.IsVertex L p → p.length ≤ N ∧ ∀ a ∈ p, a ≤ N := by
  induction L using B.LTree.rec (motive_2 := fun cs => ∃ N, cs.length ≤ N ∧ ∀ (i : ℕ) (c : B.LTree X), cs[i]? = some c →
    ∀ p, B.IsVertex c p → p.length ≤ N ∧ ∀ a ∈ p, a ≤ N) with
  | node x cs ih =>
    obtain ⟨N, hN, hc⟩ := ih
    refine ⟨N + 1, ?_⟩
    intro p hp
    rcases p with _ | ⟨i, p⟩
    · simp
    · have : ∃ c, cs[i]? = some c ∧ B.IsVertex c p := by
        simp only [B.IsVertex, B.labelAt] at hp
        cases hc' : cs[i]? <;> simp_all [B.IsVertex]
      obtain ⟨c, hc1, hc2⟩ := this
      have hi : i < cs.length := (List.getElem?_eq_some_iff.1 hc1).1
      obtain ⟨h1, h2⟩ := hc i c hc1 p hc2
      refine ⟨by simp; omega, ?_⟩
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · omega
      · have := h2 a ha; omega
  | nil => exact ⟨0, le_rfl, fun i c h => by simp at h⟩
  | cons t ts iht ihts =>
    obtain ⟨N₁, h₁⟩ := iht
    obtain ⟨N₂, hl, h₂⟩ := ihts
    refine ⟨max N₁ N₂ + 1, ?_, ?_⟩
    · simp; omega
    · intro i c hi
      rcases i with _ | i
      · simp at hi; subst hi
        intro p hp
        have := h₁ p hp
        exact ⟨by omega, fun a ha => by have := this.2 a ha; omega⟩
      · simp at hi
        intro p hp
        have := h₂ i c hi p hp
        exact ⟨by omega, fun a ha => by have := this.2 a ha; omega⟩

theorem vertex_finite (L : B.LTree X) : {p | B.IsVertex L p}.Finite := by
  obtain ⟨N, hN⟩ := vertex_bound L
  have : {p : List ℕ | p.length ≤ N ∧ ∀ a ∈ p, a ≤ N}.Finite := by
    have h := (List.finite_length_le (Fin (N+1)) N)
    refine (h.image (List.map Fin.val)).subset ?_
    intro p ⟨h1, h2⟩
    refine ⟨p.attach.map (fun a => ⟨a.1, Nat.lt_succ_of_le (h2 a.1 a.2)⟩), ?_, ?_⟩
    · simpa using h1
    · simp [List.map_map, Function.comp_def]
  exact this.subset fun p hp => hN p hp


theorem isVertex_nil (L : B.LTree X) : B.IsVertex L [] := by
  cases L; simp [B.IsVertex, B.labelAt]

section FromL

/-- The vertices of `L`, as a subtype of addresses. -/
abbrev VV (L : B.LTree X) := {p : List ℕ // B.IsVertex L p}

/-- The tree graph on the addresses: `p` is joined to `p ++ [a]`. -/
def addrGraph (L : B.LTree X) : SimpleGraph (VV L) :=
  SimpleGraph.fromRel (fun p q => ∃ a, q.1 = p.1 ++ [a])

variable (L : B.LTree X)

theorem addrGraph_adj {p q : VV L} :
    (addrGraph L).Adj p q ↔ p ≠ q ∧ ((∃ a, q.1 = p.1 ++ [a]) ∨ ∃ a, p.1 = q.1 ++ [a]) :=
  SimpleGraph.fromRel_adj _ _ _

theorem addrGraph_adj_of {p q : VV L} {a : ℕ} (h : q.1 = p.1 ++ [a]) : (addrGraph L).Adj p q := by
  rw [addrGraph_adj]
  refine ⟨?_, Or.inl ⟨a, h⟩⟩
  rintro rfl
  have := congrArg List.length h
  simp at this

/-- The root of the address tree. -/
def addrRoot : VV L := ⟨[], isVertex_nil L⟩

theorem addrGraph_reach (p : List ℕ) (hp : B.IsVertex L p) :
    (addrGraph L).Reachable (addrRoot L) ⟨p, hp⟩ := by
  induction p using List.reverseRecOn with
  | nil => exact SimpleGraph.Reachable.refl _
  | append_singleton p a ih =>
    have hp' : B.IsVertex L p := isVertex_prefix L _ _ hp (List.prefix_append _ _)
    exact (ih hp').trans (addrGraph_adj_of L (p := ⟨p, hp'⟩) (q := ⟨p ++ [a], hp⟩) rfl).reachable

theorem addrGraph_connected : (addrGraph L).Connected := by
  have : Nonempty (VV L) := ⟨addrRoot L⟩
  refine ⟨fun u v => ?_⟩
  exact (addrGraph_reach L _ u.2).symm.trans (addrGraph_reach L _ v.2)

theorem addrGraph_bridge (u v : VV L) (a : ℕ) (ha : v.1 = u.1 ++ [a]) :
    (addrGraph L).IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff]
  intro hr
  have h1 := hr.symm
  rw [SimpleGraph.reachable_iff_reflTransGen] at h1
  have inv : ∀ r, Relation.ReflTransGen ((addrGraph L).deleteEdges {s(u, v)}).Adj v r → v.1 <+: r.1 := by
    intro r hr
    induction hr with
    | refl => exact List.prefix_refl _
    | @tail b c _ hadj ih =>
      rw [SimpleGraph.deleteEdges_adj, addrGraph_adj] at hadj
      obtain ⟨⟨hne, hrel⟩, hnot⟩ := hadj
      rcases hrel with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ih.trans (hx ▸ List.prefix_append _ _)
      · rw [hx] at ih
        rcases List.prefix_concat_iff.1 ih with h | h
        · exfalso
          have hbv : v = b := Subtype.ext (by rw [h, hx])
          have : c = u := by
            apply Subtype.ext
            have : c.1 ++ [x] = u.1 ++ [a] := by rw [← h, ha]
            exact (List.append_inj' this rfl).1
          subst hbv; subst this
          exact hnot (by simp [Sym2.eq_swap])
        · exact h
  have := inv u h1
  rw [ha] at this
  have := this.length_le
  simp at this

theorem addrGraph_acyclic : (addrGraph L).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rcases ((addrGraph_adj L).1 huv).2 with ⟨a, h⟩ | ⟨a, h⟩
  · exact addrGraph_bridge L u v a h
  · rw [Sym2.eq_swap]; exact addrGraph_bridge L v u a h

theorem addrGraph_tree : (addrGraph L).IsTree := ⟨addrGraph_connected L, addrGraph_acyclic L⟩

theorem walk_prefix {u w : VV L} (W : (addrGraph L).Walk u w) (q : List ℕ) (hq : q <+: w.1)
    (hn : ∀ r ∈ W.support, r.1 ≠ q) : q <+: u.1 := by
  induction W with
  | nil => exact hq
  | @cons u v w h W ih =>
    have h1 : q <+: v.1 := ih hq (fun r hr => hn r (by simp [hr]))
    have h2 : u.1 ≠ q := hn u (by simp)
    have h3 : v.1 ≠ q := hn v (by simp)
    rcases ((addrGraph_adj L).1 h).2 with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [ha] at h1 h3
      rcases List.prefix_concat_iff.1 h1 with h4 | h4
      · exact absurd h4.symm h3
      · exact h4
    · exact h1.trans (ha ▸ List.prefix_append _ _)

theorem addrGraph_path (p : List ℕ) (hp : B.IsVertex L p) :
    ∃ W : (addrGraph L).Walk (addrRoot L) ⟨p, hp⟩, W.IsPath ∧ ∀ r ∈ W.support, r.1 <+: p := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp [addrRoot]⟩
  | append_singleton p a ih =>
    have hp' : B.IsVertex L p := isVertex_prefix L _ _ hp (List.prefix_append _ _)
    obtain ⟨W, hW, hs⟩ := ih hp'
    have hadj : (addrGraph L).Adj (⟨p, hp'⟩ : VV L) ⟨p ++ [a], hp⟩ := addrGraph_adj_of L rfl
    have hnot : (⟨p ++ [a], hp⟩ : VV L) ∉ W.support := by
      intro hm
      have := (hs _ hm).length_le
      simp at this
    refine ⟨W.concat hadj, hW.concat hnot hadj, ?_⟩
    intro r hr
    rw [SimpleGraph.Walk.support_concat, List.mem_append] at hr
    rcases hr with hr | hr
    · exact (hs r hr).trans (List.prefix_append _ _)
    · simp at hr; rw [hr]

/-- The graph-tree for the address tree of `L`. -/
noncomputable def ofLTree (L : B.LTree X) : A.RootedTree X where
  V := VV L
  fintype := @Fintype.ofFinite _ (vertex_finite L).to_subtype
  G := addrGraph L
  isTree := addrGraph_tree L
  root := addrRoot L
  label := fun p => (B.labelAt L p.1).get p.2

theorem ofLTree_desc {v w : VV L} : (ofLTree L).IsDescendant v w ↔ v.1 <+: w.1 := by
  constructor
  · intro h
    obtain ⟨W, hW, hs⟩ := addrGraph_path L w.1 w.2
    exact hs v (h W hW)
  · intro h W hW
    by_contra hv
    have := walk_prefix L W v.1 h (fun r hr heq => hv (by rw [Subtype.ext heq] at hr; exact hr))
    have h0 : v.1 = [] := List.prefix_nil.1 this
    exact hv (by
      have : v = addrRoot L := Subtype.ext h0
      rw [this]; exact W.start_mem_support)

theorem ofLTree_child {v w : VV L} : (ofLTree L).IsChild v w ↔ ∃ a, w.1 = v.1 ++ [a] := by
  constructor
  · rintro ⟨hd, hadj⟩
    have hd' := (ofLTree_desc L).1 hd
    rcases ((addrGraph_adj L).1 hadj).2 with h | ⟨a, ha⟩
    · exact h
    · exfalso
      have := hd'.length_le
      rw [ha] at this
      simp at this
  · rintro ⟨a, ha⟩
    exact ⟨(ofLTree_desc L).2 (ha ▸ List.prefix_append _ _), addrGraph_adj_of L ha⟩

theorem rep_ofLTree (L : B.LTree X) : Rep (ofLTree L) L := by
  refine ⟨fun v => v.1, Subtype.val_injective, ?_, fun p hp => ⟨⟨p, hp⟩, rfl⟩,
    fun v w => ofLTree_desc L, fun v w => ofLTree_child L⟩
  intro v
  have := v.2
  simp only [B.IsVertex, Option.isSome_iff_exists] at this
  obtain ⟨x, hx⟩ := this
  show B.labelAt L v.1 = some ((B.labelAt L v.1).get v.2)
  simp [hx]

end FromL


/-- Hypotheses for building a tree from a partial labelling of addresses. -/
structure AddrData (lab : List ℕ → Option X) : Prop where
  root : lab [] ≠ none
  prefix_closed : ∀ p q, p <+: q → lab q ≠ none → lab p ≠ none
  sibling : ∀ p a, lab (p ++ [a + 1]) ≠ none → lab (p ++ [a]) ≠ none
  finite : {p | lab p ≠ none}.Finite

theorem AddrData.shift {lab : List ℕ → Option X} (h : AddrData lab) (a : ℕ) (ha : lab [a] ≠ none) :
    AddrData (fun p => lab (a :: p)) where
  root := ha
  prefix_closed _ _ hpq hq := h.prefix_closed _ _ (List.cons_prefix_cons.2 ⟨rfl, hpq⟩) hq
  sibling p b hb := h.sibling (a :: p) b hb
  finite := h.finite.preimage (f := fun p => a :: p) (fun _ _ _ _ hxy => List.cons.inj hxy |>.2)

theorem AddrData.down {lab : List ℕ → Option X} (h : AddrData lab) :
    ∀ a b, a ≤ b → lab [b] ≠ none → lab [a] ≠ none := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact id
  | succ b hab ih => intro hb; exact ih (h.sibling [] b hb)

theorem exists_k {lab : List ℕ → Option X} (h : AddrData lab) : ∃ k, lab [k] = none := by
  by_contra hcon
  push Not at hcon
  have : Set.Infinite {p | lab p ≠ none} := by
    have hinj : Function.Injective (fun a : ℕ => [a]) := fun a b hab => List.singleton_inj.1 hab
    exact Set.infinite_of_injective_forall_mem hinj (fun a => hcon a)
  exact this h.finite

theorem build_tree : ∀ (N : ℕ) (lab : List ℕ → Option X), AddrData lab →
    (∀ p, lab p ≠ none → p.length ≤ N) → ∃ L : B.LTree X, ∀ p, B.labelAt L p = lab p := by
  intro N
  induction N with
  | zero =>
    intro lab h hN
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h.root
    refine ⟨.node x [], fun p => ?_⟩
    rcases p with _ | ⟨i, p⟩
    · simp [B.labelAt, hx]
    · have : lab (i :: p) = none := by
        by_contra hne
        have := hN _ hne
        simp at this
      simp [B.labelAt, this]
  | succ N ih =>
    intro lab h hN
    classical
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h.root
    have hk := exists_k h
    let k := Nat.find hk
    have hk1 : lab [k] = none := Nat.find_spec hk
    have hk2 : ∀ a, a < k → lab [a] ≠ none := fun a ha hne => Nat.find_min hk ha (by simpa using hne)
    have hk3 : ∀ a, k ≤ a → lab [a] = none := by
      intro a ha
      by_contra hne
      exact (h.down k a ha hne) hk1
    have hc : ∀ a, ∃ L : B.LTree X, lab [a] ≠ none → ∀ p, B.labelAt L p = lab (a :: p) := by
      intro a
      by_cases ha : lab [a] ≠ none
      · obtain ⟨L, hL⟩ := ih (fun p => lab (a :: p)) (h.shift a ha)
          (fun p hp => by have := hN _ hp; simpa using this)
        exact ⟨L, fun _ => hL⟩
      · exact ⟨.node x [], fun h' => absurd h' ha⟩
    choose f hf using hc
    refine ⟨.node x ((List.range k).map f), fun p => ?_⟩
    rcases p with _ | ⟨i, p⟩
    · simp [B.labelAt, hx]
    · by_cases hik : i < k
      · simp [B.labelAt, hik, hf i (hk2 i hik) p]
      · have : lab (i :: p) = none := by
          by_contra hne
          have := h.prefix_closed [i] (i :: p) (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩) hne
          exact this (hk3 i (not_lt.1 hik))
        simp [B.labelAt, hik, this]

theorem exists_ltree (lab : List ℕ → Option X) (h : AddrData lab) :
    ∃ L : B.LTree X, ∀ p, B.labelAt L p = lab p := by
  obtain ⟨N, hN⟩ := (h.finite.image List.length).bddAbove
  exact build_tree N lab h (fun p hp => hN ⟨p, hp, rfl⟩)


section TreeSide
open Classical

variable (T : A.RootedTree X)

noncomputable instance : Fintype T.V := T.fintype

/-- The chosen path from the root to `w` (unique in a tree). -/
noncomputable def pth (w : T.V) : T.G.Walk T.root w :=
  (T.isTree.existsUnique_path T.root w).exists.choose

theorem pth_isPath (w : T.V) : (pth T w).IsPath :=
  (T.isTree.existsUnique_path T.root w).exists.choose_spec

theorem pth_unique {w : T.V} (q : T.G.Walk T.root w) (hq : q.IsPath) : q = pth T w :=
  (T.isTree.existsUnique_path T.root w).unique hq (pth_isPath T w)

theorem desc_iff {v w : T.V} : T.IsDescendant v w ↔ v ∈ (pth T w).support :=
  ⟨fun h => h _ (pth_isPath T w), fun h q hq => by rw [pth_unique T q hq]; exact h⟩

theorem pth_root : pth T T.root = SimpleGraph.Walk.nil :=
  (pth_unique T SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm

/-- The parent of `w` (the root is its own parent). -/
noncomputable def par (w : T.V) : T.V := (pth T w).penultimate

theorem isChild_iff {v w : T.V} : T.IsChild v w ↔ w ≠ T.root ∧ v = par T w := by
  constructor
  · rintro ⟨hd, hadj⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [desc_iff, pth_root] at hd
      simp at hd
      subst hd
      exact hadj.ne rfl
    · exact T.isTree.isAcyclic.eq_penultimate_of_adj_end (pth_isPath T w) hadj.symm ((desc_iff T).1 hd)
  · rintro ⟨hw, rfl⟩
    have hnil : ¬ (pth T w).Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hw)
    refine ⟨(desc_iff T).2 ?_, SimpleGraph.Walk.adj_penultimate hnil⟩
    exact List.dropLast_subset _ (SimpleGraph.Walk.penultimate_mem_dropLast_support hnil)

theorem pth_child {v w : T.V} (h : T.IsChild v w) :
    pth T w = (pth T v).concat h.2 := by
  symm
  have := T.isTree.isAcyclic.path_concat (pth_isPath T v) (pth_isPath T w) h.2 ((desc_iff T).1 h.1)
  exact this.symm


/-- Index of `c` among the children of `p` (arbitrary bijection onto `0..k-1`). -/
noncomputable def ciAt (p c : T.V) : ℕ :=
  if h : T.IsChild p c then (Finite.equivFin {d // T.IsChild p d} ⟨c, h⟩).val else 0

theorem ciAt_lt {p c : T.V} (h : T.IsChild p c) : ciAt T p c < Nat.card {d // T.IsChild p d} := by
  simp only [ciAt, h, dite_true]
  exact (Finite.equivFin {d // T.IsChild p d} ⟨c, h⟩).2

theorem ciAt_inj {p c d : T.V} (hc : T.IsChild p c) (hd : T.IsChild p d)
    (h : ciAt T p c = ciAt T p d) : c = d := by
  simp only [ciAt, hc, hd, dite_true] at h
  have := (Finite.equivFin {d // T.IsChild p d}).injective (Fin.ext h)
  exact congrArg Subtype.val this

theorem ciAt_surj {p : T.V} {a : ℕ} (ha : a < Nat.card {d // T.IsChild p d}) :
    ∃ c, T.IsChild p c ∧ ciAt T p c = a := by
  refine ⟨((Finite.equivFin {d // T.IsChild p d}).symm ⟨a, ha⟩).1,
    ((Finite.equivFin {d // T.IsChild p d}).symm ⟨a, ha⟩).2, ?_⟩
  simp [ciAt, ((Finite.equivFin {d // T.IsChild p d}).symm ⟨a, ha⟩).2]

/-- The child index of `w` among its siblings. -/
noncomputable def ci (w : T.V) : ℕ := ciAt T (par T w) w

/-- The address of `w`: the child indices along the path from the root. -/
noncomputable def addr (w : T.V) : List ℕ := (pth T w).support.tail.map (ci T)

theorem addr_root : addr T T.root = [] := by simp [addr, pth_root]

theorem addr_child {v w : T.V} (h : T.IsChild v w) : addr T w = addr T v ++ [ci T w] := by
  unfold addr
  rw [pth_child T h, SimpleGraph.Walk.support_concat,
    List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
  simp

theorem addr_nonroot {w : T.V} (hw : w ≠ T.root) : addr T w = addr T (par T w) ++ [ci T w] :=
  addr_child T ((isChild_iff T).2 ⟨hw, rfl⟩)


theorem eq_root_of_addr_nil {w : T.V} (h : addr T w = []) : w = T.root := by
  by_contra hw
  rw [addr_nonroot T hw] at h
  simp at h

theorem len_par {w : T.V} (hw : w ≠ T.root) : (addr T (par T w)).length + 1 = (addr T w).length := by
  rw [addr_nonroot T hw]; simp

theorem addr_inj : Function.Injective (addr T) := by
  have key : ∀ (n : ℕ) (w w' : T.V), (addr T w).length = n → addr T w = addr T w' → w = w' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w w' hn h
      by_cases hw : w = T.root
      · subst hw
        rw [addr_root] at h
        exact (eq_root_of_addr_nil T h.symm).symm
      · have hw' : w' ≠ T.root := by
          rintro rfl
          rw [addr_root] at h
          exact hw (eq_root_of_addr_nil T h)
        have h1 := addr_nonroot T hw
        have h2 := addr_nonroot T hw'
        rw [h1, h2] at h
        obtain ⟨hp, hc⟩ := List.append_inj' h rfl
        have hc' := List.singleton_inj.1 hc
        have := ih _ (by have := len_par T hw; omega) (par T w) (par T w') rfl hp
        have hc1 := (isChild_iff T).2 ⟨hw, rfl⟩
        have hc2 := (isChild_iff T).2 ⟨hw', this⟩
        exact ciAt_inj T hc1 hc2 (by simpa [ci, this] using hc')
  exact fun w w' h => key _ w w' rfl h

theorem addr_prefix_of_desc {v w : T.V} (h : T.IsDescendant v w) : addr T v <+: addr T w := by
  have hv := (desc_iff T).1 h
  have h1 : (pth T w).takeUntil v hv = pth T v :=
    pth_unique T _ ((pth_isPath T w).takeUntil hv)
  have h2 := congrArg (fun q => q.support) ((pth T w).take_spec hv)
  simp only [SimpleGraph.Walk.support_append, h1] at h2
  unfold addr
  rw [← h2, List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _), List.map_append]
  exact List.prefix_append _ _

theorem desc_child_trans {v u w : T.V} (h : T.IsDescendant v u) (hc : T.IsChild u w) :
    T.IsDescendant v w := by
  rw [desc_iff, pth_child T hc, SimpleGraph.Walk.support_concat]
  exact List.mem_append_left _ ((desc_iff T).1 h)

theorem desc_of_prefix {v : T.V} : ∀ (n : ℕ) (w : T.V), (addr T w).length = n →
    addr T v <+: addr T w → T.IsDescendant v w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hp
    by_cases hw : w = T.root
    · subst hw
      rw [addr_root] at hp
      have := eq_root_of_addr_nil T (List.prefix_nil.1 hp)
      subst this
      exact fun q _ => q.start_mem_support
    · rw [addr_nonroot T hw] at hp
      rcases List.prefix_concat_iff.1 hp with h | h
      · have := addr_inj T (h.trans (addr_nonroot T hw).symm)
        subst this
        exact fun q _ => q.end_mem_support
      · have := ih _ (by have := len_par T hw; omega) (par T w) rfl h
        exact desc_child_trans T this ((isChild_iff T).2 ⟨hw, rfl⟩)

theorem desc_iff_prefix {v w : T.V} : T.IsDescendant v w ↔ addr T v <+: addr T w :=
  ⟨addr_prefix_of_desc T, desc_of_prefix T _ w rfl⟩

theorem child_iff_addr {v w : T.V} : T.IsChild v w ↔ ∃ a, addr T w = addr T v ++ [a] := by
  constructor
  · intro h; exact ⟨_, addr_child T h⟩
  · rintro ⟨a, ha⟩
    have hd : T.IsDescendant v w := (desc_iff_prefix T).2 (ha ▸ List.prefix_append _ _)
    have hw : w ≠ T.root := by
      rintro rfl
      rw [addr_root] at ha
      simp at ha
    rw [addr_nonroot T hw] at ha
    have := addr_inj T (List.append_inj' ha rfl).1.symm
    rw [isChild_iff]; exact ⟨hw, this⟩

theorem addr_prefix_closed : ∀ (n : ℕ) (w : T.V) (p : List ℕ), (addr T w).length = n →
    p <+: addr T w → ∃ v, addr T v = p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w p hn hp
    by_cases hw : w = T.root
    · subst hw
      rw [addr_root] at hp
      exact ⟨T.root, by rw [addr_root, List.prefix_nil.1 hp]⟩
    · rw [addr_nonroot T hw] at hp
      rcases List.prefix_concat_iff.1 hp with h | h
      · exact ⟨w, by rw [h, addr_nonroot T hw]⟩
      · exact ih _ (by have := len_par T hw; omega) (par T w) p rfl h

theorem addr_sibling {w : T.V} {p : List ℕ} {a : ℕ} (h : addr T w = p ++ [a + 1]) :
    ∃ w', addr T w' = p ++ [a] := by
  have hw : w ≠ T.root := by
    rintro rfl
    rw [addr_root] at h
    simp at h
  have hc := (isChild_iff T).2 (⟨hw, rfl⟩ : w ≠ T.root ∧ par T w = par T w)
  rw [addr_nonroot T hw] at h
  obtain ⟨hp, hci⟩ := List.append_inj' h rfl
  have hci' : ciAt T (par T w) w = a + 1 := by simpa [ci] using hci
  have hlt := ciAt_lt T hc
  obtain ⟨c, hcc, hca⟩ := ciAt_surj T (p := par T w) (a := a) (by omega)
  refine ⟨c, ?_⟩
  rw [addr_child T hcc, hp]
  have : par T c = par T w := (((isChild_iff T).1 hcc).2).symm
  simp [ci, this, hca]


theorem exists_rep (T : A.RootedTree X) : ∃ L : B.LTree X, Rep T L := by
  classical
  let lab : List ℕ → Option X :=
    fun p => if h : ∃ v, addr T v = p then some (T.label h.choose) else none
  have hlab : ∀ v, lab (addr T v) = some (T.label v) := by
    intro v
    have h : ∃ u, addr T u = addr T v := ⟨v, rfl⟩
    simp only [lab, h, dite_true]
    rw [addr_inj T h.choose_spec]
  have hne : ∀ p, lab p ≠ none ↔ ∃ v, addr T v = p := by
    intro p
    by_cases h : ∃ v, addr T v = p <;> simp [lab, h]
  have data : AddrData lab :=
    { root := (hne _).2 ⟨T.root, addr_root T⟩
      prefix_closed := fun p q hpq hq => by
        obtain ⟨w, rfl⟩ := (hne _).1 hq
        exact (hne _).2 (addr_prefix_closed T _ w p rfl hpq)
      sibling := fun p a h => by
        obtain ⟨w, hw⟩ := (hne _).1 h
        exact (hne _).2 (addr_sibling T hw)
      finite := (Set.finite_range (addr T)).subset (fun p hp => (hne p).1 hp) }
  obtain ⟨L, hL⟩ := exists_ltree lab data
  refine ⟨L, addr T, addr_inj T, fun v => by rw [hL, hlab], fun p hp => ?_,
    fun _ _ => desc_iff_prefix T, fun _ _ => child_iff_addr T⟩
  have : lab p ≠ none := by
    rw [B.IsVertex, hL] at hp
    exact Option.isSome_iff_ne_none.1 hp
  exact (hne p).1 this

end TreeSide

end TuriMath.KruskalTree.EquivProof

namespace TuriMath.KruskalTree
open EquivProof

/-- Statements A and B of Kruskal's tree theorem are equivalent. Each direction takes the other
statement as hypothesis and applies it to the translated sequence of trees. -/
theorem equiv : A.Statement.{u} ↔ B.Statement.{u} := by
  constructor
  · intro h X le hrefl htrans hwqo T
    let _ : Preorder X := { le := le, le_refl := hrefl, le_trans := htrans }
    obtain ⟨i, j, hij, hemb⟩ := h X hwqo (fun n => ofLTree (T n))
    exact ⟨i, j, hij, (rep_embed (rep_ofLTree (T i)) (rep_ofLTree (T j))).1 hemb⟩
  · intro h X _ hw T
    choose L hL using fun n => exists_rep (T n)
    obtain ⟨i, j, hij, hemb⟩ := h X (· ≤ ·) (fun _ => le_refl _) (fun _ _ _ => le_trans) hw L
    exact ⟨i, j, hij, (rep_embed (hL i) (hL j)).2 hemb⟩

end TuriMath.KruskalTree
