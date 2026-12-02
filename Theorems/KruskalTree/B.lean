import Mathlib

/-!
# Kruskal's tree theorem (labeled version), statement B

Formalizer B (Gauss), blind to statement A. Source: TuriMath/kruskal-tree-theorem#1, quoting Wikipedia,
"Kruskal's tree theorem", section "For labeled trees" (Kruskal 1960).

## Representation (elementary, by addresses)

* A finite rooted tree with labels in `X` is `LTree X`: `node x cs` is a root labeled `x` whose children are the
  roots of the trees in the list `cs`. Every value is finite and non-empty. The list order of `cs` is only a way of
  naming the children; nothing below uses it except to tell children apart, so two trees that differ only in the
  order of children embed into each other both ways (the identity of the unordered tree is not needed).
* A vertex is named by its address: the list of child indices on the path from the root. `[]` is the root,
  `[1, 0]` is the first child of the second child of the root. `labelAt t p = some x` says `p` is a vertex of `t`
  with label `x`; `labelAt t p = none` says `p` is not a vertex.
* The path from the root to `w` passes through exactly the prefixes of `w`, so
  "`w` is a descendant of `v`" is `v <+: w` (prefix; `v` is its own descendant),
  "the children of `v`" are the vertices `v ++ [a]`,
  "the subtree of `F v` at its child `F v ++ [c]`" is the set of vertices with prefix `F v ++ [c]`.
* The quasi-order on `X` is an explicit relation `le` with reflexivity and transitivity as hypotheses.

## Source quote → Lean, one line each

* "rooted trees with vertices labeled in X", "All trees we consider are finite" → `LTree X` (finite by construction).
* "descendant of v: the unique path from the root to w contains v" → `v <+: w`.
* "child of v: additionally the path from v to w is of length one" → `v ++ [a]`.
* "(X, ≤_X) quasi-ordered (preordered) set" → `le : X → X → Prop`, `hrefl`, `htrans` in `Statement`.
* "injective map F from the vertices of T₁ to the vertices of T₂" → `Embeds` parts (1) maps vertices to vertices,
  (2) injective on vertices (`F` is a function on addresses; only its values on vertices matter).
* "the label of v is ≤_X the label of F(v)" → `Embeds` part (3).
* "If w is any descendant of v in T₁, then F(w) is a descendant of F(v)" → `Embeds` part (4).
* "If w₁, w₂ are any two distinct children of v, then F(w₁), F(w₂) lie in different subtrees of F(v)"
  → `Embeds` part (5): `F w₁`, `F w₂` lie below two different children `F v ++ [c]`, `F v ++ [d]`, `c ≠ d`.
* "X is well-quasi-ordered" → `∀ f : ℕ → X, ∃ i j, i < j ∧ le (f i) (f j)`.
* "given any infinite sequence T₁, T₂, … of rooted trees labeled in X, there is some i < j so that Tᵢ ≤ Tⱼ"
  → `∀ T : ℕ → LTree X, ∃ i j, i < j ∧ Embeds le (T i) (T j)`.
-/

namespace TuriMath.KruskalTree.B

universe u

/-- A finite rooted tree whose vertices carry labels in `X`: a root label and the list of child subtrees. -/
inductive LTree (X : Type u) : Type u
  | node : X → List (LTree X) → LTree X

variable {X : Type u}

/-- `labelAt t p`: the label of the vertex of `t` at address `p` (child indices from the root),
or `none` if there is no vertex at `p`. -/
def labelAt : LTree X → List ℕ → Option X
  | .node x _, [] => some x
  | .node _ cs, i :: p =>
    match cs[i]? with
    | none => none
    | some c => labelAt c p
termination_by structural _ p => p

/-- `p` is (the address of) a vertex of `t`. -/
def IsVertex (t : LTree X) (p : List ℕ) : Prop := (labelAt t p).isSome

/-- `Embeds le S T`: `S` is inf-embeddable in `T`, i.e. `S ≤ T` in the source. -/
def Embeds (le : X → X → Prop) (S T : LTree X) : Prop :=
  ∃ F : List ℕ → List ℕ,
    -- (1) F maps vertices of S to vertices of T
    (∀ v, IsVertex S v → IsVertex T (F v)) ∧
    -- (2) F is injective on the vertices of S
    (∀ v w, IsVertex S v → IsVertex S w → F v = F w → v = w) ∧
    -- (3) the label of v is ≤_X the label of F(v)
    (∀ v x, labelAt S v = some x → ∃ y, labelAt T (F v) = some y ∧ le x y) ∧
    -- (4) w a descendant of v in S ⇒ F(w) a descendant of F(v)
    (∀ v w, IsVertex S w → v <+: w → F v <+: F w) ∧
    -- (5) distinct children w₁ = v ++ [a], w₂ = v ++ [b] of v go into different subtrees of F(v)
    (∀ v a b, IsVertex S (v ++ [a]) → IsVertex S (v ++ [b]) → a ≠ b →
      ∃ c d, c ≠ d ∧ F v ++ [c] <+: F (v ++ [a]) ∧ F v ++ [d] <+: F (v ++ [b]))

/-- **Kruskal's tree theorem** (labeled, Kruskal 1960): if `X` is well-quasi-ordered, every infinite sequence of
finite rooted `X`-labeled trees has `i < j` with `Tᵢ` inf-embeddable in `Tⱼ`. -/
def Statement : Prop :=
  ∀ (X : Type u) (le : X → X → Prop),
    (∀ x, le x x) →
    (∀ x y z, le x y → le y z → le x z) →
    (∀ f : ℕ → X, ∃ i j, i < j ∧ le (f i) (f j)) →
    ∀ T : ℕ → LTree X, ∃ i j, i < j ∧ Embeds le (T i) (T j)

/-! ## Sanity section: the hypotheses can all hold, and are not vacuous -/

/-- `Unit` with the trivial relation satisfies all three hypotheses at once. -/
example :
    (∀ x : Unit, (fun _ _ => True : Unit → Unit → Prop) x x) ∧
    (∀ _x _y _z : Unit, True → True → True) ∧
    (∀ f : ℕ → Unit, ∃ i j, i < j ∧ (fun _ _ => True : Unit → Unit → Prop) (f i) (f j)) :=
  ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ => ⟨0, 1, Nat.zero_lt_one, trivial⟩⟩

/-- `(ℕ, ≤)` satisfies all three hypotheses at once (an infinite example). -/
example :
    (∀ x : ℕ, x ≤ x) ∧ (∀ x y z : ℕ, x ≤ y → y ≤ z → x ≤ z) ∧
    (∀ f : ℕ → ℕ, ∃ i j, i < j ∧ f i ≤ f j) :=
  ⟨fun x => le_refl x, fun _ _ _ => le_trans, fun f => wellQuasiOrdered_le (α := ℕ) f⟩

/-- The well-quasi-order hypothesis has content: `(ℤ, ≤)` fails it (the sequence 0, −1, −2, …). -/
example : ¬ ∀ f : ℕ → ℤ, ∃ i j, i < j ∧ f i ≤ f j := by
  intro h
  obtain ⟨i, j, hij, hle⟩ := h (fun n => -(n : ℤ))
  simp only [neg_le_neg_iff, Nat.cast_le] at hle
  omega

/-! ## Concrete checks -/

/-- Root labeled 1 with children labeled 2 and 3: the vertex `[1]` (second child) has label 3, `[2]` is absent,
`[0, 0]` is absent. -/
example : labelAt (.node 1 [.node 2 [], .node 3 []] : LTree ℕ) [1] = some 3 := by decide
example : labelAt (.node 1 [.node 2 [], .node 3 []] : LTree ℕ) [2] = none := by decide
example : labelAt (.node 1 [.node 2 [], .node 3 []] : LTree ℕ) [0, 0] = none := by decide
example : labelAt (.node 1 [.node 2 [.node 5 []]] : LTree ℕ) [0, 0] = some 5 := by decide

/-- A path with `n + 1` vertices, all labeled `x`. -/
def path (x : X) : ℕ → LTree X
  | 0 => .node x []
  | n + 1 => .node x [path x n]

/-- Every vertex address in a path uses only child index 0. -/
theorem path_vertex_zero (x : X) (n : ℕ) (p : List ℕ) (hp : IsVertex (path x n) p) : ∀ a ∈ p, a = 0 := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp
    | cons i p => simp [IsVertex, path, labelAt] at hp
  | succ n ih =>
    cases p with
    | nil => simp
    | cons i p =>
      rcases i with _ | i
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · rfl
        · exact ih p (by simpa [IsVertex, path, labelAt] using hp) a ha
      · simp [IsVertex, path, labelAt] at hp

/-- The cherry (a root with two children) is NOT inf-embeddable in the 3-vertex path: the two children
would have to go into two different subtrees of one vertex, but no vertex of a path has two children.
This shows condition (5) bites (without it, the cherry would map into the path by `[] ↦ []`,
`[0] ↦ [0]`, `[1] ↦ [0, 0]`). -/
example :
    ¬ Embeds (fun _ _ => True) (.node () [.node () [], .node () []] : LTree Unit) (path () 2) := by
  rintro ⟨F, hV, -, -, -, h5⟩
  obtain ⟨c, d, hcd, hc, hd⟩ :=
    h5 [] 0 1 (by simp [IsVertex, labelAt]) (by simp [IsVertex, labelAt]) (by decide)
  have zc := path_vertex_zero () 2 _ (hV ([] ++ [0]) (by simp [IsVertex, labelAt]))
  have zd := path_vertex_zero () 2 _ (hV ([] ++ [1]) (by simp [IsVertex, labelAt]))
  have hc0 : c = 0 := zc c (hc.subset (by simp))
  have hd0 : d = 0 := zd d (hd.subset (by simp))
  exact hcd (hc0.trans hd0.symm)

/-- Without condition (5) the cherry WOULD map into the 3-vertex path; this checks (1)–(4) hold for that map,
so the negative example above really rests on (5). -/
example :
    let S : LTree Unit := .node () [.node () [], .node () []]
    let F : List ℕ → List ℕ := fun p => if p = [] then [] else if p = [0] then [0] else [0, 0]
    (∀ v, IsVertex S v → IsVertex (path () 2) (F v)) ∧
    (∀ v w, IsVertex S v → IsVertex S w → F v = F w → v = w) ∧
    (∀ v w, IsVertex S w → v <+: w → F v <+: F w) := by
  intro S F
  have hS : ∀ v, IsVertex S v → v = [] ∨ v = [0] ∨ v = [1] := by
    intro v hv
    rcases v with _ | ⟨i, _ | ⟨j, p⟩⟩
    · simp
    · rcases i with _ | _ | i <;> simp_all [S, IsVertex, labelAt]
    · rcases i with _ | _ | i <;> simp_all [S, IsVertex, labelAt]
  refine ⟨fun v hv => ?_, fun v w hv hw h => ?_, fun v w hw hvw => ?_⟩
  · rcases hS v hv with rfl | rfl | rfl <;> simp [F, IsVertex, labelAt, path]
  · rcases hS v hv with rfl | rfl | rfl <;> rcases hS w hw with rfl | rfl | rfl <;> simp_all [F]
  · rcases hS w hw with rfl | rfl | rfl
    · rw [List.prefix_nil.1 hvw]
    · rcases List.prefix_cons_iff.1 hvw with rfl | ⟨l, rfl, hl⟩
      · simp [F]
      · rw [List.prefix_nil.1 hl]
    · rcases List.prefix_cons_iff.1 hvw with rfl | ⟨l, rfl, hl⟩
      · simp [F]
      · rw [List.prefix_nil.1 hl]

/-- A 2-vertex path (labels 1 above 2) inf-embeds into the tree with root 1 and children labeled 0 and 5,
in `(ℕ, ≤)`: send the root to the root and its child to the second child (`[0] ↦ [1]`, since 2 ≤ 5). -/
example : Embeds (· ≤ ·) (.node 1 [.node 2 []] : LTree ℕ) (.node 1 [.node 0 [], .node 5 []]) := by
  have hS : ∀ v, IsVertex (.node 1 [.node 2 []] : LTree ℕ) v → v = [] ∨ v = [0] := by
    intro v hv
    rcases v with _ | ⟨i, _ | ⟨j, p⟩⟩
    · simp
    · rcases i with _ | i <;> simp_all [IsVertex, labelAt]
    · rcases i with _ | i <;> simp_all [IsVertex, labelAt]
  refine ⟨fun p => if p = [] then [] else [1], fun v hv => ?_, fun v w hv hw h => ?_,
    fun v x hx => ?_, fun v w hw hvw => ?_, fun v a b ha hb hab => ?_⟩
  · rcases hS v hv with rfl | rfl <;> simp [IsVertex, labelAt]
  · rcases hS v hv with rfl | rfl <;> rcases hS w hw with rfl | rfl <;> simp_all
  · rcases hS v (by simp [IsVertex, hx]) with rfl | rfl
    · simp [labelAt] at hx; subst hx; exact ⟨1, by simp [labelAt], le_rfl⟩
    · simp [labelAt] at hx; subst hx; exact ⟨5, by simp [labelAt], by norm_num⟩
  · rcases hS w hw with rfl | rfl
    · rw [List.prefix_nil.1 hvw]
    · rcases List.prefix_cons_iff.1 hvw with rfl | ⟨l, rfl, hl⟩
      · simp
      · rw [List.prefix_nil.1 hl]
  · -- the root has only one child, so two distinct children cannot exist
    exfalso
    rcases hS _ ha with h | h <;> rcases hS _ hb with h' | h'
    all_goals first
      | simp at h
      | simp at h'
      | exact hab (by simpa using h.trans h'.symm)

end TuriMath.KruskalTree.B
