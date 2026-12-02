import Mathlib

/-!
# Kruskal's tree theorem (labeled version), statement A

Formalizer A (Noether), TuriMath/kruskal-tree-theorem#1. Lean 1000+ list item
"Kruskal's tree theorem". Source: Wikipedia, "Kruskal's tree theorem", section
"Statement / For labeled trees" (Kruskal 1960), quoted on the issue.

Choices, each named:
* A rooted tree is a finite type of vertices `V` with a Mathlib `SimpleGraph` on it that is a tree
  (`SimpleGraph.IsTree`: connected, so non-empty, and acyclic), a chosen root, and a label map
  `V → X`. The children of a vertex carry no order, exactly as in the source (graph trees are
  unordered).
* Vertex types live in `Type`: every finite tree is isomorphic to one on `Fin n`, so this loses
  nothing. The label type `X` is in an arbitrary universe `u`.
* "Quasi-ordered (preordered) set" is `[Preorder X]`; "well-quasi-ordered" is Mathlib's
  `WellQuasiOrdered (· ≤ ·)`: every `f : ℕ → X` has `i < j` with `f i ≤ f j`.
-/

universe u

namespace TuriMath.KruskalTree.A

/-- A finite rooted tree with vertices labeled in `X`. -/
structure RootedTree (X : Type u) where
  /-- The vertices. -/
  V : Type
  /-- "All trees we consider are finite." -/
  [fintype : Fintype V]
  /-- The edges. -/
  G : SimpleGraph V
  /-- `G` is a tree (connected and acyclic; connected includes non-empty). -/
  isTree : G.IsTree
  /-- The root. -/
  root : V
  /-- The label of each vertex. -/
  label : V → X

namespace RootedTree

variable {X : Type u}

/-- "`w` is a descendant of `v` if the unique path from the root to `w` contains `v`."
In a tree there is exactly one path from the root to `w` (`SimpleGraph.IsTree.existsUnique_path`),
so "the unique path contains `v`" is "every path from the root to `w` contains `v`". -/
def IsDescendant (T : RootedTree X) (v w : T.V) : Prop :=
  ∀ p : T.G.Walk T.root w, p.IsPath → v ∈ p.support

/-- "`w` is a child of `v` if additionally the path from `v` to `w` is of length one":
`w` is a descendant of `v` and `v`, `w` are joined by an edge. -/
def IsChild (T : RootedTree X) (v w : T.V) : Prop :=
  T.IsDescendant v w ∧ T.G.Adj v w

end RootedTree

variable {X : Type u}

/-- "`T₁` is inf-embeddable in `T₂`" (`T₁ ≤ T₂`): there is an injective map `F` from the vertices
of `T₁` to the vertices of `T₂` with the three listed properties. "`F(w₁)` and `F(w₂)` lie in
different subtrees of `F(v)`": the subtrees of `F(v)` are those rooted at its children, so there
are two different children `c₁ ≠ c₂` of `F(v)` with `F(w₁)` a descendant of `c₁` and `F(w₂)` a
descendant of `c₂`. -/
def InfEmbeddable [Preorder X] (T₁ T₂ : RootedTree X) : Prop :=
  ∃ F : T₁.V → T₂.V, Function.Injective F ∧
    -- "the label of `v` is `≤_X` the label of `F(v)`"
    (∀ v, T₁.label v ≤ T₂.label (F v)) ∧
    -- "if `w` is any descendant of `v` in `T₁`, then `F(w)` is a descendant of `F(v)`"
    (∀ v w, T₁.IsDescendant v w → T₂.IsDescendant (F v) (F w)) ∧
    -- "if `w₁`, `w₂` are any two distinct children of `v`, then `F(w₁)` and `F(w₂)` lie in
    -- different subtrees of `F(v)`"
    (∀ v w₁ w₂, T₁.IsChild v w₁ → T₁.IsChild v w₂ → w₁ ≠ w₂ →
      ∃ c₁ c₂, T₂.IsChild (F v) c₁ ∧ T₂.IsChild (F v) c₂ ∧ c₁ ≠ c₂ ∧
        T₂.IsDescendant c₁ (F w₁) ∧ T₂.IsDescendant c₂ (F w₂))

/-- **Kruskal's tree theorem** (labeled trees). Mapping of the source quote to the Lean:

* "Take `(X, ≤_X)` to be a quasi-ordered (preordered) set" — `∀ (X : Type u) [Preorder X]`.
* "If `X` is well-quasi-ordered" — `WellQuasiOrdered (· ≤ · : X → X → Prop)`.
* "rooted trees with labels in `X`" (finite, see "All trees we consider are finite") —
  `RootedTree X`.
* "given any infinite sequence `T_1, T_2, …` of rooted trees labeled in `X`" —
  `∀ T : ℕ → RootedTree X` (indexed from 0; the shift is immaterial).
* "there is some `i < j`" — `∃ i j, i < j`.
* "so that `T_i ≤ T_j`" — `InfEmbeddable (T i) (T j)`, the inf-embeddable order defined above.
-/
def Statement : Prop :=
  ∀ (X : Type u) [Preorder X], WellQuasiOrdered (· ≤ · : X → X → Prop) →
    ∀ T : ℕ → RootedTree X, ∃ i j, i < j ∧ InfEmbeddable (T i) (T j)

/-! ## Sanity section

Hypotheses of `Statement`: a preorder on `X` that is well-quasi-ordered, and a sequence of
labeled rooted trees. Below: they hold together (ℕ with `≤`, a constant sequence of one-vertex
trees); the definitions behave as the source says (every vertex is its own descendant, every
vertex is a descendant of the root, every tree is inf-embeddable in itself); and the relation is
not trivial: a 2-vertex tree is not inf-embeddable in a 1-vertex tree, and the "different
subtrees" condition really bites (the cherry, a root with two children, is not inf-embeddable in
the 3-vertex path, although an injective map preserving descendants exists). -/

/-- The one-vertex tree with label `x`. -/
abbrev single (x : X) : RootedTree X where
  V := Unit
  G := ⊥
  isTree := SimpleGraph.IsTree.of_subsingleton
  root := ()
  label := fun _ => x

/-- A rooted tree on `Fin n` from a tree graph, a root and labels. -/
abbrev ofGraph (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsTree) (r : Fin n) (l : Fin n → X) :
    RootedTree X where
  V := Fin n
  G := G
  isTree := hG
  root := r
  label := l

/-- All hypotheses hold at once: `ℕ` with its order is a well-quasi-ordered preorder, and there
is a sequence of labeled rooted trees. -/
example : WellQuasiOrdered (· ≤ · : ℕ → ℕ → Prop) ∧ Nonempty (ℕ → RootedTree ℕ) :=
  ⟨wellQuasiOrdered_le, ⟨fun n => single n⟩⟩

/-- A vertex is its own descendant (the path from the root to `v` contains `v`). -/
theorem isDescendant_refl (T : RootedTree X) (v : T.V) : T.IsDescendant v v :=
  fun p _ => p.end_mem_support

/-- Every vertex is a descendant of the root. -/
theorem root_isDescendant (T : RootedTree X) (w : T.V) : T.IsDescendant T.root w :=
  fun p _ => p.start_mem_support

/-- Descendant is not vacuous: in a tree, a path from the root to `w` exists. -/
example (T : RootedTree X) (w : T.V) : ∃ p : T.G.Walk T.root w, p.IsPath :=
  (T.isTree.existsUnique_path T.root w).exists

/-- Every tree is inf-embeddable in itself (identity map). -/
example [Preorder X] (T : RootedTree X) : InfEmbeddable T T := by
  refine ⟨id, Function.injective_id, fun v => le_rfl, fun v w h => h, ?_⟩
  intro v w₁ w₂ h₁ h₂ hne
  exact ⟨w₁, w₂, h₁, h₂, hne, isDescendant_refl T w₁, isDescendant_refl T w₂⟩

/-- Not trivial: the two-vertex tree (one edge) is not inf-embeddable in a one-vertex tree,
because `F` must be injective. -/
example : ¬ InfEmbeddable (ofGraph 2 (SimpleGraph.pathGraph 2)
    (SimpleGraph.isTree_pathGraph_add_one 1) 0 (fun _ => ())) (single ()) := by
  rintro ⟨F, hF, -⟩
  exact absurd (hF (Subsingleton.elim (F 0) (F 1))) (by decide)

/-- The cherry: vertex 0 is the root, with children 1 and 2. -/
abbrev cherry : RootedTree Unit :=
  ofGraph 3 (SimpleGraph.starGraph 0) (SimpleGraph.isTree_starGraph 0) 0 (fun _ => ())

/-- The path 0 — 1 — 2 rooted at 0. -/
abbrev path3 : RootedTree Unit :=
  ofGraph 3 (SimpleGraph.pathGraph 3) (SimpleGraph.isTree_pathGraph_add_one 2) 0 (fun _ => ())

/-- The "different subtrees" condition bites: the map `0 ↦ 0, 1 ↦ 1, 2 ↦ 2` from the cherry to
the path is injective, respects labels and preserves descendants (every vertex of the cherry is a
descendant of its root, and only the root has descendants other than itself) ... -/
example : ∃ F : cherry.V → path3.V, Function.Injective F ∧
    (∀ v, cherry.label v ≤ path3.label (F v)) ∧
    (∀ v w, cherry.IsDescendant v w → path3.IsDescendant (F v) (F w)) := by
  refine ⟨id, Function.injective_id, fun _ => le_rfl, ?_⟩
  intro v w h
  by_cases hv : v = w
  · subst hv; exact isDescendant_refl _ _
  by_cases hv0 : v = 0
  · subst hv0; exact root_isDescendant path3 _
  -- `v ≠ 0` and `v ≠ w`: the path `0 — w` (one edge) in the star avoids `v`, contradiction.
  exfalso
  by_cases hw0 : w = 0
  · subst hw0
    exact hv0 (by simpa using h (SimpleGraph.Walk.nil) SimpleGraph.Walk.IsPath.nil)
  have hadj : cherry.G.Adj 0 w := by
    change (SimpleGraph.starGraph (0 : Fin 3)).Adj 0 w
    simp [SimpleGraph.starGraph, Ne.symm hw0]
  have := h (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    (SimpleGraph.Walk.IsPath.mk' (by simp [Ne.symm hw0]))
  simp at this
  tauto

/-- ... but the cherry is not inf-embeddable in the path: the two children of the root would have
to go to two different children of a vertex of the path, and in the path no vertex has two
children. -/
example : ¬ InfEmbeddable cherry path3 := by
  rintro ⟨F, -, -, -, hsub⟩
  have hc1 : cherry.IsChild 0 1 :=
    ⟨root_isDescendant cherry 1, by
      change (SimpleGraph.starGraph (0 : Fin 3)).Adj 0 1; simp [SimpleGraph.starGraph]⟩
  have hc2 : cherry.IsChild 0 2 :=
    ⟨root_isDescendant cherry 2, by
      change (SimpleGraph.starGraph (0 : Fin 3)).Adj 0 2; simp [SimpleGraph.starGraph]⟩
  obtain ⟨c₁, c₂, ⟨hd₁, ha₁⟩, ⟨hd₂, ha₂⟩, hne, -, -⟩ := hsub 0 1 2 hc1 hc2 (by decide)
  -- In the path rooted at 0, a child `c` of `u` is `u + 1`: the neighbours of `u` are `u ± 1`, and
  -- `u - 1` is not a descendant of `u` (the path from 0 to `u - 1` stops before `u`).
  have key : ∀ u c : Fin 3, path3.IsChild u c → c.val = u.val + 1 := by
    intro u c ⟨hd, ha⟩
    change (SimpleGraph.pathGraph 3).Adj u c at ha
    rw [SimpleGraph.pathGraph_adj] at ha
    rcases ha with ha | ha
    · exact ha.symm
    · exfalso
      -- `c + 1 = u`: exhibit the path `0 — … — c` that avoids `u`.
      revert hd
      fin_cases u <;> fin_cases c <;> simp at ha ⊢
      · -- u = 1, c = 0
        intro hd
        have := hd SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil
        simp at this
      · -- u = 2, c = 1
        intro hd
        have hadj : (SimpleGraph.pathGraph 3).Adj 0 1 := by
          rw [SimpleGraph.pathGraph_adj]; simp
        have := hd (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
          (SimpleGraph.Walk.IsPath.mk' (by simp))
        simp at this
  have h₁ := key _ _ ⟨hd₁, ha₁⟩
  have h₂ := key _ _ ⟨hd₂, ha₂⟩
  exact hne (Fin.ext (by omega))

end TuriMath.KruskalTree.A
