import MathLibrary.UniversalAlgebra.NearUnanimitySubproducts
import MathLibrary.UniversalAlgebra.LocalCloneInterpolation

namespace MathLibrary.UniversalAlgebra

open FirstOrder

/-- Math Workspace anchor: h-a7539053da5c9b89 BoolMajoritySymbol. -/
inductive BoolMajoritySymbol : ℕ → Type
  | majority : BoolMajoritySymbol 3

/-- Math Workspace anchor: h-a7539053da5c9b89 boolMajorityLanguage. -/
def boolMajorityLanguage : Language where
  Functions := BoolMajoritySymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-a7539053da5c9b89 boolMajorityStructure. -/
@[reducible] def boolMajorityStructure : boolMajorityLanguage.Structure Bool where
  funMap := fun f => match f with
    | .majority => bool_majority
  RelMap := fun r => Empty.elim r

attribute [local instance] boolMajorityStructure

/-- Math Workspace anchor: h-a7539053da5c9b89 boolMajorityTerm. -/
def boolMajorityTerm : boolMajorityLanguage.Term (Fin 3) :=
  Language.func BoolMajoritySymbol.majority Language.Term.var

/-- Math Workspace anchor: h-a7539053da5c9b89 bool_majority_is_near_unanimity. -/
theorem bool_majority_is_near_unanimity : IsNearUnanimity (k := 2) bool_majority := by
  unfold IsNearUnanimity
  decide

/-- Math Workspace anchor: h-a7539053da5c9b89 bool_majority_term_near_unanimity. -/
theorem bool_majority_term_near_unanimity :
    IsNearUnanimity (k := 2) (fun x : Fin 3 → Bool => boolMajorityTerm.realize x) :=
  bool_majority_is_near_unanimity

/-- Math Workspace anchor: h-a7539053da5c9b89 BoolSelfDual. -/
def BoolSelfDual {I : Type*} (g : (I → Bool) → Bool) : Prop :=
  ∀ x, g (fun i => !x i) = !(g x)

/-- Math Workspace anchor: h-a7539053da5c9b89 bool_majority_monotone. -/
theorem bool_majority_monotone : Monotone bool_majority := by
  change ∀ x y : Fin 3 → Bool, (∀ j, x j ≤ y j) → bool_majority x ≤ bool_majority y
  decide

/-- Math Workspace anchor: h-a7539053da5c9b89 bool_majority_self_dual. -/
theorem bool_majority_self_dual : BoolSelfDual bool_majority := by
  unfold BoolSelfDual
  decide

/-- Math Workspace anchor: h-a7539053da5c9b89 bool_majority_term_monotone_self_dual. -/
theorem bool_majority_term_monotone_self_dual {I : Type*}
    (t : boolMajorityLanguage.Term I) :
    Monotone (fun x : I → Bool => t.realize x) ∧ BoolSelfDual (fun x : I → Bool => t.realize x) := by
  induction t with
  | var j => exact ⟨fun _ _ h => h j, fun _ => rfl⟩
  | @func n f ts ih =>
    cases f
    change Monotone (fun x => bool_majority (fun i => (ts i).realize x)) ∧
      BoolSelfDual (fun x => bool_majority (fun i => (ts i).realize x))
    refine ⟨fun x y h => bool_majority_monotone (fun j => (ih j).1 h), ?_⟩
    intro x
    have hflip : (fun i => (ts i).realize (fun j => !x j)) =
        fun i => !((ts i).realize x) := funext fun i => (ih i).2 x
    change bool_majority (fun i => (ts i).realize (fun j => !x j)) =
      !bool_majority (fun i => (ts i).realize x)
    rw [hflip]
    exact bool_majority_self_dual _

/-- Math Workspace anchor: h-a7539053da5c9b89 monotone_self_dual_bool_pair_projection. -/
theorem monotone_self_dual_bool_pair_projection {I : Type*}
    {g : (I → Bool) → Bool} (hm : Monotone g) (hd : BoolSelfDual g)
    (x y : I → Bool) : ∃ j, g x = x j ∧ g y = y j := by
  by_contra! h
  cases hx : g x <;> cases hy : g y
  · have hxy : (fun j => !y j) ≤ x := by
      intro j
      specialize h j
      rw [hx,hy] at h
      cases hxi : x j <;> cases hyi : y j <;> simp_all
    have hineq := hm hxy
    rw [hd y,hy,hx] at hineq
    contradiction
  · have hxy : y ≤ x := by
      intro j
      specialize h j
      rw [hx,hy] at h
      cases hxi : x j <;> cases hyi : y j <;> simp_all
    have hineq := hm hxy
    rw [hy,hx] at hineq
    contradiction
  · have hxy : x ≤ y := by
      intro j
      specialize h j
      rw [hx,hy] at h
      cases hxi : x j <;> cases hyi : y j <;> simp_all
    have hineq := hm hxy
    rw [hx,hy] at hineq
    contradiction
  · have hxy : x ≤ (fun j => !y j) := by
      intro j
      specialize h j
      rw [hx,hy] at h
      cases hxi : x j <;> cases hyi : y j <;> simp_all
    have hineq := hm hxy
    rw [hd y,hy,hx] at hineq
    contradiction

/-- Math Workspace anchor: h-a7539053da5c9b89 bool_majority_term_operation_iff. -/
theorem bool_majority_term_operation_iff {m : ℕ} (g : (Fin (m+1) → Bool) → Bool) :
    (∃ t : boolMajorityLanguage.Term (Fin (m+1)), ∀ x, t.realize x = g x) ↔
      Monotone g ∧ BoolSelfDual g := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    have heq : g = fun x => t.realize x := funext fun x => (ht x).symm
    rw [heq]
    exact bool_majority_term_monotone_self_dual t
  · rintro ⟨hm,hd⟩
    refine (near_unanimity_finite_row_interpolation boolMajorityTerm bool_majority_term_near_unanimity
      (fun x : Fin (m+1) → Bool => x) g).2 ?_
    intro D hD
    by_cases h1 : D.card ≤ 1
    · obtain ⟨x,hx⟩ := Finset.card_le_one_iff_subset_singleton.mp h1
      obtain ⟨j,hj,_⟩ := monotone_self_dual_bool_pair_projection hm hd x x
      refine ⟨Language.Term.var j, ?_⟩
      intro y hy
      obtain rfl := Finset.mem_singleton.mp (hx hy)
      exact hj.symm
    · have h2 : D.card = 2 := by omega
      obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp h2
      obtain ⟨j,hx,hy⟩ := monotone_self_dual_bool_pair_projection hm hd x y
      refine ⟨Language.Term.var j, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx.symm
      · obtain rfl := Finset.mem_singleton.mp hz
        exact hy.symm

/-- Math Workspace anchor: h-f154824d76b56b53 BoolForbiddenPattern. -/
inductive BoolForbiddenPattern (I : Type*)
  | unary (i : I) (a : Bool)
  | binary (i j : I) (hne : i ≠ j) (a b : Bool)

/-- Math Workspace anchor: h-f154824d76b56b53 BoolForbiddenPattern.Matches. -/
def BoolForbiddenPattern.Matches {I : Type*} (q : BoolForbiddenPattern I)
    (x : I → Bool) : Prop :=
  match q with
  | .unary i a => x i = a
  | .binary i j _ a b => x i = a ∧ x j = b

/-- Math Workspace anchor: h-f154824d76b56b53 AvoidsBoolPatterns. -/
def AvoidsBoolPatterns {I : Type*} (C : Set (BoolForbiddenPattern I)) (x : I → Bool) : Prop :=
  ∀ q ∈ C, ¬ q.Matches x

/-- Math Workspace anchor: h-f154824d76b56b53 AbsentBoolPatterns. -/
def AbsentBoolPatterns {I : Type*} (R : Set (I → Bool)) : Set (BoolForbiddenPattern I) :=
  {q | ∀ x ∈ R, ¬ q.Matches x}

/-- Math Workspace anchor: h-f154824d76b56b53 avoids_bool_patterns_majority_closed. -/
theorem avoids_bool_patterns_majority_closed {I : Type*} (C : Set (BoolForbiddenPattern I)) :
    CoordinateClosed (fun _ : I => bool_majority) {x : I → Bool | AvoidsBoolPatterns C x} := by
  intro r hr q hq hmatch
  cases q with
  | unary i a =>
    obtain ⟨j,hj,_⟩ := bool_majority_pair_projection (fun j => r j i) (fun j => r j i)
    exact hr j _ hq (hj.symm.trans hmatch)
  | binary i j hij a b =>
    obtain ⟨l,hl,hl'⟩ := bool_majority_pair_projection (fun l => r l i) (fun l => r l j)
    exact hr l _ hq ⟨hl.symm.trans hmatch.1,hl'.symm.trans hmatch.2⟩

/-- Math Workspace anchor: h-f154824d76b56b53 majority_closed_eq_avoids_absent_patterns. -/
theorem majority_closed_eq_avoids_absent_patterns {I : Type*} [Fintype I]
    (R : Set (I → Bool)) (hne : R.Nonempty)
    (hR : CoordinateClosed (fun _ : I => bool_majority) R) :
    R = {x | AvoidsBoolPatterns (AbsentBoolPatterns R) x} := by
  classical
  ext x
  constructor
  · intro hx q hq
    exact hq x hx
  · intro hx
    apply (near_unanimity_subproduct_membership (fun _ : I => bool_majority)
      (fun _ => bool_majority_is_near_unanimity) R hR x).2
    intro D hD
    by_cases h0 : D.card = 0
    · obtain ⟨y,hy⟩ := hne
      exact ⟨y,hy,fun i hi => False.elim
        (Finset.notMem_empty i (Finset.card_eq_zero.mp h0 ▸ hi))⟩
    · by_cases h1 : D.card = 1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
        have hm : ∃ y ∈ R, y i = x i := by
          by_contra! hn
          have hq : BoolForbiddenPattern.unary i (x i) ∈ AbsentBoolPatterns R := hn
          exact hx _ hq rfl
        obtain ⟨y,hy,hi⟩ := hm
        exact ⟨y,hy,fun j hj => by simpa only [Finset.mem_singleton.mp hj] using hi⟩
      · have h2 : D.card = 2 := by omega
        obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h2
        have hm : ∃ y ∈ R, y i = x i ∧ y j = x j := by
          by_contra! hn
          have hq : BoolForbiddenPattern.binary i j hij (x i) (x j) ∈ AbsentBoolPatterns R :=
            fun y hy h => hn y hy h.1 h.2
          exact hx _ hq ⟨rfl,rfl⟩
        obtain ⟨y,hy,hi,hj⟩ := hm
        refine ⟨y,hy,?_⟩
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hi
        · obtain rfl := Finset.mem_singleton.mp hl
          exact hj

/-- Math Workspace anchor: h-f154824d76b56b53 majority_closed_iff_avoids_patterns. -/
theorem majority_closed_iff_avoids_patterns {I : Type*} [Fintype I]
    (R : Set (I → Bool)) (hne : R.Nonempty) :
    CoordinateClosed (fun _ : I => bool_majority) R ↔
      ∃ C : Set (BoolForbiddenPattern I), R = {x | AvoidsBoolPatterns C x} := by
  constructor
  · intro h
    exact ⟨AbsentBoolPatterns R, majority_closed_eq_avoids_absent_patterns R hne h⟩
  · rintro ⟨C,rfl⟩
    exact avoids_bool_patterns_majority_closed C

/-- Math Workspace anchor: h-f154824d76b56b53 bool_forbidden_pattern_finite. -/
theorem bool_forbidden_pattern_finite {I : Type*} [Fintype I] :
    Finite (BoolForbiddenPattern I) := by
  let encode : BoolForbiddenPattern I → (I × Bool) ⊕ (I × I × Bool × Bool)
    | .unary i a => Sum.inl (i,a)
    | .binary i j _ a b => Sum.inr (i,j,a,b)
  apply Finite.of_injective encode
  intro x y h
  cases x <;> cases y <;> simp_all [encode]

/-- Math Workspace anchor: h-f154824d76b56b53 majority_closed_iff_avoids_finite_patterns. -/
theorem majority_closed_iff_avoids_finite_patterns {I : Type*} [Fintype I]
    (R : Set (I → Bool)) (hne : R.Nonempty) :
    CoordinateClosed (fun _ : I => bool_majority) R ↔
      ∃ C : Finset (BoolForbiddenPattern I), R = {x | AvoidsBoolPatterns (↑C : Set (BoolForbiddenPattern I)) x} := by
  letI : Finite (BoolForbiddenPattern I) := bool_forbidden_pattern_finite
  constructor
  · intro h
    let hF := Set.toFinite (AbsentBoolPatterns R)
    exact ⟨hF.toFinset, by rw [hF.coe_toFinset]; exact majority_closed_eq_avoids_absent_patterns R hne h⟩
  · rintro ⟨C,rfl⟩
    exact avoids_bool_patterns_majority_closed (↑C : Set (BoolForbiddenPattern I))

end MathLibrary.UniversalAlgebra
