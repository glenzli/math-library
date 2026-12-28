import MathLibrary.UniversalAlgebra.NearUnanimitySubproducts
import Mathlib.Data.Fintype.Card

namespace MathLibrary.UniversalAlgebra.NearUnanimitySharpness

open FirstOrder

/-- Math Workspace anchor: h-574a937115e810da ones. -/
def ones {k : ℕ} (x : Fin (k+1) → Bool) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun i => x i = true)

/-- Math Workspace anchor: h-574a937115e810da zeros. -/
def zeros {k : ℕ} (x : Fin (k+1) → Bool) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun i => x i = false)

/-- Math Workspace anchor: h-574a937115e810da threshold. -/
def threshold (k : ℕ) (x : Fin (k+1) → Bool) : Bool :=
  decide (k ≤ (ones x).card)

/-- Math Workspace anchor: h-574a937115e810da ones_zeros_card. -/
theorem ones_zeros_card {k : ℕ} (x : Fin (k+1) → Bool) :
    (ones x).card + (zeros x).card = k+1 := by
  have hz : zeros x = Finset.univ.filter (fun i => ¬ x i = true) := by
    ext i
    simp [zeros]
  rw [hz]
  simpa [ones] using Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ : Finset (Fin (k+1)))) (fun i => x i = true)

/-- Math Workspace anchor: h-574a937115e810da threshold_eq_true_iff. -/
theorem threshold_eq_true_iff {k : ℕ} (x : Fin (k+1) → Bool) :
    threshold k x = true ↔ k ≤ (ones x).card := by
  simp [threshold]

/-- Math Workspace anchor: h-574a937115e810da threshold_true_iff_at_most_one_zero. -/
theorem threshold_true_iff_at_most_one_zero {k : ℕ} (x : Fin (k+1) → Bool) :
    threshold k x = true ↔ (zeros x).card ≤ 1 := by
  rw [threshold_eq_true_iff]
  have h := ones_zeros_card x
  omega

/-- Math Workspace anchor: h-574a937115e810da threshold_is_near_unanimity. -/
theorem threshold_is_near_unanimity {k : ℕ} (hk : 2 ≤ k) :
    IsNearUnanimity (threshold k) := by
  intro x y j
  cases x
  · have hs : ones (fun i : Fin (k+1) => if i = j then y else false) ⊆ {j} := by
      intro i hi
      by_contra h
      have hn : i ≠ j := by simpa using h
      simp [ones,hn] at hi
    have hc : (ones (fun i : Fin (k+1) => if i = j then y else false)).card ≤ 1 :=
      (Finset.card_le_card hs).trans_eq (Finset.card_singleton _)
    have hnot : ¬ k ≤ (ones (fun i : Fin (k+1) => if i = j then y else false)).card := by omega
    cases ht : threshold k (fun i : Fin (k+1) => if i = j then y else false) with
    | false => rfl
    | true => exact False.elim (hnot ((threshold_eq_true_iff _).mp ht))
  · apply (threshold_true_iff_at_most_one_zero _).mpr
    have hs : zeros (fun i : Fin (k+1) => if i = j then y else true) ⊆ {j} := by
      intro i hi
      by_contra h
      have hn : i ≠ j := by simpa using h
      simp [zeros,hn] at hi
    exact (Finset.card_le_card hs).trans_eq (Finset.card_singleton _)

/-- Math Workspace anchor: h-574a937115e810da missingTuple. -/
def missingTuple (k : ℕ) : Fin k → Bool := fun _ => true

/-- Math Workspace anchor: h-574a937115e810da nonAllOneRelation. -/
def nonAllOneRelation (k : ℕ) : Set (Fin k → Bool) :=
  {x | x ≠ missingTuple k}

/-- Math Workspace anchor: h-574a937115e810da relation_has_zero. -/
theorem relation_has_zero {k : ℕ} (x : Fin k → Bool) :
    x ∈ nonAllOneRelation k ↔ ∃ i, x i = false := by
  change (x ≠ missingTuple k) ↔ _
  constructor
  · intro h
    by_contra! h'
    apply h
    funext i
    cases hx : x i
    · exact False.elim (h' i hx)
    · rfl
  · rintro ⟨i,hi⟩ h
    have hf := congrFun h i
    rw [hi] at hf
    contradiction

/-- Math Workspace anchor: h-574a937115e810da non_all_one_coordinate_closed. -/
theorem non_all_one_coordinate_closed (k : ℕ) :
    CoordinateClosed (fun (_ : Fin k) => threshold k) (nonAllOneRelation k) := by
  classical
  intro r hr
  change (fun i => threshold k (fun j => r j i)) ≠ missingTuple k
  intro hall
  have hrow : ∀ j : Fin (k+1), ∃ i : Fin k, r j i = false :=
    fun j => (relation_has_zero (r j)).mp (hr j)
  choose chooseZero hzero using hrow
  have hinj : Function.Injective chooseZero := by
    intro j l hjl
    have hz : (zeros (fun r' => r r' (chooseZero j))).card ≤ 1 :=
      (threshold_true_iff_at_most_one_zero _).mp (congrFun hall (chooseZero j))
    have hj : j ∈ zeros (fun r' => r r' (chooseZero j)) := by
      simp [zeros,hzero j]
    have hl : l ∈ zeros (fun r' => r r' (chooseZero j)) := by
      rw [hjl]
      simp [zeros,hzero l]
    exact (Finset.card_le_one.mp hz) j hj l hl
  have hc := Fintype.card_le_of_injective chooseZero hinj
  simp only [Fintype.card_fin] at hc
  omega

/-- Math Workspace anchor: h-574a937115e810da ThresholdSymbol. -/
inductive ThresholdSymbol (k : ℕ) : ℕ → Type
  | threshold : ThresholdSymbol k (k+1)

/-- Math Workspace anchor: h-574a937115e810da thresholdLanguage. -/
def thresholdLanguage (k : ℕ) : Language where
  Functions := ThresholdSymbol k
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-574a937115e810da thresholdStructure. -/
@[reducible] def thresholdStructure (k : ℕ) : (thresholdLanguage k).Structure Bool where
  funMap f := match f with
    | .threshold => threshold k
  RelMap r := Empty.elim r

attribute [local instance] thresholdStructure coordinate_structure

/-- Math Workspace anchor: h-574a937115e810da thresholdTerm. -/
def thresholdTerm (k : ℕ) : (thresholdLanguage k).Term (Fin (k+1)) :=
  Language.func ThresholdSymbol.threshold Language.Term.var

/-- Math Workspace anchor: h-574a937115e810da threshold_term_near_unanimity. -/
theorem threshold_term_near_unanimity {k : ℕ} (hk : 2 ≤ k) :
    IsNearUnanimity (fun x : Fin (k+1) → Bool => (thresholdTerm k).realize x) :=
  threshold_is_near_unanimity hk

/-- Math Workspace anchor: h-574a937115e810da thresholdRelationSubstructure. -/
def thresholdRelationSubstructure (k : ℕ) :
    @Language.Substructure (thresholdLanguage k) (Fin k → Bool)
      (coordinate_structure (L:=thresholdLanguage k) (fun _ : Fin k => Bool)) where
  carrier := nonAllOneRelation k
  fun_mem f r hr := by
    cases f
    exact non_all_one_coordinate_closed k r hr

/-- Math Workspace anchor: h-574a937115e810da missing_tuple_not_in_substructure. -/
theorem missing_tuple_not_in_substructure (k : ℕ) :
    missingTuple k ∉ thresholdRelationSubstructure k := by
  change missingTuple k ≠ missingTuple k → False
  exact fun h => h rfl

/-- Math Workspace anchor: h-574a937115e810da relation_all_small_projections. -/
theorem relation_all_small_projections (k : ℕ) (D : Finset (Fin k))
    (hD : D.card < k) (a : Fin k → Bool) :
    HasCoordinateMatch (nonAllOneRelation k) a D := by
  classical
  have hne : D ≠ Finset.univ := by
    intro h
    rw [h,Finset.card_univ,Fintype.card_fin] at hD
    omega
  have hx : ∃ j : Fin k, j ∉ D := by
    by_contra! h
    apply hne
    ext i
    simp [h i]
  obtain ⟨j,hj⟩ := hx
  let r := fun i : Fin k => if i = j then false else a i
  refine ⟨r,(relation_has_zero r).mpr ⟨j,by simp [r]⟩,?_⟩
  intro i hi
  have hneij : i ≠ j := fun h => hj (h ▸ hi)
  simp [r,hneij]

/-- Math Workspace anchor: h-574a937115e810da threshold_relation_projection_surjective. -/
theorem threshold_relation_projection_surjective (k : ℕ)
    (D : Finset (Fin k)) (hD : D.card < k) :
    Set.range (fun x : (thresholdRelationSubstructure k) =>
      coordinate_restriction (A:=fun _ : Fin k => Bool) D x.1) = Set.univ := by
  classical
  ext y
  simp only [Set.mem_range,Set.mem_univ,iff_true]
  let a : Fin k → Bool := fun i => if h : i ∈ D then y ⟨i,h⟩ else false
  obtain ⟨r,hr,hm⟩ := relation_all_small_projections k D hD a
  refine ⟨⟨r,hr⟩,?_⟩
  funext i
  change r i.val = y i
  rw [hm i.val i.property]
  simp [a,i.property]

/-- Math Workspace anchor: h-574a937115e810da threshold_sharpness. -/
theorem threshold_sharpness {k : ℕ} (hk : 2 ≤ k) :
    IsNearUnanimity (fun x : Fin (k+1) → Bool => (thresholdTerm k).realize x) ∧
    missingTuple k ∉ thresholdRelationSubstructure k ∧
    (∀ D : Finset (Fin k), D.card ≤ k-1 →
      HasCoordinateMatch (nonAllOneRelation k) (missingTuple k) D) := by
  refine ⟨threshold_term_near_unanimity hk,missing_tuple_not_in_substructure k,?_⟩
  intro D hD
  exact relation_all_small_projections k D (by omega) _

end MathLibrary.UniversalAlgebra.NearUnanimitySharpness
