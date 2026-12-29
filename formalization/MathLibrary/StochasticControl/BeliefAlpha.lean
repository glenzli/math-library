import MathLibrary.StochasticControl.BeliefBellman
import Mathlib.Analysis.Convex.Function

/-! Finite deterministic continuation trees and their exact cost envelope. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation.Alpha

noncomputable section

universe u v w

variable {S : Type u} {A : Type v} {O : Type w}

/-- Math Workspace anchor: h-4b226431dee5a340

A deterministic tree chooses one root action, then a child using only the new observation. -/
def Tree (A : Type v) (O : Type w) : ℕ → Type (max v w)
  | 0 => PUnit
  | n + 1 => A × (O → Tree A O n)

instance treeFintype [Fintype A] [Fintype O] (n : ℕ) : Fintype (Tree A O n) := by
  classical
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih => change Fintype (A × (O → Tree A O n)); infer_instance

instance treeNonempty [Nonempty A] (n : ℕ) : Nonempty (Tree A O n) := by
  induction n with
  | zero => exact ⟨PUnit.unit⟩
  | succ n ih => exact ⟨⟨Classical.choice inferInstance, fun _ => Classical.choice ih⟩⟩

def treePolicy [Fintype A] : {n : ℕ} → Tree A O n → Policy A O n
  | 0, _ => .stop
  | n + 1, (a, next) => .step (Distribution.dirac a) fun _ o => treePolicy (n := n) (next o)

variable [Fintype S]

/-- Evaluation of a fixed cost vector at a probability row, extended linearly to all rows. -/
def linearCost (α : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun b := ∑ x, b x * α x
  map_add' b b' := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r b := by simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem linearCost_mean (α : S → ℝ) (b : Distribution S) : linearCost α b.weight = b.mean α := rfl

theorem linearCost_continuous (α : S → ℝ) : Continuous (linearCost α) := by
  exact continuous_finset_sum _ fun x _ => (continuous_apply x).mul continuous_const

def lowerEnvelope (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) (b : S → ℝ) : ℝ :=
  Γ.inf' hΓ (fun α => linearCost α b)

theorem lowerEnvelope_le {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) (b : S → ℝ)
    {α : S → ℝ} (hα : α ∈ Γ) : lowerEnvelope Γ hΓ b ≤ linearCost α b :=
  Finset.inf'_le _ hα

theorem le_lowerEnvelope {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) (b : S → ℝ)
    {x : ℝ} (hx : ∀ α ∈ Γ, x ≤ linearCost α b) : x ≤ lowerEnvelope Γ hΓ b :=
  Finset.le_inf' _ _ hx

theorem lowerEnvelope_attained {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) (b : S → ℝ) :
    ∃ α ∈ Γ, lowerEnvelope Γ hΓ b = linearCost α b :=
  Finset.exists_mem_eq_inf' hΓ _

theorem lowerEnvelope_concave {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) :
    ConcaveOn ℝ (stdSimplex ℝ S) (lowerEnvelope Γ hΓ) := by
  refine ⟨convex_stdSimplex _ _, ?_⟩
  intro b _ b' _ a a' ha ha' _
  apply le_lowerEnvelope hΓ
  intro α hα
  rw [map_add, map_smul, map_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (lowerEnvelope_le hΓ b hα) ha)
    (mul_le_mul_of_nonneg_left (lowerEnvelope_le hΓ b' hα) ha')

def upperEnvelope (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) (b : S → ℝ) : ℝ :=
  Γ.sup' hΓ (fun α => linearCost α b)

theorem upperEnvelope_convex {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) :
    ConvexOn ℝ (stdSimplex ℝ S) (upperEnvelope Γ hΓ) := by
  refine ⟨convex_stdSimplex _ _, ?_⟩
  intro b _ b' _ a a' ha ha' _
  apply Finset.sup'_le
  intro α hα
  rw [map_add, map_smul, map_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun z => linearCost z b) hα) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun z => linearCost z b') hα) ha')

/-- A region is the simplex intersected with finitely many linear half-spaces. -/
def minimizingRegion (Γ : Finset (S → ℝ)) (α : S → ℝ) : Set (S → ℝ) :=
  stdSimplex ℝ S ∩ ⋂ β ∈ Γ, {b | linearCost α b ≤ linearCost β b}

theorem minimizingRegion_mem {Γ : Finset (S → ℝ)} {α b : S → ℝ} :
    b ∈ minimizingRegion Γ α ↔ b ∈ stdSimplex ℝ S ∧ ∀ β ∈ Γ, linearCost α b ≤ linearCost β b := by
  simp [minimizingRegion]

theorem minimizingRegion_closed (Γ : Finset (S → ℝ)) (α : S → ℝ) : IsClosed (minimizingRegion Γ α) :=
  (isClosed_stdSimplex ℝ S).inter (isClosed_iInter fun β => isClosed_iInter fun _ =>
    isClosed_le (linearCost_continuous α) (linearCost_continuous β))

theorem minimizingRegion_convex (Γ : Finset (S → ℝ)) (α : S → ℝ) : Convex ℝ (minimizingRegion Γ α) := by
  refine (convex_stdSimplex _ _).inter (convex_iInter₂ fun β _ => ?_)
  have h := convex_halfSpace_le (linearCost α - linearCost β).isLinear 0
  simpa only [LinearMap.sub_apply, sub_nonpos] using h

theorem regions_cover {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) :
    (⋃ α ∈ Γ, minimizingRegion Γ α) = stdSimplex ℝ S := by
  ext b
  simp only [Set.mem_iUnion, minimizingRegion_mem]
  refine ⟨fun ⟨_, _, hb, _⟩ => hb, fun hb => ?_⟩
  obtain ⟨α, hα, hmin⟩ := lowerEnvelope_attained hΓ b
  exact ⟨α, hα, hb, fun β hβ => hmin ▸ lowerEnvelope_le hΓ b hβ⟩

theorem lowerEnvelope_on_region {Γ : Finset (S → ℝ)} {α b : S → ℝ} (hα : α ∈ Γ)
    (hb : b ∈ minimizingRegion Γ α) : lowerEnvelope Γ ⟨α, hα⟩ b = linearCost α b :=
  le_antisymm (lowerEnvelope_le _ _ hα) (le_lowerEnvelope _ _ (minimizingRegion_mem.1 hb).2)

section Trees

variable [Fintype A] [Fintype O]

variable (K : Kernel S A O) (c : S → A → ℝ) (terminal : S → ℝ) (γ : ℝ)

def costVector {n : ℕ} (t : Tree A O n) : S → ℝ := stateCost K c terminal γ (treePolicy t)

theorem tree_expectedCost {n : ℕ} (t : Tree A O n) (b : Distribution S) :
    expectedCost K c terminal γ b (treePolicy t) = linearCost (costVector K c terminal γ t) b.weight := rfl

omit [Fintype A] in
def backup (a : A) (α : O → S → ℝ) (x : S) : ℝ :=
  c x a + γ * ∑ o, ∑ y, (K x a).weight (y, o) * α o y

theorem costVector_zero (t : Tree A O 0) : costVector K c terminal γ t = terminal := rfl

theorem costVector_step {n : ℕ} (a : A) (t : O → Tree A O n) :
    costVector K c terminal γ (n := n + 1) (a, t) = backup K c γ a (fun o => costVector K c terminal γ (t o)) := by
  funext x
  change (Distribution.dirac a).mean (fun k => c x k + γ * (K x k).mean
    (fun z => costVector K c terminal γ (t z.2) z.1)) = _
  rw [Distribution.mean_dirac]
  simp only [Distribution.mean, Fintype.sum_prod_type_right, backup]

omit [Fintype A] in
theorem weighted_child_cost (fallback b : Distribution S) (a : A) (o : O) (α : S → ℝ) :
    observationMass K b a o * (posterior K fallback b a o).mean α =
      ∑ x, ∑ y, b.weight x * (K x a).weight (y, o) * α y := by
  rw [weighted_posterior_mean]
  simp only [nextMass, Distribution.mean, Finset.sum_mul]
  exact Finset.sum_comm

omit [Fintype S] [Fintype A] in
theorem independent_children {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) (w : Distribution O)
    (q : O → (S → ℝ) → ℝ) :
    IsLeast (Set.range fun choice : O → Γ => w.mean fun o => q o (choice o))
      (w.mean fun o => Γ.inf' hΓ (q o)) := by
  have h (o : O) := Finset.exists_mem_eq_inf' hΓ (q o)
  let choice (o : O) : Γ := ⟨(h o).choose, (h o).choose_spec.1⟩
  refine ⟨⟨choice, congrArg w.mean (funext fun o => (h o).choose_spec.2.symm)⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact Discounted.mean_mono w fun o => Finset.inf'_le _ (g o).property

open Classical in
/-- Math Workspace anchor: h-55383dd94ab9992f

The finite set of genuine statewise cost vectors of deterministic trees. -/
def vectors (n : ℕ) : Finset (S → ℝ) := Finset.univ.image (costVector K c terminal γ (n := n))

theorem vectors_nonempty [Nonempty A] (n : ℕ) : (vectors K c terminal γ n).Nonempty :=
  Finset.univ_nonempty.image _

theorem vectors_zero : vectors K c terminal γ 0 = {terminal} := by
  classical
  ext u
  simp only [vectors, Finset.mem_image, Finset.mem_univ, true_and, costVector_zero, Finset.mem_singleton]
  exact ⟨fun ⟨_, he⟩ => he.symm, fun he => ⟨PUnit.unit, he.symm⟩⟩

theorem vectors_succ (n : ℕ) (v : S → ℝ) : v ∈ vectors K c terminal γ (n + 1) ↔
    ∃ a : A, ∃ α : O → S → ℝ, (∀ o, α o ∈ vectors K c terminal γ n) ∧ v = backup K c γ a α := by
  classical
  constructor
  · rintro hv
    obtain ⟨⟨a, t⟩, _, he⟩ := Finset.mem_image.mp hv
    refine ⟨a, (fun o => costVector K c terminal γ (t o)), fun o => Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact he.symm.trans (costVector_step K c terminal γ a t)
  · rintro ⟨a, α, h, rfl⟩
    choose t _ ht using fun o => Finset.mem_image.mp (h o)
    exact Finset.mem_image.mpr ⟨(a, t), Finset.mem_univ _, by rw [costVector_step]; simp only [ht]⟩

theorem vectors_card_le (n : ℕ) : (vectors K c terminal γ (n + 1)).card ≤
    Fintype.card A * (vectors K c terminal γ n).card ^ Fintype.card O := by
  classical
  let Γ := vectors K c terminal γ n
  let build (z : A × (O → Γ)) := backup K c γ z.1 (fun o => (z.2 o).val)
  have hv : vectors K c terminal γ (n + 1) = Finset.univ.image build := by
    ext v
    rw [vectors_succ, Finset.mem_image]
    constructor
    · rintro ⟨a, α, hα, hv⟩
      exact ⟨(a, fun o => ⟨α o, hα o⟩), Finset.mem_univ _, hv.symm⟩
    · rintro ⟨⟨a, α⟩, _, rfl⟩
      exact ⟨a, (fun o => (α o).val), fun o => (α o).property, rfl⟩
  rw [hv]
  simpa [Γ, Fintype.card_prod, Fintype.card_fun] using (Finset.card_image_le (s := Finset.univ) (f := build))

variable [Nonempty A] (fallback : Distribution S)

def optimalTree : (n : ℕ) → Distribution S → Tree A O n
  | 0, _ => PUnit.unit
  | n + 1, b =>
      let a := optimalAction K c terminal γ fallback n b
      (a, fun o => optimalTree n (posterior K fallback b a o))

theorem optimalTree_expectedCost (n : ℕ) (b : Distribution S) :
    expectedCost K c terminal γ b (treePolicy (optimalTree K c terminal γ fallback n b)) =
      beliefValue K c terminal γ fallback n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
      let a := optimalAction K c terminal γ fallback n b
      change expectedCost K c terminal γ b (.step (Distribution.dirac a) fun _ o =>
        treePolicy (optimalTree K c terminal γ fallback n (posterior K fallback b a o))) = _
      rw [expectedCost_step K c terminal γ b fallback, Distribution.mean_dirac]
      simp only [weightedContinuation, ih]
      exact firstMinAction_minimizes (actionCost K c γ fallback (beliefValue K c terminal γ fallback n) b)

/-- Math Workspace anchor: h-55383dd94ab9992f

The least value over all observation-history policies is the lower envelope of the deterministic vectors. -/
theorem beliefValue_eq_lowerEnvelope (hγ : 0 ≤ γ) (n : ℕ) (b : Distribution S) :
    beliefValue K c terminal γ fallback n b = lowerEnvelope (vectors K c terminal γ n)
      (vectors_nonempty K c terminal γ n) b.weight := by
  classical
  apply le_antisymm
  · apply le_lowerEnvelope
    intro α hα
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hα
    exact beliefValue_le_expectedCost K c terminal γ fallback hγ (treePolicy t) b
  · let t := optimalTree K c terminal γ fallback n b
    have ht : costVector K c terminal γ t ∈ vectors K c terminal γ n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (lowerEnvelope_le _ _ ht).trans_eq (optimalTree_expectedCost K c terminal γ fallback n b)

omit [Fintype S] [Fintype A] [Fintype O] [Nonempty A] in
private theorem mean_negate {T : Type*} [Fintype T] (b : Distribution T) (f : T → ℝ) :
    b.mean (-f) = -(b.mean f) := by
  simp only [Distribution.mean, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

omit [Nonempty A] in
theorem stateCost_negate {n : ℕ} (p : Policy A O n) (x : S) :
    stateCost K (-c) (-terminal) γ p x = -stateCost K c terminal γ p x := by
  induction p generalizing x with
  | stop => rfl
  | @step n μ next ih =>
      rw [stateCost, stateCost, ← mean_negate]
      apply congrArg μ.mean
      funext a
      have he : (fun z : S × O => stateCost K (-c) (-terminal) γ (next a z.2) z.1) =
          -(fun z => stateCost K c terminal γ (next a z.2) z.1) := funext fun z => ih a z.2 z.1
      rw [he, mean_negate]
      simp only [Pi.neg_apply]
      ring

omit [Nonempty A] in
theorem expectedCost_negate {n : ℕ} (p : Policy A O n) (b : Distribution S) :
    expectedCost K (-c) (-terminal) γ b p = -expectedCost K c terminal γ b p := by
  unfold expectedCost
  rw [show stateCost K (-c) (-terminal) γ p = -stateCost K c terminal γ p from
    funext (stateCost_negate K c terminal γ p), mean_negate]

theorem reward_upperEnvelope (hγ : 0 ≤ γ) (n : ℕ) (b : Distribution S) :
    IsGreatest (Set.range fun p : Policy A O n => expectedCost K c terminal γ b p)
      (upperEnvelope (vectors K c terminal γ n) (vectors_nonempty K c terminal γ n) b.weight) := by
  classical
  let G := vectors K c terminal γ n
  have hG : G.Nonempty := vectors_nonempty K c terminal γ n
  refine ⟨?_, ?_⟩
  · obtain ⟨α, hα, he⟩ := Finset.exists_mem_eq_sup' hG (fun α => linearCost α b.weight)
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hα
    exact ⟨treePolicy t, (tree_expectedCost K c terminal γ t b).trans he.symm⟩
  · rintro _ ⟨p, rfl⟩
    let fallback := b
    let t := optimalTree K (-c) (-terminal) γ fallback n b
    have hl := beliefValue_le_expectedCost K (-c) (-terminal) γ fallback hγ p b
    rw [← optimalTree_expectedCost K (-c) (-terminal) γ fallback n b, expectedCost_negate, expectedCost_negate] at hl
    change -expectedCost K c terminal γ b (treePolicy t) ≤ -expectedCost K c terminal γ b p at hl
    have ht : costVector K c terminal γ t ∈ G := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hu : linearCost (costVector K c terminal γ t) b.weight ≤ upperEnvelope G hG b.weight :=
      Finset.le_sup' (fun α => linearCost α b.weight) ht
    exact (neg_le_neg_iff.mp hl).trans ((tree_expectedCost K c terminal γ t b).trans_le hu)

end Trees

end

end MathLibrary.StochasticControl.PartialObservation.Alpha
