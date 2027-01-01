import MathLibrary.ApproximationTheory.PrimeLatticeCollision
import MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Prod

namespace MathLibrary.ApproximationTheory.PrimeLatticeJointRisk
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MeasureTheory ProbabilityTheory UnitAddTorus
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
instance lPrimeGeneratorSpace (p d : ℕ) : MeasurableSpace (lPrimeGenerator p d) := ⊤

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
instance lPrimeGeneratorSingleton (p d : ℕ) : MeasurableSingletonClass (lPrimeGenerator p d) :=
  ⟨fun _=>trivial⟩

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
def lPrimeGeneratorLaw {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) :
    Measure (lPrimeGenerator p d) := (lPrimeGeneratorPMF hd).toMeasure

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
def lPrimeJointMeasure {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) :
    Measure (lPrimeGenerator p d × lTorus d) := (lPrimeGeneratorLaw hd).prod (lMeasure d)

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
def lPrimeSquaredError {p : ℕ} [Fact p.Prime] {d : ℕ} (f : C(lTorus d,ℂ))
    (t : lPrimeGenerator p d × lTorus d) : ℝ :=
  ‖lRule p (lPrimeLift t.1.val) t.2 f-(∫ x : lTorus d,f x ∂lMeasure d)‖^2

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
def lPrimeJointMSE {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) (f : C(lTorus d,ℂ)) : ℝ :=
  ∫ t,lPrimeSquaredError f t ∂lPrimeJointMeasure (p:=p) hd

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
theorem l_prime_generator_probability {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) :
    IsProbabilityMeasure (lPrimeGeneratorLaw (p:=p) hd) := by
  unfold lPrimeGeneratorLaw
  infer_instance

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
theorem l_prime_joint_probability {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) :
    IsProbabilityMeasure (lPrimeJointMeasure (p:=p) hd) := by
  letI := l_prime_generator_probability (p:=p) hd
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  unfold lPrimeJointMeasure
  infer_instance

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
theorem l_prime_collision_mass {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) (k : lFrequency d) :
    ∑ z : lPrimeGenerator p d, (if k∈lDual p (lPrimeLift z.val) then
      ((lPrimeGeneratorPMF hd) z).toReal else 0) = lPrimeCollisionProbability (p:=p) hd k := by
  let A : Set (lPrimeGenerator p d) := lPrimeCollisionEvent k
  have hA : MeasurableSet A := trivial
  have H := integral_indicator_one (μ:=(lPrimeGeneratorPMF (p:=p) hd).toMeasure) hA
  rw [PMF.integral_eq_sum] at H
  calc
    _ = ∑ z : lPrimeGenerator p d,((lPrimeGeneratorPMF hd) z).toReal • A.indicator (fun _=>(1:ℝ)) z := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : k∈lDual p (lPrimeLift z.val)
      · simp [A,lPrimeCollisionEvent,hz,Set.indicator]
      · simp [A,lPrimeCollisionEvent,hz,Set.indicator]
    _ = ((lPrimeGeneratorPMF (p:=p) hd).toMeasure).real A := H
    _ = lPrimeCollisionProbability (p:=p) hd k := by
      unfold lPrimeCollisionProbability
      rw [measureReal_def,PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA]

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
theorem l_prime_squared_slice_continuous {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k=>lWeight s k*‖mFourierCoeff f k‖^2)) (z : lPrimeGenerator p d) :
    Continuous (fun θ : lTorus d=>lPrimeSquaredError f (z,θ)) :=
  (l_shift_error_continuous hs hp.out.pos (lPrimeLift z.val) f hc).norm.pow 2

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
theorem l_prime_squared_measurable {p : ℕ} [Fact p.Prime] {d : ℕ}
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k=>lWeight s k*‖mFourierCoeff f k‖^2)) :
    Measurable (lPrimeSquaredError (p:=p) f) :=
  measurable_from_prod_countable_right fun z=>(l_prime_squared_slice_continuous hs f hc z).measurable

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
theorem l_prime_squared_integrable {p : ℕ} [Fact p.Prime] {d : ℕ}
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (hd : 0<d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k=>lWeight s k*‖mFourierCoeff f k‖^2)) :
    Integrable (lPrimeSquaredError f) (lPrimeJointMeasure (p:=p) hd) := by
  letI := l_prime_generator_probability (p:=p) hd
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  unfold lPrimeJointMeasure
  apply (integrable_prod_iff (l_prime_squared_measurable (p:=p) hs f hc).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun z=>?_), Integrable.of_finite⟩
  exact (l_prime_squared_slice_continuous hs f hc z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
def lPrimeSliceTerm {p : ℕ} [Fact p.Prime] {d : ℕ} (f : C(lTorus d,ℂ))
    (z : lPrimeGenerator p d) (k : lFrequency d) : ℝ :=
  if k∈lDualNonzero p (lPrimeLift z.val) then ‖mFourierCoeff f k‖^2 else 0

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
theorem l_prime_slice_term_summable {p : ℕ} [Fact p.Prime] {d : ℕ}
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k=>lWeight s k*‖mFourierCoeff f k‖^2)) (z : lPrimeGenerator p d) :
    Summable (lPrimeSliceTerm f z) := by
  have H:=l_unweighted_square (s:=s) (fun i=>by linarith [hs i]) hc
  apply H.of_nonneg_of_le
  · intro k
    by_cases hk : k∈lDualNonzero p (lPrimeLift z.val) <;> simp [lPrimeSliceTerm,hk]
  · intro k
    by_cases hk : k∈lDualNonzero p (lPrimeLift z.val) <;> simp [lPrimeSliceTerm,hk]

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
theorem l_prime_slice_mse {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k=>lWeight s k*‖mFourierCoeff f k‖^2)) (z : lPrimeGenerator p d) :
    (∫ θ : lTorus d,lPrimeSquaredError f (z,θ) ∂lMeasure d)=∑' k,lPrimeSliceTerm f z k := by
  unfold lPrimeSquaredError
  rw [l_shift_mse hs hp.out.pos (lPrimeLift z.val) f hc,
    tsum_subtype (lDualNonzero p (lPrimeLift z.val)) (fun k => ‖mFourierCoeff f k‖^2)]
  apply tsum_congr
  intro k
  by_cases hk : k∈lDualNonzero p (lPrimeLift z.val) <;> simp [lPrimeSliceTerm,Set.indicator,hk]

/-- Math Workspace anchor: h-483d9ab39a2b6da4 -/
theorem l_prime_joint_fourier_mse {p : ℕ} [Fact p.Prime] {d : ℕ}
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (hd : 0<d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k=>lWeight s k*‖mFourierCoeff f k‖^2)) :
    lPrimeJointMSE (p:=p) hd f =
      ∑' k : {k : lFrequency d // k≠0}, lPrimeCollisionProbability (p:=p) hd k.val*‖mFourierCoeff f k.val‖^2 := by
  letI := l_prime_generator_probability (p:=p) hd
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  have hint := l_prime_squared_integrable (p:=p) hs hd f hc
  unfold lPrimeJointMeasure at hint
  unfold lPrimeJointMSE lPrimeJointMeasure
  rw [integral_prod _ hint,lPrimeGeneratorLaw,PMF.integral_eq_sum]
  simp only [smul_eq_mul,l_prime_slice_mse hs f hc]
  simp_rw [←tsum_mul_left]
  rw [←Summable.tsum_finsetSum (fun (z : lPrimeGenerator p d) _=>
    (l_prime_slice_term_summable hs f hc z).mul_left (((lPrimeGeneratorPMF hd) z).toReal))]
  refine Eq.trans ?_ ((tsum_subtype {k : lFrequency d | k≠0}
    (fun k => lPrimeCollisionProbability (p:=p) hd k*‖mFourierCoeff f k‖^2)).symm)
  apply tsum_congr
  intro k
  by_cases hk : k=0
  · subst k
    simp [lPrimeSliceTerm,lDualNonzero,Set.indicator]
  · have H (z : lPrimeGenerator p d) :
        ((lPrimeGeneratorPMF hd) z).toReal*lPrimeSliceTerm f z k =
          (if k∈lDual p (lPrimeLift z.val) then ((lPrimeGeneratorPMF hd) z).toReal else 0)*‖mFourierCoeff f k‖^2 := by
      by_cases hz : k∈lDual p (lPrimeLift z.val) <;> simp [lPrimeSliceTerm,lDualNonzero,Set.mem_setOf_eq,hk,hz]
    simp_rw [H]
    rw [←Finset.sum_mul,l_prime_collision_mass]
    simp [Set.indicator,hk]

end
end MathLibrary.ApproximationTheory.PrimeLatticeJointRisk
