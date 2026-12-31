import MathLibrary.UncertaintyQuantification.FiniteTwoInputANOVA

namespace MathLibrary.UncertaintyQuantification

variable {ι : Type*} [Fintype ι]

/-- Math Workspace anchor: h-138bb5aa96632be1

In a stratum with a constant response, the location chosen for its single read
does not affect the stratified weighted mean. -/
theorem one_read_per_constant_stratum (p : FiniteInputLaw ι) {α : ι → Type*}
    (f : (i : ι) → α i → ℝ) (values : ι → ℝ) (h : ∀ i x, f i x = values i)
    (read : (i : ι) → α i) :
    p.mean (fun i => f i (read i)) = p.mean values :=
  congrArg p.mean (funext fun i => h i (read i))

/-- Math Workspace anchor: h-138bb5aa96632be1

Exercise 6.5. A fixed rule that never reads a positive-mass stratum cannot be
unbiased for all stratum-wise constant responses. The rule may depend on a random seed,
and `expected` evaluates its mean output. -/
theorem missing_positive_stratum_precludes_unbiasedness (p : FiniteInputLaw ι) (missing : ι)
    {Ω : Type*} (expected : (Ω → ℝ) → ℝ)
    (estimate : ({i : ι // i ≠ missing} → ℝ) → Ω → ℝ) :
    ¬ ∀ values : ι → ℝ,
      expected (estimate fun i => values i.val) = p.mean values := by
  classical
  let indicator : ι → ℝ := fun i => if i = missing then 1 else 0
  have hObserved : (fun i : {i : ι // i ≠ missing} => indicator i.val) = fun _ => 0 := by
    funext i
    exact if_neg i.property
  have hIndicator : p.mean indicator = p.mass missing := by
    simp [FiniteInputLaw.mean, indicator, mul_ite]
  intro hUnbiased
  have hOutput := congrArg (fun data => expected (estimate data)) hObserved
  have hMass : p.mass missing = 0 := calc
    p.mass missing = p.mean indicator := hIndicator.symm
    _ = expected (estimate fun i => indicator i.val) := (hUnbiased indicator).symm
    _ = expected (estimate fun _ => 0) := hOutput
    _ = p.mean (fun _ => 0) := hUnbiased (fun _ => 0)
    _ = 0 := p.mean_const 0
  exact (p.positive missing).ne' hMass

end MathLibrary.UncertaintyQuantification
