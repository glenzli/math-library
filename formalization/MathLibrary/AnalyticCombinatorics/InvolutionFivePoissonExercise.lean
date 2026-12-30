import MathLibrary.AnalyticCombinatorics.InvolutionConditionalPoisson

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical ENNReal NNReal
noncomputable section

/-- Exactly the three possible pairs of true component counts on the
conditioning plane; no spurious omitted outcome. Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFive_possible (f h : ℕ) :
    f+2*h=5 ↔ (f=1 ∧ h=2)∨(f=3 ∧ h=1)∨(f=5 ∧ h=0) := by omega

/-- The common positive factor in all three actual independent-Poisson
joint atoms, for the original u=2 model. Math Workspace anchor: h-ae0ba2182f423f39 -/
def involutionFiveRadialScale (r : ℝ≥0) : ℝ :=
  Real.exp (-2*(r:ℝ)-(r:ℝ)^2/2)*(r:ℝ)^5

/-- Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFiveRadialScale_pos (r : ℝ≥0) (hr : 0<r) :
    0 < involutionFiveRadialScale r := by
  have hr' : 0<(r:ℝ):=by exact_mod_cast hr
  unfold involutionFiveRadialScale
  positivity

/-- Calculate directly from the true independent Poisson rates (2r,r²/2).
The relative weights are exactly 1/4, 2/3 and 4/15. Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFive_relative (r : ℝ≥0) :
    involutionPoissonMass 2 r (1,2)=involutionFiveRadialScale r*(1/4:ℝ) ∧
    involutionPoissonMass 2 r (3,1)=involutionFiveRadialScale r*(2/3:ℝ) ∧
    involutionPoissonMass 2 r (5,0)=involutionFiveRadialScale r*(4/15:ℝ) := by
  refine ⟨?_,?_,?_⟩ <;>
    rw [involutionPoissonMass_formula,involutionFiveRadialScale] <;>
    norm_num [Nat.factorial] <;> ring

/-- Actual total probability is the sum of the three true unrestricted
atoms, with the radial factor retained before normalization. Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFive_total (r : ℝ≥0) :
    involutionPoissonTotal 5 2 r=involutionFiveRadialScale r*(71/60:ℝ) := by
  rcases involutionFive_relative r with ⟨h1,h3,h5⟩
  rw [involutionPoissonTotal_finite]
  norm_num [Finset.sum_range_succ,h1,h3,h5]
  ring

/-- Normalizing the actual three atoms gives the precise relative ratio
15:40:16 and the required probability triple for every r>0. Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFive_conditional (r : ℝ≥0) (hr : 0<r) :
    involutionPoissonConditional 5 2 r (1,2)=15/71 ∧
    involutionPoissonConditional 5 2 r (3,1)=40/71 ∧
    involutionPoissonConditional 5 2 r (5,0)=16/71 := by
  rcases involutionFive_relative r with ⟨h1,h3,h5⟩
  have hne:involutionFiveRadialScale r≠0:=(involutionFiveRadialScale_pos r hr).ne'
  refine ⟨?_,?_,?_⟩
  · rw [involutionPoissonConditional,if_pos (by decide : 1+2*2=5),
      h1,involutionFive_total]
    field_simp [hne]
    norm_num
  · rw [involutionPoissonConditional,if_pos (by decide : 3+2*1=5),
      h3,involutionFive_total]
    field_simp [hne]
    norm_num
  · rw [involutionPoissonConditional,if_pos (by decide : 5+2*0=5),
      h5,involutionFive_total]
    field_simp [hne]
    norm_num

/-- The true first marginal of the conditional joint distribution,
summing over the unobserved transposition count. Math Workspace anchor: h-ae0ba2182f423f39 -/
def involutionConditionalFixedMass (n f : ℕ) (u r : ℝ≥0) : ℝ :=
  ∑' h : ℕ,involutionPoissonConditional n u r (f,h)

/-- Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionConditionalFixedMass_unique (n f h : ℕ) (u r : ℝ≥0)
    (hf : f+2*h=n) :
    involutionConditionalFixedMass n f u r=involutionPoissonConditional n u r (f,h) := by
  unfold involutionConditionalFixedMass
  rw [tsum_eq_single h]
  intro k hk
  rw [involutionPoissonConditional,if_neg (by change f+2*k≠n; omega)]

/-- Actual weighted fixed-point event, not the joint (F,H) event by
definition. The deterministic total-count constraint makes them equal
when the displayed pair is feasible. Math Workspace anchor: h-ae0ba2182f423f39 -/
def involutionFixedCountMass (n f : ℕ) (u : ℝ) : ℝ :=
  involutionProbability u (fun σ : WeightedInvolution (Fin n)=>cycleProfile σ.val 1=f)

/-- Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFixedCountMass_unique (n f h : ℕ) (u : ℝ) (hf : f+2*h=n) :
    involutionFixedCountMass n f u=involutionCountMass n u f h := by
  unfold involutionFixedCountMass involutionCountMass involutionProbability involutionEventWeight
  congr 1
  let e := Equiv.subtypeEquivRight (fun σ : WeightedInvolution (Fin n)=>show
      cycleProfile σ.val 1=f ↔ cycleProfile σ.val 1=f ∧ σ.val.cycleType.card=h by
    have hb:=involution_fixed_pair_balance n σ.val σ.prop
    constructor
    · intro hh
      exact ⟨hh,by omega⟩
    · exact And.left)
  apply Fintype.sum_equiv e
  intro σ
  rfl

/-- The exercise's three required conditional first-marginal
probabilities, for an arbitrary positive r, with actual joint law and
marginalization kept explicit. Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFive_conditionalFixed (r : ℝ≥0) (hr : 0<r) :
    involutionConditionalFixedMass 5 1 2 r=15/71 ∧
    involutionConditionalFixedMass 5 3 2 r=40/71 ∧
    involutionConditionalFixedMass 5 5 2 r=16/71 := by
  rw [involutionConditionalFixedMass_unique 5 1 2 2 r (by decide),
    involutionConditionalFixedMass_unique 5 3 1 2 r (by decide),
    involutionConditionalFixedMass_unique 5 5 0 2 r (by decide)]
  exact involutionFive_conditional r hr

/-- These are also the actual weighted labelled-involution F_5 event
probabilities, not merely values in the independent model. Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFive_actualFixed :
    involutionFixedCountMass 5 1 2=15/71 ∧
    involutionFixedCountMass 5 3 2=40/71 ∧
    involutionFixedCountMass 5 5 2=16/71 := by
  rw [involutionFixedCountMass_unique 5 1 2 2 (by decide),
    involutionFixedCountMass_unique 5 3 1 2 (by decide),
    involutionFixedCountMass_unique 5 5 0 2 (by decide)]
  have h1:=involutionPoisson_conditional_law 5 2 1 (by norm_num) (by norm_num) 1 2
  have h3:=involutionPoisson_conditional_law 5 2 1 (by norm_num) (by norm_num) 3 1
  have h5:=involutionPoisson_conditional_law 5 2 1 (by norm_num) (by norm_num) 5 0
  simp only [NNReal.coe_ofNat] at h1 h3 h5
  rw [←h1,←h3,←h5]
  exact involutionFive_conditional 1 (by norm_num)

/-- All other fixed counts have zero conditional mass. Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFive_conditionalFixed_other (f : ℕ) (r : ℝ≥0)
    (h1 : f≠1) (h3 : f≠3) (h5 : f≠5) :
    involutionConditionalFixedMass 5 f 2 r=0 := by
  unfold involutionConditionalFixedMass
  have hz (h : ℕ) : involutionPoissonConditional 5 2 r (f,h)=0 := by
    rw [involutionPoissonConditional,if_neg (by
      change f+2*h≠5
      intro hf
      omega)]
  simp_rw [hz,tsum_zero]

/-- Direct parameter invariance of the entire true conditional first
marginal, including zero masses outside those three possibilities. Math Workspace anchor: h-ae0ba2182f423f39 -/
theorem involutionFive_parameter_independent (f : ℕ) (r s : ℝ≥0) (hr : 0<r) (hs : 0<s) :
    involutionConditionalFixedMass 5 f 2 r=involutionConditionalFixedMass 5 f 2 s := by
  unfold involutionConditionalFixedMass
  apply tsum_congr
  intro h
  rw [involutionPoisson_conditional_law 5 2 r (by norm_num) hr f h,
      involutionPoisson_conditional_law 5 2 s (by norm_num) hs f h]

end
end MathLibrary.AnalyticCombinatorics
