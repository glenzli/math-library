import MathLibrary.AnalyticCombinatorics.DyckThetaFirstTermExercise
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace MathLibrary.AnalyticCombinatorics
open Filter Set
open scoped Topology
noncomputable section

/-- Positive-index Gaussian terms, with the series index n corresponding
to j=n+1 in the book. Math Workspace anchor: h-a54aed20993980b2 -/
def dyckThetaPlainTerm (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a*((n:ℝ)+1)^2)

/-- Math Workspace anchor: h-a54aed20993980b2 -/
theorem dyckThetaPlainTerm_summable (a : ℝ) (ha : 0<a) :
    Summable (dyckThetaPlainTerm a) := by
  apply (dyckThetaGaussianTerm_summable a ha).of_nonneg_of_le
  · intro n
    exact (Real.exp_pos _).le
  · intro n
    unfold dyckThetaPlainTerm dyckThetaGaussianTerm
    have hn : 0≤(n:ℝ):=by positivity
    have h : 1≤((n:ℝ)+1)^2:=by nlinarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- A positive-parameter theta function using the exact positive half of
the integer sum, together with the term at 0. Math Workspace anchor: h-a54aed20993980b2 -/
def dyckThetaReal (a : ℝ) : ℝ :=
  1+2*(∑' n,dyckThetaPlainTerm a n)

/-- Math Workspace anchor: h-a54aed20993980b2 -/
theorem dyckThetaReal_int_tsum (a : ℝ) (ha : 0<a) :
    dyckThetaReal a = ∑' n : ℤ, Real.exp (-a*(n:ℝ)^2) := by
  let f : ℤ→ℝ:=fun n=>Real.exp (-a*(n:ℝ)^2)
  have hs : HasSum (dyckThetaPlainTerm a) (∑' n,dyckThetaPlainTerm a n):= (dyckThetaPlainTerm_summable a ha).hasSum
  have hpos : HasSum (fun n:ℕ=>f ((n:ℤ)+1)) (∑' n,dyckThetaPlainTerm a n):=by
    refine hs.congr_fun fun n=>?_
    unfold f dyckThetaPlainTerm
    push_cast
    congr 1
  have hneg : HasSum (fun n:ℕ=>f (-((n:ℤ)+1))) (∑' n,dyckThetaPlainTerm a n):=by
    refine hs.congr_fun fun n=>?_
    unfold f dyckThetaPlainTerm
    push_cast
    congr 1
    ring
  have h0 : HasSum (fun n:ℕ=>f (n:ℤ)) (1+∑' n,dyckThetaPlainTerm a n):=by
    have hh : HasSum (fun n:ℕ=>f ((n+1:ℕ):ℤ)) (∑' n,dyckThetaPlainTerm a n):=by
      simpa only [Nat.cast_succ] using hpos
    have hh' : HasSum (fun n:ℕ=>f (n:ℤ)) (f 0+∑' n,dyckThetaPlainTerm a n):=
      HasSum.zero_add hh
    have hf0 : f 0=1:=by simp [f]
    rwa [hf0] at hh' 
  have h : HasSum f ((1+∑' n,dyckThetaPlainTerm a n)+(∑' n,dyckThetaPlainTerm a n)):=HasSum.of_nat_of_neg_add_one h0 hneg
  unfold dyckThetaReal
  change _ = ∑' n:ℤ,f n
  rw [h.tsum_eq]
  ring

/-- The exact real Jacobi transformation, with the Gaussian Fourier
transform and Poisson summation supplied by Mathlib. Math Workspace anchor: h-a54aed20993980b2 -/
theorem dyckThetaReal_transform (x : ℝ) (hx : 0<x) :
    dyckThetaReal (Real.pi^2/x^2) =
      (x/Real.sqrt Real.pi)*dyckThetaReal (x^2) := by
  have hy : 0<Real.pi/x^2:=by positivity
  have hp : Real.pi≠0:=Real.pi_ne_zero
  have h1 : -Real.pi*(Real.pi/x^2)= -(Real.pi^2/x^2):=by ring
  have h2 : -Real.pi/(Real.pi/x^2)= -(x^2):=by field_simp
  have h3 : 1/(Real.pi/x^2)^(1/2:ℝ)=x/Real.sqrt Real.pi:=by
    rw [←Real.sqrt_eq_rpow,Real.sqrt_div Real.pi_pos.le,Real.sqrt_sq_eq_abs,abs_of_pos hx]
    field_simp
  have h := Real.tsum_exp_neg_mul_int_sq hy
  rw [h1,h2,h3] at h
  rw [dyckThetaReal_int_tsum _ (by positivity),dyckThetaReal_int_tsum _ (by positivity)]
  exact h

/-- The derivative terms have a genuine summable common bound on a
positive neighbourhood; this justifies termwise differentiation. Math Workspace anchor: h-a54aed20993980b2 -/
theorem dyckThetaPlainSum_hasDerivAt (a : ℝ) (ha : 0<a) :
    HasDerivAt (fun b:ℝ=>∑' n,dyckThetaPlainTerm b n)
      (-(∑' n,dyckThetaGaussianTerm a n)) a := by
  let g : ℕ → ℝ→ℝ:=fun n b=>dyckThetaPlainTerm b n
  let g' : ℕ → ℝ→ℝ:=fun n b=> -dyckThetaGaussianTerm b n
  let u := dyckThetaGaussianTerm (a/2)
  have hu : Summable u:=dyckThetaGaussianTerm_summable _ (by positivity)
  have hg : ∀ n b, b∈Set.Ioi (a/2)→HasDerivAt (g n) (g' n b) b:=by
    intro n b _
    have hd := ((hasDerivAt_id b).neg.mul_const (((n:ℝ)+1)^2)).exp
    convert hd using 1
    unfold g' dyckThetaGaussianTerm
    simp only [Pi.neg_apply,id_eq]
    ring
  have hbound : ∀ n b, b∈Set.Ioi (a/2)→‖g' n b‖≤u n:=by
    intro n b hb
    change ‖-dyckThetaGaussianTerm b n‖≤dyckThetaGaussianTerm (a/2) n
    rw [norm_neg,Real.norm_eq_abs,abs_of_pos (dyckThetaGaussianTerm_pos _ _)]
    unfold dyckThetaGaussianTerm
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hb' : a/2≤b:=le_of_lt hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg ((n:ℝ)+1))]
  have hmem : a∈Set.Ioi (a/2):=by
    change a/2<a
    linarith
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi
    (convex_Ioi (a/2)).isPreconnected hg hbound hmem
    (dyckThetaPlainTerm_summable a ha) hmem
  change HasDerivAt (fun b:ℝ=>∑' n,dyckThetaPlainTerm b n)
    (∑' n,-dyckThetaGaussianTerm a n) a at h
  simpa only [tsum_neg] using h

/-- Math Workspace anchor: h-a54aed20993980b2 -/
theorem dyckThetaReal_hasDerivAt (a : ℝ) (ha : 0<a) :
    HasDerivAt dyckThetaReal (-2*(∑' n,dyckThetaGaussianTerm a n)) a := by
  have h := (hasDerivAt_const a (1:ℝ)).add ((dyckThetaPlainSum_hasDerivAt a ha).const_mul 2)
  convert h using 1
  ring

/-- The exact alternate summands in (27.2). Math Workspace anchor: h-a54aed20993980b2 -/
def dyckThetaAlternateTerm (x : ℝ) (n : ℕ) : ℝ :=
  (1-2*((n:ℝ)+1)^2*x^2)*Real.exp (-((n:ℝ)+1)^2*x^2)

/-- Math Workspace anchor: h-a54aed20993980b2 -/
theorem dyckThetaAlternateTerm_eq (x : ℝ) (n : ℕ) :
    dyckThetaAlternateTerm x n =
      dyckThetaPlainTerm (x^2) n-(2*x^2)*dyckThetaGaussianTerm (x^2) n := by
  unfold dyckThetaAlternateTerm dyckThetaPlainTerm dyckThetaGaussianTerm
  rw [show -((n:ℝ)+1)^2*x^2= -x^2*((n:ℝ)+1)^2 by ring]
  ring

/-- Math Workspace anchor: h-a54aed20993980b2 -/
theorem dyckThetaAlternateTerm_summable (x : ℝ) (hx : 0<x) :
    Summable (dyckThetaAlternateTerm x) := by
  change Summable (fun n=>dyckThetaAlternateTerm x n)
  simp_rw [dyckThetaAlternateTerm_eq]
  exact (dyckThetaPlainTerm_summable _ (by positivity)).sub
    ((dyckThetaGaussianTerm_summable _ (by positivity)).mul_left _)

/-- Proposition 27.2, the same actual convergent function expressed by
the other Gaussian series. This statement concerns equality of series;
the convergence of the finite Dyck distribution is separate. Math Workspace anchor: h-a54aed20993980b2 -/
theorem dyckThetaHeightSeries_eq_alternate (x : ℝ) (hx : 0<x) :
    dyckThetaHeightSeries x = 1+2*(∑' n,dyckThetaAlternateTerm x n) := by
  have hs : Real.sqrt Real.pi≠0:=ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
  have hcoef : HasDerivAt (fun t:ℝ=>Real.pi^2/t^2) (-(2*Real.pi^2/x^3)) x:=by
    have h := (hasDerivAt_const x (Real.pi^2)).div (hasDerivAt_pow 2 x) (pow_ne_zero _ hx.ne')
    convert h using 1
    norm_num
    field_simp
  have hleft := (dyckThetaReal_hasDerivAt (Real.pi^2/x^2) (by positivity)).comp x hcoef
  have hright := ((hasDerivAt_id x).div_const (Real.sqrt Real.pi)).mul
    ((dyckThetaReal_hasDerivAt (x^2) (by positivity)).comp x (hasDerivAt_pow 2 x))
  have heq : (fun t:ℝ=>dyckThetaReal (Real.pi^2/t^2)) =ᶠ[𝓝 x]
      (fun t:ℝ=>(t/Real.sqrt Real.pi)*dyckThetaReal (t^2)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact dyckThetaReal_transform t ht
  have hd := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hd' : (4*Real.pi^2/x^3)*(∑' n,dyckThetaGaussianTerm (Real.pi^2/x^2) n)=
      (1/Real.sqrt Real.pi)*dyckThetaReal (x^2)-
        (4*x^2/Real.sqrt Real.pi)*(∑' n,dyckThetaGaussianTerm (x^2) n):=by
    dsimp only [Function.comp_apply, id_eq] at hd
    norm_num at hd
    linear_combination hd
  have hpow : Real.pi^(5/2:ℝ)=Real.pi^2*Real.sqrt Real.pi:=by
    rw [show (5/2:ℝ)=2+1/2 by norm_num,Real.rpow_add Real.pi_pos,
      Real.rpow_two,←Real.sqrt_eq_rpow]
  have hsum : (∑' n,dyckThetaAlternateTerm x n)=
      (∑' n,dyckThetaPlainTerm (x^2) n)-
      (2*x^2)*(∑' n,dyckThetaGaussianTerm (x^2) n):=by
    simp_rw [dyckThetaAlternateTerm_eq]
    rw [Summable.tsum_sub (dyckThetaPlainTerm_summable _ (by positivity))
      ((dyckThetaGaussianTerm_summable _ (by positivity)).mul_left _),tsum_mul_left]
  rw [dyckThetaHeightSeries,if_pos hx,hpow,hsum]
  rw [dyckThetaReal] at hd'
  calc
    _ = Real.sqrt Real.pi*((4*Real.pi^2/x^3)*
        (∑' n,dyckThetaGaussianTerm (Real.pi^2/x^2) n)) := by ring
    _ = Real.sqrt Real.pi*((1/Real.sqrt Real.pi)*
        (1+2*(∑' n,dyckThetaPlainTerm (x^2) n))-
        (4*x^2/Real.sqrt Real.pi)*(∑' n,dyckThetaGaussianTerm (x^2) n)) := by rw [hd']
    _ = _ := by field_simp [hs]; ring

end
end MathLibrary.AnalyticCombinatorics
