import MathLibrary.ApproximationTheory.CardinalSplines
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.ApproximationTheory
open Set Filter MeasureTheory Polynomial
open scoped BigOperators Topology Pointwise
noncomputable section

/-- The natural index n is the spline order m=n+1. The data are arbitrary,
since at each position there are only finitely many nonzero weights. -/
def splineData (n : ℕ) (y : ℤ→ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℤ, y k*centeredSpline n (t-k)

def splineQ (n : ℕ) (h : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  splineData n (fun k => f ((k:ℝ)*h)) (x/h)

theorem spline_data_finset (n : ℕ) (y : ℤ→ℝ) (t : ℝ) :
    splineData n y t=∑ k∈splineBand n t,y k*centeredSpline n (t-k) := by
  unfold splineData
  apply tsum_eq_sum
  intro k hk
  rw [show t-(k:ℝ)=t-0-k by ring,spline_band_zero n t 0 (by norm_num) k hk,mul_zero]

theorem spline_data_summable (n : ℕ) (y : ℤ→ℝ) (t : ℝ) :
    Summable (fun k : ℤ => y k*centeredSpline n (t-k)) := by
  apply summable_of_ne_finset_zero (s:=splineBand n t)
  intro k hk
  rw [show t-(k:ℝ)=t-0-k by ring,spline_band_zero n t 0 (by norm_num) k hk,mul_zero]

theorem spline_data_local_finset (n : ℕ) (y : ℤ→ℝ) (t u : ℝ) (hu : |u|≤1/2) :
    splineData n y (t-u)=∑ k∈splineBand n t,y k*centeredSpline n (t-u-k) := by
  unfold splineData
  apply tsum_eq_sum
  intro k hk
  rw [spline_band_zero n t u hu k hk,mul_zero]

theorem spline_data_compact_band (n : ℕ) (a b : ℝ) :
    ∃ S : Finset ℤ, ∀ y : ℤ→ℝ, ∀ t ∈ Icc a b,
      splineData n y t=∑ k∈S,y k*centeredSpline n (t-k) := by
  refine ⟨Finset.Icc (⌊a⌋-(n:ℤ)-2) (⌊b⌋+(n:ℤ)+2),?_⟩
  intro y t ht
  unfold splineData
  apply tsum_eq_sum
  intro k hk
  have hh : k∉splineBand n t := by
    intro h
    apply hk
    have ha := Int.floor_mono ht.1
    have hb := Int.floor_mono ht.2
    simp only [splineBand,Finset.mem_Icc] at h ⊢
    omega
  rw [show t-(k:ℝ)=t-0-k by ring,spline_band_zero n t 0 (by norm_num) k hh,mul_zero]

theorem spline_data_continuous (n : ℕ) (y : ℤ→ℝ) : Continuous (splineData (n+1) y) := by
  have hc : Continuous (centeredSpline (n+1)) :=
    (cardinal_spline_smooth n).continuous.comp (continuous_id.add continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro t
  let f : ℝ→ℝ := fun z => ∑ k∈splineBand (n+1) t,y k*centeredSpline (n+1) (z-k)
  have hf : Continuous f := by
    unfold f
    apply continuous_finset_sum
    intro k _
    exact continuous_const.mul (hc.comp (continuous_id.sub continuous_const))
  apply hf.continuousAt.congr
  filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0:ℝ)<1/2)] with z hz
  have hz' : dist z t<1/2 := hz
  rw [Real.dist_eq,abs_sub_comm] at hz'
  have hh := spline_data_local_finset (n+1) y t (t-z) hz'.le
  rw [show t-(t-z)=z by ring] at hh
  exact hh.symm

theorem spline_Q_continuous (n : ℕ) (h : ℝ) (f : ℝ→ℝ) :
    Continuous (splineQ (n+1) h f) :=
  (spline_data_continuous n _).comp (continuous_id.div_const h)

theorem spline_data_piece (n : ℕ) (hn : 0<n) (j : ℤ) (y : ℤ→ℝ) :
    ∃ p : ℝ[X], p.natDegree≤n ∧ ∀ t : ℝ,
      (j:ℝ)-((n:ℝ)+1)/2≤t → t≤(j:ℝ)+1-((n:ℝ)+1)/2 →
      splineData n y t=p.eval t := by
  let a : ℝ := (j:ℝ)-((n:ℝ)+1)/2
  let b : ℝ := (j:ℝ)+1-((n:ℝ)+1)/2
  obtain ⟨S,hS⟩ := spline_data_compact_band n a b
  let p (k : ℤ) : ℝ[X] := C (y k)*(splinePiece n (j-k)).comp (X+C (((n:ℝ)+1)/2-k))
  refine ⟨∑ k∈S,p k,natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_),?_⟩
  · dsimp [p]
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (spline_piece_degree n (j-k)) (by
      exact (natDegree_add_le _ _).trans (max_le (by simp only [natDegree_X]; exact le_rfl) (by rw [natDegree_C]; omega)))).trans_eq (Nat.mul_one _))
  · intro t h1 h2
    rw [hS y t ⟨h1,h2⟩,Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro k _
    have he := spline_piece_eval n hn (j-k) (t-(k:ℝ)+((n:ℝ)+1)/2) (by
      push_cast; linarith) (by push_cast; linarith)
    change _ = (C (y k)*(splinePiece n (j-k)).comp (X+C (((n:ℝ)+1)/2-k))).eval t
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp]
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    change y k*cardinalSpline n (t-k+((n:ℝ)+1)/2)=_
    rw [he,show t-(k:ℝ)+((n:ℝ)+1)/2=t+(((n:ℝ)+1)/2-k) by ring]

/-- Math Workspace anchor: h-1a78501c3dbd1016
实际任意读数的居中样条有限取样算子 Q_h，网格 h>0，m=n+1；m≥2 真连续、真正分段 ℝ[X] 次数≤m−1，局部半径 mh/2。 -/
theorem spline_Q_piece (n : ℕ) (hn : 0<n) (h : ℝ) (hh : 0<h) (j : ℤ) (f : ℝ→ℝ) :
    ∃ p : ℝ[X], p.natDegree≤n ∧ ∀ x : ℝ,
      h*((j:ℝ)-((n:ℝ)+1)/2)≤x → x≤h*((j:ℝ)+1-((n:ℝ)+1)/2) →
      splineQ n h f x=p.eval x := by
  obtain ⟨p,hp,he⟩ := spline_data_piece n hn j (fun k => f ((k:ℝ)*h))
  refine ⟨p.comp (C h⁻¹*X),?_,?_⟩
  · exact natDegree_comp_le.trans ((Nat.mul_le_mul hp ((natDegree_C_mul_le _ _).trans (by simp))).trans_eq (Nat.mul_one _))
  · intro x h1 h2
    unfold splineQ
    rw [he (x/h) ((le_div_iff₀ hh).mpr (by linarith)) ((div_le_iff₀ hh).mpr (by linarith)),
      Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    congr 1
    ring

theorem spline_Q_local (n : ℕ) (h : ℝ) (hh : 0<h) (x : ℝ) (f g : ℝ→ℝ)
    (he : ∀ k : ℤ, |x-(k:ℝ)*h|≤((n:ℝ)+1)*h/2 → f ((k:ℝ)*h)=g ((k:ℝ)*h)) :
    splineQ n h f x=splineQ n h g x := by
  unfold splineQ splineData
  congr 1
  funext k
  change f ((k:ℝ)*h)*centeredSpline n (x/h-k)=g ((k:ℝ)*h)*centeredSpline n (x/h-k)
  by_cases hk : |x-(k:ℝ)*h|≤((n:ℝ)+1)*h/2
  · rw [he k hk]
  · have hz : centeredSpline n (x/h-k)=0 := by
      apply centered_spline_zero_outside
      have hshift : x/h-(k:ℝ)=(x-(k:ℝ)*h)/h := by field_simp
      rw [hshift,abs_div,abs_of_pos hh]
      apply (lt_div_iff₀ hh).mpr
      linarith [lt_of_not_ge hk]
    rw [hz,mul_zero,mul_zero]

theorem spline_data_add (n : ℕ) (y z : ℤ→ℝ) (t : ℝ) :
    splineData n (y+z) t=splineData n y t+splineData n z t := by
  rw [spline_data_finset,spline_data_finset,spline_data_finset,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [add_mul]

theorem spline_data_smul (n : ℕ) (r : ℝ) (y : ℤ→ℝ) (t : ℝ) :
    splineData n (r•y) t=r*splineData n y t := by
  rw [spline_data_finset,spline_data_finset,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [smul_eq_mul,mul_assoc]

theorem spline_data_zero (n : ℕ) (t : ℝ) : splineData n 0 t=0 := by
  rw [spline_data_finset]; simp

theorem spline_data_sub (n : ℕ) (y z : ℤ→ℝ) (t : ℝ) :
    splineData n (y-z) t=splineData n y t-splineData n z t := by
  rw [spline_data_finset,spline_data_finset,spline_data_finset,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [sub_mul]

theorem spline_Q_add (n : ℕ) (h : ℝ) (f g : ℝ→ℝ) (x : ℝ) :
    splineQ n h (f+g) x=splineQ n h f x+splineQ n h g x :=
  spline_data_add n _ _ _

theorem spline_Q_const_mul (n : ℕ) (h r : ℝ) (f : ℝ→ℝ) (x : ℝ) :
    splineQ n h (fun z => r*f z) x=r*splineQ n h f x :=
  spline_data_smul n r _ _

theorem spline_Q_sub (n : ℕ) (h : ℝ) (f g : ℝ→ℝ) (x : ℝ) :
    splineQ n h (f-g) x=splineQ n h f x-splineQ n h g x :=
  spline_data_sub n _ _ _

theorem spline_data_partition (n : ℕ) (t : ℝ) :
    (∑ k∈splineBand n t, centeredSpline n (t-k))=1 := by
  have h := spline_moment_partition n t
  rw [spline_moment_finset] at h
  simpa [splineMomentTerm] using h

theorem spline_data_const (n : ℕ) (c t : ℝ) : splineData n (fun _ => c) t=c := by
  rw [spline_data_finset,← Finset.mul_sum,spline_data_partition,mul_one]

theorem spline_Q_const (n : ℕ) (h c x : ℝ) : splineQ n h (fun _ => c) x=c :=
  spline_data_const n c _

theorem spline_data_bound_local (n : ℕ) (y : ℤ→ℝ) (t M : ℝ) (_hM : 0≤M)
    (hy : ∀ k : ℤ, |t-(k:ℝ)|≤((n:ℝ)+1)/2 → |y k|≤M) :
    |splineData n y t|≤M := by
  rw [spline_data_finset]
  calc
    _ ≤ ∑ k∈splineBand n t,|y k*centeredSpline n (t-k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈splineBand n t,M*centeredSpline n (t-k) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (centered_spline_nonneg _ _)]
      by_cases hk : |t-(k:ℝ)|≤((n:ℝ)+1)/2
      · exact mul_le_mul_of_nonneg_right (hy k hk) (centered_spline_nonneg _ _)
      · rw [centered_spline_zero_outside n _ (lt_of_not_ge hk),mul_zero,mul_zero]
    _ = M := by rw [← Finset.mul_sum,spline_data_partition,mul_one]

theorem spline_data_bound (n : ℕ) (y : ℤ→ℝ) (t M : ℝ) (hy : ∀ k, |y k|≤M) :
    |splineData n y t|≤M :=
  spline_data_bound_local n y t M ((abs_nonneg _).trans (hy 0)) (fun k _ => hy k)

theorem spline_Q_bound (n : ℕ) (h : ℝ) (f : ℝ→ℝ) (x M : ℝ) (hf : ∀ z, |f z|≤M) :
    |splineQ n h f x|≤M := spline_data_bound n _ _ _ (fun _ => hf _)

theorem spline_data_centered_moment (n q : ℕ) (h x : ℝ) (hh : h≠0) :
    splineQ n h (fun z => (z-x)^q) x=h^q*splineMoment n q (x/h) := by
  unfold splineQ
  rw [spline_data_finset,spline_moment_finset,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he : (k:ℝ)*h-x=h*((k:ℝ)-x/h) := by field_simp
  change ((k:ℝ)*h-x)^q*centeredSpline n (x/h-k)=_
  rw [he,mul_pow,splineMomentTerm]
  ring

theorem spline_Q_linear (n : ℕ) (h x : ℝ) (hh : h≠0) :
    splineQ (n+1) h id x=x := by
  have he : (fun z : ℝ => z-x)+(fun _ : ℝ => x)=id := by ext z; simp
  have hcenter := spline_data_centered_moment (n+1) 1 h x hh
  simp only [pow_one,spline_moment_first,mul_zero] at hcenter
  rw [← he,spline_Q_add,hcenter,spline_Q_const,zero_add]

theorem spline_Q_affine (n : ℕ) (h x a b : ℝ) (hh : h≠0) :
    splineQ (n+1) h (fun z => a*z+b) x=a*x+b := by
  change splineQ (n+1) h ((fun z => a*id z)+(fun _ => b)) x=_
  rw [spline_Q_add,spline_Q_const_mul,spline_Q_linear _ _ _ hh,spline_Q_const]

theorem spline_data_linear_moment (n : ℕ) (h t : ℝ) :
    splineData (n+1) (fun k => (k:ℝ)*h) t=h*t := by
  rw [spline_data_finset]
  have he (k : ℤ) : (k:ℝ)*h*centeredSpline (n+1) (t-k)=
      h*splineMomentTerm (n+1) 1 t k+(h*t)*splineMomentTerm (n+1) 0 t k := by
    simp [splineMomentTerm]; ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,← spline_moment_finset,spline_moment_first,spline_moment_partition]
  ring

theorem spline_Q_square (n : ℕ) (h x : ℝ) (hh : h≠0) :
    splineQ (n+2) h (fun z => z^2) x=x^2+((n:ℝ)+3)*h^2/12 := by
  unfold splineQ
  rw [spline_data_finset]
  let t := x/h
  have ht : h*t=x := by dsimp [t]; field_simp
  have he (k : ℤ) :
      ((k:ℝ)*h)^2*centeredSpline (n+2) (x/h-k)=
      x^2*splineMomentTerm (n+2) 0 t k+2*x*h*splineMomentTerm (n+2) 1 t k+
      h^2*splineMomentTerm (n+2) 2 t k := by
    change _ = _
    rw [splineMomentTerm,splineMomentTerm,splineMomentTerm,pow_zero,pow_one,one_mul]
    change ((k:ℝ)*h)^2*centeredSpline (n+2) (t-k)=_
    rw [← ht]
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  change _ = _
  rw [← spline_moment_finset (n+2) 0 t,← spline_moment_finset (n+2) 1 t,← spline_moment_finset (n+2) 2 t,
    spline_moment_partition,spline_moment_first (n+1) t,spline_moment_second]
  ring

theorem spline_Q_cube (n : ℕ) (h x : ℝ) (hh : h≠0) :
    splineQ (n+3) h (fun z => z^3) x=x^3+((n:ℝ)+4)*h^2*x/4 := by
  unfold splineQ
  rw [spline_data_finset]
  let t := x/h
  have ht : h*t=x := by dsimp [t]; field_simp
  have he (k : ℤ) :
      ((k:ℝ)*h)^3*centeredSpline (n+3) (x/h-k)=
      x^3*splineMomentTerm (n+3) 0 t k+3*x^2*h*splineMomentTerm (n+3) 1 t k+
      3*x*h^2*splineMomentTerm (n+3) 2 t k+h^3*splineMomentTerm (n+3) 3 t k := by
    rw [splineMomentTerm,splineMomentTerm,splineMomentTerm,splineMomentTerm,pow_zero,pow_one,one_mul]
    change ((k:ℝ)*h)^3*centeredSpline (n+3) (t-k)=_
    rw [← ht]
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← spline_moment_finset (n+3) 0 t,← spline_moment_finset (n+3) 1 t,
    ← spline_moment_finset (n+3) 2 t,← spline_moment_finset (n+3) 3 t,
    spline_moment_partition,spline_moment_first (n+2) t,spline_moment_second (n+1),spline_moment_third]
  push_cast
  ring

def splineTaylorPoly (d : ℕ) (f : ℝ→ℝ) (x : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (d+1), C (iteratedDeriv k f x/(k.factorial:ℝ))*(X-C x)^k

theorem spline_taylor_degree (d : ℕ) (f : ℝ→ℝ) (x : ℝ) : (splineTaylorPoly d f x).natDegree≤d := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow]
  have hp : (X-C x : ℝ[X]).natDegree≤1 := (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact ((Nat.mul_le_mul_left k hp).trans_eq (Nat.mul_one _)).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem spline_taylor_eval (d : ℕ) (f : ℝ→ℝ) (x y : ℝ) :
    (splineTaylorPoly d f x).eval y =
      ∑ k∈Finset.range (d+1), iteratedDeriv k f x/(k.factorial:ℝ)*(y-x)^k := by
  rw [splineTaylorPoly,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem spline_taylor_eval_self (d : ℕ) (f : ℝ→ℝ) (x : ℝ) : (splineTaylorPoly d f x).eval x=f x := by
  rw [spline_taylor_eval,Finset.sum_range_succ']
  simp

theorem spline_taylor_within_eq (d : ℕ) (f : ℝ→ℝ) (x y : ℝ) (hxy : x<y)
    (hf : ContDiff ℝ ((d+1:ℕ):WithTop ℕ∞) f) :
    taylorWithinEval f d (Icc x y) x y=(splineTaylorPoly d f x).eval y := by
  rw [taylor_within_apply,spline_taylor_eval]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤d+1 := (Nat.le_of_lt (Finset.mem_range.mp hk))
  have hc : ContDiff ℝ (k:WithTop ℕ∞) f := hf.of_le (by exact_mod_cast hk')
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hxy) hc.contDiffAt ⟨le_rfl,hxy.le⟩,smul_eq_mul]
  ring

theorem spline_taylor_bound_right (d : ℕ) (f : ℝ→ℝ) (x y M : ℝ) (hxy : x<y)
    (hf : ContDiff ℝ ((d+1:ℕ):WithTop ℕ∞) f)
    (hM : ∀ z, |iteratedDeriv (d+1) f z|≤M) :
    |f y-(splineTaylorPoly d f x).eval y| ≤ M*|y-x|^(d+1)/((d+1).factorial:ℝ) := by
  obtain ⟨u,_,hu⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=d) hxy hf.contDiffOn
  rw [spline_taylor_within_eq d f x y hxy hf] at hu
  rw [hu,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0≤((d+1).factorial:ℝ))]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM u) (pow_nonneg (abs_nonneg _) _)) (by positivity)

theorem spline_taylor_reflect (d : ℕ) (f : ℝ→ℝ) (x y : ℝ) :
    (splineTaylorPoly d (fun z => f (-z)) (-x)).eval (-y)=(splineTaylorPoly d f x).eval y := by
  rw [spline_taylor_eval,spline_taylor_eval]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_comp_neg,neg_neg,smul_eq_mul,show -y-(-x)=-(y-x) by ring]
  have hz : (-(y-x))^k=(-1:ℝ)^k*(y-x)^k := by rw [← mul_pow]; congr 1; ring
  rw [hz]
  have hp : (-1:ℝ)^k*(-1)^k=1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((-1:ℝ)^k*(-1)^k)*(iteratedDeriv k f x/(k.factorial:ℝ)*(y-x)^k) := by ring
    _ = _ := by rw [hp,one_mul]

theorem spline_taylor_bound (d : ℕ) (f : ℝ→ℝ) (x y M : ℝ)
    (hf : ContDiff ℝ ((d+1:ℕ):WithTop ℕ∞) f)
    (hM : ∀ z, |iteratedDeriv (d+1) f z|≤M) :
    |f y-(splineTaylorPoly d f x).eval y| ≤ M*|y-x|^(d+1)/((d+1).factorial:ℝ) := by
  rcases lt_trichotomy x y with h|rfl|h
  · exact spline_taylor_bound_right d f x y M h hf hM
  · simp [spline_taylor_eval_self]
  · let g : ℝ→ℝ := fun z => f (-z)
    have hg : ContDiff ℝ ((d+1:ℕ):WithTop ℕ∞) g := hf.comp contDiff_id.neg
    have hMg (z : ℝ) : |iteratedDeriv (d+1) g z|≤M := by
      change |iteratedDeriv (d+1) (fun z => f (-z)) z|≤M
      rw [iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact hM _
    have hh := spline_taylor_bound_right d g (-x) (-y) M (by linarith) hg hMg
    change |f (-(-y))-(splineTaylorPoly d (fun z => f (-z)) (-x)).eval (-y)|≤_ at hh
    rw [neg_neg,spline_taylor_reflect,show -y-(-x)=-(y-x) by ring,abs_neg] at hh
    exact hh

theorem spline_taylor_one_eval (f : ℝ→ℝ) (x y : ℝ) :
    (splineTaylorPoly 1 f x).eval y=f x+deriv f x*(y-x) := by
  rw [spline_taylor_eval]
  simp [Finset.sum_range_succ,iteratedDeriv_one]

/-- Math Workspace anchor: h-bfb3742ff31ca3c2
正权 Q_h 真保常数及有界函数一致范数≤原范数，m≥2 保仿射，m≥3 真 C² 函数一致误差≤mh²||f″||∞/24，二次式精确偏差 mh²/12。 -/
theorem spline_Q_second_error (n : ℕ) (h x M : ℝ) (hh : 0<h)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 2 f) (hM : ∀ z, |iteratedDeriv 2 f z|≤M) :
    |splineQ (n+2) h f x-f x|≤((n:ℝ)+3)*h^2*M/24 := by
  let R : ℝ→ℝ := fun z => f z-(f x+deriv f x*(z-x))
  have hR (z : ℝ) : |R z|≤M*(z-x)^2/2 := by
    have hb := spline_taylor_bound 1 f x z M (by simpa using hf) hM
    rw [spline_taylor_one_eval] at hb
    simpa only [R,show (1+1:ℕ)=2 by decide,Nat.factorial_two,Nat.cast_ofNat,sq_abs] using hb
  have he : splineQ (n+2) h R x=splineQ (n+2) h f x-f x := by
    have hA : (fun z => f x+deriv f x*(z-x))=(fun z => deriv f x*z+(f x-deriv f x*x)) := by funext z; ring
    change splineQ (n+2) h (f-(fun z => f x+deriv f x*(z-x))) x=_
    rw [spline_Q_sub,hA,spline_Q_affine (n+1) h x _ _ hh.ne']
    ring
  rw [← he,splineQ,spline_data_finset]
  calc
    _ ≤ ∑ k∈splineBand (n+2) (x/h),|R ((k:ℝ)*h)*centeredSpline (n+2) (x/h-k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈splineBand (n+2) (x/h), (M*h^2/2)*splineMomentTerm (n+2) 2 (x/h) k := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (centered_spline_nonneg _ _),splineMomentTerm]
      calc
        _ ≤ (M*((k:ℝ)*h-x)^2/2)*centeredSpline (n+2) (x/h-k) :=
          mul_le_mul_of_nonneg_right (hR _) (centered_spline_nonneg _ _)
        _ = _ := by
          rw [show (k:ℝ)*h-x=h*((k:ℝ)-x/h) by field_simp]
          ring
    _ = _ := by rw [← Finset.mul_sum,← spline_moment_finset,spline_moment_second]; ring

/-- Math Workspace anchor: h-31b4c015e6ed9c7a
任意非负权（有限或任意绝对收敛实数权和与一二阶矩），单位质量/保仿射，非格点 x 处真实二次偏差等于中心二阶矩且严格阳性。 -/
theorem positive_sampling_variance (h x : ℝ) (w : ℤ→ℝ)
    (hs0 : Summable w) (hs1 : Summable (fun k => w k*((k:ℝ)*h)))
    (hs2 : Summable (fun k => w k*((k:ℝ)*h)^2))
    (hw : ∀ k, 0≤w k) (hmass : ∑' k, w k=1)
    (hlinear : ∑' k, w k*((k:ℝ)*h)=x) (hnon : ∀ k : ℤ, x≠(k:ℝ)*h) :
    (∑' k, w k*((k:ℝ)*h)^2)-x^2 = (∑' k, w k*((k:ℝ)*h-x)^2) ∧
      0<(∑' k, w k*((k:ℝ)*h)^2)-x^2 := by
  have he (k : ℤ) : w k*((k:ℝ)*h-x)^2 =
      w k*((k:ℝ)*h)^2-(2*x)*(w k*((k:ℝ)*h))+x^2*w k := by ring
  have hcenter : Summable (fun k => w k*((k:ℝ)*h-x)^2) :=
    ((hs2.sub (hs1.mul_left (2*x))).add (hs0.mul_left (x^2))).congr (fun k => (he k).symm)
  have hsum : (∑' k, w k*((k:ℝ)*h-x)^2)=(∑' k, w k*((k:ℝ)*h)^2)-x^2 := by
    simp_rw [he]
    rw [(hs2.sub (hs1.mul_left (2*x))).tsum_add (hs0.mul_left (x^2)),
      hs2.tsum_sub (hs1.mul_left (2*x)),tsum_mul_left,tsum_mul_left,hmass,hlinear]
    ring
  have hpos : ∃ k : ℤ, 0<w k := by
    by_contra! h
    have hz : w=0 := funext (fun k => le_antisymm (h k) (hw k))
    simp [hz] at hmass
  obtain ⟨k,hk⟩ := hpos
  refine ⟨hsum.symm,?_⟩
  rw [← hsum]
  apply hcenter.tsum_pos (fun i => mul_nonneg (hw i) (sq_nonneg _)) k
  exact mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm (hnon k))))

/-- Math Workspace anchor: h-91280cff253f84e1
任意有限线性格点权重若非格点处保常数、保仿射、保二次，必存在严格负权。 -/
theorem negative_sampling_required (S : Finset ℤ) (h x : ℝ) (w : ℤ→ℝ)
    (hmass : ∑ k∈S,w k=1)
    (hlinear : ∑ k∈S,w k*((k:ℝ)*h)=x)
    (hsquare : ∑ k∈S,w k*((k:ℝ)*h)^2=x^2)
    (hnon : ∀ k : ℤ, x≠(k:ℝ)*h) : ∃ k ∈ S,w k<0 := by
  by_contra! hneg
  let v (k : ℤ) := if k∈S then w k else 0
  have hv0 : Summable v := summable_of_ne_finset_zero (s:=S) (fun k hk => by simp [v,hk])
  have hv1 : Summable (fun k => v k*((k:ℝ)*h)) :=
    summable_of_ne_finset_zero (s:=S) (fun k hk => by simp [v,hk])
  have hv2 : Summable (fun k => v k*((k:ℝ)*h)^2) :=
    summable_of_ne_finset_zero (s:=S) (fun k hk => by simp [v,hk])
  have hm : ∑' k,v k=1 := by
    rw [tsum_eq_sum (s:=S) (fun k hk => by simp [v,hk])]
    exact (Finset.sum_congr rfl (fun k hk => by simp [v,hk])).trans hmass
  have hl : ∑' k,v k*((k:ℝ)*h)=x := by
    rw [tsum_eq_sum (s:=S) (fun k hk => by simp [v,hk])]
    exact (Finset.sum_congr rfl (fun k hk => by simp [v,hk])).trans hlinear
  have hq : ∑' k,v k*((k:ℝ)*h)^2=x^2 := by
    rw [tsum_eq_sum (s:=S) (fun k hk => by simp [v,hk])]
    exact (Finset.sum_congr rfl (fun k hk => by simp [v,hk])).trans hsquare
  have hn (k : ℤ) : 0≤v k := by
    dsimp [v]
    split
    · exact hneg k ‹_›
    · norm_num
  have hh := (positive_sampling_variance h x v hv0 hv1 hv2 hn hm hl hnon).2
  rw [hq,sub_self] at hh
  exact (lt_irrefl _ hh)

def splineDifference (h : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  f (x+h)-2*f x+f (x-h)

def splineCorrection (n : ℕ) (y : ℤ→ℝ) (k : ℤ) : ℝ :=
  y k-((n:ℝ)+1)/24*(y (k+1)-2*y k+y (k-1))

def splineCorrectedData (n : ℕ) (y : ℤ→ℝ) (t : ℝ) : ℝ :=
  splineData n (splineCorrection n y) t

def splineCorrectedQ (n : ℕ) (h : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  splineQ n h (fun z => f z-((n:ℝ)+1)/24*splineDifference h f z) x

theorem spline_correction_row (n : ℕ) (y : ℤ→ℝ) (k : ℤ) :
    splineCorrection n y k=(1+((n:ℝ)+1)/12)*y k-((n:ℝ)+1)/24*y (k-1)-
      ((n:ℝ)+1)/24*y (k+1) := by
  unfold splineCorrection
  ring

/-- Math Workspace anchor: h-ab9b56cbe579b847
实际中心二阶差分与修正算子 Q̃_h=Q_h(f−mΔ²_h f/24)，格点行系数 (1+m/12,−m/24,−m/24)，新增范围各延一格。 -/
theorem spline_correctedQ_data (n : ℕ) (h : ℝ) (f : ℝ→ℝ) (x : ℝ) :
    splineCorrectedQ n h f x=splineCorrectedData n (fun k => f ((k:ℝ)*h)) (x/h) := by
  unfold splineCorrectedQ splineQ splineCorrectedData
  congr 1
  funext k
  simp only [splineCorrection,splineDifference,Int.cast_add,Int.cast_sub,Int.cast_one]
  rw [show ((k:ℝ)+1)*h=k*h+h by ring,show ((k:ℝ)-1)*h=k*h-h by ring]

theorem spline_correction_sub (n : ℕ) (y z : ℤ→ℝ) :
    splineCorrection n (y-z)=splineCorrection n y-splineCorrection n z := by
  funext k
  simp [splineCorrection]
  ring

theorem spline_corrected_data_sub (n : ℕ) (y z : ℤ→ℝ) (t : ℝ) :
    splineCorrectedData n (y-z) t=splineCorrectedData n y t-splineCorrectedData n z t := by
  rw [splineCorrectedData,spline_correction_sub,spline_data_sub]
  rfl

theorem spline_correctedQ_sub (n : ℕ) (h : ℝ) (f g : ℝ→ℝ) (x : ℝ) :
    splineCorrectedQ n h (f-g) x=splineCorrectedQ n h f x-splineCorrectedQ n h g x := by
  simp only [spline_correctedQ_data]
  exact spline_corrected_data_sub n _ _ _

def splineCubic (a b c d : ℝ) (x : ℝ) : ℝ := a+b*x+c*x^2+d*x^3

theorem spline_Q_cubic_formula (n : ℕ) (h x a b c d : ℝ) (hh : h≠0) :
    splineQ (n+3) h (splineCubic a b c d) x=
      splineCubic a b c d x+((n:ℝ)+4)*h^2/24*(2*c+6*d*x) := by
  have he : splineCubic a b c d =
      ((fun _ : ℝ => a)+(fun z => b*id z)+(fun z => c*z^2)+(fun z => d*z^3)) := rfl
  rw [he,spline_Q_add,spline_Q_add,spline_Q_add,spline_Q_const,spline_Q_const_mul,
    spline_Q_linear (n+2) h x hh,spline_Q_const_mul,spline_Q_square (n+1) h x hh,
    spline_Q_const_mul,spline_Q_cube n h x hh]
  simp only [Pi.add_apply,id_eq,Nat.cast_add,Nat.cast_one]
  ring

theorem spline_difference_cubic (h x a b c d : ℝ) :
    splineDifference h (splineCubic a b c d) x=h^2*(2*c+6*d*x) := by
  unfold splineDifference splineCubic
  ring

theorem spline_corrected_cubic (n : ℕ) (h x a b c d : ℝ) (hh : h≠0) :
    splineCorrectedQ (n+3) h (splineCubic a b c d) x=splineCubic a b c d x := by
  unfold splineCorrectedQ
  change splineQ (n+3) h (splineCubic a b c d-
    (fun z => ((↑(n+3):ℝ)+1)/24*splineDifference h (splineCubic a b c d) z)) x=_
  have he : (fun z => ((↑(n+3):ℝ)+1)/24*splineDifference h (splineCubic a b c d) z)=
    (fun z => (((n:ℝ)+4)*h^2/24*(6*d))*z+((n:ℝ)+4)*h^2/24*(2*c)) := by
    funext z
    rw [spline_difference_cubic]
    push_cast
    ring
  rw [spline_Q_sub,he,spline_Q_cubic_formula n h x _ _ _ _ hh,spline_Q_affine (n+2) h x _ _ hh]
  ring

theorem spline_polynomial_cubic (p : ℝ[X]) (hp : p.natDegree≤3) :
    (fun x => p.eval x)=splineCubic (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) := by
  funext x
  have he := p.as_sum_range_C_mul_X_pow' (n:=4) (by omega)
  conv_lhs => rw [he,Polynomial.eval_finset_sum]
  simp [splineCubic,Finset.sum_range_succ]

theorem spline_polynomial_second_derivative (p : ℝ[X]) (hp : p.natDegree≤3) (x : ℝ) :
    (derivative (derivative p)).eval x=2*p.coeff 2+6*p.coeff 3*x := by
  have he := p.as_sum_range_C_mul_X_pow' (n:=4) (by omega)
  conv_lhs => rw [he]
  simp [Finset.sum_range_succ,Polynomial.derivative_add,Polynomial.derivative_pow]
  ring

theorem spline_Q_polynomial (n : ℕ) (h x : ℝ) (hh : h≠0) (p : ℝ[X]) (hp : p.natDegree≤3) :
    splineQ (n+3) h (fun z => p.eval z) x=p.eval x+((n:ℝ)+4)*h^2/24*(derivative (derivative p)).eval x := by
  rw [spline_polynomial_cubic p hp,spline_Q_cubic_formula n h x _ _ _ _ hh,spline_polynomial_second_derivative p hp]
  congr 1
  exact (congrFun (spline_polynomial_cubic p hp) x).symm

theorem spline_difference_polynomial (h x : ℝ) (p : ℝ[X]) (hp : p.natDegree≤3) :
    splineDifference h (fun z => p.eval z) x=h^2*(derivative (derivative p)).eval x := by
  rw [spline_polynomial_cubic p hp,spline_difference_cubic,spline_polynomial_second_derivative p hp]

theorem spline_corrected_polynomial (n : ℕ) (h x : ℝ) (hh : h≠0) (p : ℝ[X]) (hp : p.natDegree≤3) :
    splineCorrectedQ (n+3) h (fun z => p.eval z) x=p.eval x := by
  rw [spline_polynomial_cubic p hp,spline_corrected_cubic n h x _ _ _ _ hh]
  exact (congrFun (spline_polynomial_cubic p hp) x).symm

def splineCorrectedWeight (n : ℕ) (t : ℝ) (k : ℤ) : ℝ :=
  (1+((n:ℝ)+1)/12)*centeredSpline n (t-k)-
    ((n:ℝ)+1)/24*(centeredSpline n (t-k+1)+centeredSpline n (t-k-1))

theorem spline_shift_left_sum (n : ℕ) (y : ℤ→ℝ) (t : ℝ) :
    splineData n (fun k => y (k-1)) t=∑' k : ℤ,y k*centeredSpline n (t-k-1) := by
  unfold splineData
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun k => y (k-1)*centeredSpline n (t-k))]
  congr 1
  funext k
  change y (k+1-1)*centeredSpline n (t-((k+1:ℤ):ℝ))=_
  rw [add_sub_cancel_right,Int.cast_add,Int.cast_one,show t-((k:ℝ)+1)=t-k-1 by ring]

theorem spline_shift_right_sum (n : ℕ) (y : ℤ→ℝ) (t : ℝ) :
    splineData n (fun k => y (k+1)) t=∑' k : ℤ,y k*centeredSpline n (t-k+1) := by
  unfold splineData
  rw [← (Equiv.addRight (-1:ℤ)).tsum_eq (fun k => y (k+1)*centeredSpline n (t-k))]
  congr 1
  funext k
  change y (k+(-1)+1)*centeredSpline n (t-((k+(-1):ℤ):ℝ))=_
  rw [show k+(-1)+1=k by ring,Int.cast_add,Int.cast_neg,Int.cast_one,show t-((k:ℝ)+(-1))=t-k+1 by ring]

theorem spline_shift_left_summable (n : ℕ) (y : ℤ→ℝ) (t : ℝ) :
    Summable (fun k : ℤ => y k*centeredSpline n (t-k-1)) := by
  have hh := (spline_data_summable n (fun k => y (k-1)) t).comp_injective
    (Equiv.addRight (1:ℤ)).injective
  apply hh.congr
  intro k
  change y (k+1-1)*centeredSpline n (t-((k+1:ℤ):ℝ))=_
  rw [add_sub_cancel_right,Int.cast_add,Int.cast_one,show t-((k:ℝ)+1)=t-k-1 by ring]

theorem spline_shift_right_summable (n : ℕ) (y : ℤ→ℝ) (t : ℝ) :
    Summable (fun k : ℤ => y k*centeredSpline n (t-k+1)) := by
  have hh := (spline_data_summable n (fun k => y (k+1)) t).comp_injective
    (Equiv.addRight (-1:ℤ)).injective
  apply hh.congr
  intro k
  change y (k+(-1)+1)*centeredSpline n (t-((k+(-1):ℤ):ℝ))=_
  rw [show k+(-1)+1=k by ring,Int.cast_add,Int.cast_neg,Int.cast_one,show t-((k:ℝ)+(-1))=t-k+1 by ring]

theorem spline_corrected_data_weights (n : ℕ) (y : ℤ→ℝ) (t : ℝ) :
    splineCorrectedData n y t=∑' k : ℤ,y k*splineCorrectedWeight n t k := by
  let A : ℝ := 1+((n:ℝ)+1)/12
  let c : ℝ := ((n:ℝ)+1)/24
  have he : splineCorrection n y=(A•y)-(c•fun k => y (k-1))-(c•fun k => y (k+1)) := by
    funext k
    exact spline_correction_row n y k
  rw [splineCorrectedData,he,spline_data_sub,spline_data_sub,spline_data_smul,spline_data_smul,spline_data_smul,
    spline_shift_left_sum,spline_shift_right_sum,splineData]
  have hu := (spline_data_summable n y t).mul_left A
  have hv := (spline_shift_left_summable n y t).mul_left c
  have hw := (spline_shift_right_summable n y t).mul_left c
  symm
  calc
    _ = (∑' k : ℤ, (A*(y k*centeredSpline n (t-k))-c*(y k*centeredSpline n (t-k-1))-
      c*(y k*centeredSpline n (t-k+1)))) := by
        congr 1
        funext k
        unfold splineCorrectedWeight A c
        ring
    _ = _ := by
      rw [(hu.sub hv).tsum_sub hw,hu.tsum_sub hv,tsum_mul_left,tsum_mul_left,tsum_mul_left]

theorem spline_corrected_weight_zero (n : ℕ) (t : ℝ) (k : ℤ)
    (hk : ((n:ℝ)+1)/2+1 < |t-(k:ℝ)|) : splineCorrectedWeight n t k=0 := by
  have hz : centeredSpline n (t-k)=0 := centered_spline_zero_outside n _ (by linarith)
  have h1 : ((n:ℝ)+1)/2 < |t-(k:ℝ)+1| := by
    have h := abs_add_le (t-(k:ℝ)+1) (-1)
    rw [show t-(k:ℝ)+1+(-1)=t-k by ring,abs_neg,abs_one] at h
    linarith
  have h2 : ((n:ℝ)+1)/2 < |t-(k:ℝ)-1| := by
    have h := abs_add_le (t-(k:ℝ)-1) 1
    rw [sub_add_cancel,abs_one] at h
    linarith
  rw [splineCorrectedWeight,hz,centered_spline_zero_outside n _ h1,centered_spline_zero_outside n _ h2]
  ring

theorem spline_corrected_weight_band (n : ℕ) (t : ℝ) (k : ℤ) (hk : k∉splineBand (n+1) t) :
    splineCorrectedWeight n t k=0 := by
  have hf := Int.floor_le t
  have hf' := Int.lt_floor_add_one t
  simp only [splineBand,Finset.mem_Icc,not_and_or,not_le] at hk
  apply spline_corrected_weight_zero
  rcases hk with hh|hh
  · have h' : (k:ℝ)<(⌊t⌋:ℝ)-((n:ℝ)+1)-2 := by exact_mod_cast hh
    rw [abs_of_nonneg (by linarith : 0≤t-k)]
    linarith
  · have h' : (⌊t⌋:ℝ)+((n:ℝ)+1)+2<(k:ℝ) := by exact_mod_cast hh
    rw [abs_of_nonpos (by linarith : t-k≤0)]
    linarith

/-- Math Workspace anchor: h-33b12180030386f3
合并后实际 l 格系数在 t−l=m/2+1/2 时严格负，m≥4；非纯形式上的负号。 -/
theorem spline_corrected_weight_negative (n : ℕ) (hn : 3≤n) (k : ℤ) :
    splineCorrectedWeight n ((k:ℝ)+((n:ℝ)+1)/2+1/2) k<0 := by
  let R : ℝ := ((n:ℝ)+1)/2
  have hR : 2≤R := by
    have h : (3:ℝ)≤n := by exact_mod_cast hn
    dsimp [R]
    linarith
  have h1 : centeredSpline n (R+1/2)=0 := centered_spline_zero_outside n _
    (by change R < |R+1/2|; rw [abs_of_nonneg (by linarith)]; linarith)
  have h2 : centeredSpline n (R+1/2+1)=0 := centered_spline_zero_outside n _
    (by change R < |R+1/2+1|; rw [abs_of_nonneg (by linarith)]; linarith)
  have h3 : 0<centeredSpline n (R+1/2-1) :=
    centered_spline_positive n _ (by change |R+1/2-1|<R; rw [abs_of_nonneg (by linarith)]; linarith)
  change splineCorrectedWeight n ((k:ℝ)+R+1/2) k<0
  rw [splineCorrectedWeight,show (k:ℝ)+R+1/2-k=R+1/2 by ring,h1,h2,mul_zero,zero_add,zero_sub]
  have hc : 0<((n:ℝ)+1)/24 := by positivity
  exact neg_neg_of_pos (mul_pos hc h3)

theorem spline_corrected_weight_abs_bound (n : ℕ) (t : ℝ) (k : ℤ) :
    |splineCorrectedWeight n t k|≤
      (1+((n:ℝ)+1)/12)*centeredSpline n (t-k)+
        ((n:ℝ)+1)/24*centeredSpline n (t-k+1)+((n:ℝ)+1)/24*centeredSpline n (t-k-1) := by
  unfold splineCorrectedWeight
  have hA : 0≤(1+((n:ℝ)+1)/12) := by positivity
  have hc : 0≤((n:ℝ)+1)/24 := by positivity
  have h0 := centered_spline_nonneg n (t-k)
  have h1 := centered_spline_nonneg n (t-k+1)
  have h2 := centered_spline_nonneg n (t-k-1)
  calc
    _ ≤ |(1+((n:ℝ)+1)/12)*centeredSpline n (t-k)|+
      |((n:ℝ)+1)/24*(centeredSpline n (t-k+1)+centeredSpline n (t-k-1))| := abs_sub _ _
    _ = _ := by rw [abs_of_nonneg (mul_nonneg hA h0),abs_of_nonneg (mul_nonneg hc (add_nonneg h1 h2))]; ring

theorem spline_corrected_weight_abs_summable (n : ℕ) (t : ℝ) :
    Summable (fun k : ℤ => |splineCorrectedWeight n t k|) :=
  summable_of_ne_finset_zero (s:=splineBand (n+1) t)
    (fun k hk => by rw [spline_corrected_weight_band n t k hk,abs_zero])

theorem spline_corrected_weights_bound (n : ℕ) (t : ℝ) :
    (∑' k : ℤ, |splineCorrectedWeight n t k|)≤1+((n:ℝ)+1)/6 := by
  let A : ℝ := 1+((n:ℝ)+1)/12
  let c : ℝ := ((n:ℝ)+1)/24
  have h0 : Summable (fun k : ℤ => centeredSpline n (t-k)) := by
    simpa using spline_data_summable n (fun _ => 1) t
  have h1 : Summable (fun k : ℤ => centeredSpline n (t-k+1)) := by
    simpa using spline_shift_right_summable n (fun _ => 1) t
  have h2 : Summable (fun k : ℤ => centeredSpline n (t-k-1)) := by
    simpa using spline_shift_left_summable n (fun _ => 1) t
  have hmass0 : (∑' k : ℤ,centeredSpline n (t-k))=1 := by
    simpa [splineData] using spline_data_const n 1 t
  have hmass1 : (∑' k : ℤ,centeredSpline n (t-k+1))=1 := by
    simpa using (spline_shift_right_sum n (fun _ => 1) t).symm.trans (spline_data_const n 1 t)
  have hmass2 : (∑' k : ℤ,centeredSpline n (t-k-1))=1 := by
    simpa using (spline_shift_left_sum n (fun _ => 1) t).symm.trans (spline_data_const n 1 t)
  calc
    _ ≤ (∑' k : ℤ, (A*centeredSpline n (t-k)+c*centeredSpline n (t-k+1)+c*centeredSpline n (t-k-1))) :=
      Summable.tsum_le_tsum (spline_corrected_weight_abs_bound n t) (spline_corrected_weight_abs_summable n t)
        (((h0.mul_left A).add (h1.mul_left c)).add (h2.mul_left c))
    _ = _ := by
      rw [((h0.mul_left A).add (h1.mul_left c)).tsum_add (h2.mul_left c),
        (h0.mul_left A).tsum_add (h1.mul_left c),tsum_mul_left,tsum_mul_left,tsum_mul_left,hmass0,hmass1,hmass2]
      unfold A c
      ring

theorem spline_corrected_data_local_bound (n : ℕ) (y : ℤ→ℝ) (t M : ℝ) (hM : 0≤M)
    (hy : ∀ k : ℤ, |t-(k:ℝ)|≤((n:ℝ)+1)/2+1 → |y k|≤M) :
    |splineCorrectedData n y t|≤(1+((n:ℝ)+1)/6)*M := by
  rw [spline_corrected_data_weights]
  have hs : Summable (fun k : ℤ => |y k*splineCorrectedWeight n t k|) :=
    summable_of_ne_finset_zero (s:=splineBand (n+1) t)
      (fun k hk => by rw [spline_corrected_weight_band n t k hk,mul_zero,abs_zero])
  have hn : Summable (fun k : ℤ => ‖y k*splineCorrectedWeight n t k‖) := by simpa [Real.norm_eq_abs] using hs
  have hterm (k : ℤ) : |y k*splineCorrectedWeight n t k|≤M*|splineCorrectedWeight n t k| := by
    rw [abs_mul]
    by_cases hk : |t-(k:ℝ)|≤((n:ℝ)+1)/2+1
    · exact mul_le_mul_of_nonneg_right (hy k hk) (abs_nonneg _)
    · rw [spline_corrected_weight_zero n t k (lt_of_not_ge hk),abs_zero,mul_zero,mul_zero]
  calc
    _ ≤ ∑' k : ℤ,|y k*splineCorrectedWeight n t k| := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℤ,M*|splineCorrectedWeight n t k| :=
      Summable.tsum_le_tsum hterm hs ((spline_corrected_weight_abs_summable n t).mul_left M)
    _ ≤ _ := by
      rw [tsum_mul_left,mul_comm M]
      exact mul_le_mul_of_nonneg_right (spline_corrected_weights_bound n t) hM

theorem spline_corrected_noise_bound (n : ℕ) (y z : ℤ→ℝ) (t η : ℝ) (hη : 0≤η)
    (hnoise : ∀ k, |y k-z k|≤η) :
    |splineCorrectedData n y t-splineCorrectedData n z t|≤(1+((n:ℝ)+1)/6)*η := by
  rw [← spline_corrected_data_sub]
  exact spline_corrected_data_local_bound n (y-z) t η hη (fun k _ => hnoise k)

/-- Math Workspace anchor: h-ecef412e5d4f3110
m≥4 任意真实次数≤3 多项式修正重现，任意真实 C⁴ 且四阶导数有界时一致四阶误差≤(1+m/6)(m/2+1)^4 h^4||f⁽⁴⁾||∞/24；任意点噪声增益≤1+m/6。 -/
theorem spline_corrected_fourth_error (n : ℕ) (h x M : ℝ) (hh : 0<h)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 4 f) (hM : ∀ z, |iteratedDeriv 4 f z|≤M) :
    |splineCorrectedQ (n+3) h f x-f x|≤
      (1+((n:ℝ)+4)/6)*(((n:ℝ)+4)/2+1)^4/24*h^4*M := by
  let p := splineTaylorPoly 3 f x
  let R : ℝ→ℝ := f-(fun z => p.eval z)
  let D : ℝ := (((n:ℝ)+4)/2+1)*h
  have hnon : 0≤M := (abs_nonneg _).trans (hM x)
  have hD : 0≤D := by dsimp [D]; positivity
  have hr (k : ℤ) (hk : |x/h-(k:ℝ)|≤((↑(n+3):ℝ)+1)/2+1) :
      |R ((k:ℝ)*h)|≤M*D^4/24 := by
    have hdist : |(k:ℝ)*h-x|≤D := by
      have he : x-(k:ℝ)*h=h*(x/h-(k:ℝ)) := by field_simp
      rw [abs_sub_comm,he,abs_mul,abs_of_pos hh]
      dsimp [D]
      push_cast at hk
      nlinarith
    have he := spline_taylor_bound 3 f x ((k:ℝ)*h) M (by simpa using hf) hM
    calc
      _ ≤ M*|(k:ℝ)*h-x|^4/24 := by simpa [R,p] using he
      _ ≤ _ := by gcongr
  have he : splineCorrectedQ (n+3) h R x=splineCorrectedQ (n+3) h f x-f x := by
    change splineCorrectedQ (n+3) h (f-(fun z => p.eval z)) x=_
    rw [spline_correctedQ_sub,spline_corrected_polynomial n h x hh.ne' p (spline_taylor_degree 3 f x)]
    change splineCorrectedQ (n+3) h f x-(splineTaylorPoly 3 f x).eval x=_
    rw [spline_taylor_eval_self]
  rw [← he,spline_correctedQ_data]
  have hb := spline_corrected_data_local_bound (n+3) (fun k => R ((k:ℝ)*h)) (x/h)
    (M*D^4/24) (by positivity) hr
  apply hb.trans_eq
  unfold D
  push_cast
  ring

/-- Math Workspace anchor: h-5748b9160ae79de4
m=4，Q_h(x²)=x²+h²/3、Q_h(x³)=x³+h²x；实际中心二阶差分分别2h²、6h²x，修正精确重现。 -/
theorem spline_ex20_01 (h x : ℝ) (hh : 0<h) :
    splineQ 3 h (fun z => z^2) x=x^2+h^2/3 ∧
      splineQ 3 h (fun z => z^3) x=x^3+h^2*x ∧
      splineCorrectedQ 3 h (fun z => z^2) x=x^2 ∧
      splineCorrectedQ 3 h (fun z => z^3) x=x^3 := by
  refine ⟨?_,?_,?_,?_⟩
  · have hq := spline_Q_square 1 h x hh.ne'
    push_cast at hq
    linarith
  · have hq := spline_Q_cube 0 h x hh.ne'
    rw [hq]
    push_cast
    ring
  · have hq := spline_corrected_cubic 0 h x 0 0 1 0 hh.ne'
    have he : splineCubic 0 0 1 0=(fun z => z^2) := by funext z; simp [splineCubic]
    rw [he] at hq
    exact hq
  · have hq := spline_corrected_cubic 0 h x 0 0 0 1 hh.ne'
    have he : splineCubic 0 0 0 1=(fun z => z^3) := by funext z; simp [splineCubic]
    rw [he] at hq
    exact hq

theorem spline_four_int (k : ℤ) :
    centeredSpline 3 k=if k=0 then 2/3 else if k=-1 ∨ k=1 then 1/6 else 0 := by
  by_cases h0 : k=0
  · subst k
    norm_num [centered_four_values.1]
  · by_cases h1 : k=-1 ∨ k=1
    · rw [if_neg h0,if_pos h1]
      rcases h1 with rfl|rfl
      · simpa using centered_four_integer_weights.1
      · simpa using centered_four_integer_weights.2.2.1
    · rw [if_neg h0,if_neg h1]
      exact centered_four_integer_weights.2.2.2 k (by simp; omega)

def splineFiveBand : Finset ℤ := {-2,-1,0,1,2}

def splineFiveWeight (k : ℤ) : ℝ :=
  if k=0 then 5/6 else if k= -1 ∨ k=1 then 1/9
  else if k= -2 ∨ k=2 then -1/36 else 0

theorem spline_four_corrected_weight (k : ℤ) :
    splineCorrectedWeight 3 0 k=splineFiveWeight k := by
  rw [splineCorrectedWeight]
  simp only [Nat.cast_ofNat,zero_sub]
  rw [← Int.cast_neg,show ((-k:ℤ):ℝ)+1=((-k+1:ℤ):ℝ) by push_cast; ring,
    show ((-k:ℤ):ℝ)-1=((-k-1:ℤ):ℝ) by push_cast; ring]
  simp_rw [spline_four_int]
  unfold splineFiveWeight
  by_cases hk : -2≤k ∧ k≤2
  · have hk' : k= -2 ∨ k= -1 ∨ k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hk' with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · have h0 : -k≠0 := by omega
    have h1 : ¬(-k= -1 ∨ -k=1) := by omega
    have h2 : -k+1≠0 := by omega
    have h3 : ¬(-k+1= -1 ∨ -k+1=1) := by omega
    have h4 : -k-1≠0 := by omega
    have h5 : ¬(-k-1= -1 ∨ -k-1=1) := by omega
    rw [if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,
      if_neg (by omega : k≠0),if_neg (by omega : ¬(k= -1 ∨ k=1)),if_neg (by omega : ¬(k= -2 ∨ k=2))]
    norm_num

theorem spline_five_weight_outside (k : ℤ) (hk : k∉splineFiveBand) : splineFiveWeight k=0 := by
  simp only [splineFiveBand,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  rw [splineFiveWeight,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem spline_four_row_sum (y : ℤ→ℝ) :
    splineCorrectedData 3 y 0=∑ k∈splineFiveBand,y k*splineFiveWeight k := by
  rw [spline_corrected_data_weights]
  simp_rw [spline_four_corrected_weight]
  exact tsum_eq_sum (fun k hk => by rw [spline_five_weight_outside k hk,mul_zero])

theorem spline_four_row (y : ℤ→ℝ) :
    splineCorrectedData 3 y 0= -y (-2)/36+y (-1)/9+5*y 0/6+y 1/9-y 2/36 := by
  rw [spline_four_row_sum,splineFiveBand]
  simp only [Finset.sum_insert (by decide : (-2:ℤ)∉({-1,0,1,2}:Finset ℤ)),
    Finset.sum_insert (by decide : (-1:ℤ)∉({0,1,2}:Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ)∉({1,2}:Finset ℤ)),
    Finset.sum_pair (by decide : (1:ℤ)≠2)]
  norm_num [splineFiveWeight]
  ring

/-- Math Workspace anchor: h-0f135e82784350a2
m=4,x=0 实际合并五点权重（−1/36,1/9,5/6,1/9,−1/36），和1、二阶矩0、绝对值和10/9。 -/
theorem spline_ex20_02 (h : ℝ) :
    (∑ k∈splineFiveBand,splineFiveWeight k)=1 ∧
      (∑ k∈splineFiveBand,splineFiveWeight k*((k:ℝ)*h)^2)=0 ∧
      (∑ k∈splineFiveBand,|splineFiveWeight k|)=10/9 := by
  simp only [splineFiveBand,Finset.sum_insert (by decide : (-2:ℤ)∉({-1,0,1,2}:Finset ℤ)),
    Finset.sum_insert (by decide : (-1:ℤ)∉({0,1,2}:Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ)∉({1,2}:Finset ℤ)),
    Finset.sum_pair (by decide : (1:ℤ)≠2)]
  norm_num [splineFiveWeight]
  ring

theorem spline_ex20_04_single (y : ℤ→ℝ) (η : ℝ) :
    splineCorrectedData 3 (fun k => y k + (if k=2 then η else 0)) 0-
      splineCorrectedData 3 y 0= -η/36 := by
  rw [spline_four_row,spline_four_row]
  norm_num
  ring

theorem spline_ex20_04_bound (e : ℤ→ℝ) (η : ℝ) (_hη : 0≤η)
    (he : ∀ k∈splineFiveBand, |e k|≤η) :
    |splineCorrectedData 3 e 0|≤(10/9)*η := by
  rw [spline_four_row_sum]
  calc
    _ ≤ ∑ k∈splineFiveBand,|e k*splineFiveWeight k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈splineFiveBand,η*|splineFiveWeight k| := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (he k hk) (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,(spline_ex20_02 1).2.2]; ring

def splineFiveExtremal (η : ℝ) (k : ℤ) : ℝ :=
  if splineFiveWeight k<0 then -η else η

/-- Math Workspace anchor: h-fe41efa612c5c7c2
仅 2h 读数增 η，输出减少 η/36；五点独立绝对误差≤η 时最大幅度恰 10η/9，正负极值均可达。 -/
theorem spline_ex20_04_attain (η : ℝ) (hη : 0≤η) :
    (∀ k∈splineFiveBand, |splineFiveExtremal η k|≤η) ∧
    splineCorrectedData 3 (splineFiveExtremal η) 0=(10/9)*η ∧
    splineCorrectedData 3 (fun k => -splineFiveExtremal η k) 0= -(10/9)*η := by
  refine ⟨?_,?_,?_⟩
  · intro k _
    unfold splineFiveExtremal
    split <;> simp [abs_of_nonneg hη]
  · rw [spline_four_row]
    norm_num [splineFiveExtremal,splineFiveWeight]
    ring
  · rw [spline_four_row]
    norm_num [splineFiveExtremal,splineFiveWeight]
    ring

theorem spline_ex20_05_quartic (h : ℝ) (_hh : 0<h) :
    splineCorrectedQ 3 h (fun z => z^4) 0= -(2/3)*h^4 := by
  rw [spline_correctedQ_data,zero_div,spline_four_row]
  norm_num
  ring

theorem spline_ex20_05_local (f : ℝ→ℝ) (r h : ℝ) (hr : 0<r) (hh : 0<h) (hsmall : 2*h≤r)
    (he : ∀ z, |z|≤r → f z=z^4) :
    splineCorrectedQ 3 h f 0-f 0= -(2/3)*h^4 := by
  rw [spline_correctedQ_data,zero_div,spline_four_row]
  have h0 : f 0=0 := by simpa using he 0 (by simp [hr.le])
  norm_num
  rw [he (-(2*h)) (by rw [abs_neg,abs_of_nonneg (by positivity)]; exact hsmall),
    he (-h) (by rw [abs_neg,abs_of_pos hh]; linarith),
    he h (by rw [abs_of_pos hh]; linarith),
    he (2*h) (by rw [abs_of_nonneg (by positivity)]; exact hsmall),h0]
  ring

def splineQuarticBump : ℝ→ℝ :=
  fun x => (default : ContDiffBump (0:ℝ)) x*x^4

theorem spline_quartic_bump_local (x : ℝ) (hx : |x|≤1) : splineQuarticBump x=x^4 := by
  unfold splineQuarticBump
  have he : (default : ContDiffBump (0:ℝ)) x=1 :=
    (default : ContDiffBump (0:ℝ)).one_of_mem_closedBall (by
      change dist x 0≤1
      simpa [Real.dist_eq] using hx)
  rw [he,one_mul]

theorem spline_quartic_bump_smooth : ContDiff ℝ 4 splineQuarticBump := by
  unfold splineQuarticBump
  exact ((default : ContDiffBump (0:ℝ)).contDiff).mul (contDiff_id.pow 4)

theorem spline_quartic_bump_compact : HasCompactSupport splineQuarticBump :=
  (default : ContDiffBump (0:ℝ)).hasCompactSupport.mul_right

theorem spline_quartic_bump_bounded_derivative : ∃ M : ℝ, ∀ x, |iteratedDeriv 4 splineQuarticBump x|≤M := by
  have h (n : ℕ) : HasCompactSupport (iteratedDeriv n splineQuarticBump) := by
    induction n with
    | zero => exact spline_quartic_bump_compact
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  obtain ⟨M,hM⟩ := (h 4).exists_bound_of_continuous (spline_quartic_bump_smooth.continuous_iteratedDeriv 4 le_rfl)
  exact ⟨M,fun x => by simpa [Real.norm_eq_abs] using hM x⟩

theorem spline_ex20_05_no_higher (f : ℝ→ℝ) (r ε : ℝ) (hr : 0<r) (hε : 0<ε)
    (he : ∀ z, |z|≤r → f z=z^4) :
    ¬∃ C δ : ℝ, 0<δ ∧ ∀ h : ℝ, 0<h → h<δ →
      |splineCorrectedQ 3 h f 0-f 0|≤C*h^(4+ε) := by
  rintro ⟨C,δ,hδ,hbound⟩
  let B := max C 1
  have hB : 0<B := (zero_lt_one : (0:ℝ)<1).trans_le (le_max_right _ _)
  have hθ : 0<(2/3:ℝ)/B := by positivity
  have hc := Metric.continuousAt_iff.mp (Real.continuousAt_rpow_const 0 ε (Or.inr hε.le))
  obtain ⟨δ',hδ',hcont⟩ := hc ((2/3:ℝ)/B) hθ
  let h := min (min δ δ') (r/2)/2
  have hh : 0<h := by dsimp [h]; positivity
  have ha : h<δ := by
    have hle : min (min δ δ') (r/2)≤δ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [h] at *
    linarith
  have hb : h<δ' := by
    have hle : min (min δ δ') (r/2)≤δ' := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [h] at *
    linarith
  have hsmall : 2*h≤r := by
    dsimp [h]
    have hm := min_le_right (min δ δ') (r/2)
    linarith
  have hdist : dist h 0<δ' := by simpa [Real.dist_eq,abs_of_pos hh] using hb
  have hh' := hcont hdist
  change dist (h^ε) ((0:ℝ)^ε)<_ at hh'
  rw [Real.zero_rpow hε.ne',Real.dist_eq,sub_zero,abs_of_nonneg (Real.rpow_nonneg hh.le _)] at hh'
  have habs : |splineCorrectedQ 3 h f 0-f 0|=(2/3)*h^4 := by
    rw [spline_ex20_05_local f r h hr hh hsmall he,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
  have hineq := hbound h hh ha
  rw [habs,Real.rpow_add hh,show h^(4:ℝ)=h^(4:ℕ) by exact Real.rpow_natCast h 4] at hineq
  have hineq' : (2/3:ℝ)≤C*h^ε :=
    le_of_mul_le_mul_right (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hineq) (pow_pos hh 4)
  have hlt : C*h^ε < 2/3 := calc
    _ ≤ B*h^ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh.le _)
    _ < _ := by rw [mul_comm B]; exact (lt_div_iff₀ hB).mp hh' 
  exact (not_lt_of_ge hineq') hlt

/-- Math Workspace anchor: h-db64ed88c84f7902
四阶核修正 x⁴ 在0的实际误差 −2h⁴/3；任意局部等于 x⁴ 的函数对 h≤r/2 真实同误差，固定 C⁴ 紧支撑且四阶导有界反例对任意 ε>0 不可能有统一 O(h^(4+ε))。 -/
theorem spline_ex20_05_fixed_counterexample (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ 4 splineQuarticBump ∧ HasCompactSupport splineQuarticBump ∧
    (∃ M : ℝ, ∀ x, |iteratedDeriv 4 splineQuarticBump x|≤M) ∧
    ¬∃ C δ : ℝ, 0<δ ∧ ∀ h : ℝ, 0<h → h<δ →
      |splineCorrectedQ 3 h splineQuarticBump 0-splineQuarticBump 0|≤C*h^(4+ε) :=
  ⟨spline_quartic_bump_smooth,spline_quartic_bump_compact,spline_quartic_bump_bounded_derivative,
    spline_ex20_05_no_higher splineQuarticBump 1 ε (by norm_num) hε spline_quartic_bump_local⟩

theorem spline_corrected_local (n : ℕ) (y z : ℤ→ℝ) (t : ℝ)
    (he : ∀ k : ℤ, |t-(k:ℝ)|≤((n:ℝ)+1)/2+1 → y k=z k) :
    splineCorrectedData n y t=splineCorrectedData n z t := by
  rw [spline_corrected_data_weights,spline_corrected_data_weights]
  congr 1
  funext k
  by_cases hk : |t-(k:ℝ)|≤((n:ℝ)+1)/2+1
  · rw [he k hk]
  · rw [spline_corrected_weight_zero n t k (lt_of_not_ge hk),mul_zero,mul_zero]

def splineSupAbs (f : ℝ→ℝ) : ℝ := sSup (Set.range (fun x => |f x|))

theorem spline_sup_abs_le (f : ℝ→ℝ) (M : ℝ) (h : ∀ x, |f x|≤M) :
    splineSupAbs f≤M := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact h x

theorem spline_Q_sup_bound (n : ℕ) (h : ℝ) (f : ℝ→ℝ)
    (hf : BddAbove (Set.range (fun x : ℝ => |f x|))) :
    splineSupAbs (splineQ n h f)≤splineSupAbs f :=
  spline_sup_abs_le _ _ (fun x => spline_Q_bound n h f x _ (fun z => le_csSup hf ⟨z,rfl⟩))

theorem spline_Q_second_sup (n : ℕ) (h M : ℝ) (hh : 0<h) (f : ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (hM : ∀ z, |iteratedDeriv 2 f z|≤M) :
    splineSupAbs (fun x => splineQ (n+2) h f x-f x)≤((n:ℝ)+3)*h^2*M/24 :=
  spline_sup_abs_le _ _ (fun x => spline_Q_second_error n h x M hh f hf hM)

theorem spline_corrected_fourth_sup (n : ℕ) (h M : ℝ) (hh : 0<h) (f : ℝ→ℝ)
    (hf : ContDiff ℝ 4 f) (hM : ∀ z, |iteratedDeriv 4 f z|≤M) :
    splineSupAbs (fun x => splineCorrectedQ (n+3) h f x-f x)≤
      (1+((n:ℝ)+4)/6)*(((n:ℝ)+4)/2+1)^4/24*h^4*M :=
  spline_sup_abs_le _ _ (fun x => spline_corrected_fourth_error n h x M hh f hf hM)

theorem spline_Q_not_interpolation (n : ℕ) (h : ℝ) (hh : 0<h) :
    0<splineQ (n+2) h (fun x => x^2) 0 := by
  rw [spline_Q_square n h 0 hh.ne']
  positivity

theorem spline_polynomial_deriv_bridge (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv 2 (fun z => p.eval z) x=(derivative (derivative p)).eval x := by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have he : deriv (fun z => p.eval z)=fun z => p.derivative.eval z :=
    funext (fun z => p.deriv (x:=z))
  rw [he]
  exact p.derivative.deriv (x:=x)

theorem spline_Q_polynomial_analytic (n : ℕ) (h x : ℝ) (hh : h≠0) (p : ℝ[X]) (hp : p.natDegree≤3) :
    splineQ (n+3) h (fun z => p.eval z) x=p.eval x+((n:ℝ)+4)*h^2/24*iteratedDeriv 2 (fun z => p.eval z) x := by
  rw [spline_Q_polynomial n h x hh p hp,spline_polynomial_deriv_bridge]

theorem spline_ex20_01_difference (h x : ℝ) :
    splineDifference h (fun z => z^2) x=2*h^2 ∧ splineDifference h (fun z => z^3) x=6*h^2*x := by
  constructor <;> (unfold splineDifference; ring)

theorem spline_Q_second_norm (n : ℕ) (h : ℝ) (hh : 0<h) (f : ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (hb : BddAbove (Set.range (fun z : ℝ => |iteratedDeriv 2 f z|))) :
    splineSupAbs (fun x => splineQ (n+2) h f x-f x)≤((n:ℝ)+3)*h^2*splineSupAbs (iteratedDeriv 2 f)/24 :=
  spline_Q_second_sup n h _ hh f hf (fun z => le_csSup hb ⟨z,rfl⟩)

theorem spline_corrected_fourth_norm (n : ℕ) (h : ℝ) (hh : 0<h) (f : ℝ→ℝ)
    (hf : ContDiff ℝ 4 f) (hb : BddAbove (Set.range (fun z : ℝ => |iteratedDeriv 4 f z|))) :
    splineSupAbs (fun x => splineCorrectedQ (n+3) h f x-f x)≤
      (1+((n:ℝ)+4)/6)*(((n:ℝ)+4)/2+1)^4/24*h^4*splineSupAbs (iteratedDeriv 4 f) :=
  spline_corrected_fourth_sup n h _ hh f hf (fun z => le_csSup hb ⟨z,rfl⟩)

theorem spline_corrected_Q_noise_sup (n : ℕ) (h η : ℝ) (f g : ℝ→ℝ) (hη : 0≤η)
    (hnoise : ∀ k : ℤ, |f ((k:ℝ)*h)-g ((k:ℝ)*h)|≤η) :
    splineSupAbs (fun x => splineCorrectedQ n h f x-splineCorrectedQ n h g x)≤(1+((n:ℝ)+1)/6)*η := by
  apply spline_sup_abs_le
  intro x
  simp only [spline_correctedQ_data]
  exact spline_corrected_noise_bound n _ _ _ η hη hnoise

end
end MathLibrary.ApproximationTheory
