import MathLibrary.DifferentialGeometry.ConstantCurvatureDensity
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.Matrix

namespace MathLibrary.DifferentialGeometry.ShapeTaylor
open Set Filter Matrix Asymptotics
open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise Asymptotics Real
open MathLibrary.DifferentialGeometry.MatrixRiccati
open MathLibrary.DifferentialGeometry.ConstantCurvatureDensity
noncomputable section
variable {n : ℕ}
abbrev nearZero : Filter ℝ := 𝓝[≠] (0:ℝ)

theorem matrix_bigO_entries {F : ℝ→Mat n} {g : ℝ→ℝ} {l : Filter ℝ} :
    F =O[l] g ↔ ∀ i j, (fun t => F t i j) =O[l] g := by
  have H : (fun (t : ℝ) (i j : Fin n) => F t i j) =O[l] g ↔
      ∀ i : Fin n, (fun (t : ℝ) (j : Fin n) => F t i j) =O[l] g :=
    isBigO_pi
  exact H.trans ⟨fun h i => isBigO_pi.mp (h i),fun h i => isBigO_pi.mpr (h i)⟩

theorem matrix_bigO_mul {F G : ℝ→Mat n} {f g : ℝ→ℝ} {l : Filter ℝ}
    (hf : F =O[l] f) (hg : G =O[l] g) :
    (fun t => F t*G t) =O[l] (fun t => f t*g t) := by
  apply matrix_bigO_entries.mpr
  intro i j
  exact IsBigO.sum (s:=Finset.univ) fun k _ =>
    (matrix_bigO_entries.mp hf i k).mul (matrix_bigO_entries.mp hg k j)

theorem matrix_bigO_trace {F : ℝ→Mat n} {g : ℝ→ℝ} {l : Filter ℝ} (hf : F =O[l] g) :
    (fun t => (F t).trace) =O[l] g :=
  IsBigO.sum (s:=Finset.univ) fun i _ => matrix_bigO_entries.mp hf i i

theorem pow_weaken {a b : ℕ} (h : a≤b) :
    (fun t : ℝ => t^b) =O[nearZero] (fun t => t^a) := by
  obtain hlt|rfl := lt_or_eq_of_le h
  · exact (isLittleO_pow_pow (𝕜:=ℝ) hlt).isBigO.mono nhdsWithin_le_nhds
  · exact isBigO_refl _ _

theorem monomial_bound (C : Mat n) (k : ℕ) (l : Filter ℝ) :
    (fun t : ℝ => t^k • C) =O[l] (fun t => t^k) := by
  simpa using (isBigO_refl (fun t : ℝ => t^k) l).smul
    (isBigO_const_one (F:=ℝ) C l)

theorem order_mul {F G : ℝ→Mat n} {a b : ℕ}
    (hF : F =O[nearZero] (fun t => t^a)) (hG : G =O[nearZero] (fun t => t^b)) :
    (fun t => F t*G t) =O[nearZero] (fun t => t^(a+b)) :=
  (matrix_bigO_mul hF hG).congr_right (fun t => (pow_add t a b).symm)

theorem order_shift {F : ℝ→Mat n} {k : ℕ}
    (h : F =O[nearZero] (fun t => t^(k+1))) :
    (fun t => t⁻¹ • F t) =O[nearZero] (fun t => t^k) := by
  have H := (isBigO_refl (fun t : ℝ => t⁻¹) nearZero).smul h
  apply H.congr' EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t≠0 at ht
  change t⁻¹*t^(k+1)=t^k
  rw [pow_succ]
  field_simp

theorem quadratic_product (X : Mat n) :
    (1-X)*(1+X)-1=-(X*X) := by noncomm_ring

theorem cubic_product (X : Mat n) :
    (1-(3:ℝ) • X)*(1+X)-(1-(2:ℝ) • X)=-((3:ℝ) • (X*X)) := by
  calc
    _ = -(X*X+X*X+X*X) := by
      rw [show (3:ℝ) • X=X+X+X from by module,
        show (2:ℝ) • X=X+X from by module]
      noncomm_ring
    _ = _ := by module

theorem near_nonzero : ∀ᶠ t : ℝ in nearZero, t≠0 := self_mem_nhdsWithin

def normalized (A : ℝ→Mat n) (t : ℝ) : Mat n :=
  if t=0 then 1 else t⁻¹ • A t

theorem normalized_scale {A : ℝ→Mat n} {t : ℝ} (ht : t≠0) :
    t • normalized A t=A t := by
  rw [normalized,if_neg ht,smul_smul,mul_inv_cancel₀ ht,one_smul]

theorem normalized_expansion {A : ℝ→Mat n} (C : Mat n) {q : ℕ}
    (hA : (fun t => A t-(t • (1:Mat n)-t^3 • C)) =O[nearZero] (fun t => t^(q+1))) :
    (fun t => normalized A t-(1-t^2 • C)) =O[nearZero] (fun t => t^q) := by
  apply (order_shift hA).congr' ?_ EventuallyEq.rfl
  filter_upwards [near_nonzero] with t ht
  rw [smul_sub,smul_sub,smul_smul,smul_smul,normalized,if_neg ht,inv_mul_cancel₀ ht,one_smul]
  have h : t⁻¹*t^3=t^2 := by field_simp
  rw [h]

theorem normalized_near_one {A : ℝ→Mat n} (C : Mat n) {q : ℕ} (hq : 2≤q)
    (hA : (fun t => normalized A t-(1-t^2 • C)) =O[nearZero] (fun t => t^q)) :
    Tendsto (normalized A) nearZero (𝓝 (1:Mat n)) := by
  have H := (hA.trans (pow_weaken hq)).sub (monomial_bound C 2 nearZero)
  have HH : (fun t => normalized A t-1) =O[nearZero] (fun t => t^2) :=
    H.congr_left (fun t => by abel)
  have hp : Tendsto (fun t : ℝ => t^2) nearZero (𝓝 0) := by
    simpa using (((continuous_id : Continuous (fun t : ℝ => t)).pow 2).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_sub_nhds_zero_iff.mp (HH.trans_tendsto hp)

theorem normalized_inverse_bound {A : ℝ→Mat n}
    (hB : Tendsto (normalized A) nearZero (𝓝 (1:Mat n))) :
    (fun t => (normalized A t)⁻¹) =O[nearZero] (fun t => t^0) := by
  have hInv : ContinuousAt (fun B : Mat n => B⁻¹) 1 :=
    continuousAt_matrix_inv (1:Mat n) (by
      rw [Matrix.det_one,Ring.inverse_eq_inv']
      fun_prop (disch := norm_num))
  have ht : Tendsto (fun t => (normalized A t)⁻¹) nearZero (𝓝 (1:Mat n)) := by
    simpa using hInv.tendsto.comp hB
  simpa using isBigO_const_of_tendsto ht (one_ne_zero' ℝ)

theorem normalized_det_ne {A : ℝ→Mat n}
    (hB : Tendsto (normalized A) nearZero (𝓝 (1:Mat n))) :
    ∀ᶠ t in nearZero, (normalized A t).det≠0 := by
  have hd : Tendsto (fun t => (normalized A t).det) nearZero (𝓝 (1:ℝ)) := by
    simpa using continuous_id.matrix_det.continuousAt.tendsto.comp hB
  exact hd.eventually_ne one_ne_zero

theorem normalized_inverse_expansion {A : ℝ→Mat n} (C : Mat n) {q : ℕ} (hlo : 2≤q)
    (hhi : q≤4)
    (hB : (fun t => normalized A t-(1-t^2 • C)) =O[nearZero] (fun t => t^q)) :
    (fun t => (normalized A t)⁻¹-(1+t^2 • C)) =O[nearZero] (fun t => t^q) := by
  let B := normalized A
  let X : ℝ→Mat n := fun t => t^2 • C
  let P : ℝ→Mat n := fun t => 1-X t
  let Q : ℝ→Mat n := fun t => 1+X t
  have hX : X =O[nearZero] (fun t => t^2) := monomial_bound C 2 nearZero
  have h1 : (fun _ : ℝ => (1:Mat n)) =O[nearZero] (fun t => t^0) := by
    simpa using isBigO_const_one (F:=ℝ) (1:Mat n) nearZero
  have hQ : Q =O[nearZero] (fun t => t^0) :=
    h1.add (hX.trans (pow_weaken (by decide : 0≤2)))
  have hcross : (fun t => P t*Q t-1) =O[nearZero] (fun t => t^q) := by
    exact ((order_mul hX hX).neg_left.trans (pow_weaken hhi)).congr_left
      (fun t => (quadratic_product (X t)).symm)
  have hProd : (fun t => B t*Q t-1) =O[nearZero] (fun t => t^q) := by
    have hBQ := order_mul hB hQ
    rw [Nat.add_zero] at hBQ
    exact (hBQ.add hcross).congr_left (fun t => by change (B t-P t)*Q t+(P t*Q t-1)=B t*Q t-1; noncomm_ring)
  have hLim := normalized_near_one C hlo hB
  have hInv := normalized_inverse_bound hLim
  have he := normalized_det_ne hLim
  have H := order_mul hInv hProd
  rw [Nat.zero_add] at H
  apply H.neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with t ht
  change -((B t)⁻¹ * (B t*Q t-1)) = (B t)⁻¹-Q t
  rw [Matrix.mul_sub,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),Matrix.one_mul,Matrix.mul_one]
  abel

theorem shape_of_expansions {I : Set ℝ} (J : JacobiMatrix I n) (C : Mat n) {q : ℕ}
    (hlo : 2≤q) (hhi : q≤4)
    (hA : (fun t => J.A t-(t • (1:Mat n)-t^3 • C)) =O[nearZero] (fun t => t^(q+1)))
    (hV : (fun t => J.V t-(1-(3:ℝ) • (t^2 • C))) =O[nearZero] (fun t => t^q)) :
    (fun t => shape J t-(t⁻¹ • (1:Mat n)-t • ((2:ℝ) • C))) =O[nearZero] (fun t => t^(q-1)) := by
  let B := normalized J.A
  let X : ℝ→Mat n := fun t => t^2 • C
  let Q : ℝ→Mat n := fun t => 1+X t
  let W : ℝ→Mat n := fun t => 1-(3:ℝ) • X t
  let Y : ℝ→Mat n := fun t => 1-(2:ℝ) • X t
  have hB := normalized_expansion C hA
  have hLim := normalized_near_one C hlo hB
  have hInv := normalized_inverse_bound hLim
  have hInvE := normalized_inverse_expansion C hlo hhi hB
  have hX : X =O[nearZero] (fun t => t^2) := monomial_bound C 2 nearZero
  have h1 : (fun _ : ℝ => (1:Mat n)) =O[nearZero] (fun t => t^0) := by
    simpa using isBigO_const_one (F:=ℝ) (1:Mat n) nearZero
  have hW : W =O[nearZero] (fun t => t^0) :=
    h1.sub (((hX.const_smul_left (3:ℝ)).trans (pow_weaken (by decide : 0≤2))))
  have hcross : (fun t => W t*Q t-Y t) =O[nearZero] (fun t => t^q) := by
    apply (((order_mul hX hX).const_smul_left (3:ℝ)).neg_left.trans (pow_weaken hhi)).congr_left
    intro t
    change -((3:ℝ) • (X t*X t)) = W t*Q t-Y t
    exact (cubic_product (X t)).symm
  have h₁ := order_mul hV hInv
  have h₂ := order_mul hW hInvE
  rw [Nat.add_zero] at h₁
  rw [Nat.zero_add] at h₂
  have hprod : (fun t => J.V t*(B t)⁻¹-Y t) =O[nearZero] (fun t => t^q) :=
    ((h₁.add h₂).add hcross).congr_left (fun t => by dsimp [W,Q,Y,B,X]; noncomm_ring)
  have hq : q-1+1=q := Nat.sub_add_cancel (by omega)
  have he := normalized_det_ne hLim
  have hs : (fun t => t⁻¹ • (J.V t*(B t)⁻¹-Y t)) =O[nearZero] (fun t => t^(q-1)) :=
    order_shift (by simpa only [hq] using hprod)
  apply hs.congr' ?_ EventuallyEq.rfl
  filter_upwards [near_nonzero,he] with t ht hd
  have hAinv : (J.A t)⁻¹=t⁻¹ • (B t)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    calc
      (t⁻¹ • (B t)⁻¹)*J.A t=(t⁻¹ • (B t)⁻¹)*(t • B t) := by rw [normalized_scale ht]
      _ = 1 := by rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
          smul_smul,inv_mul_cancel₀ ht,one_smul]
  have hY : t⁻¹ • Y t=t⁻¹ • (1:Mat n)-t • ((2:ℝ) • C) := by
    dsimp [Y,X]
    rw [smul_sub,smul_smul,smul_smul,smul_smul]
    congr 1
    field_simp
  rw [smul_sub,hY,shape,hAinv,Matrix.mul_smul]

/-- A genuine local Taylor polynomial truncated one term before the
available smoothness has the corresponding big-O remainder, directly
from Mathlib's actual Taylor theorem. -/
theorem taylor_trunc_bound {I : Set ℝ} (F : ℝ→Mat n) {k : ℕ}
    (hI : IsOpen I) (hc : Convex ℝ I) (h0 : 0∈I)
    (hF : ContDiffOn ℝ (k+1:ℕ) F I) :
    (fun t => F t-taylorWithinEval F k I 0 t) =O[nearZero] (fun t => t^(k+1)) := by
  have H := taylor_isLittleO (n:=k+1) hc h0 hF
  rw [hI.nhdsWithin_eq h0] at H
  have H' : (fun t => F t-taylorWithinEval F (k+1) I 0 t) =O[nearZero] (fun t => t^(k+1)) := by
    simpa only [sub_zero] using H.isBigO.mono nhdsWithin_le_nhds
  let C := (((k+1:ℝ)*(Nat.factorial k : ℝ))⁻¹) • iteratedDerivWithin (k+1) F I 0
  have Hc := monomial_bound C (k+1) nearZero
  apply (H'.add Hc).congr_left
  intro t
  rw [taylorWithinEval_succ,sub_zero]
  dsimp [C]
  rw [smul_smul,mul_comm (t^(k+1))]
  abel

theorem derivativeA_eventual {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I) (h0 : 0∈I) :
    deriv J.A =ᶠ[𝓝 0] J.V := by
  filter_upwards [hI.mem_nhds h0] with t ht
  exact (J.dA t ht).deriv

theorem derivativeV_eventual {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I) (h0 : 0∈I) :
    deriv J.V =ᶠ[𝓝 0] fun t => -(J.R t*J.A t) := by
  filter_upwards [hI.mem_nhds h0] with t ht
  exact (J.dV t ht).deriv

theorem iterated_eventually_eq {F G : ℝ→Mat n} (h : F =ᶠ[𝓝 (0:ℝ)] G) (k : ℕ) :
    iteratedDeriv k F =ᶠ[𝓝 0] iteratedDeriv k G := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
      rw [iteratedDeriv_succ,iteratedDeriv_succ]
      exact ih.eventuallyEq_nhds.mono fun _ hh => hh.deriv_eq

theorem A_first {I : Set ℝ} (J : JacobiMatrix I n) (h0 : 0∈I) :
    iteratedDeriv 1 J.A 0=1 := by rw [iteratedDeriv_one,(J.dA 0 h0).deriv,J.initialV]

theorem V_first {I : Set ℝ} (J : JacobiMatrix I n) (h0 : 0∈I) :
    iteratedDeriv 1 J.V 0=0 := by rw [iteratedDeriv_one,(J.dV 0 h0).deriv,J.initialA,mul_zero,neg_zero]

theorem A_second {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I) (h0 : 0∈I) :
    iteratedDeriv 2 J.A 0=0 := by
  rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ']
  exact ((iterated_eventually_eq (derivativeA_eventual J hI h0) 1).eq_of_nhds).trans (V_first J h0)

theorem V_second {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I) (h0 : 0∈I)
    (hR : DifferentiableAt ℝ J.R 0) : iteratedDeriv 2 J.V 0= -J.R 0 := by
  rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one,
    (derivativeV_eventual J hI h0).deriv_eq]
  have h := (matrixMul_hasDerivAt hR.hasDerivAt (J.dA 0 h0)).neg
  change HasDerivAt (fun t => -(J.R t*J.A t)) _ 0 at h
  rw [h.deriv,J.initialA,J.initialV,mul_zero,mul_one,zero_add]

theorem A_third {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I) (h0 : 0∈I)
    (hR : DifferentiableAt ℝ J.R 0) : iteratedDeriv 3 J.A 0= -J.R 0 := by
  rw [show (3:ℕ)=2+1 from rfl,iteratedDeriv_succ']
  exact ((iterated_eventually_eq (derivativeA_eventual J hI h0) 2).eq_of_nhds).trans
    (V_second J hI h0 hR)

def curvatureSixth {I : Set ℝ} (J : JacobiMatrix I n) : Mat n := (1/6:ℝ) • J.R 0

theorem TaylorA_cubic {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I) (h0 : 0∈I)
    (hR : DifferentiableAt ℝ J.R 0) (t : ℝ) :
    taylorWithinEval J.A 3 I 0 t=t • (1:Mat n)-t^3 • curvatureSixth J := by
  simp only [show (3:ℕ)=2+1 from rfl,taylorWithinEval_succ,show (2:ℕ)=1+1 from rfl,
    taylor_within_zero_eval,sub_zero,iteratedDerivWithin_of_isOpen hI h0] 
  have h1 : deriv J.A 0=1 := (J.dA 0 h0).deriv.trans J.initialV
  norm_num [h1,J.initialA,A_second J hI h0,A_third J hI h0 hR,curvatureSixth,smul_smul]
  module

theorem TaylorV_quadratic {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I) (h0 : 0∈I)
    (hR : DifferentiableAt ℝ J.R 0) (t : ℝ) :
    taylorWithinEval J.V 2 I 0 t=1-(3:ℝ) • (t^2 • curvatureSixth J) := by
  simp only [show (2:ℕ)=1+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval,sub_zero,
    iteratedDerivWithin_of_isOpen hI h0]
  have h1 : deriv J.V 0=0 := by rw [(J.dV 0 h0).deriv,J.initialA,mul_zero,neg_zero]
  norm_num [h1,J.initialV,V_second J hI h0 hR,curvatureSixth,smul_smul]
  module

theorem A_taylor_bound {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0∈I) (hR : DifferentiableAt ℝ J.R 0)
    (hA : ContDiffOn ℝ 4 J.A I) :
    (fun t => J.A t-(t • (1:Mat n)-t^3 • curvatureSixth J)) =O[nearZero] (fun t => t^4) :=
  (taylor_trunc_bound J.A hI hc h0 (k:=3) hA).congr_left
    (fun t => by rw [TaylorA_cubic J hI h0 hR])

theorem V_taylor_bound {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0∈I) (hR : DifferentiableAt ℝ J.R 0)
    (hV : ContDiffOn ℝ 3 J.V I) :
    (fun t => J.V t-(1-(3:ℝ) • (t^2 • curvatureSixth J))) =O[nearZero] (fun t => t^3) :=
  (taylor_trunc_bound J.V hI hc h0 (k:=2) hV).congr_left
    (fun t => by rw [TaylorV_quadratic J hI h0 hR])

theorem shape_taylor {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0∈I) (hR : DifferentiableAt ℝ J.R 0)
    (hA : ContDiffOn ℝ 4 J.A I) (hV : ContDiffOn ℝ 3 J.V I) :
    (fun t => shape J t-(t⁻¹ • (1:Mat n)-(t/3) • J.R 0)) =O[nearZero] (fun t => t^2) := by
  have H := shape_of_expansions J (curvatureSixth J) (q:=3) (by decide) (by decide)
    (A_taylor_bound J hI hc h0 hR hA) (V_taylor_bound J hI hc h0 hR hV)
  exact H.congr_left (fun t => by simp [curvatureSixth,smul_smul]; module)

theorem mean_taylor {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0∈I) (hR : DifferentiableAt ℝ J.R 0)
    (hA : ContDiffOn ℝ 4 J.A I) (hV : ContDiffOn ℝ 3 J.V I) :
    (fun t => mean J t-((n:ℝ)/t-(t/3)*(J.R 0).trace)) =O[nearZero] (fun t => t^2) := by
  exact (matrix_bigO_trace (shape_taylor J hI hc h0 hR hA hV)).congr_left
    (fun t => by simp [mean,Matrix.trace_sub,Matrix.trace_smul,div_eq_mul_inv,mul_comm])

/-- The actual inverse expansion in the paired answer, after
multiplication by t (so its remainder is O(t³), not O(t²)). -/
theorem inverse_normalized_taylor {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0∈I) (hR : DifferentiableAt ℝ J.R 0)
    (hA : ContDiffOn ℝ 4 J.A I) :
    (fun t => t • (J.A t)⁻¹-(1+t^2 • curvatureSixth J)) =O[nearZero] (fun t => t^3) := by
  have hB := normalized_expansion (curvatureSixth J) (q:=3) (A_taylor_bound J hI hc h0 hR hA)
  have hLim := normalized_near_one (curvatureSixth J) (by decide : 2≤3) hB
  have hInv := normalized_inverse_expansion (curvatureSixth J) (by decide : 2≤3) (by decide : 3≤4) hB
  apply hInv.congr' ?_ EventuallyEq.rfl
  filter_upwards [near_nonzero,normalized_det_ne hLim] with t ht hd
  have hAinv : (J.A t)⁻¹=t⁻¹ • (normalized J.A t)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    calc
      (t⁻¹ • (normalized J.A t)⁻¹)*J.A t=(t⁻¹ • (normalized J.A t)⁻¹)*(t • normalized J.A t) := by
        rw [normalized_scale ht]
      _ = 1 := by rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
          smul_smul,inv_mul_cancel₀ ht,one_smul]
  rw [hAinv,smul_smul,mul_inv_cancel₀ ht,one_smul]

/-- For genuine constant curvature, the next odd coefficient of V
vanishes by the actual differential equation, not a parity assumption. -/
theorem V_third_constant {I : Set ℝ} (J : JacobiMatrix I n) (κ : ℝ) (hI : IsOpen I)
    (h0 : 0∈I) (hK : ∀ r∈I, J.R r=κ • (1:Mat n)) :
    iteratedDeriv 3 J.V 0=0 := by
  have hV₁ : deriv J.V =ᶠ[𝓝 0] fun r => -(κ • J.A r) := by
    filter_upwards [hI.mem_nhds h0] with r hr
    rw [(J.dV r hr).deriv,hK r hr,Matrix.smul_mul,Matrix.one_mul]
  have hV₂ : deriv (deriv J.V) =ᶠ[𝓝 0] fun r => -(κ • J.V r) := by
    filter_upwards [hI.mem_nhds h0,hV₁.eventuallyEq_nhds] with r hr he
    rw [he.deriv_eq]
    have h := ((J.dA r hr).const_smul κ).neg
    change HasDerivAt (fun t => -(κ • J.A t)) _ r at h
    exact h.deriv
  rw [show (3:ℕ)=2+1 from rfl,iteratedDeriv_succ,show (2:ℕ)=1+1 from rfl,
    iteratedDeriv_succ,iteratedDeriv_one,hV₂.deriv_eq]
  have h := ((J.dV 0 h0).const_smul κ).neg
  change HasDerivAt (fun r => -(κ • J.V r)) _ 0 at h
  rw [h.deriv,J.initialA,mul_zero,neg_zero,smul_zero,neg_zero]

theorem A_fourth_constant {I : Set ℝ} (J : JacobiMatrix I n) (κ : ℝ) (hI : IsOpen I)
    (h0 : 0∈I) (hK : ∀ r∈I, J.R r=κ • (1:Mat n)) :
    iteratedDeriv 4 J.A 0=0 := by
  rw [show (4:ℕ)=3+1 from rfl,iteratedDeriv_succ']
  exact ((iterated_eventually_eq (derivativeA_eventual J hI h0) 3).eq_of_nhds).trans
    (V_third_constant J κ hI h0 hK)

theorem A_taylor_constant {I : Set ℝ} (J : JacobiMatrix I n) (κ : ℝ) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0∈I) (hR : DifferentiableAt ℝ J.R 0)
    (hK : ∀ r∈I, J.R r=κ • (1:Mat n)) (hA : ContDiffOn ℝ 5 J.A I) :
    (fun t => J.A t-(t • (1:Mat n)-t^3 • curvatureSixth J)) =O[nearZero] (fun t => t^5) := by
  apply (taylor_trunc_bound J.A hI hc h0 (k:=4) hA).congr_left
  intro t
  rw [show (4:ℕ)=3+1 from rfl,taylorWithinEval_succ,iteratedDerivWithin_of_isOpen hI h0,
    A_fourth_constant J κ hI h0 hK,smul_zero,add_zero,TaylorA_cubic J hI h0 hR]

theorem V_taylor_constant {I : Set ℝ} (J : JacobiMatrix I n) (κ : ℝ) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0∈I) (hR : DifferentiableAt ℝ J.R 0)
    (hK : ∀ r∈I, J.R r=κ • (1:Mat n)) (hV : ContDiffOn ℝ 4 J.V I) :
    (fun t => J.V t-(1-(3:ℝ) • (t^2 • curvatureSixth J))) =O[nearZero] (fun t => t^4) := by
  apply (taylor_trunc_bound J.V hI hc h0 (k:=3) hV).congr_left
  intro t
  rw [show (3:ℕ)=2+1 from rfl,taylorWithinEval_succ,iteratedDerivWithin_of_isOpen hI h0,
    V_third_constant J κ hI h0 hK,smul_zero,add_zero,TaylorV_quadratic J hI h0 hR]

theorem shape_taylor_constant {I : Set ℝ} (J : JacobiMatrix I n) (κ : ℝ) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0∈I) (hR : DifferentiableAt ℝ J.R 0)
    (hK : ∀ r∈I, J.R r=κ • (1:Mat n)) (hA : ContDiffOn ℝ 5 J.A I)
    (hV : ContDiffOn ℝ 4 J.V I) :
    (fun t => shape J t-(t⁻¹ • (1:Mat n)-(t/3) • J.R 0)) =O[nearZero] (fun t => t^3) := by
  have H := shape_of_expansions J (curvatureSixth J) (q:=4) (by decide) (by decide)
    (A_taylor_constant J κ hI hc h0 hR hK hA) (V_taylor_constant J κ hI hc h0 hR hK hV)
  exact H.congr_left (fun t => by simp [curvatureSixth,smul_smul]; module)

/-- Actual smooth scalar-model solution packaged with its genuine
matrix derivative, for a positive curvature scale. -/
def modelMatrix (κ : ℝ) (n : ℕ) : JacobiMatrix univ n where
  A t := modelScale κ t • 1
  V t := modelCos κ t • 1
  R _ := κ • 1
  dA t _ := (modelScale_derivative κ t).smul_const _
  dV t _ := by
    have H := (modelCos_derivative κ t).smul_const (1:Mat n)
    convert H using 1
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,← neg_smul]
    congr 1
    ring
  symmetry _ _ := by simp
  initialA := by simp [modelScale_zero]
  initialV := by simp [modelCos_zero]

theorem positiveModel_smoothA (κ : ℝ) (hκ : 0<κ) (n : ℕ) :
    ContDiff ℝ 5 (modelMatrix κ n).A := by
  change ContDiff ℝ 5 (fun t => modelScale κ t • (1:Mat n))
  have H : modelScale κ = fun t => Real.sin (Real.sqrt κ*t)/Real.sqrt κ :=
    funext fun t => by simp [modelScale,hκ]
  rw [H]
  fun_prop

theorem positiveModel_smoothV (κ : ℝ) (hκ : 0<κ) (n : ℕ) :
    ContDiff ℝ 4 (modelMatrix κ n).V := by
  change ContDiff ℝ 4 (fun t => modelCos κ t • (1:Mat n))
  have H : modelCos κ = fun t => Real.cos (Real.sqrt κ*t) :=
    funext fun t => by simp [modelCos,hκ]
  rw [H]
  fun_prop

/-- The sharp O(t³) positive-model correction in the original answer,
as an actual one-sided asymptotic of cotangent. -/
theorem positive_cot_taylor (κ : ℝ) (hκ : 0<κ) :
    (fun t => Real.sqrt κ * Real.cot (Real.sqrt κ*t) -
      (t⁻¹-κ*t/3)) =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  let J := modelMatrix κ 1
  have h := shape_taylor_constant J κ isOpen_univ convex_univ (mem_univ (0:ℝ))
    (by change DifferentiableAt ℝ (fun _ : ℝ => κ • (1:Mat 1)) 0; fun_prop)
    (fun _ _ => rfl) (positiveModel_smoothA κ hκ 1).contDiffOn
    (positiveModel_smoothV κ hκ 1).contDiffOn
  have hm : 𝓝[>] (0:ℝ) ≤ nearZero := nhdsWithin_mono _ (fun t ht => (ne_of_gt ht : t≠0))
  apply ((matrix_bigO_entries.mp h 0 0).mono hm).congr' ?_ EventuallyEq.rfl
  have hr := Real.sqrt_pos.mpr hκ
  have hsmall0 : ∀ᶠ t : ℝ in 𝓝 0, t<Real.pi/Real.sqrt κ := Iio_mem_nhds (div_pos Real.pi_pos hr)
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t<Real.pi/Real.sqrt κ := hsmall0.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with t hp hb
  have hh := shape_model_positive κ J isOpen_univ isPreconnected_univ (mem_univ (0:ℝ))
    (fun _ _ => rfl) hκ (mem_univ t) hp hb
  rw [hh,show J.R 0=κ • (1:Mat 1) from rfl]
  simp [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Math Workspace anchor: h-a405e82f8fbbbea9
The original Exercise 16.5: the genuine smooth matrix Jacobi ODE
of (16.1) yields its Taylor expansion and the exact stated first
two nonzero terms of the true shape matrix and its trace. -/
theorem shape_mean_taylor {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0∈I) (hR : DifferentiableAt ℝ J.R 0)
    (hA : ContDiffOn ℝ 4 J.A I) (hV : ContDiffOn ℝ 3 J.V I) (ricciRadial : ℝ)
    (hRic : ricciRadial=(J.R 0).trace) :
    ((fun t => shape J t-(t⁻¹ • (1:Mat n)-(t/3) • J.R 0)) =O[nearZero] (fun t => t^2)) ∧
    ((fun t => mean J t-((n:ℝ)/t-(t/3)*ricciRadial)) =O[nearZero] (fun t => t^2)) := by
  rw [hRic]
  exact ⟨shape_taylor J hI hc h0 hR hA hV,mean_taylor J hI hc h0 hR hA hV⟩

end
end MathLibrary.DifferentialGeometry.ShapeTaylor
