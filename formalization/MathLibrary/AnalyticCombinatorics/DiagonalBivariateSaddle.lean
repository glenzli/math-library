import MathLibrary.AnalyticCombinatorics.BinomialInteriorSaddle
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MathLibrary.AnalyticCombinatorics
open Finset Set MvPolynomial
open scoped Classical
noncomputable section

/-- Actual two-variable polynomial, with ordinary nonnegative exponents. Math Workspace anchor: h-c267059cc0f4d1af -/
def diagonalPolynomial : MvPolynomial (Fin 2) ℝ := 1+X 0*X 1

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
def diagonalExponent (k l : ℕ) : Fin 2→₀ℕ :=
  Finsupp.single 0 k+Finsupp.single 1 l

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalExponent_zero (k l : ℕ) : diagonalExponent k l 0=k := by
  simp [diagonalExponent]
/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalExponent_one (k l : ℕ) : diagonalExponent k l 1=l := by
  simp [diagonalExponent]
/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalExponent_eq_iff (k l j : ℕ) :
    diagonalExponent k l=diagonalExponent j j ↔ k=j ∧ l=j := by
  constructor
  · intro h
    exact ⟨by simpa only [diagonalExponent_zero] using congrArg (fun a : Fin 2→₀ℕ=>a 0) h,
      by simpa only [diagonalExponent_one] using congrArg (fun a : Fin 2→₀ℕ=>a 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalPolynomial_pow_expansion (n : ℕ) :
    diagonalPolynomial^n=∑ j∈range (n+1),
      monomial (diagonalExponent j j) (n.choose j:ℝ) := by
  unfold diagonalPolynomial
  rw [add_comm 1 (X 0*X 1),add_pow]
  apply sum_congr rfl
  intro j hj
  simp only [one_pow,mul_one,mul_pow,X_pow_eq_monomial,monomial_mul]
  rw [←C_eq_coe_nat,mul_comm,C_mul_monomial,mul_one]
  rfl

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
def diagonalBivariateCoeff (n k l : ℕ) : ℝ :=
  coeff (diagonalExponent k l) (diagonalPolynomial^n)

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalBivariateCoeff_exact (n k l : ℕ) :
    diagonalBivariateCoeff n k l=if k=l then (n.choose k:ℝ) else 0 := by
  rw [diagonalBivariateCoeff,diagonalPolynomial_pow_expansion,coeff_sum]
  by_cases hkl : k=l
  · subst l
    simp only [coeff_monomial,diagonalExponent_eq_iff,and_self]
    by_cases hk : k≤n
    · simp [Finset.sum_ite_eq',Finset.mem_range,show k<n+1 by omega]
    · simp [Finset.sum_ite_eq',Finset.mem_range,show ¬k<n+1 by omega,
        Nat.choose_eq_zero_of_lt (by omega : n<k)]
  · rw [if_neg hkl]
    apply sum_eq_zero
    intro j hj
    rw [coeff_monomial]
    split_ifs with h
    · have he := (diagonalExponent_eq_iff k l j).mp h.symm
      exact False.elim (hkl (he.1.trans he.2.symm))
    · rfl

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalBivariateCoeff_nonzero (n k l : ℕ) :
    diagonalBivariateCoeff n k l≠0 ↔ k=l ∧ k≤n := by
  rw [diagonalBivariateCoeff_exact]
  by_cases hkl : k=l
  · simp only [hkl,true_and]
    constructor
    · intro h
      by_contra! hk
      rw [Nat.choose_eq_zero_of_lt hk,Nat.cast_zero] at h
      contradiction
    · intro hk
      exact_mod_cast (Nat.choose_pos hk).ne'
  · simp [hkl]

/-- On the central diagonal the matched Bernoulli probability is 1/2,
so both original coordinates really use the same one-dimensional law. Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCentral_p (m : ℕ) (hm : 0<m) :
    binomialInteriorP (2*m) m=1/2 := by
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  unfold binomialInteriorP
  push_cast
  field_simp [hmR]

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCentral_q (m : ℕ) (hm : 0<m) :
    binomialInteriorQ (2*m) m=1/2 := by
  rw [binomialInteriorQ,diagonalCentral_p m hm]
  norm_num

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCentral_main (m : ℕ) (hm : 0<m) :
    binomialInteriorMain (2*m) m=2^(2*m)*Real.sqrt (2/(Real.pi*((2*m:ℕ):ℝ))) := by
  rw [binomialInteriorMain_written,diagonalCentral_p m hm,diagonalCentral_q m hm,
    show 2*m-m=m by omega]
  simp only [←inv_pow,show (1/2:ℝ)⁻¹=2 by norm_num,←pow_add,show m+m=2*m by omega]
  rw [div_eq_mul_inv,←Real.sqrt_inv]
  congr 1
  have hmR : (0:ℝ)<((2*m:ℕ):ℝ) := by exact_mod_cast (show 0<2*m by omega)
  field_simp [Real.pi_ne_zero,hmR.ne']

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCentral_uniform (m : ℕ) (hm : 0<m) :
    ∃ E : ℝ,diagonalBivariateCoeff (2*m) m m=
      2^(2*m)*Real.sqrt (2/(Real.pi*((2*m:ℕ):ℝ)))*(1+E) ∧
        |E|≤(5/6:ℝ)/((2*m:ℕ):ℝ) := by
  have hp := diagonalCentral_p m hm
  have hq := diagonalCentral_q m hm
  obtain ⟨E,he,hE⟩ := binomialInterior_uniform_factorization (1/2) (by norm_num) (2*m) m
    hm (by omega) (by rw [hp]) (by rw [hq])
  refine ⟨E,?_,?_⟩
  · rw [diagonalBivariateCoeff_exact,if_pos rfl,←binomialInteriorActual_choose,he,
      diagonalCentral_main m hm]
  · convert hE using 1
    norm_num

/-- The actual outcomes of a Bernoulli tilt embedded in the diagonal,
with weight parameter t=r*s under bivariate radii. Math Workspace anchor: h-c267059cc0f4d1af -/
def diagonalOutcome (j : ↥bernoulliTiltSupport.J) : Fin 2→ℝ :=
  fun _=>(j.val:ℝ)

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
def diagonalTiltMean (t : ℝ) (ht : 0<t) (i : Fin 2) : ℝ :=
  ∑ j : ↥bernoulliTiltSupport.J, (tiltRadiusPMF bernoulliTiltSupport t ht j).toReal*
    diagonalOutcome j i

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalTiltMean_eq (t : ℝ) (ht : 0<t) (i : Fin 2) :
    diagonalTiltMean t ht i=tiltRadiusMean bernoulliTiltSupport t := by
  unfold diagonalTiltMean diagonalOutcome
  simp_rw [mul_comm]
  exact tiltRadiusMean_actual bernoulliTiltSupport t ht

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
def diagonalCovariance (t : ℝ) (ht : 0<t) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i k=>∑ j : ↥bernoulliTiltSupport.J, (tiltRadiusPMF bernoulliTiltSupport t ht j).toReal*
    (diagonalOutcome j i-diagonalTiltMean t ht i)*
    (diagonalOutcome j k-diagonalTiltMean t ht k)

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCovariance_eq (t : ℝ) (ht : 0<t) (i j : Fin 2) :
    diagonalCovariance t ht i j=tiltRadiusVariance bernoulliTiltSupport t := by
  unfold diagonalCovariance diagonalOutcome
  simp_rw [diagonalTiltMean_eq, mul_assoc,←pow_two]
  exact tiltRadiusVariance_actual bernoulliTiltSupport t ht

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCovariance_det_zero (t : ℝ) (ht : 0<t) :
    (diagonalCovariance t ht).det=0 := by
  rw [Matrix.det_fin_two]
  simp [diagonalCovariance_eq]

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCovariance_null_direction (t : ℝ) (ht : 0<t) :
    (diagonalCovariance t ht).mulVec ![(1:ℝ),-1]=0 := by
  funext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,diagonalCovariance_eq]

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonal_direction_nonzero : (![(1:ℝ),-1] : Fin 2→ℝ)≠0 := by
  intro h
  have he := congrFun h 0
  norm_num at he

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCovariance_center_entries (i j : Fin 2) :
    diagonalCovariance 1 one_pos i j=1/4 := by
  rw [diagonalCovariance_eq,bernoulliTilt_variance _ one_pos]
  norm_num

/-- Actual real convex hull of the two possible bivariate outcomes. Math Workspace anchor: h-c267059cc0f4d1af -/
def diagonalHull : Set (ℝ×ℝ) :=
  convexHull ℝ ({((0:ℝ),0),((1:ℝ),1)} : Set (ℝ×ℝ))

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalHull_exact :
    diagonalHull={z:ℝ×ℝ | z.1=z.2 ∧ 0≤z.1 ∧ z.1≤1} := by
  rw [diagonalHull,convexHull_pair,segment_eq_image ℝ]
  have he : (fun t:ℝ=>(1-t)•((0:ℝ),0)+t•((1:ℝ),1))=fun t=>(t,t) := by
    funext t
    ext <;> simp
  rw [he]
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨rfl,ht.1,ht.2⟩
  · rintro ⟨heq,h0,h1⟩
    exact ⟨z.1,⟨h0,h1⟩,Prod.ext rfl heq⟩

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
def diagonalSubmodule : Submodule ℝ (ℝ×ℝ) where
  carrier := {z | z.1=z.2}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.1+b.1=a.2+b.2
    rw [show a.1=a.2 from ha,show b.1=b.2 from hb]
  smul_mem' := by
    intro c x hx
    change c*x.1=c*x.2
    rw [show x.1=x.2 from hx]

/-- Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalHull_affineSpan (z : affineSpan ℝ diagonalHull) :
    z.val.1=z.val.2 := by
  have hsub : affineSpan ℝ diagonalHull≤diagonalSubmodule.toAffineSubspace := by
    apply affineSpan_le.mpr
    intro x hx
    change x.1=x.2
    rw [diagonalHull_exact] at hx
    exact hx.1
  exact hsub z.prop

/-- The central point really is in the intrinsic (relative) interior. Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCenter_intrinsicInterior :
    ((1/2:ℝ),(1/2:ℝ))∈intrinsicInterior ℝ diagonalHull := by
  have hm : ((1/2:ℝ),(1/2:ℝ))∈diagonalHull := by rw [diagonalHull_exact]; norm_num
  let z : affineSpan ℝ diagonalHull := ⟨_,subset_affineSpan ℝ _ hm⟩
  rw [mem_intrinsicInterior]
  refine ⟨z,?_,rfl⟩
  let U : Set (affineSpan ℝ diagonalHull) := {u | 0<u.val.1 ∧ u.val.1<1}
  have hcont : Continuous (fun u : affineSpan ℝ diagonalHull=>u.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hU : IsOpen U := (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hsub : U⊆((↑) ⁻¹' diagonalHull : Set (affineSpan ℝ diagonalHull)) := by
    intro u hu
    change 0<u.val.1 ∧ u.val.1<1 at hu
    change u.val∈diagonalHull
    have hmemb : ∀ x : ℝ×ℝ, (x.1=x.2 ∧ 0≤x.1 ∧ x.1≤1) → x∈diagonalHull := by
      intro x hx
      rw [diagonalHull_exact]
      exact hx
    exact hmemb u.val ⟨diagonalHull_affineSpan u,hu.1.le,hu.2.le⟩
  exact interior_maximal hsub hU (by change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1; norm_num)

/-- It is not an ambient interior point: every open ball contains
a point off the diagonal. Math Workspace anchor: h-c267059cc0f4d1af -/
theorem diagonalCenter_not_ambient_interior :
    ((1/2:ℝ),(1/2:ℝ))∉interior diagonalHull := by
  intro hm
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hm)
  let z : ℝ×ℝ := (1/2+e/2,1/2)
  have hz : z∈Metric.ball ((1/2:ℝ),(1/2:ℝ)) e := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    dsimp [z]
    constructor
    · rw [show (1/2:ℝ)+e/2-1/2=e/2 by ring,abs_of_pos (by linarith : 0<e/2)]
      linarith
    · simpa using he
  have hh := hball hz
  rw [diagonalHull_exact] at hh
  have heq := hh.1
  dsimp [z] at heq
  linarith

end
end MathLibrary.AnalyticCombinatorics
