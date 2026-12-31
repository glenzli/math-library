import MathLibrary.AnalyticCombinatorics.MotzkinHankelOrthogonality
import Mathlib.Analysis.Matrix.Spectrum

namespace MathLibrary.AnalyticCombinatorics
open Matrix Polynomial Finset MotzkinStep Unitary
open scoped Matrix BigOperators
noncomputable section

/-- A legal path starting at k and of length k must use only down steps. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMinimalDescent (k:ℕ) (w:List MotzkinStep)
    (hv:motzkinValid k w=true) (hl:w.length=k) :
    w=List.replicate k down := by
  induction w generalizing k with
  | nil=>simp at hl; simp [←hl]
  | cons s w ih=>
    cases s with
    | up=>
      have hh:=motzkinValid_start_le_length (k+1) w hv
      simp only [List.length_cons] at hl
      omega
    | flat=>
      have hh:=motzkinValid_start_le_length k w hv
      simp only [List.length_cons] at hl
      omega
    | down=>
      cases k with
      | zero=>simp [motzkinValid] at hv
      | succ k=>
        simp only [List.length_cons] at hl
        rw [ih k hv (by omega),List.replicate_succ]

/-- Equality in the genuine path height bound forces exactly one up-run
and one down-run, even from an intermediate starting height. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinPeak_equality_word (k:ℕ) (w:List MotzkinStep)
    (hv:motzkinValid k w=true)
    (he:2*motzkinPeak k w=w.length+k) :
    w=List.replicate (motzkinPeak k w-k) up++List.replicate (motzkinPeak k w) down := by
  induction w generalizing k with
  | nil=>
    have hk:k=0:=by simpa [motzkinValid] using hv
    simp [hk,motzkinPeak]
  | cons s w ih=>
    cases s with
    | up=>
      have hge:=motzkinPeak_ge_start (k+1) w
      have hm:motzkinPeak k (up::w)=motzkinPeak (k+1) w:=by
        simp [motzkinPeak,max_eq_right (by omega : k≤motzkinPeak (k+1) w)]
      rw [hm,List.length_cons] at he
      rw [hm]
      have hd:motzkinPeak (k+1) w-k=(motzkinPeak (k+1) w-(k+1))+1:=by omega
      calc
        up::w=up::(List.replicate (motzkinPeak (k+1) w-(k+1)) up++
            List.replicate (motzkinPeak (k+1) w) down):=
          congrArg (List.cons up) (ih (k+1) hv (by omega))
        _=_:=by rw [hd,List.replicate_succ]; rfl
    | flat=>
      rw [show motzkinPeak k (flat::w)=motzkinPeak k w by
        simp [motzkinPeak,max_eq_right (motzkinPeak_ge_start k w)],List.length_cons] at he
      have hh:=motzkinPeak_twice_le_length_add_start k w hv
      omega
    | down=>
      cases k with
      | zero=>simp [motzkinValid] at hv
      | succ k=>
        have ht:=motzkinPeak_twice_le_length_add_start k w hv
        have hh:motzkinPeak k w≤k+1:=by
          by_contra hn
          have hm:k+1≤motzkinPeak k w:=by omega
          rw [show motzkinPeak (k+1) (down::w)=motzkinPeak k w by
            simp [motzkinPeak,max_eq_right hm],List.length_cons] at he
          omega
        have hm:motzkinPeak (k+1) (down::w)=k+1:=by
          simp [motzkinPeak,max_eq_left hh]
        rw [hm,List.length_cons] at he
        rw [hm,motzkinMinimalDescent k w hv (by omega)]
        simp [List.replicate_succ]

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_down_valid (k:ℕ) : motzkinValid k (List.replicate k down)=true := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [List.replicate_succ]; exact ih

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_down_peak (k:ℕ) : motzkinPeak k (List.replicate k down)=k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [List.replicate_succ]
    simp [motzkinPeak,ih]

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_down_weight (a b:ℕ→ℝ) (k:ℕ) :
    motzkinWordWeight a b k (List.replicate k down)=∏ r∈range k,b (r+1) := by
  induction k with
  | zero=>simp [motzkinWordWeight]
  | succ k ih=>
    rw [List.replicate_succ,Finset.prod_range_succ]
    simp [motzkinWordWeight,ih,mul_comm]

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_up_valid (k m:ℕ) (w:List MotzkinStep) :
    motzkinValid k (List.replicate m up++w)=motzkinValid (k+m) w := by
  induction m generalizing k with
  | zero=>simp
  | succ m ih=>
    rw [List.replicate_succ,List.cons_append,motzkinValid,ih]
    congr 1
    omega

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_up_peak (k m:ℕ) (w:List MotzkinStep) :
    motzkinPeak k (List.replicate m up++w)=motzkinPeak (k+m) w := by
  induction m generalizing k with
  | zero=>simp
  | succ m ih=>
    rw [List.replicate_succ,List.cons_append,motzkinPeak,ih]
    have hh:=motzkinPeak_ge_start (k+1+m) w
    rw [max_eq_right (by omega),show k+1+m=k+(m+1) by omega]

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_up_weight (a b:ℕ→ℝ) (k m:ℕ) (w:List MotzkinStep) :
    motzkinWordWeight a b k (List.replicate m up++w)=
      motzkinWordWeight a b (k+m) w := by
  induction m generalizing k with
  | zero=>simp
  | succ m ih=>
    rw [List.replicate_succ,List.cons_append,motzkinWordWeight,ih]
    congr 1
    omega

/-- The actual all-up then all-down mountain word of length 2N. Math Workspace anchor: h-e5e509ffabfe6d59 -/
def motzkinMountain (N:ℕ) : List MotzkinStep :=
  List.replicate N up++List.replicate N down

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_valid (N:ℕ) : motzkinValid 0 (motzkinMountain N)=true := by
  rw [motzkinMountain,motzkinMountain_up_valid,zero_add,motzkinMountain_down_valid]

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_peak (N:ℕ) : motzkinPeak 0 (motzkinMountain N)=N := by
  rw [motzkinMountain,motzkinMountain_up_peak,zero_add,motzkinMountain_down_peak]

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_length (N:ℕ) : (motzkinMountain N).length=2*N := by
  simp [motzkinMountain,List.length_append]; omega

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_weight (a b:ℕ→ℝ) (N:ℕ) :
    motzkinWordWeight a b 0 (motzkinMountain N)=∏ r∈range N,b (r+1) := by
  rw [motzkinMountain,motzkinMountain_up_weight,zero_add,motzkinMountain_down_weight]

/-- At the first possible escape length, the actual omitted path set is
exactly the single mountain, rather than merely an equal formal weight. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinMountain_omitted (N:ℕ) :
    (motzkinExcursions (2*N)).filter (fun w=>N≤motzkinPeak 0 w)={motzkinMountain N} := by
  ext w
  rw [Finset.mem_filter,mem_motzkinExcursions,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hl,hv⟩,hp⟩
    have hh:=motzkinPeak_twice_le_length_add_start 0 w hv
    have he:motzkinPeak 0 w=N:=by omega
    have ee:=motzkinPeak_equality_word 0 w hv (by omega)
    simpa [he,motzkinMountain] using ee
  · intro hw
    subst w
    exact ⟨⟨motzkinMountain_length N,motzkinMountain_valid N⟩,by rw [motzkinMountain_peak]⟩

/-- The actual finite matrix power entry is exactly the bounded original
path-weight sum, at every length, not only below the first error. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinJacobi_bounded_moment (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h m:ℕ) :
    (motzkinJacobi a b h^m) 0 0=
      ∑ w∈(motzkinExcursions m).filter (fun w=>motzkinPeak 0 w<h+1),
        motzkinWordWeight a b 0 w := by
  rw [motzkinJacobi_pow_entry]
  unfold motzkinSymToZero motzkinExcursions
  rw [Finset.filter_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hv:motzkinValid 0 w=true <;>
    by_cases hp:motzkinPeak 0 w<h+1 <;>
    simp [hv,hp,motzkinSymWeight_excursion a b hb w]

/-- True first missed coefficient is the actual unique mountain weight. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinJacobi_mountain_error (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    motzkinMoment a b 0 (2*(h+1))-
      (motzkinJacobi a b h^(2*(h+1))) 0 0=∏ r∈range (h+1),b (r+1) := by
  rw [motzkinJacobi_bounded_moment a b hb]
  unfold motzkinMoment
  have hf:=Finset.sum_filter_add_sum_filter_not (motzkinExcursions (2*(h+1)))
    (fun w=>motzkinPeak 0 w<h+1) (fun w=>motzkinWordWeight a b 0 w)
  have hbad : ((motzkinExcursions (2*(h+1))).filter (fun w=>¬motzkinPeak 0 w<h+1))=
      {motzkinMountain (h+1)}:=by
    simpa only [not_lt] using motzkinMountain_omitted (h+1)
  rw [←hf,hbad,Finset.sum_singleton,add_sub_cancel_left,motzkinMountain_weight]

/-- Extend a finite vector by zero above its genuine truncation. Math Workspace anchor: h-e5e509ffabfe6d59 -/
def motzkinJacobiExtend (h:ℕ) (v:Fin (h+1)→ℝ) (k:ℕ) : ℝ :=
  if hk:k<h+1 then v ⟨k,hk⟩ else 0

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinJacobiExtend_inside (h:ℕ) (v:Fin (h+1)→ℝ) (i:Fin (h+1)) :
    motzkinJacobiExtend h v i.val=v i := by
  simp [motzkinJacobiExtend,i.isLt]

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinJacobiExtend_outside (h:ℕ) (v:Fin (h+1)→ℝ)
    (k:ℕ) (hk:h+1≤k) : motzkinJacobiExtend h v k=0 := by
  simp [motzkinJacobiExtend,not_lt.mpr hk]

/-- Any genuine eigenvector with first coordinate zero is identically zero:
propagate across the nonzero tridiagonal edge weights. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinJacobi_eigen_first_nonzero (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) (l:ℝ) (v:Fin (h+1)→ℝ)
    (hne:v≠0) (hv:motzkinJacobi a b h *ᵥ v=l • v) : v 0≠0 := by
  intro hz
  apply hne
  let f:=motzkinJacobiExtend h v
  have hext:(fun j:Fin (h+1)=>f j.val)=v:=by
    funext i
    exact motzkinJacobiExtend_inside h v i
  have hzero:∀ k:ℕ,k<h+1→f k=0:=by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih=>
      intro hk
      cases k with
      | zero=>simpa [f,motzkinJacobiExtend] using hz
      | succ k=>
        let i:Fin (h+1):=⟨k,by omega⟩
        have hu:=congrFun hv i
        rw [←hext,motzkinJacobi_mulVec a b h f
          (fun j hj=>motzkinJacobiExtend_outside h v j hj)] at hu
        change Real.sqrt (b (k+1))*f (k+1)+a k*f k+
          (if 0<k then Real.sqrt (b k)*f (k-1) else 0)=l*f k at hu
        rw [ih k (by omega) (by omega)] at hu
        have hbck:(if 0<k then Real.sqrt (b k)*f (k-1) else 0)=0:=by
          split
          · rw [ih (k-1) (by omega) (by omega),mul_zero]
          · rfl
        rw [hbck,mul_zero,add_zero,add_zero,mul_zero] at hu
        exact (mul_eq_zero.mp hu).resolve_left (Real.sqrt_pos.2 (hb k)).ne'
  funext i
  rw [←motzkinJacobiExtend_inside h v i]
  exact hzero i.val i.isLt

/-- Genuine spectral data of the actual Hermitian (real symmetric)
Jacobi matrix, supplied by Mathlib's finite spectral theorem. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinJacobi_hermitian (a b:ℕ→ℝ) (h:ℕ) :
    (motzkinJacobi a b h).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,motzkinJacobi_transpose]

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
def motzkinGaussNode (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)) : ℝ :=
  (motzkinJacobi_hermitian a b h).eigenvalues i

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
def motzkinGaussVector (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)) : Fin (h+1)→ℝ :=
  ⇑((motzkinJacobi_hermitian a b h).eigenvectorBasis i)

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussVector_eigen (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)) :
    motzkinJacobi a b h *ᵥ motzkinGaussVector a b h i=
      motzkinGaussNode a b h i • motzkinGaussVector a b h i :=
  (motzkinJacobi_hermitian a b h).mulVec_eigenvectorBasis i

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussVector_ne_zero (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)) :
    motzkinGaussVector a b h i≠0 := by
  intro he
  have hz: (motzkinJacobi_hermitian a b h).eigenvectorBasis i=0:=by
    ext j
    exact congrFun he j
  have hn:= (motzkinJacobi_hermitian a b h).eigenvectorBasis.orthonormal.1 i
  rw [hz,norm_zero] at hn
  norm_num at hn

/-- Distinctness of actual nodes: equal eigenvalues would give a
nontrivial linear combination whose first coordinate vanishes. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussNode_injective (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) : Function.Injective (motzkinGaussNode a b h) := by
  intro i j he
  by_contra hne
  let vi:=motzkinGaussVector a b h i
  let vj:=motzkinGaussVector a b h j
  let w:Fin (h+1)→ℝ:=vi 0 • vj-vj 0 • vi
  have hev:motzkinJacobi a b h *ᵥ w=motzkinGaussNode a b h i • w:=by
    unfold w vi vj
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
      motzkinGaussVector_eigen,motzkinGaussVector_eigen,←he]
    funext k
    simp [Pi.smul_apply,smul_eq_mul]
    ring
  have hz:w 0=0:=by simp [w,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hw:w=0:=by
    by_contra hn
    exact motzkinJacobi_eigen_first_nonzero a b hb h _ w hn hev hz
  let B:OrthonormalBasis (Fin (h+1)) ℝ (EuclideanSpace ℝ (Fin (h+1))):=
    (motzkinJacobi_hermitian a b h).eigenvectorBasis
  have hh:vi 0 • B j-vj 0 • B i=0:=by
    ext k
    exact congrFun hw k
  have hh':vi 0=0:=by
    have hrep:=congrArg (fun x=>B.toBasis.repr x j) hh
    simpa [map_sub,map_smul, smul_eq_mul,hne] using hrep
  exact motzkinJacobi_eigen_first_nonzero a b hb h _ vi
    (motzkinGaussVector_ne_zero a b h i) (motzkinGaussVector_eigen a b h i) hh'

/-- Actual first-coordinate squared weight, equivalent to the original
absolute square of the e0 inner product. Math Workspace anchor: h-e5e509ffabfe6d59 -/
def motzkinGaussWeight (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)) : ℝ :=
  |motzkinGaussVector a b h i 0|^2

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussWeight_inner (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)) :
    motzkinGaussWeight a b h i=
      |dotProduct (motzkinJacobiE0 h) (motzkinGaussVector a b h i)|^2 := by
  unfold dotProduct motzkinJacobiE0
  rw [Finset.sum_eq_single (0:Fin (h+1))]
  · simp [motzkinGaussWeight]
  · intro j _ hj
    simp [hj]
  · simp

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussWeight_pos (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) (i:Fin (h+1)) :
    0<motzkinGaussWeight a b h i := by
  unfold motzkinGaussWeight
  exact pow_pos (abs_pos.mpr (motzkinJacobi_eigen_first_nonzero a b hb h _
    _ (motzkinGaussVector_ne_zero a b h i) (motzkinGaussVector_eigen a b h i))) 2

/-- Genuine spectral expansion of every power's initial diagonal entry. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGauss_power_entry (a b:ℕ→ℝ) (h m:ℕ) :
    (motzkinJacobi a b h^m) 0 0=
      ∑ i:Fin (h+1),motzkinGaussWeight a b h i*(motzkinGaussNode a b h i)^m := by
  let A:=motzkinJacobi a b h
  let H: A.IsHermitian:=motzkinJacobi_hermitian a b h
  let U:=H.eigenvectorUnitary
  have hspec:A=conjStarAlgAut ℝ _ U (diagonal H.eigenvalues):=by
    simpa [Function.comp_def,U] using H.spectral_theorem
  have hpow:A^m=conjStarAlgAut ℝ _ U
      (diagonal (fun j=>(H.eigenvalues j)^m)):=by
    calc
      A^m=(conjStarAlgAut ℝ _ U (diagonal H.eigenvalues))^m:=congrArg (fun M=>M^m) hspec
      _ = _:=by rw [←map_pow,Matrix.diagonal_pow]; rfl
  change (A^m) 0 0=_
  rw [hpow,conjStarAlgAut_apply,Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal,Matrix.star_apply,star_trivial,U,
    Matrix.IsHermitian.eigenvectorUnitary_apply,motzkinGaussWeight,motzkinGaussVector,
    motzkinGaussNode,sq_abs]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussWeight_sum (a b:ℕ→ℝ) (h:ℕ) :
    ∑ i:Fin (h+1),motzkinGaussWeight a b h i=1 := by
  have hh:=motzkinGauss_power_entry a b h 0
  simpa using hh.symm

/-- Genuine finite Gaussian quadrature on real polynomials. Math Workspace anchor: h-e5e509ffabfe6d59 -/
def motzkinGaussQ (a b:ℕ→ℝ) (h:ℕ) (p:Polynomial ℝ) : ℝ :=
  ∑ i:Fin (h+1),motzkinGaussWeight a b h i*p.eval (motzkinGaussNode a b h i)

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussQ_X_pow (a b:ℕ→ℝ) (h m:ℕ) :
    motzkinGaussQ a b h (X^m)=(motzkinJacobi a b h^m) 0 0 := by
  rw [motzkinGauss_power_entry a b h m]
  simp [motzkinGaussQ]

/-- Exactness on every actual polynomial of degree at most 2N−1. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussQ_exact (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h:ℕ) (p:Polynomial ℝ) (hp:p.natDegree<2*(h+1)) :
    motzkinMomentL a b p=motzkinGaussQ a b h p := by
  rw [motzkinMomentL_sum]
  unfold motzkinGaussQ
  simp_rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hlt:k<2*(h+1):=by have ho:=Finset.mem_range.mp hk; omega
  rw [←motzkinJacobi_moment a b hb h k hlt,motzkinGauss_power_entry a b h k,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The original true Gaussian error identity (31.1) and its strict
positivity, via the actual unique omitted mountain from the path proof. Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussQ_first_error (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    motzkinMomentL a b (X^(2*(h+1)))-motzkinGaussQ a b h (X^(2*(h+1)))=
      ∏ r∈range (h+1),b (r+1) := by
  rw [motzkinMomentL_X_pow,motzkinGaussQ_X_pow,motzkinJacobi_mountain_error a b hb]

/-- Math Workspace anchor: h-e5e509ffabfe6d59 -/
theorem motzkinGaussQ_first_error_pos (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    0<motzkinMomentL a b (X^(2*(h+1)))-motzkinGaussQ a b h (X^(2*(h+1))) := by
  rw [motzkinGaussQ_first_error a b hb]
  exact Finset.prod_pos fun r _=>hb r

end
end MathLibrary.AnalyticCombinatorics
