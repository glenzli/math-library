import MathLibrary.OpticalCoherence.FiniteModes
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Complex MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
def triangleMatrix (a b c:ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,a,c;conj a,1,b;conj c,conj b,1]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
def triangleResidual (x y:ℝ) (z:ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(x:ℂ),0,z;0,1,0;conj z,0,(y:ℂ)]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
def triangleElimination (a b:ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,a,0;0,1,0;0,conj b,1]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_elimination_unit (a b:ℂ) : IsUnit (triangleElimination a b) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have h : (triangleElimination a b).det=1 := by
    rw [Matrix.det_fin_three]
    simp [triangleElimination]
  rw [h]
  exact isUnit_one

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_factorization (a b c:ℂ) :
    triangleMatrix a b c = triangleElimination a b *
      triangleResidual (1-Complex.normSq a) (1-Complex.normSq b) (c-a*b) *
      (triangleElimination a b)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triangleMatrix,triangleElimination,triangleResidual,Matrix.mul_apply,Fin.sum_univ_three,
      Matrix.conjTranspose_apply,Complex.mul_conj,← Complex.normSq_eq_conj_mul_self]; ring

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_residual_equiv (a b c:ℂ) :
    (triangleMatrix a b c).PosSemidef ↔
      (triangleResidual (1-Complex.normSq a) (1-Complex.normSq b) (c-a*b)).PosSemidef := by
  rw [triangle_factorization]
  exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (triangle_elimination_unit a b))

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_residual_det (x y:ℝ) (z:ℂ) :
    (triangleResidual x y z).det = ((x*y-Complex.normSq z):ℂ) := by
  rw [Matrix.det_fin_three]
  simp [triangleResidual,Complex.mul_conj]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_residual_diagonal_necessary (x y:ℝ) (z:ℂ)
    (h:(triangleResidual x y z).PosSemidef) : 0≤x ∧ 0≤y := by
  have hx := h.diag_nonneg (i:=0)
  have hy := h.diag_nonneg (i:=2)
  simp [triangleResidual] at hx hy
  exact ⟨hx,hy⟩

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_residual_determinant_necessary (x y:ℝ) (z:ℂ)
    (h:(triangleResidual x y z).PosSemidef) : Complex.normSq z ≤ x*y := by
  have hd := h.det_nonneg
  rw [triangle_residual_det] at hd
  exact sub_nonneg.mp (by exact_mod_cast hd)

def triangleResidualElim (x:ℝ) (z:ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,0,0;0,1,0;conj z/(x:ℂ),0,1]

theorem triangle_residual_elim_det (x:ℝ) (z:ℂ) :
    (triangleResidualElim x z).det=1 := by
  rw [Matrix.det_fin_three]
  simp [triangleResidualElim]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_residual_positive_pivot (x y:ℝ) (z:ℂ) (hx:0<x) :
    triangleResidual x y z = triangleResidualElim x z *
      Matrix.diagonal ![(x:ℂ),1,(y-Complex.normSq z/x:ℝ)] *
      (triangleResidualElim x z)ᴴ := by
  have hx' : x≠0 := hx.ne'
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> 
    apply Complex.ext <;>
    simp [triangleResidual,triangleResidualElim,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.normSq_apply] <;>
    field_simp [hx'] <;> ring

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_residual_zero_offdiag (x y:ℝ) :
    triangleResidual x y 0 = Matrix.diagonal ![(x:ℂ),1,(y:ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangleResidual]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_residual_psd_iff (x y:ℝ) (z:ℂ) :
    (triangleResidual x y z).PosSemidef ↔ 0≤x ∧ 0≤y ∧ Complex.normSq z≤x*y := by
  constructor
  · intro h
    exact ⟨(triangle_residual_diagonal_necessary x y z h).1,
      (triangle_residual_diagonal_necessary x y z h).2,triangle_residual_determinant_necessary x y z h⟩
  · rintro ⟨hx,hy,hz⟩
    by_cases hx0:x=0
    · have hz0:z=0 := by
        apply Complex.normSq_eq_zero.mp
        rw [hx0,zero_mul] at hz
        exact le_antisymm hz (Complex.normSq_nonneg z)
      rw [hz0,triangle_residual_zero_offdiag,Matrix.posSemidef_diagonal_iff]
      intro i
      fin_cases i <;> simp [hx,hy]
    · have hxpos:0<x := lt_of_le_of_ne hx (Ne.symm hx0)
      rw [triangle_residual_positive_pivot x y z hxpos]
      have hunit : IsUnit (triangleResidualElim x z) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [triangle_residual_elim_det];exact isUnit_one)
      apply (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hunit).mpr
      apply Matrix.posSemidef_diagonal_iff.mpr
      have hh : 0≤y-Complex.normSq z/x := sub_nonneg.mpr ((div_le_iff₀ hxpos).mpr (by simpa [mul_comm] using hz))
      intro i
      fin_cases i
      · change 0≤(x:ℂ)
        exact_mod_cast hx
      · norm_num
      · change 0≤((y-Complex.normSq z/x:ℝ):ℂ)
        exact_mod_cast hh

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_psd_iff_normSq (a b c:ℂ) :
    (triangleMatrix a b c).PosSemidef ↔
      Complex.normSq a≤1 ∧ Complex.normSq b≤1 ∧
      Complex.normSq (c-a*b) ≤ (1-Complex.normSq a)*(1-Complex.normSq b) := by
  rw [triangle_residual_equiv,triangle_residual_psd_iff]
  simp [sub_nonneg]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_psd_disk (a b c:ℂ) :
    (triangleMatrix a b c).PosSemidef ↔ ‖a‖≤1 ∧ ‖b‖≤1 ∧
      ‖c-a*b‖ ≤ Real.sqrt ((1-‖a‖^2)*(1-‖b‖^2)) := by
  rw [triangle_psd_iff_normSq]
  simp only [Complex.normSq_eq_norm_sq]
  constructor
  · rintro ⟨ha,hb,hc⟩
    have ha' : ‖a‖≤1 := by nlinarith [norm_nonneg a]
    have hb' : ‖b‖≤1 := by nlinarith [norm_nonneg b]
    refine ⟨ha',hb',?_⟩
    have hnonneg:0≤(1-‖a‖^2)*(1-‖b‖^2) := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hnonneg])
  · rintro ⟨ha,hb,hc⟩
    have ha' : ‖a‖^2≤1 := by nlinarith [norm_nonneg a]
    have hb' : ‖b‖^2≤1 := by nlinarith [norm_nonneg b]
    refine ⟨ha',hb',?_⟩
    have hnonneg:0≤(1-‖a‖^2)*(1-‖b‖^2) := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
    simpa [Real.sq_sqrt hnonneg] using (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hc

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_exists_psd (a b:ℂ) :
    (∃ c:ℂ,(triangleMatrix a b c).PosSemidef) ↔ ‖a‖≤1 ∧ ‖b‖≤1 := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨(triangle_psd_disk a b c |>.mp hc).1,(triangle_psd_disk a b c |>.mp hc).2.1⟩
  · rintro ⟨ha,hb⟩
    refine ⟨a*b,(triangle_psd_disk _ _ _).mpr ⟨ha,hb,?_⟩⟩
    simp

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_disk_degenerate (a b c:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1)
    (h : ‖a‖=1 ∨ ‖b‖=1) : (triangleMatrix a b c).PosSemidef ↔ c=a*b := by
  rw [triangle_psd_disk]
  rcases h with h|h <;> simp [ha,hb,h,sub_eq_zero]


/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_residual_rank_preserved (a b c:ℂ) :
    (triangleMatrix a b c).rank =
      (triangleResidual (1-Complex.normSq a) (1-Complex.normSq b) (c-a*b)).rank := by
  let L := triangleElimination a b
  have hunit := (Matrix.isUnit_iff_isUnit_det L).mp (triangle_elimination_unit a b)
  have hunit' : IsUnit Lᴴ.det := by rw [Matrix.det_conjTranspose];exact hunit.star
  rw [triangle_factorization,Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunit',
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunit]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_residual_rank_pivot (x y:ℝ) (z:ℂ) (hx:0<x) :
    (triangleResidual x y z).rank =
      (Matrix.diagonal ![(x:ℂ),1,(y-Complex.normSq z/x:ℝ)]).rank := by
  let L := triangleResidualElim x z
  have hunit : IsUnit L.det := by rw [triangle_residual_elim_det];exact isUnit_one
  have hunit' : IsUnit Lᴴ.det := by rw [Matrix.det_conjTranspose];exact hunit.star
  rw [triangle_residual_positive_pivot x y z hx,Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunit',
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunit]

theorem triangle_diagonal_rank_two (x:ℝ) (hx:x≠0) :
    (Matrix.diagonal ![(x:ℂ),1,0]).rank=2 := by
  rw [Matrix.rank_diagonal,Fintype.card_subtype]
  have heq : Finset.univ.filter (fun i:Fin 3=> ![(x:ℂ),1,0] i ≠ 0) = {0,1} := by
    ext i
    fin_cases i <;> simp [hx]
  rw [heq]
  decide

theorem triangle_diagonal_rank_two_other (y:ℝ) (hy:y≠0) :
    (Matrix.diagonal ![(0:ℂ),1,(y:ℂ)]).rank=2 := by
  rw [Matrix.rank_diagonal,Fintype.card_subtype]
  have heq : Finset.univ.filter (fun i:Fin 3=> ![(0:ℂ),1,(y:ℂ)] i ≠ 0) = {1,2} := by
    ext i
    fin_cases i <;> simp [hy]
  rw [heq]
  decide

theorem triangle_diagonal_rank_one :
    (Matrix.diagonal ![(0:ℂ),1,0]).rank=1 := by
  rw [Matrix.rank_diagonal,Fintype.card_subtype]
  have heq : Finset.univ.filter (fun i:Fin 3=> ![(0:ℂ),1,0] i ≠ 0) = {1} := by
    ext i
    fin_cases i <;> simp
  rw [heq]
  decide

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_disk_boundary_rank (a b c:ℂ) (ha:‖a‖<1) (hb:‖b‖<1)
    (hc:‖c-a*b‖=Real.sqrt ((1-‖a‖^2)*(1-‖b‖^2))) :
    (triangleMatrix a b c).rank=2 := by
  have ha' : 0<1-Complex.normSq a := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg a]
  have hb' : 0<1-Complex.normSq b := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg b]
  have h := congrArg (fun x:ℝ=>x^2) hc
  dsimp only at h
  rw [Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg a]))
    (sub_nonneg.mpr (by nlinarith [norm_nonneg b])))] at h
  have hsq : Complex.normSq (c-a*b) = (1-Complex.normSq a)*(1-Complex.normSq b) := by
    simpa [Complex.normSq_eq_norm_sq] using h
  rw [triangle_residual_rank_preserved,triangle_residual_rank_pivot _ _ _ ha',hsq]
  have he : 1-Complex.normSq b - (1-Complex.normSq a)*(1-Complex.normSq b)/(1-Complex.normSq a)=0 := by
    field_simp [ha'.ne'];ring
  rw [he,Complex.ofReal_zero]
  exact triangle_diagonal_rank_two _ ha'.ne'

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_degenerate_rank (a b:ℂ) (ha:‖a‖=1) (hb:‖b‖=1) :
    (triangleMatrix a b (a*b)).rank=1 := by
  rw [triangle_residual_rank_preserved,sub_self,triangle_residual_zero_offdiag]
  have hA : 1-Complex.normSq a=0 := by simp [Complex.normSq_eq_norm_sq,ha]
  have hB : 1-Complex.normSq b=0 := by simp [Complex.normSq_eq_norm_sq,hb]
  rw [hA,hB,Complex.ofReal_zero]
  exact triangle_diagonal_rank_one

theorem triangle_degenerate_left_rank (a b:ℂ) (ha:‖a‖=1) (hb:‖b‖<1) :
    (triangleMatrix a b (a*b)).rank=2 := by
  rw [triangle_residual_rank_preserved,sub_self,triangle_residual_zero_offdiag]
  have hA : 1-Complex.normSq a=0 := by simp [Complex.normSq_eq_norm_sq,ha]
  have hB : 0<1-Complex.normSq b := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg b]
  rw [hA,Complex.ofReal_zero]
  exact triangle_diagonal_rank_two_other _ hB.ne'

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_posdef_disk (a b c:ℂ) (ha:‖a‖<1) (hb:‖b‖<1) :
    (triangleMatrix a b c).PosDef ↔
      ‖c-a*b‖<Real.sqrt ((1-‖a‖^2)*(1-‖b‖^2)) := by
  have ha' : 0<1-Complex.normSq a := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg a]
  have hb' : 0<1-Complex.normSq b := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg b]
  rw [triangle_factorization,← Matrix.star_eq_conjTranspose]
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff (triangle_elimination_unit a b)]
  rw [triangle_residual_positive_pivot _ _ _ ha',← Matrix.star_eq_conjTranspose]
  have hunit : IsUnit (triangleResidualElim (1-Complex.normSq a) (c-a*b)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [triangle_residual_elim_det];exact isUnit_one)
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hunit,Matrix.posDef_diagonal_iff]
  have hterm : (0:ℝ) < 1-Complex.normSq b-Complex.normSq (c-a*b)/(1-Complex.normSq a) ↔
      Complex.normSq (c-a*b)< (1-Complex.normSq a)*(1-Complex.normSq b) := by
    rw [sub_pos,div_lt_iff₀ ha']
    rw [mul_comm (1-Complex.normSq b)]
  have hterm2 : Complex.normSq (c-a*b)<(1-Complex.normSq a)*(1-Complex.normSq b) ↔
      ‖c-a*b‖<Real.sqrt ((1-‖a‖^2)*(1-‖b‖^2)) := by
    simp only [Complex.normSq_eq_norm_sq]
    have hn : 0≤(1-‖a‖^2)*(1-‖b‖^2) := by simpa [Complex.normSq_eq_norm_sq] using (mul_pos ha' hb').le
    have hh := sq_lt_sq₀ (norm_nonneg (c-a*b)) (Real.sqrt_nonneg ((1-‖a‖^2)*(1-‖b‖^2)))
    rw [Real.sq_sqrt hn] at hh
    exact hh
  rw [← hterm2,← hterm]
  constructor
  · intro h
    have hi:=h (2:Fin 3)
    change 0<((1-Complex.normSq b-Complex.normSq (c-a*b)/(1-Complex.normSq a):ℝ):ℂ) at hi
    exact_mod_cast hi
  · intro hh i
    fin_cases i
    · change 0<((1-Complex.normSq a:ℝ):ℂ)
      exact_mod_cast ha'
    · norm_num
    · change 0<((1-Complex.normSq b-Complex.normSq (c-a*b)/(1-Complex.normSq a):ℝ):ℂ)
      exact_mod_cast hh

/-- Math Workspace anchor: h-c6a40a58f8bafe9c。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_det_formula (a b c:ℂ) :
    (triangleMatrix a b c).det =
      (((1-Complex.normSq a-Complex.normSq b-Complex.normSq c+
        2*(a*b*conj c).re):ℝ):ℂ) := by
  rw [Matrix.det_fin_three]
  apply Complex.ext <;>
    simp [triangleMatrix,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.add_re,Complex.add_im] <;> ring

/-- Math Workspace anchor: h-c6a40a58f8bafe9c。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_det_residual_identity (a b c:ℂ) :
    (triangleMatrix a b c).det =
      (((1-Complex.normSq a)*(1-Complex.normSq b)-Complex.normSq (c-a*b)):ℝ) := by
  rw [triangle_factorization,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,
    triangle_residual_det]
  have h : (triangleElimination a b).det=1 := by rw [Matrix.det_fin_three];simp [triangleElimination]
  rw [h,star_one,one_mul,mul_one]
  push_cast
  rfl

/-- Math Workspace anchor: h-c6a40a58f8bafe9c。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_psd_iff_nonnegative_det (a b c:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1) :
    (triangleMatrix a b c).PosSemidef ↔ 0≤(triangleMatrix a b c).det := by
  rw [triangle_psd_iff_normSq,triangle_det_residual_identity]
  have ha' : Complex.normSq a≤1 := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg a]
  have hb' : Complex.normSq b≤1 := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg b]
  simp only [ha',hb',true_and]
  change Complex.normSq (c-a*b) ≤ (1-Complex.normSq a)*(1-Complex.normSq b) ↔
    0≤((((1-Complex.normSq a)*(1-Complex.normSq b)-Complex.normSq (c-a*b)):ℝ):ℂ)
  rw [Complex.nonneg_iff]
  simp only [Complex.ofReal_re,Complex.ofReal_im,sub_nonneg,and_true]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_actual_probability_realization (a b c:ℂ)
    [MeasurableSpace (Option (Fin 3))] [DiscreteMeasurableSpace (Option (Fin 3))]
    (h:(triangleMatrix a b c).PosSemidef) :
    let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Option (Fin 3)))
    IsProbabilityMeasure ν ∧ ∃ A:Fin 3→Option (Fin 3)→ℂ,
      (∀ j,MemLp (A j) 2 ν) ∧ coherence ν A=triangleMatrix a b c ∧ ∀ j,intensity ν (A j)=1 := by
  obtain ⟨hν,A,hA,hK⟩:=finite_probability_realization (triangleMatrix a b c) h
  exact ⟨hν,A,hA,hK,fun j=>by
    have hD := (coherence_quadratic hA (0:Fin 3→ℂ)).2.2 j
    rw [hK] at hD
    have hD' : triangleMatrix a b c j j=1 := by fin_cases j <;> simp [triangleMatrix]
    rw [hD'] at hD
    exact_mod_cast hD.symm⟩

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_center_residual_diagonal (a b:ℂ) :
    triangleResidual (1-Complex.normSq a) (1-Complex.normSq b) (a*b-a*b) =
      Matrix.diagonal ![((1-Complex.normSq a:ℝ):ℂ),1,((1-Complex.normSq b:ℝ):ℂ)] := by
  rw [sub_self,triangle_residual_zero_offdiag]

/-- Math Workspace anchor: h-6ad4cc79be7fe981。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_center_feasible (a b:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1) :
    (triangleMatrix a b (a*b)).PosSemidef := by
  apply (triangle_psd_disk _ _ _).mpr
  refine ⟨ha,hb,?_⟩
  simp

end MathLibrary.OpticalCoherence
