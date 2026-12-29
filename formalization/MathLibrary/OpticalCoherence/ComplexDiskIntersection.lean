import Mathlib.Analysis.Complex.Basic

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem complex_disk_intersection_closed (z w:ℂ) (r s:ℝ) (hr:0≤r) (hs:0≤s) :
    (∃ x:ℂ, ‖x-z‖≤r ∧ ‖x-w‖≤s) ↔ ‖z-w‖≤r+s := by
  constructor
  · rintro ⟨x,hx,hy⟩
    have h := norm_add_le (z-x) (x-w)
    rw [sub_add_sub_cancel, norm_sub_rev z x] at h
    linarith
  · intro h
    by_cases ht:r+s=0
    · have hzw : z=w := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ht ▸ h) (norm_nonneg _)))
      refine ⟨z,by simp [hr],?_⟩
      rw [hzw,sub_self,norm_zero]
      exact hs
    · have hp:0<r+s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm ht)
      let x:=z+((r/(r+s):ℝ):ℂ)*(w-z)
      have h1: x-z=((r/(r+s):ℝ):ℂ)*(w-z) := by unfold x;ring
      have h2: x-w=((s/(r+s):ℝ):ℂ)*(z-w) := by
        unfold x
        have hh:(r/(r+s):ℝ)+(s/(r+s):ℝ)=1 := by field_simp
        have hc:(((r/(r+s):ℝ):ℂ)+((s/(r+s):ℝ):ℂ))=1 := by exact_mod_cast hh
        linear_combination (w-z)*hc
      have hr0 : 0≤r/(r+s) := div_nonneg hr hp.le
      have hs0 : 0≤s/(r+s) := div_nonneg hs hp.le
      refine ⟨x,?_,?_⟩
      · rw [h1,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0,norm_sub_rev w z]
        calc
          _ ≤ r/(r+s)*(r+s) := mul_le_mul_of_nonneg_left h hr0
          _ = r := by field_simp
      · rw [h2,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0]
        calc
          _ ≤ s/(r+s)*(r+s) := mul_le_mul_of_nonneg_left h hs0
          _ = s := by field_simp

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem complex_disk_intersection_open (z w:ℂ) (r s:ℝ) (hr:0<r) (hs:0<s) :
    (∃ x:ℂ, ‖x-z‖<r ∧ ‖x-w‖<s) ↔ ‖z-w‖<r+s := by
  constructor
  · rintro ⟨x,hx,hy⟩
    have h := norm_add_le (z-x) (x-w)
    rw [sub_add_sub_cancel,norm_sub_rev z x] at h
    linarith
  · intro h
    have hp:0<r+s := add_pos hr hs
    let x:=z+((r/(r+s):ℝ):ℂ)*(w-z)
    have h1: x-z=((r/(r+s):ℝ):ℂ)*(w-z) := by unfold x;ring
    have h2: x-w=((s/(r+s):ℝ):ℂ)*(z-w) := by
      unfold x
      have hh:(r/(r+s):ℝ)+(s/(r+s):ℝ)=1 := by field_simp
      have hc:(((r/(r+s):ℝ):ℂ)+((s/(r+s):ℝ):ℂ))=1 := by exact_mod_cast hh
      linear_combination (w-z)*hc
    have hr0 : 0<r/(r+s) := div_pos hr hp
    have hs0 : 0<s/(r+s) := div_pos hs hp
    refine ⟨x,?_,?_⟩
    · rw [h1,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,norm_sub_rev w z]
      calc
        _ < r/(r+s)*(r+s) := mul_lt_mul_of_pos_left h hr0
        _ = r := by field_simp
    · rw [h2,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0]
      calc
        _ < s/(r+s)*(r+s) := mul_lt_mul_of_pos_left h hs0
        _ = s := by field_simp

/-- Math Workspace anchor: h-d4140fbd7964c01c。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem complex_disk_midpoint_norm_sq (z x y:ℂ) :
    ‖(x+y)/2-z‖^2=(‖x-z‖^2+‖y-z‖^2)/2-‖x-y‖^2/4 := by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im]
  norm_num
  ring

/-- Math Workspace anchor: h-d4140fbd7964c01c。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem complex_disk_midpoint_strict (z x y:ℂ) (r:ℝ) (hr:0≤r) (hx:‖x-z‖≤r) (hy:‖y-z‖≤r)
    (hxy:x≠y) : ‖(x+y)/2-z‖<r := by
  have hp : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hx2: ‖x-z‖^2≤r^2 := (sq_le_sq₀ (norm_nonneg _) hr).mpr hx
  have hy2: ‖y-z‖^2≤r^2 := (sq_le_sq₀ (norm_nonneg _) hr).mpr hy
  apply (sq_lt_sq₀ (norm_nonneg _) hr).mp
  rw [complex_disk_midpoint_norm_sq]
  nlinarith [sq_pos_of_pos hp]

/-- Math Workspace anchor: h-d4140fbd7964c01c。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem complex_disk_tangent_unique (z w:ℂ) (r s:ℝ) (hr:0<r) (hs:0<s)
    (h:‖z-w‖=r+s) : ∃! x:ℂ, ‖x-z‖≤r ∧ ‖x-w‖≤s := by
  obtain ⟨x,hx⟩:=(complex_disk_intersection_closed z w r s hr.le hs.le).mpr h.le
  refine ⟨x,hx,?_⟩
  intro y hy
  by_contra hne
  have hm1:=complex_disk_midpoint_strict z y x r hr.le hy.1 hx.1 hne
  have hm2:=complex_disk_midpoint_strict w y x s hs.le hy.2 hx.2 hne
  have ht:‖z-w‖<r+s:=(complex_disk_intersection_open z w r s hr hs).mp ⟨(y+x)/2,hm1,hm2⟩
  exact (lt_irrefl (r+s)) (h ▸ ht)

end MathLibrary.OpticalCoherence
