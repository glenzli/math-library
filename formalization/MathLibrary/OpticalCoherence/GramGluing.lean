import MathLibrary.OpticalCoherence.FiniteModes
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Isomorphisms

open Matrix Complex Set
open scoped ComplexConjugate ComplexOrder Matrix InnerProductSpace
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {S U V : Type*} [Fintype S] [Fintype U] [Fintype V]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
def gramCoeffMap (s:S→E) : (S→ℂ) →ₗ[ℂ] E where
  toFun := fun c=>∑ i,c i • s i
  map_add' x y := by
    simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp [Pi.smul_apply,smul_smul,Finset.smul_sum]

theorem gram_coeff_map_apply (s:S→E) (c:S→ℂ) :
    gramCoeffMap s c=∑ i,c i • s i := rfl

theorem gram_coeff_single (s:S→E) (i:S) :
    gramCoeffMap s (Pi.single i 1)=s i := by
  rw [gram_coeff_map_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,zero_smul]
  · simp

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem gram_coeff_norm_eq (s:S→E) (t:S→F) (h:gram s=gram t) (c:S→ℂ) :
    ‖gramCoeffMap s c‖=‖gramCoeffMap t c‖ := by
  have hs := gram_quadratic s c
  have ht := gram_quadratic t c
  rw [h,ht] at hs
  rw [gram_coeff_map_apply,gram_coeff_map_apply]
  have he : ‖∑ i,c i • t i‖^2=‖∑ i,c i • s i‖^2 := by exact_mod_cast hs
  nlinarith [norm_nonneg (∑ i,c i • s i),norm_nonneg (∑ i,c i • t i)]

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem gram_coeff_ker_eq (s:S→E) (t:S→F) (h:gram s=gram t) :
    (gramCoeffMap t).ker=(gramCoeffMap s).ker := by
  ext c
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  have hn:=gram_coeff_norm_eq s t h c
  constructor
  · intro ht; apply norm_eq_zero.mp; rw [hn,ht,norm_zero]
  · intro hs; apply norm_eq_zero.mp; rw [←hn,hs,norm_zero]

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
def gramCommonEquiv (s:S→E) (t:S→F) (h:gram s=gram t) :
    LinearMap.range (gramCoeffMap t) ≃ₗ[ℂ] LinearMap.range (gramCoeffMap s) :=
  ((gramCoeffMap t).quotKerEquivRange.symm.trans
    (Submodule.quotEquivOfEq _ _ (gram_coeff_ker_eq s t h))).trans (gramCoeffMap s).quotKerEquivRange

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem gram_common_equiv_apply (s:S→E) (t:S→F) (h:gram s=gram t) (c:S→ℂ) :
    (gramCommonEquiv s t h ⟨gramCoeffMap t c,⟨c,rfl⟩⟩:E)=gramCoeffMap s c := by
  unfold gramCommonEquiv
  simp only [LinearEquiv.trans_apply,LinearMap.quotKerEquivRange_symm_apply_image,
    Submodule.mkQ_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivRange_apply_mk]

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
def gramCommonIso (s:S→E) (t:S→F) (h:gram s=gram t) :
    LinearMap.range (gramCoeffMap t) ≃ₗᵢ[ℂ] LinearMap.range (gramCoeffMap s) where
  toLinearEquiv := gramCommonEquiv s t h
  norm_map' := by
    rintro ⟨y,⟨c,rfl⟩⟩
    rw [Submodule.coe_norm,Submodule.coe_norm,gram_common_equiv_apply]
    exact gram_coeff_norm_eq s t h c

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem gram_common_iso_vector (s:S→E) (t:S→F) (h:gram s=gram t) (i:S) :
    (gramCommonIso s t h ⟨t i,⟨Pi.single i 1,gram_coeff_single t i⟩⟩:E)=s i := by
  have he := gram_common_equiv_apply s t h (Pi.single i 1)
  rw [gram_coeff_single s i] at he
  change ↑(gramCommonEquiv s t h ⟨t i,⟨Pi.single i 1,gram_coeff_single t i⟩⟩)=s i
  have hh : (⟨t i,⟨Pi.single i 1,gram_coeff_single t i⟩⟩ : LinearMap.range (gramCoeffMap t)) =
      ⟨gramCoeffMap t (Pi.single i 1),⟨Pi.single i 1,rfl⟩⟩ := Subtype.ext (gram_coeff_single t i).symm
  rw [hh,he]

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
def glueLeft (x:E) : WithLp 2 (E×F) :=
  WithLp.toLp 2 (x,0)

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
def glueRight (K:Submodule ℂ F) (L:Submodule ℂ E) [K.HasOrthogonalProjection]
    (e:K≃ₗᵢ[ℂ] L) (x:F) : WithLp 2 (E×F) :=
  WithLp.toLp 2 ((e (K.orthogonalProjection x):E),x-K.starProjection x)

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem glue_left_inner (x y:E) :
    inner ℂ (glueLeft (F:=F) x) (glueLeft (F:=F) y)=inner ℂ x y := by
  simp [glueLeft,WithLp.prod_inner_apply]

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem glue_right_inner (K:Submodule ℂ F) (L:Submodule ℂ E) [K.HasOrthogonalProjection]
    (e:K≃ₗᵢ[ℂ] L) (x y:F) :
    inner ℂ (glueRight K L e x) (glueRight K L e y)=inner ℂ x y := by
  rw [WithLp.prod_inner_apply]
  change inner ℂ ((e (K.orthogonalProjection x)):E) ((e (K.orthogonalProjection y)):E) +
    inner ℂ (x-K.starProjection x) (y-K.starProjection y)=inner ℂ x y
  rw [← Submodule.coe_inner,LinearIsometryEquiv.inner_map_map,Submodule.coe_inner,
    Submodule.coe_orthogonalProjection_apply,Submodule.coe_orthogonalProjection_apply]
  have hx : x-K.starProjection x ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  have hy : y-K.starProjection y ∈ Kᗮ := K.sub_starProjection_mem_orthogonal y
  have h1 : inner ℂ (x-K.starProjection x) (K.starProjection y)=0 :=
    Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem y) hx
  have h2 : inner ℂ (K.starProjection x) (y-K.starProjection y)=0 :=
    Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem x) hy
  calc
    _ = inner ℂ (K.starProjection x+(x-K.starProjection x))
        (K.starProjection y+(y-K.starProjection y)) := by
          simp only [inner_add_left,inner_add_right,h1,h2,zero_add,add_zero]
    _ = _ := by congr 1 <;> abel

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem gram_glue_common_vector (s:S→E) (t:S→F) (h:gram s=gram t)
    [FiniteDimensional ℂ F] (i:S) :
    glueRight (LinearMap.range (gramCoeffMap t)) (LinearMap.range (gramCoeffMap s))
      (gramCommonIso s t h) (t i) = glueLeft (F:=F) (s i) := by
  let K := LinearMap.range (gramCoeffMap t)
  let L := LinearMap.range (gramCoeffMap s)
  let ti:K := ⟨t i,⟨Pi.single i 1,gram_coeff_single t i⟩⟩
  have hp : K.orthogonalProjection (t i)=ti :=
    K.orthogonalProjection_mem_subspace_eq_self ti
  have he : (gramCommonIso s t h ti:E)=s i := gram_common_iso_vector s t h i
  unfold glueRight glueLeft
  change WithLp.toLp 2 ((gramCommonIso s t h (K.orthogonalProjection (t i)):E),
    t i-K.starProjection (t i))=WithLp.toLp 2 (s i,0)
  rw [← Submodule.coe_orthogonalProjection_apply,hp,he]
  change WithLp.toLp 2 (s i,t i-t i)=WithLp.toLp 2 (s i,0)
  simp

end MathLibrary.OpticalCoherence
