import MathLibrary.HomologicalAlgebra.TruncatedStableHom
import Mathlib.Tactic

/-! # An explicit split projector from the highest-coefficient construction

The actual modules are over k[X]/(X⁴) and are the regular module and
its cyclic quotient by X², not an unrelated vector-space model. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace MathLibrary.HomologicalAlgebra.TruncatedExplicitProjector
open MathLibrary.HomologicalAlgebra
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open Polynomial

noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "R" => Trunc k 4
local notation "B" => Block k 4 2
local notation "X" => (Polynomial.X : Polynomial k)
abbrev V := R × B

abbrev q2 : R →ₗ[R] B := q k 4 2
abbrev j2 : B →ₗ[R] R := syzygyInclusion k 4 2 (by decide)

/-- Coefficients below the truncation bound are independent of the chosen
polynomial representative. -/
theorem red_coeff_congr (p s : Polynomial k) (h : red k 4 p = red k 4 s)
    (d : Fin 4) : p.coeff d = s.coeff d := by
  have h' : red k 4 (p-s) = 0 := by rw [map_sub,h,sub_self]
  have hz := (X_pow_dvd_iff.mp ((red_zero k 4 _).mp h')) d d.isLt
  rwa [coeff_sub,sub_eq_zero] at hz

theorem block_coeff_congr (p s : Polynomial k) (h : blockProj k 4 2 p = blockProj k 4 2 s)
    (d : Fin 2) : p.coeff d = s.coeff d := by
  have h' : blockProj k 4 2 (p-s) = 0 := by
    unfold blockProj
    rw [map_sub,map_sub]
    change blockProj k 4 2 p - blockProj k 4 2 s = 0
    rw [h,sub_self]
  have hz := (X_pow_dvd_iff.mp ((block_proj_zero k 4 2 (by decide) _).mp h')) d d.isLt
  rwa [coeff_sub,sub_eq_zero] at hz

def coeffR (f : R) (d : Fin 4) : k :=
  ((Ideal.Quotient.mk_surjective (I := polynomialPowerIdeal k 4)) f).choose.coeff d

def coeffB (g : B) (d : Fin 2) : k :=
  ((block_proj_surj k 4 2) g).choose.coeff d

theorem coeffR_red (p : Polynomial k) (d : Fin 4) :
    coeffR k (red k 4 p) d = p.coeff d :=
  red_coeff_congr k _ _ ((Ideal.Quotient.mk_surjective
    (I := polynomialPowerIdeal k 4)) (red k 4 p)).choose_spec d

theorem coeffB_proj (p : Polynomial k) (d : Fin 2) :
    coeffB k (blockProj k 4 2 p) d = p.coeff d :=
  block_coeff_congr k _ _ ((block_proj_surj k 4 2) (blockProj k 4 2 p)).choose_spec d

/-- The given functional is evaluated using the actual standard truncated
coefficients, each independently well-defined. -/
def lambda (w : V k) : k := coeffR k w.1 3 + coeffB k w.2 1 - coeffR k w.1 1

def v : V k := (1, gen k 4 2)

def T : Module.End R (V k) := x k 4 • (LinearMap.id : V k →ₗ[R] V k)

theorem T_pow_apply (n : ℕ) (w : V k) :
    ((T k)^n) w = (x k 4)^n • w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change (T k ^ n) (T k w) = _
    rw [ih,pow_succ]
    change (x k 4)^n • (x k 4 • w) = ((x k 4)^n * x k 4) • w
    exact (mul_smul ((x k 4)^n) (x k 4) w).symm

theorem T_four_zero : T k ^ 4 = 0 := by
  apply LinearMap.ext
  intro w
  rw [T_pow_apply,x_pow_m]
  change (0:R) • w = 0
  exact zero_smul R w

theorem q_j_zero (g : B) : q2 k (j2 k g) = 0 :=
  (syzygy_exact k 4 2 (by decide) (j2 k g)).2 ⟨g,rfl⟩

/-- The quotient/lift calculation is an equality of actual R-linear
maps. Its formula is f + X²(g − f mod X²). -/
def projector : V k →ₗ[R] R :=
  LinearMap.fst R R B + (j2 k).comp (LinearMap.snd R R B - (q2 k).comp (LinearMap.fst R R B))

theorem projector_apply (f : R) (g : B) :
    projector k (f,g) = f + j2 k (g - q2 k f) := rfl

theorem projector_representatives (f g : Polynomial k) :
    projector k (red k 4 f, blockProj k 4 2 g) =
      red k 4 (f+X^2*(g-f)) := by
  rw [projector_apply]
  change red k 4 f + j2 k (q2 k (red k 4 g) - q2 k (red k 4 f)) = _
  rw [← map_sub,← map_sub,syzygyInclusion_q,regularMul_red,map_add]

theorem T_pow_representatives (n : ℕ) (f g : Polynomial k) :
    ((T k)^n) (red k 4 f,blockProj k 4 2 g) =
      (red k 4 (X^n*f),blockProj k 4 2 (X^n*g)) := by
  rw [T_pow_apply]
  apply Prod.ext
  · exact x_pow_red k 4 n f
  · exact blockMul_proj k 4 n 2 g

/-- The four actual coefficients of the computed projector are precisely
the highest-coefficient formula from the textbook proof. -/
theorem projector_coeff_formula (w : V k) (d : Fin 4) :
    coeffR k (projector k w) d = lambda k (((T k)^(3-d.val)) w) := by
  rcases w with ⟨f,g⟩
  obtain ⟨a,rfl⟩ := (Ideal.Quotient.mk_surjective (I := polynomialPowerIdeal k 4)) f
  obtain ⟨b,rfl⟩ := block_proj_surj k 4 2 g
  change coeffR k (projector k (red k 4 a,blockProj k 4 2 b)) d =
    lambda k (((T k)^(3-d.val)) (red k 4 a,blockProj k 4 2 b))
  rw [projector_representatives,T_pow_representatives,lambda]
  rw [coeffR_red,coeffR_red,coeffB_proj,coeffR_red]
  fin_cases d <;> norm_num [coeff_add,coeff_sub,coeff_X_pow_mul'] <;> ring

def inclusion : R →ₗ[R] V k := LinearMap.prod LinearMap.id (q2 k)

theorem include_apply (r : R) : inclusion k r = (r,q2 k r) := rfl

theorem include_one : inclusion k 1 = v k := rfl

theorem projector_include (r : R) : projector k (inclusion k r) = r := by
  rw [include_apply,projector_apply,sub_self,map_zero,add_zero]

theorem projector_v : projector k (v k) = 1 := projector_include k 1

theorem T_cube_v : ((T k)^3) (v k) = ((x k 4)^3,0) := by
  rw [T_pow_apply]
  apply Prod.ext
  · exact mul_one _
  · change (x k 4)^3 • gen k 4 2 = 0
    have h := gen_annihilated k 4 2
    calc
      (x k 4)^3 • gen k 4 2 = (x k 4) • ((x k 4)^2 • gen k 4 2) := by
        rw [show (x k 4)^3 = x k 4 * (x k 4)^2 from pow_succ' _ _]
        exact mul_smul (x k 4) ((x k 4)^2) (gen k 4 2)
      _ = 0 := by rw [h,smul_zero]

theorem T_cube_v_ne_zero : ((T k)^3) (v k) ≠ 0 := by
  rw [T_cube_v]
  intro h
  have hz : (x k 4)^3 = 0 := congrArg Prod.fst h
  -- polynomial coefficient at degree three witnesses nonvanishing
  have hh : red k 4 (X^3) = 0 := by
    rw [map_pow]
    exact hz
  have hc := (X_pow_dvd_iff.mp ((red_zero k 4 _).mp hh)) 3 (by decide)
  simp at hc

theorem lambda_chain (n : Fin 4) :
    lambda k (((T k)^n.val) (v k)) = if n.val = 3 then 1 else 0 := by
  have h := projector_coeff_formula k (v k) ⟨3-n.val,by omega⟩
  rw [projector_v] at h
  have hn : 3-(3-n.val)=n.val := by omega
  change coeffR k (red k 4 1) ⟨3-n.val,by omega⟩ =
    lambda k (((T k)^(3-(3-n.val))) (v k)) at h
  rw [coeffR_red,hn] at h
  fin_cases n <;> norm_num [Polynomial.coeff_one] at h ⊢ <;> exact h.symm

/-- Exact kernel formula, with no assumption on the coefficients. -/
theorem kernel_iff (f : R) (g : B) :
    projector k (f,g) = 0 ↔ f = -(j2 k g) := by
  rw [projector_apply]
  constructor
  · intro h
    have hq := congrArg (q2 k) h
    rw [map_add,q_j_zero,map_zero,add_zero] at hq
    rw [hq,sub_zero,add_eq_zero_iff_eq_neg] at h
    exact h
  · intro hf
    rw [hf,map_neg,q_j_zero,neg_zero,sub_zero,neg_add_cancel]

def kernelVector : B →ₗ[R] V k := LinearMap.prod (-j2 k) LinearMap.id

theorem kernelVector_apply (g : B) : kernelVector k g = (-(j2 k g),g) := rfl

def kernelEmbedding : B →ₗ[R] LinearMap.ker (projector k) :=
  (kernelVector k).codRestrict _ (by
    intro g
    exact (kernel_iff k _ _).2 rfl)

def kernelEquiv : B ≃ₗ[R] LinearMap.ker (projector k) :=
  LinearEquiv.ofBijective (kernelEmbedding k) ⟨by
    intro g h hh
    exact congrArg (fun z : LinearMap.ker (projector k) => z.val.2) hh, by
    intro z
    refine ⟨z.val.2,Subtype.ext (Prod.ext ?_ rfl)⟩
    exact ((kernel_iff k _ _).1 z.property).symm⟩

theorem kernelEquiv_inverse (z : LinearMap.ker (projector k)) :
    (kernelEquiv k).symm z = z.val.2 := by
  have h := (kernelEquiv k).apply_symm_apply z
  exact congrArg (fun t : LinearMap.ker (projector k) => t.val.2) h

theorem kernel_generator : (kernelVector k) (gen k 4 2) = (-(x k 4)^2,gen k 4 2) := by
  rw [kernelVector_apply,syzygyInclusion_gen]

theorem kernel_span_generator :
    LinearMap.ker (projector k) = Submodule.span R {((-(x k 4)^2,gen k 4 2) : V k)} := by
  apply SetLike.ext
  intro w
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (kernelEquiv k).surjective ⟨w,h⟩
    obtain ⟨r,hr⟩ := (blockIdeal k 4 2 : Submodule R R).mkQ_surjective g
    have hz : w = kernelVector k g := (congrArg Subtype.val hg).symm
    rw [hz,← hr]
    change kernelVector k (q2 k r) ∈ _
    rw [block_q_eq_smul_gen,map_smul,kernel_generator]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro hw
    have hle : Submodule.span R {((-(x k 4)^2,gen k 4 2) : V k)} ≤ LinearMap.ker (projector k) := by
      apply Submodule.span_le.mpr
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz,← kernel_generator]
      exact (kernelEmbedding k (gen k 4 2)).property
    exact hle hw

theorem include_range_span :
    LinearMap.range (inclusion k) = Submodule.span R {v k} := by
  apply le_antisymm
  · rintro z ⟨r,rfl⟩
    rw [show r = r • (1:R) by simp,map_smul,include_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨1,(include_one k).trans hz.symm⟩

/-- Direct sum decomposition by the actual projector and the computed
kernel, with the inverse (r,z) ↦ i(r)+z. -/
def splitEquiv : V k ≃ₗ[R] R × LinearMap.ker (projector k) where
  toFun w := (projector k w,⟨w - inclusion k (projector k w),by
    change projector k (w - inclusion k (projector k w)) = 0
    rw [map_sub,projector_include,sub_self]⟩)
  invFun w := inclusion k w.1 + w.2.val
  left_inv w := by
    change inclusion k (projector k w) + (w - inclusion k (projector k w)) = w
    abel
  right_inv w := by
    rcases w with ⟨r,z⟩
    apply Prod.ext
    · change projector k (inclusion k r + z.val) = r
      rw [map_add,projector_include,z.property,add_zero]
    · apply Subtype.ext
      change inclusion k r + z.val - inclusion k (projector k (inclusion k r + z.val)) = z.val
      rw [map_add,projector_include,z.property,add_zero]
      abel
  map_add' w z := by
    apply Prod.ext
    · exact map_add _ _ _
    · apply Subtype.ext
      change w + z - inclusion k (projector k (w+z)) =
        (w - inclusion k (projector k w)) + (z - inclusion k (projector k z))
      rw [map_add,map_add]
      abel
  map_smul' r w := by
    apply Prod.ext
    · exact map_smul _ _ _
    · apply Subtype.ext
      change r • w - inclusion k (projector k (r • w)) =
        r • (w - inclusion k (projector k w))
      rw [map_smul,map_smul,smul_sub]

end
end MathLibrary.HomologicalAlgebra.TruncatedExplicitProjector
