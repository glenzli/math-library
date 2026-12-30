import MathLibrary.DifferentialGeometry.SineEinstein

namespace MathLibrary.DifferentialGeometry.ScaledExpEinstein
open Set Manifold ChartedSpace IsManifold Module
open scoped ContDiff Manifold
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.ExponentialWarp
  (T L CurvatureTensor SourceWarp warpBilin warpBilin_symm warpLL constant_from_components
   gram basis_gram_pos sectionalRatio)
open MathLibrary.DifferentialGeometry.SineEinstein (ricci ricci_of_constant)

noncomputable section

/-- The exact exponential scale of the exercise, for its arbitrary a. -/
def scaledExp (a r : ℝ) : ℝ := Real.exp (a*r)

theorem scaledExp_pos (a r : ℝ) : 0<scaledExp a r := Real.exp_pos _

theorem scaledExp_hasDeriv (a r : ℝ) : HasDerivAt (scaledExp a) (a*scaledExp a r) r := by
  have H := (Real.hasDerivAt_exp (a*r)).comp r ((hasDerivAt_id r).const_mul a)
  change HasDerivAt (scaledExp a) _ r at H
  convert H using 1
  unfold scaledExp
  ring

theorem scaledExp_first (a : ℝ) : deriv (scaledExp a)=fun r=>a*scaledExp a r := by
  funext r
  exact (scaledExp_hasDeriv a r).deriv

theorem scaledExp_second (a r : ℝ) : deriv (deriv (scaledExp a)) r=a^2*scaledExp a r := by
  rw [scaledExp_first]
  have H := (scaledExp_hasDeriv a r).const_mul a
  change HasDerivAt (fun t=>a*scaledExp a t) _ r at H
  rw [H.deriv]
  ring

/-- Exactly (43.2) with the given flat slice k=0 and C=−a². -/
theorem exp_einstein_equations (a r : ℝ) :
    deriv (deriv (scaledExp a)) r+(-a^2)*scaledExp a r=0 ∧
    (deriv (scaledExp a) r)^2+(-a^2)*(scaledExp a r)^2=0 := by
  rw [scaledExp_second,scaledExp_first]
  constructor <;> ring

theorem parameter_relation {m : ℕ} (hm : 2≤m) (a : ℝ) :
    (-(m:ℝ)*a^2)/(m:ℝ)= -a^2 := by
  have hm0 : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  field_simp [hm0]

variable {m : ℕ} {N : Type*} [TopologicalSpace N]
variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin m))) ∞ N]
local notation "FiberModel" => EuclideanSpace ℝ (Fin m)
variable {p : N}
local notation "Fiber" => Tangent FiberModel p
local notation "Split" => ℝ × Fiber
variable (h : RiemannianMetric (ι:=Fin m) (M:=N))

/-- The original flat torus premise is its true flat fiber tensor. Applying
exactly the textbook's earlier four warped operator identities yields
complete constant −a² curvature on all actual split tangent triples. -/
theorem exp_constant_tensor (a r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h (scaledExp a) r R Rh) (hflat : ∀ X Y Z, Rh X Y Z=0)
    (A B C : Split) : R A B C=(-a^2) •
      (warpBilin h p (scaledExp a r) B C • A-warpBilin h p (scaledExp a r) A C • B) := by
  have hp := scaledExp_pos a r
  apply constant_from_components h (scaledExp a r) (-a^2) R
    (fun C=>H.first_same _ C) H.first_skew
  · intro X
    rw [H.tXt,scaledExp_second]
    congr 1
    field_simp [hp.ne']
  · intro X Y
    rw [H.tXY,scaledExp_second,warpLL]
    congr 1
    ring
  · exact H.xyT
  · intro X Y Z
    rw [H.xyz,scaledExp_first,hflat,warpLL,warpLL]
    have hz : L (0:Fiber)=0 := rfl
    rw [hz,zero_sub]
    module

/-- Math Workspace anchor: h-7a1de1945d5b26fe
The actual Einstein constant is λ=−ma², via the real Ricci trace of
this complete curvature tensor. No ambient Einstein premise is assumed. -/
theorem exp_ricci (a r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h (scaledExp a) r R Rh) (hflat : ∀ X Y Z, Rh X Y Z=0)
    (U V : Split) : ricci R U V=(-(m:ℝ)*a^2)*warpBilin h p (scaledExp a r) U V := by
  exact (ricci_of_constant (warpBilin h p (scaledExp a r)) (-a^2) R
    (exp_constant_tensor h a r R Rh H hflat) U V).trans (by ring)

/-- Math Workspace anchor: h-7a1de1945d5b26fe
Every actual two-dimensional subspace with any basis has the true
sectional ratio −a², in particular not only the radial or slice planes.
This retains the source's flat fiber and earlier warped tensor premises. -/
theorem exp_sectional (a r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h (scaledExp a) r R Rh) (hflat : ∀ X Y Z, Rh X Y Z=0)
    (σ : Submodule ℝ Split) (b : Basis (Fin 2) ℝ σ) :
    sectionalRatio h (scaledExp a r) R (b 0 : Split) (b 1 : Split)= -a^2 := by
  let u : Split := b 0
  let v : Split := b 1
  let s := scaledExp a r
  let g := warpBilin h p s
  have HGpos := basis_gram_pos h (scaledExp_pos a r) σ b
  change g (R u v v) u/gram h s u v= -a^2
  rw [exp_constant_tensor h a r R Rh H hflat u v v]
  change g ((-a^2:ℝ) • (g v v • u-g u v • v)) u/gram h s u v= -a^2
  simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  rw [show g v u=g u v from warpBilin_symm h s v u]
  have HG : gram h s u v=g u u*g v v-(g u v)^2 := rfl
  rw [HG]
  change 0<gram h s u v at HGpos
  rw [HG] at HGpos
  apply (div_eq_iff HGpos.ne').mpr
  ring

end
end MathLibrary.DifferentialGeometry.ScaledExpEinstein
