import MathLibrary.DifferentialGeometry.RadialJacobiNorm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

namespace MathLibrary.DifferentialGeometry.ExponentialWarp
open Set Manifold ChartedSpace IsManifold Module
open scoped ContDiff Manifold
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.ConeRadius (conePair)

noncomputable section
variable {ι : Type*} [Fintype ι]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ N]
local notation "FiberModel" => EuclideanSpace ℝ ι
variable {p : N}
local notation "Fiber" => Tangent FiberModel p
local notation "Split" => ℝ × Fiber

/-- The genuine split tangent of the one-dimensional base and the actual
curve-quotient tangent of its fiber. -/
def T (p : N) : ℝ × Tangent FiberModel p := (1,0)
def L (X : Fiber) : Split := (0,X)

theorem split_decompose (A : Split) : A.1 • T (ι:=ι) p+L A.2=A := by
  apply Prod.ext <;> simp [T,L]

variable (h : RiemannianMetric (ι:=ι) (M:=N))

/-- The true source metric realizes a positive symmetric bilinear form
on the actual split tangent space at the given base point. -/
def warpBilin (p : N) (a : ℝ) : LinearMap.BilinForm ℝ (ℝ × Tangent FiberModel p) :=
  LinearMap.mk₂ ℝ (conePair h p a)
    (by intro u v w; simp [conePair,map_add,LinearMap.add_apply]; ring)
    (by intro c v w; simp [conePair,map_smul,LinearMap.smul_apply,smul_eq_mul]; ring)
    (by intro u v w; simp [conePair,map_add]; ring)
    (by intro c v w; simp [conePair,map_smul,smul_eq_mul]; ring)

theorem warpBilin_reading (p : N) (a : ℝ) (A B : ℝ × Tangent FiberModel p) :
    warpBilin h p a A B=A.1*B.1+a^2*h.bilinear p A.2 B.2 := rfl

theorem warpBilin_symm (a : ℝ) (A B : Split) : warpBilin h p a A B=warpBilin h p a B A := by
  rw [warpBilin_reading,warpBilin_reading,h.symmetric p A.2 B.2,mul_comm A.1 B.1]

theorem warpBilin_pos {a : ℝ} (ha : 0<a) (A : Split) (hA : A≠0) : 0<warpBilin h p a A A := by
  rw [warpBilin_reading]
  by_cases H : A.1=0
  · have hs : A.2≠0 := fun hz => hA (Prod.ext H hz)
    rw [H,zero_mul,zero_add]
    exact mul_pos (sq_pos_of_pos ha) (h.positive _ _ hs)
  · have Hs : 0≤h.bilinear p A.2 A.2 := by
      by_cases hz : A.2=0
      · simp [hz]
      · exact (h.positive _ _ hz).le
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr H) (mul_nonneg (sq_nonneg _) Hs)

theorem warpTT (a : ℝ) : warpBilin h p a (T (ι:=ι) p) (T (ι:=ι) p)=1 := by
  simp [warpBilin_reading,T]

theorem warpTL (a : ℝ) (X : Fiber) : warpBilin h p a (T (ι:=ι) p) (L X)=0 := by
  simp [warpBilin_reading,T,L]

theorem warpLT (a : ℝ) (X : Fiber) : warpBilin h p a (L X) (T (ι:=ι) p)=0 := by
  simp [warpBilin_reading,T,L]

theorem warpLL (a : ℝ) (X Y : Fiber) : warpBilin h p a (L X) (L Y)=a^2*h.bilinear p X Y := by
  simp [warpBilin_reading,L]

abbrev CurvatureTensor (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V

/-- Exactly the full operator components (42.3) from the original preceding
theorem, plus the original curvature alternation. This record makes that
source dependency explicit, not a claim to prove the general connection. -/
structure SourceWarp (f : ℝ→ℝ) (r : ℝ) (R : CurvatureTensor Split)
    (Rh : CurvatureTensor Fiber) : Prop where
  first_same : ∀ A C, R A A C=0
  first_skew : ∀ A B C, R A B C= -R B A C
  tXt : ∀ X : Fiber, R (T (ι:=ι) p) (L X) (T (ι:=ι) p)=
    (deriv (deriv f) r/f r) • L X
  tXY : ∀ X Y : Fiber, R (T (ι:=ι) p) (L X) (L Y)=
    (-f r*deriv (deriv f) r*h.bilinear p X Y) • T (ι:=ι) p
  xyT : ∀ X Y : Fiber, R (L X) (L Y) (T (ι:=ι) p)=0
  xyz : ∀ X Y Z : Fiber, R (L X) (L Y) (L Z)=
    L (Rh X Y Z)-(deriv f r)^2 •
      (h.bilinear p Y Z • L X-h.bilinear p X Z • L Y)

/-- The four actual split operator identities extend to *every* triple of
vectors, by explicit trilinearity, including mixed planes. The proof is
not merely comparing the radial and tangent sectional values. -/
theorem constant_from_components (a K : ℝ) (R : CurvatureTensor Split)
    (hTT : ∀ C, R (T (ι:=ι) p) (T (ι:=ι) p) C=0)
    (hsk : ∀ A B C, R A B C= -R B A C)
    (hTX : ∀ X : Fiber, R (T (ι:=ι) p) (L X) (T (ι:=ι) p)=(-K) • L X)
    (hTXY : ∀ X Y : Fiber, R (T (ι:=ι) p) (L X) (L Y)=
      (K*warpBilin h p a (L X) (L Y)) • T (ι:=ι) p)
    (hXYT : ∀ X Y : Fiber, R (L X) (L Y) (T (ι:=ι) p)=0)
    (hXYZ : ∀ X Y Z : Fiber, R (L X) (L Y) (L Z)=K •
      (warpBilin h p a (L Y) (L Z) • L X-warpBilin h p a (L X) (L Z) • L Y))
    (A B C : Split) : R A B C= K • (warpBilin h p a B C • A-warpBilin h p a A C • B) := by
  let T0 : Split := T (ι:=ι) p
  let A' := A.1 • T0+L A.2
  let B' := B.1 • T0+L B.2
  let C' := C.1 • T0+L C.2
  have ha : A'=A := split_decompose A
  have hb : B'=B := split_decompose B
  have hc : C'=C := split_decompose C
  have hXT := hsk (L A.2) (T (ι:=ι) p) (T (ι:=ι) p)
  have hXTY := hsk (L A.2) (T (ι:=ι) p) (L C.2)
  calc
    R A B C=R A' B' C' := by rw [ha,hb,hc]
    _ = K • (warpBilin h p a B' C' • A'-warpBilin h p a A' C' • B') := by
      dsimp only [A',B',C',T0]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        hTT,hXT,hXTY,hTX,hTXY,hXYT,hXYZ,warpTT,warpTL,warpLT,
        smul_eq_mul,smul_zero,add_zero,zero_add,mul_zero,mul_one]
      module
    _ = _ := by rw [ha,hb,hc]

/-- Actual exponential scale and its actual first and second derivatives. -/
theorem exp_derivatives (r : ℝ) :
    0<Real.exp r ∧ deriv Real.exp r=Real.exp r ∧ deriv (deriv Real.exp) r=Real.exp r := by
  exact ⟨Real.exp_pos _,congrFun Real.deriv_exp r,by simp only [Real.deriv_exp]⟩

/-- Math Workspace anchor: h-05d9a170cf392b8e
For the flat-fiber exponential warp, the complete curvature tensor
is the constant −1 tensor, not just its two classes of special planes. -/
theorem exp_constant_tensor (r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.exp r R Rh) (hflat : ∀ X Y Z, Rh X Y Z=0)
    (A B C : Split) : R A B C=(-1:ℝ) •
      (warpBilin h p (Real.exp r) B C • A-warpBilin h p (Real.exp r) A C • B) := by
  apply constant_from_components h (Real.exp r) (-1) R
    (fun C=>H.first_same _ C) H.first_skew
  · intro X
    rw [H.tXt]
    simp only [Real.deriv_exp,div_self (Real.exp_pos r).ne']
    simp
  · intro X Y
    rw [H.tXY,warpLL]
    simp only [Real.deriv_exp]
    congr 1
    ring
  · exact H.xyT
  · intro X Y Z
    rw [H.xyz,Real.deriv_exp,hflat,warpLL,warpLL]
    have hz : L (0:Fiber)=0 := rfl
    rw [hz,zero_sub]
    module

/-- Actual Gram determinant of all two-planes; no special-plane restriction. -/
def gram (a : ℝ) (A B : Split) : ℝ := warpBilin h p a A A*warpBilin h p a B B-(warpBilin h p a A B)^2

theorem basis_gram_pos {a : ℝ} (ha : 0<a) (σ : Submodule ℝ Split) (b : Basis (Fin 2) ℝ σ) :
    0<gram h a (b 0 : Split) (b 1 : Split) := by
  let u : Split := b 0
  let v : Split := b 1
  let g := warpBilin h p a
  have hu : u≠0 := by
    intro hz
    have H : b 0=0 := Subtype.ext hz
    have H' := congrArg (fun x=>b.repr x 0) H
    simp at H'
  have hp : 0<g u u := warpBilin_pos h ha u hu
  let c := g u v/g u u
  have hw : v-c • u≠0 := by
    intro hz
    have H : b 1-c • b 0=0 := Subtype.ext hz
    have H' := congrArg (fun x=>b.repr x 1) H
    simp [map_sub,map_smul] at H'
  have HQ := warpBilin_pos h ha (v-c • u) hw
  have HE : gram h a u v=g u u*g (v-c • u) (v-c • u) := by
    change g u u*g v v-(g u v)^2=g u u*g (v-c • u) (v-c • u)
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [show g v u=g u v from warpBilin_symm h a v u]
    dsimp [c]
    field_simp [hp.ne']
    ring
  change 0<gram h a u v
  rw [HE]
  exact mul_pos hp HQ

def sectionalRatio (a : ℝ) (R : CurvatureTensor Split) (A B : Split) : ℝ :=
  warpBilin h p a (R A B B) A/gram h a A B

/-- Math Workspace anchor: h-05d9a170cf392b8e
Every true two-plane, with an arbitrary basis, has curvature −1 under
the source's given flat-fiber and preceding exact warped tensor formula.
No dimension restriction other than existence of a two-plane is needed. -/
theorem exercise42_2 (r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.exp r R Rh) (hflat : ∀ X Y Z, Rh X Y Z=0)
    (σ : Submodule ℝ Split) (b : Basis (Fin 2) ℝ σ) :
    sectionalRatio h (Real.exp r) R (b 0 : Split) (b 1 : Split)= -1 := by
  let u : Split := b 0
  let v : Split := b 1
  let a := Real.exp r
  let g := warpBilin h p a
  have Hpos := basis_gram_pos h (Real.exp_pos r) σ b
  change g (R u v v) u/gram h a u v= -1
  rw [exp_constant_tensor h r R Rh H hflat u v v]
  change g ((-1:ℝ) • (g v v • u-g u v • v)) u/gram h a u v= -1
  simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  rw [show g v u=g u v from warpBilin_symm h a v u]
  have HG : gram h a u v=g u u*g v v-(g u v)^2 := rfl
  rw [HG]
  change 0<gram h a u v at Hpos
  rw [HG] at Hpos
  apply (div_eq_iff Hpos.ne').mpr
  ring

end
end MathLibrary.DifferentialGeometry.ExponentialWarp
