import MathLibrary.DifferentialGeometry.FlatHodge
import MathLibrary.DifferentialGeometry.HyperbolicJacobi

namespace MathLibrary.DifferentialGeometry.StableSplit
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita

noncomputable section
section Algebra
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Math Workspace anchor: h-b57ee355efe9012d
The transverse tangent-data space is the product of the true kernel of
the metric covector of the initial velocity. This works for every real
tangent space, independently of any chart or Jacobi ODE. -/
def perpendicular (g : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (v : T) : Submodule ℝ T :=
  LinearMap.ker (g v)

theorem perpendicular_read (g : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (v u : T) :
    u ∈ perpendicular g v ↔ g v u=0 := Iff.rfl

abbrev Transverse (g : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (v : T) :=
  perpendicular g v × perpendicular g v

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def stable (κ : ℝ) : Submodule ℝ (W×W) where
  carrier := {d | d.2 = (-κ) • d.1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2+y.2 = (-κ) • (x.1+y.1)
    rw [show x.2=(-κ) • x.1 from hx,show y.2=(-κ) • y.1 from hy,smul_add]
  smul_mem' := by
    intro r x hx
    change r • x.2 = (-κ) • (r • x.1)
    rw [show x.2=(-κ) • x.1 from hx,smul_comm r (-κ)]

def unstable (κ : ℝ) : Submodule ℝ (W×W) where
  carrier := {d | d.2 = κ • d.1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2+y.2 = κ • (x.1+y.1)
    rw [show x.2=κ • x.1 from hx,show y.2=κ • y.1 from hy,smul_add]
  smul_mem' := by
    intro r x hx
    change r • x.2 = κ • (r • x.1)
    rw [show x.2=κ • x.1 from hx,smul_comm r κ]

theorem stable_read (κ : ℝ) (d : W×W) :
    d ∈ stable κ ↔ d.2=(-κ) • d.1 := Iff.rfl

theorem unstable_read (κ : ℝ) (d : W×W) :
    d ∈ unstable κ ↔ d.2=κ • d.1 := Iff.rfl

def minusPosition (κ : ℝ) (d : W×W) : W :=
  (1/2:ℝ) • (d.1-κ⁻¹ • d.2)

def plusPosition (κ : ℝ) (d : W×W) : W :=
  (1/2:ℝ) • (d.1+κ⁻¹ • d.2)

def stablePart (κ : ℝ) (d : W×W) : W×W :=
  (minusPosition κ d,(-κ) • minusPosition κ d)

def unstablePart (κ : ℝ) (d : W×W) : W×W :=
  (plusPosition κ d,κ • plusPosition κ d)

theorem stablePart_mem (κ : ℝ) (d : W×W) : stablePart κ d ∈ stable κ := rfl
theorem unstablePart_mem (κ : ℝ) (d : W×W) : unstablePart κ d ∈ unstable κ := rfl

theorem positions_sum (κ : ℝ) (d : W×W) :
    minusPosition κ d+plusPosition κ d=d.1 := by
  rw [minusPosition,plusPosition,← smul_add]
  rw [show d.1-κ⁻¹ • d.2+(d.1+κ⁻¹ • d.2)=d.1+d.1 by abel,
    ← two_smul ℝ,smul_smul]
  norm_num

theorem positions_difference (κ : ℝ) (d : W×W) :
    -minusPosition κ d+plusPosition κ d=κ⁻¹ • d.2 := by
  rw [minusPosition,plusPosition,← smul_neg,← smul_add]
  rw [show -(d.1-κ⁻¹ • d.2)+(d.1+κ⁻¹ • d.2)=
    κ⁻¹ • d.2+κ⁻¹ • d.2 by abel,← two_smul ℝ,smul_smul]
  norm_num

theorem split_sum (κ : ℝ) (hκ : κ≠0) (d : W×W) :
    stablePart κ d+unstablePart κ d=d := by
  apply Prod.ext
  · exact positions_sum κ d
  · change (-κ) • minusPosition κ d+κ • plusPosition κ d=d.2
    rw [neg_smul,← smul_neg,← smul_add,positions_difference,smul_smul,mul_inv_cancel₀ hκ,one_smul]

theorem split_unique (κ : ℝ) (hκ : κ≠0) (d s t : W×W)
    (hs : s ∈ stable κ) (ht : t ∈ unstable κ) (h : s+t=d) :
    s=stablePart κ d ∧ t=unstablePart κ d := by
  have h1 : s.1+t.1=d.1 := congrArg Prod.fst h
  have h2 : (-κ) • s.1+κ • t.1=d.2 := by
    have H : s.2+t.2=d.2 := congrArg Prod.snd h
    rwa [(stable_read κ s).mp hs,(unstable_read κ t).mp ht] at H
  have hd : κ⁻¹ • d.2 = -s.1+t.1 := by
    rw [← h2,smul_add,smul_smul,smul_smul,mul_neg,inv_mul_cancel₀ hκ,
      neg_one_smul,one_smul]
  have hm : minusPosition κ d=s.1 := by
    rw [minusPosition,← h1,hd,
      show s.1+t.1-(-s.1+t.1)=s.1+s.1 by abel,
      ← two_smul ℝ,smul_smul]
    norm_num
  have hp : plusPosition κ d=t.1 := by
    rw [plusPosition,← h1,hd,
      show s.1+t.1+(-s.1+t.1)=t.1+t.1 by abel,
      ← two_smul ℝ,smul_smul]
    norm_num
  constructor
  · apply Prod.ext
    · exact hm.symm
    · change s.2=(-κ) • minusPosition κ d
      rw [hm]
      exact (stable_read κ s).mp hs
  · apply Prod.ext
    · exact hp.symm
    · change t.2=κ • plusPosition κ d
      rw [hp]
      exact (unstable_read κ t).mp ht

theorem unique_decomposition (κ : ℝ) (hκ : 0<κ) (d : W×W) :
    ∃! st : (W×W)×(W×W),
        st.1 ∈ stable κ ∧ st.2 ∈ unstable κ ∧ st.1+st.2=d := by
  refine ⟨(stablePart κ d,unstablePart κ d),
    ⟨stablePart_mem κ d,unstablePart_mem κ d,split_sum κ hκ.ne' d⟩,?_⟩
  intro st hst
  obtain ⟨hs,ht,h⟩ := hst
  exact Prod.ext (split_unique κ hκ.ne' d st.1 st.2 hs ht h).1
    (split_unique κ hκ.ne' d st.1 st.2 hs ht h).2

/-- Directly in the given tangent space with its metric, the four positions
and velocities in the two reconstructed data pairs remain perpendicular to v. -/
theorem transverse_components (g : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (v : T) (κ : ℝ)
    (d : Transverse g v) :
    g v ((stablePart κ d).1 : T)=0 ∧ g v ((stablePart κ d).2 : T)=0 ∧
    g v ((unstablePart κ d).1 : T)=0 ∧ g v ((unstablePart κ d).2 : T)=0 := by
  exact ⟨(stablePart κ d).1.property,(stablePart κ d).2.property,
    (unstablePart κ d).1.property,(unstablePart κ d).2.property⟩

theorem transverse_positions_explicit (g : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (v : T) (κ : ℝ)
    (d : Transverse g v) :
    ((stablePart κ d).1 : T)=(1/2:ℝ) • ((d.1:T)-κ⁻¹ • (d.2:T)) ∧
    ((unstablePart κ d).1 : T)=(1/2:ℝ) • ((d.1:T)+κ⁻¹ • (d.2:T)) := by
  constructor <;> rfl

end Algebra

section ActualGeometry
variable {n : ℕ} {U : Opens (Euclidean n)} (g : Metric U) (p : U)
variable (v : Tangent (Euclidean n) p)

/-- Specialization to the true curve-quotient tangent spaces and the actual
positive-definite Riemannian metric from Chapter 7. -/
abbrev ActualTransverse := Transverse (g.bilinear p) v

theorem actual_split (κ : ℝ) (hκ : 0<κ) (d : ActualTransverse g p v) :
    ∃! st : ActualTransverse g p v × ActualTransverse g p v,
      st.1 ∈ stable κ ∧ st.2 ∈ unstable κ ∧ st.1+st.2=d :=
  unique_decomposition κ hκ d

theorem actual_perpendicular (κ : ℝ) (d : ActualTransverse g p v) :
    g.bilinear p v ((stablePart κ d).1 : Tangent (Euclidean n) p)=0 ∧
    g.bilinear p v ((stablePart κ d).2 : Tangent (Euclidean n) p)=0 ∧
    g.bilinear p v ((unstablePart κ d).1 : Tangent (Euclidean n) p)=0 ∧
    g.bilinear p v ((unstablePart κ d).2 : Tangent (Euclidean n) p)=0 :=
  transverse_components (g.bilinear p) v κ d

end ActualGeometry
end
end MathLibrary.DifferentialGeometry.StableSplit
