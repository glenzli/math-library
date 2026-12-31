import MathLibrary.DifferentialGeometry.EntropyTraceBound
import MathLibrary.DifferentialGeometry.OneFormPullback

namespace MathLibrary.DifferentialGeometry.WeightedDimensionSquare
open Set Module Manifold ChartedSpace IsManifold
open scoped ContDiff Manifold Topology BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves (Tangent)
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean)
open MathLibrary.DifferentialGeometry.RiemannianMetrics (RiemannianMetric BilinField)
open MathLibrary.DifferentialGeometry.OneFormPullback (dFunction)
open MathLibrary.DifferentialGeometry.EntropyTraceBound
  (Symmetric traceRead normRead pointwise_bound pointwise_equality metricBasis metricBasis_on basis_repr)
noncomputable section

/-- The exact nonnegative defect of (48.7), valid for arbitrary
real effective dimension N>n>0, not just the numerical exercise. -/
theorem weighted_defect {d N : ℝ} (hd : 0<d) (hN : d<N) (a b : ℝ) :
    a^2/d+b^2/(N-d)-(a-b)^2/N=((N-d)*a+d*b)^2/(d*(N-d)*N) := by
  have hN0 : 0<N := hd.trans hN
  field_simp [hd.ne',sub_ne_zero.mpr (ne_of_gt hN),hN0.ne']
  ring

theorem weighted_cs {d N : ℝ} (hd : 0<d) (hN : d<N) (a b : ℝ) :
    (a-b)^2/N≤a^2/d+b^2/(N-d) := by
  have H : 0≤((N-d)*a+d*b)^2/(d*(N-d)*N) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hN.le)) (hd.trans hN).le)
  rw [←weighted_defect hd hN] at H
  linarith

theorem weighted_equality {d N : ℝ} (hd : 0<d) (hN : d<N) (a b : ℝ) :
    a^2/d+b^2/(N-d)=(a-b)^2/N ↔ a/d= -b/(N-d) := by
  have hN0 : 0<N := hd.trans hN
  have hden : d*(N-d)*N≠0 :=
    mul_ne_zero (mul_ne_zero hd.ne' (sub_ne_zero.mpr (ne_of_gt hN))) hN0.ne'
  rw [←sub_eq_zero,weighted_defect hd hN,div_eq_zero_iff]
  simp only [hden,or_false,pow_eq_zero_iff two_ne_zero]
  constructor
  · intro H
    apply (div_eq_div_iff hd.ne' (sub_ne_zero.mpr (ne_of_gt hN))).2
    linarith
  · intro H
    have HH := (div_eq_div_iff hd.ne' (sub_ne_zero.mpr (ne_of_gt hN))).1 H
    linarith

theorem weighted_strict {d N : ℝ} (hd : 0<d) (hN : d<N) (a b : ℝ)
    (h : a/d≠ -b/(N-d)) :
    (a-b)^2/N<a^2/d+b^2/(N-d) := by
  exact lt_of_le_of_ne (weighted_cs hd hN a b) (Ne.symm (fun heq=>h ((weighted_equality hd hN a b).mp heq)))

section ActualTensor
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
  [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M]
variable (g : RiemannianMetric (ι:=Fin n) (M:=M))

/-- The gradient of an actual smooth scalar is obtained in a true
g-orthonormal basis of the actual curve-quotient tangent space.
Its uniqueness/pairing is derived, not assumed. -/
def grad (f : M→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f) (p : M) :
    Tangent (Euclidean n) p :=
  ∑ i,dFunction f hf p (metricBasis g p i) • metricBasis g p i

theorem grad_pair (f : M→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    (p : M) (v : Tangent (Euclidean n) p) :
    g.bilinear p (grad g f hf p) v=dFunction f hf p v := by
  let B := metricBasis g p
  have hb := metricBasis_on g p
  rw [grad,map_sum,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  calc
    _=∑ i,dFunction f hf p (B i)*B.repr v i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [basis_repr g p B hb v i,g.symmetric p (B i) v]
    _=dFunction f hf p (∑ i,B.repr v i • B i) := by
      rw [map_sum]
      simp only [map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=_ := by rw [B.sum_repr]

theorem grad_unique (f : M→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    (p : M) (X : Tangent (Euclidean n) p)
    (hX : ∀ v,g.bilinear p X v=dFunction f hf p v) : X=grad g f hf p := by
  have H : X-grad g f hf p=0 := by
    apply (MathLibrary.DifferentialGeometry.EntropyTraceBound.metric_nondegenerate g p).1
    intro v
    simp only [map_sub,LinearMap.sub_apply,hX,grad_pair,sub_self]
  exact sub_eq_zero.mp H

/-- In particular the actual weight correction b=⟨grad f,grad u⟩.
This derives the whole second inequality of (48.7) for the true
metric trace and any actual symmetric covariant tensor H; when H
is the Hessian it is exactly the source reading. No general
manifold LC Hessian construction is claimed by this lemma. -/
def driftPair (f u : M→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u) (p : M) : ℝ :=
  g.bilinear p (grad g f hf p) (grad g u hu p)

theorem drift_read (f u : M→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u) (p : M) :
    driftPair g f u hf hu p=dFunction f hf p (grad g u hu p) :=
  grad_pair g f hf p _

theorem tensor_weighted_cs (hn : 0<n) {N : ℝ} (hN : (n:ℝ)<N)
    (H : BilinField (ι:=Fin n) (M:=M)) (hH : Symmetric H)
    (p : M) (b : ℝ) :
    (traceRead g H p-b)^2/N≤normRead g H p+b^2/(N-(n:ℝ)) := by
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  exact (weighted_cs hpos hN (traceRead g H p) b).trans
    (add_le_add (pointwise_bound g hn H hH p) le_rfl)

/-- Both independent equality conditions in (48.7), for real
actual tensors and arbitrary real b. -/
theorem tensor_weighted_equality (hn : 0<n) {N : ℝ} (hN : (n:ℝ)<N)
    (H : BilinField (ι:=Fin n) (M:=M)) (hH : Symmetric H)
    (p : M) (b : ℝ) :
    normRead g H p+b^2/(N-(n:ℝ))=(traceRead g H p-b)^2/N ↔
      H p=(traceRead g H p/(n:ℝ)) • g.bilinear p ∧
        traceRead g H p/(n:ℝ)= -b/(N-(n:ℝ)) := by
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  have h1 := pointwise_bound g hn H hH p
  have h2 := weighted_cs hpos hN (traceRead g H p) b
  constructor
  · intro he
    have e1 : (traceRead g H p)^2/(n:ℝ)=normRead g H p := by linarith
    have e2 : (traceRead g H p)^2/(n:ℝ)+b^2/(N-(n:ℝ))=(traceRead g H p-b)^2/N := by linarith
    exact ⟨(pointwise_equality g hn H hH p).mp e1,
      (weighted_equality hpos hN _ _).mp e2⟩
  · rintro ⟨h1e,h2e⟩
    rw [←(pointwise_equality g hn H hH p).mpr h1e]
    exact (weighted_equality hpos hN _ _).mpr h2e

/-- At a true critical point of the test function (actual vanishing
differential) the source equality forces both a and b to vanish. -/
theorem critical_equality (hn : 0<n) {N : ℝ} (hN : (n:ℝ)<N)
    (H : BilinField (ι:=Fin n) (M:=M)) (hH : Symmetric H) (p : M)
    (f u : M→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u) (hc : dFunction u hu p=0)
    (he : normRead g H p+(driftPair g f u hf hu p)^2/(N-(n:ℝ))=
      (traceRead g H p-driftPair g f u hf hu p)^2/N) :
    traceRead g H p=0 ∧ driftPair g f u hf hu p=0 ∧ H p=0 := by
  have hz : grad g u hu p=0 := by
    rw [←grad_unique g u hu p 0]
    intro v
    rw [hc,map_zero,LinearMap.zero_apply]
  have hb : driftPair g f u hf hu p=0 := by rw [driftPair,hz,map_zero]
  obtain ⟨h1,h2⟩ := (tensor_weighted_equality g hn hN H hH p _).mp he
  rw [hb,neg_zero,zero_div] at h2
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  have ha : traceRead g H p=0 := (div_eq_zero_iff.mp h2).resolve_right hpos.ne'
  rw [ha,zero_div,zero_smul] at h1
  exact ⟨ha,hb,h1⟩

end ActualTensor

/-- Math Workspace anchor: h-b93fc52a1084532b

Exact Exercise 48.2, both signs, the actual (48.7) weighted-CS
inequality values and equality/strictness, together with the
normalization condition in the paired answer. -/
theorem original_exercise :
    ((6:ℝ)^2/3+(-4)^2/(5-3)=20) ∧
    ((6:ℝ)-(-4))^2/5=20 ∧
    ((6:ℝ)/3= -(-4)/(5-3)) ∧
    ((6:ℝ)^2/3+(4:ℝ)^2/(5-3)=20) ∧
    ((6:ℝ)-4)^2/5=4/5 ∧
    ((6:ℝ)-4)^2/5<6^2/3+(4:ℝ)^2/(5-3) := by
  norm_num

end
end MathLibrary.DifferentialGeometry.WeightedDimensionSquare
