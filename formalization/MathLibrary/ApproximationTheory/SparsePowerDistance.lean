import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Logic.Equiv.Fin.Rotate

namespace MathLibrary.ApproximationTheory
open MeasureTheory Matrix Set Filter Polynomial
open scoped ENNReal NNReal InnerProductSpace BigOperators Topology
noncomputable section

/-- Lebesgue measure on the interval; deleting either endpoint does not change it. -/
def sparsePowerMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

abbrev SparsePowerL2 := Lp ℝ 2 sparsePowerMeasure

theorem sparse_power_measure_endpoints :
    sparsePowerMeasure = volume.restrict (Icc 0 1) := restrict_Ioo_eq_restrict_Icc

theorem sparse_power_memLp_iff (a : ℝ) :
    MemLp (fun x : ℝ => x ^ a) 2 sparsePowerMeasure ↔ -(1/2:ℝ)<a := by
  have hm : AEStronglyMeasurable (fun x : ℝ => x^a) sparsePowerMeasure := by
    exact (by fun_prop : Measurable (fun x : ℝ => x^a)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have he : (fun x : ℝ => (x^a)^2) =ᵐ[sparsePowerMeasure] (fun x => x^(a+a)) := by
    have hh := ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))
    filter_upwards [hh] with x hx
    rw [Real.rpow_add hx.1,pow_two]
  rw [integrable_congr he]
  change IntegrableOn (fun x : ℝ => x^(a+a)) (Ioo 0 1) volume ↔ _
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)]
  constructor <;> intro h <;> linarith

def sparsePower (a : ℝ) (ha : -(1/2:ℝ)<a) : SparsePowerL2 :=
  ((sparse_power_memLp_iff a).mpr ha).toLp (fun x => x^a)

theorem sparsePower_ae (a : ℝ) (ha : -(1/2:ℝ)<a) :
    (sparsePower a ha : ℝ → ℝ) =ᵐ[sparsePowerMeasure] (fun x => x^a) :=
  ((sparse_power_memLp_iff a).mpr ha).coeFn_toLp

/-- Math Workspace anchor: h-8d17a0c1185ca5be
实际 Lebesgue L² 的幂向量、精确平方可积边界 λ>−1/2、真内积 1/(λ+ν+1)、有限幂张成空间。 -/
theorem sparse_power_inner (a b : ℝ) (ha : -(1/2:ℝ)<a) (hb : -(1/2:ℝ)<b) :
    ⟪sparsePower a ha,sparsePower b hb⟫_ℝ = 1/(a+b+1) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x : ℝ, x^(a+b) ∂sparsePowerMeasure := by
      apply integral_congr_ae
      have hmem := ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))
      filter_upwards [sparsePower_ae a ha,sparsePower_ae b hb,hmem] with x hxa hxb hx
      rw [hxa,hxb,Real.rpow_add hx.1]
      exact mul_comm _ _
    _ = ∫ x in (0:ℝ)..1, x^(a+b) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),sparsePowerMeasure,restrict_Ioo_eq_restrict_Ioc]
    _ = _ := by
      rw [integral_rpow (Or.inl (by linarith : -1<a+b)),Real.one_rpow,Real.zero_rpow (by linarith : a+b+1≠0),sub_zero]

def sparseCauchy {n : ℕ} (p r : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => 1/(p i+r j))

/-- The full product indexed by ordered pairs i<j, written as a finite double product. -/
def sparseDiffProd {n : ℕ} (p r : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, if i<j then (p j-p i)*(r j-r i) else 1

def sparseDenomProd {n : ℕ} (p r : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, (p i+r j)

theorem sparseDiffProd_succ {n : ℕ} (p r : Fin (n+1) → ℝ) :
    sparseDiffProd p r =
      (∏ i : Fin n, (p i.succ-p 0)*(r i.succ-r 0)) *
      sparseDiffProd (p ∘ Fin.succ) (r ∘ Fin.succ) := by
  unfold sparseDiffProd
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ (f:=fun j => if (0:Fin (n+1))<j then (p j-p 0)*(r j-r 0) else 1)]
  simp only [lt_self_iff_false,if_false,Fin.succ_pos,if_true,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ]
  simp [Fin.succ_lt_succ_iff]

theorem sparseDenomProd_succ {n : ℕ} (p r : Fin (n+1) → ℝ) :
    sparseDenomProd p r =
      (p 0+r 0)*(∏ j : Fin n, (p 0+r j.succ))*(∏ i : Fin n, (p i.succ+r 0)) *
      sparseDenomProd (p ∘ Fin.succ) (r ∘ Fin.succ) := by
  unfold sparseDenomProd
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ (f:=fun j => p 0+r j)]
  simp only [Fin.prod_univ_succ (f:=fun j => p (Fin.succ _) + r j)]
  rw [Finset.prod_mul_distrib]
  simp only [Function.comp_apply]
  ring

private theorem sparseDenom_ne_zero {n : ℕ} (p r : Fin n → ℝ) (h : ∀ i j, p i+r j≠0) :
    sparseDenomProd p r≠0 := by
  unfold sparseDenomProd
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => h i j))

private theorem sparseDiff_ne_zero {n : ℕ} (p r : Fin n → ℝ)
    (hp : Function.Injective p) (hr : Function.Injective r) : sparseDiffProd p r≠0 := by
  unfold sparseDiffProd
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split_ifs with h
  · exact mul_ne_zero (sub_ne_zero.mpr (fun h' => (ne_of_gt h) (hp h'))) (sub_ne_zero.mpr (fun h' => (ne_of_gt h) (hr h')))
  · norm_num

theorem sparseCauchy_schur {n : ℕ} (p r : Fin (n+1) → ℝ)
    (h : ∀ i j, p i+r j≠0) :
    (sparseCauchy p r).det =
      (1/(p 0+r 0))*(∏ i : Fin n, (p i.succ-p 0)/(p i.succ+r 0)) *
        (∏ j : Fin n, (r j.succ-r 0)/(p 0+r j.succ)) *
        (sparseCauchy (p ∘ Fin.succ) (r ∘ Fin.succ)).det := by
  let A := sparseCauchy p r
  let c (i : Fin (n+1)) := if i=0 then 0 else -((p 0+r 0)/(p i+r 0))
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of (fun i j => A i j+c i*A 0 j)
  have hBA : B.det=A.det := det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have hb0 : B 0 0=1/(p 0+r 0) := by simp [B,A,c,sparseCauchy]
  have hbz (i : Fin n) : B i.succ 0=0 := by
    simp [B,A,c,sparseCauchy]
    field_simp [h i.succ 0,h 0 0]
    ring
  let D : Matrix (Fin n) (Fin n) ℝ := B.submatrix Fin.succ Fin.succ
  have hbd : B.det=(1/(p 0+r 0))*D.det := by
    rw [det_succ_column_zero,Fin.sum_univ_succ]
    simp [hb0,hbz,D]
  let u (i : Fin n) := (p i.succ-p 0)/(p i.succ+r 0)
  let v (j : Fin n) := (r j.succ-r 0)/(p 0+r j.succ)
  let M := sparseCauchy (p ∘ Fin.succ) (r ∘ Fin.succ)
  have hd : D=Matrix.of (fun i j => u i*(v j*M i j)) := by
    ext i j
    simp [D,B,A,c,sparseCauchy,u,v,M]
    field_simp [h i.succ j.succ,h i.succ 0,h 0 j.succ,h 0 0]
    ring
  have hdet : D.det=(∏ i,u i)*(∏ j,v j)*M.det := by
    rw [hd,Matrix.det_mul_column]
    change (∏ i, u i)*(Matrix.of (fun i j => v j*M i j)).det = _
    rw [Matrix.det_mul_row]
    ring
  rw [← hBA,hbd,hdet]
  dsimp [u,v,M]
  ring

/-- Math Workspace anchor: h-e7952a1672c60307
任意有限阶真实 Cauchy 行列式等于成对差乘积除全部交叉和乘积。 -/
theorem sparseCauchy_det {n : ℕ} (p r : Fin n → ℝ) (h : ∀ i j, p i+r j≠0) :
    (sparseCauchy p r).det=sparseDiffProd p r/sparseDenomProd p r := by
  induction n with
  | zero => simp [sparseDiffProd,sparseDenomProd]
  | succ n ih =>
    have ht (i j : Fin n) : (p ∘ Fin.succ) i+(r ∘ Fin.succ) j≠0 := h _ _
    rw [sparseCauchy_schur p r h,ih _ _ ht,sparseDiffProd_succ,sparseDenomProd_succ]
    rw [Finset.prod_div_distrib,Finset.prod_div_distrib,Finset.prod_mul_distrib]
    have h0 := h 0 0
    have h1 : (∏ i : Fin n, (p i.succ+r 0))≠0 := Finset.prod_ne_zero_iff.mpr (fun (i : Fin n) _ => h i.succ 0)
    have h2 : (∏ i : Fin n, (p 0+r i.succ))≠0 := Finset.prod_ne_zero_iff.mpr (fun (i : Fin n) _ => h 0 i.succ)
    have h3 := sparseDenom_ne_zero _ _ ht
    field_simp [h0,h1,h2,h3]

theorem sparseCauchy_det_ne_zero {n : ℕ} (p r : Fin n → ℝ)
    (hp : Function.Injective p) (hr : Function.Injective r) (h : ∀ i j, p i+r j≠0) :
    (sparseCauchy p r).det≠0 := by
  rw [sparseCauchy_det p r h]
  exact div_ne_zero (sparseDiff_ne_zero p r hp hr) (sparseDenom_ne_zero p r h)


def sparseGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => ⟪v i,v j⟫_ℝ)

def sparsePowerSpace {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i) :
    Submodule ℝ SparsePowerL2 := Submodule.span ℝ (range (fun i => sparsePower (a i) (ha i)))

private theorem gram_span_finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (v : Fin n → E) :
    FiniteDimensional ℝ (Submodule.span ℝ (range v)) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range v)

private theorem sparse_projection_infDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (z : E) :
    Metric.infDist z (U : Set E)=‖z-U.starProjection z‖ := by
  have hmem := U.starProjection_apply_mem z
  apply le_antisymm
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hmem
  · apply (Metric.le_infDist ⟨_,hmem⟩).mpr
    intro u hu
    rw [dist_eq_norm]
    have horth := U.starProjection_inner_eq_zero z (U.starProjection z-u) (U.sub_mem hmem hu)
    have heq : z-u=(z-U.starProjection z)+(U.starProjection z-u) := by abel
    rw [heq]
    have h := norm_add_sq_real (z-U.starProjection z) (U.starProjection z-u)
    rw [horth] at h
    nlinarith [norm_nonneg (z-U.starProjection z),norm_nonneg ((z-U.starProjection z)+(U.starProjection z-u))]

/-- The augmented Gram determinant after replacing the target row by the actual
orthogonal residual. The result does not require a nonzero augmented determinant. -/
theorem sparse_gram_det_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (v : Fin n → E) (z : E) :
    let U := Submodule.span ℝ (range v)
    (sparseGram (Fin.cons z v)).det =
      Metric.infDist z (U : Set E)^2 * (sparseGram v).det := by
  dsimp
  let U := Submodule.span ℝ (range v)
  haveI : FiniteDimensional ℝ U := gram_span_finite v
  let R := z-U.starProjection z
  let w : Fin (n+1) → E := Fin.cons z v
  let G := sparseGram w
  have hP : U.starProjection z∈U := U.starProjection_apply_mem z
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hP
  let t : Fin (n+1) → ℝ := Fin.cons 1 (fun i => -c i)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := G.updateRow 0 (fun j => ⟪R,w j⟫_ℝ)
  have hrow : (fun j : Fin (n+1) => ⟪R,w j⟫_ℝ) = ∑ i, t i • G i := by
    ext j
    rw [Fin.sum_univ_succ]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.cons_zero,Fin.cons_succ,t,sparseGram,G,w,Matrix.of_apply,Finset.sum_apply]
    dsimp [R]
    rw [inner_sub_left,← hc,sum_inner]
    simp only [real_inner_smul_left,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg,one_mul]
  have hdet : B.det=G.det := by
    unfold B
    rw [hrow,det_updateRow_sum]
    simp [t]
  have hB0 : B 0 0 = ‖R‖^2 := by
    have horth : ⟪R,U.starProjection z⟫_ℝ=0 := U.starProjection_inner_eq_zero z _ hP
    have he : z=R+U.starProjection z := by dsimp [R]; abel
    simp only [B,Matrix.updateRow_self,w,Fin.cons_zero]
    nth_rw 1 [he]
    rw [inner_add_right,horth,add_zero,real_inner_self_eq_norm_sq]
  have hBz (i : Fin n) : B 0 i.succ=0 := by
    simp only [B,Matrix.updateRow_self,w,Fin.cons_succ]
    exact U.starProjection_inner_eq_zero z (v i) (Submodule.subset_span (Set.mem_range_self i))
  have hblock : B.submatrix Fin.succ Fin.succ = sparseGram v := by
    ext i j
    simp [B,G,w,sparseGram]
  have hh : B.det=‖R‖^2*(sparseGram v).det := by
    rw [det_succ_row_zero,Fin.sum_univ_succ]
    simp [hB0,hBz,hblock]
  rw [← sparse_projection_infDist U z] at hh
  exact hdet.symm.trans hh

theorem sparse_gram_distance_ratio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (v : Fin n → E) (z : E) (hG : (sparseGram v).det≠0) :
    Metric.infDist z (Submodule.span ℝ (range v) : Set E)^2 =
      (sparseGram (Fin.cons z v)).det/(sparseGram v).det := by
  rw [sparse_gram_det_distance v z,mul_div_cancel_right₀ _ hG]

theorem sparse_power_gram_eq_cauchy {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i) :
    sparseGram (fun i => sparsePower (a i) (ha i)) =
      sparseCauchy (fun i => a i+1/2) (fun i => a i+1/2) := by
  ext i j
  simp only [sparseGram,sparseCauchy,Matrix.of_apply,sparse_power_inner]
  ring_nf

theorem sparse_power_gram_nonzero {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i)
    (hinj : Function.Injective a) :
    (sparseGram (fun i => sparsePower (a i) (ha i))).det≠0 := by
  rw [sparse_power_gram_eq_cauchy a ha]
  exact sparseCauchy_det_ne_zero _ _
    (fun i j hij => hinj (by linarith)) (fun i j hij => hinj (by linarith))
    (fun i j => by have hi := ha i; have hj := ha j; linarith)

/-- Math Workspace anchor: h-ffefc18476669af3
对任意 q>−1/2、有限互异 λ_j>−1/2，真实 L² 距离平方精确为 1/(2q+1) 乘全部差比分母平方。 -/
theorem sparse_power_distance_sq {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i)
    (hinj : Function.Injective a) (q : ℝ) (hq : -(1/2:ℝ)<q) :
    Metric.infDist (sparsePower q hq) (sparsePowerSpace a ha : Set SparsePowerL2)^2 =
      (1/(2*q+1))*∏ j, ((q-a j)/(q+a j+1))^2 := by
  let v (i : Fin n) := sparsePower (a i) (ha i)
  let z := sparsePower q hq
  have hG := sparse_power_gram_nonzero a ha hinj
  have hratio := sparse_gram_distance_ratio v z hG
  change Metric.infDist z (sparsePowerSpace a ha : Set SparsePowerL2)^2 = _ at hratio
  let b : Fin (n+1) → ℝ := Fin.cons q a
  have hb (i : Fin (n+1)) : -(1/2:ℝ)<b i := Fin.cases hq ha i
  have haug : sparseGram (Fin.cons z v)=sparseGram (fun i => sparsePower (b i) (hb i)) := by
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [hratio,haug,sparse_power_gram_eq_cauchy b hb,sparse_power_gram_eq_cauchy a ha]
  let w (i : Fin n) := a i+1/2
  let u (i : Fin (n+1)) := b i+1/2
  have hu (i j : Fin (n+1)) : u i+u j≠0 := by have hi := hb i; have hj := hb j; dsimp [u]; linarith
  change (sparseCauchy u u).det/(sparseCauchy w w).det=_
  rw [sparseCauchy_schur u u hu]
  have htail : u ∘ Fin.succ=w := rfl
  rw [htail]
  have hw : (sparseCauchy w w).det≠0 := by rw [← sparse_power_gram_eq_cauchy a ha]; exact hG
  rw [mul_div_cancel_right₀ _ hw]
  have h0 : u 0=q+1/2 := rfl
  have he (i : Fin n) : (u i.succ-u 0)/(u i.succ+u 0) = -((q-a i)/(q+a i+1)) := by
    change ((a i+1/2)-(q+1/2))/((a i+1/2)+(q+1/2))=_
    ring_nf
  have he' (i : Fin n) : (u i.succ-u 0)/(u 0+u i.succ) = -((q-a i)/(q+a i+1)) := by
    rw [add_comm (u 0),he]
  simp_rw [he,he',h0]
  rw [mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  · ring_nf
  · apply Finset.prod_congr rfl
    intro i _
    ring


theorem sparse_power_distance {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i)
    (hinj : Function.Injective a) (q : ℝ) (hq : -(1/2:ℝ)<q) :
    Metric.infDist (sparsePower q hq) (sparsePowerSpace a ha : Set SparsePowerL2) =
      (1/Real.sqrt (2*q+1))*∏ j, |(q-a j)/(q+a j+1)| := by
  have hsq := sparse_power_distance_sq a ha hinj q hq
  have hq' : 0<2*q+1 := by linarith
  have hnorm : 0≤Metric.infDist (sparsePower q hq) (sparsePowerSpace a ha : Set SparsePowerL2) := Metric.infDist_nonneg
  have hprod : 0≤∏ j, |(q-a j)/(q+a j+1)| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hR : 0≤(1/Real.sqrt (2*q+1))*∏ j, |(q-a j)/(q+a j+1)| := by positivity
  have he : ((1/Real.sqrt (2*q+1))*∏ j, |(q-a j)/(q+a j+1)|)^2 =
      (1/(2*q+1))*∏ j, ((q-a j)/(q+a j+1))^2 := by
    rw [mul_pow,div_pow,one_pow,Real.sq_sqrt hq'.le,← Finset.prod_pow]
    simp [sq_abs]
  nlinarith

instance sparsePowerProbability : IsProbabilityMeasure sparsePowerMeasure where
  measure_univ := by rw [sparsePowerMeasure,Measure.restrict_apply_univ,Real.volume_Ioo]; norm_num

def naturalPower (n : ℕ) : SparsePowerL2 := sparsePower n (by
  have h : (0:ℝ)≤n := by positivity
  linarith)

theorem naturalPower_ae (n : ℕ) : (naturalPower n : ℝ → ℝ) =ᵐ[sparsePowerMeasure] (fun x => x^n) := by
  have h : (0:ℝ)≤n := by positivity
  filter_upwards [sparsePower_ae (n:ℝ) (by linarith)] with x hx
  simpa [naturalPower,Real.rpow_natCast] using hx

private theorem lp_finite_sum_ae {ι : Type*} (s : Finset ι) (f : ι → SparsePowerL2) :
    (⇑(∑ i ∈ s, f i) : ℝ → ℝ) =ᵐ[sparsePowerMeasure] (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℝ 2 sparsePowerMeasure
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i),ih] with x hx hy
    change (f a+∑ i ∈ s, f i) x = f a x+(∑ i ∈ s, f i) x at hx
    rw [hx,hy,Finset.sum_insert ha]

def sparsePolynomialVector (p : ℝ[X]) : SparsePowerL2 :=
  ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • naturalPower i

theorem sparsePolynomialVector_ae (p : ℝ[X]) :
    (sparsePolynomialVector p : ℝ → ℝ) =ᵐ[sparsePowerMeasure] (fun x => p.eval x) := by
  have ha (i : ℕ) : ((p.coeff i • naturalPower i : SparsePowerL2) : ℝ → ℝ) =ᵐ[sparsePowerMeasure]
      (fun x => p.coeff i*x^i) := by
    filter_upwards [Lp.coeFn_smul (p.coeff i) (naturalPower i),naturalPower_ae i] with x hx hy
    simpa [Pi.smul_apply,smul_eq_mul,hy] using hx
  have hall : ∀ᵐ (x : ℝ) ∂sparsePowerMeasure, ∀ i ∈ Finset.range (p.natDegree+1),
      (p.coeff i • naturalPower i : SparsePowerL2) x = p.coeff i*x^i := by
    classical
    exact (Finset.eventually_all _).mpr (fun i _ => ha i)
  filter_upwards [lp_finite_sum_ae (Finset.range (p.natDegree+1)) (fun i => p.coeff i • naturalPower i),hall] with x hx hh
  rw [sparsePolynomialVector,hx,Polynomial.eval_eq_sum_range]
  exact Finset.sum_congr rfl hh

theorem sparse_natural_powers_dense :
    Dense ((Submodule.span ℝ (range naturalPower)) : Set SparsePowerL2) := by
  let K := Submodule.span ℝ (range naturalPower)
  haveI : sparsePowerMeasure.WeaklyRegular := by unfold sparsePowerMeasure; infer_instance
  haveI : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ sparsePowerMeasure (p:=2) ℝ (by norm_num)
  have hsub : Set.range (BoundedContinuousFunction.toLp 2 sparsePowerMeasure ℝ : BoundedContinuousFunction ℝ ℝ →L[ℝ] SparsePowerL2) ⊆ closure (K:Set SparsePowerL2) := by
    rintro _ ⟨f,rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (f:ℝ→ℝ)
      f.continuous.continuousOn (ε/2) (by positivity)
    let P := sparsePolynomialVector p
    have hPm : P∈K := by
      apply K.sum_mem
      intro i _
      exact K.smul_mem _ (Submodule.subset_span (mem_range_self i))
    refine ⟨P,hPm,?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖BoundedContinuousFunction.toLp 2 sparsePowerMeasure ℝ f-P‖≤ε/2 := by
      have hh : ∀ᵐ x ∂sparsePowerMeasure, ‖(BoundedContinuousFunction.toLp 2 sparsePowerMeasure ℝ f-P : SparsePowerL2) x‖≤ε/2 := by
        have hmem := ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))
        filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 sparsePowerMeasure ℝ f) P,
          BoundedContinuousFunction.coeFn_toLp 2 sparsePowerMeasure ℝ f,sparsePolynomialVector_ae p,hmem] with x hx hf hP hI
        rw [hx,Pi.sub_apply,hf,hP,Real.norm_eq_abs,abs_sub_comm]
        exact (hp x ⟨hI.1.le,hI.2.le⟩).le
      have hb := Lp.norm_le_of_ae_bound (by positivity : 0≤ε/2) hh
      have hμ : measureUnivNNReal sparsePowerMeasure=1 := by
        unfold measureUnivNNReal
        simp
      simpa [hμ] using hb
    linarith
  intro x
  exact closure_minimal hsub isClosed_closure (hd x)

def sparsePowerInfiniteSpace (a : ℕ → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i) : Submodule ℝ SparsePowerL2 :=
  Submodule.span ℝ (range (fun i => sparsePower (a i) (ha i)))

def sparsePowerPrefix (a : ℕ → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i) (n : ℕ) :
    Submodule ℝ SparsePowerL2 := sparsePowerSpace (fun i : Fin n => a i.val) (fun i => ha i.val)

theorem sparse_prefix_mono (a : ℕ → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i) :
    Monotone (sparsePowerPrefix a ha) := by
  intro m n hm
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨⟨i.val,lt_of_lt_of_le i.isLt hm⟩,rfl⟩

theorem sparse_prefix_le_infinite (a : ℕ → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i) (n : ℕ) :
    sparsePowerPrefix a ha n ≤ sparsePowerInfiniteSpace a ha := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨i.val,rfl⟩

theorem sparse_infinite_mem_prefix (a : ℕ → ℝ) (ha : ∀ i, -(1/2:ℝ)<a i)
    {g : SparsePowerL2} (hg : g∈sparsePowerInfiniteSpace a ha) :
    ∃ n : ℕ, g∈sparsePowerPrefix a ha n := by
  apply Submodule.span_induction (p:=fun g _ => ∃ n, g∈sparsePowerPrefix a ha n) _ _ _ _ hg
  · rintro _ ⟨i,rfl⟩
    exact ⟨i+1,Submodule.subset_span ⟨⟨i,by omega⟩,rfl⟩⟩
  · exact ⟨0,(sparsePowerPrefix a ha 0).zero_mem⟩
  · rintro x y _ _ ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨max m n,(sparsePowerPrefix a ha _).add_mem
      (sparse_prefix_mono a ha (le_max_left _ _) hm) (sparse_prefix_mono a ha (le_max_right _ _) hn)⟩
  · rintro c x _ ⟨n,hn⟩
    exact ⟨n,(sparsePowerPrefix a ha n).smul_mem c hn⟩

def sparseMuntzTerm (v : ℝ) : ℝ := v/(1+v^2)
def sparseProductLoss (u v : ℝ) : ℝ := 4*u*v/(u+v)^2

theorem sparse_loss_comparison (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    0<sparseProductLoss u v ∧
    (2*u/max 1 (u^2))*sparseMuntzTerm v ≤ sparseProductLoss u v ∧
    sparseProductLoss u v ≤ (4*u/min 1 (u^2))*sparseMuntzTerm v := by
  have hmin : 0<min (1:ℝ) (u^2) := lt_min (by norm_num) (by positivity)
  have hmax : 0<max (1:ℝ) (u^2) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hsq : 0<(u+v)^2 := by positivity
  have hb1 : min (1:ℝ) (u^2)*(1+v^2)≤(u+v)^2 := by
    have h1 := min_le_right (1:ℝ) (u^2)
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (u^2)) (sq_nonneg v)
    nlinarith
  have hb2 : (u+v)^2≤2*max (1:ℝ) (u^2)*(1+v^2) := by
    have h1 := le_max_right (1:ℝ) (u^2)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (u^2)) (sq_nonneg v)
    nlinarith [sq_nonneg (u-v)]
  refine ⟨by unfold sparseProductLoss; positivity,?_,?_⟩
  · unfold sparseMuntzTerm sparseProductLoss
    rw [div_mul_div_comm]
    -- Use the common numerator 4uv and exact factor of two.
    have he : (2*u*v)/(max 1 (u^2)*(1+v^2))=(4*u*v)/(2*max 1 (u^2)*(1+v^2)) := by
      field_simp
      ring
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) hsq hb2
  · unfold sparseMuntzTerm sparseProductLoss
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hb1

theorem sparse_loss_summable_iff (u : ℝ) (v : ℕ→ℝ) (hu : 0<u) (hv : ∀ j, 0<v j) :
    Summable (fun j => sparseProductLoss u (v j)) ↔ Summable (fun j => sparseMuntzTerm (v j)) := by
  have hmin : 0<min (1:ℝ) (u^2) := lt_min (by norm_num) (by positivity)
  have hmax : 0<max (1:ℝ) (u^2) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC : 0<2*u/max 1 (u^2) := by positivity
  have hnon (j : ℕ) : 0≤sparseMuntzTerm (v j) := by unfold sparseMuntzTerm; exact div_nonneg (hv j).le (by positivity)
  constructor
  · intro h
    have hh := h.of_nonneg_of_le (fun j => mul_nonneg hC.le (hnon j))
      (fun j => (sparse_loss_comparison u (v j) hu (hv j)).2.1)
    exact (summable_mul_left_iff hC.ne').mp hh
  · intro h
    exact (h.mul_left _).of_nonneg_of_le
      (fun j => (sparse_loss_comparison u (v j) hu (hv j)).1.le)
      (fun j => (sparse_loss_comparison u (v j) hu (hv j)).2.2)

theorem sparse_loss_factor (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    ((u-v)/(u+v))^2=1-sparseProductLoss u v := by
  unfold sparseProductLoss
  have h : u+v≠0 := by positivity
  field_simp
  ring

private theorem sparse_product_range_tendsto_zero (t : ℕ→ℝ)
    (ht : ∀ j, 0≤t j ∧ t j≤1) (hs : ¬ Summable t) :
    Tendsto (fun n => ∏ j ∈ Finset.range n, (1-t j)) atTop (nhds 0) := by
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => (ht j).1)).mp hs
  have hneg : Tendsto (fun n => -(∑ j ∈ Finset.range n,t j)) atTop atBot := tendsto_neg_atTop_atBot.comp hsum
  have hexp := Real.tendsto_exp_atBot.comp hneg
  have hnon (n : ℕ) : 0≤∏ j ∈ Finset.range n, (1-t j) :=
    Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (ht j).2)
  have hle (n : ℕ) : (∏ j ∈ Finset.range n, (1-t j))≤Real.exp (-(∑ j ∈ Finset.range n,t j)) := by
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod (fun j _ => sub_nonneg.mpr (ht j).2)
    intro j _
    have h := Real.add_one_le_exp (-t j)
    linarith
  exact squeeze_zero hnon hle hexp

private theorem sparse_product_range_positive (t : ℕ→ℝ)
    (ht : ∀ j, 0≤t j ∧ t j<1) (hs : Summable t) :
    ∃ d : ℝ, 0<d ∧ ∀ n, d≤∏ j ∈ Finset.range n, (1-t j) := by
  let f (j : ℕ) := 1-t j
  have hpos (j : ℕ) : 0<f j := sub_pos.mpr (ht j).2
  have hlog : Summable (fun j => Real.log (f j)) := by
    simpa [f,sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  have hnon (j : ℕ) : Real.log (f j)≤0 := Real.log_nonpos (hpos j).le (by dsimp [f]; linarith [(ht j).1])
  refine ⟨Real.exp (∑' j, Real.log (f j)),Real.exp_pos _,?_⟩
  intro n
  rw [← Real.exp_log (Finset.prod_pos (fun j _ => hpos j)),Real.log_prod (fun j _ => (hpos j).ne')]
  apply Real.exp_le_exp.mpr
  have hh := hlog.neg.sum_le_tsum (Finset.range n) (fun j _ => neg_nonneg.mpr (hnon j))
  simpa [Finset.sum_neg_distrib,tsum_neg] using hh


theorem sparse_prefix_distance_loss (a : ℕ→ℝ) (ha : ∀ j, -(1/2:ℝ)<a j)
    (hinj : Function.Injective a) (q : ℝ) (hq : -(1/2:ℝ)<q) (n : ℕ) :
    Metric.infDist (sparsePower q hq) (sparsePowerPrefix a ha n : Set SparsePowerL2)^2 =
      (1/(2*q+1))*∏ j ∈ Finset.range n, (1-sparseProductLoss (q+1/2) (a j+1/2)) := by
  rw [sparsePowerPrefix,sparse_power_distance_sq _ _ (fun i j h => Fin.ext (hinj h)) q hq]
  have h (j : ℕ) : ((q-a j)/(q+a j+1))^2=1-sparseProductLoss (q+1/2) (a j+1/2) := by
    have he := sparse_loss_factor (q+1/2) (a j+1/2) (by linarith) (by linarith [ha j])
    convert he using 2
    ring_nf
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun j => 1-sparseProductLoss (q+1/2) (a j+1/2)) n]
  exact Finset.prod_congr rfl (fun j _ => h j.val)

/-- Math Workspace anchor: h-f52a8e3dc50152a5
任意互异指数序列 λ_j>−1/2，全部有限幂组合在实际 L² 稠密当且仅当 Σv_j/(1+v_j²) 发散。 -/
theorem sparse_muntz_l2_dense_iff (a : ℕ→ℝ) (ha : ∀ j, -(1/2:ℝ)<a j)
    (hinj : Function.Injective a) :
    Dense (sparsePowerInfiniteSpace a ha : Set SparsePowerL2) ↔
      ¬Summable (fun j => sparseMuntzTerm (a j+1/2)) := by
  let U := sparsePowerInfiniteSpace a ha
  let v (j : ℕ) := a j+1/2
  have hv (j : ℕ) : 0<v j := by dsimp [v]; linarith [ha j]
  have hU : (U:Set SparsePowerL2).Nonempty := ⟨0,U.zero_mem⟩
  constructor
  · intro hd hs
    have hna : Set.range (fun j => Real.log (a j)) ≠ Set.univ := by
      intro he
      exact Set.not_countable_univ (he ▸ Set.countable_range (fun j => Real.log (a j)))
    obtain ⟨x,hx⟩ : (Set.range (fun j => Real.log (a j)))ᶜ.Nonempty := by
      by_contra! h
      apply hna
      ext x
      simp only [Set.mem_univ,iff_true]
      by_contra hn
      have hx : x∈(Set.range (fun j => Real.log (a j)))ᶜ := hn
      rw [h] at hx
      exact hx
    let q := Real.exp x
    have hq0 : 0<q := Real.exp_pos _
    have hq : -(1/2:ℝ)<q := by linarith
    have hqne (j : ℕ) : q≠a j := by
      intro he
      apply hx
      refine ⟨j,?_⟩
      change Real.log (a j)=x
      rw [← he,Real.log_exp]
    let t (j : ℕ) := sparseProductLoss (q+1/2) (v j)
    have ht (j : ℕ) : 0≤t j ∧ t j<1 := by
      have hpos := (sparse_loss_comparison (q+1/2) (v j) (by linarith) (hv j)).1.le
      have hsq : 0<((q+1/2-v j)/(q+1/2+v j))^2 := by
        apply sq_pos_of_ne_zero
        exact div_ne_zero (sub_ne_zero.mpr (fun he => hqne j (by dsimp [v] at he; linarith)))
          (by have hh := hv j; positivity)
      have hh := sparse_loss_factor (q+1/2) (v j) (by linarith) (hv j)
      exact ⟨hpos,by dsimp [t]; linarith⟩
    have hs' : Summable t := (sparse_loss_summable_iff (q+1/2) v (by linarith) hv).mpr hs
    obtain ⟨d,hd0,hdle⟩ := sparse_product_range_positive t ht hs'
    have hpos : 0<(1/(2*q+1))*d := by positivity
    have hdist (g : SparsePowerL2) (hg : g∈U) : (1/(2*q+1))*d ≤ dist (sparsePower q hq) g ^2 := by
      obtain ⟨n,hn⟩ := sparse_infinite_mem_prefix a ha hg
      have hb := Metric.infDist_le_dist_of_mem hn (x:=sparsePower q hq)
      have hc := sparse_prefix_distance_loss a ha hinj q hq n
      have hdd := mul_le_mul_of_nonneg_left (hdle n) (by positivity : 0≤1/(2*q+1))
      change _ ≤ (1/(2*q+1))*∏ j ∈ Finset.range n, (1-sparseProductLoss (q+1/2) (a j+1/2)) at hdd
      rw [← hc] at hdd
      exact hdd.trans (by nlinarith [Metric.infDist_nonneg (x:=sparsePower q hq) (s:=(sparsePowerPrefix a ha n:Set SparsePowerL2)),dist_nonneg (x:=sparsePower q hq) (y:=g)])
    have hh : 0<Real.sqrt ((1/(2*q+1))*d) := Real.sqrt_pos.mpr hpos
    have hclosure := Metric.mem_closure_iff.mp (hd (sparsePower q hq))
    obtain ⟨g,hg,hg'⟩ := hclosure _ hh
    have hlow := hdist g hg
    nlinarith [Real.sq_sqrt hpos.le,dist_nonneg (x:=sparsePower q hq) (y:=g)]
  · intro hs
    have hAll (q : ℝ) (hq : -(1/2:ℝ)<q) : sparsePower q hq∈closure (U:Set SparsePowerL2) := by
      by_cases hmem : ∃ j, a j=q
      · obtain ⟨j,hj⟩ := hmem
        apply subset_closure
        apply Submodule.subset_span
        exact ⟨j,by subst q; rfl⟩
      · let t (j : ℕ) := sparseProductLoss (q+1/2) (v j)
        have ht (j : ℕ) : 0≤t j ∧ t j≤1 := by
          have hpos := (sparse_loss_comparison (q+1/2) (v j) (by linarith) (hv j)).1.le
          have hh := sparse_loss_factor (q+1/2) (v j) (by linarith) (hv j)
          exact ⟨hpos,by dsimp [t]; nlinarith [sq_nonneg ((q+1/2-v j)/(q+1/2+v j))]⟩
        have hs' : ¬Summable t := fun h => hs ((sparse_loss_summable_iff (q+1/2) v (by linarith) hv).mp h)
        have hlim := sparse_product_range_tendsto_zero t ht hs'
        have hlim' : Tendsto (fun n => Metric.infDist (sparsePower q hq) (sparsePowerPrefix a ha n : Set SparsePowerL2)^2) atTop (nhds 0) := by
          have hh := (tendsto_const_nhds (x:=1/(2*q+1))).mul hlim
          simpa only [sparse_prefix_distance_loss a ha hinj q hq,mul_zero,t,v] using hh
        have hi : Metric.infDist (sparsePower q hq) (U:Set SparsePowerL2)^2 ≤ 0 := by
          apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim'
          apply Eventually.of_forall
          intro n
          have hh := Metric.infDist_le_infDist_of_subset (x:=sparsePower q hq) (sparse_prefix_le_infinite a ha n)
            (⟨0,(sparsePowerPrefix a ha n).zero_mem⟩ : (sparsePowerPrefix a ha n:Set SparsePowerL2).Nonempty)
          have hnon : 0≤Metric.infDist (sparsePower q hq) (U:Set SparsePowerL2) := Metric.infDist_nonneg
          nlinarith
        apply (Metric.mem_closure_iff_infDist_zero hU).mpr
        nlinarith
    let K := Submodule.span ℝ (range naturalPower)
    have hsub : (K:Set SparsePowerL2)⊆closure (U:Set SparsePowerL2) := by
      rw [← Submodule.topologicalClosure_coe]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hAll j (by
        have h : (0:ℝ)≤j := by positivity
        linarith)
    intro g
    exact closure_minimal hsub isClosed_closure (sparse_natural_powers_dense g)


def sparseEvenPair : Fin 2 → ℝ := ![0,2]

private theorem sparseEvenPair_valid (i : Fin 2) : -(1/2:ℝ)<sparseEvenPair i := by
  fin_cases i <;> norm_num [sparseEvenPair]

def sparseEvenProjection : SparsePowerL2 := (3/16:ℝ) • naturalPower 0+(15/16:ℝ) • naturalPower 2

private theorem naturalPower_inner (i j : ℕ) :
    ⟪naturalPower i,naturalPower j⟫_ℝ=1/((i:ℝ)+(j:ℝ)+1) :=
  sparse_power_inner _ _ _ _

/-- Math Workspace anchor: h-ba724607da0310d4
精确1/192，实际最优正交投影 3/16+15/16 x²，内积与投影平方范数21/64、目标平方范数1/3。 -/
theorem sparse_even_example :
    Metric.infDist (naturalPower 1) (sparsePowerSpace sparseEvenPair sparseEvenPair_valid : Set SparsePowerL2)^2=1/192 ∧
    (∃ (U : Submodule ℝ SparsePowerL2) (_ : U.HasOrthogonalProjection),
      U=sparsePowerSpace sparseEvenPair sparseEvenPair_valid ∧ U.starProjection (naturalPower 1)=sparseEvenProjection) ∧
    ⟪naturalPower 1,sparseEvenProjection⟫_ℝ=21/64 ∧ ‖sparseEvenProjection‖^2=21/64 ∧
    ‖naturalPower 1‖^2=1/3 := by
  have hinj : Function.Injective sparseEvenPair := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [sparseEvenPair]
  have hdist := sparse_power_distance_sq sparseEvenPair sparseEvenPair_valid hinj 1 (by norm_num)
  rw [Fin.prod_univ_two] at hdist
  norm_num [sparseEvenPair] at hdist
  have hdist' : Metric.infDist (naturalPower 1) (sparsePowerSpace sparseEvenPair sparseEvenPair_valid : Set SparsePowerL2)^2=1/192 := by simpa [naturalPower,sparseEvenPair] using hdist
  let U := sparsePowerSpace sparseEvenPair sparseEvenPair_valid
  haveI : FiniteDimensional ℝ U := gram_span_finite _
  haveI : U.HasOrthogonalProjection := inferInstance
  have h0 : naturalPower 0∈U := Submodule.subset_span ⟨0,by norm_num [naturalPower,sparseEvenPair]⟩
  have h2 : naturalPower 2∈U := Submodule.subset_span ⟨1,by norm_num [naturalPower,sparseEvenPair]⟩
  have hP : sparseEvenProjection∈U := U.add_mem (U.smul_mem _ h0) (U.smul_mem _ h2)
  have horth0 : ⟪naturalPower 1-sparseEvenProjection,naturalPower 0⟫_ℝ=0 := by
    norm_num only [sparseEvenProjection,inner_sub_left,inner_add_left,real_inner_smul_left,naturalPower_inner]
  have horth2 : ⟪naturalPower 1-sparseEvenProjection,naturalPower 2⟫_ℝ=0 := by
    norm_num only [sparseEvenProjection,inner_sub_left,inner_add_left,real_inner_smul_left,naturalPower_inner]
  have horth (w : SparsePowerL2) (hw : w∈U) : ⟪naturalPower 1-sparseEvenProjection,w⟫_ℝ=0 := by
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    rw [← hc,inner_sum,Fin.sum_univ_two]
    have he0 : sparsePower (sparseEvenPair 0) (sparseEvenPair_valid 0)=naturalPower 0 := by norm_num [naturalPower,sparseEvenPair]
    have he1 : sparsePower (sparseEvenPair 1) (sparseEvenPair_valid 1)=naturalPower 2 := by norm_num [naturalPower,sparseEvenPair]
    rw [he0,he1]
    simp [real_inner_smul_right,horth0,horth2]
  have hproj : U.starProjection (naturalPower 1)=sparseEvenProjection := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hP horth
  have hinner : ⟪naturalPower 1,sparseEvenProjection⟫_ℝ=21/64 := by
    norm_num [sparseEvenProjection,inner_add_right,real_inner_smul_right,naturalPower_inner]
  refine ⟨hdist',⟨U,inferInstance,rfl,hproj⟩,hinner,?_,?_⟩
  · have h := horth sparseEvenProjection hP
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hinner] at h
    linarith
  · rw [← real_inner_self_eq_norm_sq,naturalPower_inner]
    norm_num

def sparseHalfPair : Fin 2 → ℝ := ![0,1/2]

private theorem sparseHalfPair_valid (i : Fin 2) : -(1/2:ℝ)<sparseHalfPair i := by
  fin_cases i <;> norm_num [sparseHalfPair]

/-- Math Workspace anchor: h-1f0876aeeea61bdf
真实 x^−1/4 到 span{1,x^1/2} 距离平方2/25；x^−1/2 不在 L²，其平方 x^−1 不可积。 -/
theorem sparse_negative_example :
    Metric.infDist (sparsePower (-1/4) (by norm_num)) (sparsePowerSpace sparseHalfPair sparseHalfPair_valid : Set SparsePowerL2)^2=2/25 ∧
    ¬ MemLp (fun x : ℝ => x^(-(1/2:ℝ))) 2 sparsePowerMeasure ∧
    ¬ IntegrableOn (fun x : ℝ => x^(-1:ℝ)) (Ioo 0 1) volume := by
  have hinj : Function.Injective sparseHalfPair := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [sparseHalfPair] at *
  have h := sparse_power_distance_sq sparseHalfPair sparseHalfPair_valid hinj (-1/4) (by norm_num)
  rw [Fin.prod_univ_two] at h
  norm_num [sparseHalfPair] at h
  exact ⟨by simpa [sparseHalfPair,div_eq_mul_inv] using h,by rw [sparse_power_memLp_iff]; norm_num,by rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)]; norm_num⟩

def positiveIntegerExponents (j : ℕ) : ℝ := (j:ℝ)+1
private theorem positiveIntegerExponents_valid (j : ℕ) : -(1/2:ℝ)<positiveIntegerExponents j := by
  unfold positiveIntegerExponents
  have h : (0:ℝ)≤j := by positivity
  linarith

private theorem positiveIntegerExponents_inj : Function.Injective positiveIntegerExponents := by
  intro i j h
  have he : (i:ℝ)=(j:ℝ) := by dsimp [positiveIntegerExponents] at h; linarith
  exact_mod_cast he

private theorem positiveInteger_product (n : ℕ) :
    (∏ j ∈ Finset.range n, ((j:ℝ)+1)/((j:ℝ)+2))=1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,Nat.cast_succ]
    field_simp
    ring

/-- Math Workspace anchor: h-459fec2bca525fef
实际 1 到 x,…,x^n 的 L² 距离1/(n+1) 趋零；全部同型连续幂组合一致范数误差至少1，零组合精确达到1。 -/
theorem sparse_missing_constant_distance (n : ℕ) :
    Metric.infDist (naturalPower 0) (sparsePowerPrefix positiveIntegerExponents positiveIntegerExponents_valid n : Set SparsePowerL2) =
      1/((n:ℝ)+1) := by
  have h := sparse_power_distance (fun i : Fin n => positiveIntegerExponents i.val)
    (fun i => positiveIntegerExponents_valid i.val) (fun i j h => Fin.ext (positiveIntegerExponents_inj h))
    0 (by norm_num)
  have he0 : naturalPower 0 = sparsePower 0 (by norm_num) := by simp [naturalPower]
  rw [he0,sparsePowerPrefix,h]
  norm_num
  rw [Fin.prod_univ_eq_prod_range (fun i => |-positiveIntegerExponents i / (positiveIntegerExponents i+1)|) n]
  calc
    _ = ∏ i ∈ Finset.range n, ((i:ℝ)+1)/((i:ℝ)+2) := by
      apply Finset.prod_congr rfl
      intro i _
      unfold positiveIntegerExponents
      rw [abs_div,abs_neg,abs_of_nonneg (show 0≤(i:ℝ)+1 by positivity),
        abs_of_nonneg (show 0≤(i:ℝ)+1+1 by positivity)]
      ring
    _ = _ := by simpa [one_div] using positiveInteger_product n

def positiveIntegerCombination (n : ℕ) (c : Fin n → ℝ) : C(Icc (0:ℝ) 1,ℝ) :=
  (∑ i : Fin n, C (c i)*X^(i.val+1)).toContinuousMapOn _

theorem sparse_missing_constant_uniform (n : ℕ) :
    (∀ c : Fin n → ℝ, 1≤‖(1:C(Icc (0:ℝ) 1,ℝ))-positiveIntegerCombination n c‖) ∧
    ‖(1:C(Icc (0:ℝ) 1,ℝ))-positiveIntegerCombination n 0‖=1 := by
  letI : Nonempty (Icc (0:ℝ) 1) := ⟨⟨0,by norm_num⟩⟩
  have hz (c : Fin n → ℝ) : positiveIntegerCombination n c ⟨0,by norm_num⟩=0 := by
    simp [positiveIntegerCombination,Polynomial.eval_finset_sum]
  constructor
  · intro c
    have hh := ContinuousMap.norm_coe_le_norm ((1:C(Icc (0:ℝ) 1,ℝ))-positiveIntegerCombination n c) ⟨0,by norm_num⟩
    change |1-positiveIntegerCombination n c ⟨0,by norm_num⟩|≤_ at hh
    rw [hz] at hh
    simpa using hh
  · have hZ : positiveIntegerCombination n 0=0 := by
      ext x
      simp [positiveIntegerCombination]
    rw [hZ,sub_zero,norm_one]

theorem sparse_missing_constant_tends_zero :
    Tendsto (fun n => Metric.infDist (naturalPower 0)
      (sparsePowerPrefix positiveIntegerExponents positiveIntegerExponents_valid n : Set SparsePowerL2)) atTop (nhds 0) := by
  simpa only [sparse_missing_constant_distance] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

/-- Explicit quantitative log bound for all t in [0,1/2]. -/
theorem sparse_log_one_sub_bound (t : ℝ) (_ht : 0≤t) (ht2 : t≤1/2) :
    t≤ -Real.log (1-t) ∧ -Real.log (1-t)≤t+2*t^2 := by
  have hpos : 0<1-t := by linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h2
  refine ⟨by linarith, h2.trans ?_⟩
  have heq : (1-t)⁻¹-1=t/(1-t) := by field_simp; ring
  rw [heq]
  apply (div_le_iff₀ hpos).mpr
  nlinarith [mul_nonneg (sq_nonneg t) (show 0≤1-2*t by linarith)]

def sparseDyadicExponents (j : ℕ) : ℝ := (2:ℝ)^(j+1)
private theorem sparseDyadicExponents_valid (j : ℕ) : -(1/2:ℝ)<sparseDyadicExponents j := by
  unfold sparseDyadicExponents
  have h : (0:ℝ)≤2^(j+1) := by positivity
  linarith
private theorem sparseDyadicExponents_inj : Function.Injective sparseDyadicExponents := by
  intro i j h
  unfold sparseDyadicExponents at h
  have hinj := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective h
  omega

def dyadicDistanceLoss (j : ℕ) : ℝ := 3/(sparseDyadicExponents j+2)

private theorem dyadicDistanceLoss_bound (j : ℕ) :
    0<dyadicDistanceLoss j ∧ dyadicDistanceLoss j<1 ∧
      dyadicDistanceLoss (j+1)≤1/2 ∧ dyadicDistanceLoss (j+1)≤(3/4)*(1/2:ℝ)^j := by
  have hpow : (2:ℝ)≤2^(j+1) := by
    rw [pow_succ]
    have h : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    linarith
  have hpow' : (4:ℝ)≤2^(j+1+1) := by
    rw [pow_succ]
    linarith
  unfold dyadicDistanceLoss sparseDyadicExponents
  refine ⟨by positivity,?_,?_,?_⟩
  · exact (div_lt_iff₀ (by positivity : 0<(2:ℝ)^(j+1)+2)).mpr (by linarith)
  · exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^(j+1+1)+2)).mpr (by linarith)
  · calc
      _ ≤ 3/(2:ℝ)^(j+1+1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = (3/4)*(1/2:ℝ)^j := by
        rw [pow_succ,pow_succ,div_pow,one_pow]
        field_simp
        ring

private theorem dyadicDistanceLoss_first : dyadicDistanceLoss 0=3/4 := by norm_num [dyadicDistanceLoss,sparseDyadicExponents]

private theorem dyadic_tail_sum_bound (n : ℕ) : ∑ j ∈ Finset.range n, dyadicDistanceLoss (j+1) ≤ 3/2 := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, (3/4:ℝ)*(1/2:ℝ)^j :=
      Finset.sum_le_sum (fun j _ => (dyadicDistanceLoss_bound j).2.2.2)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith [sum_geometric_two_le n]

theorem sparse_dyadic_positive_distance (n : ℕ) :
    Real.exp (-3)/(4*Real.sqrt 3) ≤ Metric.infDist (naturalPower 1)
      (sparsePowerPrefix sparseDyadicExponents sparseDyadicExponents_valid n : Set SparsePowerL2) := by
  have h := sparse_power_distance (fun i : Fin n => sparseDyadicExponents i.val) (fun i => sparseDyadicExponents_valid i.val)
    (fun i j h => Fin.ext (sparseDyadicExponents_inj h)) 1 (by norm_num)
  have he1 : naturalPower 1 = sparsePower 1 (by norm_num) := by simp [naturalPower]
  rw [he1,sparsePowerPrefix,h]
  have he (j : ℕ) : |(1-sparseDyadicExponents j)/(1+sparseDyadicExponents j+1)|=1-dyadicDistanceLoss j := by
    have hpow : (2:ℝ)≤2^(j+1) := by
      rw [pow_succ]
      have h : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
      linarith
    have hp : 0<sparseDyadicExponents j+2 := by unfold sparseDyadicExponents; positivity
    have hn : 1-sparseDyadicExponents j ≤ 0 := by dsimp [sparseDyadicExponents]; linarith
    have he : 1+sparseDyadicExponents j+1=sparseDyadicExponents j+2 := by ring
    rw [he,abs_div,abs_of_nonpos hn,abs_of_pos hp]
    unfold dyadicDistanceLoss
    field_simp
    ring
  have hprod : (1/4)*Real.exp (-3)≤∏ j ∈ Finset.range n, (1-dyadicDistanceLoss j) := by
    cases n with
    | zero =>
      simp
      have hE : Real.exp (-3)≤1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith [Real.exp_pos (-3)]
    | succ n =>
      rw [show n+1=1+n by omega,Finset.prod_range_add]
      simp only [Finset.prod_range_one,dyadicDistanceLoss_first]
      have htail (j : ℕ) : 0<1-dyadicDistanceLoss (1+j) := sub_pos.mpr (dyadicDistanceLoss_bound (1+j)).2.1
      have ht : 0<∏ j ∈ Finset.range n, (1-dyadicDistanceLoss (1+j)) := Finset.prod_pos (fun j _ => htail j)
      have hlog : -(3:ℝ)≤Real.log (∏ j ∈ Finset.range n, (1-dyadicDistanceLoss (1+j))) := by
        rw [Real.log_prod (fun j _ => (htail j).ne')]
        have hl (j : ℕ) : -2*dyadicDistanceLoss (1+j)≤Real.log (1-dyadicDistanceLoss (1+j)) := by
          have ht0 := (dyadicDistanceLoss_bound (1+j)).1.le
          have ht2 := (dyadicDistanceLoss_bound j).2.2.1
          rw [Nat.add_comm 1 j]
          have h := (sparse_log_one_sub_bound _ (dyadicDistanceLoss_bound (j+1)).1.le ht2).2
          nlinarith [mul_nonneg (dyadicDistanceLoss_bound (j+1)).1.le (show 0≤1-2*dyadicDistanceLoss (j+1) by linarith)]
        have hs := Finset.sum_le_sum (s:=Finset.range n) (fun j _ => hl j)
        rw [← Finset.mul_sum] at hs
        have hsum := dyadic_tail_sum_bound n
        simp only [Nat.add_comm 1] at hs ⊢
        linarith
      have he := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log ht] at he
      nlinarith
  have hrewrite : (∏ j : Fin n, |(1-sparseDyadicExponents j.val)/(1+sparseDyadicExponents j.val+1)|) = ∏ j ∈ Finset.range n, (1-dyadicDistanceLoss j) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => 1-dyadicDistanceLoss j) n]
    exact Finset.prod_congr rfl (fun j _ => he j.val)
  rw [hrewrite]
  norm_num
  have hC : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0≤1/Real.sqrt 3 by positivity)
  calc
    _ = (1/Real.sqrt 3)*(1/4*Real.exp (-3)) := by field_simp
    _ ≤ _ := by simpa [one_div] using hmul

/-- Math Workspace anchor: h-59ad956b3afaa668
λ_j=2^j 的所有实际有限前缀及无限幂张成, x 的真实 L² 距离统一至少 e^(−3)/(4√3)>0。 -/
theorem sparse_dyadic_infinite_distance :
    0 < Real.exp (-3)/(4*Real.sqrt 3) ∧
    Real.exp (-3)/(4*Real.sqrt 3) ≤ Metric.infDist (naturalPower 1)
      (sparsePowerInfiniteSpace sparseDyadicExponents sparseDyadicExponents_valid : Set SparsePowerL2) := by
  refine ⟨by positivity,?_⟩
  apply (Metric.le_infDist ⟨0,Submodule.zero_mem _⟩).mpr
  intro g hg
  obtain ⟨n,hn⟩ := sparse_infinite_mem_prefix sparseDyadicExponents sparseDyadicExponents_valid hg
  exact (sparse_dyadic_positive_distance n).trans (Metric.infDist_le_dist_of_mem hn)


def sparseArithmeticExponents (c : ℝ) (j : ℕ) : ℝ := c*((j:ℝ)+1)

private theorem sparseArithmetic_valid (c : ℝ) (hc : 0<c) (j : ℕ) :
    -(1/2:ℝ)<sparseArithmeticExponents c j := by
  have h : 0<sparseArithmeticExponents c j := by unfold sparseArithmeticExponents; positivity
  linarith

private theorem sparseArithmetic_injective (c : ℝ) (hc : 0<c) :
    Function.Injective (sparseArithmeticExponents c) := by
  intro i j h
  unfold sparseArithmeticExponents at h
  have he := mul_left_cancel₀ hc.ne' h
  exact_mod_cast (show (i:ℝ)=(j:ℝ) by linarith)

def arithmeticDistanceFactor (c q : ℝ) (j : ℕ) : ℝ :=
  |(q-sparseArithmeticExponents c j)/(q+sparseArithmeticExponents c j+1)|

def arithmeticLogRemainder (c q : ℝ) (j : ℕ) : ℝ :=
  Real.log (arithmeticDistanceFactor c q j)+((2*q+1)/c)/((j:ℝ)+1)

/-- The log product discrepancy is summable, with an explicit O(j^-2) bound
from the exact logarithm remainder and an exact reciprocal difference. -/
theorem arithmetic_log_remainder_bound (c q : ℝ) (hc : 0<c) (hq : -(1/2:ℝ)<q) :
    ∃ K≥0, ∃ N : ℕ, ∀ j≥N, |arithmeticLogRemainder c q j|≤K/((j:ℝ)+1)^2 := by
  let A := 2*q+1
  let α := A/c
  have hA : 0<A := by dsimp [A]; linarith
  have hα : 0<α := div_pos hA hc
  have hq1 : 0<q+1 := by linarith
  let K := 2*α^2+A*(q+1)/c^2
  obtain ⟨N,hN⟩ := exists_nat_gt (max (q/c) (2*α))
  refine ⟨K,by dsimp [K]; positivity,N,?_⟩
  intro j hj
  let J := (j:ℝ)+1
  have hJ : 0<J := by dsimp [J]; positivity
  have hNJ : (N:ℝ)≤J := by
    have hh : (N:ℝ)≤j := by exact_mod_cast hj
    dsimp [J]; linarith
  have hqJ : q<c*J := by
    have hh := (div_lt_iff₀ hc).mp ((lt_of_le_of_lt (le_max_left _ _) hN).trans_le hNJ)
    simpa [mul_comm] using hh
  have hαJ : 2*α<J := ((lt_of_le_of_lt (le_max_right _ _) hN).trans_le hNJ)
  let t := A/(c*J+q+1)
  have hden : 0<c*J+q+1 := by nlinarith [mul_pos hc hJ]
  have ht : 0<t := div_pos hA hden
  have htα : t≤α/J := by
    have heq : α/J=A/(c*J) := by dsimp [α]; field_simp
    rw [heq]
    exact div_le_div_of_nonneg_left hA.le (mul_pos hc hJ) (by linarith)
  have ht2 : t≤1/2 := htα.trans ((div_le_iff₀ hJ).mpr (by linarith))
  have heq : arithmeticDistanceFactor c q j=1-t := by
    unfold arithmeticDistanceFactor sparseArithmeticExponents
    change |(q-c*J)/(q+c*J+1)|=1-t
    rw [abs_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hqJ) (by linarith))]
    dsimp [t,A]
    field_simp [hden.ne',show q+c*J+1≠0 by linarith]
    ring
  have hlog := sparse_log_one_sub_bound t ht.le ht2
  have hsmall : 0≤α/J-t := sub_nonneg.mpr htα
  have htdiff : α/J-t ≤ (A*(q+1)/c^2)/J^2 := by
    have hE : α/J-t=A*(q+1)/((c*J)*(c*J+q+1)) := by dsimp [α,t]; field_simp; ring
    rw [hE]
    have hE' : (A*(q+1)/c^2)/J^2=A*(q+1)/(c*J)^2 := by field_simp
    rw [hE']
    exact div_le_div_of_nonneg_left (mul_nonneg hA.le hq1.le) (by positivity) (by nlinarith [mul_pos (mul_pos hc hJ) hq1])
  have htSq : t^2≤α^2/J^2 := by
    rw [← div_pow]
    nlinarith
  change |Real.log (arithmeticDistanceFactor c q j)+α/J|≤K/J^2
  rw [heq,abs_le]
  have heK : K/J^2=2*(α^2/J^2)+(A*(q+1)/c^2)/J^2 := by dsimp [K]; ring
  rw [heK]
  constructor <;> linarith

theorem arithmetic_log_remainder_summable (c q : ℝ) (hc : 0<c) (hq : -(1/2:ℝ)<q) :
    Summable (arithmeticLogRemainder c q) := by
  obtain ⟨K,_,N,hN⟩ := arithmetic_log_remainder_bound c q hc hq
  have hs : Summable (fun j : ℕ => 1/((j:ℝ)+1)^2) := by
    have hh := (summable_nat_add_iff (f:=fun j : ℕ => 1/(j:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow (p:=2).mpr (by norm_num))
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  apply (hs.mul_left K).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [Real.norm_eq_abs,mul_one_div]
  exact hN j hj

/-- Math Workspace anchor: h-c13952bc2b0ea764
λ_j=cj、c>0、q>−1/2 且不在指数表，真实 L² 距离与 n^{−(2q+1)/c} 同阶（对所有 n≥1 两个正倍数）。 -/
theorem sparse_arithmetic_distance_asymptotic (c q : ℝ) (hc : 0<c) (hq : -(1/2:ℝ)<q)
    (hneq : ∀ j, q≠sparseArithmeticExponents c j) :
    ∃ C₁ C₂ : ℝ, 0<C₁ ∧ 0<C₂ ∧ ∀ n : ℕ, 0<n →
      C₁*(n:ℝ)^(-((2*q+1)/c)) ≤ Metric.infDist (sparsePower q hq)
        (sparsePowerPrefix (sparseArithmeticExponents c) (sparseArithmetic_valid c hc) n : Set SparsePowerL2) ∧
      Metric.infDist (sparsePower q hq)
        (sparsePowerPrefix (sparseArithmeticExponents c) (sparseArithmetic_valid c hc) n : Set SparsePowerL2) ≤
      C₂*(n:ℝ)^(-((2*q+1)/c)) := by
  let α := (2*q+1)/c
  have hα : 0<α := div_pos (by linarith) hc
  have hs := arithmetic_log_remainder_summable c q hc hq
  let K := ∑' j, |arithmeticLogRemainder c q j|
  have hK : 0≤K := tsum_nonneg (fun _ => abs_nonneg _)
  let C := 1 / Real.sqrt (2*q+1)
  have hC : 0<C := div_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨C*Real.exp (-(K+α)),C*Real.exp (K+α),
    mul_pos hC (Real.exp_pos _),mul_pos hC (Real.exp_pos _),?_⟩
  intro n hn
  have hnp : (0:ℝ)<n := by exact_mod_cast hn
  let P := ∏ j ∈ Finset.range n, arithmeticDistanceFactor c q j
  have hfac (j : ℕ) : 0<arithmeticDistanceFactor c q j := by
    unfold arithmeticDistanceFactor
    apply abs_pos.mpr
    exact div_ne_zero (sub_ne_zero.mpr (hneq j)) (by have h := sparseArithmetic_valid c hc j; linarith)
  have hp : 0<P := Finset.prod_pos (fun j _ => hfac j)
  have hsum : |∑ j ∈ Finset.range n, arithmeticLogRemainder c q j|≤K :=
    (Finset.abs_sum_le_sum_abs _ _).trans (hs.abs.sum_le_tsum _ (fun j _ => abs_nonneg _))
  let H := (harmonic n:ℝ)
  have hh1 : Real.log n≤H := by
    exact (Real.log_le_log hnp (by norm_num : (n:ℝ)≤((n+1:ℕ):ℝ))).trans (log_add_one_le_harmonic n)
  have hh2 : H≤1+Real.log n := harmonic_le_one_add_log n
  have hH : H=∑ j ∈ Finset.range n, 1/((j:ℝ)+1) := by
    simp [H,harmonic,one_div,Nat.cast_add]
  have hlogsum : (∑ j ∈ Finset.range n, arithmeticLogRemainder c q j)=Real.log P+α*H := by
    unfold arithmeticLogRemainder
    rw [Finset.sum_add_distrib,Real.log_prod (fun j _ => (hfac j).ne'),hH,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [α]
    ring
  rw [hlogsum,abs_le] at hsum
  have hA : -(K+α)≤Real.log P+α*Real.log n := by
    nlinarith [mul_le_mul_of_nonneg_left hh2 hα.le,hsum.1]
  have hB : Real.log P+α*Real.log n≤K+α := by
    nlinarith [mul_le_mul_of_nonneg_left hh1 hα.le,hsum.2]
  have hlow : Real.exp (-(K+α))*(n:ℝ)^(-α) ≤ P := by
    rw [Real.rpow_def_of_pos hnp,← Real.exp_add,← Real.exp_log hp,Real.exp_le_exp]
    linarith
  have hhi : P≤Real.exp (K+α)*(n:ℝ)^(-α) := by
    rw [Real.rpow_def_of_pos hnp,← Real.exp_add,← Real.exp_log hp,Real.exp_le_exp]
    linarith
  have hd := sparse_power_distance (fun j : Fin n => sparseArithmeticExponents c j.val)
    (fun j => sparseArithmetic_valid c hc j.val) (fun i j h => Fin.ext (sparseArithmetic_injective c hc h)) q hq
  change Metric.infDist (sparsePower q hq)
      (sparsePowerPrefix (sparseArithmeticExponents c) (sparseArithmetic_valid c hc) n:Set SparsePowerL2)=_
      at hd
  have hd' : Metric.infDist (sparsePower q hq)
      (sparsePowerPrefix (sparseArithmeticExponents c) (sparseArithmetic_valid c hc) n:Set SparsePowerL2)=C*P := by
    rw [hd]
    change C*(∏ j : Fin n, arithmeticDistanceFactor c q j.val)=C*P
    rw [Fin.prod_univ_eq_prod_range]
  rw [hd']
  change (C*Real.exp (-(K+α)))*(n:ℝ)^(-α)≤C*P ∧ C*P≤(C*Real.exp (K+α))*(n:ℝ)^(-α)
  rw [mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hlow hC.le,mul_le_mul_of_nonneg_left hhi hC.le⟩


/-- Math Workspace anchor: h-553c5efdf163dec7
实际 Hilbert 正交投影 Gram 行列式比给精确距离平方。 -/
theorem sparse_gram_appended_distance_ratio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v : Fin n → E) (z : E) (hG : (sparseGram v).det≠0) :
    Metric.infDist z (Submodule.span ℝ (range v) : Set E)^2 =
      (sparseGram (Fin.snoc v z)).det/(sparseGram v).det := by
  have he : sparseGram (Fin.snoc v z) =
      (sparseGram (Fin.cons z v)).submatrix (finRotate _) (finRotate _) := by
    ext i j
    simp only [sparseGram,Matrix.of_apply,Matrix.submatrix_apply]
    rw [Fin.snoc_eq_cons_rotate]
  rw [he,Matrix.det_submatrix_equiv_self]
  exact sparse_gram_distance_ratio v z hG

theorem sparse_muntz_diverging_exponents (a : ℕ→ℝ) (h : Tendsto a atTop atTop) :
    Summable (fun j => sparseMuntzTerm (a j+1/2)) ↔ Summable (fun j => 1/a j) := by
  have hb : ∀ᶠ j in atTop, (1:ℝ)≤a j := (tendsto_atTop.mp h) 1
  have hcmp (x : ℝ) (hx : 1≤x) :
      0≤sparseMuntzTerm (x+1/2) ∧ 1/(3*x)≤sparseMuntzTerm (x+1/2) ∧ sparseMuntzTerm (x+1/2)≤1/x := by
    let y := x+1/2
    have hy : 1≤y := by dsimp [y]; linarith
    have hyp : 0<y := by linarith
    have hxp : 0<x := by linarith
    change 0≤sparseMuntzTerm y ∧ 1/(3*x)≤sparseMuntzTerm y ∧ sparseMuntzTerm y≤1/x
    unfold sparseMuntzTerm
    refine ⟨by positivity,?_,?_⟩
    · apply (div_le_div_iff₀ (by positivity : 0<3*x) (by positivity : 0<1+y^2)).mpr
      have hyx : y≤3/2*x := by dsimp [y]; linarith
      nlinarith [mul_le_mul_of_nonneg_right hyx hyp.le,sq_nonneg (y-1),mul_nonneg (sub_nonneg.mpr hy) (add_nonneg (by norm_num : (0:ℝ)≤1) hyp.le)]
    · apply (div_le_div_iff₀ (by positivity : 0<1+y^2) hxp).mpr
      have hxy : x≤y := by dsimp [y]; linarith
      nlinarith [mul_le_mul_of_nonneg_right hxy hyp.le]
  constructor
  · intro hs
    have hs' : Summable (fun j => (1/3:ℝ)*(1/a j)) := by
      apply hs.of_norm_bounded_eventually_nat
      filter_upwards [hb] with j hj
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      rw [mul_one_div,div_div, mul_comm (3:ℝ)]
      simpa [mul_comm] using (hcmp _ hj).2.1
    exact (summable_mul_left_iff (by norm_num : (1/3:ℝ)≠0)).mp hs'
  · intro hs
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [hb] with j hj
    rw [Real.norm_eq_abs,abs_of_nonneg (hcmp _ hj).1]
    exact (hcmp _ hj).2.2

private theorem sparse_small_term_iff (v : ℕ→ℝ) (hv : ∀ j, 0<v j ∧ v j≤1) :
    Summable (fun j => sparseMuntzTerm (v j)) ↔ Summable v := by
  have hcmp (j : ℕ) : 0≤sparseMuntzTerm (v j) ∧ (1/2)*(v j)≤sparseMuntzTerm (v j) ∧ sparseMuntzTerm (v j)≤v j := by
    have hp := (hv j).1
    have h1 := (hv j).2
    unfold sparseMuntzTerm
    refine ⟨by positivity,?_,?_⟩
    · apply (le_div_iff₀ (by positivity : 0<1+(v j)^2)).mpr
      have hsq : (v j)^2≤1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq hp.le]
    · apply (div_le_iff₀ (by positivity : 0<1+(v j)^2)).mpr
      nlinarith [mul_nonneg hp.le (sq_nonneg (v j))]
  constructor
  · intro hs
    exact (summable_mul_left_iff (by norm_num : (1/2:ℝ)≠0)).mp
      (hs.of_nonneg_of_le (fun j => mul_nonneg (by norm_num) (hv j).1.le) (fun j => (hcmp j).2.1))
  · intro hs
    exact hs.of_nonneg_of_le (fun j => (hcmp j).1) (fun j => (hcmp j).2.2)

/-- Math Workspace anchor: h-976224f8cf36ba32
趋于无穷时判据精确化为 Σ1/λ_j 发散；靠近 −1/2 的正偏移 1/j² 与 1/j 系列分别收敛、发散。 -/
theorem sparse_muntz_boundary_sequences :
    Summable (fun j : ℕ => sparseMuntzTerm (1/((j:ℝ)+1)^2)) ∧
    ¬Summable (fun j : ℕ => sparseMuntzTerm (1/((j:ℝ)+1))) := by
  have hpos (j : ℕ) : 0<(j:ℝ)+1 := by positivity
  have hbase (j : ℕ) : (1:ℝ)≤(j:ℝ)+1 := by
    have h : (0:ℝ)≤j := by positivity
    linarith
  have hv2 (j : ℕ) : 0<1/((j:ℝ)+1)^2 ∧ 1/((j:ℝ)+1)^2≤1 :=
    ⟨by positivity,div_le_one_of_le₀ (by nlinarith [hbase j]) (by positivity)⟩
  have hv1 (j : ℕ) : 0<1/((j:ℝ)+1) ∧ 1/((j:ℝ)+1)≤1 :=
    ⟨by positivity,div_le_one_of_le₀ (hbase j) (hpos j).le⟩
  constructor
  · apply (sparse_small_term_iff _ hv2).mpr
    have hh := (summable_nat_add_iff (f:=fun j : ℕ => 1/(j:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow (p:=2).mpr (by norm_num))
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  · intro hh
    have h := (sparse_small_term_iff _ hv1).mp hh
    have h' : Summable (fun j : ℕ => 1/((j:ℝ))) := (summable_nat_add_iff (f:=fun j : ℕ => 1/(j:ℝ)) 1).mp
      (by simpa [Nat.cast_add] using h)
    have hbad := (Real.summable_one_div_nat_pow (p:=1)).mp (by simpa using h')
    omega


/-- Math Workspace anchor: h-dc8437d9d9ec3f35
偶数幂例：x 到 span{1,x²} 的 L² 距离平方精确1/192。 -/
theorem sparse_even_missing_distance :
    Metric.infDist (naturalPower 1) (sparsePowerSpace sparseEvenPair sparseEvenPair_valid : Set SparsePowerL2)^2=1/192 :=
  sparse_even_example.1

end
end MathLibrary.ApproximationTheory
