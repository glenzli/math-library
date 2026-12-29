import MathLibrary.ApproximationTheory.PadeContact
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Positive measures, Gaussian quadrature and Stieltjes–Padé
All integrals below are actual Bochner integrals of functions on [0,1].
No surrogate moment functional, approximate node formula or postulated
error identity is used. -/
namespace MathLibrary.ApproximationTheory
open Polynomial MeasureTheory Set Filter Asymptotics
open scoped BigOperators Topology NNReal ENNReal
noncomputable section

abbrev StieltjesInterval := Set.Icc (0:ℝ) 1

variable (μ : Measure StieltjesInterval) [IsFiniteMeasure μ]

private theorem stieltjes_cont_int {E : Type*} [NormedAddCommGroup E]
    {f : StieltjesInterval → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem stieltjes_eval_cont (p : ℝ[X]) : Continuous (fun x : StieltjesInterval => p.eval x.val) :=
  p.continuous.comp continuous_subtype_val

/-- The actual integration functional on real polynomials, restricted to the compact interval. -/
def stieltjesPolyIntegral : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x : StieltjesInterval, p.eval x.val ∂μ
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (stieltjes_cont_int μ (stieltjes_eval_cont p))
      (stieltjes_cont_int μ (stieltjes_eval_cont q))
  map_smul' c p := by
    simp only [eval_smul,smul_eq_mul,RingHom.id_apply]
    exact integral_const_mul c _

def stieltjesMoment (k : ℕ) : ℝ := ∫ x : StieltjesInterval, x.val^k ∂μ

def stieltjesMomentSeries : PowerSeries ℝ := PowerSeries.mk (stieltjesMoment μ)

omit [IsFiniteMeasure μ] in
theorem stieltjesMoment_coeff (k : ℕ) :
    PowerSeries.coeff k (stieltjesMomentSeries μ)=stieltjesMoment μ k := PowerSeries.coeff_mk _ _

theorem stieltjesMoment_eq_integral (k : ℕ) :
    stieltjesMoment μ k=stieltjesPolyIntegral μ (Polynomial.X^k) := by
  change _ = ∫ x : StieltjesInterval, (Polynomial.X^k : ℝ[X]).eval x.val ∂μ
  simp [stieltjesMoment]

def stieltjesComplexSeries : PowerSeries ℂ :=
  PowerSeries.map Complex.ofRealHom (stieltjesMomentSeries μ)

omit [IsFiniteMeasure μ] in
theorem stieltjesComplex_coeff (k : ℕ) :
    PowerSeries.coeff k (stieltjesComplexSeries μ)=(stieltjesMoment μ k:ℂ) := by
  simp [stieltjesComplexSeries,stieltjesMoment_coeff]

def stieltjesTransform (z : ℂ) : ℂ :=
  ∫ x : StieltjesInterval, (1-z*(x.val:ℂ))⁻¹ ∂μ

private theorem stieltjes_norm_x (x : StieltjesInterval) : ‖(x.val:ℂ)‖≤1 := by
  simpa [Complex.norm_real,abs_of_nonneg x.property.1] using x.property.2

/-- Math Workspace anchor: h-7aa923ba0c2a4c9e
The Taylor coefficients are genuine moments of the actual analytic
integral, by dominated geometric series on every |z|<1. -/
theorem stieltjes_complex_taylor : ComplexTaylor (stieltjesTransform μ) (stieltjesComplexSeries μ) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k (stieltjesComplexSeries μ))
  have hr : (1:ℝ≥0∞)≤p.radius := by
    apply p.le_radius_of_bound (μ Set.univ).toReal (r:=1)
    intro k
    simp only [p,FormalMultilinearSeries.ofScalars_norm,stieltjesComplex_coeff,
      Complex.norm_real,NNReal.coe_one,one_pow,mul_one,stieltjesMoment]
    have hb : ∀ᵐ x : StieltjesInterval ∂μ, ‖x.val^k‖≤1 := by
      filter_upwards with x
      rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg x.property.1]
      exact pow_le_one₀ x.property.1 x.property.2
    simpa [Measure.real] using norm_integral_le_of_norm_le_const hb
  refine ⟨1,hr,by norm_num,?_⟩
  intro z hz
  have hzn : ‖z‖<1 := by
    have hh : ‖z‖ₑ<1 := by simpa [Metric.mem_eball,edist_zero_right] using hz
    rwa [← ofReal_norm_eq_enorm,← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hh
  have hsum : HasSum (fun k : ℕ => ∫ x : StieltjesInterval, (z*(x.val:ℂ))^k ∂μ)
      (stieltjesTransform μ z) := by
    apply hasSum_integral_of_dominated_convergence (fun k _ => ‖z‖^k)
    · intro k
      exact (by fun_prop : Continuous (fun x : StieltjesInterval => (z*(x.val:ℂ))^k)).aestronglyMeasurable
    · intro k
      filter_upwards with x
      rw [norm_pow,norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      simpa using mul_le_mul_of_nonneg_left (stieltjes_norm_x x) (norm_nonneg z)
    · exact Eventually.of_forall (fun _ => summable_geometric_of_lt_one (norm_nonneg _) hzn)
    · apply integrable_const
    · filter_upwards with x
      apply hasSum_geometric_of_norm_lt_one
      rw [norm_mul]
      exact (by simpa using mul_le_mul_of_nonneg_left (stieltjes_norm_x x) (norm_nonneg z) : ‖z‖*‖(x.val:ℂ)‖≤‖z‖).trans_lt hzn
  convert hsum using 1
  · funext k
    simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,stieltjesComplex_coeff,mul_pow,
      ← Complex.ofReal_pow,stieltjesMoment]
    calc
      _ = z^k * ∫ x : StieltjesInterval, ((x.val^k:ℝ):ℂ) ∂μ := by rw [integral_complex_ofReal,mul_comm]
      _ = _ := (integral_const_mul (z^k) (fun x : StieltjesInterval => ((x.val^k:ℝ):ℂ))).symm
  · simp

/-- Polynomial reflection is padded to n, even if the normalized
denominator has degree strictly less than n. -/
def stieltjesReverse (n : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1), Polynomial.C (Q.coeff j)*Polynomial.X^(n-j)

private theorem stieltjesReverse_degree (n : ℕ) (Q : ℝ[X]) :
    (stieltjesReverse n Q).natDegree≤n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem stieltjesReverse_monic (n : ℕ) (Q : ℝ[X]) (hQ : Q.coeff 0=1) :
    (stieltjesReverse n Q).Monic ∧ (stieltjesReverse n Q).natDegree=n := by
  have hc : (stieltjesReverse n Q).coeff n=1 := by
    unfold stieltjesReverse
    rw [Polynomial.finset_sum_coeff,Finset.sum_eq_single 0]
    · simp [Polynomial.coeff_X_pow,hQ]
    · intro j hj hj0
      have hh : n≠n-j := by have := Finset.mem_range.mp hj; omega
      simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hh]
    · simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n (stieltjesReverse_degree n Q) hc,
    natDegree_eq_of_le_of_coeff_ne_zero (stieltjesReverse_degree n Q) (by rw [hc]; exact one_ne_zero)⟩

private theorem stieltjes_reverse_moment (Q : ℝ[X]) (n l : ℕ) :
    stieltjesPolyIntegral μ (stieltjesReverse n Q * Polynomial.X^l)=
      ∑ j ∈ Finset.range (n+1), Q.coeff j * stieltjesMoment μ (n+l-j) := by
  unfold stieltjesReverse
  rw [Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n := by have := Finset.mem_range.mp hj; omega
  rw [mul_assoc,← pow_add,← smul_eq_C_mul,map_smul,smul_eq_mul,← stieltjesMoment_eq_integral]
  rw [show n-j+l=n+l-j by omega]

omit [IsFiniteMeasure μ] in
private theorem stieltjes_Qseries_coeff (Q : ℝ[X]) (n l : ℕ) (hQ : Q.natDegree≤n) :
    PowerSeries.coeff (n+l) ((Q:PowerSeries ℝ)*stieltjesMomentSeries μ)=
      ∑ j ∈ Finset.range (n+1),Q.coeff j*stieltjesMoment μ (n+l-j) := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQ)]
  change PowerSeries.coeff (n+l) (Polynomial.coeToPowerSeries.ringHom
    (∑ j ∈ Finset.range (n+1),Polynomial.C (Q.coeff j)*Polynomial.X^j)*stieltjesMomentSeries μ)=_
  simp only [map_sum,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,
    Polynomial.coe_X,Finset.sum_mul,mul_assoc]
  apply Finset.sum_congr rfl
  intro j hj
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_pos (by have := Finset.mem_range.mp hj; omega),
    stieltjesMoment_coeff]

/-- Math Workspace anchor: h-2f824bbdcb6b49d0
The actual normalized [n-1/n] denominator condition is equivalent to
orthogonality of the actual padded reciprocal polynomial; the numerator
is its true Taylor truncation, with all n≥1 and no density assumption. -/
theorem stieltjes_pade_orthogonality (n : ℕ) (hn : 0<n) (Q : ℝ[X])
    (hQd : Q.natDegree≤n) (hQ0 : Q.coeff 0=1) :
    (∃ P : ℝ[X], PadePair (stieltjesMomentSeries μ) (n-1) n P Q) ↔
      ∀ l<n,stieltjesPolyIntegral μ (stieltjesReverse n Q * Polynomial.X^l)=0 := by
  constructor
  · rintro ⟨P,h⟩ l hl
    have he := (padeContact_iff_coeff _ _).mp h.contact (n+l) (by omega)
    rw [map_sub,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by
      have := h.numerator_degree; omega),sub_zero,stieltjes_Qseries_coeff μ Q n l hQd] at he
    rw [stieltjes_reverse_moment]
    exact he
  · intro h
    let P := PowerSeries.trunc n ((Q:PowerSeries ℝ)*stieltjesMomentSeries μ)
    refine ⟨P,⟨?_,hQd,hQ0,?_⟩⟩
    · have hh := PowerSeries.natDegree_trunc_lt ((Q:PowerSeries ℝ)*stieltjesMomentSeries μ) (n-1)
      rw [show n-1+1=n by omega] at hh
      exact Nat.le_sub_one_of_lt hh
    · apply (padeContact_iff_coeff _ _).mpr
      intro k hk
      rw [map_sub,Polynomial.coeff_coe]
      unfold P
      rw [PowerSeries.coeff_trunc]
      by_cases hkn : k<n
      · rw [if_pos hkn,sub_self]
      · rw [if_neg hkn,sub_zero]
        have he : n+(k-n)=k := by omega
        rw [← he,stieltjes_Qseries_coeff μ Q n (k-n) hQd,← stieltjes_reverse_moment]
        exact h (k-n) (by omega)


/-- The source's exact positivity hypothesis on every nonempty interior
interval, not a density or an assumed Gram matrix. -/
def StieltjesInteriorPositive : Prop :=
  ∀ a b : ℝ, 0<a → a<b → b<1 →
    μ {x : StieltjesInterval | a<x.val ∧ x.val<b}≠0

/-- Nonnegative on the open interval suffices even with arbitrary atoms
at the endpoints: continuity extends nonnegativity to the closed interval. -/
theorem stieltjes_poly_integral_pos (hμ : StieltjesInteriorPositive μ)
    (p : ℝ[X]) (hp : p≠0) (hh : ∀ x∈Set.Ioo (0:ℝ) 1,0≤p.eval x) :
    0<stieltjesPolyIntegral μ p := by
  have hclosed : Set.Icc (0:ℝ) 1 ⊆ {x | 0≤p.eval x} := by
    rw [← closure_Ioo (by norm_num : (0:ℝ)≠1)]
    exact closure_minimal hh (isClosed_le continuous_const p.continuous)
  have hnon (x : StieltjesInterval) : 0≤p.eval x.val := hclosed x.property
  obtain ⟨x,hx,hroot⟩ := (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).exists_notMem_finset p.roots.toFinset
  have hne : p.eval x≠0 := by
    intro he
    exact hroot (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he))
  have hpos : 0<p.eval x := lt_of_le_of_ne (hh x hx) (Ne.symm hne)
  have hopen : IsOpen {t : ℝ | 0<p.eval t} := isOpen_lt continuous_const p.continuous
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen x hpos
  let δ := min (ε/2) (min (x/2) ((1-x)/2))
  have hδ : 0<δ := lt_min (by linarith) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hδε : δ<ε := (min_le_left _ _).trans_lt (by linarith)
  have hδx : δ≤x/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ≤(1-x)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hmass := hμ (x-δ) (x+δ) (by linarith [hx.1]) (by linarith) (by linarith [hx.2])
  change 0<∫ t : StieltjesInterval,p.eval t.val ∂μ
  rw [integral_pos_iff_support_of_nonneg hnon (stieltjes_cont_int μ (stieltjes_eval_cont p))]
  apply lt_of_lt_of_le (pos_iff_ne_zero.mpr hmass) (measure_mono ?_)
  intro t ht
  have hb : t.val ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ne_of_gt (hball hb)

def StieltjesOrthogonalMonic (n : ℕ) (p : ℝ[X]) : Prop :=
  p.Monic ∧ p.natDegree=n ∧ ∀ q : ℝ[X],q.degree<(n:WithBot ℕ) →
    stieltjesPolyIntegral μ (p*q)=0

private theorem stieltjes_orthogonal_unique {n : ℕ} {p q : ℝ[X]}
    (hμ : StieltjesInteriorPositive μ)
    (hp : StieltjesOrthogonalMonic μ n p) (hq : StieltjesOrthogonalMonic μ n q) : p=q := by
  have hdp : p.degree=(n:WithBot ℕ) := by rw [degree_eq_natDegree hp.1.ne_zero,hp.2.1]
  have hdq : q.degree=(n:WithBot ℕ) := by rw [degree_eq_natDegree hq.1.ne_zero,hq.2.1]
  have hd : (p-q).degree<(n:WithBot ℕ) := hdp ▸ degree_sub_lt (hdp.trans hdq.symm) hp.1.ne_zero
    (hp.1.leadingCoeff.trans hq.1.leadingCoeff.symm)
  by_contra hne
  have hne' : p-q≠0 := sub_ne_zero.mpr hne
  have hpos := stieltjes_poly_integral_pos μ hμ ((p-q)*(p-q)) (mul_ne_zero hne' hne')
    (fun x _ => by rw [eval_mul]; exact mul_self_nonneg _)
  rw [sub_mul,map_sub,hp.2.2 _ hd,hq.2.2 _ hd,sub_self] at hpos
  exact (lt_irrefl _) hpos

/-- Actual integration pairing on the lower-degree polynomial subspace. -/
private def stieltjesPairing : ℝ[X] →ₗ[ℝ] (ℝ[X] →ₗ[ℝ] ℝ) where
  toFun p :=
    { toFun := fun q => stieltjesPolyIntegral μ (p*q)
      map_add' := fun q r => by rw [mul_add,map_add]
      map_smul' := fun c q => by rw [mul_smul_comm,map_smul,RingHom.id_apply] }
  map_add' p q := by ext r; simp [add_mul]
  map_smul' c p := by ext r; simp

private def stieltjesRestrictedGram (n : ℕ) : degreeLT ℝ n →ₗ[ℝ] Module.Dual ℝ (degreeLT ℝ n) where
  toFun p := (stieltjesPairing μ (p:ℝ[X])).comp (degreeLT ℝ n).subtype
  map_add' p q := by ext r; simp
  map_smul' c p := by ext r; simp

private theorem stieltjes_restricted_gram_surjective (hμ : StieltjesInteriorPositive μ) (n : ℕ) :
    Function.Surjective (stieltjesRestrictedGram μ n) := by
  let S := degreeLT ℝ n
  letI : FiniteDimensional ℝ S := FiniteDimensional.of_injective
    (degreeLTEquiv ℝ n).toLinearMap (degreeLTEquiv ℝ n).injective
  let gram : S →ₗ[ℝ] Module.Dual ℝ S := stieltjesRestrictedGram μ n
  have hinj : Function.Injective gram := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro p hp
    change p=0
    by_contra hne
    have hpne : (p:ℝ[X])≠0 := fun he => hne (Subtype.ext he)
    have hh := stieltjes_poly_integral_pos μ hμ ((p:ℝ[X])*(p:ℝ[X])) (mul_ne_zero hpne hpne)
      (fun x _ => by rw [eval_mul]; exact mul_self_nonneg _)
    have hz : stieltjesPolyIntegral μ ((p:ℝ[X])*(p:ℝ[X]))=0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hp) p
    exact hh.ne' hz
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K:=ℝ) (V:=S)).symm).mp hinj

/-- The actual orthogonal monic polynomial exists uniquely for every n:
nonzero squares have strictly positive integral under the source hypothesis. -/
theorem stieltjes_orthogonal_exists_unique (hμ : StieltjesInteriorPositive μ) (n : ℕ) :
    ∃! p : ℝ[X],StieltjesOrthogonalMonic μ n p := by
  let S := degreeLT ℝ n
  let top : ℝ[X] := Polynomial.X^n
  let mom : Module.Dual ℝ S := (stieltjesPairing μ top).comp S.subtype
  obtain ⟨v,hv⟩ := stieltjes_restricted_gram_surjective μ hμ n mom
  let p := top-(v:ℝ[X])
  have hd : (v:ℝ[X]).degree<(n:WithBot ℕ) := mem_degreeLT.mp v.property
  have ht : top.degree=(n:WithBot ℕ) := degree_X_pow n
  have hpdeg : p.degree=(n:WithBot ℕ) := (degree_sub_eq_left_of_degree_lt (ht.symm ▸ hd)).trans ht
  have hp : StieltjesOrthogonalMonic μ n p := by
    refine ⟨monic_X_pow_sub hd,natDegree_eq_of_degree_eq_some hpdeg,?_⟩
    intro q hq
    let q' : S := ⟨q,mem_degreeLT.mpr hq⟩
    have hz : stieltjesPolyIntegral μ ((v:ℝ[X])*q)=stieltjesPolyIntegral μ (top*q) :=
      DFunLike.congr_fun hv q'
    unfold p
    rw [sub_mul,map_sub,hz,sub_self]
  exact ⟨p,hp,fun q hq => stieltjes_orthogonal_unique μ hμ hq hp⟩


open UniqueFactorizationMonoid

/-- A nonconstant factor nonnegative throughout the interior contradicts
orthogonality by testing against its complementary factor. -/
private theorem stieltjes_no_positive_factor {n : ℕ} {p d r : ℝ[X]}
    (hμ : StieltjesInteriorPositive μ) (hp : StieltjesOrthogonalMonic μ n p)
    (he : p=d*r) (hd : 0<d.natDegree)
    (hs : ∀ x∈Set.Ioo (0:ℝ) 1,0≤d.eval x) : False := by
  have hdn := ne_zero_of_natDegree_gt hd
  have hrn : r≠0 := by intro hz; exact hp.1.ne_zero (by rw [he,hz,mul_zero])
  have hdeg : n=d.natDegree+r.natDegree := by rw [← hp.2.1,he,natDegree_mul hdn hrn]
  have hlow : r.degree<(n:WithBot ℕ) := by rw [degree_eq_natDegree hrn]; exact_mod_cast (show r.natDegree<n by omega)
  have hpos := stieltjes_poly_integral_pos μ hμ (p*r) (mul_ne_zero hp.1.ne_zero hrn) (fun x hx => by
    rw [he,eval_mul,eval_mul,mul_assoc]
    exact mul_nonneg (hs x hx) (mul_self_nonneg _))
  exact hpos.ne' (hp.2.2 _ hlow)

private theorem stieltjes_divisor_root {n : ℕ} {p d : ℝ[X]}
    (hμ : StieltjesInteriorPositive μ) (hp : StieltjesOrthogonalMonic μ n p)
    (hd : 0<d.natDegree) (hdiv : d∣p) :
    ∃ x∈Set.Ioo (0:ℝ) 1,d.IsRoot x := by
  by_contra! hno
  obtain ⟨r,hr⟩ := hdiv
  let c : ℝ := 1/2
  have hc : c∈Set.Ioo (0:ℝ) 1 := by norm_num [c]
  rcases lt_or_gt_of_ne (hno c hc) with hs | hs
  · have hsign (x : ℝ) (hx : x∈Set.Ioo (0:ℝ) 1) : 0≤(-d).eval x := by
      rw [eval_neg,neg_nonneg]
      by_contra! hx'
      obtain ⟨y,hy,hzero⟩ := isPreconnected_Ioo.intermediate_value hc hx d.continuousOn
        (show (0:ℝ)∈Set.Icc (d.eval c) (d.eval x) from ⟨hs.le,hx'.le⟩)
      exact hno y hy hzero
    exact stieltjes_no_positive_factor μ hμ hp (show p=(-d)*(-r) by rw [neg_mul_neg,hr])
      (by simpa using hd) hsign
  · have hsign (x : ℝ) (hx : x∈Set.Ioo (0:ℝ) 1) : 0≤d.eval x := by
      by_contra! hx'
      obtain ⟨y,hy,hzero⟩ := isPreconnected_Ioo.intermediate_value hx hc d.continuousOn
        (show (0:ℝ)∈Set.Icc (d.eval x) (d.eval c) from ⟨hx'.le,hs.le⟩)
      exact hno y hy hzero
    exact stieltjes_no_positive_factor μ hμ hp hr hd hsign

private theorem stieltjes_orthogonal_splits {n : ℕ} {p : ℝ[X]}
    (hμ : StieltjesInteriorPositive μ) (hp : StieltjesOrthogonalMonic μ n p) : p.Splits := by
  classical
  obtain ⟨u,hu⟩ := factors_prod hp.1.ne_zero
  rw [← hu]
  refine (Splits.multisetProd (fun d hd => ?_)).mul u.isUnit.splits
  have hi := irreducible_of_factor d hd
  obtain ⟨x,_,hx⟩ := stieltjes_divisor_root μ hμ hp hi.natDegree_pos (dvd_of_mem_factors hd)
  apply Splits.of_natDegree_eq_one
  by_contra he
  exact hi.not_isRoot_of_natDegree_ne_one he hx

/-- All roots are actual simple real roots in (0,1) and there are n of them. -/
theorem stieltjes_orthogonal_roots {n : ℕ} {p : ℝ[X]}
    (hμ : StieltjesInteriorPositive μ) (hp : StieltjesOrthogonalMonic μ n p) :
    p.roots.toFinset.card=n ∧ ∀ x∈p.roots.toFinset,
      x∈Set.Ioo (0:ℝ) 1 ∧ p.rootMultiplicity x=1 := by
  classical
  have hmul (x : ℝ) : p.rootMultiplicity x≤1 := by
    by_contra! h
    obtain ⟨r,hr⟩ := (le_rootMultiplicity_iff hp.1.ne_zero).mp (by omega : 2≤p.rootMultiplicity x)
    exact stieltjes_no_positive_factor μ hμ hp hr (by simp)
      (fun t _ => by rw [eval_pow]; exact sq_nonneg _)
  have hnodup : p.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x => by
    rw [count_roots]
    exact hmul x
  refine ⟨by rw [Multiset.toFinset_card_of_nodup hnodup,← (stieltjes_orthogonal_splits μ hμ hp).natDegree_eq_card_roots,hp.2.1],?_⟩
  intro x hx
  have hroot := (mem_roots hp.1.ne_zero).mp (Multiset.mem_toFinset.mp hx)
  have hdiv : Polynomial.X-Polynomial.C x∣p := dvd_iff_isRoot.mpr hroot
  obtain ⟨y,hy,he⟩ := stieltjes_divisor_root μ hμ hp (by simp : 0<(Polynomial.X-Polynomial.C x).natDegree) hdiv
  have hxy : y=x := by simpa [Polynomial.IsRoot,sub_eq_zero] using he
  refine ⟨hxy ▸ hy,?_⟩
  have hpos : 0<p.rootMultiplicity x := by
    rw [← count_roots]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  exact le_antisymm (hmul x) (by omega)


/-- A concrete Gaussian rule, with actual orthogonal polynomial, interior
nodes and exactly the polynomial precision in (12.1). -/
structure StieltjesGaussRule (n : ℕ) where
  p : ℝ[X]
  nodes : Fin n → ℝ
  weights : Fin n → ℝ
  orthogonal : StieltjesOrthogonalMonic μ n p
  distinct : Function.Injective nodes
  interior : ∀ i, nodes i∈Set.Ioo (0:ℝ) 1
  root : ∀ i,p.eval (nodes i)=0
  weight_pos : ∀ i,0<weights i
  exactness : ∀ q : ℝ[X],q.natDegree≤2*n-1 →
    stieltjesPolyIntegral μ q=∑ i,weights i*q.eval (nodes i)

private theorem stieltjes_gauss_low (n : ℕ) (v : Fin n → ℝ) (hv : Function.Injective v)
    (q : ℝ[X]) (hq : q.degree<(n:WithBot ℕ)) :
    stieltjesPolyIntegral μ q=
      ∑ i : Fin n,stieltjesPolyIntegral μ (Lagrange.basis Finset.univ v i)*q.eval (v i) := by
  have he := Lagrange.eq_interpolate (f:=q) (s:=Finset.univ) hv.injOn (by simpa using hq)
  conv_lhs => rw [he]
  simp only [Lagrange.interpolate_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]

private theorem stieltjes_gauss_exact (n : ℕ) (hn : 0<n)
    (p : ℝ[X]) (hp : StieltjesOrthogonalMonic μ n p)
    (v : Fin n → ℝ) (hv : Function.Injective v) (hr : ∀ i,p.eval (v i)=0)
    (q : ℝ[X]) (hq : q.natDegree≤2*n-1) :
    stieltjesPolyIntegral μ q=
      ∑ i : Fin n,stieltjesPolyIntegral μ (Lagrange.basis Finset.univ v i)*q.eval (v i) := by
  let a := q /ₘ p
  let b := q %ₘ p
  have ha : a.degree<(n:WithBot ℕ) := by
    have ha' : a.natDegree<n := by unfold a; rw [natDegree_divByMonic _ hp.1,hp.2.1]; omega
    exact degree_le_natDegree.trans_lt (by exact_mod_cast ha')
  have hb : b.degree<(n:WithBot ℕ) := by
    have hd : p.degree=(n:WithBot ℕ) := by rw [degree_eq_natDegree hp.1.ne_zero,hp.2.1]
    rw [← hd]
    exact degree_modByMonic_lt q hp.1
  have hdecomp : b+p*a=q := modByMonic_add_div q p
  conv_lhs => rw [← hdecomp,map_add,hp.2.2 _ ha,add_zero,stieltjes_gauss_low μ n v hv b hb]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← hdecomp,eval_add,eval_mul,hr,zero_mul,add_zero]

/-- Math Workspace anchor: h-c34fafe0632db695
A Gaussian rule really exists for every positive number of nodes under
the source measure hypothesis. Weight positivity is proved by exactness
on the square of the actual Lagrange basis. -/
theorem stieltjes_gauss_exists (hμ : StieltjesInteriorPositive μ) (n : ℕ) (hn : 0<n) :
    Nonempty (StieltjesGaussRule μ n) := by
  classical
  obtain ⟨p,hp,_⟩ := stieltjes_orthogonal_exists_unique μ hμ n
  obtain ⟨hc,hroots⟩ := stieltjes_orthogonal_roots μ hμ hp
  let v : Fin n→ℝ := p.roots.toFinset.orderEmbOfFin hc
  have hv : Function.Injective v := (p.roots.toFinset.orderEmbOfFin hc).injective
  have hmem (i : Fin n) : v i∈p.roots.toFinset := Finset.orderEmbOfFin_mem _ hc i
  have hi (i : Fin n) : v i∈Set.Ioo (0:ℝ) 1 := (hroots _ (hmem i)).1
  have hr (i : Fin n) : p.eval (v i)=0 := (mem_roots hp.1.ne_zero).mp (Multiset.mem_toFinset.mp (hmem i))
  let W (i : Fin n) := stieltjesPolyIntegral μ (Lagrange.basis Finset.univ v i)
  have hex (q : ℝ[X]) (hq : q.natDegree≤2*n-1) :
      stieltjesPolyIntegral μ q=∑ i,W i*q.eval (v i) := stieltjes_gauss_exact μ n hn p hp v hv hr q hq
  refine ⟨⟨p,v,W,hp,hv,hi,hr,?_,hex⟩⟩
  intro i
  let l := Lagrange.basis Finset.univ v i
  have hli : l.eval (v i)=1 := Lagrange.eval_basis_self hv.injOn (Finset.mem_univ i)
  have hlne : l≠0 := by intro he; rw [he,eval_zero] at hli; exact zero_ne_one hli
  have hdeg : l.natDegree=n-1 := by
    simpa using Lagrange.natDegree_basis hv.injOn (Finset.mem_univ i)
  have hsq : (l^2).natDegree≤2*n-1 := by rw [natDegree_pow,hdeg]; omega
  have hs := hex (l^2) hsq
  rw [Finset.sum_eq_single i] at hs
  · rw [eval_pow,hli,one_pow,mul_one] at hs
    rw [← hs]
    exact stieltjes_poly_integral_pos μ hμ (l^2) (pow_ne_zero _ hlne)
      (fun x _ => by rw [eval_pow]; exact sq_nonneg _)
  · intro j hj hji
    have hjz : l.eval (v j)=0 := Lagrange.eval_basis_of_ne hji.symm hj
    simp [eval_pow,hjz]
  · simp

theorem stieltjes_gauss_mass {n : ℕ} (r : StieltjesGaussRule μ n) :
    ∑ i,r.weights i=stieltjesMoment μ 0 := by
  simpa [stieltjesMoment_eq_integral] using (r.exactness 1 (by simp)).symm


/-- Actual finite partial-fraction numerator and denominator, valid even
for atomic measures. They are constructed from genuine linear factors. -/
def stieltjesDenominator {n : ℕ} (v : Fin n→ℝ) : ℂ[X] :=
  ∏ i,(1-Polynomial.C (v i:ℂ)*Polynomial.X)

def stieltjesNumerator {n : ℕ} (v w : Fin n→ℝ) : ℂ[X] :=
  ∑ i,Polynomial.C (w i:ℂ)*∏ j∈Finset.univ.erase i, (1-Polynomial.C (v j:ℂ)*Polynomial.X)

def stieltjesDiscreteSeries {n : ℕ} (v w : Fin n→ℝ) : PowerSeries ℂ :=
  ∑ i,PowerSeries.mk (fun k => (w i:ℂ)*(v i:ℂ)^k)

def stieltjesDiscreteTransform {n : ℕ} (v w : Fin n→ℝ) (z : ℂ) : ℂ :=
  ∑ i,(w i:ℂ)/(1-z*(v i:ℂ))

private theorem stieltjes_factor_degree (a : ℂ) : (1-Polynomial.C a*Polynomial.X).natDegree≤1 :=
  (natDegree_sub_le_of_le (by simp : (1:ℂ[X]).natDegree≤0)
    ((natDegree_C_mul_le _ _).trans_eq natDegree_X)).trans (by decide)

theorem stieltjes_denominator_normalized {n : ℕ} (v : Fin n→ℝ) :
    (stieltjesDenominator v).coeff 0=1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [stieltjesDenominator,eval_prod]

theorem stieltjes_denominator_degree_bound {n : ℕ} (v : Fin n→ℝ) :
    (stieltjesDenominator v).natDegree≤n := by
  unfold stieltjesDenominator
  refine (natDegree_prod_le Finset.univ (fun i : Fin n => 1-Polynomial.C (v i:ℂ)*Polynomial.X)).trans (by
    calc
      _ ≤ ∑ i : Fin n,1 := Finset.sum_le_sum fun i _ => stieltjes_factor_degree _
      _ = n := by simp)

theorem stieltjes_denominator_degree {n : ℕ} (v : Fin n→ℝ) (hv : ∀ i,v i≠0) :
    (stieltjesDenominator v).natDegree=n := by
  apply le_antisymm (stieltjes_denominator_degree_bound v)
  have hd (i : Fin n) : (1-Polynomial.C (v i:ℂ)*Polynomial.X).natDegree=1 := by
    apply le_antisymm (stieltjes_factor_degree _)
    apply le_natDegree_of_ne_zero
    simp [Polynomial.coeff_sub,Polynomial.coeff_one,hv i]
  unfold stieltjesDenominator
  rw [natDegree_prod Finset.univ (fun i : Fin n => 1-Polynomial.C (v i:ℂ)*Polynomial.X) (fun i _ => by
    intro h; have hh := congrArg Polynomial.natDegree h
    rw [hd i,natDegree_zero] at hh
    omega)]
  simp [hd]

theorem stieltjes_numerator_degree {n : ℕ} (v w : Fin n→ℝ) :
    (stieltjesNumerator v w).natDegree≤n-1 := by
  unfold stieltjesNumerator
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  refine (natDegree_prod_le (Finset.univ.erase i) (fun j : Fin n => 1-Polynomial.C (v j:ℂ)*Polynomial.X)).trans ?_
  calc
    _ ≤ ∑ j∈Finset.univ.erase i,1 := Finset.sum_le_sum fun j _ => stieltjes_factor_degree _
    _ = n-1 := by simp

theorem stieltjes_discrete_coeff {n : ℕ} (v w : Fin n→ℝ) (k : ℕ) :
    PowerSeries.coeff k (stieltjesDiscreteSeries v w)=∑ i,(w i:ℂ)*(v i:ℂ)^k := by
  simp [stieltjesDiscreteSeries]

private theorem stieltjes_geometric_term (a b : ℂ) :
    ((1-Polynomial.C a*Polynomial.X:ℂ[X]):PowerSeries ℂ)*
    PowerSeries.mk (fun k => b*a^k)=PowerSeries.C b := by
  ext k
  simp only [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,
    sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk,PowerSeries.coeff_C,if_neg (by omega),pow_succ]
    ring

private theorem stieltjes_discrete_exact_fraction {n : ℕ} (v w : Fin n→ℝ) :
    (stieltjesDenominator v:PowerSeries ℂ)*stieltjesDiscreteSeries v w=
      (stieltjesNumerator v w:PowerSeries ℂ) := by
  unfold stieltjesDiscreteSeries stieltjesNumerator
  rw [Finset.mul_sum]
  change _ = Polynomial.coeToPowerSeries.ringHom (∑ i,Polynomial.C (w i:ℂ)*
    ∏ j∈Finset.univ.erase i,(1-Polynomial.C (v j:ℂ)*Polynomial.X))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hQ : stieltjesDenominator v=
      (1-Polynomial.C (v i:ℂ)*Polynomial.X)*∏ j∈Finset.univ.erase i,(1-Polynomial.C (v j:ℂ)*Polynomial.X) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hQ,Polynomial.coe_mul,show (Polynomial.coeToPowerSeries.ringHom
    (Polynomial.C (w i:ℂ)*(∏ j∈Finset.univ.erase i,(1-Polynomial.C (v j:ℂ)*Polynomial.X)))) =
      PowerSeries.C (w i:ℂ)*((∏ j∈Finset.univ.erase i,(1-Polynomial.C (v j:ℂ)*Polynomial.X):ℂ[X]):PowerSeries ℂ) by
        rw [map_mul,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C]]
  calc
    _ = ((∏ j∈Finset.univ.erase i,(1-Polynomial.C (v j:ℂ)*Polynomial.X):ℂ[X]):PowerSeries ℂ)*
      (((1-Polynomial.C (v i:ℂ)*Polynomial.X:ℂ[X]):PowerSeries ℂ)*PowerSeries.mk (fun k => (w i:ℂ)*(v i:ℂ)^k)) := by ring
    _ = _ := by rw [stieltjes_geometric_term,mul_comm]

theorem stieltjes_gauss_moments {n : ℕ} (r : StieltjesGaussRule μ n) (k : ℕ) (hk : k≤2*n-1) :
    stieltjesMoment μ k=∑ i,r.weights i*(r.nodes i)^k := by
  rw [stieltjesMoment_eq_integral]
  simpa using r.exactness (Polynomial.X^k) (by simpa using hk)

/-- The actual Gaussian rule gives a normalized genuine Padé pair [n-1/n]
for the real measure's complex Taylor series. -/
theorem stieltjes_gauss_pade {n : ℕ} (hn : 0<n) (r : StieltjesGaussRule μ n) :
    PadePair (stieltjesComplexSeries μ) (n-1) n
      (stieltjesNumerator r.nodes r.weights) (stieltjesDenominator r.nodes) := by
  refine ⟨stieltjes_numerator_degree _ _,stieltjes_denominator_degree_bound _,
    stieltjes_denominator_normalized _,?_⟩
  have hc : padeContact ((n-1)+n+1) (stieltjesComplexSeries μ-stieltjesDiscreteSeries r.nodes r.weights) := by
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    rw [map_sub,stieltjesComplex_coeff,stieltjes_discrete_coeff,sub_eq_zero]
    exact_mod_cast stieltjes_gauss_moments μ r k (by omega)
  have hh := padeContact_mul_left hc ((stieltjesDenominator r.nodes:ℂ[X]):PowerSeries ℂ)
  rwa [mul_sub,stieltjes_discrete_exact_fraction] at hh

/-- At every pole-free point the actual polynomial quotient is the
finite partial-fraction sum, not just its truncated Taylor series. -/
theorem stieltjes_discrete_eval {n : ℕ} (v w : Fin n→ℝ) (z : ℂ)
    (hz : ∀ i,1-z*(v i:ℂ)≠0) :
    (stieltjesNumerator v w).eval z/(stieltjesDenominator v).eval z=stieltjesDiscreteTransform v w z := by
  have hden : (stieltjesDenominator v).eval z≠0 := by
    unfold stieltjesDenominator
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simpa only [eval_sub,eval_one,eval_mul,eval_C,eval_X,mul_comm (v i:ℂ) z] using hz i
  apply (div_eq_iff hden).mpr
  unfold stieltjesNumerator stieltjesDiscreteTransform stieltjesDenominator
  rw [eval_finset_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_X]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => 1-(v j:ℂ)*z) (Finset.mem_univ i)]
  rw [mul_comm z (v i:ℂ)]
  field_simp [hz i]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_comm (v j:ℂ) z]


/-- The true monic orthogonal polynomial is the product of its distinct
quadrature nodes. -/
theorem stieltjes_gauss_nodal {n : ℕ} (r : StieltjesGaussRule μ n) :
    r.p=∏ i,(Polynomial.X-Polynomial.C (r.nodes i)) := by
  let q : ℝ[X] := ∏ i,(Polynomial.X-Polynomial.C (r.nodes i))
  have hm : q.Monic := monic_prod_X_sub_C _ _
  have hdq : q.degree=(n:WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero]; simp [q]
  have hdp : r.p.degree=(n:WithBot ℕ) := by
    rw [degree_eq_natDegree r.orthogonal.1.ne_zero,r.orthogonal.2.1]
  apply eq_of_degree_sub_lt_of_eval_index_eq (v:=r.nodes) (s:=Finset.univ) r.distinct.injOn
  · simpa using (show (r.p-q).degree<(n:WithBot ℕ) from hdp ▸ degree_sub_lt
      (hdp.trans hdq.symm) r.orthogonal.1.ne_zero
      (r.orthogonal.1.leadingCoeff.trans hm.leadingCoeff.symm))
  · intro i _
    rw [r.root]
    rw [eval_prod]
    apply (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    simp

/-- Reversal of the genuine monic orthogonal polynomial gives Q(z)=zⁿp(1/z)
away from z=0, with true product factors. -/
theorem stieltjes_gauss_reversal {n : ℕ} (r : StieltjesGaussRule μ n) (z : ℂ) (hz : z≠0) :
    (stieltjesDenominator r.nodes).eval z=z^n*(r.p.map Complex.ofRealHom).eval z⁻¹ := by
  rw [stieltjes_gauss_nodal μ r]
  unfold stieltjesDenominator
  simp only [eval_prod,eval_sub,eval_one,eval_mul,eval_C,eval_X,Polynomial.map_prod,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Complex.ofRealHom_eq_coe]
  rw [← show (∏ i : Fin n,z)=z^n by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp

/-- Each allowed pole is a genuine simple denominator root and is not
removed by the numerator; the other locations are not denominator roots. -/
theorem stieltjes_discrete_poles {n : ℕ} (v w : Fin n→ℝ)
    (hv : Function.Injective v) (hn : ∀ i,v i∈Set.Ioo (0:ℝ) 1) (hw : ∀ i,0<w i) :
    (∀ z : ℂ,(stieltjesDenominator v).eval z=0 ↔ ∃ i,z=(v i:ℂ)⁻¹) ∧
    (∀ i,(stieltjesDenominator v).derivative.eval ((v i:ℂ)⁻¹)≠0 ∧
      (stieltjesNumerator v w).eval ((v i:ℂ)⁻¹)≠0 ∧ 1<(v i)⁻¹) := by
  have hnz (i : Fin n) : (v i:ℂ)≠0 := by exact_mod_cast (hn i).1.ne'
  have hfactor (i : Fin n) (z : ℂ) :
      (1-Polynomial.C (v i:ℂ)*Polynomial.X:ℂ[X]).eval z=0 ↔ z=(v i:ℂ)⁻¹ := by
    simp only [eval_sub,eval_one,eval_mul,eval_C,eval_X,sub_eq_zero]
    constructor
    · intro h
      calc
        z = (v i:ℂ)⁻¹*((v i:ℂ)*z) := by rw [← mul_assoc,inv_mul_cancel₀ (hnz i),one_mul]
        _ = (v i:ℂ)⁻¹ := by rw [← h,mul_one]
    · rintro rfl
      rw [mul_inv_cancel₀ (hnz i)]
  constructor
  · intro z
    unfold stieltjesDenominator
    rw [eval_prod,Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ,true_and,hfactor]
  · intro i
    let z : ℂ := (v i:ℂ)⁻¹
    let A : ℂ[X] := ∏ j∈Finset.univ.erase i,(1-Polynomial.C (v j:ℂ)*Polynomial.X)
    have hA : A.eval z≠0 := by
      unfold A
      rw [eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj he
      have hij := (Finset.mem_erase.mp hj).1
      have hh := (hfactor j z).mp he
      unfold z at hh
      have hh' : (v i:ℂ)=(v j:ℂ) := inv_injective hh
      have heq : v i=v j := by exact_mod_cast hh'
      exact hij (hv heq).symm
    have hQi : stieltjesDenominator v=(1-Polynomial.C (v i:ℂ)*Polynomial.X)*A :=
      (Finset.mul_prod_erase Finset.univ (fun j : Fin n => 1-Polynomial.C (v j:ℂ)*Polynomial.X)
        (Finset.mem_univ i)).symm
    have hz : (1-Polynomial.C (v i:ℂ)*Polynomial.X:ℂ[X]).eval z=0 := (hfactor i z).mpr rfl
    have hd : (stieltjesDenominator v).derivative.eval z≠0 := by
      rw [hQi,derivative_mul,eval_add,eval_mul,eval_mul,hz,zero_mul,add_zero]
      simp only [derivative_sub,derivative_one,derivative_C_mul,derivative_X,mul_one,zero_sub,
        eval_neg,eval_C]
      exact mul_ne_zero (neg_ne_zero.mpr (hnz i)) hA
    have hp : (stieltjesNumerator v w).eval z≠0 := by
      unfold stieltjesNumerator
      rw [eval_finset_sum,Finset.sum_eq_single i]
      · change (Polynomial.C (w i:ℂ)*A).eval z≠0
        rw [eval_mul,eval_C]
        exact mul_ne_zero (by exact_mod_cast (hw i).ne') hA
      · intro j _ hji
        rw [eval_mul,eval_C,eval_prod]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji,Finset.mem_univ _⟩) hz,mul_zero]
      · simp
    exact ⟨hd,hp,(one_lt_inv₀ (hn i).1).mpr (hn i).2⟩

/-- Math Workspace anchor: h-e28fb537de309f5a
The original Gauss–Padé theorem: actual normalized pair, real simple
poles strictly greater than one, no cancellation, and exact reversal. -/
theorem stieltjes_gauss_pade_full {n : ℕ} (hn : 0<n) (r : StieltjesGaussRule μ n) :
    PadePair (stieltjesComplexSeries μ) (n-1) n (stieltjesNumerator r.nodes r.weights) (stieltjesDenominator r.nodes) ∧
    (stieltjesDenominator r.nodes).natDegree=n ∧
    (∀ z : ℂ,(stieltjesDenominator r.nodes).eval z=0 ↔ ∃ i,z=(r.nodes i:ℂ)⁻¹) ∧
    (∀ i,(stieltjesDenominator r.nodes).derivative.eval ((r.nodes i:ℂ)⁻¹)≠0 ∧
      (stieltjesNumerator r.nodes r.weights).eval ((r.nodes i:ℂ)⁻¹)≠0 ∧ 1<(r.nodes i)⁻¹) :=
  ⟨stieltjes_gauss_pade μ hn r,stieltjes_denominator_degree r.nodes (fun i => (r.interior i).1.ne'),
    (stieltjes_discrete_poles r.nodes r.weights r.distinct r.interior r.weight_pos).1,
    (stieltjes_discrete_poles r.nodes r.weights r.distinct r.interior r.weight_pos).2⟩


/-- The padded reciprocal polynomial agrees with the original expression
x^n Q(1/x) off zero, even when Q has a degree defect. -/
theorem stieltjes_reverse_eval (n : ℕ) (Q : ℝ[X]) (hQ : Q.natDegree≤n)
    (x : ℝ) (hx : x≠0) :
    (stieltjesReverse n Q).eval x=x^n*Q.eval x⁻¹ := by
  unfold stieltjesReverse
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQ)]
  rw [eval_finset_sum,eval_finset_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n := by have := Finset.mem_range.mp hj; omega
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  have he : x^n*(x⁻¹)^j=x^(n-j) := by
    conv_lhs => rw [← Nat.sub_add_cancel hjn,pow_add,mul_assoc,← mul_pow,mul_inv_cancel₀ hx,one_pow,mul_one]
  calc
    Q.coeff j*x^(n-j) = Q.coeff j*(x^n*(x⁻¹)^j) := by rw [he]
    _ = _ := by ring

/-- Math Workspace anchor: h-2f3a6d1dc54fb067
The first omitted moment is exactly the squared orthogonal norm,
and it is strictly positive in the genuine measure. -/
theorem stieltjes_gauss_first_moment_error {n : ℕ} (hn : 0<n)
    (hμ : StieltjesInteriorPositive μ) (r : StieltjesGaussRule μ n) :
    stieltjesMoment μ (2*n)-∑ i,r.weights i*(r.nodes i)^(2*n)=stieltjesPolyIntegral μ (r.p^2) ∧
    0<stieltjesPolyIntegral μ (r.p^2) := by
  have hp : (r.p^2).Monic := r.orthogonal.1.pow 2
  have hd : (r.p^2).degree=((2*n:ℕ):WithBot ℕ) := by
    rw [degree_eq_natDegree hp.ne_zero,natDegree_pow,r.orthogonal.2.1,Nat.mul_comm]
  have hD : ((Polynomial.X^(2*n):ℝ[X])-r.p^2).degree<((2*n:ℕ):WithBot ℕ) := by
    have hXdeg : (Polynomial.X^(2*n):ℝ[X]).degree=((2*n:ℕ):WithBot ℕ) := degree_X_pow _
    have hXm : (Polynomial.X^(2*n):ℝ[X]).Monic := monic_X_pow _
    rw [← hXdeg]
    exact degree_sub_lt (hXdeg.trans hd.symm) hXm.ne_zero (hXm.leadingCoeff.trans hp.leadingCoeff.symm)
  have hD' : ((Polynomial.X^(2*n):ℝ[X])-r.p^2).natDegree≤2*n-1 := by
    by_cases he : ((Polynomial.X^(2*n):ℝ[X])-r.p^2)=0
    · simp [he]
    · have hh := (natDegree_lt_iff_degree_lt he).mpr hD
      omega
  have he := r.exactness _ hD'
  simp only [map_sub,← stieltjesMoment_eq_integral,eval_sub,eval_pow,eval_X,r.root,zero_pow
    (by decide : (2:ℕ)≠0),sub_zero] at he
  refine ⟨by linarith,stieltjes_poly_integral_pos μ hμ (r.p^2) hp.ne_zero
    (fun x _ => by rw [eval_pow]; exact sq_nonneg _)⟩

theorem stieltjes_gauss_first_error_coeff {n : ℕ} (hn : 0<n)
    (hμ : StieltjesInteriorPositive μ) (r : StieltjesGaussRule μ n) :
    let P := stieltjesNumerator r.nodes r.weights
    let Q := stieltjesDenominator r.nodes
    padeContact (2*n) (padeError (stieltjesComplexSeries μ) P Q) ∧
      PowerSeries.coeff (2*n) (padeError (stieltjesComplexSeries μ) P Q)=
        (stieltjesPolyIntegral μ (r.p^2):ℂ) ∧ 0<stieltjesPolyIntegral μ (r.p^2) := by
  dsimp only
  have hp := stieltjes_gauss_pade μ hn r
  have hq : PowerSeries.constantCoeff (stieltjesDenominator r.nodes:PowerSeries ℂ)≠0 := by
    rw [Polynomial.constantCoeff_coe,stieltjes_denominator_normalized]
    exact one_ne_zero
  have hc := (pade_quotient_contact _ _ _ hp.normalized _).mp hp.contact
  have he : padeError (stieltjesComplexSeries μ) (stieltjesNumerator r.nodes r.weights)
      (stieltjesDenominator r.nodes)=stieltjesComplexSeries μ-stieltjesDiscreteSeries r.nodes r.weights := by
    unfold padeError
    rw [← stieltjes_discrete_exact_fraction,← mul_assoc,PowerSeries.inv_mul_cancel _ hq,one_mul]
  have hfirst := stieltjes_gauss_first_moment_error μ hn hμ r
  refine ⟨by simpa only [show n-1+n+1=2*n by omega] using hc,?_,hfirst.2⟩
  rw [he,map_sub,stieltjesComplex_coeff,stieltjes_discrete_coeff]
  exact_mod_cast hfirst.1


/-- A genuine finite atomic measure on the interval with actual weights;
the subtype nodes carry their membership in [0,1]. -/
def stieltjesAtomicMeasure {k : ℕ} (v : Fin k→StieltjesInterval) (w : Fin k→ℝ≥0) : Measure StieltjesInterval :=
  ∑ i,w i • Measure.dirac (v i)

instance stieltjesAtomicMeasure_finite {k : ℕ} (v : Fin k→StieltjesInterval) (w : Fin k→ℝ≥0) :
    IsFiniteMeasure (stieltjesAtomicMeasure v w) := by
  unfold stieltjesAtomicMeasure
  infer_instance

private theorem stieltjes_atomic_integral {k : ℕ} (v : Fin k→StieltjesInterval) (w : Fin k→ℝ≥0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : StieltjesInterval→E) :
    ∫ x,f x ∂stieltjesAtomicMeasure v w = ∑ i,(w i:ℝ) • f (v i) := by
  unfold stieltjesAtomicMeasure
  rw [integral_finset_sum_measure]
  · simp [integral_smul_nnreal_measure,integral_dirac,NNReal.smul_def]
  · intro i _
    exact (integrable_dirac (show ‖f (v i)‖ₑ<∞ by exact enorm_lt_top)).smul_measure_nnreal

theorem stieltjes_atomic_transform {k : ℕ} (v : Fin k→StieltjesInterval) (w : Fin k→ℝ≥0) (z : ℂ) :
    stieltjesTransform (stieltjesAtomicMeasure v w) z=
      stieltjesDiscreteTransform (fun i => (v i).val) (fun i => (w i:ℝ)) z := by
  unfold stieltjesTransform stieltjesDiscreteTransform
  rw [stieltjes_atomic_integral]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_eq_mul_inv]
  exact Complex.real_smul

/-- Finite-support Stieltjes transforms have an exact normalized Padé
representation at their own number of atoms. -/
theorem stieltjes_atomic_pade {k : ℕ} (_hk : 0<k)
    (v : Fin k→StieltjesInterval) (w : Fin k→ℝ≥0) :
    PadePair (stieltjesComplexSeries (stieltjesAtomicMeasure v w)) (k-1) k
      (stieltjesNumerator (fun i => (v i).val) (fun i => (w i:ℝ)))
      (stieltjesDenominator (fun i => (v i).val)) ∧
    (∀ z : ℂ, (∀ i,1-z*((v i).val:ℂ)≠0) →
      stieltjesTransform (stieltjesAtomicMeasure v w) z=
      (stieltjesNumerator (fun i => (v i).val) (fun i => (w i:ℝ))).eval z/
        (stieltjesDenominator (fun i => (v i).val)).eval z) := by
  have he : stieltjesComplexSeries (stieltjesAtomicMeasure v w)=
      stieltjesDiscreteSeries (fun i => (v i).val) (fun i => (w i:ℝ)) := by
    ext j
    rw [stieltjesComplex_coeff,stieltjes_discrete_coeff,stieltjesMoment,stieltjes_atomic_integral]
    push_cast
    simp [smul_eq_mul]
  refine ⟨⟨stieltjes_numerator_degree _ _,stieltjes_denominator_degree_bound _,
    stieltjes_denominator_normalized _,?_⟩,?_⟩
  · rw [he,stieltjes_discrete_exact_fraction,sub_self]
    exact dvd_zero _
  · intro z hz
    rw [stieltjes_atomic_transform,stieltjes_discrete_eval _ _ z hz]

/-- Math Workspace anchor: h-289c50112d69a0aa
For k atoms and n>k the form is degenerate, and all monic products of
the support polynomial with a monic degree-(n-k) polynomial are
orthogonal. In particular the construction is not unique. -/
theorem stieltjes_atomic_degenerate {k n : ℕ} (hkn : k<n)
    (v : Fin k→StieltjesInterval) (w : Fin k→ℝ≥0) :
    let V : ℝ[X] := ∏ i,(Polynomial.X-Polynomial.C ((v i).val))
    V.Monic ∧ V.natDegree=k ∧ V≠0 ∧
      stieltjesPolyIntegral (stieltjesAtomicMeasure v w) (V^2)=0 ∧
      (∀ L : ℝ[X],L.Monic → L.natDegree=n-k →
        StieltjesOrthogonalMonic (stieltjesAtomicMeasure v w) n (V*L)) ∧
      (∃ p q : ℝ[X],p≠q ∧ StieltjesOrthogonalMonic (stieltjesAtomicMeasure v w) n p ∧
        StieltjesOrthogonalMonic (stieltjesAtomicMeasure v w) n q) := by
  dsimp only
  let V : ℝ[X] := ∏ i,(Polynomial.X-Polynomial.C ((v i).val))
  have hm : V.Monic := monic_prod_X_sub_C _ _
  have hd : V.natDegree=k := by simp [V]
  have hv (i : Fin k) : V.eval (v i).val=0 := by
    unfold V
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hz (L : ℝ[X]) : stieltjesPolyIntegral (stieltjesAtomicMeasure v w) (V*L)=0 := by
    change (∫ x : StieltjesInterval,(V*L).eval x.val ∂stieltjesAtomicMeasure v w)=0
    rw [stieltjes_atomic_integral]
    simp [eval_mul,hv]
  have hall (L : ℝ[X]) (hL : L.Monic) (hLd : L.natDegree=n-k) :
      StieltjesOrthogonalMonic (stieltjesAtomicMeasure v w) n (V*L) := by
    refine ⟨hm.mul hL,?_,?_⟩
    · rw [natDegree_mul hm.ne_zero hL.ne_zero,hd,hLd]; omega
    · intro q _
      rw [mul_assoc,hz]
  refine ⟨hm,hd,hm.ne_zero,by rw [pow_two,hz],hall,?_⟩
  let a : ℝ[X] := Polynomial.X^(n-k)
  let b : ℝ[X] := a+1
  have ha : a.Monic := monic_X_pow _
  have had : a.natDegree=n-k := natDegree_X_pow _
  have hb : b.Monic := by
    unfold b
    apply Monic.add_of_left ha
    rw [degree_eq_natDegree ha.ne_zero,had,degree_one]
    exact_mod_cast (show 0<n-k by omega)
  have hbd : b.natDegree=n-k := by
    unfold b
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [had,natDegree_one]; omega),had]
  refine ⟨V*a,V*b,?_,hall a ha had,hall b hb hbd⟩
  intro he
  have hh := mul_left_cancel₀ hm.ne_zero he
  unfold b at hh
  exact one_ne_zero (by linear_combination -hh)


/-- No zero denominator on the actual compact integration domain. This
is exactly the slit complex plane in the source. -/
def StieltjesDomain (z : ℂ) : Prop :=
  ∀ x : StieltjesInterval,1-z*(x.val:ℂ)≠0

theorem stieltjes_domain_iff (z : ℂ) :
    StieltjesDomain z ↔ z∉Complex.ofReal '' Set.Ici (1:ℝ) := by
  constructor
  · intro hz h
    obtain ⟨r,hr,rfl⟩ := h
    have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
    let x : StieltjesInterval := ⟨r⁻¹,inv_nonneg.mpr hr0.le,(inv_le_one₀ hr0).mpr hr⟩
    apply hz x
    change 1-(r:ℂ)*(r⁻¹:ℝ)=0
    rw [Complex.ofReal_inv,mul_inv_cancel₀ (by exact_mod_cast hr0.ne'),sub_self]
  · intro h x he
    have hg : (z*(x.val:ℂ))=1 := (sub_eq_zero.mp he).symm
    have hx : x.val≠0 := by intro hz; rw [hz,Complex.ofReal_zero,mul_zero] at hg; exact zero_ne_one hg
    have hz : z=(x.val:ℂ)⁻¹ := by
      calc
        z = (z*(x.val:ℂ))*(x.val:ℂ)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hx),mul_one]
        _ = _ := by rw [hg,one_mul]
    apply h
    exact ⟨x.val⁻¹,(one_le_inv₀ (lt_of_le_of_ne x.property.1 hx.symm)).mpr x.property.2,
      by rw [Complex.ofReal_inv,← hz]⟩

private theorem stieltjes_kernel_cont {z : ℂ} (hz : StieltjesDomain z) :
    Continuous (fun x : StieltjesInterval => (1-z*(x.val:ℂ))⁻¹) :=
  (by fun_prop : Continuous (fun x : StieltjesInterval => 1-z*(x.val:ℂ))).inv₀ hz

def stieltjesPolyIntegralC : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := ∫ x : StieltjesInterval,p.eval (x.val:ℂ) ∂μ
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (stieltjes_cont_int μ (by fun_prop)) (stieltjes_cont_int μ (by fun_prop))
  map_smul' c p := by
    simp only [eval_smul,smul_eq_mul,RingHom.id_apply]
    exact integral_const_mul c _

theorem stieltjes_gauss_complex_exact {n : ℕ} (r : StieltjesGaussRule μ n) (q : ℂ[X])
    (hq : q.natDegree≤2*n-1) :
    stieltjesPolyIntegralC μ q=∑ i,(r.weights i:ℂ)*q.eval (r.nodes i:ℂ) := by
  let L : ℂ[X]→ₗ[ℂ] ℂ :=
    { toFun := fun p => ∑ i,(r.weights i:ℂ)*p.eval (r.nodes i:ℂ)
      map_add' p q := by simp [eval_add,mul_add,Finset.sum_add_distrib]
      map_smul' c p := by
        simp only [eval_smul,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  change stieltjesPolyIntegralC μ q=L q
  rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq),map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← smul_eq_C_mul,map_smul,map_smul]
  congr 1
  have he := stieltjes_gauss_moments μ r k (by have := Finset.mem_range.mp hk; omega)
  change (∫ x : StieltjesInterval,(Polynomial.X^k:ℂ[X]).eval (x.val:ℂ) ∂μ)=
    ∑ i,(r.weights i:ℂ)*(Polynomial.X^k:ℂ[X]).eval (r.nodes i:ℂ)
  simp only [eval_pow,eval_X,← Complex.ofReal_pow]
  rw [integral_complex_ofReal]
  exact_mod_cast he

/-- Math Workspace anchor: h-37998cb309fede32
Actual polynomial division gives the source's error identity, after
the real rule's exactness is transported to complex polynomial integrands. -/
theorem stieltjes_gauss_error_identity {n : ℕ} (hn : 0<n) (r : StieltjesGaussRule μ n)
    (z : ℂ) (hz : StieltjesDomain z) :
    stieltjesTransform μ z-stieltjesDiscreteTransform r.nodes r.weights z=
      z^(2*n)/(stieltjesDenominator r.nodes).eval z^2 *
        ∫ x : StieltjesInterval, ((r.p.eval x.val:ℝ):ℂ)^2/(1-z*(x.val:ℂ)) ∂μ := by
  have hnz (i : Fin n) : 1-z*(r.nodes i:ℂ)≠0 := hz ⟨r.nodes i,Ioo_subset_Icc_self (r.interior i)⟩
  have hQ : (stieltjesDenominator r.nodes).eval z≠0 := by
    unfold stieltjesDenominator
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simpa only [eval_sub,eval_one,eval_mul,eval_C,eval_X,mul_comm (r.nodes i:ℂ) z] using hnz i
  by_cases hz0 : z=0
  · subst z
    simp only [stieltjesTransform,stieltjesDiscreteTransform,zero_mul,sub_zero,inv_one,div_one,
      zero_pow (by omega : 2*n≠0),zero_div,zero_mul,integral_const]
    have hm := stieltjes_gauss_mass μ r
    simp only [stieltjesMoment,pow_zero,integral_const,smul_eq_mul,mul_one] at hm
    apply sub_eq_zero.mpr
    calc
      μ.real univ • (1:ℂ) = (μ.real univ:ℂ) := by
        calc
          _ = (μ.real univ:ℂ)*(1:ℂ) := Complex.real_smul
          _ = _ := mul_one _
      _ = _ := by exact_mod_cast hm.symm
  let A : ℂ := (stieltjesDenominator r.nodes).eval z^2
  let B := Polynomial.C A-Polynomial.C (z^(2*n))*(r.p.map Complex.ofRealHom)^2
  have hBdeg : B.natDegree≤2*n := by
    unfold B
    have hdeg : (Polynomial.C (z^(2*n))*(r.p.map Complex.ofRealHom)^2).natDegree≤2*n := by
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_pow,natDegree_map_eq_of_injective Complex.ofReal_injective,r.orthogonal.2.1,Nat.mul_comm]
    exact (natDegree_sub_le_of_le (by simp : (Polynomial.C A).natDegree≤0) hdeg).trans (by simp)
  have hBroot : B.IsRoot z⁻¹ := by
    unfold Polynomial.IsRoot B A
    simp only [eval_sub,eval_C,eval_mul,eval_pow]
    rw [stieltjes_gauss_reversal μ r z hz0,mul_pow,← pow_mul,Nat.mul_comm n 2,sub_self]
  obtain ⟨L,hL⟩ := Polynomial.dvd_iff_isRoot.mpr hBroot
  let H := Polynomial.C (-z⁻¹)*L
  have hH : B=(1-Polynomial.C z*Polynomial.X)*H := by
    have hf : (1-Polynomial.C z*Polynomial.X)*Polynomial.C (-z⁻¹) =
        Polynomial.X-Polynomial.C z⁻¹ := by
      rw [sub_mul,one_mul]
      have he : Polynomial.C z*Polynomial.X*Polynomial.C (-z⁻¹) = -Polynomial.X := by
        calc
          _ = Polynomial.C (z*(-z⁻¹))*Polynomial.X := by rw [map_mul]; ring
          _ = _ := by rw [mul_neg,mul_inv_cancel₀ hz0,map_neg,map_one,neg_one_mul]
      rw [he,map_neg]
      ring
    rw [hL]
    unfold H
    rw [← mul_assoc,hf]
  have hHd : H.natDegree≤2*n-1 := by
    by_cases he : L=0
    · simp [H,he]
    · have hh := hBdeg
      rw [hL,natDegree_mul (X_sub_C_ne_zero _) he,natDegree_X_sub_C] at hh
      exact (natDegree_C_mul_le _ _).trans (by omega)
  have hpoint (x : StieltjesInterval) :
      H.eval (x.val:ℂ)= A*(1-z*(x.val:ℂ))⁻¹-
        z^(2*n)*(((r.p.eval x.val:ℝ):ℂ)^2/(1-z*(x.val:ℂ))) := by
    have hh := congrArg (fun p : ℂ[X] => p.eval (x.val:ℂ)) hH
    simp only [B,eval_sub,eval_C,eval_mul,eval_pow,eval_one,eval_X] at hh
    rw [show (r.p.map Complex.ofRealHom).eval (x.val:ℂ) = ((r.p.eval x.val:ℝ):ℂ) by
      exact Polynomial.eval_map_apply (f:=Complex.ofRealHom) x.val] at hh
    field_simp [hz x]
    linear_combination -hh
  have hnode (i : Fin n) : H.eval (r.nodes i:ℂ)=A*((1-z*(r.nodes i:ℂ))⁻¹) := by
    have hh := hpoint ⟨r.nodes i,Ioo_subset_Icc_self (r.interior i)⟩
    simpa [r.root i] using hh
  have he := stieltjes_gauss_complex_exact μ r H hHd
  have hkerint := stieltjes_cont_int μ (stieltjes_kernel_cont hz)
  have hsqint : Integrable (fun x : StieltjesInterval =>
      ((r.p.eval x.val:ℝ):ℂ)^2/(1-z*(x.val:ℂ))) μ := by
    apply stieltjes_cont_int μ
    simpa only [div_eq_mul_inv,Pi.mul_apply] using (by fun_prop : Continuous (fun x : StieltjesInterval =>
      ((r.p.eval x.val:ℝ):ℂ)^2)).mul (stieltjes_kernel_cont hz)
  change (∫ x : StieltjesInterval,H.eval (x.val:ℂ) ∂μ)=_ at he
  simp_rw [hpoint,hnode] at he
  rw [integral_sub (hkerint.const_mul A) (hsqint.const_mul (z^(2*n)))] at he
  have e1 : (∫ x : StieltjesInterval,A*(1-z*(x.val:ℂ))⁻¹ ∂μ)=
      A*∫ x : StieltjesInterval,(1-z*(x.val:ℂ))⁻¹ ∂μ := integral_const_mul _ _
  have e2 : (∫ x : StieltjesInterval,z^(2*n)*(((r.p.eval x.val:ℝ):ℂ)^2/(1-z*(x.val:ℂ))) ∂μ)=
      z^(2*n)*∫ x : StieltjesInterval,((r.p.eval x.val:ℝ):ℂ)^2/(1-z*(x.val:ℂ)) ∂μ := integral_const_mul _ _
  rw [e1,e2] at he
  have hr : (∑ i,(r.weights i:ℂ)*(A*((1-z*(r.nodes i:ℂ))⁻¹)))=
      A*stieltjesDiscreteTransform r.nodes r.weights z := by
    unfold stieltjesDiscreteTransform
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hr] at he
  change A*stieltjesTransform μ z-z^(2*n)*(∫ x : StieltjesInterval,
    ((r.p.eval x.val:ℝ):ℂ)^2/(1-z*(x.val:ℂ)) ∂μ) = A*stieltjesDiscreteTransform r.nodes r.weights z at he
  have hAz : A≠0 := pow_ne_zero _ hQ
  change _ = z^(2*n)/A * _
  apply mul_left_cancel₀ hAz
  rw [← mul_assoc,mul_div_cancel₀ _ hAz]
  linear_combination he


/-- Real specialization of the actual integral and the Gaussian sum. -/
def stieltjesRealTransform (t : ℝ) : ℝ :=
  ∫ x : StieltjesInterval,(1-t*x.val)⁻¹ ∂μ

def stieltjesRealDiscrete {n : ℕ} (r : StieltjesGaussRule μ n) (t : ℝ) : ℝ :=
  ∑ i,r.weights i/(1-t*r.nodes i)

def stieltjesRealQ {n : ℕ} (r : StieltjesGaussRule μ n) (t : ℝ) : ℝ :=
  ∏ i,(1-t*r.nodes i)

private theorem stieltjes_real_den_pos (t : ℝ) (ht : t<1) (x : StieltjesInterval) :
    0<1-t*x.val := by
  by_cases h : 0≤t
  · have hh := mul_le_mul_of_nonneg_left x.property.2 h
    linarith
  · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) x.property.1
    linarith

theorem stieltjes_gauss_error_real {n : ℕ} (hn : 0<n) (r : StieltjesGaussRule μ n)
    (t : ℝ) (ht : t<1) :
    stieltjesRealTransform μ t-stieltjesRealDiscrete μ r t=
      t^(2*n)/(stieltjesRealQ μ r t)^2 *
        ∫ x : StieltjesInterval,(r.p.eval x.val)^2/(1-t*x.val) ∂μ := by
  have hz : StieltjesDomain (t:ℂ) := by
    intro x
    exact_mod_cast (stieltjes_real_den_pos t ht x).ne'
  have he := stieltjes_gauss_error_identity μ hn r (t:ℂ) hz
  have hF : stieltjesTransform μ (t:ℂ)=(stieltjesRealTransform μ t:ℂ) := by
    unfold stieltjesTransform stieltjesRealTransform
    simp_rw [← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv]
    exact integral_complex_ofReal
  have hR : stieltjesDiscreteTransform r.nodes r.weights (t:ℂ)=(stieltjesRealDiscrete μ r t:ℂ) := by
    unfold stieltjesDiscreteTransform stieltjesRealDiscrete
    push_cast
    rfl
  have hQ : (stieltjesDenominator r.nodes).eval (t:ℂ)=(stieltjesRealQ μ r t:ℂ) := by
    unfold stieltjesDenominator stieltjesRealQ
    simp only [eval_prod,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    ring
  have hI : (∫ x : StieltjesInterval,((r.p.eval x.val:ℝ):ℂ)^2/(1-(t:ℂ)*(x.val:ℂ)) ∂μ)=
      ((∫ x : StieltjesInterval,(r.p.eval x.val)^2/(1-t*x.val) ∂μ:ℝ):ℂ) := by
    simp_rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div]
    exact integral_complex_ofReal
  rw [hF,hR,hQ,hI] at he
  exact_mod_cast he

private theorem stieltjes_real_error_integrable {n : ℕ} (r : StieltjesGaussRule μ n) (t : ℝ) (ht : t<1) :
    Integrable (fun x : StieltjesInterval => (r.p.eval x.val)^2/(1-t*x.val)) μ := by
  apply stieltjes_cont_int μ
  exact (by fun_prop : Continuous (fun x : StieltjesInterval => (r.p.eval x.val)^2)).div (by fun_prop)
    (fun x => (stieltjes_real_den_pos t ht x).ne')

private theorem stieltjes_orthogonal_square_pos {n : ℕ} (hμ : StieltjesInteriorPositive μ) (r : StieltjesGaussRule μ n) :
    0<stieltjesPolyIntegral μ (r.p^2) :=
  stieltjes_poly_integral_pos μ hμ _ (pow_ne_zero _ r.orthogonal.1.ne_zero)
    (fun x _ => by rw [eval_pow]; exact sq_nonneg _)

/-- The error is genuinely positive on the whole real part of the slit
domain except t=0, not only in a neighborhood of zero. -/
theorem stieltjes_gauss_error_strict {n : ℕ} (hn : 0<n) (hμ : StieltjesInteriorPositive μ)
    (r : StieltjesGaussRule μ n) (t : ℝ) (ht : t<1) (ht0 : t≠0) :
    stieltjesRealDiscrete μ r t<stieltjesRealTransform μ t := by
  apply sub_pos.mp
  rw [stieltjes_gauss_error_real μ hn r t ht]
  have hQ : 0<stieltjesRealQ μ r t := Finset.prod_pos (fun i _ =>
    stieltjes_real_den_pos t ht ⟨r.nodes i,Ioo_subset_Icc_self (r.interior i)⟩)
  have hI : 0<∫ x : StieltjesInterval,(r.p.eval x.val)^2/(1-t*x.val) ∂μ := by
    have hp := stieltjes_orthogonal_square_pos μ hμ r
    change 0<∫ x : StieltjesInterval,(r.p^2).eval x.val ∂μ at hp
    simp only [eval_pow] at hp
    rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) (stieltjes_cont_int μ ((stieltjes_eval_cont r.p).pow 2))] at hp
    rw [integral_pos_iff_support_of_nonneg (fun x => div_nonneg (sq_nonneg _) (stieltjes_real_den_pos t ht x).le)
      (stieltjes_real_error_integrable μ r t ht)]
    have he : Function.support (fun x : StieltjesInterval => (r.p.eval x.val)^2/(1-t*x.val)) =
        Function.support (fun x : StieltjesInterval => (r.p.eval x.val)^2) := by
      ext x
      simp only [Function.mem_support]
      simp [(stieltjes_real_den_pos t ht x).ne']
    rwa [he]
  have htpos : 0<t^(2*n) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero ht0) _
  exact mul_pos (div_pos htpos (sq_pos_of_pos hQ)) hI

/-- Math Workspace anchor: h-27ca3895e0df4a3c
The exact Stieltjes negative-axis bounds only use 0≤x,x_i≤1, as in the
source solution. Both the measure and Gaussian polynomial are actual. -/
theorem stieltjes_negative_bounds {n : ℕ} (hn : 0<n) (r : StieltjesGaussRule μ n)
    (s : ℝ) (hs : 0<s) :
    let M := stieltjesPolyIntegral μ (r.p^2)
    s^(2*n)/(1+s)^(2*n+1)*M ≤ stieltjesRealTransform μ (-s)-stieltjesRealDiscrete μ r (-s) ∧
    stieltjesRealTransform μ (-s)-stieltjesRealDiscrete μ r (-s) ≤ s^(2*n)*M := by
  dsimp only
  rw [stieltjes_gauss_error_real μ hn r (-s) (by linarith)]
  have hM : 0≤stieltjesPolyIntegral μ (r.p^2) := integral_nonneg (fun x => by rw [eval_pow]; exact sq_nonneg _)
  have hQL : 1≤stieltjesRealQ μ r (-s) := by
    unfold stieltjesRealQ
    exact Finset.one_le_prod (fun i _ => by have hi := mul_nonneg hs.le (r.interior i).1.le; rw [neg_mul,sub_neg_eq_add]; linarith)
  have hQU : stieltjesRealQ μ r (-s)≤(1+s)^n := by
    unfold stieltjesRealQ
    calc
      _ ≤ ∏ i : Fin n,(1+s) := Finset.prod_le_prod (fun i _ =>
        (stieltjes_real_den_pos (-s) (by linarith) ⟨r.nodes i,Ioo_subset_Icc_self (r.interior i)⟩).le)
        (fun i _ => by rw [neg_mul,sub_neg_eq_add]; have hh := mul_le_mul_of_nonneg_left (r.interior i).2.le hs.le; linarith)
      _ = _ := by simp
  let I := ∫ x : StieltjesInterval,(r.p.eval x.val)^2/(1-(-s)*x.val) ∂μ
  let M := stieltjesPolyIntegral μ (r.p^2)
  have hIlo : M/(1+s)≤I := by
    change (∫ x : StieltjesInterval,(r.p^2).eval x.val ∂μ)/(1+s)≤_
    simp only [eval_pow]
    rw [← integral_div]
    apply integral_mono
    · exact (stieltjes_cont_int μ (by fun_prop : Continuous (fun x : StieltjesInterval => (r.p.eval x.val)^2))).div_const _
    · exact stieltjes_real_error_integrable μ r _ (by linarith)
    · intro x
      change (r.p.eval x.val)^2/(1+s)≤(r.p.eval x.val)^2/(1-(-s)*x.val)
      rw [neg_mul,sub_neg_eq_add]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [mul_nonneg hs.le x.property.1])
      have hh := mul_le_mul_of_nonneg_left x.property.2 hs.le
      linarith
  have hIhi : I≤M := by
    change _≤∫ x : StieltjesInterval,(r.p^2).eval x.val ∂μ
    simp only [eval_pow]
    apply integral_mono (stieltjes_real_error_integrable μ r _ (by linarith)) (stieltjes_cont_int μ (by fun_prop))
    intro x
    change (r.p.eval x.val)^2/(1-(-s)*x.val)≤(r.p.eval x.val)^2
    rw [neg_mul,sub_neg_eq_add]
    exact div_le_self (sq_nonneg _) (by linarith [mul_nonneg hs.le x.property.1])
  have hIn : 0≤I := (div_nonneg hM (by positivity)).trans hIlo
  have hQ2L : 1≤(stieltjesRealQ μ r (-s))^2 := by nlinarith
  have hQ2U : (stieltjesRealQ μ r (-s))^2≤(1+s)^(2*n) := by
    rw [Nat.mul_comm 2 n,pow_mul]
    exact pow_le_pow_left₀ (by linarith) hQU _
  have hneg : (-s)^(2*n)=s^(2*n) := by rw [pow_mul,neg_sq,pow_mul]
  rw [hneg]
  change s^(2*n)/(1+s)^(2*n+1)*M ≤ s^(2*n)/(stieltjesRealQ μ r (-s))^2*I ∧
    s^(2*n)/(stieltjesRealQ μ r (-s))^2*I≤s^(2*n)*M
  constructor
  · calc
      _ = s^(2*n)/(1+s)^(2*n)*(M/(1+s)) := by rw [pow_succ,div_mul_eq_mul_div]; field_simp
      _ ≤ s^(2*n)/(stieltjesRealQ μ r (-s))^2*(M/(1+s)) := by
        apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by linarith) hQ2U) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hIlo (by positivity)
  · calc
      _ ≤ s^(2*n)*I := mul_le_mul_of_nonneg_right (div_le_self (by positivity) hQ2L) hIn
      _ ≤ _ := mul_le_mul_of_nonneg_left hIhi (by positivity)


/-- Continuous polynomial evaluation on the actual real interval. -/
def stieltjesPolynomialCM (p : ℂ[X]) : C(StieltjesInterval,ℂ) :=
  ⟨fun x => p.eval (x.val:ℂ),by fun_prop⟩

private theorem stieltjes_real_polynomial_approx (f : C(StieltjesInterval,ℝ)) (ε : ℝ) (hε : 0<ε) :
    ∃ p : ℝ[X],‖f-p.toContinuousMapOn (Set.Icc (0:ℝ) 1)‖<ε := by
  have h : f∈closure (polynomialFunctions (Set.Icc (0:ℝ) 1) : Set C(StieltjesInterval,ℝ)) := by
    change f∈(polynomialFunctions (Set.Icc (0:ℝ) 1)).topologicalClosure
    rw [polynomialFunctions.topologicalClosure]
    trivial
  obtain ⟨g,hg,hgε⟩ := Metric.mem_closure_iff.mp h ε hε
  rw [polynomialFunctions_coe] at hg
  obtain ⟨p,rfl⟩ := hg
  exact ⟨p,by simpa [dist_eq_norm] using hgε⟩

private theorem stieltjes_complex_polynomial_approx (f : C(StieltjesInterval,ℂ)) (ε : ℝ) (hε : 0<ε) :
    ∃ p : ℂ[X],‖f-stieltjesPolynomialCM p‖<ε := by
  let reF : C(StieltjesInterval,ℝ) := ⟨fun x => (f x).re,Complex.continuous_re.comp f.continuous⟩
  let imF : C(StieltjesInterval,ℝ) := ⟨fun x => (f x).im,Complex.continuous_im.comp f.continuous⟩
  obtain ⟨p,hp⟩ := stieltjes_real_polynomial_approx reF (ε/3) (by linarith)
  obtain ⟨q,hq⟩ := stieltjes_real_polynomial_approx imF (ε/3) (by linarith)
  let h : ℂ[X] := p.map Complex.ofRealHom+Polynomial.C Complex.I*q.map Complex.ofRealHom
  refine ⟨h,?_⟩
  have he (x : StieltjesInterval) :
      h.eval (x.val:ℂ)=((p.eval x.val:ℝ):ℂ)+Complex.I*((q.eval x.val:ℝ):ℂ) := by
    unfold h
    rw [eval_add,eval_mul,eval_C]
    congr 1
    · exact eval_map_apply (f:=Complex.ofRealHom) x.val
    · congr 1; exact eval_map_apply (f:=Complex.ofRealHom) x.val
  have hbound : ‖f-stieltjesPolynomialCM h‖≤2*ε/3 := by
    apply (ContinuousMap.norm_le _ (by linarith)).mpr
    intro x
    change ‖f x-h.eval (x.val:ℂ)‖≤_
    rw [he x]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [Complex.mul_re,Complex.mul_im]
    have hpr := (reF-p.toContinuousMapOn (Set.Icc (0:ℝ) 1)).norm_coe_le_norm x
    have hqr := (imF-q.toContinuousMapOn (Set.Icc (0:ℝ) 1)).norm_coe_le_norm x
    change |(f x).re-p.eval x.val|≤_ at hpr
    change |(f x).im-q.eval x.val|≤_ at hqr
    linarith
  linarith

def stieltjesKernelCM (z : {z : ℂ // StieltjesDomain z}) : C(StieltjesInterval,ℂ) :=
  ⟨fun x => (1-z.val*(x.val:ℂ))⁻¹,stieltjes_kernel_cont z.property⟩

theorem stieltjesKernelCM_continuous : Continuous stieltjesKernelCM := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (by fun_prop : Continuous (fun zx : {z : ℂ // StieltjesDomain z}×StieltjesInterval =>
    1-zx.1.val*(zx.2.val:ℂ))).inv₀ (fun zx => zx.1.property zx.2)

/-- On each compact subset of the full slit domain, exactness on a
finite set of polynomial approximations gives uniform convergence.
The conclusion is quantified over any actual sequence of Gaussian
rules, not over re-chosen targets for each n. -/
theorem stieltjes_gauss_uniform
    (rules : ∀ n : ℕ, StieltjesGaussRule μ (n+1))
    (K : Set {z : ℂ // StieltjesDomain z}) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z => stieltjesDiscreteTransform (rules n).nodes (rules n).weights z.val)
      (fun z => stieltjesTransform μ z.val) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M := (μ Set.univ).toReal
  let δ := ε/(4*(M+1))
  have hMn : 0≤M := ENNReal.toReal_nonneg
  have hδ : 0<δ := by unfold δ; positivity
  have hδM : 2*M*δ<ε := by
    unfold δ
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<4*(M+1))).mpr
    nlinarith
  let U (p : ℂ[X]) := Metric.ball (stieltjesPolynomialCM p) δ
  have hcover : stieltjesKernelCM '' K⊆⋃ p,U p := by
    intro f hf
    obtain ⟨p,hp⟩ := stieltjes_complex_polynomial_approx f δ hδ
    apply Set.mem_iUnion.mpr
    exact ⟨p,by simpa [U,Metric.mem_ball,dist_eq_norm] using hp⟩
  obtain ⟨S,hS⟩ := (hK.image stieltjesKernelCM_continuous).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcover
  let N := S.sup Polynomial.natDegree+1
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hS (Set.mem_image_of_mem _ hz))
  obtain ⟨hpS,hpb⟩ := Set.mem_iUnion.mp hp
  have hd : p.natDegree≤2*(n+1)-1 := by
    have hh := Finset.le_sup (f:=Polynomial.natDegree) hpS
    unfold N at hn
    omega
  let r := rules n
  let f := stieltjesKernelCM z
  have hpb' : ‖f-stieltjesPolynomialCM p‖<δ := by simpa [U,f,Metric.mem_ball,dist_eq_norm] using hpb
  have hpoint (x : StieltjesInterval) : ‖f x-p.eval (x.val:ℂ)‖≤δ :=
    ((f-stieltjesPolynomialCM p).norm_coe_le_norm x).trans hpb'.le
  have hex := stieltjes_gauss_complex_exact μ r p hd
  have hFi : ‖stieltjesTransform μ z.val-stieltjesPolyIntegralC μ p‖≤δ*M := by
    change ‖(∫ x : StieltjesInterval,f x ∂μ)-(∫ x : StieltjesInterval,p.eval (x.val:ℂ) ∂μ)‖≤_
    rw [← integral_sub (stieltjes_cont_int μ f.continuous) (stieltjes_cont_int μ (by fun_prop))]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall hpoint)
  have hRi : ‖stieltjesDiscreteTransform r.nodes r.weights z.val-stieltjesPolyIntegralC μ p‖≤δ*M := by
    rw [hex]
    unfold stieltjesDiscreteTransform
    simp only [div_eq_mul_inv,← Finset.sum_sub_distrib,← mul_sub]
    refine (norm_sum_le _ _).trans ?_
    have hweight (i : Fin (n+1)) : ‖(r.weights i:ℂ)‖=r.weights i := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (r.weight_pos i)]
    calc
      _ ≤ ∑ i,r.weights i*δ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul,hweight]
        exact mul_le_mul_of_nonneg_left (hpoint ⟨r.nodes i,Ioo_subset_Icc_self (r.interior i)⟩) (r.weight_pos i).le
      _ = δ*M := by
        rw [← Finset.sum_mul,stieltjes_gauss_mass μ r,stieltjesMoment]
        simp [M,Measure.real,mul_comm]
  rw [dist_eq_norm]
  have hh : stieltjesDiscreteTransform r.nodes r.weights z.val-stieltjesTransform μ z.val=
      (stieltjesDiscreteTransform r.nodes r.weights z.val-stieltjesPolyIntegralC μ p)-
        (stieltjesTransform μ z.val-stieltjesPolyIntegralC μ p) := by ring
  change ‖stieltjesTransform μ z.val-stieltjesDiscreteTransform r.nodes r.weights z.val‖<ε
  rw [norm_sub_rev,hh]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith


/-- Actual uniform Lebesgue measure on the interval, not a list of
predetermined moment numbers. -/
theorem stieltjes_uniform_moment (j : ℕ) :
    stieltjesMoment (volume : Measure StieltjesInterval) j=1/(j+1:ℝ) := by
  unfold stieltjesMoment
  rw [integral_subtype measurableSet_Icc (fun x : ℝ => x^j),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_pow]
  simp

theorem stieltjes_uniform_positive : StieltjesInteriorPositive (volume : Measure StieltjesInterval) := by
  intro a b ha hab hb
  let a' : StieltjesInterval := ⟨a,ha.le,(hab.trans hb).le⟩
  let b' : StieltjesInterval := ⟨b,(ha.trans hab).le,hb.le⟩
  change (volume : Measure StieltjesInterval) (Set.Ioo a' b')≠0
  rw [unitInterval.volume_Ioo]
  exact ENNReal.ofReal_ne_zero_iff.mpr (by change 0<b-a; linarith)

private theorem stieltjes_orthogonal_from_moments (n : ℕ) (p : ℝ[X])
    (hp : p.Monic) (hpn : p.natDegree=n)
    (h : ∀ j<n,stieltjesPolyIntegral μ (p*Polynomial.X^j)=0) :
    StieltjesOrthogonalMonic μ n p := by
  refine ⟨hp,hpn,?_⟩
  intro q hq
  by_cases he : q=0
  · simp [he]
  · have hd := (natDegree_lt_iff_degree_lt he).mpr hq
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hd]
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [show p*(Polynomial.C (q.coeff j)*Polynomial.X^j)=
      Polynomial.C (q.coeff j)*(p*Polynomial.X^j) by ring,← smul_eq_C_mul,map_smul,
      h j (Finset.mem_range.mp hj),smul_zero]

theorem stieltjes_uniform_p1 :
    StieltjesOrthogonalMonic (volume : Measure StieltjesInterval) 1 (Polynomial.X-Polynomial.C (1/2)) := by
  apply stieltjes_orthogonal_from_moments
  · exact monic_X_sub_C _
  · exact natDegree_X_sub_C _
  · intro j hj
    interval_cases j
    rw [pow_zero,mul_one,map_sub,← pow_one (Polynomial.X:ℝ[X]),← stieltjesMoment_eq_integral (volume : Measure StieltjesInterval) 1]
    rw [show Polynomial.C (1/2:ℝ)=(1/2:ℝ) • (1:ℝ[X]) by simp [smul_eq_C_mul]]
    rw [map_smul,← pow_zero Polynomial.X,← stieltjesMoment_eq_integral (volume : Measure StieltjesInterval) 0]
    norm_num [stieltjes_uniform_moment]

theorem stieltjes_uniform_p2 :
    StieltjesOrthogonalMonic (volume : Measure StieltjesInterval) 2
      (Polynomial.X^2-Polynomial.X+Polynomial.C (1/6)) := by
  apply stieltjes_orthogonal_from_moments
  · apply Monic.add_of_left
    · apply monic_X_pow_sub
      simp
    · have hd : (Polynomial.X^2-Polynomial.X:ℝ[X]).degree=2 := by
        rw [degree_sub_eq_left_of_degree_lt (by simp),degree_X_pow]; rfl
      rw [hd]
      simp
  · have hd : (Polynomial.X^2-Polynomial.X:ℝ[X]).natDegree=2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hd,natDegree_C]; decide),hd]
  · intro j hj
    interval_cases j
    · rw [pow_zero,mul_one,map_add,map_sub,← stieltjesMoment_eq_integral (volume : Measure StieltjesInterval) 2,
        ← pow_one Polynomial.X,← stieltjesMoment_eq_integral (volume : Measure StieltjesInterval) 1]
      rw [show Polynomial.C (1/6:ℝ)=(1/6:ℝ) • (1:ℝ[X]) by simp [smul_eq_C_mul]]
      rw [map_smul,← pow_zero Polynomial.X,← stieltjesMoment_eq_integral (volume : Measure StieltjesInterval) 0]
      norm_num [stieltjes_uniform_moment]
    · rw [pow_one,add_mul,sub_mul,map_add,map_sub,← pow_succ,show (Polynomial.X:ℝ[X])*Polynomial.X=Polynomial.X^2 by ring]
      rw [← stieltjesMoment_eq_integral (volume : Measure StieltjesInterval) 3,
        ← stieltjesMoment_eq_integral (volume : Measure StieltjesInterval) 2,← smul_eq_C_mul,map_smul,
        ← pow_one (Polynomial.X:ℝ[X]),← stieltjesMoment_eq_integral (volume : Measure StieltjesInterval) 1]
      norm_num [stieltjes_uniform_moment]

/-- Math Workspace anchor: h-01de78504a90b1ea
The actual one-point Gaussian rule for uniform measure. -/
theorem stieltjes_uniform_gauss_one (r : StieltjesGaussRule (volume : Measure StieltjesInterval) 1) :
    r.nodes 0=1/2 ∧ r.weights 0=1 ∧ ∀ z : ℂ,
      stieltjesDiscreteTransform r.nodes r.weights z=1/(1-z/2) := by
  have hp := stieltjes_orthogonal_unique volume stieltjes_uniform_positive r.orthogonal stieltjes_uniform_p1
  have hr := r.root 0
  rw [hp,eval_sub,eval_X,eval_C,sub_eq_zero] at hr
  have hw := stieltjes_gauss_mass volume r
  rw [stieltjes_uniform_moment] at hw
  simp at hw
  refine ⟨hr,by linarith,?_⟩
  intro z
  unfold stieltjesDiscreteTransform
  rw [Fin.sum_univ_one]
  rw [hr,show r.weights 0=1 by linarith]
  norm_num
  ring

/-- The actual two-point Gaussian polynomial, weights and exact rational
function of the source. The two nodes may be enumerated either way. -/
theorem stieltjes_uniform_gauss_two (r : StieltjesGaussRule (volume : Measure StieltjesInterval) 2) :
    r.p=Polynomial.X^2-Polynomial.X+Polynomial.C (1/6) ∧
    (∀ i,r.weights i=1/2) ∧
    (∀ z : ℂ,(∀ i,1-z*(r.nodes i:ℂ)≠0) →
      stieltjesDiscreteTransform r.nodes r.weights z=(1-z/2)/(1-z+z^2/6)) := by
  have hp := stieltjes_orthogonal_unique volume stieltjes_uniform_positive r.orthogonal stieltjes_uniform_p2
  have hnode := stieltjes_gauss_nodal volume r
  rw [hp,Fin.prod_univ_two,sub_mul,mul_sub,mul_sub,Polynomial.X_mul_C,← pow_two,
    ← map_mul] at hnode
  have hsum : r.nodes 0+r.nodes 1=1 := by
    have hc := congrArg (fun p : ℝ[X] => p.coeff 1) hnode
    simp [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_X_pow,Polynomial.coeff_X] at hc
    linarith
  have hprod : r.nodes 0*r.nodes 1=1/6 := by
    have hc := congrArg (fun p : ℝ[X] => p.coeff 0) hnode
    simp [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_X_pow,Polynomial.coeff_X] at hc
    linarith
  have hmass := stieltjes_gauss_mass volume r
  rw [stieltjes_uniform_moment,Fin.sum_univ_two] at hmass
  norm_num at hmass
  have hmoment := stieltjes_gauss_moments volume r 1 (by decide)
  rw [stieltjes_uniform_moment,Fin.sum_univ_two] at hmoment
  norm_num at hmoment
  have hne : r.nodes 0≠r.nodes 1 := fun h => (by decide : (0:Fin 2)≠1) (r.distinct h)
  have hw0 : r.weights 0=1/2 := by
    have he : (r.weights 0-1/2)*(r.nodes 0-r.nodes 1)=0 := by
      nlinarith [mul_comm (r.weights 1) (r.nodes 1), congrArg (fun x : ℝ => x*r.nodes 1) hmass]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne))
  have hw1 : r.weights 1=1/2 := by linarith
  have hw (i : Fin 2) : r.weights i=1/2 := by fin_cases i <;> assumption
  refine ⟨hp,hw,?_⟩
  intro z hz
  unfold stieltjesDiscreteTransform
  rw [Fin.sum_univ_two,hw0,hw1]
  have hsum' : (r.nodes 0:ℂ)+(r.nodes 1:ℂ)=1 := by exact_mod_cast hsum
  have hprod' : (r.nodes 0:ℂ)*(r.nodes 1:ℂ)=1/6 := by rw [← Complex.ofReal_mul,hprod]; norm_num
  have he : (1-z*(r.nodes 0:ℂ))*(1-z*(r.nodes 1:ℂ))=1-z+z^2/6 := by
    linear_combination -z*hsum'+z^2*hprod'
  rw [← he]
  push_cast
  field_simp [hz 0,hz 1]
  linear_combination -z*hsum'


/-- The source's two nodes, exactly in either order. -/
theorem stieltjes_uniform_two_nodes (r : StieltjesGaussRule (volume : Measure StieltjesInterval) 2) :
    ∀ i, r.nodes i=(1+1/Real.sqrt 3)/2 ∨ r.nodes i=(1-1/Real.sqrt 3)/2 := by
  have hp := (stieltjes_uniform_gauss_two r).1
  intro i
  have he := r.root i
  rw [hp,eval_add,eval_sub,eval_pow,eval_X,eval_C] at he
  have hs : Real.sqrt (3:ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt (3:ℝ)≠0 := by intro hz; rw [hz,zero_pow (by decide : (2:ℕ)≠0)] at hs; norm_num at hs
  have hd : (1/(2*Real.sqrt 3))^2=(1/12:ℝ) := by
    rw [div_pow,one_pow,mul_pow,hs]
    norm_num
  have hh : (r.nodes i-1/2)^2=(1/(2*Real.sqrt 3))^2 := by rw [hd]; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
  · left
    have heq : (1+1/Real.sqrt 3)/2=1/2+1/(2*Real.sqrt 3) := by field_simp
    rw [heq]
    linarith
  · right
    have heq : (1-1/Real.sqrt 3)/2=1/2-1/(2*Real.sqrt 3) := by field_simp
    rw [heq]
    linarith

/-- The leading complex analytic error is the actual positive squared
orthogonal norm, with the real moment calculation cross-check. -/
theorem stieltjes_gauss_first_analytic {n : ℕ} (hn : 0<n)
    (hμ : StieltjesInteriorPositive μ) (r : StieltjesGaussRule μ n) :
    (fun z : ℂ => stieltjesTransform μ z-stieltjesDiscreteTransform r.nodes r.weights z-
      (stieltjesPolyIntegral μ (r.p^2):ℂ)*z^(2*n)) =O[𝓝 0]
      (fun z : ℂ => ‖z‖^(2*n+1)) := by
  have h := stieltjes_gauss_first_error_coeff μ hn hμ r
  have hh := pade_analytic_leading (stieltjes_complex_taylor μ)
    (stieltjesNumerator r.nodes r.weights) (stieltjesDenominator r.nodes)
    (stieltjes_denominator_normalized _) (2*n) _ h.1 h.2.1
  have hnz : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖<1 :=
    Filter.Eventually.mono (Metric.ball_mem_nhds (0:ℂ) zero_lt_one) (fun z hz => by
      simpa [dist_zero_right] using Metric.mem_ball.mp hz)
  apply hh.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hnz] with z hz
  rw [stieltjes_discrete_eval _ _ z]
  intro i he
  have hg : z*(r.nodes i:ℂ)=1 := (sub_eq_zero.mp he).symm
  have hh := congrArg norm hg
  rw [norm_mul,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (r.interior i).1] at hh
  nlinarith [(r.interior i).1,(r.interior i).2,hz,norm_nonneg z]


/-- Complex coefficients are allowed as well. This is the actual padded
reciprocal polynomial, not the ordinary reverse of a defective degree. -/
theorem stieltjes_pade_orthogonality_complex (n : ℕ) (hn : 0<n) (Q : ℂ[X])
    (hQd : Q.natDegree≤n) (hQ0 : Q.coeff 0=1) :
    let p : ℂ[X] := ∑ j∈Finset.range (n+1),Polynomial.C (Q.coeff j)*Polynomial.X^(n-j)
    p.Monic ∧ p.natDegree=n ∧
    ((∃ P : ℂ[X],PadePair (stieltjesComplexSeries μ) (n-1) n P Q) ↔
      ∀ l<n,stieltjesPolyIntegralC μ (p*Polynomial.X^l)=0) := by
  dsimp only
  let p : ℂ[X] := ∑ j∈Finset.range (n+1),Polynomial.C (Q.coeff j)*Polynomial.X^(n-j)
  have hd : p.natDegree≤n := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  have hc : p.coeff n=1 := by
    unfold p
    rw [finset_sum_coeff,Finset.sum_eq_single 0]
    · simp [Polynomial.coeff_X_pow,hQ0]
    · intro j hj hj0
      have he : n≠n-j := by have := Finset.mem_range.mp hj; omega
      simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,he]
    · simp
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; exact one_ne_zero),?_⟩
  have he (l : ℕ) :
      stieltjesPolyIntegralC μ (p*Polynomial.X^l)=
        PowerSeries.coeff (n+l) ((Q:PowerSeries ℂ)*stieltjesComplexSeries μ) := by
    have hm (j : ℕ) :
        stieltjesPolyIntegralC μ (Polynomial.X^j)=(stieltjesMoment μ j:ℂ) := by
      change (∫ x : StieltjesInterval,(Polynomial.X^j:ℂ[X]).eval (x.val:ℂ) ∂μ)=_
      simp only [eval_pow,eval_X,← Complex.ofReal_pow]
      exact integral_complex_ofReal
    have hlhs : stieltjesPolyIntegralC μ (p*Polynomial.X^l)=
        ∑ j∈Finset.range (n+1),Q.coeff j*(stieltjesMoment μ (n+l-j):ℂ) := by
      unfold p
      rw [Finset.sum_mul,map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [mul_assoc,← pow_add,← smul_eq_C_mul,map_smul,smul_eq_mul,hm,show n-j+l=n+l-j by omega]
    rw [hlhs]
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQd)]
    change _ = PowerSeries.coeff (n+l) (Polynomial.coeToPowerSeries.ringHom
      (∑ j∈Finset.range (n+1),Polynomial.C (Q.coeff j)*Polynomial.X^j)*stieltjesComplexSeries μ)
    simp only [map_sum,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C,Polynomial.coe_X,Finset.sum_mul,mul_assoc]
    apply Finset.sum_congr rfl
    intro j hj
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_pos (by have := Finset.mem_range.mp hj; omega),
      stieltjesComplex_coeff]
  constructor
  · rintro ⟨P,h⟩ l hl
    have hh := (padeContact_iff_coeff _ _).mp h.contact (n+l) (by omega)
    rw [map_sub,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.numerator_degree; omega),sub_zero] at hh
    exact (he l).trans hh
  · intro h
    let P := PowerSeries.trunc n ((Q:PowerSeries ℂ)*stieltjesComplexSeries μ)
    refine ⟨P,⟨?_,hQd,hQ0,?_⟩⟩
    · have hh := PowerSeries.natDegree_trunc_lt ((Q:PowerSeries ℂ)*stieltjesComplexSeries μ) (n-1)
      rw [show n-1+1=n by omega] at hh
      exact Nat.le_sub_one_of_lt hh
    · apply (padeContact_iff_coeff _ _).mpr
      intro k hk
      rw [map_sub,Polynomial.coeff_coe]
      unfold P
      rw [PowerSeries.coeff_trunc]
      by_cases hkn : k<n
      · rw [if_pos hkn,sub_self]
      · rw [if_neg hkn,sub_zero,← show n+(k-n)=k by omega,← he]
        exact h (k-n) (by omega)

end
end MathLibrary.ApproximationTheory
