import MathLibrary.ApproximationTheory.UvarovUpdates
import Mathlib.Analysis.Polynomial.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Lagrange

namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter MeasureTheory
open scoped Polynomial BigOperators Topology ENNReal
noncomputable section

theorem chr_integral_poly_pos (M : UvMeasure) (p : ℝ[X]) (hp : p≠0)
    (hn : ∀ x∈M.μ.support,0≤p.eval x) : 0<∫ x,p.eval x ∂M.μ := by
  have hnn : 0≤ᵐ[M.μ] p.eval := by
    filter_upwards [M.μ.support_mem_ae] with x hx
    exact hn x hx
  have hi := uv_integrable M _ p.continuous
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp h.symm
  have hAE : {x:ℝ|p.IsRoot x}∈ae M.μ := hz
  have hs := M.μ.support_subset_of_isClosed (isClosed_eq p.continuous continuous_const) hAE
  exact hp (eq_zero_of_infinite_isRoot p (M.infinite_support.mono hs))

theorem chr_inner_mul (M : UvMeasure) (p q r : ℝ[X]) :
    uvInner M (p*q) r=uvInner M q (p*r) := by
  unfold uvInner
  congr 1; funext x; simp only [eval_mul]; ring

def chrDensity (p : ℝ[X]) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (p.eval x)

theorem chr_density_meas (p : ℝ[X]) : Measurable (chrDensity p) := p.continuous.measurable.ennreal_ofReal

theorem chr_density_support (M : UvMeasure) (p : ℝ[X]) :
    {x | x∈M.μ.support ∧ 0<p.eval x} ⊆ (M.μ.withDensity (chrDensity p)).support := by
  intro x hx
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU
  rw [withDensity_apply _ hU.measurableSet,setLIntegral_pos_iff (chr_density_meas p)]
  have hO : IsOpen {t:ℝ | 0<p.eval t} := isOpen_lt continuous_const p.continuous
  have hV : IsOpen ({t:ℝ|0<p.eval t}∩U) := hO.inter hU
  have hμ := (Measure.mem_support_iff_forall x).mp hx.1 _ (hV.mem_nhds ⟨hx.2,hxU⟩)
  apply hμ.trans_le
  apply measure_mono
  intro y hy
  exact ⟨by simpa [Function.support,chrDensity,ENNReal.ofReal_pos] using (show 0<p.eval y from hy.1),hy.2⟩

def chrWeight (M : UvMeasure) (p : ℝ[X]) (hp : p≠0) (hn : ∀ x∈M.μ.support,0≤p.eval x) : UvMeasure where
  μ := M.μ.withDensity (chrDensity p)
  finite := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply lt_top_iff_ne_top.mpr
    have hnn : 0≤ᵐ[M.μ] p.eval := by
      filter_upwards [M.μ.support_mem_ae] with x hx
      exact hn x hx
    exact (lintegral_ofReal_ne_top_iff_integrable p.continuous.aestronglyMeasurable hnn).mpr (uv_integrable M _ p.continuous)
  bounded_support := by
    obtain ⟨a,b,hab⟩:=M.bounded_support
    exact ⟨a,b,(withDensity_absolutelyContinuous _ _).support_mono.trans hab⟩
  infinite_support := by
    have hf := M.infinite_support.diff (finite_setOf_isRoot hp)
    apply hf.mono
    intro x hx
    apply chr_density_support M p
    exact ⟨hx.1,lt_of_le_of_ne (hn x hx.1) (Ne.symm hx.2)⟩

theorem chr_weight_support_subset (M : UvMeasure) (p : ℝ[X]) (hp : p≠0)
    (hn : ∀ x∈M.μ.support,0≤p.eval x) : (chrWeight M p hp hn).μ.support ⊆ M.μ.support :=
  (withDensity_absolutelyContinuous _ _).support_mono

theorem chr_weight_inner (M : UvMeasure) (p : ℝ[X]) (hp : p≠0) (hn : ∀ x∈M.μ.support,0≤p.eval x)
    (q r : ℝ[X]) :
    uvInner (chrWeight M p hp hn) q r=uvInner M (p*q) r := by
  unfold uvInner
  change (∫ x,q.eval x*r.eval x ∂(M.μ.withDensity (chrDensity p)))=_
  rw [integral_withDensity_eq_integral_toReal_smul (chr_density_meas p) (Filter.Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [M.μ.support_mem_ae] with x hx
  rw [smul_eq_mul,chrDensity,ENNReal.toReal_ofReal (hn x hx),eval_mul]
  ring

theorem chr_support_interval_ae (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) :
    Icc a b∈ae M.μ := Filter.mem_of_superset M.μ.support_mem_ae hs

theorem chr_interval_nonempty (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) : a<b := by
  by_contra! h
  have hsub : M.μ.support ⊆ {a} := by
    intro x hx
    have hh:=hs hx
    simp only [mem_singleton_iff]
    exact le_antisymm (hh.2.trans h) hh.1
  exact M.infinite_support ((finite_singleton a).subset hsub)

def chrOddRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter (fun r=>Odd (p.rootMultiplicity r))

def chrOddProduct (p : ℝ[X]) : ℝ[X] := ∏ r∈chrOddRoots p,(X-C r)

theorem chr_odd_product_degree (p : ℝ[X]) : (chrOddProduct p).natDegree=(chrOddRoots p).card :=
  natDegree_finset_prod_X_sub_C_eq_card _ id

theorem chr_odd_product_monic (p : ℝ[X]) : (chrOddProduct p).Monic := monic_prod_X_sub_C id _

theorem chr_monic_odd_product_nonneg (p : ℝ[X]) (hp : p.Monic) (x : ℝ) :
    0≤(p*chrOddProduct p).eval x := by
  classical
  obtain ⟨q,hq,_,hqr⟩:=exists_prod_multiset_X_sub_C_mul p
  have hqm : q.Monic := by
    have hh := congrArg leadingCoeff hq
    rw [leadingCoeff_mul,(monic_multisetProd_X_sub_C p.roots).leadingCoeff,one_mul,hp.leadingCoeff] at hh
    exact hh
  have hqpos : 0<q.eval x := by
    apply zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    · intro y hy
      have hmem := (mem_roots hqm.ne_zero).mpr hy
      rw [hqr] at hmem
      simp at hmem
    · rw [hqm.leadingCoeff]; norm_num
  have hPe := congrArg (Polynomial.eval x) hq
  rw [eval_mul,prod_multiset_root_eq_finset_root,eval_prod] at hPe
  rw [eval_mul,←hPe,chrOddProduct,eval_prod]
  have hOdd : (∏ r∈chrOddRoots p,(X-C r:ℝ[X]).eval x)=
      ∏ r∈p.roots.toFinset, if Odd (p.rootMultiplicity r) then x-r else 1 := by
    simp [chrOddRoots,Finset.prod_filter]
  rw [hOdd]
  simp only [eval_pow,eval_sub,eval_X,eval_C]
  rw [mul_right_comm,←Finset.prod_mul_distrib]
  apply mul_nonneg _ hqpos.le
  apply Finset.prod_nonneg
  intro y _
  rcases (p.rootMultiplicity y).even_or_odd with he|ho
  · rw [if_neg (Nat.not_odd_iff_even.mpr he),mul_one]
    exact he.pow_nonneg _
  · rw [if_pos ho,←pow_succ]
    exact ho.add_odd odd_one |>.pow_nonneg _

theorem chr_odd_roots_card (M : UvMeasure) (n : ℕ) : (chrOddRoots (uvP M n)).card=n := by
  classical
  apply le_antisymm
  · calc
      _≤(uvP M n).roots.toFinset.card := Finset.card_filter_le _ _
      _≤(uvP M n).roots.card := Multiset.toFinset_card_le _
      _≤(uvP M n).natDegree := card_roots' _
      _=n := uv_P_degree M n
  · by_contra! h
    have hq := uv_P_orthogonal_low M n (chrOddProduct (uvP M n)) (by rwa [chr_odd_product_degree])
    have hp := chr_integral_poly_pos M (uvP M n*chrOddProduct (uvP M n))
      (mul_ne_zero (uv_P_monic M n).ne_zero (chr_odd_product_monic _).ne_zero)
      (fun x _=>chr_monic_odd_product_nonneg _ (uv_P_monic M n) x)
    unfold uvInner at hq
    simp only [eval_mul] at hp
    linarith

theorem chr_roots_exact_odd (M : UvMeasure) (n : ℕ) : (uvP M n).roots=(chrOddRoots (uvP M n)).val := by
  apply roots_eq_of_natDegree_le_card_of_ne_zero
  · intro x hx
    exact (mem_roots (uv_P_monic M n).ne_zero).mp
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  · rw [uv_P_degree,chr_odd_roots_card]
  · exact (uv_P_monic M n).ne_zero

def chrRoots (M : UvMeasure) (n : ℕ) : Finset ℝ := (uvP M n).roots.toFinset

theorem chr_roots_eq_odd (M : UvMeasure) (n : ℕ) : chrRoots M n=chrOddRoots (uvP M n) := by
  unfold chrRoots; rw [chr_roots_exact_odd]; simp

theorem chr_roots_card (M : UvMeasure) (n : ℕ) : (chrRoots M n).card=n := by rw [chr_roots_eq_odd,chr_odd_roots_card]

theorem chr_roots_exact (M : UvMeasure) (n : ℕ) : (uvP M n).roots=(chrRoots M n).val := by
  rw [chr_roots_eq_odd,chr_roots_exact_odd]

theorem chr_root_mem (M : UvMeasure) (n : ℕ) (x : ℝ) :
    x∈chrRoots M n ↔ (uvP M n).eval x=0 := by
  simp [chrRoots,mem_roots (uv_P_monic M n).ne_zero,IsRoot.def]

theorem chr_root_simple (M : UvMeasure) (n : ℕ) (x : ℝ) (hx : (uvP M n).eval x=0) :
    (uvP M n).rootMultiplicity x=1 := by
  rw [←count_roots,chr_roots_exact]
  exact Multiset.count_eq_one_of_mem (chrRoots M n).nodup ((chr_root_mem M n x).mpr hx)

theorem chr_root_product (M : UvMeasure) (n : ℕ) :
    uvP M n=∏ r∈chrRoots M n,(X-C r) := by
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (uv_P_monic M n)
    (by rw [chr_roots_exact,uv_P_degree]; exact chr_roots_card M n)
  rw [chr_roots_exact] at h
  exact h.symm

/-- Math Workspace anchor: h-08df58588d1ecef5
任意真实有限正测度、无限支撑包含于闭区间[a,b]，其全部首一正交多项式的 n 个实根互异且均在(a,b)，边外左值符号为(−1)^n、右值为正；线性非负密度 (x−c) 乘原测度（c≤a）所得真实测度仍有限、正、紧支撑、无限支撑。 -/
theorem chr_root_internal (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (r : ℝ) (hr : (uvP M n).eval r=0) : r∈Ioo a b := by
  have hdiv : X-C r∣uvP M n := dvd_iff_isRoot.mpr hr
  obtain ⟨q,hq⟩:=hdiv
  have hqne : q≠0 := by intro h; rw [h,mul_zero] at hq; exact (uv_P_monic M n).ne_zero hq
  have hdeg : q.natDegree<n := by
    have he:=congrArg natDegree hq
    rw [uv_P_degree,natDegree_mul (X_sub_C_ne_zero r) hqne,natDegree_X_sub_C] at he
    omega
  have hz:=uv_P_orthogonal_low M n q hdeg
  rw [hq] at hz
  unfold uvInner at hz
  by_contra! h
  rcases not_and_or.mp h with hl|hu
  · have hp : 0<∫ x,((X-C r)*q^2:ℝ[X]).eval x ∂M.μ := by
      apply chr_integral_poly_pos M _ (mul_ne_zero (X_sub_C_ne_zero r) (pow_ne_zero _ hqne))
      intro x hx; simp only [eval_mul,eval_sub,eval_X,eval_C,eval_pow]
      exact mul_nonneg (sub_nonneg.mpr ((le_of_not_gt hl).trans (hs hx).1)) (sq_nonneg _)
    simp only [eval_mul,pow_two] at hp
    simp only [eval_mul,mul_assoc] at hz
    rw [hz] at hp
    exact (lt_irrefl _ hp)
  · have hp : 0<∫ x,((C r-X)*q^2:ℝ[X]).eval x ∂M.μ := by
      apply chr_integral_poly_pos M _ (mul_ne_zero (by simpa [neg_sub] using neg_ne_zero.mpr (X_sub_C_ne_zero r)) (pow_ne_zero _ hqne))
      intro x hx; simp only [eval_mul,eval_sub,eval_X,eval_C,eval_pow]
      exact mul_nonneg (sub_nonneg.mpr ((hs hx).2.trans (le_of_not_gt hu))) (sq_nonneg _)
    have he : (fun x:ℝ=>((C r-X)*q^2:ℝ[X]).eval x)=fun x=> -(((X-C r)*q).eval x*q.eval x) := by
      funext x; simp; ring
    rw [he,integral_neg,hz,neg_zero] at hp
    exact (lt_irrefl _ hp)

theorem chr_left_sign (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : c≤a) : 0<(-1:ℝ)^n*(uvP M n).eval c := by
  have h := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
    (P:=uvP M n) (x:=c) (fun y hy=>hc.trans_lt (chr_root_internal M a b hs n y hy).1)
    (by rw [(uv_P_monic M n).leadingCoeff]; norm_num)
  simpa [uv_P_degree,Int.cast_negOnePow_natCast] using h

theorem chr_right_sign (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : b≤c) : 0<(uvP M n).eval c :=
  zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (fun y hy=>(chr_root_internal M a b hs n y hy).2.trans_le hc)
    (by rw [(uv_P_monic M n).leadingCoeff]; norm_num)

def chrRoot (M : UvMeasure) (n : ℕ) : Fin n ↪o ℝ :=
  (chrRoots M n).orderEmbOfFin (chr_roots_card M n)

theorem chr_root_index_zero (M : UvMeasure) (n : ℕ) (i : Fin n) :
    (uvP M n).eval (chrRoot M n i)=0 :=
  (chr_root_mem M n _).mp (Finset.orderEmbOfFin_mem _ _ i)

theorem chr_root_index_internal (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (i : Fin n) : chrRoot M n i∈Ioo a b :=
  chr_root_internal M a b hs n _ (chr_root_index_zero M n i)

def chrLeft (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (c : ℝ) (hc : c≤a) : UvMeasure :=
  chrWeight M (X-C c) (X_sub_C_ne_zero c) (fun x hx=>by simpa using sub_nonneg.mpr (hc.trans (hs hx).1))

def chrRight (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (c : ℝ) (hc : b≤c) : UvMeasure :=
  chrWeight M (C c-X) (by simpa [neg_sub] using neg_ne_zero.mpr (X_sub_C_ne_zero c))
    (fun x hx=>by simpa using sub_nonneg.mpr ((hs hx).2.trans hc))

theorem chr_left_support (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (c : ℝ) (hc : c≤a) :
    (chrLeft M a b hs c hc).μ.support ⊆ Icc a b :=
  (chr_weight_support_subset _ _ _ _).trans hs

theorem chr_right_support (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (c : ℝ) (hc : b≤c) :
    (chrRight M a b hs c hc).μ.support ⊆ Icc a b :=
  (chr_weight_support_subset _ _ _ _).trans hs

theorem chr_left_inner (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (c : ℝ) (hc : c≤a)
    (p q : ℝ[X]) : uvInner (chrLeft M a b hs c hc) p q=uvInner M ((X-C c)*p) q :=
  chr_weight_inner _ _ _ _ _ _

theorem chr_right_inner (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (c : ℝ) (hc : b≤c)
    (p q : ℝ[X]) : uvInner (chrRight M a b hs c hc) p q= -uvInner M ((X-C c)*p) q := by
  rw [chrRight,chr_weight_inner,show (C c-X)*p=C (-1)*((X-C c)*p) by simp; ring,uv_inner_C,neg_one_mul]

def chrRatio (M : UvMeasure) (n : ℕ) (c : ℝ) : ℝ :=
  (uvP M (n+1)).eval c/(uvP M n).eval c

def chrNumerator (M : UvMeasure) (n : ℕ) (c : ℝ) : ℝ[X] :=
  uvP M (n+1)-C (chrRatio M n c)*uvP M n

def chrQ (M : UvMeasure) (n : ℕ) (c : ℝ) : ℝ[X] := chrNumerator M n c /ₘ (X-C c)

theorem chr_ratio_left_neg (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (c : ℝ) (hc : c≤a) :
    chrRatio M n c<0 := by
  have h1:=chr_left_sign M a b hs n c hc
  have h2:=chr_left_sign M a b hs (n+1) c hc
  rw [pow_succ] at h2
  have hs : ((-1:ℝ)^n)^2=1 := by rw [←pow_mul,Nat.mul_comm n 2,pow_mul]; norm_num
  have hm:=mul_pos h1 h2
  have hneg : (uvP M (n+1)).eval c*(uvP M n).eval c<0 := by
    have he : ((-1:ℝ)^n*(uvP M n).eval c)*((-1)^n*(-1)*(uvP M (n+1)).eval c)=
        -((-1:ℝ)^n)^2*((uvP M (n+1)).eval c*(uvP M n).eval c) := by ring
    rw [he,hs,neg_one_mul] at hm
    linarith
  exact div_neg_iff.mpr (mul_neg_iff.mp hneg)

theorem chr_ratio_right_pos (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (c : ℝ) (hc : b≤c) :
    0<chrRatio M n c := div_pos (chr_right_sign M a b hs _ _ hc) (chr_right_sign M a b hs _ _ hc)

theorem chr_num_properties (M : UvMeasure) (n : ℕ) (c : ℝ) (hc : (uvP M n).eval c≠0) :
    (chrNumerator M n c).natDegree=n+1 ∧ (chrNumerator M n c).Monic ∧
      (chrNumerator M n c).eval c=0 := by
  have hd := uv_correct_monic_degree M (n+1) (by omega) (C (chrRatio M n c)*uvP M n)
    ((natDegree_C_mul_le _ _).trans_lt (by rw [uv_P_degree]; omega))
  refine ⟨hd.1,hd.2,?_⟩
  simp only [chrNumerator,eval_sub,eval_mul,eval_C,chrRatio]
  rw [div_mul_cancel₀ _ hc,sub_self]

theorem chr_Q_identity (M : UvMeasure) (n : ℕ) (c : ℝ) (hc : (uvP M n).eval c≠0) :
    (X-C c)*chrQ M n c=chrNumerator M n c := by
  have hd : X-C c∣chrNumerator M n c := dvd_iff_isRoot.mpr (chr_num_properties M n c hc).2.2
  have he := modByMonic_add_div (chrNumerator M n c) (X-C c)
  rw [(modByMonic_eq_zero_iff_dvd (monic_X_sub_C c)).mpr hd,zero_add] at he
  exact he

theorem chr_Q_degree_monic (M : UvMeasure) (n : ℕ) (c : ℝ) (hc : (uvP M n).eval c≠0) :
    (chrQ M n c).natDegree=n ∧ (chrQ M n c).Monic := by
  have hn := chr_num_properties M n c hc
  have hq : chrQ M n c≠0 := by
    intro h; have he:=chr_Q_identity M n c hc; rw [h,mul_zero] at he
    exact hn.2.1.ne_zero he.symm
  have h := congrArg natDegree (chr_Q_identity M n c hc)
  rw [natDegree_mul (X_sub_C_ne_zero c) hq,natDegree_X_sub_C,hn.1] at h
  have hl:=congrArg leadingCoeff (chr_Q_identity M n c hc)
  rw [leadingCoeff_mul,(monic_X_sub_C c).leadingCoeff,one_mul,hn.2.1.leadingCoeff] at hl
  exact ⟨by omega,hl⟩

theorem chr_Q_eval (M : UvMeasure) (n : ℕ) (c x : ℝ) (hc : (uvP M n).eval c≠0) (hx : x≠c) :
    (chrQ M n c).eval x=((uvP M (n+1)).eval x-chrRatio M n c*(uvP M n).eval x)/(x-c) := by
  have h:=congrArg (Polynomial.eval x) (chr_Q_identity M n c hc)
  simp only [eval_mul,eval_sub,eval_X,eval_C,chrNumerator] at h
  apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
  linarith [h,mul_comm ((chrQ M n c).eval x) (x-c)]

theorem chr_Q_at_c (M : UvMeasure) (n : ℕ) (c : ℝ) (hc : (uvP M n).eval c≠0) :
    (chrQ M n c).eval c=(uvP M (n+1)).derivative.eval c-chrRatio M n c*(uvP M n).derivative.eval c := by
  have h := congrArg (Polynomial.eval c ∘ derivative) (chr_Q_identity M n c hc)
  simpa [Function.comp_apply,derivative_mul,chrNumerator] using h

theorem chr_Q_old_inner_low (M : UvMeasure) (n : ℕ) (c : ℝ) (hc : (uvP M n).eval c≠0)
    (q : ℝ[X]) (hq : q.natDegree<n) : uvInner M ((X-C c)*chrQ M n c) q=0 := by
  rw [chr_Q_identity M n c hc,chrNumerator,uv_inner_sub,uv_inner_C,uv_P_orthogonal_low M n q hq,
    uv_P_orthogonal_low M (n+1) q (by omega),mul_zero,sub_self]

/-- Math Workspace anchor: h-dd9287a2b216a6e7
实际左线性改权的新首一正交多项式 Q_n 等于 (P_{n+1}−r_nP_n)/(X−c) 的真正多项式商，在 c 处也有确定值；r_n=P_{n+1}(c)/P_n(c)<0，其实际平方范数为 −r_n h_n。 -/
theorem chr_left_update (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (c : ℝ) (hc : c≤a) :
    uvP (chrLeft M a b hs c hc) n=chrQ M n c := by
  have hne : (uvP M n).eval c≠0 := right_ne_zero_of_mul (chr_left_sign M a b hs n c hc).ne'
  have hq := chr_Q_degree_monic M n c hne
  symm; apply uv_monic_unique _ _ _ hq.2 hq.1
  intro q hqd
  rw [chr_left_inner M a b hs c hc,chr_Q_old_inner_low M n c hne q hqd]

theorem chr_right_update (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (c : ℝ) (hc : b≤c) :
    uvP (chrRight M a b hs c hc) n=chrQ M n c := by
  have hne := (chr_right_sign M a b hs n c hc).ne'
  have hq := chr_Q_degree_monic M n c hne
  symm; apply uv_monic_unique _ _ _ hq.2 hq.1
  intro q hqd
  rw [chr_right_inner M a b hs c hc,chr_Q_old_inner_low M n c hne q hqd,neg_zero]

theorem chr_monic_zero (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree=0) : p=1 := by
  rw [eq_C_of_natDegree_eq_zero hd,←hd,coeff_natDegree,hp.leadingCoeff,C_1]

theorem chr_old_inner_monic (M : UvMeasure) (n : ℕ) (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    uvInner M (uvP M n) p=uvH M n := by
  by_cases hn:n=0
  · rw [hn,chr_monic_zero p hp (hd.trans hn),uv_P0]; simp [uvH,uvEnergy,uv_P0]
  have ht : p.coeff n=1 := by simpa only [←coeff_natDegree,hd] using hp.leadingCoeff
  have hr : (p-uvP M n).natDegree<n := by simpa [ht] using uv_cancel_top M n (Nat.pos_of_ne_zero hn) p hd.le
  have hz := uv_P_orthogonal_low M n (p-uvP M n) hr
  rw [uv_inner_comm,uv_inner_sub,uv_inner_comm M p] at hz
  change uvInner M (uvP M n) p-uvH M n=0 at hz
  linarith

theorem chr_norm_old (M : UvMeasure) (n : ℕ) (c : ℝ) (hc : (uvP M n).eval c≠0) :
    uvInner M ((X-C c)*chrQ M n c) (chrQ M n c)= -chrRatio M n c*uvH M n := by
  have hq := chr_Q_degree_monic M n c hc
  rw [chr_Q_identity M n c hc,chrNumerator,uv_inner_sub,uv_inner_C,
    uv_P_orthogonal_low M (n+1) _ (by rw [hq.1]; omega),chr_old_inner_monic _ _ _ hq.2 hq.1,zero_sub,neg_mul]

theorem chr_left_norm (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (c : ℝ) (hc : c≤a) :
    uvH (chrLeft M a b hs c hc) n= -chrRatio M n c*uvH M n := by
  have hne : (uvP M n).eval c≠0 := right_ne_zero_of_mul (chr_left_sign M a b hs n c hc).ne'
  unfold uvH uvEnergy
  rw [chr_left_update M a b hs n c hc,chr_left_inner M a b hs c hc,chr_norm_old M n c hne]
  rfl

/-- Math Workspace anchor: h-216fab9e1f2d771b
实际右侧改权 dν=(c−x)dμ，c≥b，新首一 Q_n 的商公式相同且 r_n>0，平方范数为+r_n h_n。内部有符号线性权一般不能保留正定性。 -/
theorem chr_right_norm (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (c : ℝ) (hc : b≤c) :
    uvH (chrRight M a b hs c hc) n=chrRatio M n c*uvH M n := by
  have hne := (chr_right_sign M a b hs n c hc).ne'
  unfold uvH uvEnergy
  rw [chr_right_update M a b hs n c hc,chr_right_inner M a b hs c hc,chr_norm_old M n c hne,neg_mul,neg_neg]
  rfl

def chrAlpha (M : UvMeasure) (n : ℕ) : ℝ := uvInner M (X*uvP M n) (uvP M n)/uvH M n

theorem chr_monic_sub (p q : ℝ[X]) (hp : p.Monic) (hr : q.natDegree<p.natDegree) :
    (p-q).natDegree=p.natDegree ∧ (p-q).Monic := by
  have htop : (p-q).coeff p.natDegree=1 := by rw [coeff_sub,coeff_natDegree,hp.leadingCoeff,coeff_eq_zero_of_natDegree_lt hr,sub_zero]
  have hle : (p-q).natDegree≤p.natDegree := (natDegree_sub_le _ _).trans (max_le le_rfl hr.le)
  have he:=le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; norm_num))
  exact ⟨he,by rw [Monic,←coeff_natDegree,he,htop]⟩

theorem chr_XP (M : UvMeasure) (n : ℕ) :
    (X*uvP M n).natDegree=n+1 ∧ (X*uvP M n).Monic := by
  refine ⟨by rw [natDegree_X_mul (uv_P_monic M n).ne_zero,uv_P_degree], monic_X.mul (uv_P_monic M n)⟩

theorem chr_recurrence_zero (M : UvMeasure) : uvP M 1=X-C (chrAlpha M 0) := by
  rw [uv_P_rec M 1]
  simp [uv_P0,chrAlpha,uvH,uvEnergy]

theorem chr_recurrence (M : UvMeasure) (n : ℕ) :
    uvP M (n+2)=(X-C (chrAlpha M (n+1)))*uvP M (n+1)-C (uvH M (n+1)/uvH M n)*uvP M n := by
  let p:=X*uvP M (n+1)-(C (chrAlpha M (n+1))*uvP M (n+1)+C (uvH M (n+1)/uvH M n)*uvP M n)
  have hr : (C (chrAlpha M (n+1))*uvP M (n+1)+C (uvH M (n+1)/uvH M n)*uvP M n).natDegree<
      (X*uvP M (n+1)).natDegree := by
    rw [(chr_XP M (n+1)).1]
    apply (natDegree_add_le _ _).trans_lt
    apply max_lt_iff.mpr
    exact ⟨(natDegree_C_mul_le _ _).trans_lt (by rw [uv_P_degree]; omega),
      (natDegree_C_mul_le _ _).trans_lt (by rw [uv_P_degree]; omega)⟩
  have hp:=chr_monic_sub _ _ (chr_XP M (n+1)).2 hr
  have hPd : p.natDegree=n+2 := hp.1.trans (chr_XP M (n+1)).1
  have h0 : ∀ j≤n+1,uvInner M p (uvP M j)=0 := by
    intro j hj
    dsimp [p]
    rw [uv_inner_sub,uv_inner_add,uv_inner_C,uv_inner_C]
    rcases eq_or_lt_of_le hj with rfl|h
    · rw [uv_P_orthogonal M n (n+1) (by omega),mul_zero,add_zero]
      unfold chrAlpha
      change uvInner M (X*uvP M (n+1)) (uvP M (n+1))-
        uvInner M (X*uvP M (n+1)) (uvP M (n+1))/uvH M (n+1)*uvH M (n+1)=0
      rw [div_mul_cancel₀ _ (uv_H_pos M (n+1)).ne',sub_self]
    · rcases eq_or_lt_of_le (show j≤n by omega) with hEq|h'
      · subst j
        rw [chr_inner_mul,chr_old_inner_monic M (n+1) _ (chr_XP M n).2 (chr_XP M n).1,
          uv_P_orthogonal M (n+1) n (by omega),mul_zero,zero_add]
        change uvH M (n+1)-uvH M (n+1)/uvH M n*uvH M n=0
        rw [div_mul_cancel₀ _ (uv_H_pos M n).ne',sub_self]
      · rw [chr_inner_mul,uv_P_orthogonal_low M (n+1) _ (by rw [(chr_XP M j).1]; omega),
          uv_P_orthogonal M (n+1) j (by omega),uv_P_orthogonal M n j (by omega),mul_zero,mul_zero,add_zero,sub_self]
  have horth : ∀ q : ℝ[X],q.natDegree<n+2→uvInner M p q=0 := by
    intro q hq
    obtain ⟨u,hu⟩:=uv_span M (n+1) q (by omega)
    rw [uv_inner_comm,hu,uv_inner_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [uv_inner_C,uv_inner_comm M _ p,h0 i (by have h:=Finset.mem_range.mp hi; omega),mul_zero]
  have h:=uv_monic_unique M (n+2) p hp.2 hPd horth
  rw [←h]; dsimp [p]; ring

theorem chr_recurrence_eval (M : UvMeasure) (n : ℕ) (x : ℝ) :
    (uvP M (n+2)).eval x=(x-chrAlpha M (n+1))*(uvP M (n+1)).eval x-
      uvH M (n+1)/uvH M n*(uvP M n).eval x := by
  rw [chr_recurrence M n]
  simp

theorem chr_root_product_fin (M : UvMeasure) (n : ℕ) :
    uvP M n=∏ i : Fin n,(X-C (chrRoot M n i)) := by
  rw [chr_root_product M n]
  have he : Finset.univ.map (chrRoot M n).toEmbedding=chrRoots M n :=
    Finset.map_orderEmbOfFin_univ _ _
  rw [←he,Finset.prod_map]
  rfl

theorem chr_neg_one_sq (n : ℕ) : ((-1:ℝ)^n)^2=1 := by
  rw [←pow_mul,Nat.mul_comm n 2,pow_mul]; norm_num

theorem chr_sign_partition (M : UvMeasure) (n k : ℕ) (hk : k≤n) (x : ℝ)
    (hl : ∀ i : Fin n,i.val < k→chrRoot M n i<x)
    (hr : ∀ i : Fin n,k ≤ i.val→x<chrRoot M n i) :
    0<(-1:ℝ)^(n-k)*(uvP M n).eval x := by
  classical
  rw [chr_root_product_fin,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  let A : Finset (Fin n) := Finset.univ.filter (fun i=>i.val < k)
  let B : Finset (Fin n) := Finset.univ.filter (fun i=>¬i.val < k)
  have hcardA : A.card=k := by dsimp [A]; rw [Fin.card_filter_val_lt,min_eq_right hk]
  have hcardB : B.card=n-k := by
    have h := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i : Fin n=>i.val < k)
    change A.card+B.card=Finset.univ.card at h
    rw [hcardA,Finset.card_univ,Fintype.card_fin] at h
    omega
  have hsplit : (∏ i : Fin n,(x-chrRoot M n i))=
      (∏ i∈A,(x-chrRoot M n i))*(∏ i∈B,(x-chrRoot M n i)) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n=>i.val < k) (fun i=>x-chrRoot M n i)).symm
  have hA : 0<∏ i∈A,(x-chrRoot M n i) := by
    apply Finset.prod_pos
    intro i hi
    exact sub_pos.mpr (hl i (Finset.mem_filter.mp hi).2)
  have hB : 0<∏ i∈B,(chrRoot M n i-x) := by
    apply Finset.prod_pos
    intro i hi
    exact sub_pos.mpr (hr i (le_of_not_gt (Finset.mem_filter.mp hi).2))
  have he : (∏ i∈B,(x-chrRoot M n i))=(-1:ℝ)^(n-k)*(∏ i∈B,(chrRoot M n i-x)) := by
    rw [←hcardB,←Finset.prod_const,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _; ring
  rw [hsplit,he]
  have h := chr_neg_one_sq (n-k)
  nlinarith [mul_pos hA hB,show (-1:ℝ)^(n-k)*((∏ i∈A,(x-chrRoot M n i))*((-1)^ (n-k)*(∏ i∈B,(chrRoot M n i-x))))=
    ((-1:ℝ)^(n-k))^2*((∏ i∈A,(x-chrRoot M n i))*(∏ i∈B,(chrRoot M n i-x))) by ring]

theorem chr_opposite_root (p : ℝ[X]) (l u : ℝ) (hlu : l<u) (h : p.eval l*p.eval u<0) :
    ∃ x∈Ioo l u,p.eval x=0 := by
  rcases mul_neg_iff.mp h with h|h
  · exact intermediate_value_Ioo' hlu.le p.continuous.continuousOn ⟨h.2,h.1⟩
  · exact intermediate_value_Ioo hlu.le p.continuous.continuousOn ⟨h.1,h.2⟩

theorem chr_signed_opposite (k : ℕ) (x y : ℝ) (hx : 0<(-1:ℝ)^(k+1)*x) (hy : 0<(-1:ℝ)^k*y) :
    x*y<0 := by
  have h:=mul_pos hx hy
  rw [pow_succ] at h
  have he : ((-1:ℝ)^k*(-1)*x)*((-1)^k*y)= -((-1:ℝ)^k)^2*(x*y) := by ring
  rw [he,chr_neg_one_sq,neg_one_mul] at h
  linarith

theorem chr_signed_opposite_rev (k : ℕ) (x y : ℝ) (hx : 0<(-1:ℝ)^k*x) (hy : 0<(-1:ℝ)^(k+1)*y) :
    x*y<0 := by rw [mul_comm]; exact chr_signed_opposite k y x hy hx

theorem chr_ordered_roots_gaps (M : UvMeasure) (n : ℕ) (l u : Fin n→ℝ)
    (hsep : ∀ i j : Fin n,i<j→u i≤l j)
    (hroot : ∀ i : Fin n,∃ x∈Ioo (l i) (u i),(uvP M n).eval x=0) :
    ∀ i : Fin n,chrRoot M n i∈Ioo (l i) (u i) := by
  choose z hz hzr using hroot
  have hm : StrictMono z := fun i j hij=>(hz i).2.trans_le (hsep i j hij) |>.trans (hz j).1
  have hmem : ∀ i,z i∈chrRoots M n := fun i=>(chr_root_mem M n _).mpr (hzr i)
  have he := Finset.orderEmbOfFin_unique (chr_roots_card M n) hmem hm
  intro i
  change (chrRoots M n).orderEmbOfFin _ i∈_
  rw [←congrFun he i]
  exact hz i

def chrGapLow (M : UvMeasure) (n : ℕ) (a : ℝ) (i : Fin (n+1)) : ℝ :=
  if h : 0 < i.val then chrRoot M n ⟨i.val-1,by omega⟩ else a

def chrGapHigh (M : UvMeasure) (n : ℕ) (b : ℝ) (i : Fin (n+1)) : ℝ :=
  if h : i.val < n then chrRoot M n ⟨i.val,h⟩ else b

theorem chr_gap_lt (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (i : Fin (n+1)) :
    chrGapLow M n a i<chrGapHigh M n b i := by
  unfold chrGapLow chrGapHigh
  split <;> split
  · exact (chrRoot M n).strictMono (by change i.val-1 < i.val; omega)
  · exact (chr_root_index_internal M a b hs n _).2
  · exact (chr_root_index_internal M a b hs n _).1
  · exact chr_interval_nonempty M a b hs

theorem chr_gap_sep (M : UvMeasure) (n : ℕ) (a b : ℝ) (i j : Fin (n+1)) (hij : i<j) :
    chrGapHigh M n b i≤chrGapLow M n a j := by
  have hi : i.val < n := by have h:=i.isLt; have h':=j.isLt; change i.val < j.val at hij; omega
  have hj : 0 < j.val := by change i.val < j.val at hij; omega
  rw [chrGapHigh,dif_pos hi,chrGapLow,dif_pos hj]
  exact (chrRoot M n).monotone (by change i.val ≤ j.val-1; change i.val < j.val at hij; omega)

def chrInterlaced (M : UvMeasure) (n : ℕ) : Prop :=
  ∀ i : Fin n,chrRoot M (n+1) i.castSucc<chrRoot M n i ∧
    chrRoot M n i<chrRoot M (n+1) i.succ

theorem chr_interlace_from_sign (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ)
    (h : ∀ i : Fin n,0<(-1:ℝ)^(n-i.val)*(uvP M (n+1)).eval (chrRoot M n i)) :
    chrInterlaced M n := by
  have hgap : ∀ i : Fin (n+1),chrRoot M (n+1) i∈Ioo (chrGapLow M n a i) (chrGapHigh M n b i) := by
    apply chr_ordered_roots_gaps M (n+1) _ _ (chr_gap_sep M n a b)
    intro i
    apply chr_opposite_root _ _ _ (chr_gap_lt M a b hs n i)
    have hL : 0<(-1:ℝ)^(n+1-i.val)*(uvP M (n+1)).eval (chrGapLow M n a i) := by
      unfold chrGapLow; split
      · rename_i hi
        rw [show n+1-i.val=n-(i.val-1) by omega]
        exact h ⟨i.val-1,by omega⟩
      · rename_i hi
        rw [show n+1-i.val=n+1 by omega]
        exact chr_left_sign M a b hs (n+1) a le_rfl
    have hU : 0<(-1:ℝ)^(n-i.val)*(uvP M (n+1)).eval (chrGapHigh M n b i) := by
      unfold chrGapHigh; split
      · rename_i hi
        exact h ⟨i.val,hi⟩
      · rename_i hi
        rw [show n-i.val=0 by omega,pow_zero,one_mul]
        exact chr_right_sign M a b hs (n+1) b le_rfl
    rw [show n+1-i.val=n-i.val+1 by have hh:=i.isLt; omega] at hL
    exact chr_signed_opposite _ _ _ hL hU
  intro i
  have h₁: (chrGapHigh M n b i.castSucc)=chrRoot M n i := by
    rw [chrGapHigh,dif_pos (by exact i.isLt)]
    congr 1
  have h₂ : chrGapLow M n a i.succ=chrRoot M n i := by
    rw [chrGapLow,dif_pos (by simp)]
    congr 1
  exact ⟨(hgap i.castSucc).2.trans_eq h₁,h₂.symm.trans_lt (hgap i.succ).1⟩

theorem chr_interlace_signs_step (M : UvMeasure) (n : ℕ) (h : chrInterlaced M n)
    (i : Fin (n+1)) : 0<(-1:ℝ)^(n+1-i.val)*(uvP M (n+2)).eval (chrRoot M (n+1) i) := by
  have hsgn := chr_sign_partition M n i.val (Nat.le_of_lt_succ i.isLt) (chrRoot M (n+1) i)
    (fun j hj=>(h j).2.trans_le ((chrRoot M (n+1)).monotone (by change j.val+1 ≤ i.val; omega)))
    (fun j hj=>((chrRoot M (n+1)).monotone (by change i.val ≤ j.val; omega)).trans_lt (h j).1)
  rw [chr_recurrence_eval,chr_root_index_zero M (n+1) i,mul_zero,zero_sub,
    show n+1-i.val=n-i.val+1 by have hh:=i.isLt; omega,pow_succ]
  have hB: 0<uvH M (n+1)/uvH M n := div_pos (uv_H_pos _ _) (uv_H_pos _ _)
  have he : (-1:ℝ)^(n-i.val)*(-1)*(-(uvH M (n+1)/uvH M n*(uvP M n).eval (chrRoot M (n+1) i)))=
      (uvH M (n+1)/uvH M n)*((-1:ℝ)^(n-i.val)*(uvP M n).eval (chrRoot M (n+1) i)) := by ring
  rw [he]; exact mul_pos hB hsgn

/-- Math Workspace anchor: h-8539028e7119ebea
一般真实首一族三项递推 P_{n+1}=(X−α_n)P_n−(h_n/h_{n−1})P_{n−1}（n≥1），零次边界明确。相邻次数所有根严格交错；以从0开始的有序实根 ξ_i，(−1)^(n−i)P_{n+1}(ξ_i)>0，等价于原文从1开始的符号式。 -/
theorem chr_interlace (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) :
    chrInterlaced M n := by
  induction n with
  | zero=>intro i; exact Fin.elim0 i
  | succ n ih=>exact chr_interlace_from_sign M a b hs (n+1) (chr_interlace_signs_step M n ih)

theorem chr_interlace_sign (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ)
    (i : Fin n) : 0<(-1:ℝ)^(n-i.val)*(uvP M (n+1)).eval (chrRoot M n i) := by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>exact chr_interlace_signs_step M n (chr_interlace M a b hs n) i

theorem chr_gapLow_succ (M : UvMeasure) (n : ℕ) (a : ℝ) (i : Fin n) :
    chrGapLow M n a i.succ=chrRoot M n i := by
  rw [chrGapLow,dif_pos (by simp)]
  congr 1

theorem chr_gapHigh_castSucc (M : UvMeasure) (n : ℕ) (b : ℝ) (i : Fin n) :
    chrGapHigh M n b i.castSucc=chrRoot M n i := by
  rw [chrGapHigh,dif_pos (by exact i.isLt)]
  congr 1

theorem chr_left_sign_at_old (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : c≤a) (i : Fin n) :
    0<(-1:ℝ)^(n-i.val)*(uvP (chrLeft M a b hs c hc) n).eval (chrRoot M n i) := by
  have hne : (uvP M n).eval c≠0 := right_ne_zero_of_mul (chr_left_sign M a b hs n c hc).ne'
  have hx : c<chrRoot M n i := hc.trans_lt (chr_root_index_internal M a b hs n i).1
  rw [chr_left_update M a b hs n c hc,chr_Q_eval M n c _ hne hx.ne',chr_root_index_zero,mul_zero,sub_zero,←mul_div_assoc]
  exact div_pos (chr_interlace_sign M a b hs n i) (sub_pos.mpr hx)

theorem chr_right_sign_at_old (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : b≤c) (i : Fin n) :
    0<(-1:ℝ)^(n-i.val+1)*(uvP (chrRight M a b hs c hc) n).eval (chrRoot M n i) := by
  have hne := (chr_right_sign M a b hs n c hc).ne'
  have hx : chrRoot M n i<c := (chr_root_index_internal M a b hs n i).2.trans_le hc
  rw [chr_right_update M a b hs n c hc,chr_Q_eval M n c _ hne hx.ne,chr_root_index_zero,mul_zero,sub_zero,←mul_div_assoc,pow_succ]
  apply div_pos_of_neg_of_neg _ (sub_neg.mpr hx)
  have hp := chr_interlace_sign M a b hs n i
  linarith [show (-1:ℝ)^(n-i.val)*(-1)*(uvP M (n+1)).eval (chrRoot M n i)=
      -((-1:ℝ)^(n-i.val)*(uvP M (n+1)).eval (chrRoot M n i)) by ring]

/-- Math Workspace anchor: h-25bf656c8f0b8a3a
对任意实际左改权及 n≥1，每个新根严格位于对应旧根 ξ_i 右侧和下一个旧根之间，末根在 ξ_{n−1} 与 b 之间；对右改权严格反向夹排，首根在 a 与 ξ_0 之间。 -/
theorem chr_left_root_shift (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : c≤a) (i : Fin n) :
    chrRoot (chrLeft M a b hs c hc) n i∈Ioo (chrRoot M n i) (chrGapHigh M n b i.succ) := by
  let N:=chrLeft M a b hs c hc
  apply chr_ordered_roots_gaps N n (fun i=>chrRoot M n i) (fun i=>chrGapHigh M n b i.succ) _ _ i
  · intro j k hjk
    change chrGapHigh M n b j.succ≤chrRoot M n k
    rw [←chr_gapLow_succ M n a k]
    exact chr_gap_sep M n a b j.succ k.succ (by simpa using hjk)
  · intro j
    apply chr_opposite_root
    · change chrRoot M n j<chrGapHigh M n b j.succ
      rw [←chr_gapLow_succ M n a j]; exact chr_gap_lt M a b hs n j.succ
    have hL:=chr_left_sign_at_old M a b hs n c hc j
    have hU : 0<(-1:ℝ)^(n-(j.val+1))*(uvP N n).eval (chrGapHigh M n b j.succ) := by
      unfold chrGapHigh; split
      · rename_i hj
        exact chr_left_sign_at_old M a b hs n c hc ⟨j.val+1,hj⟩
      · rename_i hj
        rw [show n-(j.val+1)=0 by change ¬j.val+1<n at hj; omega,pow_zero,one_mul]
        exact chr_right_sign N a b (chr_left_support M a b hs c hc) n b le_rfl
    rw [show n-j.val=n-(j.val+1)+1 by have hh:=j.isLt; omega] at hL
    exact chr_signed_opposite _ _ _ hL hU

theorem chr_left_root_between (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : c≤a) (i : Fin n) (hi : i.val+1<n) :
    chrRoot M n i<chrRoot (chrLeft M a b hs c hc) n i ∧
    chrRoot (chrLeft M a b hs c hc) n i<chrRoot M n ⟨i.val+1,hi⟩ := by
  have h:=chr_left_root_shift M a b hs n c hc i
  rw [chrGapHigh,dif_pos (show i.succ.val<n from hi)] at h
  exact h

theorem chr_left_root_last (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : c≤a) (i : Fin n) (hi : i.val+1=n) :
    chrRoot M n i<chrRoot (chrLeft M a b hs c hc) n i ∧
    chrRoot (chrLeft M a b hs c hc) n i<b := by
  have h:=chr_left_root_shift M a b hs n c hc i
  rw [chrGapHigh,dif_neg (by change ¬i.val+1<n; omega)] at h
  exact h

theorem chr_right_root_shift (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : b≤c) (i : Fin n) :
    chrRoot (chrRight M a b hs c hc) n i∈Ioo (chrGapLow M n a i.castSucc) (chrRoot M n i) := by
  let N:=chrRight M a b hs c hc
  apply chr_ordered_roots_gaps N n (fun i=>chrGapLow M n a i.castSucc) (fun i=>chrRoot M n i) _ _ i
  · intro j k hjk
    change chrRoot M n j≤chrGapLow M n a k.castSucc
    rw [←chr_gapHigh_castSucc M n b j]
    exact chr_gap_sep M n a b j.castSucc k.castSucc (by simpa using hjk)
  · intro j
    apply chr_opposite_root
    · change chrGapLow M n a j.castSucc<chrRoot M n j
      rw [←chr_gapHigh_castSucc M n b j]; exact chr_gap_lt M a b hs n j.castSucc
    have hU:=chr_right_sign_at_old M a b hs n c hc j
    have hL : 0<(-1:ℝ)^(n-j.val+2)*(uvP N n).eval (chrGapLow M n a j.castSucc) := by
      unfold chrGapLow; split
      · rename_i hj
        have hh : 0 < j.val := hj
        rw [show n-j.val+2=n-(j.val-1)+1 by omega]
        exact chr_right_sign_at_old M a b hs n c hc ⟨j.val-1,by omega⟩
      · rename_i hj
        have hh : ¬0 < j.val := hj
        rw [show n-j.val+2=n+2 by omega,pow_add]
        norm_num
        exact chr_left_sign N a b (chr_right_support M a b hs c hc) n a le_rfl
    exact chr_signed_opposite _ _ _ hL hU

theorem chr_right_root_between (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : b≤c) (i : Fin n) (hi : 0 < i.val) :
    chrRoot M n ⟨i.val-1,by omega⟩<chrRoot (chrRight M a b hs c hc) n i ∧
    chrRoot (chrRight M a b hs c hc) n i<chrRoot M n i := by
  have h:=chr_right_root_shift M a b hs n c hc i
  rw [chrGapLow,dif_pos (show 0 < i.castSucc.val from hi)] at h
  exact h

theorem chr_right_root_first (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (c : ℝ) (hc : b≤c) (i : Fin n) (hi : i.val=0) :
    a<chrRoot (chrRight M a b hs c hc) n i ∧ chrRoot (chrRight M a b hs c hc) n i<chrRoot M n i := by
  have h:=chr_right_root_shift M a b hs n c hc i
  rw [chrGapLow,dif_neg (by change ¬0 < i.val; omega)] at h
  exact h

theorem chr_K_succ (M : UvMeasure) (n : ℕ) (y : ℝ) :
    uvK M (n+1) y=uvK M n y+C ((uvP M (n+1)).eval y/uvH M (n+1))*uvP M (n+1) := by
  simp only [uvK,Finset.sum_range_succ]

theorem chr_CD_mul (M : UvMeasure) (n : ℕ) (x y : ℝ) :
    (x-y)*(uvK M n y).eval x=
      ((uvP M (n+1)).eval x*(uvP M n).eval y-(uvP M n).eval x*(uvP M (n+1)).eval y)/uvH M n := by
  induction n with
  | zero=>
    rw [uvK,chr_recurrence_zero,uv_P0]
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,eval_C,uv_P0,eval_one,mul_one,eval_sub,eval_X]
    ring
  | succ n ih=>
    rw [chr_K_succ,eval_add,eval_mul,eval_C,chr_recurrence_eval M n x,chr_recurrence_eval M n y]
    rw [mul_add,ih]
    field_simp [(uv_H_pos M n).ne',(uv_H_pos M (n+1)).ne']
    ring

theorem chr_CD (M : UvMeasure) (n : ℕ) (x y : ℝ) (hxy : x≠y) :
    (uvK M n y).eval x=
      ((uvP M (n+1)).eval x*(uvP M n).eval y-(uvP M n).eval x*(uvP M (n+1)).eval y)/(uvH M n*(x-y)) := by
  have h:=chr_CD_mul M n x y
  apply (eq_div_iff (mul_ne_zero (uv_H_pos M n).ne' (sub_ne_zero.mpr hxy))).mpr
  field_simp [(uv_H_pos M n).ne'] at h
  linarith [h,show (uvK M n y).eval x*(uvH M n*(x-y))=(x-y)*(uvK M n y).eval x*uvH M n by ring]

/-- Math Workspace anchor: h-3e4d2ffebd12b568
对任意实际测度及任意 n，一般 CD 核满足乘法恒等式 (x−y)K_n(x,y)=[P_{n+1}(x)P_n(y)−P_n(x)P_{n+1}(y)]/h_n；非对角处精确商式。若 P_n(c)≠0，则 Q_n=(h_n/P_n(c))K_n(·,c) 是真实多项式恒等式。 -/
theorem chr_Q_kernel (M : UvMeasure) (n : ℕ) (c : ℝ) (hc : (uvP M n).eval c≠0) :
    chrQ M n c=C (uvH M n/(uvP M n).eval c)*uvK M n c := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero c)
  rw [chr_Q_identity M n c hc,chrNumerator]
  apply Polynomial.funext
  intro x
  simp only [eval_sub,eval_mul,eval_C,eval_X,chrRatio]
  have h:=chr_CD_mul M n x c
  field_simp [(uv_H_pos M n).ne'] at h
  field_simp [hc]
  linear_combination -h

def chrRadauNodes (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) : Finset ℝ :=
  insert a (chrRoots (chrLeft M a b hs a le_rfl) n)

theorem chr_radau_nodes_card (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) :
    (chrRadauNodes M a b hs n).card=n+1 := by
  have hN : a∉chrRoots (chrLeft M a b hs a le_rfl) n := by
    intro h
    have he:= (chr_root_mem _ _ _).mp h
    have hi := chr_root_internal _ a b (chr_left_support M a b hs a le_rfl) n a he
    exact lt_irrefl _ hi.1
  rw [chrRadauNodes,Finset.card_insert_of_notMem hN,chr_roots_card]

def chrRadauDiv (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) : ℝ[X] :=
  (X-C a)*uvP (chrLeft M a b hs a le_rfl) n

theorem chr_radau_div_monic (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) :
    (chrRadauDiv M a b hs n).Monic := (monic_X_sub_C a).mul (uv_P_monic _ _)

theorem chr_radau_div_degree (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) :
    (chrRadauDiv M a b hs n).natDegree=n+1 := by
  unfold chrRadauDiv
  rw [natDegree_mul (X_sub_C_ne_zero a) (uv_P_monic _ _).ne_zero,natDegree_X_sub_C,uv_P_degree]
  omega

theorem chr_radau_div_zero (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (x : ℝ)
    (hx : x∈chrRadauNodes M a b hs n) : (chrRadauDiv M a b hs n).eval x=0 := by
  rcases Finset.mem_insert.mp hx with rfl|hx
  · simp [chrRadauDiv]
  · simp [chrRadauDiv,(chr_root_mem _ _ _).mp hx]

def chrRadauCardinal (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (x : ℝ) : ℝ[X] :=
  Lagrange.basis (chrRadauNodes M a b hs n) id x

theorem chr_radau_cardinal_degree (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (x : ℝ)
    (hx : x∈chrRadauNodes M a b hs n) :
    (chrRadauCardinal M a b hs n x).natDegree=n := by
  rw [chrRadauCardinal,Lagrange.natDegree_basis (v:=id) (fun _ _ _ _ h=>h) hx,chr_radau_nodes_card]
  omega

theorem chr_radau_cardinal_values (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (x y : ℝ) (hx : x∈chrRadauNodes M a b hs n) (hy : y∈chrRadauNodes M a b hs n) :
    (chrRadauCardinal M a b hs n x).eval y=if x=y then 1 else 0 := by
  classical
  rcases eq_or_ne x y with rfl|h
  · rw [if_pos rfl]
    exact Lagrange.eval_basis_self (v:=id) (fun _ _ _ _ h=>h) hx
  · rw [if_neg h]
    exact Lagrange.eval_basis_of_ne (v:=id) h hy

def chrRadauWeight (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (x : ℝ) : ℝ :=
  uvInner M (chrRadauCardinal M a b hs n x) 1

def chrRadauQuad (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ x∈chrRadauNodes M a b hs n,chrRadauWeight M a b hs n x*p.eval x

theorem chr_radau_quad_add (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ)
    (p q : ℝ[X]) :
    chrRadauQuad M a b hs n (p+q)=chrRadauQuad M a b hs n p+chrRadauQuad M a b hs n q := by
  simp [chrRadauQuad,eval_add,mul_add,Finset.sum_add_distrib]

theorem chr_radau_exact_low (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (p : ℝ[X]) (hp : p.natDegree≤n) :
    chrRadauQuad M a b hs n p=uvInner M p 1 := by
  have hd : p.degree<(chrRadauNodes M a b hs n).card := by
    rw [chr_radau_nodes_card]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self n)
  have he := Lagrange.eq_interpolate (s:=chrRadauNodes M a b hs n) (v:=id) (by exact fun _ _ _ _ h=>h) hd
  rw [Lagrange.interpolate_apply] at he
  conv_rhs => rw [he,uv_inner_sum]
  unfold chrRadauQuad chrRadauWeight chrRadauCardinal
  apply Finset.sum_congr rfl
  intro x _
  rw [uv_inner_C,mul_comm]
  rfl

theorem chr_radau_exact (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (p : ℝ[X]) (hp : p.natDegree≤2*n) :
    chrRadauQuad M a b hs n p=uvInner M p 1 := by
  let d:=chrRadauDiv M a b hs n
  let r:=p %ₘ d
  let q:=p /ₘ d
  have he : p=r+d*q := (modByMonic_add_div p d).symm
  have hdM:=chr_radau_div_monic M a b hs n
  have hdd:=chr_radau_div_degree M a b hs n
  have hd1 : d≠1 := by
    intro h
    change d.natDegree=n+1 at hdd
    rw [h,natDegree_one] at hdd
    omega
  have hr : r.natDegree≤n := by
    have hh:=natDegree_modByMonic_lt p hdM hd1
    rw [hdd] at hh
    exact Nat.le_of_lt_succ hh
  have hq0 : chrRadauQuad M a b hs n (d*q)=0 := by
    unfold chrRadauQuad
    apply Finset.sum_eq_zero
    intro x hx
    rw [eval_mul,chr_radau_div_zero M a b hs n x hx,zero_mul,mul_zero]
  have hi0 : uvInner M (d*q) 1=0 := by
    by_cases hn:n=0
    · have hq : q=0 := by
        apply (divByMonic_eq_zero_iff hdM).mpr
        have hdeg := degree_le_of_natDegree_le hp
        rw [degree_eq_natDegree hdM.ne_zero,hdd,hn]
        simp [hn] at hdeg ⊢
        exact hdeg.trans_lt (by norm_num)
      rw [hq,mul_zero,uv_inner_zero]
    · have hq : q.natDegree<n := by
        unfold q
        rw [natDegree_divByMonic p hdM,hdd]
        omega
      rw [mul_comm d q,chr_inner_mul M q d 1,mul_one]
      change uvInner M ((X-C a)*uvP (chrLeft M a b hs a le_rfl) n) q=0
      rw [←chr_left_inner M a b hs a le_rfl]
      exact uv_P_orthogonal_low _ n q hq
  rw [he,chr_radau_quad_add,uv_inner_add,hq0,hi0,add_zero,add_zero,chr_radau_exact_low M a b hs n r hr]

theorem chr_radau_weight_energy (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (x : ℝ) (hx : x∈chrRadauNodes M a b hs n) :
    chrRadauWeight M a b hs n x=uvEnergy M (chrRadauCardinal M a b hs n x) := by
  classical
  let p:=chrRadauCardinal M a b hs n x
  have hdeg : (p^2).natDegree≤2*n := by
    rw [natDegree_pow,chr_radau_cardinal_degree M a b hs n x hx]
  have h := chr_radau_exact M a b hs n (p^2) hdeg
  have he : chrRadauQuad M a b hs n (p^2)=chrRadauWeight M a b hs n x := by
    unfold chrRadauQuad
    rw [Finset.sum_eq_single x]
    · rw [eval_pow,chr_radau_cardinal_values M a b hs n x x hx hx,if_pos rfl,one_pow,mul_one]
    · intro y hy hne
      rw [eval_pow,chr_radau_cardinal_values M a b hs n x y hx hy,if_neg hne.symm,zero_pow (by decide),mul_zero]
    · intro h; exact (h hx).elim
  rw [he] at h
  unfold uvEnergy uvInner at *
  simpa [pow_two] using h

theorem chr_radau_weight_pos (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b)
    (n : ℕ) (x : ℝ) (hx : x∈chrRadauNodes M a b hs n) :
    0<chrRadauWeight M a b hs n x := by
  rw [chr_radau_weight_energy M a b hs n x hx]
  apply uv_energy_pos
  intro h
  have hh:=chr_radau_cardinal_values M a b hs n x x hx hx
  rw [h,eval_zero,if_pos rfl] at hh
  norm_num at hh

theorem chr_radau_endpoint_cardinal (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) :
    chrRadauCardinal M a b hs n a=uvMinimizer M n a := by
  have ha : a∈chrRadauNodes M a b hs n := by simp [chrRadauNodes]
  have hc : (uvP M n).eval a≠0 := right_ne_zero_of_mul (chr_left_sign M a b hs n a le_rfl).ne'
  have hQ := chr_left_update M a b hs n a le_rfl
  rw [chr_Q_kernel M n a hc] at hQ
  have hk := uv_minimizer_properties M n a
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (chrRadauNodes M a b hs n)
  · intro x hx
    rw [chr_radau_cardinal_values M a b hs n a x ha hx]
    rcases eq_or_ne a x with rfl|hne
    · rw [if_pos rfl,hk.2.1]
    · rw [if_neg hne,uvMinimizer,eval_mul,eval_C]
      have hxR : x∈chrRoots (chrLeft M a b hs a le_rfl) n :=
        (Finset.mem_insert.mp hx).resolve_left hne.symm
      have hz := (chr_root_mem _ _ _).mp hxR
      rw [hQ,eval_mul,eval_C] at hz
      have hzK := (mul_eq_zero.mp hz).resolve_left (div_ne_zero (uv_H_pos M n).ne' hc)
      rw [hzK,mul_zero]
  · rw [chr_radau_nodes_card,chr_radau_cardinal_degree M a b hs n a ha]
    exact max_lt_iff.mpr ⟨by omega,hk.1.trans_lt (by omega)⟩

/-- Math Workspace anchor: h-03a7d7d1ba0cd511
任意实际测度，固定左端点 a，另取真实左权 ν 的 n 个内根。节点插值求积对任意次数≤2n 实多项式精确；全部权严格正，端点权恰1/K_n(a,a)，基数多项式恰归一化 Q_n 与归一化核。 -/
theorem chr_radau_endpoint_weight (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (n : ℕ) :
    chrRadauWeight M a b hs n a=1/(uvK M n a).eval a := by
  rw [chr_radau_weight_energy M a b hs n a (by simp [chrRadauNodes]),chr_radau_endpoint_cardinal,
    (uv_minimizer_properties M n a).2.2,uvMinimum,one_div]

theorem chr_inner_to_one (M : UvMeasure) (p q : ℝ[X]) : uvInner M p q=uvInner M (p*q) 1 := by
  simp [uvInner]

def chrUnit : UvMeasure where
  μ := (volume : Measure ℝ).restrict (Icc 0 1)
  finite := inferInstance
  bounded_support := ⟨0,1,(Measure.support_restrict_subset (μ:=(volume : Measure ℝ)) (s:=Icc 0 1)).trans
      (by rw [isClosed_Icc.closure_eq]; exact inter_subset_left)⟩
  infinite_support := by
    apply (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono
    have h:=Measure.interior_inter_support (μ:=(volume : Measure ℝ)) (s:=Icc 0 1)
    rwa [interior_Icc,Measure.support_eq_univ,inter_univ] at h

theorem chr_unit_support : chrUnit.μ.support⊆Icc 0 1 :=
  (Measure.support_restrict_subset (μ:=(volume : Measure ℝ)) (s:=Icc 0 1)).trans
      (by rw [isClosed_Icc.closure_eq]; exact inter_subset_left)

theorem chr_unit_inner (p q : ℝ[X]) : uvInner chrUnit p q=∫ x:ℝ in 0..1,p.eval x*q.eval x := by
  unfold uvInner
  change (∫ x,p.eval x*q.eval x ∂((volume : Measure ℝ).restrict (Icc 0 1)))=_
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Icc_eq_integral_Ioc]

theorem chr_unit_moment (k : ℕ) : uvInner chrUnit ((X:ℝ[X])^k) 1=1/((k:ℝ)+1) := by
  rw [chr_unit_inner]
  simp only [eval_pow,eval_X,eval_one,mul_one]
  rw [integral_pow]
  by_cases hk:k=0
  · simp [hk]
  · have h : k+1≠0 := Nat.succ_ne_zero _
    norm_num [h]

theorem chr_unit_mass : uvInner chrUnit 1 1=1 := by simpa using chr_unit_moment 0

theorem chr_unit_H0 : uvH chrUnit 0=1 := by simpa [uvH,uvEnergy,uv_P0] using chr_unit_mass

theorem chr_unit_P1 : uvP chrUnit 1=X-C (1/2) := by
  rw [chr_recurrence_zero,chrAlpha,uv_P0,mul_one,chr_unit_H0,div_one]
  have h := chr_unit_moment 1
  norm_num at h
  rw [h]

theorem chr_unit_linear_integral (c : ℝ) : uvInner chrUnit (X-C c) 1=1/2-c := by
  rw [uv_inner_sub,show (C c:ℝ[X])=C c*1 by simp,uv_inner_C,chr_unit_mass,mul_one]
  have h := chr_unit_moment 1
  norm_num at h
  rw [h]

theorem chr_unit_H1 : uvH chrUnit 1=1/12 := by
  rw [uvH,uvEnergy,chr_unit_P1,chr_inner_to_one,
    show (X-C (1/2))*(X-C (1/2):ℝ[X])=X^2-C 1*X+C (1/4)*1 by
      apply Polynomial.funext; intro x; simp; ring,
    uv_inner_add,uv_inner_sub,uv_inner_C,uv_inner_C,chr_unit_mass,chr_unit_moment]
  have h:=chr_unit_moment 1
  norm_num at h
  rw [h]; norm_num

theorem chr_unit_P2 : uvP chrUnit 2=X^2-X+C (1/6) := by
  symm
  let p : ℝ[X]:=X^2-X+C (1/6)
  have hp : p.Monic ∧ p.natDegree=2 := by
    have htop : p.coeff 2=1 := by simp [p,coeff_X_pow,coeff_X]
    have hle : p.natDegree≤2 := by
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp))) (by simp))
    have he:=le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; norm_num))
    exact ⟨by rw [Monic,←coeff_natDegree,he,htop],he⟩
  change p=uvP chrUnit 2
  apply uv_monic_unique _ _ _ hp.1 hp.2
  have hp0 : uvInner chrUnit p 1=0 := by
    dsimp [p]
    rw [uv_inner_add,uv_inner_sub,show (C (1/6):ℝ[X])=C (1/6)*1 by simp,uv_inner_C,chr_unit_mass,chr_unit_moment]
    have h:=chr_unit_moment 1; norm_num at h; rw [h]; norm_num
  have hpX : uvInner chrUnit p X=0 := by
    rw [chr_inner_to_one,show p*X=X^3-X^2+C (1/6)*X by dsimp [p]; ring,uv_inner_add,uv_inner_sub,uv_inner_C,chr_unit_moment,chr_unit_moment]
    have h:=chr_unit_moment 1; norm_num at h; rw [h]; norm_num
  intro q hq
  obtain ⟨u,hu⟩:=uv_span chrUnit 1 q (by omega)
  rw [hu,uv_inner_comm,uv_inner_sum,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    uv_inner_C,uv_inner_C,uv_P0,chr_unit_P1,uv_inner_sub,show (C (1/2):ℝ[X])=C (1/2)*1 by simp,uv_inner_C,
    uv_inner_comm chrUnit 1 p,uv_inner_comm chrUnit X p,hp0,hpX]
  ring

def chrUnitLeft : UvMeasure := chrLeft chrUnit 0 1 chr_unit_support 0 le_rfl

def chrUnitRight : UvMeasure := chrRight chrUnit 0 1 chr_unit_support 1 le_rfl

theorem chr_unit_ratio_left : chrRatio chrUnit 1 0= -1/3 := by
  rw [chrRatio,chr_unit_P2,chr_unit_P1]
  norm_num

theorem chr_unit_ratio_right : chrRatio chrUnit 1 1=1/3 := by
  rw [chrRatio,chr_unit_P2,chr_unit_P1]
  norm_num

theorem chr_unit_left_P1 : uvP chrUnitLeft 1=X-C (2/3) := by
  rw [chrUnitLeft,chr_left_update]
  apply mul_left_cancel₀ (X_sub_C_ne_zero (0:ℝ))
  rw [chr_Q_identity _ _ _ (by norm_num [chr_unit_P1]),chrNumerator,chr_unit_ratio_left,chr_unit_P2,chr_unit_P1]
  apply Polynomial.funext; intro x; simp; ring

theorem chr_unit_right_P1 : uvP chrUnitRight 1=X-C (1/3) := by
  rw [chrUnitRight,chr_right_update]
  apply mul_left_cancel₀ (X_sub_C_ne_zero (1:ℝ))
  rw [chr_Q_identity _ _ _ (by norm_num [chr_unit_P1]),chrNumerator,chr_unit_ratio_right,chr_unit_P2,chr_unit_P1]
  apply Polynomial.funext; intro x; simp; ring

theorem chr_unit_left_H1 : uvH chrUnitLeft 1=1/36 := by
  rw [chrUnitLeft,chr_left_norm,chr_unit_ratio_left,chr_unit_H1]; norm_num

theorem chr_unit_right_H1 : uvH chrUnitRight 1=1/36 := by
  rw [chrUnitRight,chr_right_norm,chr_unit_ratio_right,chr_unit_H1]; norm_num

/-- Math Workspace anchor: h-31ed73016375677b
[0,1] 真均匀概率测度，原 P₁=x−1/2、P₂=x²−x+1/6、h₁=1/12；c=0 的 r₁=−1/3，Q₁=x−2/3，新平方范数1/36；真实新正交积分0以及平方积分1/36均直接重算。 -/
theorem chr_unit_left_direct :
    uvInner chrUnitLeft (X-C (2/3)) 1=0 ∧ uvEnergy chrUnitLeft (X-C (2/3))=1/36 := by
  constructor
  · rw [chrUnitLeft,chr_left_inner,show (X-C 0)*(X-C (2/3):ℝ[X])=X^2-C (2/3)*X by simp; ring,
      uv_inner_sub,uv_inner_C,chr_unit_moment]
    have h:=chr_unit_moment 1; norm_num at h; rw [h]; norm_num
  · unfold uvEnergy
    rw [chrUnitLeft,chr_left_inner,chr_inner_to_one,
      show ((X-C 0)*(X-C (2/3)))*(X-C (2/3):ℝ[X])=X^3-C (4/3)*X^2+C (4/9)*X by apply Polynomial.funext; intro x; simp; ring,
      uv_inner_add,uv_inner_sub,uv_inner_C,uv_inner_C,chr_unit_moment,chr_unit_moment]
    have h:=chr_unit_moment 1; norm_num at h; rw [h]; norm_num

/-- Math Workspace anchor: h-88dced030d5c9ddc
同一真实均匀概率右改权(1−x)dμ：r₁=1/3，Q₁=x−1/3，新平方范数1/36，实际根1/3<旧根1/2。 -/
theorem chr_unit_right_root :
    (uvP chrUnitRight 1).eval (1/3)=0 ∧ (uvP chrUnit 1).eval (1/2)=0 ∧ (1/3:ℝ)<1/2 := by
  norm_num [chr_unit_right_P1,chr_unit_P1]

theorem chr_uniform_support : uvUniform.μ.support⊆Icc (-1) 1 := by
  exact ((Measure.smul_absolutelyContinuous (c:=(1/2:ℝ≥0∞))
      (μ:=(volume : Measure ℝ).restrict (Icc (-1) 1))).support_mono).trans
      ((Measure.support_restrict_subset (μ:=(volume : Measure ℝ)) (s:=Icc (-1) 1)).trans
      (by rw [isClosed_Icc.closure_eq]; exact inter_subset_left))

theorem chr_uniform_P3 : uvP uvUniform 3=X^3-C (3/5)*X := by
  apply Polynomial.funext; intro x
  rw [uv_uniform_P,eval_mul,eval_C,leg_P3_eval]
  norm_num [legL,Nat.factorial]; ring

def chrUniformLeft : UvMeasure := chrLeft uvUniform (-1) 1 chr_uniform_support (-1) le_rfl

theorem chr_uniform_ratio_two : chrRatio uvUniform 2 (-1)= -3/5 := by
  rw [chrRatio,chr_uniform_P3,uv_uniform_P2]; norm_num

theorem chr_uniform_left_P2 : uvP chrUniformLeft 2=X^2-C (2/5)*X-C (1/5) := by
  rw [chrUniformLeft,chr_left_update]
  apply mul_left_cancel₀ (X_sub_C_ne_zero (-1:ℝ))
  rw [chr_Q_identity _ _ _ (by norm_num [uv_uniform_P2]),chrNumerator,chr_uniform_ratio_two,chr_uniform_P3,uv_uniform_P2]
  apply Polynomial.funext; intro x; simp; ring

def chrSqrtThird : ℝ := 1/Real.sqrt 3

theorem chr_sqrt_third : 0<chrSqrtThird ∧ chrSqrtThird<1 ∧ chrSqrtThird^2=1/3 ∧ 1/3<chrSqrtThird := by
  have h0 : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
  have h1 : 1<Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have h3 : Real.sqrt 3<3 := by nlinarith [Real.sqrt_nonneg 3]
  unfold chrSqrtThird
  refine ⟨by positivity,(div_lt_one h0).mpr h1,?_,?_⟩
  · rw [div_pow,hs,one_pow]
  · apply (lt_div_iff₀ h0).mpr; linarith

theorem chr_uniform_old_nodes : chrRoots uvUniform 2={-chrSqrtThird,chrSqrtThird} := by
  have h:=chr_sqrt_third
  have hm : -chrSqrtThird∈chrRoots uvUniform 2 := by
    rw [chr_root_mem,uv_uniform_P2]
    simp [h.2.2.1]
  have hp : chrSqrtThird∈chrRoots uvUniform 2 := by
    rw [chr_root_mem,uv_uniform_P2]
    simp [h.2.2.1]
  symm; apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hm
    · rw [Finset.mem_singleton] at hx; rwa [hx]
  · have hne : -chrSqrtThird≠chrSqrtThird := by linarith [h.1]
    simp [chr_roots_card,Finset.card_insert_of_notMem,hne]

theorem chr_uniform_left_root_signs :
    (uvP chrUniformLeft 2).eval (-chrSqrtThird)=2/15+(2/5)*chrSqrtThird ∧
    (uvP chrUniformLeft 2).eval chrSqrtThird=2/15-(2/5)*chrSqrtThird ∧
    0<(uvP chrUniformLeft 2).eval (-chrSqrtThird) ∧ (uvP chrUniformLeft 2).eval chrSqrtThird<0 ∧
    (uvP chrUniformLeft 2).eval 1=2/5 := by
  have hh:=chr_sqrt_third
  rw [chr_uniform_left_P2]
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,neg_sq,hh.2.2.1,one_pow,mul_one]
  refine ⟨by ring,by ring,by linarith [hh.1],by linarith [hh.2.2.2],by norm_num⟩

/-- Math Workspace anchor: h-c400fe256ebd1e58
[-1,1] 真均匀概率测度改权(1+x)dμ，旧 P₂、P₃ 与 r₂=−3/5，Q₂=x²−(2/5)x−1/5。旧根±1/√3，Q₂在旧负根值正、旧正根值负，1处为2/5；两新根严格落在(−1/√3,1/√3)及(1/√3,1)，无其它根。 -/
theorem chr_uniform_left_two_gaps :
    ∃ x∈Ioo (-chrSqrtThird) chrSqrtThird,∃ y∈Ioo chrSqrtThird 1,
      (uvP chrUniformLeft 2).eval x=0 ∧ (uvP chrUniformLeft 2).eval y=0 ∧
      chrRoots chrUniformLeft 2={x,y} := by
  have h:=chr_uniform_left_root_signs
  obtain ⟨x,hx,hxz⟩:=chr_opposite_root (uvP chrUniformLeft 2) (-chrSqrtThird) chrSqrtThird
    (by linarith [chr_sqrt_third.1]) (mul_neg_of_pos_of_neg h.2.2.1 h.2.2.2.1)
  obtain ⟨y,hy,hyz⟩:=chr_opposite_root (uvP chrUniformLeft 2) chrSqrtThird 1 chr_sqrt_third.2.1
    (by rw [h.2.2.2.2]; exact mul_neg_of_neg_of_pos h.2.2.2.1 (by norm_num))
  refine ⟨x,hx,y,hy,hxz,hyz,?_⟩
  symm; apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (chr_root_mem _ _ _).mpr hxz
    · rw [Finset.mem_singleton] at hz; subst z; exact (chr_root_mem _ _ _).mpr hyz
  · have hne : x≠y := (hx.2.trans hy.1).ne
    simp [chr_roots_card,Finset.card_insert_of_notMem,hne]

theorem chr_unit_K_one_zero : (uvK chrUnit 1 0).eval 0=4 := by
  simp [uvK,Finset.sum_range_succ,uv_P0,chr_unit_P1,chr_unit_H0,chr_unit_H1]
  norm_num

theorem chr_unit_radau_nodes : chrRadauNodes chrUnit 0 1 chr_unit_support 1={0,2/3} := by
  change insert 0 (chrRoots chrUnitLeft 1)={0,2/3}
  ext x
  rw [Finset.mem_insert,chr_root_mem,chr_unit_left_P1]
  simp [sub_eq_zero]

theorem chr_unit_radau_weight_zero : chrRadauWeight chrUnit 0 1 chr_unit_support 1 0=1/4 := by
  rw [chr_radau_endpoint_weight,chr_unit_K_one_zero]

theorem chr_unit_radau_weight_inner : chrRadauWeight chrUnit 0 1 chr_unit_support 1 (2/3)=3/4 := by
  have h:=chr_radau_exact chrUnit 0 1 chr_unit_support 1 (1:ℝ[X]) (by simp)
  rw [chrRadauQuad,chr_unit_radau_nodes,Finset.sum_insert,Finset.sum_singleton,eval_one,eval_one,mul_one,mul_one,
    chr_unit_radau_weight_zero,chr_unit_mass] at h
  · linarith
  · norm_num

theorem chr_unit_radau_quad (p : ℝ[X]) :
    chrRadauQuad chrUnit 0 1 chr_unit_support 1 p=(1/4)*p.eval 0+(3/4)*p.eval (2/3) := by
  rw [chrRadauQuad,chr_unit_radau_nodes,Finset.sum_insert,Finset.sum_singleton,chr_unit_radau_weight_zero,
    chr_unit_radau_weight_inner]
  norm_num

/-- Math Workspace anchor: h-4ead849cbea2863d
[0,1] 真均匀概率固定0的 Radau 节点{0,2/3}，真实 K₁(0,0)=4；权重1/4、3/4；x,x² 求积=真实积分1/2、1/3；x³ 求积2/9而积分1/4，严格不精确。 -/
theorem chr_unit_radau_moments :
    chrRadauQuad chrUnit 0 1 chr_unit_support 1 X=1/2 ∧ uvInner chrUnit X 1=1/2 ∧
    chrRadauQuad chrUnit 0 1 chr_unit_support 1 (X^2)=1/3 ∧ uvInner chrUnit (X^2) 1=1/3 ∧
    chrRadauQuad chrUnit 0 1 chr_unit_support 1 (X^3)=2/9 ∧ uvInner chrUnit (X^3) 1=1/4 ∧
    chrRadauQuad chrUnit 0 1 chr_unit_support 1 (X^3)≠uvInner chrUnit (X^3) 1 := by
  have h1:=chr_unit_moment 1
  have h2:=chr_unit_moment 2
  have h3:=chr_unit_moment 3
  norm_num at h1 h2 h3
  norm_num [chr_unit_radau_quad,h1,h2,h3]

def chrMean (M : UvMeasure) : ℝ := uvInner M X 1

def chrVariance (M : UvMeasure) : ℝ := uvEnergy M (X-C (chrMean M))

theorem chr_normalized_mass (M : UvMeasure) (hm : M.μ Set.univ=1) : uvInner M 1 1=1 := by
  have h:=uv_H_zero_mass M
  rw [hm] at h
  simpa [uvH,uvEnergy,uv_P0] using h

theorem chr_variance_pos (M : UvMeasure) : 0<chrVariance M :=
  uv_energy_pos M _ (X_sub_C_ne_zero _)

theorem chr_mean_P1 (M : UvMeasure) (hm : M.μ Set.univ=1) :
    uvP M 1=X-C (chrMean M) := by
  have h:=uv_H_zero_mass M
  rw [hm] at h
  rw [chr_recurrence_zero,chrAlpha,uv_P0,mul_one,show uvH M 0=1 by simpa using h,div_one,chrMean]

theorem chr_second_moment (M : UvMeasure) (hm : M.μ Set.univ=1) :
    uvInner M (X^2) 1=chrVariance M+(chrMean M)^2 := by
  unfold chrVariance uvEnergy
  rw [chr_inner_to_one M (X-C (chrMean M)) (X-C (chrMean M)),show (X-C (chrMean M))*(X-C (chrMean M):ℝ[X])=
    X^2-C (2*chrMean M)*X+C ((chrMean M)^2)*1 by
      apply Polynomial.funext; intro x; simp; ring,
      uv_inner_add,uv_inner_sub,uv_inner_C,uv_inner_C,chr_normalized_mass M hm,mul_one]
  change uvInner M (X^2) 1=uvInner M (X^2) 1-(2*chrMean M)*chrMean M+(chrMean M)^2+(chrMean M)^2
  ring

theorem chr_left_mass_formula (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (hm : M.μ Set.univ=1)
    (c : ℝ) (hc : c≤a) :
    uvH (chrLeft M a b hs c hc) 0=chrMean M-c := by
  unfold uvH uvEnergy
  rw [uv_P0,chr_left_inner M a b hs c hc,mul_one,uv_inner_sub,show (C c:ℝ[X])=C c*1 by simp,
    uv_inner_C,chr_normalized_mass M hm,mul_one,chrMean]

theorem chr_left_first_moment (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (hm : M.μ Set.univ=1)
    (c : ℝ) (hc : c≤a) :
    chrMean (chrLeft M a b hs c hc)=chrVariance M+(chrMean M)^2-c*chrMean M := by
  rw [chrMean,chr_left_inner M a b hs c hc,sub_mul,←pow_two,uv_inner_sub,chr_second_moment M hm,uv_inner_C]
  rfl

/-- Math Workspace anchor: h-6cadc89c8c465a43
任意实际归一化 μ（真实总质量1）均值 m、方差 σ²>0，左改权总质量 m−c>0、一阶矩 σ²+m²−cm，新首一一次根精确 m+σ²/(m−c)，严格大于 m 且 c→−∞ 趋于 m；相对线性因子趋一，整体乘正常数不改变首一正交多项式。 -/
theorem chr_left_new_mean (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (hm : M.μ Set.univ=1)
    (c : ℝ) (hc : c≤a) :
    0<chrMean M-c ∧
    uvP (chrLeft M a b hs c hc) 1=X-C (chrMean M+chrVariance M/(chrMean M-c)) ∧
    chrMean M<chrMean M+chrVariance M/(chrMean M-c) := by
  have hpos := uv_H_pos (chrLeft M a b hs c hc) 0
  rw [chr_left_mass_formula M a b hs hm c hc] at hpos
  refine ⟨hpos,?_,lt_add_of_pos_right _ (div_pos (chr_variance_pos M) hpos)⟩
  rw [chr_recurrence_zero,chrAlpha,uv_P0,mul_one,chr_left_mass_formula M a b hs hm c hc,
    show uvInner (chrLeft M a b hs c hc) X 1=chrMean (chrLeft M a b hs c hc) from rfl,
    chr_left_first_moment M a b hs hm c hc]
  congr 2
  field_simp [hpos.ne']
  ring

theorem chr_left_mean_root (M : UvMeasure) (a b : ℝ) (hs : M.μ.support ⊆ Icc a b) (hm : M.μ Set.univ=1)
    (c : ℝ) (hc : c≤a) :
    (uvP (chrLeft M a b hs c hc) 1).eval (chrMean M+chrVariance M/(chrMean M-c))=0 := by
  rw [(chr_left_new_mean M a b hs hm c hc).2.1]
  simp

theorem chr_left_mean_limit (M : UvMeasure) :
    Tendsto (fun c:ℝ=>chrMean M+chrVariance M/(chrMean M-c)) atBot (𝓝 (chrMean M)) := by
  have hd : Tendsto (fun c:ℝ=>chrMean M-c) atBot atTop := by
    apply tendsto_atTop.2; intro y
    filter_upwards [eventually_le_atBot (chrMean M-y)] with c hc
    linarith
  have h := tendsto_const_nhds (x:=chrMean M) |>.add (tendsto_const_nhds (x:=chrVariance M) |>.div_atTop hd)
  simpa [zero_add] using h

theorem chr_relative_weight_limit (x : ℝ) :
    Tendsto (fun c:ℝ=>(x-c)/(-c)) atBot (𝓝 1) := by
  have hd : Tendsto (fun c:ℝ=> -c) atBot atTop := tendsto_neg_atBot_atTop
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.add (tendsto_const_nhds (x:=x) |>.div_atTop hd)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with c hc
  change 1+x/(-c)=(x-c)/(-c)
  field_simp [hc.ne]
  ring

theorem chr_signed_weight_not_positive_definite :
    (∃ p : ℝ[X], p≠0 ∧ uvInner uvUniform (X*p) p=0) := by
  refine ⟨1,one_ne_zero,?_⟩
  simpa using uv_uniform_inner_X_one

def chrScale (M : UvMeasure) (k : ℝ) (hk : 0<k) : UvMeasure :=
  chrWeight M (C k) (C_ne_zero.mpr hk.ne') (fun x _=>by simpa using hk.le)

theorem chr_scale_inner (M : UvMeasure) (k : ℝ) (hk : 0<k) (p q : ℝ[X]) :
    uvInner (chrScale M k hk) p q=k*uvInner M p q := by
  rw [chrScale,chr_weight_inner,uv_inner_C]

theorem chr_scale_P (M : UvMeasure) (k : ℝ) (hk : 0<k) (n : ℕ) :
    uvP (chrScale M k hk) n=uvP M n := by
  symm; apply uv_monic_unique _ _ _ (uv_P_monic M n) (uv_P_degree M n)
  intro q hq
  rw [chr_scale_inner M k hk,uv_P_orthogonal_low M n q hq,mul_zero]

theorem chr_radau_endpoint_cardinal_quotient (M : UvMeasure) (a b : ℝ)
    (hs : M.μ.support ⊆ Icc a b) (n : ℕ) :
    chrRadauCardinal M a b hs n a=C (((uvP (chrLeft M a b hs a le_rfl) n).eval a)⁻¹)*uvP (chrLeft M a b hs a le_rfl) n := by
  have hc : (uvP M n).eval a≠0 := right_ne_zero_of_mul (chr_left_sign M a b hs n a le_rfl).ne'
  rw [chr_radau_endpoint_cardinal,chr_left_update M a b hs n a le_rfl,chr_Q_kernel M n a hc,uvMinimizer,uvMinimum]
  apply Polynomial.funext; intro x
  simp only [eval_mul,eval_C]
  have hH := (uv_H_pos M n).ne'
  have hK := (uv_K_diag_pos M n a).ne'
  field_simp [hH,hK,hc]

end
end MathLibrary.ApproximationTheory
