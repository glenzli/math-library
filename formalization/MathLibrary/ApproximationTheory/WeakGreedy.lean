import MathLibrary.ApproximationTheory.KolmogorovWidths
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory
open Set Filter Metric Module InnerProductSpace
open scoped BigOperators Topology InnerProductSpace Pointwise Matrix
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def wgSpace (f : ℕ→H) (n : ℕ) : Submodule ℝ H := Submodule.span ℝ (Set.range (fun i : Fin n => f i.val))

instance wgSpaceFinite (f : ℕ→H) (n : ℕ) : FiniteDimensional ℝ (wgSpace f n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem wg_space_zero (f : ℕ→H) : wgSpace f 0=⊥ := by simp [wgSpace,Set.range_eq_empty]

theorem wg_mem_space (f : ℕ→H) {i n : ℕ} (hi : i<n) : f i∈wgSpace f n :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem wg_space_mono (f : ℕ→H) : Monotone (wgSpace f) := by
  intro n m h
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,i.isLt.trans_le h⟩,rfl⟩

theorem wg_space_succ (f : ℕ→H) (n : ℕ) : wgSpace f (n+1)=wgSpace f n ⊔ ℝ ∙ f n := by
  unfold wgSpace
  have h : Set.range (fun i : Fin (n+1)=>f i.val)=Set.range (fun i : Fin n=>f i.val)∪{f n} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      by_cases hi:i.val<n
      · exact Or.inl ⟨⟨i.val,hi⟩,rfl⟩
      · have he:i.val=n := by omega
        exact Or.inr (by change f i.val ∈ {f n}; rw [he]; exact Set.mem_singleton _)
    · rintro (⟨i,rfl⟩|hx)
      · exact ⟨⟨i.val,i.isLt.trans (Nat.lt_succ_self _)⟩,rfl⟩
      · exact ⟨⟨n,Nat.lt_succ_self _⟩,(Set.mem_singleton_iff.mp hx).symm⟩
  rw [h,Submodule.span_union]

theorem wg_space_dim_le (f : ℕ→H) (n : ℕ) : Module.finrank ℝ (wgSpace f n)≤n := by
  classical
  haveI := Fintype.ofFinite (Set.range (fun i : Fin n => f i.val))
  exact (finrank_span_le_card _).trans (by rw [Set.toFinset_card]; exact (Fintype.card_range_le _).trans_eq (Fintype.card_fin n))

def wgSigma (K : Set H) (f : ℕ→H) (n : ℕ) : ℝ := kwError (wgSpace f n) K

def wgRun (K : Set H) (γ : ℝ) (f : ℕ→H) : Prop :=
  ∀ n,f n∈K ∧ γ*wgSigma K f n≤‖f n-(wgSpace f n).starProjection (f n)‖

theorem wg_sigma_nonneg (K : Set H) (hne : K.Nonempty) (hb : kwBounded K) (f : ℕ→H) (n : ℕ) :
    0≤wgSigma K f n := kw_error_nonneg _ _ hne hb

theorem wg_sigma_ge_width (K : Set H) (hne : K.Nonempty) (hb : kwBounded K) (f : ℕ→H) (n : ℕ) :
    kwWidth n K≤wgSigma K f n :=
  kw_width_le n _ hne hb ⟨wgSpace f n,inferInstance,wg_space_dim_le f n⟩

theorem wg_sigma_antitone (K : Set H) (hne : K.Nonempty) (hb : kwBounded K) (f : ℕ→H) : Antitone (wgSigma K f) := by
  intro n m h
  apply kw_error_le _ _ hne
  intro x hx
  exact (Metric.infDist_le_infDist_of_subset (wg_space_mono f h) (show ((wgSpace f n):Set H).Nonempty from ⟨0,(wgSpace f n).zero_mem⟩)).trans (kw_error_ge _ _ hb hx)

theorem wg_sigma_zero_iff (K : Set H) (hne : K.Nonempty) (hb : kwBounded K) (f : ℕ→H) (n : ℕ) :
    wgSigma K f n=0 ↔ K⊆wgSpace f n := by
  constructor
  · intro h x hx
    have hh:=kw_error_ge (wgSpace f n) K hb hx
    rw [kw_distance_projection] at hh
    change _≤wgSigma K f n at hh
    rw [h] at hh
    have he : x=(wgSpace f n).starProjection x := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
    rw [he]
    exact (wgSpace f n).starProjection_apply_mem _
  · intro h
    exact le_antisymm (kw_error_le _ _ hne 0 (fun x hx=>(Metric.infDist_zero_of_mem (h hx)).le)) (wg_sigma_nonneg K hne hb f n)

theorem wg_sigma_stays_zero (K : Set H) (hne : K.Nonempty) (hb : kwBounded K) (f : ℕ→H)
    (n m : ℕ) (hnm : n≤m) (hzero : wgSigma K f n=0) : wgSigma K f m=0 := by
  exact le_antisymm ((wg_sigma_antitone K hne hb f hnm).trans_eq hzero) (wg_sigma_nonneg K hne hb f m)

theorem wg_maximum_exists (K : Set H) (hK : IsCompact K) (hne : K.Nonempty) (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    ∃ x∈K,kwError V K=‖x-V.starProjection x‖ := by
  have hc : Continuous (fun x : H=>‖x-V.starProjection x‖) := by fun_prop
  obtain ⟨x,hx,hmax⟩:=hK.exists_isMaxOn hne hc.continuousOn
  refine ⟨x,hx,le_antisymm (kw_error_le _ _ hne _ (fun y hy=>by rw [kw_distance_projection]; exact hmax hy)) ?_⟩
  rw [←kw_distance_projection]
  exact kw_error_ge _ _ (kw_compact_bounded K hK) hx

def wgChoose (K : Set H) (hK : IsCompact K) (hne : K.Nonempty)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] : H :=
  (wg_maximum_exists K hK hne V).choose

theorem wg_choose_spec (K : Set H) (hK : IsCompact K) (hne : K.Nonempty)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    wgChoose K hK hne V∈K ∧ kwError V K=‖wgChoose K hK hne V-V.starProjection (wgChoose K hK hne V)‖ :=
  (wg_maximum_exists K hK hne V).choose_spec

def wgBuild (K : Set H) (hK : IsCompact K) (hne : K.Nonempty) :
    ℕ→{V : Submodule ℝ H // FiniteDimensional ℝ V}
  | 0=>⟨⊥,inferInstance⟩
  | n+1 => by
    let V:=wgBuild K hK hne n
    letI:=V.property
    exact ⟨V.val ⊔ ℝ ∙ wgChoose K hK hne V.val,inferInstance⟩

def wgExact (K : Set H) (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) : H :=
  let V:=wgBuild K hK hne n
  letI:=V.property
  wgChoose K hK hne V.val

theorem wg_build_space (K : Set H) (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    (wgBuild K hK hne n).val=wgSpace (wgExact K hK hne) n := by
  induction n with
  | zero=>rw [wg_space_zero]; rfl
  | succ n ih=>rw [wg_space_succ]; change (wgBuild K hK hne n).val ⊔ ℝ ∙ wgExact K hK hne n=_; rw [ih]

/-- Math Workspace anchor: h-b3d753157e5ff5a6
真实实 Hilbert 空间中非空紧集 K 的逐次弱贪心空间 V_n=span{f_0,…,f_{n−1}} 和最坏正交距离 σ_n；γ∈(0,1] 任意运行存在，γ=1 的真实最大残差在紧集上取得。σ_n≥d_n，不增；正残差时空间恰增一维，零残差等价整个集合已包含且之后一直零。 -/
theorem wg_exact_run (K : Set H) (hK : IsCompact K) (hne : K.Nonempty) :
    wgRun K 1 (wgExact K hK hne) := by
  intro n
  let V:=wgBuild K hK hne n
  letI:=V.property
  have hh:=wg_choose_spec K hK hne V.val
  change wgExact K hK hne n∈K ∧ kwError V.val K=‖wgExact K hK hne n-V.val.starProjection (wgExact K hK hne n)‖ at hh
  obtain ⟨hx,he⟩:=hh
  refine ⟨hx,?_⟩
  rw [one_mul,←kw_distance_projection]
  change kwError (wgSpace (wgExact K hK hne) n) K≤_
  rw [←wg_build_space K hK hne n,kw_distance_projection]
  exact he.le

theorem wg_weak_exists (K : Set H) (hK : IsCompact K) (hne : K.Nonempty) (γ : ℝ) (hγ : γ≤1) :
    ∃ f, wgRun K γ f := by
  refine ⟨wgExact K hK hne,fun n=>?_⟩
  have hh:=wg_exact_run K hK hne n
  exact ⟨hh.1,(mul_le_mul_of_nonneg_right hγ (wg_sigma_nonneg K hne (kw_compact_bounded _ hK) _ _)).trans hh.2⟩

theorem wg_residual_nonzero (K : Set H) (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun K γ f)
    (n : ℕ) (hs : 0<wgSigma K f n) : f n-(wgSpace f n).starProjection (f n)≠0 := by
  exact norm_pos_iff.mp ((mul_pos hγ hs).trans_le (hr n).2)

theorem wg_new_direction (K : Set H) (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun K γ f)
    (n : ℕ) (hs : 0<wgSigma K f n) : f n∉wgSpace f n := by
  intro hx
  apply wg_residual_nonzero K γ hγ f hr n hs
  rw [(wgSpace f n).starProjection_eq_self_iff.mpr hx,sub_self]

theorem wg_dim_step (K : Set H) (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun K γ f)
    (n : ℕ) (hs : 0<wgSigma K f n) : Module.finrank ℝ (wgSpace f (n+1))=Module.finrank ℝ (wgSpace f n)+1 := by
  have hx:=wg_new_direction K γ hγ f hr n hs
  have hne : f n≠0 := by intro h; exact hx (h ▸ (wgSpace f n).zero_mem)
  have hd : Disjoint (wgSpace f n) (ℝ ∙ f n) := by
    rw [disjoint_iff_inf_le]
    intro x hx'
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hx'.2
    by_cases h:a=0
    · simp [←ha,h]
    · exact (hx (((wgSpace f n).smul_mem_iff h).mp (ha ▸ hx'.1))).elim
  rw [wg_space_succ]
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq (wgSpace f n) (ℝ ∙ f n)
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hne] at hh
  exact hh

theorem wg_dim_before_stop (K : Set H) (γ : ℝ)
    (hγ : 0<γ) (f : ℕ→H) (hr : wgRun K γ f) (n : ℕ) (h : ∀ i<n,0<wgSigma K f i) :
    Module.finrank ℝ (wgSpace f n)=n := by
  induction n with
  | zero=>rw [wg_space_zero,finrank_bot]
  | succ n ih=> rw [wg_dim_step K γ hγ f hr n (h n (Nat.lt_succ_self _)),ih (fun i hi=>h i (hi.trans (Nat.lt_succ_self _)))]

theorem wg_space_subset_total (K : Set H) (γ : ℝ) (f : ℕ→H) (hr : wgRun K γ f) (n : ℕ) :
    wgSpace f n≤Submodule.span ℝ K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span (hr i.val).1

/-- Math Workspace anchor: h-28b116d7e9e6ac38
非空紧集 K 的真实线性张成空间有限维秩 r 时，任何 γ>0 的实际弱贪心运行 r 步达零误差，且 n<r 时严格正；r=0 初始即零。 -/
theorem wg_finite_stop (K : Set H) (hne : K.Nonempty) (hb : kwBounded K) [FiniteDimensional ℝ (Submodule.span ℝ K)]
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun K γ f) (r : ℕ) (hDim : Module.finrank ℝ (Submodule.span ℝ K)=r) :
    wgSigma K f r=0 ∧ ∀ n<r,0<wgSigma K f n := by
  refine ⟨?_,?_⟩
  · by_contra! h
    have hp : 0<wgSigma K f r := lt_of_le_of_ne (wg_sigma_nonneg K hne hb f r) (Ne.symm h)
    have hd:=wg_dim_before_stop K γ hγ f hr (r+1) (fun i hi=>hp.trans_le (wg_sigma_antitone K hne hb f (by omega)))
    have hh:=Submodule.finrank_mono (wg_space_subset_total K γ f hr (r+1))
    rw [hd,hDim] at hh
    omega
  · intro n hn
    refine lt_of_le_of_ne (wg_sigma_nonneg K hne hb f n) (fun h=>?_ )
    have hsub : Submodule.span ℝ K≤wgSpace f n := Submodule.span_le.mpr ((wg_sigma_zero_iff K hne hb f n).mp h.symm)
    have hh:=(Submodule.finrank_mono hsub).trans (wg_space_dim_le f n)
    omega

def wgResidual (f : ℕ→H) (n : ℕ) : H := f n-(wgSpace f n).starProjection (f n)

def wgQ (f : ℕ→H) (n : ℕ) : H := ‖wgResidual f n‖⁻¹ • wgResidual f n

theorem wg_q_orthogonal (f : ℕ→H) (n : ℕ) : wgQ f n∈(wgSpace f n)ᗮ :=
  (wgSpace f n)ᗮ.smul_mem _ ((wgSpace f n).sub_starProjection_mem_orthogonal (f n))

theorem wg_q_in_next (f : ℕ→H) (n : ℕ) : wgQ f n∈wgSpace f (n+1) := by
  apply Submodule.smul_mem
  apply Submodule.sub_mem
  · exact wg_mem_space f (Nat.lt_succ_self _)
  · exact wg_space_mono f n.le_succ ((wgSpace f n).starProjection_apply_mem _)

theorem wg_q_norm (f : ℕ→H) (n : ℕ) (hn : wgResidual f n≠0) : ‖wgQ f n‖=1 := by
  rw [wgQ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem wg_q_inner_zero (f : ℕ→H) {i j : ℕ} (hij : i<j) : ⟪wgQ f i,wgQ f j⟫_ℝ=0 :=
  (Submodule.mem_orthogonal _ _).mp (wg_q_orthogonal f j) _ (wg_space_mono f hij (wg_q_in_next f i))

theorem wg_f_q_later (f : ℕ→H) {i j : ℕ} (hij : i<j) : ⟪wgQ f j,f i⟫_ℝ=0 :=
  (Submodule.mem_orthogonal' _ _).mp (wg_q_orthogonal f j) _ (wg_mem_space f hij)

theorem wg_q_diagonal (f : ℕ→H) (n : ℕ) (hn : wgResidual f n≠0) : ⟪wgQ f n,f n⟫_ℝ=‖wgResidual f n‖ := by
  have hh:⟪wgQ f n,(wgSpace f n).starProjection (f n)⟫_ℝ=0 :=
    (Submodule.mem_orthogonal' _ _).mp (wg_q_orthogonal f n) _ ((wgSpace f n).starProjection_apply_mem _)
  have he: f n=wgResidual f n+(wgSpace f n).starProjection (f n) := by unfold wgResidual; abel
  calc
    _=⟪wgQ f n,wgResidual f n⟫_ℝ := by unfold wgResidual; rw [inner_sub_right,hh,sub_zero]
    _=_ := by
      rw [wgQ,real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hn]

def wgBlockQ (f : ℕ→H) (N K : ℕ) (i : Fin K) : H := wgQ f (N+i.val)

theorem wg_block_orthonormal (f : ℕ→H) (N K : ℕ) (h : ∀ i : Fin K,wgResidual f (N+i.val)≠0) :
    Orthonormal ℝ (wgBlockQ f N K) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hEq:i=j
  · subst j; rw [if_pos rfl,real_inner_self_eq_norm_sq,wgBlockQ,wg_q_norm f _ (h i)]; norm_num
  · rw [if_neg hEq]
    rcases lt_or_gt_of_ne hEq with hh|hh
    · exact wg_q_inner_zero f (Nat.add_lt_add_left hh N)
    · rw [real_inner_comm]; exact wg_q_inner_zero f (Nat.add_lt_add_left hh N)

def wgCoord {K : ℕ} (q : Fin K→H) : H→ₗ[ℝ] kwEuclid K :=
  (WithLp.linearEquiv 2 ℝ (Fin K→ℝ)).symm.toLinearMap.comp (LinearMap.pi (fun i=>(innerSL ℝ (q i)).toLinearMap))

theorem wg_coord_apply {K : ℕ} (q : Fin K→H) (x : H) (i : Fin K) :
    (wgCoord q x).ofLp i=⟪q i,x⟫_ℝ := rfl

theorem wg_coord_contraction {K : ℕ} (q : Fin K→H) (hq : Orthonormal ℝ q) (x : H) :
    ‖wgCoord q x‖≤‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [wg_coord_apply]
  simpa [Real.norm_eq_abs,sq_abs] using hq.sum_inner_products_le (x:=x) (s:=Finset.univ)

theorem wg_block_coord_vanish (f : ℕ→H) (N K : ℕ) (x : H) (hx : x∈wgSpace f N) :
    wgCoord (wgBlockQ f N K) x=0 := by
  apply WithLp.ofLp_injective
  funext i
  rw [wg_coord_apply]
  exact (Submodule.mem_orthogonal' _ _).mp (wg_q_orthogonal f (N+i.val)) _ (wg_space_mono f (by omega) hx)

def wgRows (f : ℕ→H) (N K : ℕ) (i : Fin K) : kwEuclid K :=
  wgCoord (wgBlockQ f N K) (f (N+i.val))

theorem wg_rows_norm (Kset : Set H) (hb : kwBounded Kset)
    (γ : ℝ) (f : ℕ→H) (hr : wgRun Kset γ f) (N K : ℕ)
    (hq : Orthonormal ℝ (wgBlockQ f N K)) (i : Fin K) : ‖wgRows f N K i‖≤wgSigma Kset f N := by
  let x:=f (N+i.val)
  have hvan:=wg_block_coord_vanish f N K ((wgSpace f N).starProjection x) ((wgSpace f N).starProjection_apply_mem _)
  have hh:=wg_coord_contraction (wgBlockQ f N K) hq (x-(wgSpace f N).starProjection x)
  rw [map_sub,hvan,sub_zero] at hh
  have he:=kw_error_ge (wgSpace f N) Kset hb (hr (N+i.val)).1
  rw [kw_distance_projection] at he
  exact hh.trans he

def wgMatrix (f : ℕ→H) (N K : ℕ) : Matrix (Fin K) (Fin K) ℝ := fun i j => (wgRows f N K i).ofLp j

theorem wg_matrix_lower (f : ℕ→H) (N K : ℕ) : (wgMatrix f N K).BlockTriangular OrderDual.toDual := by
  intro i j hij
  exact wg_f_q_later f (Nat.add_lt_add_left hij N)

theorem wg_matrix_det (f : ℕ→H) (N K : ℕ) (h : ∀ i : Fin K,wgResidual f (N+i.val)≠0) :
    (wgMatrix f N K).det=∏ i : Fin K,‖wgResidual f (N+i.val)‖ := by
  rw [Matrix.det_of_lowerTriangular _ (wg_matrix_lower f N K)]
  apply Finset.prod_congr rfl
  intro i _
  exact wg_q_diagonal f _ (h i)

theorem wg_det_lower_bound (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f) (N K : ℕ)
    (h : ∀ i : Fin K,wgResidual f (N+i.val)≠0) :
    γ^(2*K)*(∏ i : Fin K,(wgSigma Kset f (N+i.val))^2)≤(wgMatrix f N K).det^2 := by
  rw [wg_matrix_det f N K h]
  have he : ∏ i : Fin K, (γ^2*(wgSigma Kset f (N+i.val))^2) ≤ ∏ i : Fin K,‖wgResidual f (N+i.val)‖^2 := by
    apply Finset.prod_le_prod
    · intro i _; positivity
    · intro i _
      rw [←mul_pow]
      exact (sq_le_sq₀ (mul_nonneg hγ.le (wg_sigma_nonneg _ hne hb _ _)) (norm_nonneg _)).mpr (hr (N+i.val)).2
  simpa [Finset.prod_mul_distrib,←pow_mul,Finset.prod_pow] using he

def wgBasisMat {K : ℕ} (b : OrthonormalBasis (Fin K) ℝ (kwEuclid K)) (x : Fin K→kwEuclid K) :
    Matrix (Fin K) (Fin K) ℝ := fun i j=>⟪b j,x i⟫_ℝ

theorem wg_basis_mat_det {K : ℕ} (b : OrthonormalBasis (Fin K) ℝ (kwEuclid K)) (x : Fin K→kwEuclid K) :
    (wgBasisMat b x).det=b.toBasis.det x := by
  rw [Basis.det_apply,←Matrix.det_transpose]
  congr 1
  ext i j
  exact (b.repr_apply_apply _ _).symm

theorem wg_ortho_det_abs {K : ℕ} (b c : OrthonormalBasis (Fin K) ℝ (kwEuclid K)) (x : Fin K→kwEuclid K) :
    |(wgBasisMat b x).det|=|(wgBasisMat c x).det| := by
  rw [wg_basis_mat_det,wg_basis_mat_det]
  have he:=congrArg (fun (F : (kwEuclid K) [⋀^Fin K]→ₗ[ℝ] ℝ)=>F x) (b.toBasis.det.eq_smul_basis_det c.toBasis)
  change b.toBasis.det x=b.toBasis.det c • c.toBasis.det x at he
  rw [he,smul_eq_mul,abs_mul]
  have hd:=b.det_to_matrix_orthonormalBasis c
  rw [Real.norm_eq_abs] at hd
  rw [hd,one_mul]

theorem wg_hadamard_rows {K : ℕ} (b : OrthonormalBasis (Fin K) ℝ (kwEuclid K)) (x : Fin K→kwEuclid K) :
    |(wgBasisMat b x).det|≤∏ i,‖x i‖ := by
  let h : Module.finrank ℝ (kwEuclid K)=Fintype.card (Fin K) := by simp [kwEuclid]
  let c:=gramSchmidtOrthonormalBasis h x
  rw [wg_ortho_det_abs b c, wg_basis_mat_det]
  change |(gramSchmidtOrthonormalBasis h x).toBasis.det x|≤_
  rw [gramSchmidtOrthonormalBasis_det,Finset.abs_prod]
  apply Finset.prod_le_prod
  · intro i _; exact abs_nonneg _
  · intro i _
    have hh:=abs_real_inner_le_norm (c i) (x i)
    rwa [c.orthonormal.norm_eq_one i,one_mul] at hh

theorem wg_euclidean_basis_matrix {K : ℕ} (x : Fin K→kwEuclid K) :
    wgBasisMat (EuclideanSpace.basisFun (Fin K) ℝ) x=fun i j=>(x i).ofLp j := by
  ext i j
  change ⟪EuclideanSpace.basisFun (Fin K) ℝ j,x i⟫_ℝ=_
  rw [EuclideanSpace.basisFun_apply]
  change ⟪kwAxis j,x i⟫_ℝ=_
  rw [real_inner_comm,kw_inner_axis]

theorem wg_hadamard_columns {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    A.det^2≤∏ j : Fin K,∑ i : Fin K,(A i j)^2 := by
  let x (j : Fin K) : kwEuclid K := WithLp.toLp 2 (fun i=>A i j)
  have he : wgBasisMat (EuclideanSpace.basisFun (Fin K) ℝ) x=A.transpose := by
    rw [wg_euclidean_basis_matrix]
    rfl
  have hh:=wg_hadamard_rows (EuclideanSpace.basisFun (Fin K) ℝ) x
  rw [he,Matrix.det_transpose] at hh
  have hp:0≤∏ i,‖x i‖ := Finset.prod_nonneg (fun i _=>norm_nonneg _)
  have hh2:|A.det|^2≤(∏ i,‖x i‖)^2 := (sq_le_sq₀ (abs_nonneg _) hp).mpr hh
  rw [sq_abs,←Finset.prod_pow] at hh2
  simpa only [EuclideanSpace.real_norm_sq_eq,WithLp.ofLp_toLp,x] using hh2

theorem wg_orthobasis_adapted {K m : ℕ} (V : Submodule ℝ (kwEuclid K)) (hd : Module.finrank ℝ V≤m) (hm : m≤K) :
    ∃ b : OrthonormalBasis (Fin K) ℝ (kwEuclid K), ∀ j : Fin K,m≤j.val → ∀ v∈V,⟪b j,v⟫_ℝ=0 := by
  let d:=Module.finrank ℝ V
  let e:=stdOrthonormalBasis ℝ V
  let v (i : Fin K) : kwEuclid K := if hi:i.val<d then (e ⟨i.val,hi⟩).val else 0
  let S : Set (Fin K):={i|i.val<d}
  have horth : Orthonormal ℝ (S.restrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val.val<d:=i.property
    have hj : j.val.val<d:=j.property
    change ⟪v i.val,v j.val⟫_ℝ=_
    simp only [v,dif_pos hi,dif_pos hj]
    change ⟪e ⟨i.val.val,hi⟩,e ⟨j.val.val,hj⟩⟫_ℝ=_
    rw [orthonormal_iff_ite.mp e.orthonormal]
    by_cases he:i=j
    · subst j; simp
    · have hij:(⟨i.val.val,hi⟩:Fin d)≠⟨j.val.val,hj⟩ := by
        intro hh
        apply he
        exact Subtype.ext (Fin.ext (congrArg (fun i:Fin d=>i.val) hh))
      simp [he,hij]
  obtain ⟨b,hb⟩:=horth.exists_orthonormalBasis_extension_of_card_eq (by simp [kwEuclid])
  refine ⟨b,fun j hj y hy=>?_⟩
  have hEq : ∀ k : Fin d, b (⟨k.val,k.isLt.trans_le (hd.trans hm)⟩:Fin K)=(e k).val := by
    intro k
    exact (hb _ k.isLt).trans (dif_pos k.isLt)
  let yV:V:=⟨y,hy⟩
  have he : y=∑ k : Fin d,e.repr yV k • (e k).val := by
    have hh:=(congrArg Subtype.val (e.sum_repr yV)).symm
    simpa using hh
  rw [he,inner_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [inner_smul_right,←hEq]
  have hn : j≠(⟨k.val,k.isLt.trans_le (hd.trans hm)⟩:Fin K) := by
    intro h
    have hh:=congrArg Fin.val h
    change j.val=k.val at hh
    omega
  rw [b.orthonormal.inner_eq_zero hn,mul_zero]

theorem wg_amgm {ι : Type*} (s : Finset ι) (hs:s.Nonempty) (a : ι→ℝ) (ha : ∀ i∈s,0≤a i) :
    ∏ i∈s,a i ≤ ((∑ i∈s,a i)/(s.card:ℝ))^s.card := by
  have hc : 0<(s.card:ℝ) := by exact_mod_cast hs.card_pos
  have h:=Real.geom_mean_le_arith_mean s (fun _=>1) a (fun _ _=>zero_le_one) (by simpa using hc) ha
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Real.rpow_one,one_mul] at h
  have hp:0≤∏ i∈s,a i := Finset.prod_nonneg ha
  have hh:=Real.rpow_le_rpow (Real.rpow_nonneg hp _) h hc.le
  rw [←Real.rpow_mul hp,inv_mul_cancel₀ hc.ne',Real.rpow_one,Real.rpow_natCast] at hh
  exact hh

theorem wg_split_columns {K m : ℕ} (hm0:0<m) (hm:m<K)
    (b : OrthonormalBasis (Fin K) ℝ (kwEuclid K)) (x : Fin K→kwEuclid K)
    (V : Submodule ℝ (kwEuclid K))
    (horth : ∀ j:Fin K,m≤j.val → ∀ v∈V,⟪b j,v⟫_ℝ=0)
    (X D : ℝ) (hX : 0≤X) (hD : 0≤D)
    (hx : ∀ i,‖x i‖≤X) (hd : ∀ i,∃ v∈V,‖x i-v‖≤D) :
    (wgBasisMat b x).det^2≤((K:ℝ)*X^2/m)^m*((K:ℝ)*D^2/(K-m:ℕ))^(K-m) := by
  classical
  let A:=wgBasisMat b x
  let S : Finset (Fin K) := Finset.univ.filter (fun i=>i.val<m)
  let R : Finset (Fin K) := Finset.univ\S
  let c (j : Fin K) := ∑ i : Fin K,(A i j)^2
  have hS : S.card=m := by
    have he:S=Finset.univ.map (Fin.castLEEmb hm.le) := by
      ext j; simp [S,Finset.mem_map]
      constructor
      · intro h; exact ⟨⟨j.val,h⟩,rfl⟩
      · rintro ⟨i,rfl⟩; exact i.isLt
    rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have hR : R.card=K-m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,hS]
  have hSn : S.Nonempty := Finset.card_pos.mp (by rw [hS]; exact hm0)
  have hRn : R.Nonempty := Finset.card_pos.mp (by rw [hR]; omega)
  have hc (j : Fin K) : 0≤c j := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hhead (i : Fin K) : ∑ j∈S,(A i j)^2≤X^2 := by
    calc
      _≤∑ j : Fin K,(A i j)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
      _=‖x i‖^2 := b.sum_sq_inner_right _
      _≤_ := (sq_le_sq₀ (norm_nonneg _) hX).mpr (hx i)
  have htail (i : Fin K) : ∑ j∈R,(A i j)^2≤D^2 := by
    obtain ⟨v,hv,hvD⟩:=hd i
    have he : ∑ j∈R,(A i j)^2=∑ j∈R,⟪b j,x i-v⟫_ℝ^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjm:m≤j.val := by simp [R,S] at hj; omega
      change ⟪b j,x i⟫_ℝ^2=_
      rw [inner_sub_right,horth j hjm v hv,sub_zero]
    rw [he]
    calc
      _≤∑ j : Fin K,⟪b j,x i-v⟫_ℝ^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
      _=‖x i-v‖^2 := b.sum_sq_inner_right _
      _≤_ := (sq_le_sq₀ (norm_nonneg _) hD).mpr hvD
  have hhead' : ∑ j∈S,c j≤(K:ℝ)*X^2 := by
    unfold c
    rw [Finset.sum_comm]
    calc
      _≤∑ i : Fin K,X^2 := Finset.sum_le_sum (fun i _=>hhead i)
      _=_ := by simp [nsmul_eq_mul]
  have htail' : ∑ j∈R,c j≤(K:ℝ)*D^2 := by
    unfold c
    rw [Finset.sum_comm]
    calc
      _≤∑ i : Fin K,D^2 := Finset.sum_le_sum (fun i _=>htail i)
      _=_ := by simp [nsmul_eq_mul]
  have hh := wg_amgm S hSn c (fun j _=>hc j)
  have ht := wg_amgm R hRn c (fun j _=>hc j)
  rw [hS] at hh
  rw [hR] at ht
  have hSbound : ∏ j∈S,c j≤((K:ℝ)*X^2/m)^m := hh.trans
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hhead' (by positivity)) _)
  have hRbound : ∏ j∈R,c j≤((K:ℝ)*D^2/(K-m:ℕ))^(K-m) := ht.trans
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right htail' (by positivity)) _)
  have hdet:=wg_hadamard_columns A
  change A.det^2≤_
  change A.det^2≤∏ j : Fin K,c j at hdet
  refine hdet.trans ?_
  rw [←Finset.prod_sdiff (Finset.subset_univ S)]
  exact mul_le_mul hRbound hSbound (Finset.prod_nonneg (fun _ _=>hc _)) (by positivity) |>.trans_eq (mul_comm _ _)

theorem wg_row_det_bound (Kset : Set H) (hb : kwBounded Kset) (γ : ℝ) (f : ℕ→H) (hr : wgRun Kset γ f)
    (N K m : ℕ) (hm0:0<m) (hm:m<K) (hq : Orthonormal ℝ (wgBlockQ f N K))
    (η : ℝ) (hη : 0<η) (hne : Kset.Nonempty) :
    (wgMatrix f N K).det^2≤((K:ℝ)*(wgSigma Kset f N)^2/m)^m*
       ((K:ℝ)*(kwWidth m Kset+η)^2/(K-m:ℕ))^(K-m) := by
  obtain ⟨V,hV⟩:=kw_width_approx m Kset η hη
  haveI := V.property.1
  let L:=wgCoord (wgBlockQ f N K)
  let U:=V.val.map L
  have hdim : Module.finrank ℝ U≤m := by
    have hh:=LinearMap.finrank_range_le (L.comp V.val.subtype)
    rw [LinearMap.range_comp,Submodule.range_subtype] at hh
    exact hh.trans V.property.2
  obtain ⟨b,horth⟩:=wg_orthobasis_adapted U hdim hm.le
  have happrox (i : Fin K) : ∃ y∈U,‖wgRows f N K i-y‖≤kwWidth m Kset+η := by
    let x:=f (N+i.val)
    refine ⟨L (V.val.starProjection x),⟨_,V.val.starProjection_apply_mem _,rfl⟩,?_⟩
    change ‖L x-L (V.val.starProjection x)‖≤_
    rw [←map_sub]
    have he:=kw_error_ge V.val Kset hb (hr (N+i.val)).1
    rw [kw_distance_projection] at he
    exact (wg_coord_contraction (wgBlockQ f N K) hq _).trans (he.trans hV.le)
  have hh:=wg_split_columns hm0 hm b (wgRows f N K) U horth _ _
    (wg_sigma_nonneg _ hne hb _ _) (add_nonneg (kw_width_nonneg _ _ hne hb) hη.le)
    (wg_rows_norm Kset hb γ f hr N K hq) happrox
  have hmat : wgBasisMat (EuclideanSpace.basisFun (Fin K) ℝ) (wgRows f N K)=wgMatrix f N K := by
    rw [wg_euclidean_basis_matrix]; rfl
  have he:=wg_ortho_det_abs (EuclideanSpace.basisFun (Fin K) ℝ) b (wgRows f N K)
  rw [hmat] at he
  rwa [←sq_abs (wgBasisMat b (wgRows f N K)).det,←he,sq_abs] at hh

theorem wg_block_scaled (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f)
    (N K m : ℕ) (hm0:0<m) (hm:m<K) :
    γ^(2*K)*(∏ i : Fin K,(wgSigma Kset f (N+i.val))^2)≤
      ((K:ℝ)*(wgSigma Kset f N)^2/m)^m*((K:ℝ)*(kwWidth m Kset)^2/(K-m:ℕ))^(K-m) := by
  by_cases hpos : ∀ i : Fin K,0<wgSigma Kset f (N+i.val)
  · have hres : ∀ i : Fin K,wgResidual f (N+i.val)≠0 :=
      fun i=>wg_residual_nonzero Kset γ hγ f hr _ (hpos i)
    have hq:=wg_block_orthonormal f N K hres
    have hlow:=wg_det_lower_bound Kset hne hb γ hγ f hr N K hres
    let g (η : ℝ):=((K:ℝ)*(wgSigma Kset f N)^2/m)^m*((K:ℝ)*(kwWidth m Kset+η)^2/(K-m:ℕ))^(K-m)
    have hg : Continuous g := by unfold g; fun_prop
    have hlim : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := hg.continuousAt.continuousWithinAt
    have hh : ∀ᶠ η in 𝓝[>] (0:ℝ), γ^(2*K)*(∏ i : Fin K,(wgSigma Kset f (N+i.val))^2)≤g η := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact hlow.trans (wg_row_det_bound Kset hb γ f hr N K m hm0 hm hq η hη hne)
    have h:=ge_of_tendsto hlim hh
    simpa [g] using h
  · push Not at hpos
    obtain ⟨i,hi⟩:=hpos
    have he : wgSigma Kset f (N+i.val)=0 := le_antisymm hi (wg_sigma_nonneg _ hne hb _ _)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [he,zero_pow (by decide)]),mul_zero]
    positivity

/-- Math Workspace anchor: h-2f97568b1614db7c
对真实弱贪心任意块 N≥0、0<m<K、γ>0，严格得到乘积 ∏_{i<K} σ_{N+i}² ≤ γ^{-2K}(K/m)^m(K/(K−m))^{K−m}σ_N^{2m}d_m^{2(K−m)}，包含任意零残差情形。 -/
theorem wg_block_product (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f)
    (N K m : ℕ) (hm0:0<m) (hm:m<K) :
    (∏ i : Fin K,(wgSigma Kset f (N+i.val))^2)≤
      (γ⁻¹)^(2*K)*((K:ℝ)/m)^m*((K:ℝ)/(K-m:ℕ))^(K-m)*
        (wgSigma Kset f N)^(2*m)*(kwWidth m Kset)^(2*(K-m)) := by
  have h:=wg_block_scaled Kset hne hb γ hγ f hr N K m hm0 hm
  have hinv : 0≤(γ⁻¹)^(2*K) := by positivity
  calc
    _=(γ⁻¹)^(2*K)*(γ^(2*K)*(∏ i : Fin K,(wgSigma Kset f (N+i.val))^2)) := by
      rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ hγ.ne',one_pow,one_mul]
    _≤_*( ((K:ℝ)*(wgSigma Kset f N)^2/m)^m*((K:ℝ)*(kwWidth m Kset)^2/(K-m:ℕ))^(K-m)) :=
      mul_le_mul_of_nonneg_left h hinv
    _=_ := by
      rw [show (K:ℝ)*(wgSigma Kset f N)^2/m=(K/m:ℝ)*(wgSigma Kset f N)^2 by ring,
        show (K:ℝ)*(kwWidth m Kset)^2/(K-m:ℕ)=((K:ℝ)/(K-m:ℕ))*(kwWidth m Kset)^2 by ring,
        mul_pow,mul_pow,←pow_mul,←pow_mul]
      ring

theorem wg_monotone_product (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset) (f : ℕ→H) (N K : ℕ) :
    (wgSigma Kset f (N+K))^(2*K)≤∏ i : Fin K,(wgSigma Kset f (N+i.val))^2 := by
  have he : (wgSigma Kset f (N+K))^(2*K)=∏ _i : Fin K,(wgSigma Kset f (N+K))^2 := by
    rw [pow_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [he]
  apply Finset.prod_le_prod
  · intro i _; positivity
  · intro i _
    exact (sq_le_sq₀ (wg_sigma_nonneg _ hne hb _ _) (wg_sigma_nonneg _ hne hb _ _)).mpr
      (wg_sigma_antitone _ hne hb _ (Nat.add_le_add_left i.isLt.le _))

/-- Math Workspace anchor: h-1f647d2851a321b1
对真实运行任意 N≥0、n≥1，σ_{N+2n}≤√2/γ·√(σ_N d_n)，及相应平方界。 -/
theorem wg_twice_scale (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f)
    (N n : ℕ) (hn:0<n) :
    wgSigma Kset f (N+2*n)≤Real.sqrt 2/γ * Real.sqrt (wgSigma Kset f N*kwWidth n Kset) := by
  let s:=wgSigma Kset f N
  let d:=kwWidth n Kset
  let S:=wgSigma Kset f (N+2*n)
  have hs : 0≤s:=wg_sigma_nonneg _ hne hb _ _
  have hd : 0≤d:=kw_width_nonneg _ _ hne hb
  have hS : 0≤S:=wg_sigma_nonneg _ hne hb _ _
  have h:= (wg_monotone_product Kset hne hb f N (2*n)).trans
    (wg_block_product Kset hne hb γ hγ f hr N (2*n) n hn (by omega))
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hcast:((2*n:ℕ):ℝ)/(n:ℝ)=2 := by push_cast; field_simp
  rw [show 2*n-n=n by omega,hcast,show 2*(2*n)=4*n by ring] at h
  have hR : 0≤Real.sqrt 2/γ * Real.sqrt (s*d) := by positivity
  apply (pow_le_pow_iff_left₀ hS hR (by omega : 4*n≠0)).mp
  change S^(4*n)≤_
  change S^(4*n)≤ γ⁻¹^(4*n)*2^n*2^n*s^(2*n)*d^(2*n) at h
  refine h.trans_eq ?_
  have he : (Real.sqrt 2/γ * Real.sqrt (s*d))^2=(γ⁻¹)^2*2*(s*d) := by
    rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (mul_nonneg hs hd),inv_pow]
    ring
  rw [show 4*n=2*(2*n) by ring,pow_mul (Real.sqrt 2 /γ*Real.sqrt (s*d)),he]
  simp only [mul_pow,←pow_mul]
  ring

theorem wg_twice_scale_sq (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f)
    (N n : ℕ) (hn:0<n) :
    (wgSigma Kset f (N+2*n))^2≤2/γ^2*(wgSigma Kset f N*kwWidth n Kset) := by
  have h:=wg_twice_scale Kset hne hb γ hγ f hr N n hn
  have h2:=(sq_le_sq₀ (wg_sigma_nonneg Kset hne hb f _) (by positivity)).mpr h
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (mul_nonneg (wg_sigma_nonneg Kset hne hb f _) (kw_width_nonneg _ Kset hne hb))] at h2
  exact h2

theorem wg_rate_dyadic_step (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f)
    (C α D : ℝ) (hC : 0<C) (hD : 0≤D)
    (hB : 2*((2:ℝ)^α)^3*C/γ^2≤D)
    (n : ℕ) (hn:0<n)
    (hw : kwWidth n Kset≤C*(n:ℝ)^(-α)) (hs : wgSigma Kset f (2*n)≤D*((2*n:ℕ):ℝ)^(-α)) :
    wgSigma Kset f (2*(2*n))≤D*((2*(2*n):ℕ):ℝ)^(-α) := by
  let a:=(2:ℝ)^α
  let p:=(n:ℝ)^α
  have ha:0<a := by unfold a; positivity
  have hp:0<p := by unfold p; positivity
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have he1 : ((2*n:ℕ):ℝ)^(-α)=(a*p)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    push_cast
    rw [Real.mul_rpow (by norm_num) hnR.le]
  have he2 : ((2*(2*n):ℕ):ℝ)^(-α)=(a*a*p)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow (by norm_num) hnR.le]
    simp [a,p,mul_assoc]
  have he3 : (n:ℝ)^(-α)=p⁻¹ := Real.rpow_neg hnR.le _
  rw [he1] at hs
  rw [he3] at hw
  rw [he2]
  let B:=D/(a*a*p)
  have htarget:0≤B := by unfold B; positivity
  have h2 := wg_twice_scale_sq Kset hne hb γ hγ f hr (2*n) n hn
  rw [show 2*n+2*n=2*(2*n) by ring] at h2
  change _≤D*(a*a*p)⁻¹
  rw [←div_eq_mul_inv]
  apply (sq_le_sq₀ (wg_sigma_nonneg _ hne hb _ _) htarget).mp
  refine h2.trans ?_
  have hu : wgSigma Kset f (2*n)*kwWidth n Kset≤ (D/(a*p))*(C/p) := by
    rw [div_eq_mul_inv D,div_eq_mul_inv C]
    exact mul_le_mul hs hw (kw_width_nonneg _ _ hne hb) (by positivity)
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  have hmult:=mul_le_mul_of_nonneg_right hB (show 0≤D/(a^4*p^2) by positivity)
  calc
    _=(2*a^3*C/γ^2)*(D/(a^4*p^2)) := by field_simp [ha.ne',hp.ne',hγ.ne']
    _≤D*(D/(a^4*p^2)) := hmult
    _=(D/(a*a*p))^2 := by field_simp [ha.ne',hp.ne']

def wgRateD (γ C α σ : ℝ) : ℝ := max ((2:ℝ)^α*σ) (2*((2:ℝ)^α)^3*C/γ^2)

theorem wg_rate_D_formula (γ C α σ : ℝ) :
    wgRateD γ C α σ=max ((2:ℝ)^α*σ) ((2:ℝ)^(3*α+1)*C/γ^2) := by
  unfold wgRateD
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),show (3:ℝ)*α=α*3 by ring,
    Real.rpow_mul (by norm_num),Real.rpow_one]
  norm_num
  congr 2
  ring

/-- Math Workspace anchor: h-96dd7dca639cc7b3
任意 C,α>0，若所有 n≥1 真实宽度 d_n≤C n^{−α}，则所有 n≥1 的真实弱贪心误差 σ_n≤2^α D n^{−α}，其中 D=max(2^α σ_0, 2^{3α+1}C/γ²)。 -/
theorem wg_algebraic_rate (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f)
    (C α : ℝ) (hC : 0<C) (hα : 0<α)
    (hw : ∀ n : ℕ,0<n → kwWidth n Kset≤C*(n:ℝ)^(-α)) :
    ∀ n : ℕ,0<n → wgSigma Kset f n≤(2:ℝ)^α*wgRateD γ C α (wgSigma Kset f 0)*(n:ℝ)^(-α) := by
  let a:=(2:ℝ)^α
  let D:=wgRateD γ C α (wgSigma Kset f 0)
  have ha:0<a := by unfold a; positivity
  have ha1:1≤a := Real.one_le_rpow (by norm_num) hα.le
  have hbase : a*wgSigma Kset f 0≤D := le_max_left _ _
  have hB : 2*a^3*C/γ^2≤D := le_max_right _ _
  have hD:0≤D := (mul_nonneg ha.le (wg_sigma_nonneg _ hne hb _ _)).trans hbase
  have hk (k : ℕ) : wgSigma Kset f (2^(k+1))≤ D*((2^(k+1):ℕ):ℝ)^(-α) := by
    induction k with
    | zero =>
      norm_num only [Nat.zero_add,pow_one,Nat.cast_ofNat]
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),←div_eq_mul_inv]
      exact (wg_sigma_antitone _ hne hb f (Nat.zero_le 2)).trans
        ((le_div_iff₀ ha).mpr (by simpa [a,mul_comm] using hbase))
    | succ k ih =>
      have hn:0<(2:ℕ)^k := by positivity
      have hprev : 2*(2:ℕ)^k=2^(k+1) := by rw [pow_succ]; ring
      have hnext : 2*(2*(2:ℕ)^k)=2^(k+1+1) := by rw [hprev,pow_succ]; ring
      rw [←hnext]
      exact wg_rate_dyadic_step Kset hne hb γ hγ f hr C α D hC hD hB _ hn (hw _ hn) (by simpa only [hprev] using ih)
  intro n hn
  by_cases hn1:n=1
  · subst n
    norm_num only [Nat.cast_one,Real.one_rpow,mul_one]
    have he : wgSigma Kset f 0≤a*wgSigma Kset f 0 :=
      le_mul_of_one_le_left (wg_sigma_nonneg _ hne hb _ _) ha1
    exact (wg_sigma_antitone _ hne hb f (by omega : 0≤1)).trans (he.trans (hbase.trans (le_mul_of_one_le_left hD ha1)))
  · let k:=Nat.log 2 n
    have hk1 : 1≤k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    let N:=2^k
    have hN : 0<N := by unfold N; positivity
    have hNn : N≤n := Nat.pow_log_le_self 2 hn.ne'
    have hnN : n<2*N := by
      have h:=Nat.lt_pow_succ_log_self (by decide : 1<2) n
      rw [pow_succ] at h
      simpa [N,k,mul_comm] using h
    have hdyad : wgSigma Kset f N≤D*(N:ℝ)^(-α) := by
      have hki:k-1+1=k := by omega
      simpa only [hki,N] using hk (k-1)
    have hnnR : 0<(n:ℝ) := by exact_mod_cast hn
    have hNNR : 0<(N:ℝ) := by exact_mod_cast hN
    have hnat : (n:ℝ)≤2*(N:ℝ) := by exact_mod_cast hnN.le
    have hpow := Real.rpow_le_rpow hnnR.le hnat hα.le
    rw [Real.mul_rpow (by norm_num) hNNR.le] at hpow
    have hratio : (N:ℝ)^(-α)≤a*(n:ℝ)^(-α) := by
      rw [Real.rpow_neg hNNR.le,Real.rpow_neg hnnR.le,inv_eq_one_div,←div_eq_mul_inv]
      have hP : 0<(N:ℝ)^α := by positivity
      have hp : 0<(n:ℝ)^α := by positivity
      apply (div_le_div_iff₀ hP hp).mpr
      simpa [a,mul_comm] using hpow
    exact (wg_sigma_antitone _ hne hb f hNn).trans (hdyad.trans
      ((mul_le_mul_of_nonneg_left hratio hD).trans_eq (by ring)))

theorem wg_four_product (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f) (N : ℕ) :
    (∏ i : Fin 4,(wgSigma Kset f (N+i.val))^2)≤
      (256/27)*(γ⁻¹)^8*(wgSigma Kset f N)^2*(kwWidth 1 Kset)^6 := by
  have h:=wg_block_product Kset hne hb γ hγ f hr N 4 1 (by decide) (by decide)
  norm_num at h ⊢
  convert h using 1
  ring

theorem wg_four_product_literal (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f) (N : ℕ) :
    (wgSigma Kset f N)^2*(wgSigma Kset f (N+1))^2*(wgSigma Kset f (N+2))^2*(wgSigma Kset f (N+3))^2≤
      (256/27)*(γ⁻¹)^8*(wgSigma Kset f N)^2*(kwWidth 1 Kset)^6 := by
  simpa [Fin.prod_univ_four,mul_assoc] using wg_four_product Kset hne hb γ hγ f hr N

/-- Math Workspace anchor: h-e93fd69b7b3f2bbf
真实四项 σ_N²σ_{N+1}²σ_{N+2}²σ_{N+3}²≤(256/27)γ^{-8}σ_N²d_1⁶，继而 σ_{N+4}≤(256/27)^{1/8}γ^{-1}σ_N^{1/4}d_1^{3/4}。 -/
theorem wg_four_bound (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f) (N : ℕ) :
    wgSigma Kset f (N+4)≤(256/27:ℝ)^(1/8:ℝ)*γ⁻¹*(wgSigma Kset f N)^(1/4:ℝ)*(kwWidth 1 Kset)^(3/4:ℝ) := by
  have h:=(wg_monotone_product Kset hne hb f N 4).trans (wg_four_product Kset hne hb γ hγ f hr N)
  have hs:=wg_sigma_nonneg Kset hne hb f N
  have hd:=kw_width_nonneg 1 Kset hne hb
  have hg:=wg_sigma_nonneg Kset hne hb f (N+4)
  have h2:=Real.rpow_le_rpow (pow_nonneg hg _) h (by norm_num : 0≤(1/8:ℝ))
  change ((wgSigma Kset f (N+4))^8)^(1/8:ℝ)≤_ at h2
  rw [←Real.rpow_natCast (wgSigma Kset f (N+4)) 8,←Real.rpow_mul hg] at h2
  rw [show ((8:ℕ):ℝ)*(1/8:ℝ)=1 by norm_num,Real.rpow_one] at h2
  rw [Real.mul_rpow (by positivity) (pow_nonneg hd _),Real.mul_rpow (by positivity) (pow_nonneg hs _),
    Real.mul_rpow (by positivity) (pow_nonneg (inv_nonneg.mpr hγ.le) _),
    ←Real.rpow_natCast (γ⁻¹) 8,←Real.rpow_mul (inv_nonneg.mpr hγ.le),
    ←Real.rpow_natCast (wgSigma Kset f N) 2,←Real.rpow_mul hs,
    ←Real.rpow_natCast (kwWidth 1 Kset) 6,←Real.rpow_mul hd] at h2
  norm_num at h2
  exact h2

def wgExpC (γ C σ : ℝ) := Real.sqrt (2*C*σ)/γ
def wgExpRate (c β : ℝ) := c/(2*(3:ℝ)^β)
def wgExpCPrime (γ C σ c β : ℝ) :=
  max (wgExpC γ C σ) (σ*Real.exp (wgExpRate c β))

/-- Math Workspace anchor: h-54395e2357f04b5f
若所有 n≥1 有 d_n≤C exp(−c n^β)，C,c,β>0 则真实贪心所有 j≥0 满足 σ_j≤B exp(−c′ j^β)，其中 A=√(2Cσ_0)/γ，c′=c/(2·3^β)，B=max(A,σ_0 exp(c′))。 -/
theorem wg_stretched_exp_rate (Kset : Set H) (hne : Kset.Nonempty) (hb : kwBounded Kset)
    (γ : ℝ) (hγ : 0<γ) (f : ℕ→H) (hr : wgRun Kset γ f)
    (C c β : ℝ) (hC : 0<C) (hc : 0<c) (hβ : 0<β)
    (hw : ∀ n : ℕ,0<n →kwWidth n Kset≤C*Real.exp (-c*(n:ℝ)^β)) :
    ∀ j : ℕ,wgSigma Kset f j≤wgExpCPrime γ C (wgSigma Kset f 0) c β * Real.exp (-wgExpRate c β*(j:ℝ)^β) := by
  let σ:=wgSigma Kset f 0
  let A:=wgExpC γ C σ
  let c':=wgExpRate c β
  let B:=wgExpCPrime γ C σ c β
  have hσ : 0≤σ := wg_sigma_nonneg _ hne hb _ _
  have hA : 0≤A := by unfold A wgExpC; positivity
  have hc' : 0<c' := by unfold c' wgExpRate; positivity
  have hBA : A≤B := le_max_left _ _
  have hBσ : σ*Real.exp c'≤B := le_max_right _ _
  have hB : 0≤B := hA.trans hBA
  have hsmall (n : ℕ) (hn : 0<n) : wgSigma Kset f (2*n)≤A*Real.exp (-(c/2)*(n:ℝ)^β) := by
    have h:=wg_twice_scale Kset hne hb γ hγ f hr 0 n hn
    rw [zero_add] at h
    refine h.trans ?_
    calc
      _≤Real.sqrt 2/γ*Real.sqrt (σ*(C*Real.exp (-c*(n:ℝ)^β))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hw n hn) hσ)) (by positivity)
      _=_ := by
        rw [show σ*(C*Real.exp (-c*(n:ℝ)^β))=(C*σ)*Real.exp (-c*(n:ℝ)^β) by ring,
          Real.sqrt_mul (show 0≤C*σ by positivity),←Real.exp_half,show (-c*(n:ℝ)^β)/2=-(c/2)*(n:ℝ)^β by ring]
        unfold A wgExpC
        rw [show 2*C*σ=2*(C*σ) by ring,show Real.sqrt (2*(C*σ))=Real.sqrt 2*Real.sqrt (C*σ) from Real.sqrt_mul (by norm_num) _]
        ring
  intro j
  by_cases hj : j<2
  · have hpow : (j:ℝ)^β≤1 := by
      have hj' : j=0∨j=1 := by omega
      rcases hj' with rfl|rfl
      · simp [Real.zero_rpow hβ.ne']
      · simp
    have he : Real.exp (-c')≤Real.exp (-c'*(j:ℝ)^β) := Real.exp_le_exp.mpr (by nlinarith)
    have hs : σ=(σ*Real.exp c')*Real.exp (-c') := by rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    exact (wg_sigma_antitone _ hne hb f (Nat.zero_le j)).trans (hs.le.trans
      (mul_le_mul hBσ he (Real.exp_nonneg _) hB))
  · let n:=j/2
    have hn : 0<n := by unfold n; omega
    have h2n : 2*n≤j := by unfold n; omega
    have hn3 : (j:ℝ)≤3*(n:ℝ) := by exact_mod_cast (show j≤3*n by unfold n; omega)
    have hnp := Real.rpow_le_rpow (by positivity : 0≤(j:ℝ)) hn3 hβ.le
    rw [Real.mul_rpow (by norm_num) (by positivity : 0≤(n:ℝ))] at hnp
    have hh : c'*(j:ℝ)^β≤c/2*(n:ℝ)^β := by
      unfold c' wgExpRate
      have h:=mul_le_mul_of_nonneg_left hnp (show 0≤c/(2*(3:ℝ)^β) by positivity)
      convert h using 1
      field_simp
    have he : Real.exp (-(c/2)*(n:ℝ)^β)≤Real.exp (-c'*(j:ℝ)^β) := Real.exp_le_exp.mpr (by linarith)
    exact (wg_sigma_antitone _ hne hb f h2n).trans ((hsmall n hn).trans
      (mul_le_mul hBA he (Real.exp_nonneg _) hB))

def wgCoordinateSeq (M : ℕ) (hM : 0<M) (n : ℕ) : kwEuclid M := kwAxis ⟨n%M,Nat.mod_lt _ hM⟩

theorem wg_coordinate_member (M : ℕ) (hM : 0<M) (n : ℕ) :
    wgCoordinateSeq M hM n∈kwHull (fun _ : Fin M=>1) := by
  apply subset_convexHull ℝ
  change kwAxis _∈kwVertices _
  exact Or.inl ⟨⟨n%M,Nat.mod_lt _ hM⟩,by simp⟩

theorem wg_coordinate_space (M : ℕ) (hM : 0<M) (n : ℕ) (hn:n≤M) :
    wgSpace (wgCoordinateSeq M hM) n=kwAxisSpace (Finset.univ.map (Fin.castLEEmb hn)) := by
  unfold wgSpace kwAxisSpace
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨Fin.castLE hn i,?_ ,?_⟩
    · exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · unfold wgCoordinateSeq
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_le hn)).symm
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,he⟩:=Finset.mem_map.mp (show j∈Finset.univ.map (Fin.castLEEmb hn) from hj)
    refine ⟨i,?_⟩
    unfold wgCoordinateSeq
    rw [←he]
    apply congrArg (@kwAxis M)
    apply Fin.ext
    exact Nat.mod_eq_of_lt (i.isLt.trans_le hn)

theorem wg_coordinate_sigma_before (M : ℕ) (hM : 0<M) (n : ℕ) (hn:n<M) :
    wgSigma (kwHull (fun _ : Fin M=>1)) (wgCoordinateSeq M hM) n=1 := by
  rw [wgSigma,wg_coordinate_space M hM n hn.le]
  apply kw_coordinate_error hM
  simpa using hn

theorem wg_coordinate_sigma_end (M : ℕ) (hM : 0<M) :
    wgSigma (kwHull (fun _ : Fin M=>1)) (wgCoordinateSeq M hM) M=0 := by
  have hTop : wgSpace (wgCoordinateSeq M hM) M=⊤ := by
    rw [wg_coordinate_space M hM M le_rfl]
    have he : (Finset.univ.map (Fin.castLEEmb (le_rfl : M≤M)))=(Finset.univ : Finset (Fin M)) := by
      ext i
      simp
    rw [he]
    change Submodule.span ℝ (kwAxis '' ((Finset.univ : Finset (Fin M)) : Set (Fin M)))=⊤
    have hAxis : (kwAxis : Fin M→kwEuclid M)=EuclideanSpace.basisFun (Fin M) ℝ := by
      funext i; rw [EuclideanSpace.basisFun_apply]; rfl
    rw [hAxis,Finset.coe_univ,Set.image_univ,←OrthonormalBasis.coe_toBasis]
    exact (EuclideanSpace.basisFun (Fin M) ℝ).toBasis.span_eq
  exact (wg_sigma_zero_iff _ (kw_hull_nonempty hM _) (kw_compact_bounded _ (kw_hull_compact _)) _ _).mpr
    (by rw [hTop]; exact subset_univ _)

theorem wg_coordinate_run (M : ℕ) (hM : 0<M) :
    wgRun (kwHull (fun _ : Fin M=>1)) 1 (wgCoordinateSeq M hM) := by
  intro n
  refine ⟨wg_coordinate_member M hM n,?_⟩
  rw [one_mul]
  by_cases hn:n<M
  · rw [wg_coordinate_sigma_before M hM n hn,←kw_distance_projection,wg_coordinate_space M hM n hn.le]
    change (1:ℝ) ≤ infDist (kwAxis ⟨n%M,Nat.mod_lt _ hM⟩) _
    apply le_of_eq
    symm
    apply kw_axis_missed
    intro hi
    obtain ⟨i,_,he⟩:=Finset.mem_map.mp hi
    have hh:=congrArg Fin.val he
    change i.val=n%M at hh
    rw [Nat.mod_eq_of_lt hn] at hh
    omega
  · rw [wg_sigma_stays_zero _ (kw_hull_nonempty hM _) (kw_compact_bounded _ (kw_hull_compact _)) _ M n (by omega)
      (wg_coordinate_sigma_end M hM)]
    exact norm_nonneg _

/-- Math Workspace anchor: h-6b8e02d31424f55a
对 M≥1 的真实无权坐标凸包，明确构造合法精确贪心序列（循环正坐标顶点），直到 M 个方向前 σ_n=1，M 步达到零；σ_{M−1}=√M·d_{M−1}。 -/
theorem wg_coordinate_ratio (M : ℕ) (hM : 0<M) :
    wgRun (kwHull (fun _ : Fin M=>1)) 1 (wgCoordinateSeq M hM) ∧
      (∀ n<M,wgSigma (kwHull (fun _ : Fin M=>1)) (wgCoordinateSeq M hM) n=1) ∧
      wgSigma (kwHull (fun _ : Fin M=>1)) (wgCoordinateSeq M hM) (M-1)=
        Real.sqrt M*kwWidth (M-1) (kwHull (fun _ : Fin M=>1)) := by
  refine ⟨wg_coordinate_run M hM,fun n hn=>wg_coordinate_sigma_before M hM n hn,?_⟩
  rw [wg_coordinate_sigma_before M hM (M-1) (by omega),(kw_uniform_plane_optimal hM).1]
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  field_simp [Real.sqrt_ne_zero'.mpr hM']

section Ellipsoid
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] [CompleteSpace H]

def wgLeftGram (T : G→L[ℝ] H) : H→L[ℝ] H := T.comp T.adjoint

theorem wg_left_symmetric (T : G→L[ℝ] H) : (wgLeftGram T).toLinearMap.IsSymmetric := by
  simpa [wgLeftGram,kwGram] using kw_gram_symmetric T.adjoint

def wgResidualOp (T : G→L[ℝ] H) (V : Submodule ℝ H) [V.HasOrthogonalProjection] : G→L[ℝ] H :=
  Vᗮ.starProjection.comp T

omit [CompleteSpace G] [CompleteSpace H] in
theorem wg_residual_op_apply (T : G→L[ℝ] H) (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x : G) :
    wgResidualOp T V x=T x-V.starProjection (T x) := V.starProjection_orthogonal_val (T x)

omit [CompleteSpace G] [CompleteSpace H] in
theorem wg_residual_op_norm_le (T : G→L[ℝ] H) (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (t : ℝ) (ht : 0≤t) (h : ∀ x∈kwUnitImage T,‖x-V.starProjection x‖≤t) :
    ‖wgResidualOp T V‖≤t := by
  apply ContinuousLinearMap.opNorm_le_bound _ ht
  intro z
  by_cases hz:z=0
  · simp [hz]
  · let y:=‖z‖⁻¹ • z
    have hy : ‖y‖=1 := by
      unfold y
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hm : T y∈kwUnitImage T := ⟨y,by simp [hy],rfl⟩
    have hh:=h (T y) hm
    rw [←wg_residual_op_apply T V] at hh
    change ‖wgResidualOp T V (‖z‖⁻¹ • z)‖≤t at hh
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),←div_eq_inv_mul] at hh
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mp hh

theorem wg_gram_eig_attainment (R : G→L[ℝ] H) (x : G) (hx : ‖x‖=1) (he : ‖R x‖=‖R‖) :
    kwGram R x=‖R‖^2 • x := by
  let A:=kwGram R
  have hnorm:‖A x‖≤‖R‖^2 := by
    have h:=A.le_opNorm x
    rw [hx,mul_one] at h
    unfold A kwGram at h
    rw [ContinuousLinearMap.norm_adjoint_comp_self,←sq] at h
    exact h
  have hi:⟪x,A x⟫_ℝ=‖R‖^2 := by rw [kw_gram_norm_sq R x,he]
  have hi' : ⟪A x,x⟫_ℝ=‖R‖^2 := by rw [real_inner_comm]; exact hi
  have hsq:‖A x‖^2≤(‖R‖^2)^2 := (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mpr hnorm
  have hres:‖A x-‖R‖^2 • x‖^2≤0 := by
    rw [norm_sub_sq_real,real_inner_smul_right,hi',norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hx,mul_one]
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hres (sq_nonneg _))))

theorem wg_left_invariant_complement (T : G→L[ℝ] H) (V : Submodule ℝ H)
    (hV : ∀ x∈V,wgLeftGram T x∈V) (y : H) (hy : y∈Vᗮ) : wgLeftGram T y∈Vᗮ := by
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro x hx
  exact (wg_left_symmetric T x y).symm.trans (hy _ (hV x hx))

theorem wg_residual_left_eigen (T : G→L[ℝ] H) (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (hV : ∀ x∈V,wgLeftGram T x∈V) (x : G) (hx : ‖x‖=1)
    (ht : ‖wgResidualOp T V x‖=‖wgResidualOp T V‖) :
    wgLeftGram T (wgResidualOp T V x)=‖wgResidualOp T V‖^2 • wgResidualOp T V x := by
  let R:=wgResidualOp T V
  let y:=R x
  have hy : y∈Vᗮ := (Vᗮ).starProjection_apply_mem _
  have hy' : wgLeftGram T y∈Vᗮ := wg_left_invariant_complement T V hV y hy
  have hP : (Vᗮ.starProjection : H→L[ℝ] H).adjoint=Vᗮ.starProjection :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (Vᗮ.starProjection_isSymmetric.isSelfAdjoint)
  have hAdj : R.adjoint y=T.adjoint y := by
    unfold R wgResidualOp
    rw [ContinuousLinearMap.adjoint_comp,hP,ContinuousLinearMap.comp_apply,(Vᗮ).starProjection_eq_self_iff.mpr hy]
  have h1 := congrArg R (wg_gram_eig_attainment R x hx ht)
  change R (R.adjoint y)=R (‖R‖^2 • x) at h1
  rw [hAdj,map_smul] at h1
  change Vᗮ.starProjection (wgLeftGram T y)=‖R‖^2 • y at h1
  rwa [(Vᗮ).starProjection_eq_self_iff.mpr hy'] at h1

theorem wg_ellipsoid_eig_step (T : G→L[ℝ] H) (f : ℕ→H)
    (hr : wgRun (kwUnitImage T) 1 f) (n : ℕ)
    (hs : 0<wgSigma (kwUnitImage T) f n)
    (hV : ∀ x∈wgSpace f n,wgLeftGram T x∈wgSpace f n) :
    wgLeftGram T (wgQ f n)=(wgSigma (kwUnitImage T) f n)^2 • wgQ f n := by
  let K:=kwUnitImage T
  let V:=wgSpace f n
  let s:=wgSigma K f n
  let R:=wgResidualOp T V
  obtain ⟨x,hx,hTx⟩:=(hr n).1
  have hxle : ‖x‖≤1 := by simpa using hx
  have hres : R x=wgResidual f n := by
    change wgResidualOp T V x=_
    rw [wg_residual_op_apply,hTx]
    rfl
  have hmax : ‖R x‖=s := by
    refine le_antisymm ?_ ?_
    · have h:=kw_error_ge V K (kw_unit_image_bounded T) (hr n).1
      rw [kw_distance_projection] at h
      rw [hres]
      exact h
    · have h:=(hr n).2
      rw [one_mul] at h
      rw [hres]
      exact h
  have hupper : ‖R‖≤s := wg_residual_op_norm_le T V s hs.le (fun z hz=>by
    have h:=kw_error_ge V K (kw_unit_image_bounded T) hz
    rw [kw_distance_projection] at h
    exact h)
  have hlower : s≤‖R‖ := by
    rw [←hmax]
    exact (R.le_opNorm x).trans ((mul_le_mul_of_nonneg_left hxle (norm_nonneg _)).trans_eq (mul_one _))
  have hn : ‖R‖=s := le_antisymm hupper hlower
  have hxOne : ‖x‖=1 := by
    refine le_antisymm hxle ?_
    have h:=R.le_opNorm x
    rw [hmax,hn] at h
    exact (le_of_mul_le_mul_left (by simpa using h) hs)
  have he:=wg_residual_left_eigen T V hV x hxOne (hmax.trans hn.symm)
  rw [hres,hn] at he
  unfold wgQ
  rw [map_smul,he,smul_smul,smul_smul,mul_comm]

theorem wg_ellipsoid_invariant (T : G→L[ℝ] H) (f : ℕ→H) (hr : wgRun (kwUnitImage T) 1 f) (n : ℕ) :
    ∀ x∈wgSpace f n,wgLeftGram T x∈wgSpace f n := by
  induction n with
  | zero => rw [wg_space_zero]; intro x hx; have h : x=0 := hx; rw [h,map_zero]; exact Submodule.zero_mem _
  | succ n ih =>
    have hV : ∀ x∈wgSpace f n,wgLeftGram T x∈wgSpace f (n+1) :=
      fun x hx=>wg_space_mono f n.le_succ (ih x hx)
    have hf : wgLeftGram T (f n)∈wgSpace f (n+1) := by
      by_cases hs:0<wgSigma (kwUnitImage T) f n
      · have he:=wg_ellipsoid_eig_step T f hr n hs ih
        have hres : wgResidual f n≠0 := wg_residual_nonzero _ 1 (by norm_num) f hr n hs
        have hdecomp : f n=‖wgResidual f n‖ • wgQ f n+(wgSpace f n).starProjection (f n) := by
          unfold wgQ
          rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hres),one_smul]
          unfold wgResidual; abel
        have hm : wgLeftGram T (f n)=‖wgResidual f n‖ • wgLeftGram T (wgQ f n)+wgLeftGram T ((wgSpace f n).starProjection (f n)) := by
          nth_rw 1 [hdecomp]
          simp only [map_add,map_smul]
        rw [hm,he]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (wg_q_in_next f n)))
          (hV _ ((wgSpace f n).starProjection_apply_mem _))
      · have hz : wgSigma (kwUnitImage T) f n=0 := le_antisymm (le_of_not_gt hs) (wg_sigma_nonneg _ (kw_unit_image_nonempty _) (kw_unit_image_bounded _) _ _)
        have hmem := (wg_sigma_zero_iff _ (kw_unit_image_nonempty _) (kw_unit_image_bounded _) _ _).mp hz
        exact hV _ (hmem (hr n).1)
    intro x hx
    rw [wg_space_succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hz
    rw [map_add,map_smul]
    exact Submodule.add_mem _ (hV _ hy) (Submodule.smul_mem _ _ hf)

theorem wg_right_from_left (T : G→L[ℝ] H) {k : ℕ} (q : Fin k→H) (s : Fin k→ℝ)
    (hq : Orthonormal ℝ q) (hs : ∀ i,0<s i) (he : ∀ i,wgLeftGram T (q i)=(s i)^2 • q i) :
    ∃ u : Fin k→G,Orthonormal ℝ u ∧ ∀ i,kwGram T (u i)=(s i)^2 • u i := by
  let u (i : Fin k):=(s i)⁻¹ • T.adjoint (q i)
  refine ⟨u,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have hinner : ⟪T.adjoint (q i),T.adjoint (q j)⟫_ℝ =
        (s j)^2*⟪q i,q j⟫_ℝ := by
      rw [T.adjoint_inner_left]
      change ⟪q i,wgLeftGram T (q j)⟫_ℝ=_
      rw [he,real_inner_smul_right]
    simp only [u,real_inner_smul_left,real_inner_smul_right,hinner,orthonormal_iff_ite.mp hq]
    split_ifs with hh
    · subst j
      field_simp [(hs i).ne']
    · simp
  · intro i
    unfold u
    rw [map_smul]
    have hh : kwGram T (T.adjoint (q i))=(s i)^2 • T.adjoint (q i) := by
      change T.adjoint (wgLeftGram T (q i))=_
      rw [he,map_smul]
    rw [hh,smul_smul,smul_smul,mul_comm]

theorem wg_ellipsoid_exact_run_width (T : G→L[ℝ] H) (f : ℕ→H)
    (hr : wgRun (kwUnitImage T) 1 f) (n : ℕ) :
    wgSigma (kwUnitImage T) f n=kwWidth n (kwUnitImage T) := by
  let K:=kwUnitImage T
  have hne:=kw_unit_image_nonempty T
  have hb:=kw_unit_image_bounded T
  have hl:=wg_sigma_ge_width K hne hb f n
  by_cases hs:0<wgSigma K f n
  · let q (i : Fin (n+1)):=wgQ f i.val
    let s (i : Fin (n+1)):=wgSigma K f i.val
    have hpos (i : Fin (n+1)) : 0<s i := hs.trans_le (wg_sigma_antitone K hne hb f (Nat.le_of_lt_succ i.isLt))
    have hq : Orthonormal ℝ q := by
      have h:=wg_block_orthonormal f 0 (n+1) (fun i=>by
        rw [zero_add]; exact wg_residual_nonzero K 1 (by norm_num) f hr _ (hpos i))
      have heq : wgBlockQ f 0 (n+1)=q := funext (fun i=>by simp [wgBlockQ,q])
      rwa [heq] at h
    have he (i : Fin (n+1)) : wgLeftGram T (q i)=(s i)^2 • q i :=
      wg_ellipsoid_eig_step T f hr _ (hpos i) (wg_ellipsoid_invariant T f hr _)
    obtain ⟨u,hu,heig⟩:=wg_right_from_left T q s hq hpos he
    have hhead (i : Fin (n+1)) : (wgSigma K f n)^2≤(s i)^2 :=
      (sq_le_sq₀ hs.le (hpos i).le).mpr (wg_sigma_antitone K hne hb f (Nat.le_of_lt_succ i.isLt))
    exact le_antisymm (kw_family_lower T n _ hs.le u (fun i=>(s i)^2) hu (fun i=>⟨hhead i,heig i⟩)) hl
  · have hz : wgSigma K f n=0 := le_antisymm (le_of_not_gt hs) (wg_sigma_nonneg K hne hb f n)
    exact le_antisymm (hz.le.trans (kw_width_nonneg _ _ hne hb)) hl

/-- Math Workspace anchor: h-86b6d2929f4ed6b7
对任意真实实 Hilbert 紧算子椭球 T(B_G)，构造真实精确贪心运行，且每一步误差恰真实 Kolmogorov 宽度。更强：所有满足精确最大残差的运行都如此。若秩为 r，则首次零误差恰 r。 -/
theorem wg_ellipsoid_exact_exists (T : G→L[ℝ] H) (hT : IsCompactOperator T) :
    ∃ f : ℕ→H,wgRun (kwUnitImage T) 1 f ∧ ∀ n,wgSigma (kwUnitImage T) f n=kwWidth n (kwUnitImage T) := by
  let f:=wgExact (kwUnitImage T) (kw_unit_image_compact T hT) (kw_unit_image_nonempty T)
  have hr:=wg_exact_run (kwUnitImage T) (kw_unit_image_compact T hT) (kw_unit_image_nonempty T)
  exact ⟨f,hr,wg_ellipsoid_exact_run_width T f hr⟩

omit [CompleteSpace G] [CompleteSpace H] in
theorem wg_span_unit_image (T : G→L[ℝ] H) : Submodule.span ℝ (kwUnitImage T)=T.toLinearMap.range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,rfl⟩
  · rintro _ ⟨x,rfl⟩
    by_cases hx:x=0
    · simp [hx]
    · let u:=‖x‖⁻¹ • x
      have hu:‖u‖=1 := by unfold u; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hm : T u∈kwUnitImage T := ⟨u,by simp [hu],rfl⟩
      have hh:=Submodule.smul_mem (Submodule.span ℝ (kwUnitImage T)) ‖x‖ (Submodule.subset_span hm)
      change ‖x‖ • T (‖x‖⁻¹ • x)∈_ at hh
      rwa [map_smul,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul] at hh

theorem wg_ellipsoid_finite_exact_stop (T : G→L[ℝ] H) (hT : IsCompactOperator T)
    [FiniteDimensional ℝ T.toLinearMap.range] (r : ℕ) (hDim : Module.finrank ℝ T.toLinearMap.range=r) :
    ∃ f : ℕ→H,wgRun (kwUnitImage T) 1 f ∧
      (∀ n, wgSigma (kwUnitImage T) f n=kwWidth n (kwUnitImage T)) ∧
      wgSigma (kwUnitImage T) f r=0 ∧ ∀ n<r,0<wgSigma (kwUnitImage T) f n := by
  obtain ⟨f,hr,he⟩:=wg_ellipsoid_exact_exists T hT
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (kwUnitImage T)) := by rw [wg_span_unit_image]; infer_instance
  have hh:=wg_finite_stop (kwUnitImage T) (kw_unit_image_nonempty T) (kw_unit_image_bounded T) 1 (by norm_num) f hr r
    (by rw [wg_span_unit_image,hDim])
  exact ⟨f,hr,he,hh⟩

end Ellipsoid

end
end MathLibrary.ApproximationTheory
