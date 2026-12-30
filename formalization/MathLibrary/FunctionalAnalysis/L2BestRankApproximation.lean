import MathLibrary.FunctionalAnalysis.CompactL2Diagonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Filter.Cofinite

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2

/-- The maximum coefficient modulus among all remaining indices is attained,
including the zero-padded case. -/
theorem l2BestRank_exists_max (s : ℕ → 𝕜) (hs : Tendsto s atTop (𝓝 0))
    (S : Finset ℕ) : ∃ i ∉ S, ∀ j ∉ S, ‖s j‖ ≤ ‖s i‖ := by
  classical
  by_cases h : ∃ i ∉ S, 0 < ‖s i‖
  · obtain ⟨i,hi,hpos⟩ := h
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hs ‖s i‖ hpos
    let B := max M (i+1)
    let V := (Finset.range B).filter (fun j => j ∉ S)
    have hiV : i ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Nat.lt_succ_self i).trans_le (le_max_right _ _)),hi⟩
    obtain ⟨k,hk,hmax⟩ := V.exists_max_image (fun j => ‖s j‖) ⟨i,hiV⟩
    refine ⟨k,(Finset.mem_filter.mp hk).2,?_⟩
    intro j hj
    by_cases hjB : j < B
    · exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjB,hj⟩)
    · have hjM : M ≤ j := (le_max_left _ _).trans (Nat.le_of_not_gt hjB)
      exact (by simpa only [dist_zero_right] using (hM j hjM).le : ‖s j‖ ≤ ‖s i‖).trans (hmax i hiV)
  · let i := S.sup id + 1
    have hi : i ∉ S := by
      intro hi
      have hle := Finset.le_sup (f := id) hi
      dsimp [i] at hle
      omega
    refine ⟨i,hi,fun j hj => ?_⟩
    have h0 : ‖s j‖ ≤ 0 := le_of_not_gt (fun hp => h ⟨j,hj,hp⟩)
    exact h0.trans (norm_nonneg _)

/-- An injective ordered selection enumerates all positive coefficients with
multiplicity and then pads with zeros. The source r_(N+1) is ‖s(p N)‖. -/
theorem l2BestRank_order (s : ℕ → 𝕜) (hs : Tendsto s atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, Function.Injective p ∧ Antitone (fun k => ‖s (p k)‖) ∧
      (∀ j, s j ≠ 0 → j ∈ range p) ∧
      (∀ N j, j ∉ (Finset.range N).image p → ‖s j‖ ≤ ‖s (p N)‖) := by
  classical
  let pick (S : Finset ℕ) := Classical.choose (l2BestRank_exists_max s hs S)
  have hpick (S : Finset ℕ) : pick S ∉ S ∧ ∀ j ∉ S, ‖s j‖ ≤ ‖s (pick S)‖ :=
    Classical.choose_spec (l2BestRank_exists_max s hs S)
  let U : ℕ → Finset ℕ := Nat.rec ∅ (fun _ S => insert (pick S) S)
  let p (N : ℕ) := pick (U N)
  have hU (N : ℕ) : U N = (Finset.range N).image p := by
    induction N with
    | zero => rfl
    | succ N ih =>
      change insert (p N) (U N) = _
      rw [ih,Finset.range_add_one,Finset.image_insert]
  have hinj : Function.Injective p := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · apply (hpick (U j)).1
      change p j ∈ U j
      rw [hU j,← he]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hlt,rfl⟩
    · apply (hpick (U i)).1
      change p i ∈ U i
      rw [hU i,he]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hgt,rfl⟩
  have hmax (N j : ℕ) (hj : j ∉ (Finset.range N).image p) : ‖s j‖ ≤ ‖s (p N)‖ := by
    apply (hpick (U N)).2
    rwa [hU N]
  refine ⟨p,hinj,?_,?_,hmax⟩
  · intro i j hij
    apply hmax i (p j)
    rintro hm
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hm
    have hk' := hinj he
    have hlt := Finset.mem_range.mp hk
    omega
  · intro j hj
    by_contra hnot
    have hb (N : ℕ) : ‖s j‖ ≤ ‖s (p N)‖ :=
      hmax N j (by
        rintro h
        obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
        exact hnot ⟨k,he⟩)
    have hP : Tendsto p atTop atTop := by
      simpa only [Nat.cofinite_eq_atTop] using hinj.tendsto_cofinite
    have ht := (hs.comp hP).norm
    rw [norm_zero] at ht
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ‖s j‖ (norm_pos_iff.mpr hj)
    have hbad : ‖s (p N)‖ < ‖s j‖ := by
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
    exact (not_lt_of_ge (hb N)) hbad

/-- True finite rank bound requires actual finite dimensionality as well as
finrank ≤ N (Lean's finrank is zero for some infinite dimensional spaces). -/
def L2RankAtMost (N : ℕ) (F : ℓ₂ →L[𝕜] ℓ₂) : Prop :=
  FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap) ∧
    Module.finrank 𝕜 (LinearMap.range F.toLinearMap) ≤ N

/-- A genuine bounded diagonal with output retained only in the finite set. -/
def l2DiagonalMask (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M) (S : Finset ℕ) :
    ℓ₂ →L[𝕜] ℓ₂ :=
  l2DiagonalOperator (fun j => if j ∈ S then s j else 0) M (fun j => by
    by_cases hj : j ∈ S
    · simpa [hj] using hs j
    · simpa [hj] using (norm_nonneg (s 0)).trans (hs 0))

theorem l2DiagonalMask_apply (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (S : Finset ℕ) (x : ℓ₂) (j : ℕ) :
    l2DiagonalMask s M hs S x j = if j ∈ S then s j*x j else 0 := by
  rw [l2DiagonalMask,l2DiagonalOperator_apply]
  split <;> simp_all

theorem l2DiagonalMask_rank (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (S : Finset ℕ) : L2RankAtMost S.card (l2DiagonalMask s M hs S) := by
  classical
  let B := S.image (l2CoordinateVector (𝕜 := 𝕜))
  let V := Submodule.span 𝕜 (B : Set ℓ₂)
  letI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 B.finite_toSet
  have hr : LinearMap.range (l2DiagonalMask s M hs S).toLinearMap ≤ V := by
    rintro _ ⟨x,rfl⟩
    change l2DiagonalMask s M hs S x ∈ V
    have he : l2DiagonalMask s M hs S x =
        ∑ j ∈ S, lp.single 2 j (s j*x j) := by
      apply lp.ext
      funext j
      rw [l2DiagonalMask_apply]
      simp only [lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single]
    rw [he]
    apply Submodule.sum_mem V
    intro j hj
    have hv : l2CoordinateVector (𝕜 := 𝕜) j ∈ V :=
      Submodule.subset_span (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    have hsc : (s j*x j) • l2CoordinateVector (𝕜 := 𝕜) j =
        lp.single 2 j (s j*x j) := by
      rw [l2CoordinateVector,← lp.single_smul,smul_eq_mul,mul_one]
    rw [← hsc]
    exact V.smul_mem _ hv
  refine ⟨Submodule.finiteDimensional_of_le hr,?_⟩
  exact (Submodule.finrank_mono hr).trans ((finrank_span_finset_le_card (R := 𝕜) B).trans Finset.card_image_le)

theorem l2DiagonalMask_error_le (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (S : Finset ℕ) (r : ℝ) (hr : 0 ≤ r) (hrest : ∀ j ∉ S, ‖s j‖ ≤ r) :
    ‖l2DiagonalOperator s M hs-l2DiagonalMask s M hs S‖ ≤ r := by
  let a : ℕ → 𝕜 := fun j => if j ∈ S then 0 else s j
  have ha (j : ℕ) : ‖a j‖ ≤ r := by
    by_cases hj : j ∈ S
    · simpa [a,hj] using hr
    · simpa [a,hj] using hrest j hj
  have he : l2DiagonalOperator s M hs-l2DiagonalMask s M hs S =
      l2DiagonalOperator a r ha := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext j
    change l2DiagonalOperator s M hs x j-l2DiagonalMask s M hs S x j =
      l2DiagonalOperator a r ha x j
    rw [l2DiagonalOperator_apply,l2DiagonalMask_apply,l2DiagonalOperator_apply]
    by_cases hj : j ∈ S <;> simp [a,hj]
  rw [he]
  exact ContinuousLinearMap.opNorm_le_bound _ hr (l2DiagonalValue_norm_le a r ha)

theorem l2CoordinateFamily_orthonormal : Orthonormal 𝕜 (l2CoordinateVector (𝕜 := 𝕜)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [l2CoordinateVector,lp.inner_single_left,l2CoordinateVector,lp.single_apply,RCLike.inner_apply]
  by_cases h : i = j <;> simp_all [Pi.single_apply]

/-- For N+1 distinct coordinates with coefficient modulus ≥r, any
rank ≤N competitor has a nonzero kernel vector supported there. This yields
the global lower norm bound without assuming the competitor diagonal. -/
theorem l2BestRank_lower (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (N : ℕ) (p : Fin (N+1) → ℕ) (hp : Function.Injective p)
    (r : ℝ) (hr : 0 ≤ r) (hlarge : ∀ i, r ≤ ‖s (p i)‖)
    (F : ℓ₂ →L[𝕜] ℓ₂) (hF : L2RankAtMost N F) :
    r ≤ ‖l2DiagonalOperator s M hs-F‖ := by
  classical
  let b := fun i : Fin (N+1) => l2CoordinateVector (𝕜 := 𝕜) (p i)
  let V := Submodule.span 𝕜 (range b)
  have horth : Orthonormal 𝕜 b := l2CoordinateFamily_orthonormal.comp p hp
  have hdim : Module.finrank 𝕜 V = N+1 := by
    simpa only [V,Fintype.card_fin] using finrank_span_eq_card horth.linearIndependent
  let R := LinearMap.range F.toLinearMap
  letI : FiniteDimensional 𝕜 R := hF.1
  let A : V →ₗ[𝕜] R := (F.toLinearMap.comp V.subtype).codRestrict R
    (fun x => ⟨(x:ℓ₂),rfl⟩)
  have hn : ¬ Function.Injective A := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    change Module.finrank 𝕜 V ≤ Module.finrank 𝕜 R at hd
    rw [hdim] at hd
    exact (Nat.not_succ_le_self N) (hd.trans hF.2)
  obtain ⟨x,y,he,hxy⟩ := Function.not_injective_iff.mp hn
  let z : V := x-y
  have hz : z ≠ 0 := sub_ne_zero.mpr hxy
  have hzF : F (z:ℓ₂) = 0 := by
    have h := congrArg (fun w : R => (w:ℓ₂)) he
    change F (x:ℓ₂)=F (y:ℓ₂) at h
    change F ((x:ℓ₂)-(y:ℓ₂)) = 0
    rw [map_sub,h,sub_self]
  have hsupport (j : ℕ) (hj : j ∉ range p) : (z:ℓ₂) j = 0 := by
    have hV : V ≤ LinearMap.ker (l2DiagonalCoord (𝕜 := 𝕜) j).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change l2CoordinateVector (𝕜 := 𝕜) (p i) j = 0
      rw [l2CoordinateVector,lp.single_apply_ne]
      exact fun h => hj ⟨i,h.symm⟩
    exact hV z.property
  have hsq : (r*‖(z:ℓ₂)‖)^2 ≤ ‖l2DiagonalOperator s M hs (z:ℓ₂)‖^2 := by
    rw [mul_pow,l2Norm_sq_eq_tsum,l2Norm_sq_eq_tsum,← tsum_mul_left]
    apply ((l2SquaredCoordinates_summable (z:ℓ₂)).mul_left (r^2)).tsum_le_tsum _
      (l2SquaredCoordinates_summable _)
    intro j
    rw [l2DiagonalOperator_apply,norm_mul,mul_pow]
    by_cases hj : j ∈ range p
    · obtain ⟨i,rfl⟩ := hj
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (hlarge i) 2) (sq_nonneg _)
    · simp [hsupport j hj]
  have hlow : r*‖(z:ℓ₂)‖ ≤ ‖l2DiagonalOperator s M hs (z:ℓ₂)‖ := by
    simpa only [abs_of_nonneg (mul_nonneg hr (norm_nonneg _)),abs_of_nonneg (norm_nonneg _)]
      using sq_le_sq.mp hsq
  have hop := (l2DiagonalOperator s M hs-F).le_opNorm (z:ℓ₂)
  change ‖l2DiagonalOperator s M hs (z:ℓ₂)-F (z:ℓ₂)‖ ≤ _ at hop
  rw [hzF,sub_zero] at hop
  have hz' : (z:ℓ₂) ≠ 0 := fun h => hz (Subtype.ext h)
  exact le_of_mul_le_mul_right (hlow.trans hop) (norm_pos_iff.mpr hz')

/-- Exact best rank threshold as a least element, for every N including
zero, with constructive finite mask attaining it.
Math Workspace anchor: h-a32a9972d7225a3f 最佳秩N，不一定保留前N项
Math Workspace anchor: h-e8facf12b02bb44d 最佳秩N，不一定保留前N项的解 -/
theorem l2BestRank_exact (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (hs0 : Tendsto s atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, Function.Injective p ∧ Antitone (fun k => ‖s (p k)‖) ∧
      (∀ j, s j ≠ 0 → j ∈ range p) ∧
      ∀ N, IsLeast {e : ℝ | ∃ F : ℓ₂ →L[𝕜] ℓ₂,
        L2RankAtMost N F ∧ e = ‖l2DiagonalOperator s M hs-F‖} ‖s (p N)‖ := by
  classical
  obtain ⟨p,hp,hmono,hcover,hmax⟩ := l2BestRank_order s hs0
  refine ⟨p,hp,hmono,hcover,fun N => ?_⟩
  let S := (Finset.range N).image p
  let F := l2DiagonalMask s M hs S
  have hF : L2RankAtMost N F := by
    have h := l2DiagonalMask_rank s M hs S
    exact ⟨h.1,h.2.trans (Finset.card_image_le.trans_eq (Finset.card_range N))⟩
  have hlower (G : ℓ₂ →L[𝕜] ℓ₂) (hG : L2RankAtMost N G) :
      ‖s (p N)‖ ≤ ‖l2DiagonalOperator s M hs-G‖ :=
    l2BestRank_lower s M hs N (fun i => p i) (hp.comp Fin.val_injective) _
      (norm_nonneg _) (fun i => hmono (Nat.le_of_lt_succ i.isLt)) G hG
  have hupper : ‖l2DiagonalOperator s M hs-F‖ ≤ ‖s (p N)‖ :=
    l2DiagonalMask_error_le s M hs S _ (norm_nonneg _) (hmax N)
  exact ⟨⟨F,hF,(le_antisymm hupper (hlower F hF)).symm⟩,
    fun e he => by obtain ⟨G,hG,rfl⟩ := he; exact hlower G hG⟩

theorem l2BestRank_inf (s : ℕ → 𝕜) (M : ℝ) (hs : ∀ j, ‖s j‖ ≤ M)
    (hs0 : Tendsto s atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, Function.Injective p ∧ Antitone (fun k => ‖s (p k)‖) ∧
      (∀ j, s j ≠ 0 → j ∈ range p) ∧
      ∀ N, sInf {e : ℝ | ∃ F : ℓ₂ →L[𝕜] ℓ₂,
        L2RankAtMost N F ∧ e = ‖l2DiagonalOperator s M hs-F‖} = ‖s (p N)‖ := by
  obtain ⟨p,hp,hm,hc,h⟩ := l2BestRank_exact s M hs hs0
  exact ⟨p,hp,hm,hc,fun N => (h N).csInf_eq⟩

/-- Source's illustrative alternating diagonal, shifted to zero-based indices. -/
def l2BestRank_exampleCoeff (j : ℕ) : 𝕜 :=
  ((if j % 2 = 0 then ((1:ℝ)/2)^(j/2+2) else 1/(((j/2:ℕ):ℝ)+1)) : ℝ)

theorem l2BestRank_example_le_half (j : ℕ) (hj : j ≠ 1) :
    ‖l2BestRank_exampleCoeff (𝕜 := 𝕜) j‖ ≤ 1/2 := by
  unfold l2BestRank_exampleCoeff
  rw [RCLike.norm_ofReal,abs_of_nonneg (by split <;> positivity)]
  split
  · have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : (1/2:ℝ) ≤ 1) (show 1 ≤ j/2+2 by omega)
    simpa only [pow_one] using h
  ·
    have h : (1:ℕ) ≤ j/2 := by omega
    apply (div_le_iff₀ (by positivity : 0 < ((j/2:ℕ):ℝ)+1)).mpr
    have h' : (1:ℝ) ≤ ((j/2:ℕ):ℝ) := by exact_mod_cast h
    linarith

theorem l2BestRank_example_one (j : ℕ) :
    ‖l2BestRank_exampleCoeff (𝕜 := 𝕜) j‖ ≤ 1 := by
  by_cases hj : j = 1
  · subst j; norm_num [l2BestRank_exampleCoeff,RCLike.norm_ofReal]
  · exact (l2BestRank_example_le_half j hj).trans (by norm_num)

/-- Exact numerical comparison in the original paired solution.
Math Workspace anchor: h-e8facf12b02bb44d 最佳秩N，不一定保留前N项的解 -/
theorem l2BestRank_example_first_vs_second :
    let D := l2DiagonalOperator (l2BestRank_exampleCoeff (𝕜 := 𝕜)) 1 l2BestRank_example_one
    let F0 := l2DiagonalMask (l2BestRank_exampleCoeff (𝕜 := 𝕜)) 1 l2BestRank_example_one {0}
    let F1 := l2DiagonalMask (l2BestRank_exampleCoeff (𝕜 := 𝕜)) 1 l2BestRank_example_one {1}
    ‖D-F0‖ = 1 ∧ ‖D-F1‖ = 1/2 ∧ L2RankAtMost 1 F1 ∧
      ∀ F : ℓ₂ →L[𝕜] ℓ₂, L2RankAtMost 1 F → (1/2:ℝ) ≤ ‖D-F‖ := by
  let s := l2BestRank_exampleCoeff (𝕜 := 𝕜)
  let D := l2DiagonalOperator s 1 l2BestRank_example_one
  let F0 := l2DiagonalMask s 1 l2BestRank_example_one {0}
  let F1 := l2DiagonalMask s 1 l2BestRank_example_one {1}
  have hl (F : ℓ₂ →L[𝕜] ℓ₂) (hF : L2RankAtMost 1 F) : 1/2 ≤ ‖D-F‖ := by
    let p : Fin 2 → ℕ := fun i => if i.val=0 then 1 else 3
    have hp : Function.Injective p := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [p]
    exact l2BestRank_lower s 1 l2BestRank_example_one 1 p hp (1/2) (by norm_num)
      (fun i => by fin_cases i <;> norm_num [p,s,l2BestRank_exampleCoeff,RCLike.norm_ofReal]) F hF
  have hF1 : L2RankAtMost 1 F1 := by
    simpa [F1] using l2DiagonalMask_rank s 1 l2BestRank_example_one {1}
  have hb0 : ‖D-F0‖ ≤ 1 :=
    l2DiagonalMask_error_le s 1 l2BestRank_example_one {0} 1 zero_le_one (fun j _ => l2BestRank_example_one j)
  have hread : ((D-F0) (l2CoordinateVector (𝕜 := 𝕜) 1)) 1 = 1 := by
    change D (l2CoordinateVector 1) 1-F0 (l2CoordinateVector 1) 1 = 1
    simp [D,F0,l2DiagonalOperator_apply,l2DiagonalMask_apply,l2CoordinateVector,s,l2BestRank_exampleCoeff]
  have hbig := lp.norm_apply_le_norm (p := 2) (by norm_num) ((D-F0) (l2CoordinateVector 1)) 1
  rw [hread,norm_one] at hbig
  have hnorm := (D-F0).le_opNorm (l2CoordinateVector (𝕜 := 𝕜) 1)
  rw [l2CoordinateVector_norm,mul_one] at hnorm
  have hb1 : ‖D-F1‖ ≤ 1/2 :=
    l2DiagonalMask_error_le s 1 l2BestRank_example_one {1} (1/2) (by norm_num)
      (fun j hj => l2BestRank_example_le_half j (by simpa using hj))
  exact ⟨le_antisymm hb0 (hbig.trans hnorm),le_antisymm hb1 (hl F1 hF1),hF1,hl⟩

end MathLibrary.FunctionalAnalysis
