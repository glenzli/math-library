import MathLibrary.AlgebraicTopology.CellularApproximation
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace MathLibrary.AlgebraicTopology.CellularAvoidance

open Set Topology unitInterval
open DiskCellAttachment (Interior)
open DiskCylinderRetraction (Disk)

noncomputable section

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- In larger target dimension, a smooth approximation to chart coordinates on a closed
embedded subspace misses points arbitrarily close to the origin. -/
theorem smooth_approximation_avoids_point {Z : Type*} [TopologicalSpace Z] {j : Z → E}
    (hj : IsClosedEmbedding j) (v : C(Z, F)) (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ p : E → F, ContDiff ℝ 1 p ∧ (∀ z, ‖p (j z) - v z‖ < ε) ∧
      ∃ q : F, ‖q‖ < r ∧ q ∉ range p := by
  letI : TietzeExtension F := TietzeExtension.of_tvs ℝ
  obtain ⟨w, hw⟩ := v.exists_extension hj
  obtain ⟨p, hp, hnear, _⟩ := w.continuous.exists_contDiff_approx 1
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  obtain ⟨q, hq, hqr⟩ := (hp.dense_compl_range_of_finrank_lt_finrank hdim).exists_mem_open
    (U := Metric.ball (0 : F) r) Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩
  refine ⟨p, hp, fun z => ?_, q, ?_, hq⟩
  · have hwz : w (j z) = v z := DFunLike.congr_fun hw z
    simpa only [dist_eq_norm, hwz] using hnear (j z)
  · simpa only [Metric.mem_ball, dist_zero_right] using hqr

private def cutoff (r : ℝ) : ℝ := max 0 (min 1 (2 - 4 * r))

private theorem continuous_cutoff : Continuous cutoff :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id)))

private theorem cutoff_nonneg (r : ℝ) : 0 ≤ cutoff r := le_max_left _ _

private theorem cutoff_le_one (r : ℝ) : cutoff r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem cutoff_small {r : ℝ} (hr : r ≤ 1 / 4) : cutoff r = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem cutoff_large {r : ℝ} (hr : 1 / 2 ≤ r) : cutoff r = 0 := by
  rw [cutoff, max_eq_left ((min_le_right _ _).trans (by linarith))]

private theorem half_ball_inside (F : Type*) [NormedAddCommGroup F] :
    Metric.closedBall (0 : F) (1 / 2) ⊆ Metric.ball 0 1 :=
  fun _ hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num))

variable [ProperSpace F]
variable {B : Type*} [TopologicalSpace B] [T2Space B]

/-- Perturb a map from a compact subset of a lower-dimensional real normed space so that
its image misses a point of the open cell. The modification fixes all points mapped
outside the cell and is supported on the coordinates of radius less than one half. -/
theorem avoid_point_in_open_cell (s : Set E) (hs : IsCompact s) {e : Set B} (he : IsOpen e)
    (chart : Interior F ≃ₜ e) (f : C(s, B)) (hdim : Module.finrank ℝ E < Module.finrank ℝ F) :
    ∃ (q : Interior F) (H : C(s × I, B)), ‖(q : F)‖ < 1 / 8 ∧
      (∀ x : s, H (x, 0) = f x) ∧
      (∀ (x : s) (t : I), (∀ hx : f x ∈ e, 1 / 2 ≤ ‖(chart.symm ⟨f x, hx⟩ : F)‖) →
        H (x, t) = f x) ∧
      ∀ x : s, H (x, 1) ≠ (chart q : B) := by
  let coord : C(e, F) :=
    ⟨fun y => (chart.symm y : F), continuous_subtype_val.comp chart.symm.continuous⟩
  let chartOpen : Set e := coord ⁻¹' Metric.ball 0 (1 / 2)
  let O : Set s := f ⁻¹' (Subtype.val '' chartOpen)
  have hO : IsOpen O := (he.isOpenMap_subtype_val _
    (Metric.isOpen_ball.preimage coord.continuous)).preimage f.continuous
  let intoInterior : C(↥(Metric.closedBall (0 : F) (1 / 2)), Interior F) :=
    ⟨inclusion (half_ball_inside F), continuous_inclusion _⟩
  let closedChart : C(↥(Metric.closedBall (0 : F) (1 / 2)), B) :=
    ⟨fun x => (chart (intoInterior x) : B),
      continuous_subtype_val.comp (chart.continuous.comp intoInterior.continuous)⟩
  let K : Set s := f ⁻¹' range closedChart
  have hK : IsClosed K := (isCompact_range closedChart.continuous).isClosed.preimage f.continuous
  have hOK : O ⊆ K := by
    rintro x ⟨y, hy, hxy⟩
    let b : ↥(Metric.closedBall (0 : F) (1 / 2)) :=
      ⟨(chart.symm y : F), Metric.ball_subset_closedBall hy⟩
    exact ⟨b, (congrArg Subtype.val (chart.apply_symm_apply y)).trans hxy⟩
  have inCell (x : K) : f x.val ∈ e := by
    obtain ⟨b, hb⟩ := x.property
    rw [← hb]
    exact (chart (intoInterior b)).property
  let toCell : C(K, e) :=
    ⟨fun x => ⟨f x.val, inCell x⟩, (f.continuous.comp continuous_subtype_val).subtype_mk inCell⟩
  let v : C(K, F) := coord.comp toCell
  have v_bound (x : K) : ‖v x‖ ≤ 1 / 2 := by
    obtain ⟨b, hb⟩ := x.property
    have heq : chart (intoInterior b) = toCell x := Subtype.ext hb
    have hc := congrArg chart.symm heq
    rw [chart.symm_apply_apply] at hc
    change ‖(chart.symm (toCell x) : F)‖ ≤ 1 / 2
    rw [← hc]
    simpa only [intoInterior, Metric.mem_closedBall, dist_zero_right] using b.property
  let embed : K → E := fun x => (x.val : E)
  have hembed : IsClosedEmbedding embed :=
    hs.isClosed.isClosedEmbedding_subtypeVal.comp hK.isClosedEmbedding_subtypeVal
  obtain ⟨p, hp, hpNear, q₀, hq₀, hqAvoid⟩ :=
    smooth_approximation_avoids_point hembed v hdim
      (ε := 1 / 8) (r := 1 / 8) (by norm_num) (by norm_num)
  let q : Interior F := ⟨q₀, by
    rw [Metric.mem_ball, dist_zero_right]
    exact hq₀.trans (by norm_num)⟩
  let moved (z : K × I) :=
    v z.1 + ((z.2 : ℝ) * cutoff ‖v z.1‖) • (p (embed z.1) - v z.1)
  have moved_cont : Continuous moved := by
    have hv := v.continuous.comp (continuous_fst : Continuous (Prod.fst : K × I → K))
    have ht : Continuous fun z : K × I => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hp' := hp.continuous.comp (hembed.continuous.comp
      (continuous_fst : Continuous (Prod.fst : K × I → K)))
    exact hv.add ((ht.mul (continuous_cutoff.comp hv.norm)).smul (hp'.sub hv))
  have moved_close (z : K × I) : ‖moved z - v z.1‖ < 1 / 8 := by
    let a := (z.2 : ℝ) * cutoff ‖v z.1‖
    have ha : 0 ≤ a := mul_nonneg z.2.property.1 (cutoff_nonneg _)
    have hle : a ≤ 1 := by
      calc
        a ≤ (z.2 : ℝ) * 1 := mul_le_mul_of_nonneg_left (cutoff_le_one _) z.2.property.1
        _ ≤ 1 := by simpa using z.2.property.2
    change ‖v z.1 + a • (p (embed z.1) - v z.1) - v z.1‖ < 1 / 8
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans_lt (hpNear z.1)
  have moved_mem (z : K × I) : moved z ∈ Metric.ball (0 : F) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hn : ‖moved z‖ ≤ ‖moved z - v z.1‖ + ‖v z.1‖ := by
      calc
        _ = ‖(moved z - v z.1) + v z.1‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith only [hn, moved_close z, v_bound z.1]
  let localH : C(K × I, B) :=
    ⟨fun z => (chart ⟨moved z, moved_mem z⟩ : B),
      continuous_subtype_val.comp (chart.continuous.comp (moved_cont.subtype_mk moved_mem))⟩
  have local_eq (x : K) (t : I) (h : moved (x, t) = v x) : localH (x, t) = f x.val := by
    change (chart ⟨moved (x, t), moved_mem (x, t)⟩ : B) = _
    have heq : (⟨moved (x, t), moved_mem (x, t)⟩ : Interior F) = chart.symm (toCell x) :=
      Subtype.ext h
    rw [heq, chart.apply_symm_apply]
    rfl
  have local_avoids (x : K) : localH (x, 1) ≠ (chart q : B) := by
    intro heq
    have hi : (⟨moved (x, 1), moved_mem (x, 1)⟩ : Interior F) = q :=
      chart.injective (Subtype.ext heq)
    have hfib : moved (x, 1) = q₀ := congrArg Subtype.val hi
    by_cases hv : ‖v x‖ ≤ 1 / 4
    · have ht : ((1 : I) : ℝ) = 1 := rfl
      have hpx : p (embed x) = q₀ := by
        simpa only [moved, ht, cutoff_small hv, mul_one, one_smul, add_sub_cancel] using hfib
      exact hqAvoid ⟨embed x, hpx⟩
    · have ht : ‖v x‖ ≤ ‖moved (x, 1) - v x‖ + ‖moved (x, 1)‖ := by
        calc
          _ = ‖(v x - moved (x, 1)) + moved (x, 1)‖ := by rw [sub_add_cancel]
          _ ≤ _ := by rw [← norm_sub_rev]; exact norm_add_le _ _
      rw [hfib] at ht
      have hc := moved_close (x, 1)
      rw [hfib] at hc
      linarith only [ht, hc, hq₀, lt_of_not_ge hv]

  let cover : Bool → Set (s × I)
    | false => Prod.fst ⁻¹' K
    | true => Prod.fst ⁻¹' Oᶜ
  have closed (i : Bool) : IsClosed (cover i) := by
    cases i
    · exact hK.preimage continuous_fst
    · exact hO.isClosed_compl.preimage continuous_fst
  have covers : (⋃ i, cover i) = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases hx : p.1 ∈ O
    · exact mem_iUnion.mpr ⟨false, hOK hx⟩
    · exact mem_iUnion.mpr ⟨true, hx⟩
  let toLocal : C(cover false, K × I) :=
    ⟨fun z => (⟨z.val.1, z.property⟩, z.val.2),
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩
  let pieces : ∀ i, C(cover i, B)
    | false => localH.comp toLocal
    | true => f.comp ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  have overlaps (x : s × I) (hk : x ∈ cover false) (ho : x ∈ cover true) :
      pieces false ⟨x, hk⟩ = pieces true ⟨x, ho⟩ := by
    let y : K := ⟨x.1, hk⟩
    have hr : 1 / 2 ≤ ‖v y‖ := le_of_not_gt fun h => by
      have hy : toCell y ∈ chartOpen := by
        change v y ∈ Metric.ball 0 (1 / 2)
        rw [Metric.mem_ball, dist_zero_right]
        exact h
      exact ho ⟨toCell y, hy, rfl⟩
    exact local_eq y x.2 (by simp only [moved, cutoff_large hr, mul_zero, zero_smul, add_zero])
  have agree (i j : Bool) (x : s × I) (hi : x ∈ cover i) (hj : x ∈ cover j) :
      pieces i ⟨x, hi⟩ = pieces j ⟨x, hj⟩ := by
    cases i <;> cases j
    · rfl
    · exact overlaps x hi hj
    · exact (overlaps x hj hi).symm
    · rfl
  obtain ⟨H, hH, _⟩ := existsUnique_continuousMap_finite_closed_cover cover closed covers pieces agree
  have fixed (x : s) (t : I) (hx : x ∉ O) : H (x, t) = f x := hH true ⟨(x, t), hx⟩
  refine ⟨q, H, hq₀, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ O
    · exact (hH false ⟨(x, 0), hOK hx⟩).trans
        (local_eq ⟨x, hOK hx⟩ 0 (by simp [moved]))
    · exact fixed x 0 hx
  · intro x t h
    exact fixed x t fun hx => by
      obtain ⟨z, hz, hzfx⟩ := hx
      have hxCell : f x ∈ e := hzfx ▸ z.property
      have hz' : ‖(chart.symm z : F)‖ < 1 / 2 := by
        change (chart.symm z : F) ∈ Metric.ball 0 (1 / 2) at hz
        simpa only [Metric.mem_ball, dist_zero_right] using hz
      have heq : z = (⟨f x, hxCell⟩ : e) := Subtype.ext hzfx
      rw [heq] at hz'
      exact (not_lt.mpr (h hxCell)) hz'
  · intro x
    by_cases hx : x ∈ O
    · rw [hH false ⟨(x, 1), hOK hx⟩]
      exact local_avoids ⟨x, hOK hx⟩
    · rw [fixed x 1 hx]
      intro heq
      have hqO : chart q ∈ chartOpen := by
        change (chart.symm (chart q) : F) ∈ Metric.ball 0 (1 / 2)
        rw [chart.symm_apply_apply, Metric.mem_ball, dist_zero_right]
        exact hq₀.trans (by norm_num)
      exact hx ⟨chart q, hqO, heq.symm⟩

variable [InnerProductSpace ℝ F]

/-- Math Workspace anchor: h-0bf9ab43f05b320a. Remove a single open cell of larger
dimension than the parameter space, relative to any subset mapped outside the cell. -/
theorem remove_open_cell (s : Set E) (hs : IsCompact s) {e : Set B} (he : IsOpen e)
    (chart : Interior F ≃ₜ e) (ψ : C(Disk F, B))
    (hchart : ∀ x : Interior F, (chart x : B) = ψ (inclusion Metric.ball_subset_closedBall x))
    (hmap : ∀ d : Disk F, ψ d ∈ e ↔ (d : F) ∈ Metric.ball 0 1)
    (f : C(s, B)) (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    (A : Set s) (hA : ∀ x ∈ A, f x ∉ e) :
    ∃ g : C(s, B), Nonempty (f.HomotopyRel g A) ∧ ∀ x, g x ∉ e := by
  have hcover : e ⊆ range ψ := by
    intro y hy
    refine ⟨inclusion Metric.ball_subset_closedBall (chart.symm ⟨y, hy⟩), ?_⟩
    rw [← hchart, chart.apply_symm_apply]
  have hinj : InjOn ψ (Subtype.val ⁻¹' Metric.ball 0 1) := by
    intro x hx y hy hxy
    let xi : Interior F := ⟨(x : F), hx⟩
    let yi : Interior F := ⟨(y : F), hy⟩
    have heq : chart xi = chart yi := Subtype.ext
      ((hchart xi).trans (hxy.trans (hchart yi).symm))
    exact Subtype.ext (congrArg (fun z : Interior F => (z : F)) (chart.injective heq))

  obtain ⟨q, H, _, hzero, hfixed, havoid⟩ := avoid_point_in_open_cell s hs he chart f hdim
  have hp (x : s) : H (x, 1) ∈ ({CellularApproximation.removedPoint ψ q} : Set B)ᶜ := by
    intro heq
    exact havoid x ((mem_singleton_iff.mp heq).trans (hchart q).symm)
  let f₁ : C(s, CellularApproximation.PuncturedSpace ψ q) :=
    ⟨fun x => ⟨H (x, 1), hp x⟩,
      (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk hp⟩
  have hA₁ (x) (hx : x ∈ A) : (f₁ x : B) ∉ e := by
    change H (x, 1) ∉ e
    rw [hfixed x 1 (fun he => (hA x hx he).elim)]
    exact hA x hx
  obtain ⟨G, gzero, gfixed, gend⟩ :=
    CellularApproximation.push_map_off_open_cell ψ he hcover hmap hinj q f₁ A hA₁
  let mid : C(s, B) :=
    ⟨fun x => (f₁ x : B), continuous_subtype_val.comp f₁.continuous⟩
  let g : C(s, B) :=
    ⟨fun x => (G (x, 1) : B),
      continuous_subtype_val.comp (G.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let first : f.HomotopyRel mid A := {
    toHomotopy := {
      toFun := fun p => H (p.2, p.1)
      continuous_toFun := H.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := hzero
      map_one_left := fun _ => rfl
    }
    prop' := fun t x hx => hfixed x t (fun he => (hA x hx he).elim)
  }
  let second : mid.HomotopyRel g A := {
    toHomotopy := {
      toFun := fun p => (G (p.2, p.1) : B)
      continuous_toFun := continuous_subtype_val.comp
        (G.continuous.comp (continuous_snd.prodMk continuous_fst))
      map_zero_left := fun x => congrArg Subtype.val (gzero x)
      map_one_left := fun _ => rfl
    }
    prop' := fun t x hx => congrArg Subtype.val (gfixed x hx t)
  }
  exact ⟨g, ⟨first.trans second⟩, gend⟩

end

end MathLibrary.AlgebraicTopology.CellularAvoidance
