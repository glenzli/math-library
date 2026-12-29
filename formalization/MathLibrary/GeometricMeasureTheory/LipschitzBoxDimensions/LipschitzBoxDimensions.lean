import MathLibrary.GeometricMeasureTheory.GeometricScales.BoxGeometricScales
import MathLibrary.GeometricMeasureTheory.LipschitzBoxDimensions.LipschitzBoxCover
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace MathLibrary.GeometricMeasureTheory

open Set Metric Bornology Filter Function
open scoped Topology

private theorem lipschitz_image_isBounded {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) {E : Set X} (hE : IsBounded E) (hne : E.Nonempty) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) ≤ L * dist x y) : IsBounded (f '' E) := by
  obtain ⟨x0,hx0⟩ := hne
  refine (isBounded_iff_subset_closedBall (f x0)).2 ⟨L * diam E,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact mem_closedBall.2 ((hf x hx x0 hx0).trans
    (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hE hx hx0) hL))

private theorem positive_lipschitz_image_boxDimensions {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsBounded E) (hne : E.Nonempty)
    {L : ℝ} (hL : 0 < L) (hf : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) ≤ L * dist x y) :
    lowerBoxDimension (f '' E) ≤ lowerBoxDimension E ∧
    upperBoxDimension (f '' E) ≤ upperBoxDimension E := by
  let F := f '' E
  have hF : IsBounded F := lipschitz_image_isBounded f hE hne hL.le hf
  have hnF : F.Nonempty := hne.image f
  let a : ℝ := 2
  have ha : 1 < a := by norm_num [a]
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt L ha
  let u := sampledCoveringExponent a (fun r => diameterCoveringNumber r E)
  let v := sampledCoveringExponent a (fun r => diameterCoveringNumber r F)
  let uShift (j : ℕ) := u (j+k)
  let err (j : ℕ) := uShift j * ((k : ℝ)/j)
  have hU : ∀ᶠ j : ℕ in atTop, 0 ≤ u j ∧ u j ≤ (n : ℝ)+1 :=
    euclidean_sampledDiameterExponent_eventually_interval hn ha hE hne
  have hV : ∀ᶠ j : ℕ in atTop, 0 ≤ v j ∧ v j ≤ (m : ℝ)+1 :=
    euclidean_sampledDiameterExponent_eventually_interval hm ha hF hnF
  have hShift : ∀ᶠ j : ℕ in atTop, 0 ≤ uShift j ∧ uShift j ≤ (n : ℝ)+1 :=
    (tendsto_add_atTop_nat k).eventually hU
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hZero := tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)
    have hUpper : Tendsto (fun j : ℕ => ((n : ℝ)+1) * ((k : ℝ)/j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hZero.const_mul ((n : ℝ)+1)
    refine tendsto_const_nhds.squeeze' hUpper ?_ ?_
    · filter_upwards [hShift] with j hj
      exact mul_nonneg hj.1 (by positivity)
    · filter_upwards [hShift] with j hj
      exact mul_le_mul_of_nonneg_right hj.2 (by positivity)
  have hCompare : ∀ᶠ j : ℕ in atTop, v j ≤ uShift j + err j := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hrs (i : ℕ) : 0 < geometricBoxScale a i := pow_pos (inv_pos.mpr ha0) i
    have hScale : L*geometricBoxScale a (j+k) ≤ geometricBoxScale a j := by
      have hFactor : L*(a ^ k)⁻¹ ≤ 1 :=
        (mul_inv_le_iff₀ (pow_pos ha0 _)).2 (by simpa only [one_mul] using hk.le)
      rw [geometricBoxScale,geometricBoxScale,pow_add,inv_pow a k]
      calc
        L * (a⁻¹ ^ j * (a ^ k)⁻¹) = a⁻¹ ^ j * (L*(a ^ k)⁻¹) := by ring
        _ ≤ a⁻¹ ^ j * 1 := mul_le_mul_of_nonneg_left hFactor (by positivity)
        _ = a⁻¹ ^ j := mul_one _
    have hTB : TotallyBounded E := hE.isCompact_closure.totallyBounded.subset subset_closure
    have hTF : TotallyBounded F := hF.isCompact_closure.totallyBounded.subset subset_closure
    have hN : diameterCoveringNumber (geometricBoxScale a j) F ≤
        diameterCoveringNumber (geometricBoxScale a (j+k)) E :=
      (diameterCoveringNumber_antitone_scale (mul_pos hL (hrs _)) hScale hTF).trans
        (diameterCoveringNumber_image_le_of_lipschitzOn f hTB hne hL.le (hrs _) hf)
    have hPosF : (0 : ℝ) < diameterCoveringNumber (geometricBoxScale a j) F := by
      exact_mod_cast diameterCoveringNumber_pos (hrs _) hTF hnF
    have hNReal : (diameterCoveringNumber (geometricBoxScale a j) F : ℝ) ≤
        (diameterCoveringNumber (geometricBoxScale a (j+k)) E : ℝ) := by exact_mod_cast hN
    have hLog := Real.log_le_log hPosF hNReal
    have hLogA := Real.log_pos ha
    have hNlog : 0 < (j : ℝ) * Real.log a := mul_pos hjR hLogA
    refine (div_le_div_of_nonneg_right hLog hNlog.le).trans_eq ?_
    dsimp only [uShift,err,u,sampledCoveringExponent]
    push_cast
    have hjk : (j : ℝ)+(k : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hjR (Nat.cast_nonneg k)).ne'
    field_simp [hjR.ne',hLogA.ne',hjk]
  have huBelow := isBoundedUnder_of_eventually_ge (hShift.mono fun _ h => h.1)
  have huAbove := isBoundedUnder_of_eventually_le (hShift.mono fun _ h => h.2)
  have hvBelow := isBoundedUnder_of_eventually_ge (hV.mono fun _ h => h.1)
  have hvAbove := isBoundedUnder_of_eventually_le (hV.mono fun _ h => h.2)
  have heAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) err :=
    (isBounded_le_nhds (0 : ℝ)).mono hErr
  have heBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) err :=
    (isBounded_ge_nhds (0 : ℝ)).mono hErr
  have hErrEventually : ∀ᶠ j : ℕ in atTop, err j ≤ 1 :=
    (hErr.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h => (mem_Iio.1 h).le
  have hSumAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (uShift + err) :=
    isBoundedUnder_of_eventually_le ((hShift.and hErrEventually).mono
      fun _ h => add_le_add h.1.2 h.2)
  have hlu : liminf (uShift + err) atTop ≤ liminf uShift atTop := by
    simpa only [add_comm err uShift,hErr.limsup_eq,zero_add] using
      liminf_add_le (u := err) (v := uShift) heBelow heAbove huBelow huAbove.isCoboundedUnder_ge
  have huu : limsup (uShift + err) atTop ≤ limsup uShift atTop := by
    simpa only [hErr.limsup_eq,add_zero] using
      limsup_add_le huBelow huAbove heBelow.isCoboundedUnder_le heAbove
  obtain ⟨hLowerE,hUpperE⟩ := euclidean_boxDimensions_eq_geometric_diameterCount hn ha hE hne
  obtain ⟨hLowerF,hUpperF⟩ := euclidean_boxDimensions_eq_geometric_diameterCount hm ha hF hnF
  constructor
  · rw [hLowerF,hLowerE]
    exact (liminf_le_liminf hCompare hvBelow hSumAbove.isCoboundedUnder_ge).trans
      (hlu.trans_eq (liminf_nat_add u k))
  · rw [hUpperF,hUpperE]
    exact (limsup_le_limsup hCompare hvBelow.isCoboundedUnder_le hSumAbove).trans
      (huu.trans_eq (limsup_nat_add u k))

/-- Both actual box dimensions can only decrease under the stated
Lipschitz estimate on a nonempty bounded Euclidean subset.

Math Workspace anchor: h-7ed438c766002822
-/
theorem lipschitz_image_boxDimensions_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsBounded E) (hne : E.Nonempty)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) ≤ L * dist x y) :
    lowerBoxDimension (f '' E) ≤ lowerBoxDimension E ∧
    upperBoxDimension (f '' E) ≤ upperBoxDimension E := by
  rcases eq_or_lt_of_le hL with hZero|hPos
  · obtain ⟨x0,hx0⟩ := hne
    have hImage : f '' E = {f x0} := by
      apply Subset.antisymm
      · rintro y ⟨x,hx,rfl⟩
        have h := hf x hx x0 hx0
        rw [← hZero,zero_mul] at h
        exact dist_eq_zero.1 (le_antisymm h dist_nonneg)
      · rw [singleton_subset_iff]
        exact ⟨x0,hx0,rfl⟩
    rw [hImage]
    obtain ⟨hLower,hUpper⟩ := hasBoxDimension_zero_of_finite
      (finite_singleton (f x0)) (singleton_nonempty (f x0))
    obtain ⟨hE0,hEE,_⟩ := euclidean_boxDimensions_bounds hn hE ⟨x0,hx0⟩
    rw [hLower,hUpper]
    exact ⟨hE0,hE0.trans hEE⟩
  · exact positive_lipschitz_image_boxDimensions hn hm f hE hne hPos hf

/-- An additional positive lower distance factor preserves both box dimensions.

Math Workspace anchor: h-7ed438c766002822
-/
theorem bilipschitz_image_boxDimensions_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsBounded E) (hne : E.Nonempty)
    {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    (hf : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) ≤ L * dist x y)
    (hLower : ∀ x ∈ E, ∀ y ∈ E, c * dist x y ≤ dist (f x) (f y)) :
    lowerBoxDimension (f '' E) = lowerBoxDimension E ∧
    upperBoxDimension (f '' E) = upperBoxDimension E := by
  let g := invFunOn f E
  have hInj : InjOn f E := by
    intro x hx y hy hxy
    have h := hLower x hx y hy
    rw [hxy,dist_self] at h
    exact dist_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h hc) dist_nonneg)
  have hInv : LeftInvOn g f E := hInj.leftInvOn_invFunOn
  have hG : ∀ x ∈ f '' E, ∀ y ∈ f '' E, dist (g x) (g y) ≤ c⁻¹ * dist x y := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hInv hx,hInv hy,← div_eq_inv_mul]
    exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hLower x hx y hy)
  have hImage : g '' (f '' E) = E := hInv.image_image
  have hBack := lipschitz_image_boxDimensions_le hm hn g (lipschitz_image_isBounded f hE hne hL hf)
    (hne.image f) (inv_nonneg.mpr hc.le) hG
  rw [hImage] at hBack
  have hForward := lipschitz_image_boxDimensions_le hn hm f hE hne hL hf
  exact ⟨le_antisymm hForward.1 hBack.1,le_antisymm hForward.2 hBack.2⟩

end MathLibrary.GeometricMeasureTheory
