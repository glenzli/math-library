import MathLibrary.Analysis.DarbouxProperties

/-!
# Finite changes and step functions

Closed cells can meet a point from either side of a cut. In one dimension
a point belongs to at most two cells of a partition.
-/

namespace MathLibrary.Analysis.Darboux

open BoxIntegral Set Finset Filter
open scoped BigOperators Classical Topology

variable {a b : ℝ} {f g : ℝ → ℝ}

private theorem card_cells_containing_le_two (P : Partition a b) (x : ℝ) :
    (P.cells.filter fun J => x ∈ closedCell J).card ≤ 2 := by
  cases P with
  | singleton _ => simp [Partition.cells]
  | ofBoxes h π hπ =>
    have hcell (J : Cell) : x ∈ closedCell J ↔ (fun _ : Fin 1 => x) ∈ Box.Icc J := by
      constructor
      · intro hx
        exact ⟨fun i => by simpa only [Fin.eq_zero i] using hx.1,
          fun i => by simpa only [Fin.eq_zero i] using hx.2⟩
      · intro hx
        exact ⟨hx.1 0, hx.2 0⟩
    simpa only [Partition.cells, hcell, Fintype.card_fin, pow_one] using
      π.card_filter_mem_Icc_le (fun _ => x)

private theorem card_cells_meeting_le (P : Partition a b) (s : Finset ℝ) :
    (P.cells.filter fun J => ∃ x ∈ s, x ∈ closedCell J).card ≤ 2 * s.card := by
  have hfilter : (P.cells.filter fun J => ∃ x ∈ s, x ∈ closedCell J) =
      s.biUnion (fun x => P.cells.filter fun J => x ∈ closedCell J) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hJ, x, hx, hcell⟩ => ⟨x, hx, hJ, hcell⟩,
      fun ⟨x, hx, hJ, hcell⟩ => ⟨hJ, x, hx, hcell⟩⟩
  rw [hfilter, Nat.mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => card_cells_containing_le_two P x)

private theorem cell_extrema_between {J : Cell} {lo hi : ℝ}
    (hf : ∀ x ∈ closedCell J, f x ∈ Icc lo hi) :
    cellInf f J ∈ Icc lo hi ∧ cellSup f J ∈ Icc lo hi := by
  have hLo : ∀ y ∈ f '' closedCell J, lo ≤ y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hf x hx).1
  have hHi : ∀ y ∈ f '' closedCell J, y ≤ hi := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hf x hx).2
  have hne := (Set.nonempty_Icc.mpr (J.lower_le_upper 0)).image f
  have hx : J.upper 0 ∈ closedCell J := ⟨J.lower_le_upper 0, le_rfl⟩
  exact ⟨⟨le_csInf hne hLo, (cellInf_le ⟨lo, hLo⟩ hx).trans (hf _ hx).2⟩,
    ⟨(hf _ hx).1.trans (le_cellSup ⟨hi, hHi⟩ hx), csSup_le hne hHi⟩⟩

private theorem weighted_sum_change_le (P : Partition a b) (s : Finset ℝ)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hmesh : ∀ J ∈ P.cells, width J ≤ δ) (changeValue : Cell → ℝ)
    (hsmall : ∀ J ∈ P.cells, |changeValue J| ≤ 2 * B)
    (hzero : ∀ J ∈ P.cells, (¬∃ x ∈ s, x ∈ closedCell J) → changeValue J = 0) :
    |∑ J ∈ P.cells, changeValue J * width J| ≤ 2 * B * ((2 * s.card : ℕ) : ℝ) * δ := by
  let bad (J : Cell) := ∃ x ∈ s, x ∈ closedCell J
  calc
    |∑ J ∈ P.cells, changeValue J * width J| ≤ ∑ J ∈ P.cells, |changeValue J * width J| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J ∈ P.cells, (if bad J then 2 * B * width J else 0) := by
      refine Finset.sum_le_sum fun J hJ => ?_
      split_ifs with hb
      · rw [abs_mul, abs_of_nonneg (width_nonneg J)]
        exact mul_le_mul_of_nonneg_right (hsmall J hJ) (width_nonneg J)
      · simp [hzero J hJ hb]
    _ = ∑ J ∈ P.cells.filter bad, 2 * B * width J := by rw [Finset.sum_filter]
    _ ≤ ∑ _J ∈ P.cells.filter bad, 2 * B * δ := by
      exact Finset.sum_le_sum fun J hJ =>
        mul_le_mul_of_nonneg_left (hmesh J (Finset.mem_filter.mp hJ).1) (by positivity)
    _ = ((P.cells.filter bad).card : ℝ) * (2 * B * δ) := by simp [nsmul_eq_mul]
    _ ≤ ((2 * s.card : ℕ) : ℝ) * (2 * B * δ) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cells_meeting_le P s) (by positivity)
    _ = 2 * B * ((2 * s.card : ℕ) : ℝ) * δ := by ring

private theorem sums_change_le (P : Partition a b) (s : Finset ℝ)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hmesh : ∀ J ∈ P.cells, width J ≤ δ)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ B) (hg : ∀ x ∈ Icc a b, |g x| ≤ B)
    (hfg : Set.EqOn f g (Icc a b \ (s : Set ℝ))) :
    |lowerSum g P - lowerSum f P| ≤ 2 * B * ((2 * s.card : ℕ) : ℝ) * δ ∧
      |upperSum g P - upperSum f P| ≤ 2 * B * ((2 * s.card : ℕ) : ℝ) * δ := by
  have hwithin (J : Cell) (hJ : J ∈ P.cells) :
      (cellInf f J ∈ Icc (-B) B ∧ cellSup f J ∈ Icc (-B) B) ∧
        (cellInf g J ∈ Icc (-B) B ∧ cellSup g J ∈ Icc (-B) B) :=
    ⟨cell_extrema_between fun x hx => abs_le.mp (hf x (P.closedCell_subset hJ hx)),
      cell_extrema_between fun x hx => abs_le.mp (hg x (P.closedCell_subset hJ hx))⟩
  have hImage (J : Cell) (hJ : J ∈ P.cells) (hNo : ¬∃ x ∈ s, x ∈ closedCell J) :
      f '' closedCell J = g '' closedCell J := by
    refine Set.EqOn.image_eq fun x hx => hfg ⟨P.closedCell_subset hJ hx, ?_⟩
    exact fun hs => hNo ⟨x, hs, hx⟩
  have hInf (J : Cell) (hJ : J ∈ P.cells) : |cellInf g J - cellInf f J| ≤ 2 * B := by
    obtain ⟨⟨hF, _⟩, ⟨hG, _⟩⟩ := hwithin J hJ
    exact abs_le.mpr ⟨by linarith [hF.2, hG.1], by linarith [hF.1, hG.2]⟩
  have hSup (J : Cell) (hJ : J ∈ P.cells) : |cellSup g J - cellSup f J| ≤ 2 * B := by
    obtain ⟨⟨_, hF⟩, ⟨_, hG⟩⟩ := hwithin J hJ
    exact abs_le.mpr ⟨by linarith [hF.2, hG.1], by linarith [hF.1, hG.2]⟩
  constructor
  · simpa only [sub_mul, Finset.sum_sub_distrib, lowerSum] using
      weighted_sum_change_le P s hB hδ hmesh (fun J => cellInf g J - cellInf f J) hInf
        (fun J hJ hNo => by simp only [cellInf, hImage J hJ hNo, sub_self])
  · simpa only [sub_mul, Finset.sum_sub_distrib, upperSum] using
      weighted_sum_change_le P s hB hδ hmesh (fun J => cellSup g J - cellSup f J) hSup
        (fun J hJ hNo => by simp only [cellSup, hImage J hJ hNo, sub_self])

private theorem exists_common_abs_bound (hf : IntegrableOn f a b) (s : Finset ℝ)
    (hfg : Set.EqOn f g (Icc a b \ (s : Set ℝ))) :
    ∃ B ≥ (0 : ℝ), (∀ x ∈ Icc a b, |f x| ≤ B) ∧ ∀ x ∈ Icc a b, |g x| ≤ B := by
  let S := f '' Icc a b ∪ g '' (s : Set ℝ)
  have hsub : g '' Icc a b ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hs : x ∈ s
    · exact Or.inr (mem_image_of_mem g hs)
    · exact Or.inl ⟨x, hx, hfg ⟨hx, hs⟩⟩
  have hfin := s.finite_toSet.image g
  obtain ⟨m, hm⟩ : BddBelow S := hf.2.1.union hfin.bddBelow
  obtain ⟨M, hM⟩ : BddAbove S := hf.2.2.1.union hfin.bddAbove
  let B := max |m| |M|
  have hAbs (t : ℝ) (ht : t ∈ S) : |t| ≤ B := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left |m| |M|)).trans ((neg_abs_le m).trans (hm ht)),
      (hM ht).trans ((le_abs_self M).trans (le_max_right _ _))⟩
  exact ⟨B, (abs_nonneg m).trans (le_max_left _ _),
    fun x hx => hAbs _ (Or.inl (mem_image_of_mem f hx)),
    fun x hx => hAbs _ (hsub (mem_image_of_mem g hx))⟩

/-- Changing a Darboux integrable function on a finite set preserves both
integrability and the integral. -/
theorem integrableOn_congr_off_finset (hf : IntegrableOn f a b) (s : Finset ℝ)
    (hfg : Set.EqOn f g (Icc a b \ (s : Set ℝ))) :
    IntegrableOn g a b ∧ lowerIntegral g a b = lowerIntegral f a b := by
  obtain ⟨B, hB, hF, hG⟩ := exists_common_abs_bound hf s hfg
  have hgl : BddBelow (g '' Icc a b) := ⟨-B, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hG x hx)).1⟩
  have hgu : BddAbove (g '' Icc a b) := ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hG x hx)).2⟩
  have approx (ε : ℝ) (hε : 0 < ε) : ∃ R : Partition a b,
      upperSum f R - lowerSum f R < ε / 2 ∧
        |lowerSum g R - lowerSum f R| < ε / 4 ∧ |upperSum g R - upperSum f R| < ε / 4 := by
    let C := 2 * B * ((2 * s.card : ℕ) : ℝ)
    let δ := ε / (4 * (C + 1))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hd : 0 < 4 * (C + 1) := by positivity
    have hδ : 0 < δ := div_pos hε hd
    have hprod : δ * (4 * (C + 1)) = ε := div_mul_cancel₀ _ hd.ne'
    have hsmall : C * δ < ε / 4 := by nlinarith
    obtain ⟨P, hp⟩ := (integrableOn_iff_exists_partition hf.1 hf.2.1 hf.2.2.1).mp hf
      (ε / 2) (by positivity)
    obtain ⟨Q, hq⟩ := exists_fine_partition hf.1 hδ
    obtain ⟨R, hrp, hrq⟩ := P.common_refinement Q
    have hR (J : Cell) (hJ : J ∈ R.cells) : width J ≤ δ := by
      obtain ⟨K, hK, hJK⟩ := hrq J hJ
      have hwidth : width J ≤ width K :=
        sub_le_sub (Box.monotone_upper hJK 0) (Box.antitone_lower hJK 0)
      exact hwidth.trans (hq K hK).le
    obtain ⟨hl, _, hu⟩ := sums_of_refinement P R hrp hf.2.1 hf.2.2.1
    obtain ⟨hL, hU⟩ := sums_change_le R s hB hδ.le hR hF hG hfg
    exact ⟨R, by linarith, hL.trans_lt hsmall, hU.trans_lt hsmall⟩
  have hg : IntegrableOn g a b := (integrableOn_iff_exists_partition hf.1 hgl hgu).mpr (by
    intro ε hε
    obtain ⟨R, hgap, hL, hU⟩ := approx ε hε
    exact ⟨R, by linarith [(abs_lt.mp hL).1, (abs_lt.mp hU).2]⟩)
  refine ⟨hg, ?_⟩
  by_contra hne
  let d := lowerIntegral g a b - lowerIntegral f a b
  have hp : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨R, hGap, hL, hU⟩ := approx |d| hp
  obtain ⟨hfl, _, hfu⟩ := integrals_between_sums R hf.2.1 hf.2.2.1
  obtain ⟨hgl', _, hgu'⟩ := integrals_between_sums R hg.2.1 hg.2.2.1
  rw [← hf.2.2.2] at hfu
  rw [← hg.2.2.2] at hgu'
  have hlt : |d| < |d| := abs_lt.mpr
    ⟨by dsimp [d]; linarith [(abs_lt.mp hL).1],
      by dsimp [d]; linarith [(abs_lt.mp hU).2]⟩
  exact (lt_irrefl _) hlt

/-- A step function is constant on each open cell of some partition.
Its values at division points are unrestricted. -/
def IsStepOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ (P : Partition a b) (k : Cell → ℝ),
    ∀ J ∈ P.cells, ∀ x ∈ Ioo (J.lower 0) (J.upper 0), f x = k J

private theorem mem_points_or_open_cell (P : Partition a b) {x : ℝ} (hx : x ∈ Icc a b) :
    x ∈ P.points ∨ ∃ J ∈ P.cells, x ∈ Ioo (J.lower 0) (J.upper 0) := by
  rcases hx.1.eq_or_lt with hxeq | hax
  · subst x
    exact Or.inl P.left_mem_points
  · cases P with
    | singleton heq => exact (hax.not_ge (hx.2.trans heq.ge)).elim
    | ofBoxes h π hπ =>
      have hmem : (fun _ : Fin 1 => x) ∈ intervalBox h := fun _ => ⟨hax, hx.2⟩
      obtain ⟨J, hJ, hxJ⟩ := hπ _ hmem
      have hxJ' : x ∈ Ioc (J.lower 0) (J.upper 0) := hxJ 0
      rcases hxJ'.2.lt_or_eq with hlt | heq
      · exact Or.inr ⟨J, hJ, hxJ'.1, hlt⟩
      · exact Or.inl (heq.symm ▸ (Partition.ofBoxes h π hπ).upper_mem_points hJ)

theorem IsStepOn.finite_image (hf : IsStepOn f a b) : (f '' Icc a b).Finite := by
  obtain ⟨P, k, hk⟩ := hf
  refine ((P.points.image f ∪ P.cells.image k) : Finset ℝ).finite_toSet.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases mem_points_or_open_cell P hx with hp | ⟨J, hJ, hcell⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
  · rw [hk J hJ x hcell]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hJ)

private theorem integrableOn_and_sum_of_cells (P : Partition a b)
    (hCells : ∀ J ∈ P.cells, IntegrableOn f (J.lower 0) (J.upper 0)) :
    IntegrableOn f a b ∧
      (∑ J ∈ P.cells, lowerIntegral f (J.lower 0) (J.upper 0)) = lowerIntegral f a b := by
  have H (n : ℕ) : ∀ (a b : ℝ) (P : Partition a b), P.points.card = n →
      (∀ J ∈ P.cells, IntegrableOn f (J.lower 0) (J.upper 0)) →
      IntegrableOn f a b ∧
        (∑ J ∈ P.cells, lowerIntegral f (J.lower 0) (J.upper 0)) = lowerIntegral f a b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b P hcard hCells
      rcases P.endpoints_ordered.lt_or_eq with hab | heq
      · by_cases hcut : ∃ c ∈ P.points, c ∈ Ioo a b
        · obtain ⟨c, hc, hcI⟩ := hcut
          obtain ⟨P₁, P₂, hpoints⟩ := P.exists_split hc
          have hsplit := P₁.cells_of_union_points P₂ P hpoints
          have hsub₁ : P₁.points ⊂ P.points := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · rw [hpoints]
              exact fun _ hx => Finset.mem_union_left _ hx
            · intro h
              have hb₁ : b ∈ P₁.points := h.symm ▸ P.right_mem_points
              exact hcI.2.not_ge (P₁.points_subset hb₁).2
          have hsub₂ : P₂.points ⊂ P.points := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · rw [hpoints]
              exact fun _ hx => Finset.mem_union_right _ hx
            · intro h
              have ha₂ : a ∈ P₂.points := h.symm ▸ P.left_mem_points
              exact hcI.1.not_ge (P₂.points_subset ha₂).1
          obtain ⟨hl, hsuml⟩ := ih _ ((Finset.card_lt_card hsub₁).trans_eq hcard) a c P₁ rfl
            (fun J hJ => hCells J (hsplit.symm ▸ Finset.mem_union_left _ hJ))
          obtain ⟨hr, hsumr⟩ := ih _ ((Finset.card_lt_card hsub₂).trans_eq hcard) c b P₂ rfl
            (fun J hJ => hCells J (hsplit.symm ▸ Finset.mem_union_right _ hJ))
          have hint := (integrableOn_split_iff hcI.1.le hcI.2.le).mpr ⟨hl, hr⟩
          refine ⟨hint, ?_⟩
          rw [hsplit, Finset.sum_union (P₁.disjoint_cells P₂), hsuml, hsumr,
            lowerIntegral_add_of_le hint hcI.1.le hcI.2.le]
        · have hJ : intervalBox hab ∈ P.cells := by
            refine (P.mem_cells_iff (intervalBox hab)).mpr
              ⟨P.left_mem_points, P.right_mem_points, fun x hx h => hcut ⟨x, hx, h⟩⟩
          have hsingle : P.cells = {intervalBox hab} := by
            ext K
            rw [Finset.mem_singleton]
            refine ⟨fun hK => ?_, fun h => h.symm ▸ hJ⟩
            cases P with
            | singleton h => exact (hab.ne h).elim
            | ofBoxes h π _ => exact π.eq_of_le hK hJ (π.le_of_mem hK)
          exact ⟨hCells _ hJ, by rw [hsingle, Finset.sum_singleton]; rfl⟩
      · subst b
        have hEmpty : P.cells = ∅ := by
          cases P with
          | singleton _ => rfl
          | ofBoxes h _ _ => exact ((lt_irrefl _) h).elim
        obtain ⟨hint, hzero, _⟩ := integrableOn_singleton f a
        exact ⟨hint, by simp [hEmpty, hzero]⟩
  exact H _ a b P rfl hCells

/-- For any step representation, the integral is the sum of the open-cell
values times the lengths, regardless of the values at division points. -/
theorem integrableOn_step_of_partition (P : Partition a b) (k : Cell → ℝ)
    (hk : ∀ J ∈ P.cells, ∀ x ∈ Ioo (J.lower 0) (J.upper 0), f x = k J) :
    IntegrableOn f a b ∧ lowerIntegral f a b = ∑ J ∈ P.cells, k J * width J := by
  have hCell (J : Cell) (hJ : J ∈ P.cells) :
      IntegrableOn f (J.lower 0) (J.upper 0) ∧
        lowerIntegral f (J.lower 0) (J.upper 0) = k J * width J := by
    let edges : Finset ℝ := {J.lower 0, J.upper 0}
    have hEq : EqOn (fun _ => k J) f (closedCell J \ (edges : Set ℝ)) := by
      intro x hx
      have hxlo : x ≠ J.lower 0 := fun h => hx.2 (by simp [edges, h])
      have hxhi : x ≠ J.upper 0 := fun h => hx.2 (by simp [edges, h])
      exact (hk J hJ x ⟨hx.1.1.lt_of_ne hxlo.symm, hx.1.2.lt_of_ne hxhi⟩).symm
    have hConst := integrableOn_of_continuousOn (f := fun _ => k J) (J.lower_le_upper 0)
      continuousOn_const
    obtain ⟨hf, hInt⟩ := integrableOn_congr_off_finset hConst edges hEq
    rw [← orientedIntegral_of_le (f := fun _ => k J) (J.lower_le_upper 0), orientedIntegral_const] at hInt
    exact ⟨hf, hInt⟩
  obtain ⟨hf, hsum⟩ := integrableOn_and_sum_of_cells P (fun J hJ => (hCell J hJ).1)
  exact ⟨hf, hsum.symm.trans (Finset.sum_congr rfl fun J hJ => (hCell J hJ).2)⟩

theorem orientedIntegral_indicator_singleton (p : ℝ) (hab : a ≤ b) :
    IntegrableOn (({p} : Set ℝ).indicator fun _ => (1 : ℝ)) a b ∧
      orientedIntegral (({p} : Set ℝ).indicator fun _ => (1 : ℝ)) a b = 0 := by
  have hEq : EqOn (fun _ => (0 : ℝ)) (({p} : Set ℝ).indicator fun _ => 1)
      (Icc a b \ (({p} : Finset ℝ) : Set ℝ)) := by
    intro x hx
    have hn : x ∉ ({p} : Set ℝ) := by simpa only [Finset.coe_singleton] using hx.2
    simp [Set.indicator_of_notMem hn]
  have hzero := integrableOn_of_continuousOn (f := fun _ => (0 : ℝ)) hab continuousOn_const
  obtain ⟨hint, hval⟩ := integrableOn_congr_off_finset hzero {p} hEq
  rw [← orientedIntegral_of_le hab, ← orientedIntegral_of_le hab, orientedIntegral_const, zero_mul]
    at hval
  exact ⟨hint, hval⟩

/-- A single nonzero value can be a discontinuity of the integrand while the
primitive still has derivative zero at that point. -/
theorem midpoint_indicator_primitive :
    let k := ({(1 / 2 : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ))
    IntegrableOn k 0 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, orientedIntegral k 0 x = 0) ∧
      HasDerivAt (fun x => orientedIntegral k 0 x) 0 (1 / 2) ∧ (0 : ℝ) ≠ k (1 / 2) := by
  let k := ({(1 / 2 : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ))
  change IntegrableOn k 0 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, orientedIntegral k 0 x = 0) ∧
    HasDerivAt (fun x => orientedIntegral k 0 x) 0 (1 / 2) ∧ (0 : ℝ) ≠ k (1 / 2)
  have hI : IntegrableOn k 0 1 := (orientedIntegral_indicator_singleton _ zero_le_one).1
  have hzero (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : orientedIntegral k 0 x = 0 :=
    (orientedIntegral_indicator_singleton _ hx.1).2
  have heq : (fun x => orientedIntegral k 0 x) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => 0 := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    exact hzero x hx
  exact ⟨hI, hzero, (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq,
    by simp [k]⟩

/-- The primitive of the indicator of the positive half-line has distinct
left and right derivatives at zero. -/
theorem positive_indicator_primitive :
    let j := (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))
    IntegrableOn j (-1) 1 ∧ (∀ x : ℝ, orientedIntegral j 0 x = max x 0) ∧
      HasDerivWithinAt (fun x => orientedIntegral j 0 x) 0 (Iic 0) 0 ∧
      HasDerivWithinAt (fun x => orientedIntegral j 0 x) 1 (Ici 0) 0 ∧
      ¬DifferentiableAt ℝ (fun x => orientedIntegral j 0 x) 0 := by
  let j := (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))
  change IntegrableOn j (-1) 1 ∧ (∀ x : ℝ, orientedIntegral j 0 x = max x 0) ∧
    HasDerivWithinAt (fun x => orientedIntegral j 0 x) 0 (Iic 0) 0 ∧
    HasDerivWithinAt (fun x => orientedIntegral j 0 x) 1 (Ici 0) 0 ∧
    ¬DifferentiableAt ℝ (fun x => orientedIntegral j 0 x) 0
  have hleft (x : ℝ) (hx : x ≤ 0) : IntegrableOn j x 0 ∧ orientedIntegral j x 0 = 0 := by
    have hEq : EqOn (fun _ => (0 : ℝ)) j (Icc x 0 \ ((∅ : Finset ℝ) : Set ℝ)) := by
      intro t ht
      have h : t ∉ Ioi (0 : ℝ) := not_lt.mpr ht.1.2
      simp only [j, Set.indicator_of_notMem h]
    have hConst := integrableOn_of_continuousOn (f := fun _ => (0 : ℝ)) hx continuousOn_const
    obtain ⟨hI, hval⟩ := integrableOn_congr_off_finset hConst ∅ hEq
    rw [← orientedIntegral_of_le hx, ← orientedIntegral_of_le hx, orientedIntegral_const, zero_mul]
      at hval
    exact ⟨hI, hval⟩
  have hright (x : ℝ) (hx : 0 ≤ x) : IntegrableOn j 0 x ∧ orientedIntegral j 0 x = x := by
    have hEq : EqOn (fun _ => (1 : ℝ)) j (Icc 0 x \ (({0} : Finset ℝ) : Set ℝ)) := by
      intro t ht
      have hne : t ≠ 0 := by simpa using ht.2
      have hpos : t ∈ Ioi (0 : ℝ) := ht.1.1.lt_of_ne hne.symm
      simp only [j, Set.indicator_of_mem hpos]
    have hConst := integrableOn_of_continuousOn (f := fun _ => (1 : ℝ)) hx continuousOn_const
    obtain ⟨hI, hval⟩ := integrableOn_congr_off_finset hConst {0} hEq
    rw [← orientedIntegral_of_le hx, ← orientedIntegral_of_le hx, orientedIntegral_const,
      sub_zero, one_mul] at hval
    exact ⟨hI, hval⟩
  have hI : IntegrableOn j (-1) 1 := (integrableOn_split_iff (c := 0) (by norm_num) (by norm_num)).mpr
    ⟨(hleft _ (by norm_num)).1, (hright _ (by norm_num)).1⟩
  have hF (x : ℝ) : orientedIntegral j 0 x = max x 0 := by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, orientedIntegral_symm j x 0, (hleft x hx).2, neg_zero]
    · rw [max_eq_left hx, (hright x hx).2]
  have hLl : (fun x => orientedIntegral j 0 x) =ᶠ[𝓝[Iic (0 : ℝ)] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hF x).trans (max_eq_right hx)
  have hLr : (fun x => orientedIntegral j 0 x) =ᶠ[𝓝[Ici (0 : ℝ)] 0] id := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hF x).trans (max_eq_left hx)
  have hdL := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    hLl (by simp)
  have hdR := (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem hLr (by simp)
  refine ⟨hI, hF, hdL, hdR, ?_⟩
  intro hD
  apply (zero_ne_one : (0 : ℝ) ≠ 1)
  have hl := UniqueDiffWithinAt.eq_deriv (Iic (0 : ℝ)) (uniqueDiffWithinAt_Iic _) hdL
    hD.hasDerivAt.hasDerivWithinAt
  have hr := UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici _) hdR
    hD.hasDerivAt.hasDerivWithinAt
  exact hl.trans hr.symm

end MathLibrary.Analysis.Darboux
