import MathLibrary.Analysis.DarbouxStep

/-!
# Examples for the Darboux integral

A step function may take an exceptional value at a cut. A countable set of
reciprocals can also give a Darboux integrable indicator by concentrating
all but finitely many exceptional values near zero.
-/

namespace MathLibrary.Analysis.Darboux

open BoxIntegral Set Finset
open scoped BigOperators Classical

private def fullPartition {a b : ℝ} (hab : a < b) : Partition a b :=
  .ofBoxes hab ⊤ (Prepartition.isPartitionTop _)

private theorem fullPartition_cells {a b : ℝ} (hab : a < b) :
    (fullPartition hab).cells = {intervalBox hab} :=
  Prepartition.top_boxes

private theorem fullPartition_points {a b : ℝ} (hab : a < b) :
    (fullPartition hab).points = {a, b} := by
  simp [Partition.points, fullPartition_cells, intervalBox]

private theorem exists_partition_three_points {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    ∃ P : Partition a b, P.points = {a, c, b} ∧ P.cells = {intervalBox hac, intervalBox hcb} := by
  obtain ⟨P, hP⟩ := (fullPartition hac).exists_join (fullPartition hcb)
  refine ⟨P, ?_, ?_⟩
  · ext x
    simp only [hP, fullPartition_points, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [(fullPartition hac).cells_of_union_points (fullPartition hcb) P hP, fullPartition_cells,
      fullPartition_cells, Finset.singleton_union]

private theorem extrema_of_attained_bounds {f : ℝ → ℝ} {J : Cell} {lo hi : ℝ}
    (hf : ∀ x ∈ closedCell J, f x ∈ Icc lo hi)
    (hlo : ∃ x ∈ closedCell J, f x = lo) (hhi : ∃ x ∈ closedCell J, f x = hi) :
    cellInf f J = lo ∧ cellSup f J = hi := by
  obtain ⟨s, hs, hslo⟩ := hlo
  obtain ⟨t, ht, hthi⟩ := hhi
  have hl : ∀ y ∈ f '' closedCell J, lo ≤ y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hf x hx).1
  have hu : ∀ y ∈ f '' closedCell J, y ≤ hi := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hf x hx).2
  exact ⟨le_antisymm (hslo ▸ cellInf_le ⟨lo, hl⟩ hs) (le_csInf ⟨f s, mem_image_of_mem f hs⟩ hl),
    le_antisymm (csSup_le ⟨f t, mem_image_of_mem f ht⟩ hu) (hthi ▸ le_cellSup ⟨hi, hu⟩ ht)⟩

/-- The step function with its value raised at the common division point. -/
noncomputable def raisedCutStep (x : ℝ) : ℝ :=
  if x < 1 then 1 else if x = 1 then 5 else 3

theorem raisedCutStep_integral_and_sums :
    IntegrableOn raisedCutStep 0 2 ∧ lowerIntegral raisedCutStep 0 2 = 4 ∧
      ∃ P : Partition 0 2, P.points = {0, 1, 2} ∧
        lowerSum raisedCutStep P = 4 ∧ upperSum raisedCutStep P = 10 := by
  have h₁ : (0 : ℝ) < 1 := by norm_num
  have h₂ : (1 : ℝ) < 2 := by norm_num
  let J₁ := intervalBox h₁
  let J₂ := intervalBox h₂
  obtain ⟨P, hPoints, hCells⟩ := exists_partition_three_points h₁ h₂
  change P.cells = {J₁, J₂} at hCells
  have hne : J₁ ≠ J₂ := by
    intro h
    have hlow := congrArg (fun J : Cell => J.lower 0) h
    norm_num [J₁, J₂, intervalBox] at hlow
  have hCard : J₁ ∉ ({J₂} : Finset Cell) := by simpa only [Finset.mem_singleton] using hne
  let k (J : Cell) : ℝ := if J = J₁ then 1 else 3
  have hk (J : Cell) (hJ : J ∈ P.cells) (x : ℝ) (hx : x ∈ Ioo (J.lower 0) (J.upper 0)) :
      raisedCutStep x = k J := by
    rw [hCells, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl
    · exact (if_pos (show x < 1 from hx.2)).trans (if_pos rfl).symm
    · have h : 1 < x := hx.1
      simp [raisedCutStep, k, h.not_gt, h.ne', hne.symm]
  obtain ⟨hI, hval⟩ := integrableOn_step_of_partition P k hk
  have hleft : cellInf raisedCutStep J₁ = 1 ∧ cellSup raisedCutStep J₁ = 5 := by
    refine extrema_of_attained_bounds ?_ ⟨0, by norm_num [closedCell, J₁, intervalBox],
      by norm_num [raisedCutStep]⟩ ⟨1, by norm_num [closedCell, J₁, intervalBox],
        by norm_num [raisedCutStep]⟩
    intro x hx
    change x ∈ Icc (0 : ℝ) 1 at hx
    rcases hx.2.lt_or_eq with hxlt | rfl
    · norm_num [raisedCutStep, hxlt]
    · norm_num [raisedCutStep]
  have hright : cellInf raisedCutStep J₂ = 3 ∧ cellSup raisedCutStep J₂ = 5 := by
    refine extrema_of_attained_bounds ?_ ⟨2, by norm_num [closedCell, J₂, intervalBox],
      by norm_num [raisedCutStep]⟩ ⟨1, by norm_num [closedCell, J₂, intervalBox],
        by norm_num [raisedCutStep]⟩
    intro x hx
    change x ∈ Icc (1 : ℝ) 2 at hx
    rcases hx.1.lt_or_eq with hxlt | hxeq
    · norm_num [raisedCutStep, hxlt.not_gt, hxlt.ne']
    · subst x
      norm_num [raisedCutStep]
  refine ⟨hI, ?_, P, hPoints, ?_, ?_⟩
  · rw [hval, hCells, Finset.sum_insert hCard, Finset.sum_singleton]
    simp only [k, if_pos rfl, if_neg hne.symm]
    norm_num [width, J₁, J₂, intervalBox]
  · rw [lowerSum, hCells, Finset.sum_insert hCard, Finset.sum_singleton, hleft.1, hright.1]
    norm_num [width, J₁, J₂, intervalBox]
  · rw [upperSum, hCells, Finset.sum_insert hCard, Finset.sum_singleton, hleft.2, hright.2]
    norm_num [width, J₁, J₂, intervalBox]

/-- The reciprocals of the positive natural numbers. -/
def reciprocalSet : Set ℝ :=
  Set.range fun n : ℕ => 1 / ((n : ℝ) + 1)

theorem reciprocalSet_infinite : reciprocalSet.Infinite := by
  apply Set.infinite_range_of_injective
  intro n m hnm
  have h := congrArg (fun x : ℝ => x⁻¹) hnm
  simp only [one_div, inv_inv, add_left_inj] at h
  exact_mod_cast h

theorem reciprocalSet_inter_Ici_finite {c : ℝ} (hc : 0 < c) :
    (reciprocalSet ∩ Ici c).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  refine ((Finset.range N).finite_toSet.image (fun n : ℕ => 1 / ((n : ℝ) + 1))).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hb : (n : ℝ) + 1 ≤ 1 / c := by
    refine (le_div_iff₀ hc).mpr ?_
    have hh := (le_div_iff₀ hpos).mp hn
    linarith
  have hnN : (n : ℝ) < N := by linarith
  exact ⟨n, Finset.mem_range.mpr (by exact_mod_cast hnN), rfl⟩

noncomputable def reciprocalIndicator : ℝ → ℝ :=
  reciprocalSet.indicator (fun _ => 1)

theorem reciprocalIndicator_bounds (x : ℝ) : reciprocalIndicator x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : x ∈ reciprocalSet <;> simp [reciprocalIndicator, h]

theorem reciprocalIndicator_zero_between_half_and_one :
    EqOn reciprocalIndicator (fun _ => 0) (Ioo (1 / 2 : ℝ) 1) := by
  intro x hx
  have hn : x ∉ reciprocalSet := by
    rintro ⟨n, rfl⟩
    cases n with
    | zero => norm_num at hx
    | succ n =>
      have hpos : 0 < (n.succ : ℝ) + 1 := by positivity
      have hlt := (lt_div_iff₀ hpos).mp hx.1
      have hnonneg : 0 ≤ (n : ℝ) := by positivity
      rw [Nat.cast_succ] at hlt
      linarith
  simp [reciprocalIndicator, hn]

private theorem reciprocalIndicator_truncation {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    IntegrableOn reciprocalIndicator c 1 ∧ lowerIntegral reciprocalIndicator c 1 = 0 := by
  let s := (reciprocalSet_inter_Ici_finite hc).toFinset
  have hEq : EqOn (fun _ => (0 : ℝ)) reciprocalIndicator (Icc c 1 \ (s : Set ℝ)) := by
    intro x hx
    have hne : x ∉ reciprocalSet := by
      intro h
      exact hx.2 ((Set.Finite.mem_toFinset _).mpr ⟨h, hx.1.1⟩)
    simp [reciprocalIndicator, hne]
  have hConst := integrableOn_of_continuousOn (f := fun _ => (0 : ℝ)) hc₁ continuousOn_const
  obtain ⟨hI, hval⟩ := integrableOn_congr_off_finset hConst s hEq
  rw [← orientedIntegral_of_le (f := fun _ => (0 : ℝ)) hc₁, orientedIntegral_const, zero_mul] at hval
  exact ⟨hI, hval⟩

/-- The reciprocal-set indicator is Darboux integrable on the unit interval
with integral zero. -/
theorem reciprocalIndicator_integral :
    IntegrableOn reciprocalIndicator 0 1 ∧ lowerIntegral reciprocalIndicator 0 1 = 0 := by
  have hbelow : BddBelow (reciprocalIndicator '' Icc (0 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact (reciprocalIndicator_bounds x).1⟩
  have habove : BddAbove (reciprocalIndicator '' Icc (0 : ℝ) 1) :=
    ⟨1, by rintro _ ⟨x, _, rfl⟩; exact (reciprocalIndicator_bounds x).2⟩
  have hlo (a b : ℝ) (P : Partition a b) : 0 ≤ lowerSum reciprocalIndicator P := by
    simpa only [zero_mul] using (sums_between_constants P (lo := 0) (hi := 1)
      (fun x _ => (reciprocalIndicator_bounds x).1) (fun x _ => (reciprocalIndicator_bounds x).2)).1
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∃ P : Partition 0 1, upperSum reciprocalIndicator P < ε := by
    let c := min (1 / 2 : ℝ) (ε / 4)
    have hc : 0 < c := lt_min (by norm_num) (by positivity)
    have hc₁ : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hce : c < ε / 2 := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨hI, hval⟩ := reciprocalIndicator_truncation hc hc₁
    obtain ⟨Q, hQ⟩ := (integrableOn_iff_exists_partition hc₁ hI.2.1 hI.2.2.1).mp hI
      (ε / 2) (by positivity)
    have hQL := (integrals_between_sums Q hI.2.1 hI.2.2.1).1
    let P := fullPartition hc
    obtain ⟨R, hR⟩ := P.exists_join Q
    have hU := (sums_of_union_points P Q R hR (f := reciprocalIndicator)).2
    have hPL : upperSum reciprocalIndicator P ≤ c := by
      simpa using (sums_between_constants P (lo := 0) (hi := 1)
        (fun x _ => (reciprocalIndicator_bounds x).1) (fun x _ => (reciprocalIndicator_bounds x).2)).2.2
    exact ⟨R, by linarith⟩
  have h0 := (hlo _ _ (fullPartition zero_lt_one)).trans
    (integrals_between_sums (fullPartition zero_lt_one) hbelow habove).1
  have hUL : upperIntegral reciprocalIndicator 0 1 ≤ 0 := by
    by_contra! hpos
    obtain ⟨P, hP⟩ := hsmall _ hpos
    exact hP.not_ge (integrals_between_sums P hbelow habove).2.2
  have hLU := (integrals_between_sums (fullPartition zero_lt_one) hbelow habove).2.1
  have hle : lowerIntegral reciprocalIndicator 0 1 = 0 := le_antisymm (hLU.trans hUL) h0
  have hue : upperIntegral reciprocalIndicator 0 1 = 0 := le_antisymm hUL (h0.trans hLU)
  exact ⟨⟨zero_le_one, hbelow, habove, hle.trans hue.symm⟩, hle⟩

private def gridPoint (a d : ℝ) (i : ℕ) : ℝ := a + (i : ℝ) * d

private theorem gridPoint_zero (a d : ℝ) : gridPoint a d 0 = a := by
  simp [gridPoint]

private theorem gridPoint_strictMono {a d : ℝ} (hd : 0 < d) :
    StrictMono (gridPoint a d) := by
  intro i j hij
  simpa only [gridPoint, add_comm a] using
    add_lt_add_left (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd) a

private def gridCell {a d : ℝ} {n : ℕ} (hd : 0 < d) (i : Fin n) : Cell :=
  intervalBox (gridPoint_strictMono (a := a) hd (Nat.lt_succ_self i.val))

private theorem gridCell_width {a d : ℝ} {n : ℕ} (hd : 0 < d) (i : Fin n) :
    width (gridCell (a := a) hd i) = d := by
  simp [gridCell, width, intervalBox, gridPoint, Nat.cast_add]
  ring

private theorem gridCell_injective {a d : ℝ} {n : ℕ} (hd : 0 < d) :
    Function.Injective (gridCell (a := a) (n := n) hd) := by
  intro i j h
  apply Fin.ext
  apply (gridPoint_strictMono (a := a) hd).injective
  exact congrArg (fun J : Cell => J.lower 0) h

private theorem cell_eq_of_endpoints {J K : Cell} (hlo : J.lower 0 = K.lower 0)
    (hhi : J.upper 0 = K.upper 0) : J = K := by
  apply le_antisymm
  · exact Box.le_iff_bounds.mpr
      ⟨fun i => by simpa only [Fin.eq_zero i] using hlo.ge,
       fun i => by simpa only [Fin.eq_zero i] using hhi.le⟩
  · exact Box.le_iff_bounds.mpr
      ⟨fun i => by simpa only [Fin.eq_zero i] using hlo.le,
       fun i => by simpa only [Fin.eq_zero i] using hhi.ge⟩

private theorem exists_grid_partition (a d : ℝ) (n : ℕ) (hd : 0 < d) :
    ∃ P : Partition a (gridPoint a d n),
      P.points = (Finset.range (n + 1)).image (gridPoint a d) ∧
        P.cells = Finset.univ.image (gridCell (a := a) (n := n) hd) := by
  let cuts := (Finset.range (n + 1)).image (gridPoint a d)
  have hstrict := gridPoint_strictMono (a := a) hd
  have hcut (i : ℕ) (hi : i ≤ n) : gridPoint a d i ∈ cuts :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have ha : a ∈ cuts := by simpa only [gridPoint_zero] using hcut 0 (Nat.zero_le n)
  have hb : gridPoint a d n ∈ cuts := hcut n le_rfl
  obtain ⟨P, hP⟩ := Partition.exists_points cuts ha hb (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, hstrict.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
    simpa only [gridPoint_zero] using hstrict.monotone (Nat.zero_le i))
  refine ⟨P, hP, ?_⟩
  ext J
  constructor
  · intro hJ
    obtain ⟨i, hi, hiJ⟩ := Finset.mem_image.mp (hP ▸ P.lower_mem_points hJ)
    obtain ⟨j, hj, hjJ⟩ := Finset.mem_image.mp (hP ▸ P.upper_mem_points hJ)
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hij : i < j := hstrict.lt_iff_lt.mp (by rw [hiJ, hjJ]; exact J.lower_lt_upper 0)
    have hg : j = i + 1 := by
      by_contra hne
      have hlt : i + 1 < j := by omega
      have hmid : gridPoint a d (i + 1) ∈ P.points := by rw [hP]; exact hcut _ (by omega)
      refine P.no_point_inside_cell hJ hmid ⟨?_, ?_⟩
      · rw [← hiJ]
        exact hstrict (Nat.lt_succ_self i)
      · rw [← hjJ]
        exact hstrict hlt
    let I : Fin n := ⟨i, by omega⟩
    refine Finset.mem_image.mpr ⟨I, Finset.mem_univ _, cell_eq_of_endpoints hiJ ?_⟩
    change gridPoint a d (i + 1) = J.upper 0
    simpa only [hg] using hjJ
  · intro hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    refine (P.mem_cells_iff (gridCell hd i)).mpr ⟨?_, ?_, ?_⟩
    · rw [hP]
      exact hcut _ i.isLt.le
    · rw [hP]
      exact hcut _ i.isLt
    · intro y hy hinside
      rw [hP] at hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      have hlow : i.val < j := hstrict.lt_iff_lt.mp hinside.1
      have hupper : j < i.val + 1 := hstrict.lt_iff_lt.mp hinside.2
      omega

private theorem extrema_of_monotone {f : ℝ → ℝ} {a b : ℝ} (P : Partition a b)
    {J : Cell} (hJ : J ∈ P.cells) (hf : MonotoneOn f (Icc a b)) :
    cellInf f J = f (J.lower 0) ∧ cellSup f J = f (J.upper 0) := by
  have hlo : J.lower 0 ∈ closedCell J := ⟨le_rfl, J.lower_le_upper 0⟩
  have hhi : J.upper 0 ∈ closedCell J := ⟨J.lower_le_upper 0, le_rfl⟩
  exact extrema_of_attained_bounds
    (fun x hx => ⟨hf (P.closedCell_subset hJ hlo) (P.closedCell_subset hJ hx) hx.1,
      hf (P.closedCell_subset hJ hx) (P.closedCell_subset hJ hhi) hx.2⟩)
    ⟨_, hlo, rfl⟩ ⟨_, hhi, rfl⟩

/-- The upper and lower sum gap on the uniform partition telescopes to the
interval width divided by the number of cells, times the endpoint gap. -/
theorem exists_uniform_partition_monotone_gap {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : MonotoneOn f (Icc a b)) {n : ℕ} (hn : 0 < n) :
    ∃ P : Partition a b,
      P.points = (Finset.range (n + 1)).image (fun i : ℕ => a + (i : ℝ) * ((b - a) / (n : ℝ))) ∧
        upperSum f P - lowerSum f P = ((b - a) / (n : ℝ)) * (f b - f a) := by
  let d := (b - a) / (n : ℝ)
  have hnum : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : 0 < d := div_pos (sub_pos.mpr hab) hnum
  have hlast : gridPoint a d n = b := by
    dsimp [gridPoint, d]
    rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hnum.ne']
    ring
  have hex := exists_grid_partition a d n hd
  rw [hlast] at hex
  obtain ⟨P, hP, hCells⟩ := hex
  refine ⟨P, hP, ?_⟩
  rw [sum_gap, hCells, Finset.sum_image (fun i _ j _ h => gridCell_injective hd h)]
  calc
    ∑ i : Fin n, (cellSup f (gridCell hd i) - cellInf f (gridCell hd i)) * width (gridCell hd i) =
        ∑ i : Fin n, (f (gridPoint a d (i.val + 1)) - f (gridPoint a d i.val)) * d := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : gridCell (a := a) hd i ∈ P.cells := by
        rw [hCells]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨hInf, hSup⟩ := extrema_of_monotone P hi hf
      rw [hInf, hSup, gridCell_width]
      rfl
    _ = (∑ i : Fin n, (f (gridPoint a d (i.val + 1)) - f (gridPoint a d i.val))) * d := by
      rw [Finset.sum_mul]
    _ = (f b - f a) * d := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (gridPoint a d (i + 1)) - f (gridPoint a d i)),
        Finset.sum_range_sub (fun i => f (gridPoint a d i)), hlast, gridPoint_zero]
    _ = _ := mul_comm _ _

theorem integrableOn_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) : IntegrableOn f a b := by
  rcases hab.lt_or_eq with hab | rfl
  · have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hlo : BddBelow (f '' Icc a b) := ⟨f a, by rintro _ ⟨x, hx, rfl⟩; exact hf ha hx hx.1⟩
    have hhi : BddAbove (f '' Icc a b) := ⟨f b, by rintro _ ⟨x, hx, rfl⟩; exact hf hx hb hx.2⟩
    refine (integrableOn_iff_exists_partition hab.le hlo hhi).mpr fun ε hε => ?_
    let K := (b - a) * (f b - f a)
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (K / ε))
    have hnpos : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
    have hK : K / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hnpos, mul_comm]
      exact (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hn)
    obtain ⟨P, _, hP⟩ := exists_uniform_partition_monotone_gap hab hf (Nat.cast_pos.mp hnpos)
    refine ⟨P, ?_⟩
    rw [hP]
    convert hK using 1
    dsimp [K]
    ring
  · exact (integrableOn_singleton f a).1

private theorem abs_extrema_nonneg {J : Cell} (h : 0 ≤ J.lower 0) :
    cellInf (fun x => |x|) J = J.lower 0 ∧ cellSup (fun x => |x|) J = J.upper 0 := by
  refine extrema_of_attained_bounds (fun x hx => ?_) ⟨J.lower 0, ?_, abs_of_nonneg h⟩
    ⟨J.upper 0, ?_, abs_of_nonneg (h.trans (J.lower_le_upper 0))⟩
  · rwa [abs_of_nonneg (h.trans hx.1)]
  · exact ⟨le_rfl, J.lower_le_upper 0⟩
  · exact ⟨J.lower_le_upper 0, le_rfl⟩

private theorem abs_extrema_nonpos {J : Cell} (h : J.upper 0 ≤ 0) :
    cellInf (fun x => |x|) J = -J.upper 0 ∧ cellSup (fun x => |x|) J = -J.lower 0 := by
  refine extrema_of_attained_bounds (fun x hx => ?_) ⟨J.upper 0, ?_, abs_of_nonpos h⟩
    ⟨J.lower 0, ?_, abs_of_nonpos ((J.lower_le_upper 0).trans h)⟩
  · rw [abs_of_nonpos (hx.2.trans h)]
    exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  · exact ⟨J.lower_le_upper 0, le_rfl⟩
  · exact ⟨le_rfl, J.lower_le_upper 0⟩

/-- Inserting zero into the indicated partition for absolute value decreases
the upper sum strictly, with the lower sum equal at both partitions. -/
theorem abs_refinement_sums :
    ∃ P Q : Partition (-1) 1,
      P.points = {-1, 1 / 2, 1} ∧ Q.points = insert 0 P.points ∧ Q.Refines P ∧
        lowerSum (fun x => |x|) P = 1 / 4 ∧ upperSum (fun x => |x|) P = 2 ∧
        lowerSum (fun x => |x|) Q = 1 / 4 ∧ upperSum (fun x => |x|) Q = 7 / 4 ∧
        lowerSum (fun x => |x|) P = lowerSum (fun x => |x|) Q ∧
        upperSum (fun x => |x|) Q < upperSum (fun x => |x|) P := by
  have h₁ : (-1 : ℝ) < 1 / 2 := by norm_num
  have h₂ : (1 / 2 : ℝ) < 1 := by norm_num
  have h₃ : (-1 : ℝ) < 0 := by norm_num
  have h₄ : (0 : ℝ) < 1 / 2 := by norm_num
  let J₁ := intervalBox h₁
  let J₂ := intervalBox h₂
  let J₃ := intervalBox h₃
  let J₄ := intervalBox h₄
  obtain ⟨P, hPPoints, hPCells⟩ := exists_partition_three_points h₁ h₂
  obtain ⟨R, hRPoints, hRCells⟩ := exists_partition_three_points h₃ h₄
  obtain ⟨Q, hQ⟩ := R.exists_join (fullPartition h₂)
  have hQPoints : Q.points = insert 0 P.points := by
    rw [hQ, fullPartition_points, hPPoints, hRPoints]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hQCells : Q.cells = {J₃, J₄, J₂} := by
    rw [R.cells_of_union_points (fullPartition h₂) Q hQ, hRCells, fullPartition_cells]
    ext J
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  change P.cells = {J₁, J₂} at hPCells
  have h₁₂ : J₁ ∉ ({J₂} : Finset Cell) := by
    intro h
    have heq := congrArg (fun J : Cell => J.lower 0) (Finset.mem_singleton.mp h)
    norm_num [J₁, J₂, intervalBox] at heq
  have h₄₂ : J₄ ∉ ({J₂} : Finset Cell) := by
    intro h
    have heq := congrArg (fun J : Cell => J.lower 0) (Finset.mem_singleton.mp h)
    norm_num [J₄, J₂, intervalBox] at heq
  have h₃₄₂ : J₃ ∉ ({J₄, J₂} : Finset Cell) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · have heq := congrArg (fun J : Cell => J.lower 0) h
      norm_num [J₃, J₄, intervalBox] at heq
    · have heq := congrArg (fun J : Cell => J.lower 0) h
      norm_num [J₃, J₂, intervalBox] at heq
  have e₁ : cellInf (fun x => |x|) J₁ = 0 ∧ cellSup (fun x => |x|) J₁ = 1 := by
    refine extrema_of_attained_bounds (fun x hx => ⟨abs_nonneg _, abs_le.mpr ⟨hx.1, ?_⟩⟩)
      ⟨0, by norm_num [closedCell, J₁, intervalBox], abs_zero⟩
      ⟨-1, by norm_num [closedCell, J₁, intervalBox], by norm_num⟩
    exact hx.2.trans (by norm_num [J₁, intervalBox])
  have e₂ := abs_extrema_nonneg (J := J₂) (by norm_num [J₂, intervalBox])
  have e₃ := abs_extrema_nonpos (J := J₃) (by norm_num [J₃, intervalBox])
  have e₄ := abs_extrema_nonneg (J := J₄) (by norm_num [J₄, intervalBox])
  have hPl : lowerSum (fun x => |x|) P = 1 / 4 := by
    rw [lowerSum, hPCells, Finset.sum_insert h₁₂, Finset.sum_singleton, e₁.1, e₂.1]
    norm_num [J₁, J₂, width, intervalBox]
  have hPu : upperSum (fun x => |x|) P = 2 := by
    rw [upperSum, hPCells, Finset.sum_insert h₁₂, Finset.sum_singleton, e₁.2, e₂.2]
    norm_num [J₁, J₂, width, intervalBox]
  have hQl : lowerSum (fun x => |x|) Q = 1 / 4 := by
    rw [lowerSum, hQCells, Finset.sum_insert h₃₄₂, Finset.sum_insert h₄₂, Finset.sum_singleton,
      e₂.1, e₃.1, e₄.1]
    norm_num [J₂, J₃, J₄, width, intervalBox]
  have hQu : upperSum (fun x => |x|) Q = 7 / 4 := by
    rw [upperSum, hQCells, Finset.sum_insert h₃₄₂, Finset.sum_insert h₄₂, Finset.sum_singleton,
      e₂.2, e₃.2, e₄.2]
    norm_num [J₂, J₃, J₄, width, intervalBox]
  have hRef : Q.Refines P := (P.refines_iff_points_subset Q).mpr
    (fun x hx => by rw [hQPoints]; exact Finset.mem_insert_of_mem hx)
  exact ⟨P, Q, hPPoints, hQPoints, hRef, hPl, hPu, hQl, hQu, hPl.trans hQl.symm,
    by rw [hQu, hPu]; norm_num⟩

end MathLibrary.Analysis.Darboux
