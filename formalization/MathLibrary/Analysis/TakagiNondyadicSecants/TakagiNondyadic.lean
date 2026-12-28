import MathLibrary.Analysis.TakagiThirdSlopes.TakagiThirdNondifferentiability

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

private theorem exists_open_dyadic_cell {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) (n : ℕ) :
    ∃ k < 2 ^ n, x ∈ Ioo (dyadicNode n k) (dyadicNode n (k + 1)) := by
  obtain ⟨k, hk, hCoord⟩ := exists_dyadic_cell_coord n (Ioo_subset_Icc_self hx)
  have hCell := (dyadicCoord_mem_iff n k x).1 hCoord
  exact ⟨k, hk, lt_of_le_of_ne hCell.1 (hNo n k).symm,
    lt_of_le_of_ne hCell.2 (hNo n (k + 1))⟩

private noncomputable def openDyadicIndex {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) (n : ℕ) : ℕ :=
  Classical.choose (exists_open_dyadic_cell hx hNo n)

private theorem openDyadicIndex_spec {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) (n : ℕ) :
    openDyadicIndex hx hNo n < 2 ^ n ∧
      x ∈ Ioo (dyadicNode n (openDyadicIndex hx hNo n))
        (dyadicNode n (openDyadicIndex hx hNo n + 1)) :=
  Classical.choose_spec (exists_open_dyadic_cell hx hNo n)

private theorem eq_of_mem_open_dyadic_cells {x : ℝ} {n k l : ℕ}
    (hk : x ∈ Ioo (dyadicNode n k) (dyadicNode n (k + 1)))
    (hl : x ∈ Ioo (dyadicNode n l) (dyadicNode n (l + 1))) : k = l := by
  have hMono : Monotone (dyadicNode n) := by
    intro i j hij
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · exact (not_lt_of_ge (hMono (Nat.succ_le_of_lt hkl))) (hl.1.trans hk.2)
  · exact (not_lt_of_ge (hMono (Nat.succ_le_of_lt hlk))) (hk.1.trans hl.2)

private theorem openDyadicIndex_succ {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) (n : ℕ) :
    openDyadicIndex hx hNo (n + 1) = 2 * openDyadicIndex hx hNo n ∨
      openDyadicIndex hx hNo (n + 1) = 2 * openDyadicIndex hx hNo n + 1 := by
  let k := openDyadicIndex hx hNo n
  have hCell := (openDyadicIndex_spec hx hNo n).2
  have hChild := (openDyadicIndex_spec hx hNo (n + 1)).2
  have hRight : dyadicNode (n + 1) (2 * k + 1 + 1) = dyadicNode n (k + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, dyadicNode_succ_even]
  rcases lt_or_gt_of_ne (hNo (n + 1) (2 * k + 1)) with hLeft | hRightOf
  · apply Or.inl (eq_of_mem_open_dyadic_cells hChild _)
    exact ⟨by simpa only [dyadicNode_succ_even, k] using hCell.1, hLeft⟩
  · apply Or.inr (eq_of_mem_open_dyadic_cells hChild _)
    exact ⟨hRightOf, by simpa only [hRight, k] using hCell.2⟩

/-- The actual Takagi secants through the selected dyadic endpoints around an interior
non-dyadic point. -/
noncomputable def takagiOpenDyadicSecant {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) (n : ℕ) : ℝ :=
  takagiDyadicSlope n (openDyadicIndex hx hNo n)

/-- Math Workspace anchor: h-ebb3e2f0609de90c
-/
theorem takagiOpenDyadicSecant_succ_abs {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) (n : ℕ) :
    |takagiOpenDyadicSecant hx hNo (n + 1) - takagiOpenDyadicSecant hx hNo n| = 1 := by
  obtain ⟨hEven, hOdd⟩ := takagiDyadicSlope_succ_even_odd (openDyadicIndex_spec hx hNo n).1
  rcases openDyadicIndex_succ hx hNo n with hn | hn
  · rw [takagiOpenDyadicSecant, takagiOpenDyadicSecant, hn, hEven]
    ring_nf
    norm_num
  · rw [takagiOpenDyadicSecant, takagiOpenDyadicSecant, hn, hOdd]
    ring_nf
    norm_num

private theorem tendsto_openDyadic_endpoints {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) :
    Tendsto (fun n : ℕ => dyadicNode n (openDyadicIndex hx hNo n)) atTop (𝓝 x) ∧
    Tendsto (fun n : ℕ => dyadicNode n (openDyadicIndex hx hNo n + 1)) atTop (𝓝 x) := by
  have hMesh : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, takagiDyadicStep n < ε := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 tendsto_takagiDyadicStep_zero ε hε] with n hn
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (takagiDyadicStep_pos n)] using hn
  constructor
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hMesh ε hε] with n hn
    have hCell := (openDyadicIndex_spec hx hNo n).2
    have hWidth : dyadicNode n (openDyadicIndex hx hNo n + 1) -
        dyadicNode n (openDyadicIndex hx hNo n) = takagiDyadicStep n :=
      dyadicNode_width n (openDyadicIndex hx hNo n)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hCell.1.le)]
    linarith only [hWidth, hCell.2, hn]
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hMesh ε hε] with n hn
    have hCell := (openDyadicIndex_spec hx hNo n).2
    have hWidth : dyadicNode n (openDyadicIndex hx hNo n + 1) -
        dyadicNode n (openDyadicIndex hx hNo n) = takagiDyadicStep n :=
      dyadicNode_width n (openDyadicIndex hx hNo n)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hCell.2.le)]
    linarith only [hWidth, hCell.1, hn]

/-- Math Workspace anchor: h-ebb3e2f0609de90c
-/
theorem takagiOpenDyadicSecant_not_tendsto {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) (L : ℝ) :
    ¬ Tendsto (takagiOpenDyadicSecant hx hNo) atTop (𝓝 L) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h (1 / 3) (by norm_num))
  have h₁ := hN N le_rfl
  have h₂ := hN (N + 1) (Nat.le_succ N)
  have hDist := dist_triangle (takagiOpenDyadicSecant hx hNo (N + 1)) L
    (takagiOpenDyadicSecant hx hNo N)
  rw [dist_comm L] at hDist
  rw [Real.dist_eq (takagiOpenDyadicSecant hx hNo (N + 1)) (takagiOpenDyadicSecant hx hNo N),
    takagiOpenDyadicSecant_succ_abs hx hNo N] at hDist
  linarith

/-- At every interior point outside the dyadic grid, ordinary differentiability
would force convergence of the actual bracketing secants.

Math Workspace anchor: h-ebb3e2f0609de90c
-/
theorem not_differentiableAt_takagi_of_not_dyadic {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) : ¬ DifferentiableAt ℝ takagi x := by
  intro h
  obtain ⟨hLeft, hRight⟩ := tendsto_openDyadic_endpoints hx hNo
  apply takagiOpenDyadicSecant_not_tendsto hx hNo (deriv takagi x)
  exact tendsto_bracketing_secant_of_hasDerivAt h.hasDerivAt hLeft hRight
    (fun n => (openDyadicIndex_spec hx hNo n).2.1)
    (fun n => (openDyadicIndex_spec hx hNo n).2.2)

theorem not_differentiableWithinAt_takagi_of_not_dyadic {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hNo : ∀ n k : ℕ, x ≠ dyadicNode n k) :
    ¬ DifferentiableWithinAt ℝ takagi (Icc 0 1) x := by
  intro h
  exact not_differentiableAt_takagi_of_not_dyadic hx hNo (h.differentiableAt (Icc_mem_nhds hx.1 hx.2))

end MathLibrary.Analysis
