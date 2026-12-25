import MathLibrary.Analysis.WhitneyCubePartitionBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The maximal dyadic cubes in a Whitney cover

The grid has side lengths `2 ^ k` for integer levels `k`. Each half-open
cube uses the lower coordinate endpoints and excludes the upper endpoints.
The distance to the closed set is calculated from the closure of the cube.
-/

open Metric Set
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Analysis.WhitneyDyadicCover

/-- The standard Euclidean coordinate homeomorphism. The metric on the source is the `ℓ²` metric. -/
noncomputable def coordinates (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
  PiLp.homeomorph 2 (fun _ : Fin n => ℝ)

/-- The integer level and integer coordinates of a cube in the fixed dyadic grid. -/
@[ext] structure DyadicCube (n : ℕ) where
  level : ℤ
  index : Fin n → ℤ

namespace DyadicCube

variable {n : ℕ}
local notation "Vec" => EuclideanSpace ℝ (Fin n)

noncomputable def side (q : DyadicCube n) : ℝ := (2 : ℝ) ^ q.level

theorem side_pos (q : DyadicCube n) : 0 < q.side := by
  exact zpow_pos (by norm_num) _

noncomputable def lower (q : DyadicCube n) (i : Fin n) : ℝ := (q.index i : ℝ) * q.side

/-- The half-open Euclidean cube of the fixed dyadic grid. -/
noncomputable def halfOpen (q : DyadicCube n) : Set Vec :=
  coordinates n ⁻¹' univ.pi (fun i => Ico (q.lower i) (q.lower i + q.side))

/-- The closed cube with the same endpoints. -/
noncomputable def closed (q : DyadicCube n) : Set Vec :=
  coordinates n ⁻¹' univ.pi (fun i => Icc (q.lower i) (q.lower i + q.side))

theorem mem_halfOpen {q : DyadicCube n} {x : Vec} :
    x ∈ q.halfOpen ↔ ∀ i, q.lower i ≤ x i ∧ x i < q.lower i + q.side := by
  change (∀ i ∈ (univ : Set (Fin n)), x i ∈ Ico (q.lower i) (q.lower i + q.side)) ↔ _
  simp

theorem mem_closed {q : DyadicCube n} {x : Vec} :
    x ∈ q.closed ↔ ∀ i, q.lower i ≤ x i ∧ x i ≤ q.lower i + q.side := by
  change (∀ i ∈ (univ : Set (Fin n)), x i ∈ Icc (q.lower i) (q.lower i + q.side)) ↔ _
  simp

theorem halfOpen_subset_closed (q : DyadicCube n) : q.halfOpen ⊆ q.closed :=
  fun _ hx => mem_closed.mpr fun i => ⟨(mem_halfOpen.mp hx i).1, (mem_halfOpen.mp hx i).2.le⟩

theorem closure_halfOpen (q : DyadicCube n) : closure q.halfOpen = q.closed := by
  rw [halfOpen, closed, ← (coordinates n).preimage_closure, closure_pi_set]
  have hInt (i : Fin n) : closure (Ico (q.lower i) (q.lower i + q.side)) =
      Icc (q.lower i) (q.lower i + q.side) := closure_Ico (by linarith [q.side_pos])
  simp only [hInt]

noncomputable def center (q : DyadicCube n) : Vec := WithLp.toLp 2 (fun i => q.lower i + q.side / 2)

@[simp]
theorem center_apply (q : DyadicCube n) (i : Fin n) : q.center i = q.lower i + q.side / 2 := rfl

theorem center_mem_halfOpen (q : DyadicCube n) : q.center ∈ q.halfOpen := by
  refine mem_halfOpen.mpr fun i => ?_
  rw [center_apply]
  constructor <;> linarith [q.side_pos]

theorem closed_iff_abs_sub_center_le {q : DyadicCube n} {x : Vec} :
    x ∈ q.closed ↔ ∀ i, |x i - q.center i| ≤ q.side / 2 := by
  rw [mem_closed]
  constructor
  · intro h i
    obtain ⟨hLo, hHi⟩ := h i
    rw [center_apply, abs_le]
    constructor <;> linarith
  · intro h i
    have hi := h i
    rw [center_apply, abs_le] at hi
    obtain ⟨hLo, hHi⟩ := hi
    constructor <;> linarith

/-- The dyadic parent uses integer Euclidean division, including on negative indices. -/
def parent (q : DyadicCube n) : DyadicCube n := ⟨q.level + 1, fun i => q.index i / 2⟩

theorem parent_side (q : DyadicCube n) : q.parent.side = 2 * q.side := by
  change (2 : ℝ) ^ (q.level + 1) = 2 * 2 ^ q.level
  rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]

private theorem index_parent_parity (m : ℤ) : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by
  have h := Int.mul_ediv_add_emod m 2
  have h0 := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2)
  omega

private theorem parent_coordinate_bounds (q : DyadicCube n) (i : Fin n) :
    q.parent.lower i ≤ q.lower i ∧ q.lower i + q.side ≤ q.parent.lower i + q.parent.side := by
  rcases index_parent_parity (q.index i) with h | h
  · have hR : (q.index i : ℝ) = 2 * (q.parent.index i : ℝ) := by exact_mod_cast h
    simp only [lower, parent_side, hR]
    constructor <;> nlinarith [q.side_pos]
  · have hR : (q.index i : ℝ) = 2 * (q.parent.index i : ℝ) + 1 := by exact_mod_cast h
    simp only [lower, parent_side, hR]
    constructor <;> nlinarith [q.side_pos]

theorem halfOpen_subset_parent (q : DyadicCube n) : q.halfOpen ⊆ q.parent.halfOpen := by
  intro x hx
  refine mem_halfOpen.mpr fun i => ?_
  obtain ⟨hLo, hHi⟩ := parent_coordinate_bounds q i
  exact ⟨hLo.trans (mem_halfOpen.mp hx i).1, (mem_halfOpen.mp hx i).2.trans_le hHi⟩

theorem closed_subset_parent (q : DyadicCube n) : q.closed ⊆ q.parent.closed := by
  rw [← closure_halfOpen, ← closure_halfOpen]
  exact closure_mono (halfOpen_subset_parent q)

/-- The child center has the exact coordinate offset `ℓ/2` from the parent center. -/
theorem parent_center_dist_coord (q : DyadicCube n) (i : Fin n) :
    |q.center i - q.parent.center i| = q.side / 2 := by
  rcases index_parent_parity (q.index i) with h | h
  · have hR : (q.index i : ℝ) = 2 * (q.parent.index i : ℝ) := by exact_mod_cast h
    simp only [center_apply, lower, parent_side, hR]
    rw [show (2 * ↑(q.parent.index i) * q.side + q.side / 2) -
      (↑(q.parent.index i) * (2 * q.side) + 2 * q.side / 2) = -(q.side / 2) by ring,
      abs_neg, abs_of_nonneg (half_pos q.side_pos).le]
  · have hR : (q.index i : ℝ) = 2 * (q.parent.index i : ℝ) + 1 := by exact_mod_cast h
    simp only [center_apply, lower, parent_side, hR]
    rw [show ((2 * ↑(q.parent.index i) + 1) * q.side + q.side / 2) -
      (↑(q.parent.index i) * (2 * q.side) + 2 * q.side / 2) = q.side / 2 by ring,
      abs_of_nonneg (half_pos q.side_pos).le]

/-- The unique half-open grid cube at a given level that contains `x`. -/
noncomputable def atPoint (k : ℤ) (x : Vec) : DyadicCube n :=
  ⟨k, fun i => ⌊x i / (2 : ℝ) ^ k⌋⟩

theorem mem_atPoint (k : ℤ) (x : Vec) : x ∈ (atPoint k x).halfOpen := by
  have hSide : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  refine mem_halfOpen.mpr fun i => ?_
  change (⌊x i / (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ) ^ k ≤ x i ∧
    x i < (⌊x i / (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ k
  refine ⟨(le_div_iff₀ hSide).mp (Int.floor_le _), ?_⟩
  rw [← add_one_mul]
  exact (div_lt_iff₀ hSide).mp (Int.lt_floor_add_one _)

theorem atPoint_eq_of_mem {q : DyadicCube n} {x : Vec} (hx : x ∈ q.halfOpen) :
    atPoint q.level x = q := by
  refine DyadicCube.ext rfl (funext fun i => ?_)
  change ⌊x i / q.side⌋ = q.index i
  obtain ⟨hLo, hHi⟩ := mem_halfOpen.mp hx i
  refine Int.floor_eq_iff.mpr ⟨(le_div_iff₀ q.side_pos).mpr hLo, ?_⟩
  apply (div_lt_iff₀ q.side_pos).mpr
  rwa [add_one_mul]

theorem atPoint_succ_eq_parent (k : ℤ) (x : Vec) :
    atPoint (k + 1) x = (atPoint k x).parent :=
  atPoint_eq_of_mem ((atPoint k x).halfOpen_subset_parent (mem_atPoint k x))

theorem halfOpen_atPoint_monotone (x : Vec) : Monotone (fun k => (atPoint k x).halfOpen) :=
  monotone_int_of_le_succ fun k => by
    rw [atPoint_succ_eq_parent]
    exact halfOpen_subset_parent _

/-- Euclidean distance between two points of the closed cube is bounded by `√n ℓ`. -/
theorem dist_le_sqrt_mul_side {q : DyadicCube n} {x y : Vec} (hx : x ∈ q.closed) (hy : y ∈ q.closed) :
    dist x y ≤ Real.sqrt (n : ℝ) * q.side := by
  have hCoord (i : Fin n) : dist (x i) (y i) ^ 2 ≤ q.side ^ 2 := by
    obtain ⟨hXl, hXu⟩ := mem_closed.mp hx i
    obtain ⟨hYl, hYu⟩ := mem_closed.mp hy i
    rw [Real.dist_eq]
    apply (sq_le_sq₀ (abs_nonneg _) q.side_pos.le).mpr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    dist x y = Real.sqrt (∑ i : Fin n, dist (x i) (y i) ^ 2) := EuclideanSpace.dist_eq x y
    _ ≤ Real.sqrt (∑ i : Fin n, q.side ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hCoord i)
    _ = Real.sqrt (n : ℝ) * q.side := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq q.side_pos.le]

/-- The distance from the closed cube to `E`, calculated from the actual Euclidean point distances. -/
noncomputable def gap (q : DyadicCube n) (E : Set Vec) : ℝ :=
  sInf ((fun x => infDist x E) '' q.closed)

private theorem gap_values_bddBelow (q : DyadicCube n) (E : Set Vec) :
    BddBelow ((fun x => infDist x E) '' q.closed) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, rfl⟩
  exact infDist_nonneg

theorem gap_le_infDist_of_mem_closed {q : DyadicCube n} {E : Set Vec} {x : Vec} (hx : x ∈ q.closed) :
    q.gap E ≤ infDist x E :=
  csInf_le (gap_values_bddBelow q E) (mem_image_of_mem _ hx)

theorem le_gap_iff {q : DyadicCube n} {E : Set Vec} {d : ℝ} :
    d ≤ q.gap E ↔ ∀ x ∈ q.closed, d ≤ infDist x E := by
  constructor
  · exact fun h _ hx => h.trans (gap_le_infDist_of_mem_closed hx)
  · intro h
    have hC : q.closed.Nonempty := ⟨q.center, q.halfOpen_subset_closed q.center_mem_halfOpen⟩
    apply le_csInf (hC.image _)
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- The criterion (25.2) at the actual Euclidean scale of the cube. -/
def Admissible (q : DyadicCube n) (E : Set Vec) : Prop := 4 * Real.sqrt (n : ℝ) * q.side ≤ q.gap E

/-- A retained cube satisfies the criterion while its dyadic parent fails it. -/
def Retained (q : DyadicCube n) (E : Set Vec) : Prop := q.Admissible E ∧ ¬ q.parent.Admissible E

theorem admissible_of_parent {q : DyadicCube n} {E : Set Vec} (h : q.parent.Admissible E) :
    q.Admissible E := by
  apply le_gap_iff.mpr
  intro x hx
  have hB := le_gap_iff.mp h x (q.closed_subset_parent hx)
  rw [parent_side] at hB
  have hC : 0 ≤ 4 * Real.sqrt (n : ℝ) := by positivity
  have hs : q.side ≤ 2 * q.side := by linarith [q.side_pos]
  exact (mul_le_mul_of_nonneg_left hs hC).trans hB

theorem admissible_atPoint_antitone (E : Set Vec) (x : Vec) :
    Antitone (fun k => (atPoint k x).Admissible E) :=
  antitone_int_of_succ_le fun k => by
    rw [atPoint_succ_eq_parent]
    exact admissible_of_parent

/-- At an exterior point, all sufficiently small dyadic cubes satisfy (25.2). -/
theorem eventually_small_admissible {E : Set Vec} (hE : IsClosed E) (hNE : E.Nonempty)
    {x : Vec} (hx : x ∉ E) : ∃ k : ℤ, ∀ l ≤ k, (atPoint l x).Admissible E := by
  let c := Real.sqrt (n : ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd : 0 < infDist x E := (hE.notMem_iff_infDist_pos hNE).mp hx
  have hDen : 0 < 5 * c + 1 := by linarith
  obtain ⟨k, hk⟩ := exists_mem_Ico_zpow (div_pos hd hDen) (by norm_num : (1 : ℝ) < 2)
  let q := atPoint k x
  have hSmall : q.side * (5 * c + 1) ≤ infDist x E := (le_div_iff₀ hDen).mp hk.1
  have hGood : q.Admissible E := by
    apply le_gap_iff.mpr
    intro y hy
    have hxC := q.halfOpen_subset_closed (mem_atPoint k x)
    have hDist : dist x y ≤ c * q.side := dist_le_sqrt_mul_side hxC hy
    have hInf : infDist x E ≤ infDist y E + dist x y := infDist_le_infDist_add_dist
    change 4 * c * q.side ≤ infDist y E
    nlinarith only [hSmall, hDist, hInf, q.side_pos]
  exact ⟨k, fun _ hl => admissible_atPoint_antitone E x hl hGood⟩

private theorem dim_pos_of_exterior {E : Set Vec} (hNE : E.Nonempty) {x : Vec} (hx : x ∉ E) : 0 < n := by
  by_contra! h
  have hZero : n = 0 := Nat.eq_zero_of_le_zero h
  obtain ⟨y, hy⟩ := hNE
  have heq : x = y := by
    ext i
    exact (Nat.not_lt_zero _ (by simpa only [hZero] using i.isLt)).elim
  exact hx (heq ▸ hy)

/-- At an exterior point, all sufficiently large dyadic cubes fail (25.2). -/
theorem eventually_large_not_admissible {E : Set Vec} (hNE : E.Nonempty) {x : Vec} (hx : x ∉ E) :
    ∃ k : ℤ, ∀ l ≥ k, ¬ (atPoint l x).Admissible E := by
  have hn := dim_pos_of_exterior hNE hx
  let c := 4 * Real.sqrt (n : ℝ)
  have hc : 0 < c := by positivity
  have hDiv : 0 ≤ infDist x E / c := div_nonneg infDist_nonneg hc.le
  obtain ⟨k, hk⟩ := exists_mem_Ico_zpow (by linarith : 0 < infDist x E / c + 1) (by norm_num : (1 : ℝ) < 2)
  have hBig : infDist x E < (2 : ℝ) ^ (k + 1) * c :=
    (div_lt_iff₀ hc).mp ((lt_add_one _).trans hk.2)
  refine ⟨k + 1, fun l hl hL => ?_⟩
  let q := atPoint (k + 1) x
  have hQ : q.Admissible E := admissible_atPoint_antitone E x hl hL
  have hD := le_gap_iff.mp hQ x (q.halfOpen_subset_closed (mem_atPoint _ _))
  change c * (2 : ℝ) ^ (k + 1) ≤ infDist x E at hD
  exact hBig.not_ge (by rwa [mul_comm] at hD)

/-- A retained cube is the coarsest admissible cube containing any one of its half-open points. -/
theorem level_le_of_retained_at {E : Set Vec} {q p : DyadicCube n} {x : Vec}
    (hQ : q.Retained E) (hxQ : x ∈ q.halfOpen) (hP : p.Admissible E) (hxP : x ∈ p.halfOpen) :
    p.level ≤ q.level := by
  by_contra! h
  have hP' : (atPoint p.level x).Admissible E := atPoint_eq_of_mem hxP ▸ hP
  have hp : (atPoint (q.level + 1) x).Admissible E :=
    admissible_atPoint_antitone E x (by omega) hP'
  rw [atPoint_succ_eq_parent, atPoint_eq_of_mem hxQ] at hp
  exact hQ.2 hp

theorem contained_in_retained_at {E : Set Vec} {q p : DyadicCube n} {x : Vec}
    (hQ : q.Retained E) (hxQ : x ∈ q.halfOpen) (hP : p.Admissible E) (hxP : x ∈ p.halfOpen) :
    p.halfOpen ⊆ q.halfOpen := by
  have h : (atPoint p.level x).halfOpen ⊆ (atPoint q.level x).halfOpen :=
    halfOpen_atPoint_monotone x (level_le_of_retained_at hQ hxQ hP hxP)
  rwa [atPoint_eq_of_mem hxP, atPoint_eq_of_mem hxQ] at h

/-- Every exterior point lies in a unique retained half-open cube. -/
theorem existsUnique_retained_at {E : Set Vec} (hE : IsClosed E) (hNE : E.Nonempty)
    {x : Vec} (hx : x ∉ E) : ∃! q : DyadicCube n, q.Retained E ∧ x ∈ q.halfOpen := by
  obtain ⟨kSmall, hSmall⟩ := eventually_small_admissible hE hNE hx
  obtain ⟨kLarge, hLarge⟩ := eventually_large_not_admissible hNE hx
  have hB : ∃ b : ℤ, ∀ k : ℤ, (atPoint k x).Admissible E → k ≤ b := by
    refine ⟨kLarge, fun k hK => ?_⟩
    by_contra! h
    exact hLarge k h.le hK
  obtain ⟨k, hk, hMax⟩ := Int.exists_greatest_of_bdd hB ⟨kSmall, hSmall _ le_rfl⟩
  have hRet : (atPoint k x).Retained E := by
    refine ⟨hk, ?_⟩
    rw [← atPoint_succ_eq_parent]
    exact fun h => (lt_add_one k).not_ge (hMax _ h)
  have hxK := mem_atPoint k x
  refine ⟨atPoint k x, ⟨hRet, hxK⟩, ?_⟩
  intro q hq
  have h1 := level_le_of_retained_at hRet hxK hq.1.1 hq.2
  have h2 := level_le_of_retained_at hq.1 hq.2 hk hxK
  have hLevels : q.level = k := le_antisymm h1 h2
  rw [← atPoint_eq_of_mem hq.2, hLevels]

theorem retained_subset_compl {E : Set Vec} {q : DyadicCube n} (hQ : q.Retained E) :
    q.halfOpen ⊆ Eᶜ := by
  intro x hx hMem
  by_cases hDim : 0 < Real.sqrt (n : ℝ)
  · have h := le_gap_iff.mp hQ.1 x (q.halfOpen_subset_closed hx)
    rw [infDist_zero_of_mem hMem] at h
    exact (mul_pos (mul_pos (by norm_num) hDim) q.side_pos).not_ge h
  · have hz := le_antisymm (le_of_not_gt hDim) (Real.sqrt_nonneg (n : ℝ))
    apply hQ.2
    apply le_gap_iff.mpr
    intro y _
    simpa [hz] using (infDist_nonneg : 0 ≤ infDist y E)

/-- The retained half-open cubes exhaust the complement of the closed set. -/
theorem iUnion_retained_eq_compl {E : Set Vec} (hE : IsClosed E) (hNE : E.Nonempty) :
    (⋃ q : DyadicCube n, ⋃ _ : q.Retained E, q.halfOpen) = Eᶜ := by
  ext x
  constructor
  · simp only [mem_iUnion]
    rintro ⟨q, hq, hx⟩
    exact retained_subset_compl hq hx
  · intro hx
    obtain ⟨q, ⟨hq, hxq⟩, _⟩ := existsUnique_retained_at hE hNE hx
    exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hxq⟩⟩

/-- The retained half-open cubes are pairwise disjoint, including at grid boundaries. -/
theorem pairwiseDisjoint_retained {E : Set Vec} (hE : IsClosed E) (hNE : E.Nonempty) :
    {q : DyadicCube n | q.Retained E}.PairwiseDisjoint halfOpen := by
  intro q hq p hp hNe
  refine disjoint_left.mpr fun x hxq hxp => hNe ?_
  obtain ⟨Q, _, hu⟩ := existsUnique_retained_at hE hNE (retained_subset_compl hq hxq)
  exact (hu q ⟨hq, hxq⟩).trans (hu p ⟨hp, hxp⟩).symm

section EnlargedCover

open MathLibrary.Analysis.WhitneyCubePartitionBounds

/-- The centered Euclidean cube associated to an actual dyadic index. -/
noncomputable def toCenteredCube (q : DyadicCube n) : Cube n := ⟨q.center, q.side, q.side_pos⟩

theorem centered_closed_eq (q : DyadicCube n) : q.toCenteredCube.closed = q.closed := by
  ext x
  exact closed_iff_abs_sub_center_le.symm

theorem centered_gap_eq (q : DyadicCube n) (E : Set Vec) : q.toCenteredCube.gap E = q.gap E := by
  unfold Cube.gap gap
  rw [centered_closed_eq]

theorem centered_parent_isBinaryChild (q : DyadicCube n) :
    q.toCenteredCube.IsBinaryChild q.parent.toCenteredCube :=
  ⟨q.parent_side, q.parent_center_dist_coord⟩

theorem centered_isRetained {q : DyadicCube n} {E : Set Vec} (h : q.Retained E) :
    q.toCenteredCube.IsRetained q.parent.toCenteredCube E := by
  refine ⟨q.centered_parent_isBinaryChild, ?_⟩
  simp only [toCenteredCube] at ⊢
  change 4 * Real.sqrt (n : ℝ) * q.side ≤ q.toCenteredCube.gap E ∧
    ¬ 4 * Real.sqrt (n : ℝ) * q.parent.side ≤ q.parent.toCenteredCube.gap E
  simpa only [centered_gap_eq] using h

/-- The 4 and 10 estimates (25.3) for the actual retained grid cubes. -/
theorem gap_bounds_of_retained {q : DyadicCube n} {E : Set Vec} (h : q.Retained E) :
    4 * Real.sqrt (n : ℝ) * q.side ≤ q.gap E ∧ q.gap E ≤ 10 * Real.sqrt (n : ℝ) * q.side := by
  have hB := Cube.gap_bounds_of_retained (centered_isRetained h)
  rw [centered_gap_eq] at hB
  exact hB

/-- The centered 9/8 enlargement of the actual dyadic cube. -/
noncomputable def enlarged (q : DyadicCube n) : Set Vec := q.toCenteredCube.enlarged

private theorem infDist_bounds_enlarged {q : DyadicCube n} {E : Set Vec} {x : Vec}
    (h : q.Retained E) (hx : x ∈ q.enlarged) :
    (63 / 16) * Real.sqrt (n : ℝ) * q.side ≤ infDist x E ∧
      infDist x E ≤ (177 / 16) * Real.sqrt (n : ℝ) * q.side := by
  obtain ⟨hLo, hHi⟩ := Cube.gap_bounds_of_retained (centered_isRetained h)
  exact Cube.infDist_bounds_of_mem_enlarged hLo hHi hx

private theorem level_difference_lt_two {q p : DyadicCube n} {E : Set Vec} {x : Vec} (hn : 0 < n)
    (hq : q.Retained E) (hp : p.Retained E) (hxq : x ∈ q.enlarged) (hxp : x ∈ p.enlarged) :
    q.level - p.level < 2 := by
  have hRatio : q.side / p.side ≤ (59 / 21 : ℝ) :=
    (Cube.side_ratio_of_enlarged_intersection hn (centered_isRetained hq)
      (centered_isRetained hp) hxq hxp).2
  apply (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
  rw [zpow_sub₀ (by norm_num)]
  exact hRatio.trans_lt (by norm_num)

private theorem axis_index_difference {q : DyadicCube n} {x : Vec} (hx : x ∈ q.enlarged) (i : Fin n) :
    q.index i - (atPoint q.level x).index i ∈ Icc (-1 : ℤ) 1 := by
  have hi : |x i - q.center i| ≤ (9 / 8 : ℝ) * q.side / 2 := hx i
  rw [center_apply, lower, abs_le] at hi
  obtain ⟨hLo, hHi⟩ := hi
  have hL : (q.index i : ℝ) - 1 / 16 ≤ x i / q.side := by
    apply (le_div_iff₀ q.side_pos).mpr
    linarith only [hLo]
  have hU : x i / q.side ≤ (q.index i : ℝ) + 17 / 16 := by
    apply (div_le_iff₀ q.side_pos).mpr
    linarith only [hHi]
  have hFloorLo : ((atPoint q.level x).index i : ℝ) ≤ x i / q.side := Int.floor_le _
  have hFloorHi : x i / q.side < ((atPoint q.level x).index i : ℝ) + 1 := Int.lt_floor_add_one _
  have hA : ((atPoint q.level x).index i : ℝ) - 2 < (q.index i : ℝ) := by linarith
  have hB : (q.index i : ℝ) < ((atPoint q.level x).index i : ℝ) + 2 := by linarith
  have hA' : (atPoint q.level x).index i - 2 < q.index i := by exact_mod_cast hA
  have hB' : q.index i < (atPoint q.level x).index i + 2 := by exact_mod_cast hB
  exact ⟨by omega, by omega⟩

private theorem encard_int_three : (Icc (-1 : ℤ) 1).encard = 3 := by
  rw [← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Int.card_Icc]
  rfl

/-- The actual enlarged cubes have uniformly bounded overlap, by counting the
possible levels and grid indices. -/
theorem encard_retained_enlarged_le (E : Set Vec) (x : Vec) :
    {q : DyadicCube n | q.Retained E ∧ x ∈ q.enlarged}.encard ≤ ((3 * 3 ^ n : ℕ) : ℕ∞) := by
  let S := {q : DyadicCube n | q.Retained E ∧ x ∈ q.enlarged}
  change S.encard ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp, hxp⟩ := hS
    have hn : 0 < n := by
      by_contra! h
      have hz : n = 0 := Nat.eq_zero_of_le_zero h
      apply hp.2
      apply le_gap_iff.mpr
      intro y _
      simpa [hz] using (infDist_nonneg : 0 ≤ infDist y E)
    let f := fun q : DyadicCube n =>
      (q.level - p.level, fun i : Fin n => q.index i - (atPoint q.level x).index i)
    let T : Set (ℤ × (Fin n → ℤ)) := Icc (-1) 1 ×ˢ univ.pi (fun _ => Icc (-1) 1)
    have hMap : MapsTo f S T := by
      intro q hq
      obtain ⟨hRet, hxq⟩ := hq
      have hl := level_difference_lt_two hn hp hRet hxp hxq
      have hu := level_difference_lt_two hn hRet hp hxq hxp
      change q.level - p.level ∈ Icc (-1) 1 ∧
        (fun i : Fin n => q.index i - (atPoint q.level x).index i) ∈ univ.pi (fun _ => Icc (-1) 1)
      exact ⟨⟨by omega, by omega⟩, fun i _ => axis_index_difference hxq i⟩
    have hInj : InjOn f S := by
      intro q _ r _ hqr
      have hLvl := congrArg Prod.fst hqr
      change q.level - p.level = r.level - p.level at hLvl
      have hk : q.level = r.level := by omega
      refine DyadicCube.ext hk (funext fun i => ?_)
      have hi := congrArg (fun w : ℤ × (Fin n → ℤ) => w.2 i) hqr
      change q.index i - (atPoint q.level x).index i = r.index i - (atPoint r.level x).index i at hi
      rw [hk] at hi
      omega
    have hCard := encard_le_encard_of_injOn hMap hInj
    simpa only [T, encard_prod, encard_pi_eq_prod_encard, encard_int_three, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow] using hCard
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, encard_empty]
    exact zero_le _

/-- The ordinary cardinality bound for the enlarged cubes containing a point. -/
theorem ncard_retained_enlarged_le (E : Set Vec) (x : Vec) :
    {q : DyadicCube n | q.Retained E ∧ x ∈ q.enlarged}.ncard ≤ 3 * 3 ^ n :=
  (encard_le_coe_iff_finite_ncard_le.mp (encard_retained_enlarged_le E x)).2

/-- The same overlap bound for the family indexed by the retained cubes. -/
theorem ncard_enlarged_indices_le (E : Set Vec) (x : Vec) :
    {q : {q : DyadicCube n // q.Retained E} | x ∈ q.1.enlarged}.ncard ≤ 3 * 3 ^ n := by
  have hMap : MapsTo Subtype.val {q : {q : DyadicCube n // q.Retained E} | x ∈ q.1.enlarged}
      {q : DyadicCube n | q.Retained E ∧ x ∈ q.enlarged} := fun q hq => ⟨q.2, hq⟩
  have h := encard_le_encard_of_injOn hMap Subtype.val_injective.injOn
  exact (encard_le_coe_iff_finite_ncard_le.mp (h.trans (encard_retained_enlarged_le E x))).2

private theorem finite_bounded_cubes {a b R : ℝ} (ha : 0 < a) :
    {q : DyadicCube n | a ≤ q.side ∧ q.side ≤ b ∧ ∀ i, |q.center i| ≤ R}.Finite := by
  obtain ⟨lo, hlo⟩ := exists_mem_Ico_zpow ha (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hi, hhi⟩ := exists_mem_Ico_zpow (ha.trans_le (le_max_left a b)) (by norm_num : (1 : ℝ) < 2)
  let m : ℤ := ⌈R / a + 1⌉
  let T : Set (ℤ × (Fin n → ℤ)) := Icc lo (hi + 1) ×ˢ univ.pi (fun _ => Icc (-m) m)
  have hT : T.Finite := (Set.finite_Icc lo (hi + 1)).prod
    (Set.Finite.pi fun _ => Set.finite_Icc (-m) m)
  refine hT.of_injOn (f := fun q => (q.level, q.index)) ?_ ?_
  · rintro q ⟨hLo, hHi, hR⟩
    have hPow : StrictMono (fun k : ℤ => (2 : ℝ) ^ k) := zpow_right_strictMono₀ (by norm_num)
    refine ⟨⟨hPow.le_iff_le.mp (hlo.1.trans hLo),
      hPow.le_iff_le.mp (hHi.trans ((le_max_right a b).trans hhi.2.le))⟩, ?_⟩
    intro i _
    have hC : q.center i = ((q.index i : ℝ) + 1 / 2) * q.side := by
      rw [center_apply, lower]
      ring
    have hAbs := hR i
    rw [hC, abs_mul, abs_of_pos q.side_pos] at hAbs
    have hIdx : |(q.index i : ℝ) + 1 / 2| ≤ R / a := by
      exact (le_div_iff₀ ha).mpr ((mul_le_mul_of_nonneg_left hLo (abs_nonneg _)).trans hAbs)
    obtain ⟨hL, hU⟩ := abs_le.mp hIdx
    have hm : R / a + 1 ≤ (m : ℝ) := Int.le_ceil _
    exact ⟨by exact_mod_cast (show -(m : ℝ) ≤ (q.index i : ℝ) by linarith),
      by exact_mod_cast (show (q.index i : ℝ) ≤ (m : ℝ) by linarith)⟩
  · intro q _ p _ h
    exact DyadicCube.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- An exterior ball meets only finitely many of the actual enlarged retained cubes. -/
theorem exists_ball_finite_enlarged {E : Set Vec} (hE : IsClosed E) (hNE : E.Nonempty)
    {x : Vec} (hx : x ∉ E) :
    ∃ r > 0, {q : DyadicCube n | q.Retained E ∧ (q.enlarged ∩ ball x r).Nonempty}.Finite := by
  let d := infDist x E
  have hd : 0 < d := (hE.notMem_iff_infDist_pos hNE).mp hx
  have hn := dim_pos_of_exterior hNE hx
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let L := (63 / 16) * Real.sqrt (n : ℝ)
  let U := (177 / 16) * Real.sqrt (n : ℝ)
  have hL : 0 < L := mul_pos (by norm_num) hs
  have hU : 0 < U := mul_pos (by norm_num) hs
  let a := (d / 2) / U
  let b := (3 * d / 2) / L
  have ha : 0 < a := div_pos (half_pos hd) hU
  refine ⟨d / 2, half_pos hd, (finite_bounded_cubes (b := b) (R := ‖x‖ + d / 2 + (9 / 8) * b / 2) ha).subset ?_⟩
  rintro q ⟨hq, y, hyE, hyB⟩
  have hDist : dist y x < d / 2 := mem_ball.mp hyB
  have hDyLo : d / 2 ≤ infDist y E := by
    have hD : d ≤ infDist y E + dist x y := infDist_le_infDist_add_dist
    rw [dist_comm x y] at hD
    linarith
  have hDyHi : infDist y E ≤ 3 * d / 2 := by
    have hD : infDist y E ≤ d + dist y x := infDist_le_infDist_add_dist
    linarith
  obtain ⟨hNear, hFar⟩ := infDist_bounds_enlarged hq hyE
  have hLo : a ≤ q.side := (div_le_iff₀ hU).mpr (hDyLo.trans (by simpa only [mul_comm] using hFar))
  have hHi : q.side ≤ b := (le_div_iff₀ hL).mpr ((by simpa only [mul_comm] using hNear :
    q.side * L ≤ infDist y E).trans hDyHi)
  refine ⟨hLo, hHi, fun i => ?_⟩
  have hCd : |q.center i - y i| ≤ (9 / 8 : ℝ) * q.side / 2 := by
    rw [abs_sub_comm]
    exact hyE i
  have hXy : |y i - x i| ≤ dist y x := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le y x i
  have hNorm : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hSum1 : |q.center i| ≤ |q.center i - y i| + |y i| := by
    simpa only [sub_add_cancel] using abs_add_le (q.center i - y i) (y i)
  have hSum2 : |y i| ≤ |y i - x i| + |x i| := by
    simpa only [sub_add_cancel] using abs_add_le (y i - x i) (x i)
  linarith

/-- The actual 9/8 enlargement family is locally finite on the open complement. -/
theorem locallyFinite_retained_enlarged {E : Set Vec} (hE : IsClosed E) (hNE : E.Nonempty) :
    LocallyFinite (fun q : {q : DyadicCube n // q.Retained E} =>
      (Subtype.val : (Eᶜ : Set Vec) → Vec) ⁻¹' q.1.enlarged) := by
  intro x
  obtain ⟨r, hr, hFin⟩ := exists_ball_finite_enlarged hE hNE x.2
  refine ⟨(Subtype.val : (Eᶜ : Set Vec) → Vec) ⁻¹' ball x.1 r,
    continuous_subtype_val.continuousAt (ball_mem_nhds _ hr), ?_⟩
  refine (hFin.preimage Subtype.val_injective.injOn).subset ?_
  rintro q ⟨y, hyE, hyB⟩
  exact ⟨q.2, ⟨y.1, hyE, hyB⟩⟩

end EnlargedCover

end DyadicCube

end MathLibrary.Analysis.WhitneyDyadicCover
