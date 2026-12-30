import MathLibrary.ClassicalNumberTheory.ArithmeticFunctions
import MathLibrary.ClassicalNumberTheory.HarmonicDivisorAverages
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Divisor summation and the Dirichlet hyperbola method -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset MeasureTheory
open scoped BigOperators Topology

/-! ## Lattice counts and cutoff errors -/

/-- The number of positive divisors accumulated up to a real cutoff.
Math Workspace anchor: h-24dada664d2dcade -/
noncomputable def divisorSummatory (x : ℝ) : ℕ := divisorPrefixTotal ⌊x⌋₊

/-- The real cutoff extends the natural cutoff. Math Workspace anchor: h-24dada664d2dcade -/
@[simp] theorem divisorSummatory_natCast (n : ℕ) :
    divisorSummatory (n : ℝ) = divisorPrefixTotal n := by simp [divisorSummatory]

/-- Below one there are no positive integers to count.
Math Workspace anchor: h-24dada664d2dcade -/
theorem divisorSummatory_below_one {x : ℝ} (hx : x < 1) : divisorSummatory x = 0 := by
  rw [divisorSummatory, Nat.floor_eq_zero.mpr hx]
  simp [divisorPrefixTotal]

/-- The positive lattice square with sides through `h`.
Math Workspace anchor: h-9e7e47d9a5d8f936 -/
def latticeSquare (h : ℕ) : Finset (ℕ × ℕ) := Ioc 0 h ×ˢ Ioc 0 h

private theorem mem_latticeSquare {h : ℕ} {p : ℕ × ℕ} :
    p ∈ latticeSquare h ↔ (0 < p.1 ∧ p.1 ≤ h) ∧ (0 < p.2 ∧ p.2 ≤ h) := by
  simp [latticeSquare]

private theorem card_latticeSquare (h : ℕ) : (latticeSquare h).card = h ^ 2 := by
  simp [latticeSquare, pow_two]

private def hyperbolaPointsNat (n : ℕ) : Finset (ℕ × ℕ) :=
  (latticeSquare n).filter fun p => p.1 * p.2 ≤ n

private theorem mem_hyperbolaPointsNat {n : ℕ} {p : ℕ × ℕ} :
    p ∈ hyperbolaPointsNat n ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ n := by
  simp only [hyperbolaPointsNat, mem_filter, mem_latticeSquare]
  constructor
  · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hn⟩
    exact ⟨ha, hb, hn⟩
  · rintro ⟨ha, hb, hn⟩
    exact ⟨⟨⟨ha, (Nat.le_mul_of_pos_right _ hb).trans hn⟩,
      ⟨hb, (Nat.le_mul_of_pos_left _ ha).trans hn⟩⟩, hn⟩

/-- Ordered positive lattice points under the hyperbola with real cutoff `x`.
Math Workspace anchor: h-4de4cf9693fcd87c -/
noncomputable def hyperbolaPoints (x : ℝ) : Finset (ℕ × ℕ) := hyperbolaPointsNat ⌊x⌋₊

/-- The product inequality uses the original real cutoff.
Math Workspace anchor: h-4de4cf9693fcd87c -/
theorem mem_hyperbolaPoints {x : ℝ} (hx : 0 ≤ x) {p : ℕ × ℕ} :
    p ∈ hyperbolaPoints x ↔ 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℝ) * p.2 ≤ x := by
  rw [hyperbolaPoints, mem_hyperbolaPointsNat, Nat.le_floor_iff hx, Nat.cast_mul]

private theorem hyperbolaRowsFilter_card (n h : ℕ) (lower : ℕ → ℕ) :
    ((hyperbolaPointsNat n).filter (fun p => p.1 ≤ h ∧ lower p.1 < p.2)).card =
      ∑ a ∈ Ioc 0 h, (n / a - lower a) := by
  let rows := (hyperbolaPointsNat n).filter (fun p => p.1 ≤ h ∧ lower p.1 < p.2)
  change rows.card = _
  have hm : (rows : Set (ℕ × ℕ)).MapsTo Prod.fst (Ioc 0 h : Finset ℕ) := by
    intro p hp
    change p ∈ rows at hp
    simp only [rows, mem_filter, mem_hyperbolaPointsNat] at hp
    exact mem_Ioc.mpr ⟨hp.1.1, hp.2.1⟩
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha0, hah⟩ := mem_Ioc.mp ha
  have hfiber : rows.filter (fun p => p.1 = a) = ({a} : Finset ℕ) ×ˢ Ioc (lower a) (n / a) := by
    ext p
    rcases p with ⟨b, c⟩
    simp only [rows, mem_filter, mem_hyperbolaPointsNat, mem_product, mem_singleton, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, _, hmul⟩, _, hl⟩, rfl⟩
      exact ⟨rfl, hl, (Nat.le_div_iff_mul_le ha0).mpr (by simpa [Nat.mul_comm] using hmul)⟩
    · rintro ⟨rfl, hl, hh⟩
      refine ⟨⟨⟨ha0, (Nat.zero_le _).trans_lt hl, ?_⟩, hah, hl⟩, rfl⟩
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha0).mp hh
  simp [hfiber]

/-- The region's cardinality agrees with the divisor sum and the real-floor column sum.
Math Workspace anchor: h-4de4cf9693fcd87c -/
theorem divisorSummatory_eq_card_hyperbola (x : ℝ) :
    divisorSummatory x = (hyperbolaPoints x).card ∧
      divisorSummatory x = ∑ a ∈ Ioc 0 ⌊x⌋₊, ⌊x / (a : ℝ)⌋₊ := by
  have hrows :
      (hyperbolaPointsNat ⌊x⌋₊).filter (fun p => p.1 ≤ ⌊x⌋₊ ∧ 0 < p.2) =
        hyperbolaPointsNat ⌊x⌋₊ := by
    refine filter_eq_self.mpr fun p hp => ?_
    obtain ⟨_, hb, hn⟩ := mem_hyperbolaPointsNat.mp hp
    exact ⟨(Nat.le_mul_of_pos_right _ hb).trans hn, hb⟩
  have hc := hyperbolaRowsFilter_card ⌊x⌋₊ ⌊x⌋₊ (fun _ => 0)
  simp only [hrows, Nat.sub_zero] at hc
  rw [divisorSummatory, divisorPrefixTotal, sum_Ioc_sigma0_eq_sum_div]
  exact ⟨hc.symm, by simp only [Nat.floor_div_natCast]⟩

/-- The left strip of the hyperbola lattice. Math Workspace anchor: h-ed79f93775ef8da1 -/
noncomputable def hyperbolaRows (x : ℝ) (h : ℕ) : Finset (ℕ × ℕ) :=
  (hyperbolaPoints x).filter fun p => p.1 ≤ h

/-- The bottom strip of the hyperbola lattice. Math Workspace anchor: h-ed79f93775ef8da1 -/
noncomputable def hyperbolaColumns (x : ℝ) (h : ℕ) : Finset (ℕ × ℕ) :=
  (hyperbolaPoints x).filter fun p => p.2 ≤ h

private theorem card_hyperbolaRows (x : ℝ) (h : ℕ) :
    (hyperbolaRows x h).card = ∑ a ∈ Ioc 0 h, ⌊x / (a : ℝ)⌋₊ := by
  have he : (hyperbolaPointsNat ⌊x⌋₊).filter (fun p => p.1 ≤ h ∧ 0 < p.2) =
      hyperbolaRows x h := by
    ext p
    simp only [hyperbolaRows, hyperbolaPoints, mem_filter, mem_hyperbolaPointsNat]
    tauto
  simpa only [he, Nat.sub_zero, Nat.floor_div_natCast]
    using hyperbolaRowsFilter_card ⌊x⌋₊ h (fun _ => 0)

private theorem card_hyperbola_swap (x : ℝ) (P Q : ℕ × ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (hswap : ∀ p, P p ↔ Q p.swap) :
    ((hyperbolaPoints x).filter P).card = ((hyperbolaPoints x).filter Q).card := by
  apply card_bijective (Equiv.prodComm ℕ ℕ) (Equiv.prodComm ℕ ℕ).bijective
  intro p
  change p ∈ (hyperbolaPoints x).filter P ↔ p.swap ∈ (hyperbolaPoints x).filter Q
  simp only [hyperbolaPoints, mem_filter, mem_hyperbolaPointsNat, Prod.fst_swap, Prod.snd_swap,
    ← hswap p]
  rw [Nat.mul_comm p.2 p.1]
  tauto

/-- Evaluate the square-root cutoff and its two endpoint inequalities.
Math Workspace anchor: h-ed79f93775ef8da1 -/
theorem hyperbola_sqrt_cutoff {x : ℝ} (hx : 1 ≤ x) :
    let m := ⌊Real.sqrt x⌋₊
    1 ≤ m ∧ (m : ℝ) ^ 2 ≤ x ∧ x < ((m : ℝ) + 1) ^ 2 := by
  dsimp only
  have h0 : 0 ≤ x := by linarith
  have hm : (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg _)
  have hm' : Real.sqrt x < (⌊Real.sqrt x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.le_floor (by simpa using (Real.one_le_sqrt.mpr hx)), ?_, ?_⟩
  · calc
      _ ≤ (Real.sqrt x) ^ 2 := by gcongr
      _ = x := Real.sq_sqrt h0
  · calc
      x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt h0).symm
      _ < _ := by gcongr

/-- There are no missed points exactly when the first omitted diagonal point is outside the region.
Math Workspace anchor: h-9e7e47d9a5d8f936 -/
theorem hyperbola_missed_eq_empty {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    hyperbolaPoints x \ (hyperbolaRows x h ∪ hyperbolaColumns x h) = ∅ ↔ x < ((h : ℝ) + 1) ^ 2 := by
  have mem_missed (p : ℕ × ℕ) :
      p ∈ hyperbolaPoints x \ (hyperbolaRows x h ∪ hyperbolaColumns x h) ↔
        p ∈ hyperbolaPoints x ∧ h < p.1 ∧ h < p.2 := by
    by_cases hp : p ∈ hyperbolaPoints x <;> simp [hyperbolaRows, hyperbolaColumns, hp, not_le]
  constructor
  · intro he
    by_contra! hn
    have hm : (h + 1, h + 1) ∈ hyperbolaPoints x := (mem_hyperbolaPoints hx).mpr
      ⟨by omega, by omega, by simpa [Nat.cast_add, pow_two] using hn⟩
    have hnmem := (mem_missed _).mpr ⟨hm, by omega, by omega⟩
    simp [he] at hnmem
  · intro hlt
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hm, ha, hb⟩ := (mem_missed p).mp hp
    have ha' : (h : ℝ) + 1 ≤ p.1 := by exact_mod_cast ha
    have hb' : (h : ℝ) + 1 ≤ p.2 := by exact_mod_cast hb
    have hab : ((h : ℝ) + 1) ^ 2 ≤ (p.1 : ℝ) * p.2 := by
      rw [pow_two]
      gcongr
    exact hlt.not_ge (hab.trans ((mem_hyperbolaPoints hx).mp hm).2.2)

/-- The entire cutoff square lies in the region exactly when its upper corner does.
Math Workspace anchor: h-9e7e47d9a5d8f936 -/
theorem latticeSquare_outside_eq_empty {x : ℝ} (hx : 0 ≤ x) {h : ℕ} (hh : 0 < h) :
    latticeSquare h \ hyperbolaPoints x = ∅ ↔ (h : ℝ) ^ 2 ≤ x := by
  constructor
  · intro he
    have hhmem : (h, h) ∈ latticeSquare h := mem_latticeSquare.mpr ⟨⟨hh, le_rfl⟩, ⟨hh, le_rfl⟩⟩
    have hxy : (h, h) ∈ hyperbolaPoints x := by
      by_contra hbad
      have := mem_sdiff.mpr ⟨hhmem, hbad⟩
      simp [he] at this
    simpa [pow_two] using ((mem_hyperbolaPoints hx).mp hxy).2.2
  · intro hn
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hp', hnp⟩ := mem_sdiff.mp hp
    obtain ⟨⟨ha, hal⟩, ⟨hb, hbl⟩⟩ := mem_latticeSquare.mp hp'
    refine hnp ((mem_hyperbolaPoints hx).mpr ⟨ha, hb, le_trans ?_ hn⟩)
    rw [pow_two]
    gcongr

/-- The signed estimate obtained by subtracting the entire cutoff square.
Math Workspace anchor: h-9e7e47d9a5d8f936 -/
noncomputable def hyperbolaCutoffEstimate (x : ℝ) (h : ℕ) : ℤ :=
  2 * ((∑ a ∈ Ioc 0 h, ⌊x / (a : ℝ)⌋₊ : ℕ) : ℤ) - (h : ℤ) ^ 2

private theorem hyperbola_strip_intersection (x : ℝ) (h : ℕ) :
    hyperbolaRows x h ∩ hyperbolaColumns x h = latticeSquare h ∩ hyperbolaPoints x := by
  ext p
  constructor
  · intro hp
    have ha := mem_filter.mp (mem_inter.mp hp).1
    have hb := mem_filter.mp (mem_inter.mp hp).2
    have hp' := mem_hyperbolaPointsNat.mp ha.1
    exact mem_inter.mpr ⟨mem_latticeSquare.mpr ⟨⟨hp'.1, ha.2⟩, ⟨hp'.2.1, hb.2⟩⟩, ha.1⟩
  · intro hp
    obtain ⟨hq, hp'⟩ := mem_inter.mp hp
    have h := mem_latticeSquare.mp hq
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hp', h.1.2⟩, mem_filter.mpr ⟨hp', h.2.2⟩⟩

/-- The signed error is the number of uncovered points plus the excess square subtraction.
Math Workspace anchor: h-9e7e47d9a5d8f936 -/
theorem hyperbolaCutoff_gap (x : ℝ) (h : ℕ) :
    let covered := hyperbolaRows x h ∪ hyperbolaColumns x h
    (divisorSummatory x : ℤ) - hyperbolaCutoffEstimate x h =
      (((hyperbolaPoints x \ covered).card : ℕ) : ℤ) +
        (((latticeSquare h \ hyperbolaPoints x).card : ℕ) : ℤ) := by
  let R := hyperbolaPoints x
  let A := hyperbolaRows x h
  let B := hyperbolaColumns x h
  let Q := latticeSquare h
  have hAB : A.card = B.card :=
    card_hyperbola_swap x (fun p => p.1 ≤ h) (fun p => p.2 ≤ h) (fun _ => Iff.rfl)
  have hsub : A ∪ B ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
  have hI : A ∩ B = Q ∩ R := hyperbola_strip_intersection x h
  have hu := card_union_add_card_inter A B
  have hr := card_sdiff_add_card_eq_card hsub
  have hq := card_sdiff_add_card_inter Q R
  rw [← hI, show Q.card = h ^ 2 from card_latticeSquare h] at hq
  change (divisorSummatory x : ℤ) - hyperbolaCutoffEstimate x h =
    (((R \ (A ∪ B)).card : ℕ) : ℤ) + (((Q \ R).card : ℕ) : ℤ)
  rw [(divisorSummatory_eq_card_hyperbola x).1, hyperbolaCutoffEstimate, ← card_hyperbolaRows]
  change (R.card : ℤ) - (2 * (A.card : ℤ) - (h : ℤ) ^ 2) = _
  have hpow : ((h ^ 2 : ℕ) : ℤ) = (h : ℤ) ^ 2 := by norm_cast
  omega

/-- Equality in the cutoff estimate holds precisely at the square-root cutoff.
Math Workspace anchor: h-9e7e47d9a5d8f936 -/
theorem hyperbolaCutoff_le_and_eq_iff {x : ℝ} (hx : 1 ≤ x) {h : ℕ} (hh : 0 < h) :
    hyperbolaCutoffEstimate x h ≤ (divisorSummatory x : ℤ) ∧
      (hyperbolaCutoffEstimate x h = (divisorSummatory x : ℤ) ↔
        (h : ℝ) ^ 2 ≤ x ∧ x < ((h : ℝ) + 1) ^ 2) := by
  have h0 : 0 ≤ x := by linarith
  have he := hyperbolaCutoff_gap x h
  refine ⟨by omega, ?_⟩
  have hzero : hyperbolaCutoffEstimate x h = (divisorSummatory x : ℤ) ↔
      (hyperbolaPoints x \ (hyperbolaRows x h ∪ hyperbolaColumns x h)).card = 0 ∧
        (latticeSquare h \ hyperbolaPoints x).card = 0 := by
    dsimp only at he
    omega
  rw [hzero, card_eq_zero, card_eq_zero, latticeSquare_outside_eq_empty h0 hh,
    hyperbola_missed_eq_empty h0]
  tauto

/-- At the square-root cutoff the two strips cover the region and overlap on the whole square.
Math Workspace anchor: h-ed79f93775ef8da1 -/
theorem hyperbolaSplit_sets {x : ℝ} (hx : 1 ≤ x) :
    let m := ⌊Real.sqrt x⌋₊
    hyperbolaRows x m ∪ hyperbolaColumns x m = hyperbolaPoints x ∧
      hyperbolaRows x m ∩ hyperbolaColumns x m = latticeSquare m := by
  let m := ⌊Real.sqrt x⌋₊
  have h0 : 0 ≤ x := by linarith
  obtain ⟨hm, hl, hu⟩ := hyperbola_sqrt_cutoff hx
  have h₁ := (hyperbola_missed_eq_empty h0 m).mpr hu
  have h₂ := (latticeSquare_outside_eq_empty h0 hm).mpr hl
  refine ⟨subset_antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    (sdiff_eq_empty_iff_subset.mp h₁), ?_⟩
  exact (hyperbola_strip_intersection x m).trans (inter_eq_left.mpr (sdiff_eq_empty_iff_subset.mp h₂))

/-- An undersized cutoff misses points only, and an oversized cutoff subtracts excess points only.
Math Workspace anchor: h-9e7e47d9a5d8f936 -/
theorem hyperbolaCutoff_small_large {x : ℝ} (hx : 1 ≤ x) {h : ℕ} (hh : 0 < h) :
    let m := ⌊Real.sqrt x⌋₊
    let missed := hyperbolaPoints x \ (hyperbolaRows x h ∪ hyperbolaColumns x h)
    let excess := latticeSquare h \ hyperbolaPoints x
    (h < m → missed.Nonempty ∧ excess = ∅) ∧
      (m < h → missed = ∅ ∧ excess.Nonempty) := by
  let m := ⌊Real.sqrt x⌋₊
  have h0 : 0 ≤ x := by linarith
  obtain ⟨_, hl, hu⟩ := hyperbola_sqrt_cutoff hx
  dsimp only
  simp only [nonempty_iff_ne_empty, Ne, hyperbola_missed_eq_empty h0, latticeSquare_outside_eq_empty h0 hh]
  constructor
  · intro hlt
    have hle : (h : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    have hsquare : ((h : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
    refine ⟨not_lt_of_ge (hsquare.trans hl), le_trans ?_ hl⟩
    gcongr
  · intro hlt
    have hle : (m : ℝ) + 1 ≤ h := by exact_mod_cast hlt
    have hsquare : ((m : ℝ) + 1) ^ 2 ≤ (h : ℝ) ^ 2 := by gcongr
    refine ⟨lt_of_lt_of_le (hu.trans_le hsquare) ?_, (hu.trans_le hsquare).not_ge⟩
    gcongr
    linarith

/-- The square-root decomposition for every real cutoff at least one.
Math Workspace anchor: h-ed79f93775ef8da1 -/
theorem divisorSummatory_hyperbola {x : ℝ} (hx : 1 ≤ x) :
    let m := ⌊Real.sqrt x⌋₊
    (divisorSummatory x : ℤ) =
      2 * ((∑ a ∈ Ioc 0 m, ⌊x / (a : ℝ)⌋₊ : ℕ) : ℤ) - (m : ℤ) ^ 2 := by
  obtain ⟨hm, hl, hu⟩ := hyperbola_sqrt_cutoff hx
  exact ((hyperbolaCutoff_le_and_eq_iff hx hm).2.mpr ⟨hl, hu⟩).symm

private theorem hyperbola_sqrtCutoff_le {x : ℝ} (hx : 1 ≤ x) {p : ℕ × ℕ}
    (hp : p ∈ hyperbolaPoints x) (hlt : p.1 ≤ p.2) : p.1 ≤ ⌊Real.sqrt x⌋₊ := by
  have hp' := (mem_hyperbolaPoints (by linarith : 0 ≤ x)).mp hp
  have hxy : (p.1 : ℝ) ^ 2 ≤ x := by
    refine le_trans ?_ hp'.2.2
    rw [pow_two]
    gcongr
  exact Nat.le_floor ((Real.le_sqrt (by positivity) (by linarith)).2 hxy)

private theorem card_hyperbola_diagonal {x : ℝ} (hx : 1 ≤ x) :
    ((hyperbolaPoints x).filter (fun p => p.1 = p.2)).card = ⌊Real.sqrt x⌋₊ := by
  let m := ⌊Real.sqrt x⌋₊
  have eq_map :
      (hyperbolaPoints x).filter (fun p => p.1 = p.2) =
        (Ioc 0 m).map ⟨fun k => (k, k), fun _ _ h => congrArg Prod.fst h⟩ := by
    ext p
    constructor
    · intro hp
      obtain ⟨hmem, he⟩ := mem_filter.mp hp
      refine mem_map.mpr ⟨p.1, mem_Ioc.mpr ⟨?_, hyperbola_sqrtCutoff_le hx hmem he.le⟩, ?_⟩
      · exact ((mem_hyperbolaPoints (by linarith : 0 ≤ x)).mp hmem).1
      · exact Prod.ext rfl he
    · intro hp
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hp
      obtain ⟨hk0, hkm⟩ := mem_Ioc.mp hk
      refine mem_filter.mpr ⟨(mem_hyperbolaPoints (by linarith : 0 ≤ x)).mpr ⟨hk0, hk0, ?_⟩, rfl⟩
      obtain ⟨_, hlow, _⟩ := hyperbola_sqrt_cutoff hx
      change (k : ℝ) * k ≤ x
      refine le_trans ?_ hlow
      rw [pow_two]
      gcongr
  rw [eq_map, card_map]
  simp [m]

private theorem card_hyperbola_strict_upper {x : ℝ} (hx : 1 ≤ x) :
    ((hyperbolaPoints x).filter (fun p => p.1 < p.2)).card =
      ∑ a ∈ Ioc 0 ⌊Real.sqrt x⌋₊, (⌊x / (a : ℝ)⌋₊ - a) := by
  have he : (hyperbolaPointsNat ⌊x⌋₊).filter (fun p => p.1 ≤ ⌊Real.sqrt x⌋₊ ∧ p.1 < p.2) =
      (hyperbolaPoints x).filter (fun p => p.1 < p.2) := by
    ext p
    change p ∈ (hyperbolaPoints x).filter (fun p => p.1 ≤ ⌊Real.sqrt x⌋₊ ∧ p.1 < p.2) ↔ _
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hyperbola_sqrtCutoff_le hx h.1 h.2.le, h.2⟩⟩
  simpa only [he, Nat.floor_div_natCast]
    using hyperbolaRowsFilter_card ⌊x⌋₊ ⌊Real.sqrt x⌋₊ (fun a => a)

/-- Exercise 5.1 counts unordered pairs using the representative with first coordinate at most
the second. Math Workspace anchor: h-440299570a391107 -/
theorem hyperbola_unordered_pairs {x : ℝ} (hx : 1 ≤ x) :
    let m := ⌊Real.sqrt x⌋₊
    divisorSummatory x = m + 2 * ∑ a ∈ Ioc 0 m, (⌊x / (a : ℝ)⌋₊ - a) ∧
      ((hyperbolaPoints x).filter (fun p => p.1 ≤ p.2)).card = (divisorSummatory x + m) / 2 ∧
      divisorSummatory x % 2 = m % 2 := by
  let R := hyperbolaPoints x
  let U := R.filter (fun p => p.1 < p.2)
  let D := R.filter (fun p => p.1 = p.2)
  let L := R.filter (fun p => p.2 < p.1)
  let W := R.filter (fun p => p.1 ≤ p.2)
  have hUL : U.card = L.card := card_hyperbola_swap x _ _ (fun _ => Iff.rfl)
  have hU : U.card = _ := card_hyperbola_strict_upper hx
  have hD : D.card = _ := card_hyperbola_diagonal hx
  have hW : W = U ∪ D := by
    ext p
    simp only [W, U, D, mem_filter, mem_union, ← and_or_left, le_iff_lt_or_eq]
  have hR : R = W ∪ L := by
    ext p
    simp only [W, L, mem_filter, mem_union, ← and_or_left, le_or_gt, and_true]
  have hd₁ : Disjoint U D := disjoint_left.mpr fun _ hp hq =>
    (mem_filter.mp hp).2.ne (mem_filter.mp hq).2
  have hd₂ : Disjoint W L := disjoint_left.mpr fun _ hp hq =>
    (mem_filter.mp hq).2.not_ge (mem_filter.mp hp).2
  have hc₁ : W.card = U.card + D.card := by rw [hW, card_union_of_disjoint hd₁]
  have hc₂ : R.card = W.card + L.card := by rw [← card_union_of_disjoint hd₂, ← hR]
  have hs : divisorSummatory x = R.card := (divisorSummatory_eq_card_hyperbola x).1
  change divisorSummatory x = _ ∧ W.card = _ ∧ _
  omega

private theorem square_le_iff_le_cutoff {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (k : ℝ) ^ 2 ≤ x ↔ k ≤ ⌊Real.sqrt x⌋₊ := by
  rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (by positivity) hx]

/-- Grouping by the product gives the same parity result, since only square products have an
odd divisor count. Math Workspace anchor: h-440299570a391107 -/
theorem divisorSummatory_odd_iff_odd_sqrt_floor {x : ℝ} (hx : 0 ≤ x) :
    Odd (divisorSummatory x) ↔ Odd ⌊Real.sqrt x⌋₊ := by
  let m := ⌊Real.sqrt x⌋₊
  let oddCounts := (Ioc 0 ⌊x⌋₊).filter (fun n => Odd (sigma 0 n))
  have hsq : oddCounts = (Ioc 0 m).image (fun k => k ^ 2) := by
    ext n
    simp only [oddCounts, mem_filter, mem_image, mem_Ioc]
    constructor
    · rintro ⟨⟨hn0, hnx⟩, ho⟩
      obtain ⟨k, hk, rfl⟩ := (odd_divisor_count_iff_square hn0.ne').mp ho
      exact ⟨k, ⟨hk, (square_le_iff_le_cutoff hx k).mp (by
        exact_mod_cast (Nat.le_floor_iff hx).mp hnx)⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hkm⟩, rfl⟩
      have hk0 : 0 < k ^ 2 := by positivity
      refine ⟨⟨hk0, Nat.le_floor ?_⟩, (odd_divisor_count_iff_square hk0.ne').mpr ⟨k, hk, rfl⟩⟩
      push_cast
      exact (square_le_iff_le_cutoff hx k).mpr hkm
  have hcard : oddCounts.card = m := by
    rw [hsq, card_image_of_injective _ (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0))]
    simp
  rw [divisorSummatory, divisorPrefixTotal, odd_sum_iff_odd_card_odd]
  exact iff_of_eq (congrArg Odd hcard)

private theorem mem_hyperbolaPoints_natCast (n : ℕ) (p : ℕ × ℕ) :
    p ∈ hyperbolaPoints (n : ℝ) ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ n := by
  simp [hyperbolaPoints, mem_hyperbolaPointsNat]

/-- At a positive perfect square, using the strict square-root cutoff misses exactly one point.
Math Workspace anchor: h-ed79f93775ef8da1 -/
theorem hyperbola_strict_square_corner (k : ℕ) (hk : 0 < k) :
    let x := (k : ℝ) ^ 2
    hyperbolaPoints x \ (hyperbolaRows x (k - 1) ∪ hyperbolaColumns x (k - 1)) = {(k, k)} := by
  dsimp only
  rw [← Nat.cast_pow]
  refine Finset.ext fun p => ?_
  simp only [Finset.mem_sdiff, hyperbolaRows, hyperbolaColumns, mem_filter, mem_union,
    mem_singleton, mem_hyperbolaPoints_natCast]
  constructor
  · rintro ⟨⟨ha, hb, hp⟩, hmiss⟩
    have hka : k ≤ p.1 := by
      by_contra hn
      exact hmiss (Or.inl ⟨⟨ha, hb, hp⟩, by omega⟩)
    have hkb : k ≤ p.2 := by
      by_contra hn
      exact hmiss (Or.inr ⟨⟨ha, hb, hp⟩, by omega⟩)
    refine Prod.ext (le_antisymm ?_ hka) (le_antisymm ?_ hkb)
    · by_contra! hlt
      have ha' := Nat.mul_lt_mul_of_pos_right hlt hk
      have h₁ := (Nat.mul_le_mul_left p.1 hkb).trans hp
      exact (not_lt_of_ge h₁) (by simpa only [pow_two] using ha')
    · by_contra! hlt
      have hb' := Nat.mul_lt_mul_of_pos_left hlt hk
      have h₂ := (Nat.mul_le_mul_right p.2 hka).trans hp
      exact (not_lt_of_ge h₂) (by simpa only [pow_two] using hb')
  · rintro rfl
    exact ⟨⟨hk, hk, by rw [pow_two]⟩, by simp [show ¬ k ≤ k - 1 by omega]⟩

private theorem cutoffEstimate_natCast (n h : ℕ) :
    hyperbolaCutoffEstimate (n : ℝ) h =
      2 * ((∑ a ∈ Ioc 0 h, n / a : ℕ) : ℤ) - (h : ℤ) ^ 2 := by
  simp only [hyperbolaCutoffEstimate, Nat.floor_div_natCast, Nat.floor_natCast]

private theorem divisorSummatory_25 : divisorSummatory 25 = 87 := by
  change divisorSummatory ((25 : ℕ) : ℝ) = 87
  rw [divisorSummatory_natCast]
  decide

/-- Exact totals and the two wrong cutoff estimates in example 5.4.
Math Workspace anchor: h-4f83ee76b6d95dfd -/
theorem hyperbola_examples_24_25 :
    divisorSummatory 24 = 84 ∧ divisorSummatory 25 = 87 ∧
      hyperbolaCutoffEstimate 24 5 = 83 ∧ hyperbolaCutoffEstimate 25 4 = 86 := by
  refine ⟨?_, divisorSummatory_25, ?_, ?_⟩
  · change divisorSummatory ((24 : ℕ) : ℝ) = 84
    rw [divisorSummatory_natCast]
    decide
  · change hyperbolaCutoffEstimate ((24 : ℕ) : ℝ) 5 = _
    rw [cutoffEstimate_natCast]
    decide
  · change hyperbolaCutoffEstimate ((25 : ℕ) : ℝ) 4 = _
    rw [cutoffEstimate_natCast]
    decide

/-- The two square-root cutoffs in example 5.4.
Math Workspace anchor: h-4f83ee76b6d95dfd -/
theorem hyperbola_square_root_examples : ⌊Real.sqrt 24⌋₊ = 4 ∧ ⌊Real.sqrt 25⌋₊ = 5 := by
  change ⌊Real.sqrt ((24 : ℕ) : ℝ)⌋₊ = 4 ∧ ⌊Real.sqrt ((25 : ℕ) : ℝ)⌋₊ = 5
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact ⟨(Nat.eq_sqrt'.mpr (by decide)).symm, Nat.sqrt_eq' 5⟩

/-- The excess subtraction at 24 and the missing corner at 25.
Math Workspace anchor: h-4f83ee76b6d95dfd -/
theorem hyperbola_wrong_cutoff_corners :
    hyperbolaPoints 24 \ (hyperbolaRows 24 5 ∪ hyperbolaColumns 24 5) = ∅ ∧
      latticeSquare 5 \ hyperbolaPoints 24 = {(5, 5)} ∧
      hyperbolaPoints 25 \ (hyperbolaRows 25 4 ∪ hyperbolaColumns 25 4) = {(5, 5)} := by
  refine ⟨(hyperbola_missed_eq_empty (by norm_num) 5).mpr (by norm_num), ?_, ?_⟩
  · refine Finset.ext fun p => ?_
    change p ∈ latticeSquare 5 \ hyperbolaPoints ((24 : ℕ) : ℝ) ↔ _
    rw [Finset.mem_sdiff, mem_latticeSquare, mem_hyperbolaPoints_natCast, mem_singleton]
    constructor
    · rintro ⟨⟨⟨ha0, ha⟩, ⟨hb0, hb⟩⟩, hnot⟩
      have hmul : ¬ p.1 * p.2 ≤ 24 := fun hp => hnot ⟨ha0, hb0, hp⟩
      refine Prod.ext (le_antisymm ha ?_) (le_antisymm hb ?_)
      · by_contra! hl
        exact hmul ((Nat.mul_le_mul (show p.1 ≤ 4 by omega) hb).trans (by decide))
      · by_contra! hl
        exact hmul ((Nat.mul_le_mul ha (show p.2 ≤ 4 by omega)).trans (by decide))
    · rintro rfl
      decide
  · convert hyperbola_strict_square_corner 5 (by decide) using 1
    norm_num

/-- The intersection of the first five strips at 24 contains exactly 24 points.
Math Workspace anchor: h-4f83ee76b6d95dfd -/
theorem hyperbola_overlap_24 :
    (hyperbolaRows 24 5 ∩ hyperbolaColumns 24 5).card = 24 := by
  rw [hyperbola_strip_intersection]
  have h := card_sdiff_add_card_inter (latticeSquare 5) (hyperbolaPoints 24)
  rw [hyperbola_wrong_cutoff_corners.2.1, card_singleton, card_latticeSquare] at h
  omega

/-- The increase from 24 to 25 consists of all three ordered factor pairs of 25.
Math Workspace anchor: h-4f83ee76b6d95dfd -/
theorem hyperbola_new_points_25 :
    hyperbolaPoints 25 \ hyperbolaPoints 24 = {(1, 25), (25, 1), (5, 5)} := by
  refine Finset.ext fun p => ?_
  change p ∈ hyperbolaPoints ((25 : ℕ) : ℝ) \ hyperbolaPoints ((24 : ℕ) : ℝ) ↔ _
  rw [Finset.mem_sdiff, mem_hyperbolaPoints_natCast, mem_hyperbolaPoints_natCast]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨ha, hb, hp⟩, hn⟩
    have hprod : p.1 * p.2 = 25 := by
      have : ¬ p.1 * p.2 ≤ 24 := fun h => hn ⟨ha, hb, h⟩
      omega
    have hdvd : p.1 ∈ (25 : ℕ).divisors := Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, by decide⟩
    rw [show (25 : ℕ).divisors = {1, 5, 25} by decide] at hdvd
    simp only [mem_insert, mem_singleton] at hdvd
    rcases hdvd with ha' | ha' | ha' <;> rw [ha'] at hprod
    · exact Or.inl (Prod.ext ha' (by omega))
    · exact Or.inr (Or.inr (Prod.ext ha' (by omega)))
    · exact Or.inr (Or.inl (Prod.ext ha' (by omega)))
  · rintro (rfl | rfl | rfl) <;> decide

/-- At 25 the unordered count is 46. Math Workspace anchor: h-440299570a391107 -/
theorem hyperbola_unordered_25 :
    ((hyperbolaPoints 25).filter (fun p => p.1 ≤ p.2)).card = 46 := by
  have h := (hyperbola_unordered_pairs (x := 25) (by norm_num)).2.1
  have hm : ⌊Real.sqrt 25⌋₊ = 5 := by
    change ⌊Real.sqrt ((25 : ℕ) : ℝ)⌋₊ = 5
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.sqrt_eq' 5
  rw [divisorSummatory_25, hm] at h
  exact h

/-! ## The harmonic remainder -/

/-- The harmonic remainder after subtracting the logarithm and Euler's constant.
Math Workspace anchor: h-a40a9f14ceb07ac1 -/
noncomputable def harmonicEulerRemainder (m : ℕ) : ℝ :=
  (harmonic m : ℝ) - Real.log m - Real.eulerMascheroniConstant

/-- The standard harmonic limit gives a remainder tending to zero.
Math Workspace anchor: h-a40a9f14ceb07ac1 -/
theorem harmonicEulerRemainder_tendsto : Tendsto harmonicEulerRemainder atTop (𝓝 0) := by
  simpa only [harmonicEulerRemainder, sub_self]
    using Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant

/-- The elementary one-sided bound on the harmonic remainder.
Math Workspace anchor: h-a40a9f14ceb07ac1 -/
theorem harmonicEulerRemainder_bounds {m : ℕ} (hm : 0 < m) :
    0 < harmonicEulerRemainder m ∧ harmonicEulerRemainder m ≤ 1 / (m : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h₁ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  simp only [Real.eulerMascheroniSeq', hm.ne', if_false] at h₁
  have h₂ := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  simp only [Real.eulerMascheroniSeq] at h₂
  have h₃ := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (m : ℝ) + 1) hm')
  rw [Real.log_div (by positivity) hm'.ne'] at h₃
  have he : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
  rw [he] at h₃
  unfold harmonicEulerRemainder
  constructor <;> linarith

private theorem integral_right_gap (a b : ℝ) :
    (∫ t in a..b, b - t) = (b - a) ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => b) (g := fun t : ℝ => t)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- A single decrease of the harmonic remainder as an integral on the unit interval.
Math Workspace anchor: h-a40a9f14ceb07ac1 -/
theorem harmonicEulerRemainder_step_integral {m : ℕ} (hm : 0 < m) :
    harmonicEulerRemainder m - harmonicEulerRemainder (m + 1) =
      ∫ t in (m : ℝ)..(m : ℝ) + 1, (t⁻¹ - ((m : ℝ) + 1)⁻¹) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (m : ℝ) ((m : ℝ) + 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact continuousOn_id.inv₀ fun t ht => (hm'.trans_le ht.1).ne'
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const, integral_inv_of_pos hm' (by positivity),
    Real.log_div (by positivity) hm'.ne', intervalIntegral.integral_const]
  simp only [smul_eq_mul, add_sub_cancel_left, one_mul, harmonicEulerRemainder, harmonic_succ,
    Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
  ring

private theorem harmonicEulerRemainder_sharp_step {m : ℕ} (hm : 0 < m) :
    let a : ℝ := m
    let b := a + 1
    1 / (2 * b ^ 2) < harmonicEulerRemainder m - harmonicEulerRemainder (m + 1) ∧
      harmonicEulerRemainder m - harmonicEulerRemainder (m + 1) < 1 / (2 * a * b) := by
  let a : ℝ := m
  let b := a + 1
  let f (t : ℝ) := t⁻¹ - b⁻¹
  let lower (t : ℝ) := (b - t) / b ^ 2
  let upper (t : ℝ) := (b - t) / (a * b)
  have ha : 0 < a := by change 0 < (m : ℝ); exact_mod_cast hm
  have hab : a < b := by dsimp [b]; linarith
  have hb := ha.trans hab
  have hR : harmonicEulerRemainder m - harmonicEulerRemainder (m + 1) = ∫ t in a..b, f t :=
    harmonicEulerRemainder_step_integral hm
  have hf : ContinuousOn f (Set.Icc a b) :=
    (continuousOn_id.inv₀ fun t ht => (ha.trans_le ht.1).ne').sub continuousOn_const
  have hl : ContinuousOn lower (Set.Icc a b) := (continuousOn_const.sub continuousOn_id).div_const _
  have hu : ContinuousOn upper (Set.Icc a b) := (continuousOn_const.sub continuousOn_id).div_const _
  have hrewrite (t : ℝ) (ht : 0 < t) : f t = (b - t) / (t * b) := by
    dsimp only [f]
    field_simp
  have hl_le (t : ℝ) (ht : t ∈ Set.Icc a b) : lower t ≤ f t := by
    rw [hrewrite t (ha.trans_le ht.1)]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2)
      (mul_pos (ha.trans_le ht.1) hb) (by rw [pow_two]; exact mul_le_mul_of_nonneg_right ht.2 hb.le)
  have hu_le (t : ℝ) (ht : t ∈ Set.Icc a b) : f t ≤ upper t := by
    rw [hrewrite t (ha.trans_le ht.1)]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2) (mul_pos ha hb)
      (mul_le_mul_of_nonneg_right ht.1 hb.le)
  let mid := a + 1 / 2
  have ham : a < mid := by dsimp [mid]; linarith
  have hmb : mid < b := by dsimp [mid, b]; linarith
  have hmid := ha.trans ham
  have hl_lt : lower mid < f mid := by
    rw [hrewrite mid hmid]
    exact div_lt_div_of_pos_left (sub_pos.mpr hmb) (mul_pos hmid hb)
      (by rw [pow_two]; gcongr)
  have hu_lt : f mid < upper mid := by
    rw [hrewrite mid hmid]
    exact div_lt_div_of_pos_left (sub_pos.mpr hmb) (mul_pos ha hb) (by gcongr)
  have h₁ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab hl hf (fun t ht => hl_le t ⟨ht.1.le, ht.2⟩) ⟨mid, ⟨ham.le, hmb.le⟩, hl_lt⟩
  have h₂ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab hf hu (fun t ht => hu_le t ⟨ht.1.le, ht.2⟩) ⟨mid, ⟨ham.le, hmb.le⟩, hu_lt⟩
  have hdelta : b - a = 1 := by dsimp [b]; ring
  have hlint : (∫ t in a..b, lower t) = 1 / (2 * b ^ 2) := by
    rw [show lower = (fun t => (b - t) / b ^ 2) by rfl, intervalIntegral.integral_div,
      integral_right_gap, hdelta]
    field_simp
  have huint : (∫ t in a..b, upper t) = 1 / (2 * a * b) := by
    rw [show upper = (fun t => (b - t) / (a * b)) by rfl, intervalIntegral.integral_div,
      integral_right_gap, hdelta]
    field_simp
  rw [hlint, ← hR] at h₁
  rw [huint, ← hR] at h₂
  exact ⟨h₁, h₂⟩

private theorem harmonicEulerRemainder_telescoping_step {m : ℕ} (hm : 0 < m) :
    let a : ℝ := m
    1 / (2 * (a + 1)) - 1 / (2 * (a + 2)) <
      harmonicEulerRemainder m - harmonicEulerRemainder (m + 1) ∧
    harmonicEulerRemainder m - harmonicEulerRemainder (m + 1) <
      1 / (2 * a) - 1 / (2 * (a + 1)) := by
  let a : ℝ := m
  change 1 / (2 * (a + 1)) - 1 / (2 * (a + 2)) < _ ∧ _ < 1 / (2 * a) - 1 / (2 * (a + 1))
  have ha : 0 < a := by change 0 < (m : ℝ); exact_mod_cast hm
  obtain ⟨hl, hu⟩ := harmonicEulerRemainder_sharp_step hm
  have hlo : 1 / (2 * (a + 1)) - 1 / (2 * (a + 2)) = 1 / (2 * (a + 1) * (a + 2)) := by
    field_simp; ring
  have hhi : 1 / (2 * a) - 1 / (2 * (a + 1)) = 1 / (2 * a * (a + 1)) := by
    field_simp; ring
  rw [hlo, hhi]
  refine ⟨lt_trans ?_ hl, hu⟩
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  rw [pow_two, ← mul_assoc]
  gcongr
  linarith

private theorem shifted_half_reciprocal_tendsto (c : ℕ) :
    Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + c))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, div_mul_eq_div_div]
    using (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp (tendsto_add_atTop_nat c)

/-- Exercise 5.3 retains strictness at the limit by isolating the first positive gap.
Math Workspace anchor: h-63d58a8d57a06c22 -/
theorem harmonicEulerRemainder_sharp {m : ℕ} (hm : 0 < m) :
    1 / (2 * ((m : ℝ) + 1)) < harmonicEulerRemainder m ∧
      harmonicEulerRemainder m < 1 / (2 * (m : ℝ)) := by
  let L (n : ℕ) := harmonicEulerRemainder (n + 1) - 1 / (2 * ((n : ℝ) + 2))
  let U (n : ℕ) := harmonicEulerRemainder (n + 1) - 1 / (2 * ((n : ℝ) + 1))
  have ha : StrictAnti L := strictAnti_nat_of_succ_lt fun n => by
    have h := (harmonicEulerRemainder_telescoping_step (Nat.succ_pos n)).1
    norm_num [Nat.cast_add, add_assoc] at h
    simp only [L, Nat.cast_add, Nat.cast_one, add_assoc]
    norm_num
    linarith
  have hu : StrictMono U := strictMono_nat_of_lt_succ fun n => by
    have h := (harmonicEulerRemainder_telescoping_step (Nat.succ_pos n)).2
    norm_num [Nat.cast_add, add_assoc] at h
    simp only [U, Nat.cast_add, Nat.cast_one, add_assoc]
    norm_num
    linarith
  have ht := harmonicEulerRemainder_tendsto.comp (tendsto_add_atTop_nat 1)
  have htL : Tendsto L atTop (𝓝 0) := by
    simpa [L, Function.comp_def] using (ht.sub (shifted_half_reciprocal_tendsto 2))
  have htU : Tendsto U atTop (𝓝 0) := by
    simpa [U, Function.comp_def] using (ht.sub (shifted_half_reciprocal_tendsto 1))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hl : 0 < L n := (ha.antitone.le_of_tendsto htL (n + 1)).trans_lt (ha (Nat.lt_succ_self n))
  have hh : U n < 0 := (hu (Nat.lt_succ_self n)).trans_le (hu.monotone.ge_of_tendsto htU (n + 1))
  norm_num [L, U, Nat.cast_succ, add_assoc] at hl hh ⊢
  exact ⟨by linarith, by linarith⟩

/-- The scaled harmonic remainder tends to one half.
Math Workspace anchor: h-63d58a8d57a06c22 -/
theorem harmonicEulerRemainder_scaled_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * harmonicEulerRemainder n) atTop (𝓝 (1 / 2)) := by
  have hl : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
    simpa only [Nat.cast_one, sub_zero] using
      tendsto_const_nhds.sub (shifted_half_reciprocal_tendsto 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have he : (1 / 2 : ℝ) - 1 / (2 * ((n : ℝ) + 1)) = n * (1 / (2 * ((n : ℝ) + 1))) := by
      field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (harmonicEulerRemainder_sharp (by omega : 0 < n)).1.le hn'.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h := mul_le_mul_of_nonneg_left (harmonicEulerRemainder_sharp (by omega : 0 < n)).2.le hn'.le
    calc
      _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := h
      _ = 1 / 2 := by field_simp

/-! ## The two-term estimate -/

/-- The fractional parts in the square-root column sum.
Math Workspace anchor: h-93cd335c61abbd38 -/
noncomputable def hyperbolaFractionalSum (x : ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ Ioc 0 m, (x / (a : ℝ) - (⌊x / (a : ℝ)⌋₊ : ℝ))

private theorem hyperbolaFractionalSum_bounds {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    0 ≤ hyperbolaFractionalSum x m ∧ hyperbolaFractionalSum x m < (m : ℝ) := by
  have hlocal (a : ℕ) :
      0 ≤ x / (a : ℝ) - (⌊x / (a : ℝ)⌋₊ : ℝ) ∧
        x / (a : ℝ) - (⌊x / (a : ℝ)⌋₊ : ℝ) < 1 := by
    exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)), by linarith [Nat.lt_floor_add_one (x / (a : ℝ))]⟩
  refine ⟨sum_nonneg (fun a _ => (hlocal a).1), ?_⟩
  have hm' : (Ioc 0 m).Nonempty := ⟨m, mem_Ioc.mpr ⟨hm, le_rfl⟩⟩
  simpa [hyperbolaFractionalSum] using sum_lt_sum_of_nonempty hm' (fun a _ => (hlocal a).2)

private theorem sum_div_eq_mul_harmonic (x : ℝ) (m : ℕ) :
    (∑ a ∈ Ioc 0 m, x / (a : ℝ)) = x * (harmonic m : ℝ) := by
  have hi : Icc 1 m = Ioc 0 m := by
    ext a
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, hi, mul_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]

/-- Separating the fractional parts gives the exact harmonic decomposition.
Math Workspace anchor: h-93cd335c61abbd38 -/
theorem divisorSummatory_fractional_formula {x : ℝ} (hx : 1 ≤ x) :
    let m := ⌊Real.sqrt x⌋₊
    (divisorSummatory x : ℝ) = 2 * x * (harmonic m : ℝ) - (m : ℝ) ^ 2 - 2 * hyperbolaFractionalSum x m := by
  let m := ⌊Real.sqrt x⌋₊
  have h := congrArg (fun t : ℤ => (t : ℝ)) (divisorSummatory_hyperbola hx)
  push_cast at h
  have hfloors :
      (∑ a ∈ Ioc 0 m, (⌊x / (a : ℝ)⌋₊ : ℝ)) = x * (harmonic m : ℝ) - hyperbolaFractionalSum x m := by
    rw [hyperbolaFractionalSum, sum_sub_distrib, sum_div_eq_mul_harmonic, sub_sub_cancel]
  change (divisorSummatory x : ℝ) = 2 * (∑ a ∈ Ioc 0 m, (⌊x / (a : ℝ)⌋₊ : ℝ)) - (m : ℝ) ^ 2 at h
  rw [h, hfloors]
  ring

/-- The two-term main approximation to the divisor summatory function.
Math Workspace anchor: h-93cd335c61abbd38 -/
noncomputable def divisorSummatoryMain (x : ℝ) : ℝ :=
  x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x

/-- The difference between the divisor summatory function and its two-term main expression.
Math Workspace anchor: h-93cd335c61abbd38 -/
noncomputable def divisorSummatoryError (x : ℝ) : ℝ := (divisorSummatory x : ℝ) - divisorSummatoryMain x

/-- The joint correction for replacing the cutoff by the exact square root.
Math Workspace anchor: h-eaed094125380251 -/
noncomputable def hyperbolaBoundaryCorrection (x : ℝ) : ℝ :=
  let m := ⌊Real.sqrt x⌋₊
  2 * x * Real.log (m : ℝ) - (m : ℝ) ^ 2 - (x * Real.log x - x)

private theorem divisorSummatoryError_split {x : ℝ} (hx : 1 ≤ x) :
    let m := ⌊Real.sqrt x⌋₊
    divisorSummatoryError x =
      hyperbolaBoundaryCorrection x + 2 * x * harmonicEulerRemainder m - 2 * hyperbolaFractionalSum x m := by
  dsimp only [divisorSummatoryError]
  rw [divisorSummatory_fractional_formula hx]
  unfold hyperbolaBoundaryCorrection harmonicEulerRemainder divisorSummatoryMain
  ring

/-- Exercise 5.4 bounds the joint boundary correction by integrating the nonnegative derivative.
Math Workspace anchor: h-eaed094125380251 -/
theorem hyperbolaBoundaryCorrection_bounds {x : ℝ} (hx : 1 ≤ x) :
    let s := Real.sqrt x
    let m := (⌊s⌋₊ : ℝ);
    -3 * (s - m) ^ 2 ≤ hyperbolaBoundaryCorrection x ∧ hyperbolaBoundaryCorrection x ≤ 0 := by
  let s := Real.sqrt x
  let m := (⌊s⌋₊ : ℝ)
  let f (t : ℝ) := (2 * x) * (1 / t) - 2 * t
  change -3 * (s - m) ^ 2 ≤ hyperbolaBoundaryCorrection x ∧ hyperbolaBoundaryCorrection x ≤ 0
  have hx0 : 0 ≤ x := by linarith
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hx
  have hm : 1 ≤ m := by
    change 1 ≤ ((⌊Real.sqrt x⌋₊ : ℕ) : ℝ)
    exact_mod_cast (hyperbola_sqrt_cutoff hx).1
  have hm0 : 0 < m := by linarith
  have hms : m ≤ s := Nat.floor_le (Real.sqrt_nonneg _)
  have hsm : s < m + 1 := Nat.lt_floor_add_one _
  have hsq : s ^ 2 = x := Real.sq_sqrt hx0
  have hlog : 2 * Real.log s = Real.log x := by
    calc
      _ = Real.log (s ^ 2) := by rw [Real.log_pow]; norm_num
      _ = _ := by rw [hsq]
  have hinv : ContinuousOn (fun t : ℝ => 1 / t) (Set.uIcc m s) := by
    rw [Set.uIcc_of_le hms]
    exact continuousOn_const.div continuousOn_id fun t ht => (hm0.trans_le ht.1).ne'
  have hlin : IntervalIntegrable (fun t : ℝ => 2 * t) volume m s :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hf : IntervalIntegrable f volume m s := (hinv.intervalIntegrable.const_mul _).sub hlin
  have hB : hyperbolaBoundaryCorrection x = -(∫ t in m..s, f t) := by
    change hyperbolaBoundaryCorrection x = -(∫ t in m..s, (2 * x) * (1 / t) - 2 * t)
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => (2 * x) * (1 / t))
        (g := fun t : ℝ => 2 * t) (hinv.intervalIntegrable.const_mul _) hlin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_div_of_pos hm0 (by linarith), Real.log_div (by linarith : s ≠ 0) hm0.ne', integral_id]
    change 2 * x * Real.log m - m ^ 2 - (x * Real.log x - x) = _
    rw [← hlog, hsq]
    ring
  have hcomp (t : ℝ) (ht : t ∈ Set.Icc m s) : 0 ≤ f t ∧ f t ≤ 6 * (s - t) := by
    have ht0 : 0 < t := hm0.trans_le ht.1
    have he : f t = 2 * (s - t) * (s / t + 1) := by
      dsimp only [f]
      rw [← hsq]
      field_simp; ring
    rw [he]
    have hst : s / t ≤ 2 := (div_le_iff₀ ht0).mpr (by linarith [ht.1])
    exact ⟨by
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2))
        (add_nonneg (div_nonneg (by linarith) ht0.le) (by norm_num)), by
      calc
        _ ≤ 2 * (s - t) * 3 :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2))
        _ = _ := by ring⟩
  have hpos := intervalIntegral.integral_nonneg (μ := volume) hms (fun t ht => (hcomp t ht).1)
  have hgapInt : IntervalIntegrable (fun t : ℝ => 6 * (s - t)) volume m s :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hhigh := intervalIntegral.integral_mono_on hms hf hgapInt
    (fun t ht => (hcomp t ht).2)
  rw [intervalIntegral.integral_const_mul, integral_right_gap] at hhigh
  rw [hB]
  exact ⟨by linarith, by linarith⟩

/-- Exercise 5.4 improves the uniform error constant to five.
Math Workspace anchor: h-eaed094125380251 -/
theorem divisorSummatory_error_le_five {x : ℝ} (hx : 1 ≤ x) :
    |divisorSummatoryError x| ≤ 5 * Real.sqrt x := by
  let s := Real.sqrt x
  let m := ⌊s⌋₊
  have h0 : 0 ≤ x := by linarith
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hx
  have hm : 0 < m := (hyperbola_sqrt_cutoff hx).1
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hms : (m : ℝ) ≤ s := Nat.floor_le (Real.sqrt_nonneg _)
  have hsm : s < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : s ^ 2 = x := Real.sq_sqrt h0
  have hx_div : x / (m : ℝ) < 2 * s := by
    apply (div_lt_iff₀ hm0).mpr
    rw [← hsq]
    nlinarith [mul_pos (show 0 < s by linarith) (show 0 < 2 * (m : ℝ) - s by linarith)]
  obtain ⟨hr0, hr1⟩ := harmonicEulerRemainder_bounds hm
  obtain ⟨hv0, hv1⟩ := hyperbolaFractionalSum_bounds (m := m) h0 hm
  have hr_hi : 2 * x * harmonicEulerRemainder m < 4 * s := calc
    _ ≤ (2 * x) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hr1 (by positivity)
    _ = 2 * (x / (m : ℝ)) := by ring
    _ < _ := by linarith
  have hr_lo : 0 ≤ 2 * x * harmonicEulerRemainder m := by positivity
  obtain ⟨hb_lo, hb_hi⟩ := hyperbolaBoundaryCorrection_bounds hx
  have hgap : (s - (m : ℝ)) ^ 2 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ 2 := by gcongr <;> linarith
      _ = _ := one_pow _
  have hb : -3 ≤ hyperbolaBoundaryCorrection x := by
    change -3 * (s - (m : ℝ)) ^ 2 ≤ hyperbolaBoundaryCorrection x at hb_lo
    linarith
  have he := divisorSummatoryError_split hx
  change divisorSummatoryError x =
    hyperbolaBoundaryCorrection x + 2 * x * harmonicEulerRemainder m - 2 * hyperbolaFractionalSum x m at he
  change |divisorSummatoryError x| ≤ 5 * s
  rw [he, abs_le]
  constructor <;> linarith

/-- The textbook error bound is uniform over all real cutoffs at least one.
Math Workspace anchor: h-93cd335c61abbd38 -/
theorem divisorSummatory_error {x : ℝ} (hx : 1 ≤ x) :
    |divisorSummatoryError x| ≤ 6 * Real.sqrt x :=
  (divisorSummatory_error_le_five hx).trans (by nlinarith [Real.sqrt_nonneg x])

/-- The divisor summation error is of square-root order.
Math Workspace anchor: h-93cd335c61abbd38 -/
theorem divisorSummatory_error_isBigO :
    Asymptotics.IsBigO atTop divisorSummatoryError Real.sqrt := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)] using divisorSummatory_error hx

/-- At a positive perfect square the boundary correction vanishes and the error is at most
twice the square root. Math Workspace anchor: h-93cd335c61abbd38 -/
theorem divisorSummatory_error_at_square {k : ℕ} (hk : 0 < k) :
    |divisorSummatoryError ((k : ℝ) ^ 2)| ≤ 2 * (k : ℝ) := by
  let x := (k : ℝ) ^ 2
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hx : 1 ≤ x := by dsimp [x]; nlinarith
  have hs : Real.sqrt x = k := Real.sqrt_sq hk0.le
  have hm : ⌊Real.sqrt x⌋₊ = k := by rw [hs, Nat.floor_natCast]
  obtain ⟨hb_lo, hb_hi⟩ := hyperbolaBoundaryCorrection_bounds hx
  rw [hm, hs, sub_self] at hb_lo
  norm_num at hb_lo
  have hb : hyperbolaBoundaryCorrection x = 0 := le_antisymm hb_hi hb_lo
  obtain ⟨hr0, hr1⟩ := harmonicEulerRemainder_bounds hk
  obtain ⟨hv0, hv1⟩ := hyperbolaFractionalSum_bounds (x := x) (m := k) (by linarith) hk
  have hr_hi : 2 * x * harmonicEulerRemainder k ≤ 2 * (k : ℝ) := calc
    _ ≤ 2 * x * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hr1 (by positivity)
    _ = _ := by dsimp [x]; field_simp
  have hr_lo : 0 ≤ 2 * x * harmonicEulerRemainder k := by positivity
  have he := divisorSummatoryError_split hx
  dsimp only at he
  change |divisorSummatoryError x| ≤ _
  rw [he, hm, hb, abs_le]
  constructor <;> linarith

/-! ## Averages over intervals -/

/-- The mean divisor count on `(N, N + h]`.
Math Workspace anchor: h-caaf6330072a2654 -/
noncomputable def divisorIntervalAverage (N h : ℕ) : ℝ :=
  (intervalDivisorTotal N (N + h) : ℝ) / (h : ℝ)

/-- The interval total is a difference of the two prefix totals.
Math Workspace anchor: h-caaf6330072a2654 -/
theorem divisorIntervalAverage_prefix (N h : ℕ) :
    divisorIntervalAverage N h =
      ((divisorSummatory (N + h : ℕ) : ℝ) - (divisorSummatory N : ℝ)) / (h : ℝ) := by
  have hsplit := sum_Ioc_consecutive (sigma 0) (Nat.zero_le N) (Nat.le_add_right N h)
  change divisorPrefixTotal N + intervalDivisorTotal N (N + h) = divisorPrefixTotal (N + h) at hsplit
  have hreal := congrArg (fun t : ℕ => (t : ℝ)) hsplit
  push_cast at hreal
  simp only [divisorIntervalAverage, divisorSummatory_natCast]
  congr 1
  linarith

/-- Example 5.7. The prefix printed as `D(N)` in the source is `S(N)` in the surrounding notation.
Math Workspace anchor: h-c52b348e88db37e3 -/
theorem divisorAverage_doubling_difference {N : ℕ} (hN : 0 < N) :
    divisorIntervalAverage N N - (divisorSummatory N : ℝ) / (N : ℝ) =
      2 * Real.log 2 + (divisorSummatoryError (2 * (N : ℝ)) - 2 * divisorSummatoryError (N : ℝ)) / N := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn : ((N + N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  rw [divisorIntervalAverage_prefix, hn]
  simp only [divisorSummatoryError, divisorSummatoryMain, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hN0.ne']
  field_simp
  ring

/-- The endpoint errors in the difference of the two averages have a square-root bound.
Math Workspace anchor: h-c52b348e88db37e3 -/
theorem divisorAverage_doubling_error {N : ℕ} (hN : 0 < N) :
    |(divisorSummatoryError (2 * (N : ℝ)) - 2 * divisorSummatoryError (N : ℝ)) / N| ≤
      6 * (Real.sqrt 2 + 2) / Real.sqrt N := by
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  let e₁ := divisorSummatoryError (N : ℝ)
  let e₂ := divisorSummatoryError (2 * (N : ℝ))
  have he₁ : |e₁| ≤ 6 * Real.sqrt N := divisorSummatory_error hN1
  have he₂ : |e₂| ≤ 6 * Real.sqrt (2 * (N : ℝ)) := divisorSummatory_error (by linarith)
  have hest : |e₂ - 2 * e₁| ≤ 6 * (Real.sqrt 2 + 2) * Real.sqrt N := calc
    _ ≤ |e₂| + |2 * e₁| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le e₂ (-(2 * e₁))
    _ ≤ 6 * Real.sqrt (2 * (N : ℝ)) + 2 * (6 * Real.sqrt N) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  change |(e₂ - 2 * e₁) / (N : ℝ)| ≤ _
  rw [abs_div, abs_of_pos hN0]
  refine (div_le_div_of_nonneg_right hest hN0.le).trans_eq ?_
  have hs := Real.sqrt_pos_of_pos hN0
  apply (div_eq_div_iff hN0.ne' hs.ne').mpr
  rw [mul_assoc, ← pow_two, Real.sq_sqrt hN0.le]

/-- The difference between the averages on the second and first blocks tends to twice log two.
Math Workspace anchor: h-c52b348e88db37e3 -/
theorem divisorAverage_doubling_limit :
    Tendsto (fun N : ℕ => divisorIntervalAverage N N - (divisorSummatory N : ℝ) / (N : ℝ))
      atTop (𝓝 (2 * Real.log 2)) := by
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => 6 * (Real.sqrt 2 + 2) / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have he : Tendsto
      (fun N : ℕ => (divisorSummatoryError (2 * (N : ℝ)) - 2 * divisorSummatoryError (N : ℝ)) / N)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact divisorAverage_doubling_error (by omega)
  have hc : Tendsto (fun _ : ℕ => 2 * Real.log 2) atTop (𝓝 (2 * Real.log 2)) := tendsto_const_nhds
  have hf := hc.add he
  rw [add_zero] at hf
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (divisorAverage_doubling_difference (by omega)).symm

private theorem divisorSummatoryMain_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    divisorSummatoryMain b - divisorSummatoryMain a =
      (b - a) * (Real.log a + 2 * Real.eulerMascheroniConstant) + ∫ t in a..b, Real.log (t / a) := by
  have hlog : Set.EqOn (fun t : ℝ => Real.log (t / a)) (fun t => Real.log t - Real.log a)
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact Real.log_div (ha.trans_le ht.1).ne' ha.ne'
  have hlogI : IntervalIntegrable Real.log volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact Real.continuousOn_log.mono fun t ht => by simpa using (ha.trans_le ht.1).ne'
  rw [intervalIntegral.integral_congr hlog,
    intervalIntegral.integral_sub hlogI intervalIntegrable_const,
    integral_log, intervalIntegral.integral_const]
  simp only [smul_eq_mul, divisorSummatoryMain]
  ring

private theorem integral_log_ratio_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ (∫ t in a..b, Real.log (t / a)) ∧
      (∫ t in a..b, Real.log (t / a)) ≤ (b - a) ^ 2 / (2 * a) := by
  have hlog : ContinuousOn (fun t : ℝ => Real.log (t / a)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuous_id.div_const a).continuousOn.log fun t ht =>
      div_ne_zero (ha.trans_le ht.1).ne' ha.ne'
  have hnneg (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 ≤ Real.log (t / a) :=
    Real.log_nonneg ((one_le_div ha).mpr ht.1)
  have hle (t : ℝ) (ht : t ∈ Set.Icc a b) : Real.log (t / a) ≤ (t - a) / a := by
    rw [sub_div, div_self ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (ha.trans_le ht.1) ha)
  refine ⟨intervalIntegral.integral_nonneg hab hnneg, ?_⟩
  have hint :
      (∫ t in a..b, (t - a) / a) = (b - a) ^ 2 / (2 * a) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => a)
        (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp; ring
  exact (intervalIntegral.integral_mono_on hab hlog.intervalIntegrable
    (((continuous_id.sub continuous_const).div_const a).intervalIntegrable _ _) hle).trans_eq hint

/-- Exercise 5.5 gives the explicit uniform error bound for positive lengths at most the cutoff.
Math Workspace anchor: h-caaf6330072a2654 -/
theorem divisorIntervalAverage_error {N h : ℕ} (hN : 0 < N) (hh : 0 < h) (hhN : h ≤ N) :
    |divisorIntervalAverage N h - (Real.log (N : ℝ) + 2 * Real.eulerMascheroniConstant)| ≤
      (h : ℝ) / (2 * (N : ℝ)) + 6 * (1 + Real.sqrt 2) * (Real.sqrt N / (h : ℝ)) := by
  let a : ℝ := N
  let b : ℝ := a + (h : ℝ)
  let I := ∫ t in a..b, Real.log (t / a)
  let C := Real.log a + 2 * Real.eulerMascheroniConstant
  have ha1 : 1 ≤ a := by change 1 ≤ (N : ℝ); exact_mod_cast hN
  have ha : 0 < a := by linarith
  have hh0 : 0 < (h : ℝ) := by exact_mod_cast hh
  have hha : (h : ℝ) ≤ a := by change (h : ℝ) ≤ (N : ℝ); exact_mod_cast hhN
  have hab : a ≤ b := by dsimp [b]; linarith
  have hb1 : 1 ≤ b := ha1.trans hab
  have hb : b ≤ 2 * a := by dsimp [b]; linarith
  have he₁ := divisorSummatory_error ha1
  have he₂ := divisorSummatory_error hb1
  have hsqrt : Real.sqrt b ≤ Real.sqrt 2 * Real.sqrt a := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hb
  have he_bound : |divisorSummatoryError b - divisorSummatoryError a| ≤
      6 * (1 + Real.sqrt 2) * Real.sqrt a := calc
    _ ≤ |divisorSummatoryError b| + |divisorSummatoryError a| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (divisorSummatoryError b) (-(divisorSummatoryError a))
    _ ≤ 6 * Real.sqrt b + 6 * Real.sqrt a := add_le_add he₂ he₁
    _ ≤ _ := by linarith
  have hprefix := divisorIntervalAverage_prefix N h
  push_cast at hprefix
  change divisorIntervalAverage N h =
    ((divisorSummatory b : ℝ) - (divisorSummatory a : ℝ)) / (h : ℝ) at hprefix
  have hincr := divisorSummatoryMain_interval ha hab
  change divisorSummatoryMain b - divisorSummatoryMain a = (b - a) * C + I at hincr
  have hdelta : b - a = (h : ℝ) := by dsimp [b]; ring
  have heq : divisorIntervalAverage N h - C =
      I / (h : ℝ) + (divisorSummatoryError b - divisorSummatoryError a) / (h : ℝ) := by
    rw [hprefix, divisorSummatoryError, divisorSummatoryError]
    rw [hdelta] at hincr
    field_simp
    linear_combination hincr
  obtain ⟨hI0, hI1⟩ := integral_log_ratio_bounds ha hab
  change 0 ≤ I at hI0
  change I ≤ (b - a) ^ 2 / (2 * a) at hI1
  rw [hdelta] at hI1
  have hI_bound : |I / (h : ℝ)| ≤ (h : ℝ) / (2 * a) := by
    rw [abs_of_nonneg (div_nonneg hI0 hh0.le)]
    calc
      _ ≤ ((h : ℝ) ^ 2 / (2 * a)) / (h : ℝ) := div_le_div_of_nonneg_right hI1 hh0.le
      _ = _ := by field_simp
  change |divisorIntervalAverage N h - C| ≤ _
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add hI_bound ?_)
  rw [abs_div, abs_of_pos hh0, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he_bound hh0.le

/-- Under the two length conditions in exercise 5.5 the centered average tends to zero.
Math Workspace anchor: h-caaf6330072a2654 -/
theorem divisorIntervalAverage_centered_tendsto (h : ℕ → ℕ)
    (hh : ∀ᶠ N in atTop, 0 < h N ∧ h N ≤ N)
    (hsmall : Tendsto (fun N : ℕ => (h N : ℝ) / N) atTop (𝓝 0))
    (hlarge : Tendsto (fun N : ℕ => (h N : ℝ) / Real.sqrt N) atTop atTop) :
    Tendsto (fun N : ℕ =>
      divisorIntervalAverage N (h N) - (Real.log (N : ℝ) + 2 * Real.eulerMascheroniConstant))
      atTop (𝓝 0) := by
  have h₁ : Tendsto (fun N : ℕ => (h N : ℝ) / (2 * (N : ℝ))) atTop (𝓝 0) := by
    simpa [mul_comm, div_mul_eq_div_div] using hsmall.div_const (2 : ℝ)
  have hratio : Tendsto (fun N : ℕ => Real.sqrt N / (h N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hlarge
  have h₂ := hratio.const_mul (6 * (1 + Real.sqrt 2))
  have hb := h₁.add h₂
  rw [mul_zero, add_zero] at hb
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hb (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
  filter_upwards [hh] with N hN
  exact divisorIntervalAverage_error (hN.1.trans_le hN.2) hN.1 hN.2

end MathLibrary.ClassicalNumberTheory
