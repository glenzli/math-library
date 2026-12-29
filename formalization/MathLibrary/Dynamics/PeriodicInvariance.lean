import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

open Set Function
namespace MathLibrary.Dynamics

/-- Closed-interval fixed point theorem for the equivalent ambient-real
presentation of a function continuous only on its specified domain. -/
theorem closed_interval_fixed_ambient {a b : ℝ} (hab : a ≤ b)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b)) (hm : MapsTo g (Icc a b) (Icc a b)) :
    (∃ x ∈ Icc a b, g x = x) ∧
    (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v → g u = v → g v = u →
      ∃ x ∈ Ioo u v, g x = x) := by
  let h := fun x => g x - x
  have hh : ContinuousOn h (Icc a b) := hg.sub continuous_id.continuousOn
  have ha : 0 ≤ h a := sub_nonneg.mpr (hm (left_mem_Icc.mpr hab)).1
  have hb : h b ≤ 0 := sub_nonpos.mpr (hm (right_mem_Icc.mpr hab)).2
  constructor
  · obtain ⟨x, hx, heq⟩ := intermediate_value_Icc' hab hh (show 0 ∈ Icc (h b) (h a) from ⟨hb, ha⟩)
    exact ⟨x, hx, sub_eq_zero.mp heq⟩
  · intro u hu v hv huv hgu hgv
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hpos : 0 < h u := by dsimp [h]; linarith
    have hneg : h v < 0 := by dsimp [h]; linarith
    obtain ⟨x, hx, heq⟩ := intermediate_value_Ioo' huv.le (hh.mono hsub)
      (show 0 ∈ Ioo (h v) (h u) from ⟨hneg, hpos⟩)
    exact ⟨x, hx, sub_eq_zero.mp heq⟩

/-- Math Workspace anchor: h-16e4058560bc060b
Actual interval self-map: a fixed point (including degenerate intervals) and an
interior fixed point between any pair exchanged by the map. -/
theorem closed_interval_fixed {a b : ℝ} (hab : a ≤ b)
    (g : Icc a b → Icc a b) (hg : Continuous g) :
    (∃ x : Icc a b, g x = x) ∧
    (∀ u v : Icc a b, (u : ℝ) < (v : ℝ) → g u = v → g v = u →
      ∃ x : Icc a b, (u : ℝ) < (x : ℝ) ∧ (x : ℝ) < (v : ℝ) ∧ g x = x) := by
  classical
  let G : ℝ → ℝ := fun x => if hx : x ∈ Icc a b then (g ⟨x, hx⟩ : ℝ) else a
  have hcoe (x : Icc a b) : G x = (g x : ℝ) := by
    unfold G
    rw [dif_pos x.property]
  have hc : ContinuousOn G (Icc a b) := by
    rw [continuousOn_iff_continuous_restrict]
    have hEq : (Icc a b).restrict G = Subtype.val ∘ g := by
      funext x
      exact hcoe x
    rw [hEq]
    exact continuous_subtype_val.comp hg
  have hmap : MapsTo G (Icc a b) (Icc a b) := by
    intro x hx
    have heq : G x = (g ⟨x, hx⟩ : ℝ) := hcoe ⟨x, hx⟩
    rw [heq]
    exact (g ⟨x, hx⟩).property
  obtain ⟨⟨x, hx, hfx⟩, hcycle⟩ := closed_interval_fixed_ambient hab G hc hmap
  refine ⟨⟨⟨x, hx⟩, Subtype.ext ?_⟩, ?_⟩
  · exact (hcoe ⟨x, hx⟩).symm.trans hfx
  · intro u v huv huv' hvu'
    have hGu : G u = (v : ℝ) := by rw [hcoe, huv']
    have hGv : G v = (u : ℝ) := by rw [hcoe, hvu']
    obtain ⟨y, hy, hyfix⟩ := hcycle u u.property v v.property huv hGu hGv
    have hy' : y ∈ Icc a b :=
      ⟨u.property.1.trans hy.1.le, hy.2.le.trans v.property.2⟩
    exact ⟨⟨y, hy'⟩, hy.1, hy.2, Subtype.ext ((hcoe ⟨y, hy'⟩).symm.trans hyfix)⟩

/-- Math Workspace anchor: h-bdc31ca52bb16c54
For a bijective self-map (represented by a permutation), the two inclusion
conditions, strict image invariance, and integer-time invariance are equivalent. -/
theorem perm_invariant_iff {X : Type*} (f : Equiv.Perm X) (A : Set X) :
    ((MapsTo f A A ∧ f ⁻¹' A ⊆ A) ↔ f '' A = A) ∧
    (f '' A = A ↔ ∀ x ∈ A, ∀ n : ℤ, (f ^ n) x ∈ A) := by
  have hfirst : (MapsTo f A A ∧ f ⁻¹' A ⊆ A) ↔ f '' A = A := by
    constructor
    · rintro ⟨hf, hb⟩
      apply Subset.antisymm
      · rintro y ⟨x, hx, rfl⟩
        exact hf hx
      · intro y hy
        obtain ⟨x, rfl⟩ := f.surjective y
        exact ⟨x, hb hy, rfl⟩
    · intro h
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [← h]
        exact ⟨x, hx, rfl⟩
      · intro x hx
        have hh : f x ∈ f '' A := by rw [h]; exact hx
        obtain ⟨z, hz, hzx⟩ := hh
        exact f.injective hzx ▸ hz
  refine ⟨hfirst, ?_⟩
  constructor
  · intro h x hx n
    obtain ⟨hf, hb⟩ := hfirst.mpr h
    have hback : MapsTo (f⁻¹ : Equiv.Perm X) A A := by
      intro y hy
      apply hb
      change f (f⁻¹ y) ∈ A
      simpa using hy
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
      exact hf.iterate k hx
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
      exact hback.iterate (k + 1) hx
  · intro h
    apply hfirst.mp
    refine ⟨?_, ?_⟩
    · intro x hx
      simpa using h x hx 1
    · intro x hx
      have hz : (f ^ (-1 : ℤ)) (f x) ∈ A := h (f x) hx (-1)
      simpa using hz

/-- Actual constant-zero interval map and starting point of the nonperiodic
orbit example. -/
def zeroIntervalMap (_ : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨0, by norm_num⟩

/-- Math Workspace anchor: h-a41939bbf874d908
The general divisibility and distinctness statements are standard Mathlib;
this theorem gives the concrete nonperiodic, eventually constant example. -/
theorem interval_eventually_constant :
    Continuous zeroIntervalMap ∧
    (∀ n : ℕ, 0 < n → zeroIntervalMap^[n] (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) =
      (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)) ∧
    ¬ (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ periodicPts zeroIntervalMap := by
  have hc : Continuous zeroIntervalMap := continuous_const
  have hall (n : ℕ) (hn : 0 < n) :
      zeroIntervalMap^[n] (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) =
        (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) := by
    cases n with
    | zero => omega
    | succ k => rw [iterate_succ_apply']; rfl
  refine ⟨hc, hall, ?_⟩
  rintro ⟨n, hn, heq⟩
  have h := hall n hn
  have hh : (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ := h.symm.trans heq
  have h01 := congrArg Subtype.val hh
  norm_num at h01

/-- Math Workspace anchor: h-ac52e01ba2d8fdac
The given returns at 12 and 18 and exclusions at 2 and 3 force period 6.
The six points are distinct, and four-step iteration is exactly two
disjoint 3-cycles with the specified order. -/
theorem six_cycle_stride_four {X : Type*} (f : X → X) (p : X)
    (h12 : f^[12] p = p) (h18 : f^[18] p = p)
    (h2 : f^[2] p ≠ p) (h3 : f^[3] p ≠ p) :
    minimalPeriod f p = 6 ∧
    Injective (fun i : Fin 6 => f^[i.val] p) ∧
    f^[4] (f^[4] p) = f^[2] p ∧ f^[4] (f^[2] p) = p ∧
    f^[4] (f p) = f^[5] p ∧
    f^[4] (f^[5] p) = f^[3] p ∧ f^[4] (f^[3] p) = f p ∧
    minimalPeriod f^[4] p = 3 ∧ minimalPeriod f^[4] (f p) = 3 ∧
    Disjoint ({p, f^[4] p, f^[2] p} : Set X) {f p, f^[5] p, f^[3] p} ∧
    Set.range (fun i : Fin 6 => f^[i.val] p) =
      ({p, f^[4] p, f^[2] p} : Set X) ∪ {f p, f^[5] p, f^[3] p} := by
  have hp12 : IsPeriodicPt f 12 p := h12
  have hp18 : IsPeriodicPt f 18 p := h18
  have hp : p ∈ periodicPts f := ⟨12, by norm_num, hp12⟩
  have hd : minimalPeriod f p ∣ 6 := by
    have h := Nat.dvd_gcd hp12.minimalPeriod_dvd hp18.minimalPeriod_dvd
    norm_num at h
    exact h
  have hpos : 0 < minimalPeriod f p := minimalPeriod_pos_of_mem_periodicPts hp
  have hle : minimalPeriod f p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  have hm : minimalPeriod f p = 6 := by
    have hd2 : ¬ minimalPeriod f p ∣ 2 := fun h => h2 (isPeriodicPt_iff_minimalPeriod_dvd.mpr h)
    have hd3 : ¬ minimalPeriod f p ∣ 3 := fun h => h3 (isPeriodicPt_iff_minimalPeriod_dvd.mpr h)
    generalize he : minimalPeriod f p = m at hd hpos hle hd2 hd3 ⊢
    interval_cases m <;> norm_num at *
  have hinj : Injective (fun i : Fin 6 => f^[i.val] p) := by
    intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hm]; exact i.isLt)
      (by rw [hm]; exact j.isLt)).mp hij
  have h6 : f^[6] p = p := by simpa [hm] using iterate_minimalPeriod (f := f) (x := p)
  have h8 : f^[8] p = f^[2] p := by
    simpa [hm] using (iterate_add_minimalPeriod_eq (f := f) (x := p) (n := 2))
  have h9 : f^[9] p = f^[3] p := by
    simpa [hm] using (iterate_add_minimalPeriod_eq (f := f) (x := p) (n := 3))
  have h7 : f^[7] p = f p := by
    simpa [hm] using (iterate_add_minimalPeriod_eq (f := f) (x := p) (n := 1))
  have hmp : minimalPeriod f^[4] p = 3 := by
    rw [minimalPeriod_iterate_eq_div_gcd (by norm_num), hm]
    decide
  have hmf : minimalPeriod f^[4] (f p) = 3 := by
    rw [minimalPeriod_iterate_eq_div_gcd (by norm_num), minimalPeriod_apply hp, hm]
    decide
  refine ⟨hm, hinj, ?_, ?_, ?_, ?_, ?_, hmp, hmf, ?_, ?_⟩
  · rw [← iterate_add_apply]; exact h8
  · rw [← iterate_add_apply]; exact h6
  · change f^[4] (f^[1] p) = _
    rw [← iterate_add_apply]
  · rw [← iterate_add_apply]; exact h9
  · rw [← iterate_add_apply]; exact h7
  · rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with h | h | h
    all_goals
      first
      | have hh := hinj (a₁ := (0 : Fin 6)) (a₂ := (1 : Fin 6)) (by simpa using h)
        exact (by decide : (0 : Fin 6) ≠ 1) hh
      | have hh := hinj (a₁ := (0 : Fin 6)) (a₂ := (5 : Fin 6)) (by simpa using h)
        exact (by decide : (0 : Fin 6) ≠ 5) hh
      | have hh := hinj (a₁ := (0 : Fin 6)) (a₂ := (3 : Fin 6)) (by simpa using h)
        exact (by decide : (0 : Fin 6) ≠ 3) hh
      | have hh := hinj (a₁ := (4 : Fin 6)) (a₂ := (1 : Fin 6)) (by simpa using h)
        exact (by decide : (4 : Fin 6) ≠ 1) hh
      | have hh := hinj (a₁ := (4 : Fin 6)) (a₂ := (5 : Fin 6)) (by simpa using h)
        exact (by decide : (4 : Fin 6) ≠ 5) hh
      | have hh := hinj (a₁ := (4 : Fin 6)) (a₂ := (3 : Fin 6)) (by simpa using h)
        exact (by decide : (4 : Fin 6) ≠ 3) hh
      | have hh := hinj (a₁ := (2 : Fin 6)) (a₂ := (1 : Fin 6)) (by simpa using h)
        exact (by decide : (2 : Fin 6) ≠ 1) hh
      | have hh := hinj (a₁ := (2 : Fin 6)) (a₂ := (5 : Fin 6)) (by simpa using h)
        exact (by decide : (2 : Fin 6) ≠ 5) hh
      | have hh := hinj (a₁ := (2 : Fin 6)) (a₂ := (3 : Fin 6)) (by simpa using h)
        exact (by decide : (2 : Fin 6) ≠ 3) hh
  · ext x
    simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact ⟨0, by simp⟩
      · exact ⟨4, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, by simp⟩
      · exact ⟨5, rfl⟩
      · exact ⟨3, rfl⟩

end MathLibrary.Dynamics
