import MathLibrary.AlgebraicTopology.CWHomotopyExtension

namespace MathLibrary.AlgebraicTopology.DyadicHomotopies

open Set Topology unitInterval
open RelCWComplex (skeletonLT)
open DiskCylinderRetraction (Disk)

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The initial time for step `n` of the concatenation. -/
def breakTime (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

private theorem breakTime_nonneg (n : ℕ) : 0 ≤ breakTime n :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

private theorem breakTime_lt_one (n : ℕ) : breakTime n < 1 :=
  sub_lt_self _ (by positivity)

private theorem breakTime_lt_succ (n : ℕ) : breakTime n < breakTime (n + 1) := by
  have h : 0 < (1 / 2 : ℝ) ^ n := by positivity
  simp only [breakTime, pow_succ]
  linarith only [h]

/-- The affine rescaling of the `n`th interval to the unit interval, clamped outside it. -/
def stepTime (n : ℕ) (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (((t : ℝ) - breakTime n) / (breakTime (n + 1) - breakTime n))

private theorem continuous_stepTime (n : ℕ) : Continuous (stepTime n) :=
  continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)

private theorem stepTime_at_left (n : ℕ) {t : I} (ht : (t : ℝ) ≤ breakTime n) : stepTime n t = 0 :=
  Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (sub_nonneg.mpr (breakTime_lt_succ n).le))

private theorem stepTime_at_right (n : ℕ) {t : I} (ht : breakTime (n + 1) ≤ (t : ℝ)) :
    stepTime n t = 1 :=
  Set.projIcc_of_right_le _ ((le_div_iff₀ (sub_pos.mpr (breakTime_lt_succ n))).mpr (by
    linarith only [ht]))

private structure Prefix (f : ℕ → C(X, Y)) (n : ℕ) where
  hom : C(I × X, Y)
  atZero : ∀ x, hom (0, x) = f 0 x
  after : ∀ (t : I) (x : X), breakTime n ≤ (t : ℝ) → hom (t, x) = f n x

private def append {f : ℕ → C(X, Y)} {n : ℕ} (p₀ : Prefix f n) (H : (f n).Homotopy (f (n + 1))) :
    Prefix f (n + 1) where
  hom := ⟨fun p => if (p.1 : ℝ) ≤ breakTime n then p₀.hom p else H (stepTime n p.1, p.2), by
    have ht : Continuous fun p : I × X => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have hh : Continuous fun p : I × X => H (stepTime n p.1, p.2) :=
      H.continuous.comp (((continuous_stepTime n).comp continuous_fst).prodMk continuous_snd)
    exact p₀.hom.continuous.if_le hh ht continuous_const fun p hp => by
      rw [p₀.after p.1 p.2 hp.ge, stepTime_at_left n hp.le, H.apply_zero]⟩
  atZero x := by
    change (if ((0 : I) : ℝ) ≤ breakTime n then p₀.hom (0, x) else H (stepTime n 0, x)) = f 0 x
    rw [if_pos (show ((0 : I) : ℝ) ≤ breakTime n from breakTime_nonneg n)]
    exact p₀.atZero x
  after t x ht := by
    change (if (t : ℝ) ≤ breakTime n then p₀.hom (t, x) else H (stepTime n t, x)) = f (n + 1) x
    rw [if_neg ((breakTime_lt_succ n).trans_le ht).not_ge, stepTime_at_right n ht, H.apply_one]

private def initialHomotopies (f : ℕ → C(X, Y)) (H : ∀ n, (f n).Homotopy (f (n + 1))) :
    ∀ n, Prefix f n
  | 0 => ⟨(f 0).comp ContinuousMap.snd, fun _ => rfl, fun _ _ _ => rfl⟩
  | n + 1 => append (initialHomotopies f H n) (H n)

private theorem prefix_succ_eq (f : ℕ → C(X, Y)) (H : ∀ n, (f n).Homotopy (f (n + 1)))
    (n : ℕ) (x : X) (hfix : ∀ t : I, H n (t, x) = f n x) (t : I) :
    (initialHomotopies f H (n + 1)).hom (t, x) = (initialHomotopies f H n).hom (t, x) := by
  change (if (t : ℝ) ≤ breakTime n then (initialHomotopies f H n).hom (t, x)
    else H n (stepTime n t, x)) = _
  split_ifs with ht
  · rfl
  · exact (hfix _).trans ((initialHomotopies f H n).after t x (le_of_not_ge ht)).symm

private theorem prefix_stable (f : ℕ → C(X, Y)) (H : ∀ n, (f n).Homotopy (f (n + 1)))
    {m n : ℕ} (hmn : m ≤ n) (x : X) (hfix : ∀ k, m ≤ k → ∀ t : I, H k (t, x) = f k x)
    (t : I) : (initialHomotopies f H n).hom (t, x) = (initialHomotopies f H m).hom (t, x) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (prefix_succ_eq f H k x (hfix k hk) t).trans ih

private theorem initialHomotopies_on_interval (f : ℕ → C(X, Y))
    (H : ∀ n, (f n).Homotopy (f (n + 1))) {n j : ℕ} (hj : n + 1 ≤ j) (t : I) (x : X)
    (hstart : breakTime n ≤ (t : ℝ)) (hstop : (t : ℝ) ≤ breakTime (n + 1)) :
    (initialHomotopies f H j).hom (t, x) = H n (stepTime n t, x) := by
  have hmono : Monotone breakTime := (strictMono_nat_of_lt_succ breakTime_lt_succ).monotone
  induction j, hj using Nat.le_induction with
  | base =>
    change (if (t : ℝ) ≤ breakTime n then (initialHomotopies f H n).hom (t, x)
      else H n (stepTime n t, x)) = _
    split_ifs with ht
    · rw [(initialHomotopies f H n).after t x hstart, stepTime_at_left n ht, (H n).apply_zero]
    · rfl
  | succ k hk ih =>
    change (if (t : ℝ) ≤ breakTime k then (initialHomotopies f H k).hom (t, x)
      else H k (stepTime k t, x)) = _
    rw [if_pos (hstop.trans (hmono hk))]
    exact ih

section CW

variable [T2Space X] [CWComplex (univ : Set X)]

private theorem exists_skeletonLT (x : X) :
    ∃ n : ℕ, x ∈ skeletonLT (univ : Set X) (n : ℕ∞) := by
  have hx : x ∈ ⋃ n : ℕ, (skeletonLT (univ : Set X) (n : ℕ∞) : Set X) := by
    rw [RelCWComplex.iUnion_skeletonLT_eq_complex]
    exact mem_univ _
  exact mem_iUnion.mp hx

/-- Math Workspace anchor: h-0f3b4cf2b10ae81c. A sequence of homotopies fixed on successive
skeleta concatenates on the intervals `[1 - 2⁻ⁿ, 1 - 2⁻⁽ⁿ⁺¹⁾]`. The value at time one on
each skeleton is its stabilized map, and the common fixed set is fixed throughout. -/
theorem glue_on_skeleta (A : Set X) (f : ℕ → C(X, Y))
    (H : ∀ n, (f n).Homotopy (f (n + 1)))
    (hfix : ∀ (n : ℕ) (x : X), x ∈ A ∨ x ∈ skeletonLT (univ : Set X) (n : ℕ∞) →
      ∀ t : I, H n (t, x) = f n x) :
    ∃ G : C(I × X, Y), (∀ x, G (0, x) = f 0 x) ∧ (∀ x ∈ A, ∀ t : I, G (t, x) = f 0 x) ∧
      (∀ (n : ℕ) (x : X), x ∈ skeletonLT (univ : Set X) (n : ℕ∞) → G (1, x) = f n x) ∧
      ∀ (n : ℕ) (t : I) (x : X), breakTime n ≤ (t : ℝ) → (t : ℝ) ≤ breakTime (n + 1) →
        G (t, x) = H n (stepTime n t, x) := by
  let g (p : I × X) := (initialHomotopies f H (exists_skeletonLT p.2).choose).hom p
  have stable (m : ℕ) (x : X) (hm : x ∈ A ∨ x ∈ skeletonLT (univ : Set X) (m : ℕ∞))
      (k : ℕ) (hmk : m ≤ k) (t : I) : H k (t, x) = f k x :=
    hfix k x (hm.imp_right fun hx =>
      RelCWComplex.skeletonLT_mono (C := (univ : Set X)) (ENat.coe_le_coe.mpr hmk) hx) t
  have agrees (n : ℕ) (x : X) (hx : x ∈ A ∨ x ∈ skeletonLT (univ : Set X) (n : ℕ∞))
      (t : I) : g (t, x) = (initialHomotopies f H n).hom (t, x) := by
    let m := (exists_skeletonLT x).choose
    change (initialHomotopies f H m).hom (t, x) = (initialHomotopies f H n).hom (t, x)
    rcases le_total m n with hmn | hnm
    · exact (prefix_stable f H hmn x (stable m x (Or.inr (exists_skeletonLT x).choose_spec)) t).symm
    · exact prefix_stable f H hnm x (stable n x hx) t
  have h₁ : Continuous fun p : ↥(univ : Set X) × I => g (p.2, (p.1 : X)) := by
    apply CWHomotopyExtension.continuous_of_characteristic_prod (univ : Set X)
    intro n i
    let φ := CWHomotopyExtension.characteristic (univ : Set X) n i
    have hφ (d : Disk (Fin n → ℝ)) : (φ d : X) ∈ skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact RelCWComplex.closedCell_subset_skeletonLT n i ⟨d, d.property, rfl⟩
    have hlocal : Continuous fun p : Disk (Fin n → ℝ) × I =>
        (initialHomotopies f H (n + 1)).hom (p.2, (φ p.1 : X)) :=
      (initialHomotopies f H (n + 1)).hom.continuous.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp (φ.continuous.comp continuous_fst)))
    exact hlocal.congr fun p => (agrees (n + 1) (φ p.1 : X) (Or.inr (hφ p.1)) p.2).symm
  have into : Continuous (fun p : I × X => ((⟨p.2, mem_univ _⟩ : ↥(univ : Set X)), p.1)) :=
    (continuous_snd.subtype_mk (fun p : I × X => mem_univ p.2)).prodMk continuous_fst
  have hc : Continuous g := h₁.comp into
  refine ⟨⟨g, hc⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (initialHomotopies f H (exists_skeletonLT x).choose).atZero x
  · intro x hx t
    exact agrees 0 x (Or.inl hx) t
  · intro n x hx
    exact (agrees n x (Or.inr hx) 1).trans
      ((initialHomotopies f H n).after 1 x (breakTime_lt_one n).le)
  · intro n t x hstart hstop
    let m := (exists_skeletonLT x).choose
    let j := max m (n + 1)
    have hxj : x ∈ skeletonLT (univ : Set X) (j : ℕ∞) :=
      RelCWComplex.skeletonLT_mono (C := (univ : Set X))
        (ENat.coe_le_coe.mpr (le_max_left m (n + 1))) (exists_skeletonLT x).choose_spec
    exact (agrees j x (Or.inr hxj) t).trans
      (initialHomotopies_on_interval f H (le_max_right m (n + 1)) t x hstart hstop)

end CW

end

end MathLibrary.AlgebraicTopology.DyadicHomotopies
