import MathLibrary.MeasureIntegration.TotalVariation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.SubFinite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Maximal coupling of real probability measures -/

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory

noncomputable section

namespace MathLibrary.MeasureIntegration

variable (P Q : Measure ℝ)

/-- Math Workspace anchor: h-25b53fd6528c597d
Common mass of two measures, given by the minimum of their densities with respect to the sum. -/
def coupling_common_part : Measure ℝ :=
  (P + Q).withDensity fun x ↦ min (P.rnDeriv (P + Q) x) (Q.rnDeriv (P + Q) x)

/-- Where the density of the first measure strictly exceeds the second density. -/
def coupling_left_excess : Set ℝ := {x | Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x}

/-- Where the density of the second measure strictly exceeds the first density. -/
def coupling_right_excess : Set ℝ := {x | P.rnDeriv (P + Q) x < Q.rnDeriv (P + Q) x}

theorem coupling_left_excess_measurable : MeasurableSet (coupling_left_excess P Q) :=
  measurableSet_lt (Measure.measurable_rnDeriv Q (P + Q)) (Measure.measurable_rnDeriv P (P + Q))

theorem coupling_right_excess_measurable : MeasurableSet (coupling_right_excess P Q) :=
  measurableSet_lt (Measure.measurable_rnDeriv P (P + Q)) (Measure.measurable_rnDeriv Q (P + Q))

theorem coupling_excess_disjoint : Disjoint (coupling_left_excess P Q) (coupling_right_excess P Q) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  change Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x at hx
  change P.rnDeriv (P + Q) x < Q.rnDeriv (P + Q) x at hy
  exact (not_lt_of_ge hx.le) hy

private theorem coupling_marginals_ac : P ≪ P + Q ∧ Q ≪ P + Q :=
  ⟨Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl),
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private theorem coupling_marginals_with_density :
    (P + Q).withDensity (P.rnDeriv (P + Q)) = P ∧
      (P + Q).withDensity (Q.rnDeriv (P + Q)) = Q :=
  ⟨Measure.withDensity_rnDeriv_eq P (P + Q) (coupling_marginals_ac P Q).1,
    Measure.withDensity_rnDeriv_eq Q (P + Q) (coupling_marginals_ac P Q).2⟩

theorem coupling_common_part_le : coupling_common_part P Q ≤ P ∧ coupling_common_part P Q ≤ Q := by
  let p := P.rnDeriv (P + Q)
  let q := Q.rnDeriv (P + Q)
  let r : ℝ → ℝ≥0∞ := fun x ↦ min (p x) (q x)
  have hleft : r ≤ᵐ[P + Q] p := ae_of_all _ fun x ↦ min_le_left (p x) (q x)
  have hright : r ≤ᵐ[P + Q] q := ae_of_all _ fun x ↦ min_le_right (p x) (q x)
  obtain ⟨hP, hQ⟩ := coupling_marginals_with_density P Q
  exact ⟨(withDensity_mono hleft).trans hP.le, (withDensity_mono hright).trans hQ.le⟩

private theorem coupling_with_density_sub_min {μ : Measure ℝ} {p q r : ℝ → ℝ≥0∞}
    [IsFiniteMeasure (μ.withDensity r)] (hr : Measurable r)
    (hr_eq : ∀ x, r x = min (p x) (q x)) :
    μ.withDensity p - μ.withDensity r = μ.withDensity (p - q) := by
  have hle : r ≤ᵐ[μ] p := ae_of_all _ fun x ↦ (hr_eq x).trans_le (min_le_left (p x) (q x))
  rw [← Measure.withDensity_sub_of_le hr hle]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  change p x - r x = p x - q x
  rw [hr_eq x, tsub_min]

/-- Math Workspace anchor: h-25b53fd6528c597d
Measure subtraction of the common part gives the measures of the truncated density gaps. -/
theorem coupling_residual_with_density :
    P - coupling_common_part P Q = (P + Q).withDensity
      (fun x ↦ P.rnDeriv (P + Q) x - Q.rnDeriv (P + Q) x) ∧
    Q - coupling_common_part P Q = (P + Q).withDensity
      (fun x ↦ Q.rnDeriv (P + Q) x - P.rnDeriv (P + Q) x) := by
  let μ := P + Q
  let p := P.rnDeriv μ
  let q := Q.rnDeriv μ
  let r : ℝ → ℝ≥0∞ := fun x ↦ min (p x) (q x)
  have hr : Measurable r := (Measure.measurable_rnDeriv P μ).min (Measure.measurable_rnDeriv Q μ)
  letI : IsFiniteMeasure (μ.withDensity r) := isFiniteMeasure_of_le P (coupling_common_part_le P Q).1
  obtain ⟨hP, hQ⟩ := coupling_marginals_with_density P Q
  have hp : μ.withDensity p = P := hP
  have hq : μ.withDensity q = Q := hQ
  constructor
  · simpa only [hp] using
      coupling_with_density_sub_min (μ := μ) (p := p) (q := q) hr (fun _ ↦ rfl)
  · simpa only [hq] using
      coupling_with_density_sub_min (μ := μ) (p := q) (q := p) hr (fun x ↦ min_comm (p x) (q x))

/-- Math Workspace anchor: h-25b53fd6528c597d
The residuals assign zero mass to the complements of their respective strict excess sets. -/
theorem coupling_residual_support :
    (P - coupling_common_part P Q) (coupling_left_excess P Q)ᶜ = 0 ∧
    (Q - coupling_common_part P Q) (coupling_right_excess P Q)ᶜ = 0 := by
  obtain ⟨hP, hQ⟩ := coupling_residual_with_density P Q
  have hleft := (coupling_left_excess_measurable P Q).compl
  have hright := (coupling_right_excess_measurable P Q).compl
  constructor
  · rw [hP, withDensity_apply _ hleft]
    refine setLIntegral_eq_zero hleft ?_
    intro x hx
    change ¬ Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x at hx
    exact tsub_eq_zero_of_le (not_lt.mp hx)
  · rw [hQ, withDensity_apply _ hright]
    refine setLIntegral_eq_zero hright ?_
    intro x hx
    change ¬ P.rnDeriv (P + Q) x < Q.rnDeriv (P + Q) x at hx
    exact tsub_eq_zero_of_le (not_lt.mp hx)

/-- The common part dominates every measure dominated by both marginals. -/
private theorem le_coupling_common_part {S : Measure ℝ} (hSP : S ≤ P) (hSQ : S ≤ Q) :
    S ≤ coupling_common_part P Q := by
  letI : IsFiniteMeasure S := isFiniteMeasure_of_le P hSP
  obtain ⟨hP, hQ⟩ := coupling_marginals_ac P Q
  have hS : S ≪ P + Q := (Measure.absolutelyContinuous_of_le hSP).trans hP
  have hmono (T : Measure ℝ) [IsFiniteMeasure T] (hST : S ≤ T) (hT : T ≪ P + Q) :
      S.rnDeriv (P + Q) ≤ᵐ[P + Q] T.rnDeriv (P + Q) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv S (P + Q))
      fun A hA _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv' hS hA, Measure.setLIntegral_rnDeriv' hT hA]
    exact hST A
  rw [← Measure.withDensity_rnDeriv_eq S (P + Q) hS, coupling_common_part]
  apply withDensity_mono
  filter_upwards [hmono P hSP hP, hmono Q hSQ hQ] with x hx hy using le_min hx hy

/-- Math Workspace anchor: h-25b53fd6528c597d
The minimum-density measure is the greatest common submeasure. -/
theorem coupling_common_part_is_greatest :
    IsGreatest {S : Measure ℝ | S ≤ P ∧ S ≤ Q} (coupling_common_part P Q) :=
  ⟨coupling_common_part_le P Q, fun _ hS ↦ le_coupling_common_part P Q hS.1 hS.2⟩

end MathLibrary.MeasureIntegration

namespace MathLibrary.MeasureIntegration

private theorem real_diagonal_measurable : MeasurableSet (diagonal ℝ) :=
  isClosed_diagonal.measurableSet

private theorem diagonal_map_measurable : Measurable (fun x : ℝ => (x, x)) :=
  measurable_id.prodMk measurable_id

private theorem probability_from_first_marginal (κ : Measure (ℝ × ℝ))
    (P : Measure ℝ) [IsProbabilityMeasure P] (hfst : Measure.map Prod.fst κ = P) :
    IsProbabilityMeasure κ := by
  refine ⟨?_⟩
  have h := congrArg (fun μ : Measure ℝ => μ univ) hfst
  change (Measure.map Prod.fst κ) univ = P univ at h
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  exact h.trans (measure_univ (μ := P))

private theorem event_gap_le_coupling_mismatch {P Q : Measure ℝ} [IsProbabilityMeasure P]
    (κ : Measure (ℝ × ℝ)) (hfst : Measure.map Prod.fst κ = P)
    (hsnd : Measure.map Prod.snd κ = Q) {A : Set ℝ} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ κ.real (diagonal ℝ)ᶜ := by
  haveI := probability_from_first_marginal κ P hfst
  let B : Set (ℝ × ℝ) := Prod.fst ⁻¹' A
  let C : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  have hB : MeasurableSet B := measurable_fst hA
  have hC : MeasurableSet C := measurable_snd hA
  have hp : P.real A = κ.real B := by
    rw [← hfst, Measure.real, Measure.real, Measure.map_apply measurable_fst hA]
  have hq : Q.real A = κ.real C := by
    rw [← hsnd, Measure.real, Measure.real, Measure.map_apply measurable_snd hA]
  have hBC : B \ C ⊆ (diagonal ℝ)ᶜ := by
    intro z hz (hz' : z.1 = z.2)
    apply hz.2
    show z.2 ∈ A
    exact hz' ▸ (show z.1 ∈ A from hz.1)
  have hCB : C \ B ⊆ (diagonal ℝ)ᶜ := by
    intro z hz (hz' : z.1 = z.2)
    apply hz.2
    show z.1 ∈ A
    exact hz'.symm ▸ (show z.2 ∈ A from hz.1)
  have hb := measureReal_inter_add_diff (μ := κ) (s := B) hC
  have hc := measureReal_inter_add_diff (μ := κ) (s := C) hB
  rw [inter_comm C B] at hc
  have hleBC := measureReal_mono (μ := κ) hBC
  have hleCB := measureReal_mono (μ := κ) hCB
  rw [hp, hq]
  exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := κ) (s := B \ C)],
    by linarith [measureReal_nonneg (μ := κ) (s := C \ B)]⟩

/-- Math Workspace anchor: h-25b53fd6528c597d
Every coupling of real probability measures has disagreement probability at
least their normalized event total variation distance. -/
theorem event_tv_le_coupling_mismatch (P Q : Measure ℝ) [IsProbabilityMeasure P]
    (κ : Measure (ℝ × ℝ)) (hfst : Measure.map Prod.fst κ = P)
    (hsnd : Measure.map Prod.snd κ = Q) :
    event_tv_distance P Q ≤ κ.real (diagonal ℝ)ᶜ := by
  unfold event_tv_distance
  refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  exact event_gap_le_coupling_mismatch κ hfst hsnd hA

private theorem diagonal_push_marginals (R : Measure ℝ) :
    Measure.map Prod.fst (Measure.map (fun x : ℝ => (x, x)) R) = R ∧
      Measure.map Prod.snd (Measure.map (fun x : ℝ => (x, x)) R) = R := by
  constructor
  · rw [Measure.map_map measurable_fst diagonal_map_measurable]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd diagonal_map_measurable]
    exact Measure.map_id

private theorem diagonal_push_mismatch (R : Measure ℝ) :
    Measure.map (fun x : ℝ => (x, x)) R (diagonal ℝ)ᶜ = 0 := by
  rw [Measure.map_apply diagonal_map_measurable real_diagonal_measurable.compl, preimage_compl,
    show (fun x : ℝ => (x, x)) ⁻¹' diagonal ℝ = univ by ext; simp [diagonal],
    compl_univ, measure_empty]

private theorem common_mass_le_one {P R : Measure ℝ} [IsProbabilityMeasure P] (h : R ≤ P) :
    R univ ≤ 1 :=
  (h univ).trans_eq (measure_univ (μ := P))

private theorem residual_mass {P R : Measure ℝ} [IsProbabilityMeasure P] (h : R ≤ P) :
    (P - R) univ = 1 - R univ := by
  haveI := isFiniteMeasure_of_le P h
  rw [Measure.sub_apply MeasurableSet.univ h, measure_univ]

private theorem residual_weight_nonzero {m : ℝ≥0∞} (h : m ≤ 1) (hm : m ≠ 1) :
    1 - m ≠ 0 :=
  fun hz => hm (h.antisymm (tsub_eq_zero_iff_le.mp hz))

private theorem residual_weight_ne_top (m : ℝ≥0∞) : 1 - m ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

/-- Math Workspace anchor: h-25b53fd6528c597d
The residual of a probability measure normalized by the mass left after the common part. -/
def normalized_coupling_residual (P R : Measure ℝ) : Measure ℝ :=
  (1 - R univ)⁻¹ • (P - R)

private theorem normalized_residual_probability {P R : Measure ℝ} [IsProbabilityMeasure P]
    (h : R ≤ P) (hm : R univ ≠ 1) :
    IsProbabilityMeasure (normalized_coupling_residual P R) := by
  refine ⟨?_⟩
  rw [normalized_coupling_residual, Measure.smul_apply, smul_eq_mul, residual_mass h,
    ENNReal.inv_mul_cancel (residual_weight_nonzero (common_mass_le_one h) hm)
      (residual_weight_ne_top (R univ))]

private theorem recovered_residual {P R : Measure ℝ} [IsProbabilityMeasure P]
    (h : R ≤ P) (hm : R univ ≠ 1) :
    (1 - R univ) • normalized_coupling_residual P R = P - R := by
  rw [normalized_coupling_residual, smul_smul,
    ENNReal.mul_inv_cancel (residual_weight_nonzero (common_mass_le_one h) hm)
      (residual_weight_ne_top (R univ)), one_smul]

private theorem normalized_residual_zero_on {P R : Measure ℝ} {A : Set ℝ}
    (h : (P - R) A = 0) : normalized_coupling_residual P R A = 0 := by
  rw [normalized_coupling_residual, Measure.smul_apply, h, smul_zero]

private theorem measure_eq_of_common_mass_one {P R : Measure ℝ} [IsProbabilityMeasure P]
    (h : R ≤ P) (hm : R univ = 1) : R = P := by
  haveI := isFiniteMeasure_of_le P h
  have hzero : P - R = 0 := Measure.measure_univ_eq_zero.mp (by rw [residual_mass h, hm, tsub_self])
  calc
    R = P - R + R := by rw [hzero, zero_add]
    _ = P := Measure.sub_add_cancel_of_le h

private theorem residual_coupling_mismatch_one {U V : Measure ℝ} [IsProbabilityMeasure U]
    (κ : Measure (ℝ × ℝ)) (hfst : Measure.map Prod.fst κ = U)
    (hsnd : Measure.map Prod.snd κ = V) {E F : Set ℝ} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hDis : Disjoint E F)
    (hU : U Eᶜ = 0) (hV : V Fᶜ = 0) : κ (diagonal ℝ)ᶜ = 1 := by
  haveI := probability_from_first_marginal κ U hfst
  let B : Set (ℝ × ℝ) := Prod.fst ⁻¹' Eᶜ
  let C : Set (ℝ × ℝ) := Prod.snd ⁻¹' Fᶜ
  have hB : κ B = 0 := by
    change κ (Prod.fst ⁻¹' Eᶜ) = 0
    rwa [← Measure.map_apply measurable_fst hE.compl, hfst]
  have hC : κ C = 0 := by
    change κ (Prod.snd ⁻¹' Fᶜ) = 0
    rwa [← Measure.map_apply measurable_snd hF.compl, hsnd]
  have hD : diagonal ℝ ⊆ B ∪ C := by
    intro z (hxy : z.1 = z.2)
    by_cases hx : z.1 ∈ E
    · right
      intro hy
      exact disjoint_left.mp hDis hx (show z.1 ∈ F from hxy.symm ▸ hy)
    · exact Or.inl hx
  exact (prob_compl_eq_one_iff real_diagonal_measurable).2
    (measure_mono_null hD (measure_union_null hB hC))

/-- Math Workspace anchor: h-25b53fd6528c597d
Any coupling of the two normalized residual measures can supply the residual branch.
Its disjoint coordinate supports give disagreement probability equal to the branch weight. -/
theorem coupling_from_residual_law (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hm : coupling_common_part P Q univ ≠ 1) (ρ : Measure (ℝ × ℝ))
    (hfst : Measure.map Prod.fst ρ = normalized_coupling_residual P (coupling_common_part P Q))
    (hsnd : Measure.map Prod.snd ρ = normalized_coupling_residual Q (coupling_common_part P Q)) :
    let R := coupling_common_part P Q
    let κ := Measure.map (fun x : ℝ => (x, x)) R + (1 - R univ) • ρ
    IsProbabilityMeasure κ ∧ Measure.map Prod.fst κ = P ∧ Measure.map Prod.snd κ = Q ∧
      κ (diagonal ℝ)ᶜ = 1 - R univ := by
  let R := coupling_common_part P Q
  let κ := Measure.map (fun x : ℝ => (x, x)) R + (1 - R univ) • ρ
  obtain ⟨hRP, hRQ⟩ := coupling_common_part_le P Q
  haveI : IsFiniteMeasure R := isFiniteMeasure_of_le P hRP
  haveI := normalized_residual_probability hRP hm
  have hPFst : Measure.map Prod.fst κ = P := by
    change Measure.map Prod.fst
      (Measure.map (fun x : ℝ => (x, x)) R + (1 - R univ) • ρ) = P
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul,
      (diagonal_push_marginals R).1, hfst, recovered_residual hRP hm,
      add_comm R, Measure.sub_add_cancel_of_le hRP]
  have hQSnd : Measure.map Prod.snd κ = Q := by
    change Measure.map Prod.snd
      (Measure.map (fun x : ℝ => (x, x)) R + (1 - R univ) • ρ) = Q
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul,
      (diagonal_push_marginals R).2, hsnd, recovered_residual hRQ hm,
      add_comm R, Measure.sub_add_cancel_of_le hRQ]
  obtain ⟨hP0, hQ0⟩ := coupling_residual_support P Q
  have hρ : ρ (diagonal ℝ)ᶜ = 1 :=
    residual_coupling_mismatch_one ρ hfst hsnd (coupling_left_excess_measurable P Q)
      (coupling_right_excess_measurable P Q) (coupling_excess_disjoint P Q)
      (normalized_residual_zero_on hP0) (normalized_residual_zero_on hQ0)
  refine ⟨probability_from_first_marginal κ P hPFst, hPFst, hQSnd, ?_⟩
  change (Measure.map (fun x : ℝ => (x, x)) R + (1 - R univ) • ρ) (diagonal ℝ)ᶜ = _
  rw [Measure.add_apply, diagonal_push_mismatch, Measure.smul_apply, smul_eq_mul,
    hρ, mul_one, zero_add]

/-- Math Workspace anchor: h-25b53fd6528c597d
The maximal coupling puts all common mass on the diagonal and uses a product
of the normalized residual laws when positive mass remains. -/
def maximal_coupling (P Q : Measure ℝ) : Measure (ℝ × ℝ) := by
  classical
  let R := coupling_common_part P Q
  exact if R univ = 1 then Measure.map (fun x : ℝ => (x, x)) R
    else Measure.map (fun x : ℝ => (x, x)) R + (1 - R univ) •
      (normalized_coupling_residual P R).prod (normalized_coupling_residual Q R)

/-- Math Workspace anchor: h-25b53fd6528c597d
The explicit diagonal and residual construction has the prescribed marginals.
Its disagreement mass is one minus the mass of the common part. -/
theorem maximal_coupling_marginals_and_mismatch (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let κ := maximal_coupling P Q
    IsProbabilityMeasure κ ∧ Measure.map Prod.fst κ = P ∧ Measure.map Prod.snd κ = Q ∧
      κ (diagonal ℝ)ᶜ = 1 - coupling_common_part P Q univ := by
  classical
  obtain ⟨hRP, hRQ⟩ := coupling_common_part_le P Q
  by_cases hm : coupling_common_part P Q univ = 1
  · let R := coupling_common_part P Q
    have hFst : Measure.map Prod.fst (Measure.map (fun x : ℝ => (x, x)) R) = P :=
      (diagonal_push_marginals R).1.trans (measure_eq_of_common_mass_one hRP hm)
    have hSnd : Measure.map Prod.snd (Measure.map (fun x : ℝ => (x, x)) R) = Q :=
      (diagonal_push_marginals R).2.trans (measure_eq_of_common_mass_one hRQ hm)
    have hκ : maximal_coupling P Q = Measure.map (fun x : ℝ => (x, x)) R := by
      simp [maximal_coupling, R, hm]
    change IsProbabilityMeasure (maximal_coupling P Q) ∧
      Measure.map Prod.fst (maximal_coupling P Q) = P ∧
      Measure.map Prod.snd (maximal_coupling P Q) = Q ∧
      maximal_coupling P Q (diagonal ℝ)ᶜ = 1 - coupling_common_part P Q univ
    rw [hκ, hm, tsub_self]
    exact ⟨probability_from_first_marginal _ P hFst, hFst, hSnd, diagonal_push_mismatch R⟩
  · let R := coupling_common_part P Q
    let U := normalized_coupling_residual P R
    let V := normalized_coupling_residual Q R
    haveI : IsProbabilityMeasure U := normalized_residual_probability hRP hm
    haveI : IsProbabilityMeasure V := normalized_residual_probability hRQ hm
    have hFst : Measure.map Prod.fst (U.prod V) = U := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hSnd : Measure.map Prod.snd (U.prod V) = V := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    simpa only [maximal_coupling, if_neg hm] using
      coupling_from_residual_law P Q hm (U.prod V) hFst hSnd

/-- Math Workspace anchor: h-25b53fd6528c597d
The canonical law attains the minimum disagreement probability and maximizes
the probability of equality among all couplings with the given marginals. -/
theorem maximal_coupling_optimal (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let R := coupling_common_part P Q
    let κ := maximal_coupling P Q
    event_tv_distance P Q = 1 - R.real univ ∧
      κ.real (diagonal ℝ)ᶜ = event_tv_distance P Q ∧ κ.real (diagonal ℝ) = R.real univ ∧
      (∀ τ : Measure (ℝ × ℝ), Measure.map Prod.fst τ = P → Measure.map Prod.snd τ = Q →
        τ.real (diagonal ℝ) ≤ κ.real (diagonal ℝ)) := by
  let R := coupling_common_part P Q
  let κ := maximal_coupling P Q
  let E := coupling_left_excess P Q
  let F := coupling_right_excess P Q
  obtain ⟨hRP, hRQ⟩ := coupling_common_part_le P Q
  obtain ⟨hU0, hV0⟩ := coupling_residual_support P Q
  obtain ⟨hκ, hFst, hSnd, hOff⟩ := maximal_coupling_marginals_and_mismatch P Q
  haveI : IsProbabilityMeasure κ := hκ
  haveI : IsFiniteMeasure R := isFiniteMeasure_of_le P hRP
  have hW : (1 - R univ).toReal = 1 - R.real univ := by
    rw [ENNReal.toReal_sub_of_le (common_mass_le_one hRP) ENNReal.one_ne_top,
      ENNReal.toReal_one, Measure.real]
  have hOffReal : κ.real (diagonal ℝ)ᶜ = 1 - R.real univ := by
    change (κ (diagonal ℝ)ᶜ).toReal = _
    rw [hOff, hW]
  have hUE : (P - R) E = 1 - R univ := by
    have h := measure_add_measure_compl (μ := P - R) (coupling_left_excess_measurable P Q)
    change (P - R) E + (P - R) Eᶜ = (P - R) univ at h
    rw [hU0, add_zero, residual_mass hRP] at h
    exact h
  have hVE : (Q - R) E = 0 := by
    have hEF : E ⊆ Fᶜ := fun _ hx hy =>
      disjoint_left.mp (coupling_excess_disjoint P Q) hx hy
    exact measure_mono_null hEF hV0
  have hgap : P.real E - Q.real E = 1 - R.real univ := by
    have hP : P.real E = (P - R).real E + R.real E := by
      calc
        _ = (P - R + R).real E :=
          congrArg (fun μ : Measure ℝ => μ.real E) (Measure.sub_add_cancel_of_le hRP).symm
        _ = _ := measureReal_add_apply
    have hQ : Q.real E = (Q - R).real E + R.real E := by
      calc
        _ = (Q - R + R).real E :=
          congrArg (fun μ : Measure ℝ => μ.real E) (Measure.sub_add_cancel_of_le hRQ).symm
        _ = _ := measureReal_add_apply
    have hUReal : (P - R).real E = 1 - R.real univ := by
      change ((P - R) E).toReal = _
      rw [hUE, hW]
    have hVReal : (Q - R).real E = 0 := by
      rw [Measure.real, hVE, ENNReal.toReal_zero]
    rw [hP, hQ, hUReal, hVReal]
    ring
  have hupper := event_tv_le_coupling_mismatch P Q κ hFst hSnd
  rw [hOffReal] at hupper
  have hlower : 1 - R.real univ ≤ event_tv_distance P Q := by
    let values : Set ℝ := {r | ∃ A, MeasurableSet A ∧ r = |P.real A - Q.real A|}
    have hb : BddAbove values := by
      refine ⟨1 - R.real univ, ?_⟩
      rintro _ ⟨A, hA, rfl⟩
      exact (event_gap_le_coupling_mismatch κ hFst hSnd hA).trans_eq hOffReal
    change _ ≤ sSup values
    have hnonneg : 0 ≤ 1 - R.real univ :=
      hOffReal ▸ (measureReal_nonneg (μ := κ) (s := (diagonal ℝ)ᶜ))
    exact le_csSup hb ⟨E, coupling_left_excess_measurable P Q,
      by rw [hgap, abs_of_nonneg hnonneg]⟩
  have hTV := hupper.antisymm hlower
  have hDiag : κ.real (diagonal ℝ) = R.real univ := by
    have h := measureReal_add_measureReal_compl (μ := κ) real_diagonal_measurable
    rw [hOffReal, probReal_univ (μ := κ)] at h
    linarith
  refine ⟨hTV, hOffReal.trans hTV.symm, hDiag, ?_⟩
  intro τ hτFst hτSnd
  haveI := probability_from_first_marginal τ P hτFst
  have h := event_tv_le_coupling_mismatch P Q τ hτFst hτSnd
  rw [hTV] at h
  have hSum := measureReal_add_measureReal_compl (μ := τ) real_diagonal_measurable
  rw [probReal_univ (μ := τ)] at hSum
  rw [hDiag]
  linarith

end MathLibrary.MeasureIntegration
