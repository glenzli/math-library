import MathLibrary.InformationTheory.RateDistortion.Finite.Model
import MathLibrary.InformationTheory.FiniteLogSum
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Attainment, convexity and the distortion thresholds
-/

open Set
open scoped BigOperators ENNReal NNReal

namespace MathLibrary.InformationTheory.RateDistortion

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]

/-- Smallest distortion among the reproduction symbols for a given input. -/
def rowMinimum (d : α → β → ℝ) (x : α) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (d x)

/-- Allowing the reproduction to depend on each input minimizes the distortion row by row. -/
def minimumDistortion (p : PMF α) (d : α → β → ℝ) : ℝ :=
  ∑ x, (p x).toReal * rowMinimum d x

/-- The cost of reproducing the same symbol for every input. -/
def constantDistortion (p : PMF α) (d : α → β → ℝ) (y : β) : ℝ :=
  ∑ x, (p x).toReal * d x y

/-- The least distortion attainable without using the input. -/
def zeroRateBudget (p : PMF α) (d : α → β → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (constantDistortion p d)

omit [Fintype α] in
theorem rowMinimum_le (d : α → β → ℝ) (x : α) (y : β) : rowMinimum d x ≤ d x y :=
  Finset.inf'_le _ (Finset.mem_univ y)

theorem zeroRateBudget_le (p : PMF α) (d : α → β → ℝ) (y : β) :
    zeroRateBudget p d ≤ constantDistortion p d y :=
  Finset.inf'_le _ (Finset.mem_univ y)

theorem minimumDistortion_le (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) :
    minimumDistortion p d ≤ channelDistortion p d W := by
  rw [minimumDistortion, channelDistortion_rows]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  calc
    _ = ∑ y, (W x y).toReal * rowMinimum d x := by rw [← Finset.sum_mul, sum_mass_toReal, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (rowMinimum_le d x y) ENNReal.toReal_nonneg

omit [Nonempty β] in
theorem channelDistortion_deterministic (p : PMF α) (d : α → β → ℝ) (f : α → β) :
    channelDistortion p d (fun x => PMF.pure (f x)) = ∑ x, (p x).toReal * d x (f x) := by
  classical
  rw [channelDistortion_rows]
  refine Finset.sum_congr rfl fun x _ => congrArg ((p x).toReal * ·) ?_
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    rw [PMF.pure_apply_of_ne (f x) y hy, ENNReal.toReal_zero, zero_mul]
  · simp

theorem minimumDistortion_attained (p : PMF α) (d : α → β → ℝ) :
    ∃ W, channelDistortion p d W = minimumDistortion p d := by
  classical
  have h (x : α) : ∃ y, rowMinimum d x = d x y := by
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset β)) Finset.univ_nonempty (d x)
    exact ⟨y, hy⟩
  choose f hf using h
  refine ⟨fun x => PMF.pure (f x), ?_⟩
  rw [channelDistortion_deterministic, minimumDistortion]
  simp_rw [hf]

theorem feasible_iff_minimumDistortion_le (p : PMF α) (d : α → β → ℝ) (D : ℝ) :
    (∃ W, channelDistortion p d W ≤ D) ↔ minimumDistortion p d ≤ D := by
  constructor
  · rintro ⟨W, hW⟩
    exact (minimumDistortion_le p d W).trans hW
  · intro hD
    obtain ⟨W, hW⟩ := minimumDistortion_attained p d
    exact ⟨W, hW.le.trans hD⟩

theorem rateDistortion_top_iff (p : PMF α) (d : α → β → ℝ) (D : ℝ) :
    rateDistortion p d D = ⊤ ↔ D < minimumDistortion p d := by
  constructor
  · intro h
    by_contra! hD
    obtain ⟨W, hW⟩ := (feasible_iff_minimumDistortion_le p d D).mpr hD
    have hu := rateDistortion_le_of_feasible p d W hW
    rw [h] at hu
    exact ENNReal.ofReal_ne_top (top_unique hu)
  · intro h
    exact rateDistortion_top_of_infeasible p d fun W hW =>
      h.not_ge ((minimumDistortion_le p d W).trans hW)

omit [Nonempty β] in
private def rowFromWeights (w : β → ℝ) (hw : w ∈ stdSimplex ℝ β) : PMF β :=
  PMF.ofFintype (fun y => ENNReal.ofReal (w y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hw.1 y), hw.2, ENNReal.ofReal_one])

omit [Nonempty β] in
private theorem rowFromWeights_mass (w : β → ℝ) (hw : w ∈ stdSimplex ℝ β) (y : β) :
    (rowFromWeights w hw y).toReal = w y :=
  ENNReal.toReal_ofReal (hw.1 y)

omit [Nonempty β] in
private def distortionOnWeights (p : PMF α) (d : α → β → ℝ) (w : α → β → ℝ) : ℝ :=
  ∑ x, (p x).toReal * ∑ y, w x y * d x y

omit [Nonempty β] in
private theorem continuous_distortionOnWeights (p : PMF α) (d : α → β → ℝ) :
    Continuous (distortionOnWeights p d) := by
  unfold distortionOnWeights
  fun_prop

omit [Nonempty β] in
private def informationOnWeights (p : PMF α) (w : α → β → ℝ) : ℝ :=
  (∑ y, Real.negMulLog (∑ x, (p x).toReal * w x y)) / Real.log 2 -
    ∑ x, (p x).toReal * ((∑ y, Real.negMulLog (w x y)) / Real.log 2)

omit [Nonempty β] in
private theorem continuous_informationOnWeights (p : PMF α) : Continuous (informationOnWeights (β := β) p) := by
  unfold informationOnWeights
  fun_prop

omit [Nonempty β] in
private theorem informationOnWeights_agrees (p : PMF α) (W : α → PMF β) :
    informationOnWeights p (fun x y => (W x y).toReal) = mutualInformation (channelJoint p W) := by
  have h (y : β) : (p.bind W y).toReal = ∑ x, (p x).toReal * (W x y).toReal := by
    rw [← channelJoint_snd p W, channelOutput_mass, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · exact fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)
  simp only [informationOnWeights, channel_mutualInformation_rows, entropy, h]

/-- The feasible set of row probabilities is compact. The entropy formula
extends continuously to its boundary, including rows containing zeros. -/
theorem rateDistortion_attained (p : PMF α) (d : α → β → ℝ) {D : ℝ}
    (hD : minimumDistortion p d ≤ D) :
    ∃ W, channelDistortion p d W ≤ D ∧
      rateDistortion p d D = ENNReal.ofReal (mutualInformation (channelJoint p W)) := by
  let S := Set.pi (Set.univ : Set α) (fun _ => stdSimplex ℝ β) ∩ {w | distortionOnWeights p d w ≤ D}
  have hs : IsCompact S :=
    (isCompact_univ_pi (fun _ : α => isCompact_stdSimplex ℝ β)).inter_right
      (isClosed_le (continuous_distortionOnWeights p d) continuous_const)
  have hw (W : α → PMF β) (hW : channelDistortion p d W ≤ D) :
      (fun x y => (W x y).toReal) ∈ S := by
    refine ⟨fun x _ => ⟨fun _ => ENNReal.toReal_nonneg, sum_mass_toReal (W x)⟩, ?_⟩
    simpa only [Set.mem_setOf_eq, distortionOnWeights, ← channelDistortion_rows] using hW
  obtain ⟨V, hV⟩ := (feasible_iff_minimumDistortion_le p d D).mpr hD
  obtain ⟨w, hm, hmin⟩ := hs.exists_isMinOn ⟨_, hw V hV⟩ (continuous_informationOnWeights p).continuousOn
  let W (x : α) := rowFromWeights (w x) (hm.1 x (mem_univ x))
  have hweights : (fun x y => (W x y).toReal) = w :=
    funext fun x => funext fun y => rowFromWeights_mass (w x) (hm.1 x (mem_univ x)) y
  have hW : channelDistortion p d W ≤ D := by
    rw [channelDistortion_rows]
    change distortionOnWeights p d (fun x y => (W x y).toReal) ≤ D
    rw [hweights]
    exact hm.2
  refine ⟨W, hW, rateDistortion_eq_of_optimal p d W hW fun U hU => ?_⟩
  rw [← informationOnWeights_agrees, ← informationOnWeights_agrees, hweights]
  exact isMinOn_iff.mp hmin _ (hw U hU)

omit [Nonempty β] in
theorem constantChannel_information_eq_zero (p : PMF α) (y : β) :
    mutualInformation (channelJoint p (fun _ => PMF.pure y)) = 0 := by
  apply (mutualInformation_eq_zero_iff _).mpr
  intro x z
  rw [channelJoint_mass, channelJoint_fst, channelJoint_snd, PMF.bind_const]

omit [Nonempty β] in
private theorem independent_distortion (p : PMF α) (d : α → β → ℝ) (J : PMF (α × β))
    (hp : J.map Prod.fst = p) (hI : mutualInformation J = 0) :
    jointDistortion d J = ∑ y, (J.map Prod.snd y).toReal * constantDistortion p d y := by
  have h := (mutualInformation_eq_zero_iff J).mp hI
  unfold jointDistortion constantDistortion
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h x y, hp, ENNReal.toReal_mul]
  ring

theorem rateDistortion_eq_zero_iff (p : PMF α) (d : α → β → ℝ) (D : ℝ) :
    rateDistortion p d D = 0 ↔ zeroRateBudget p d ≤ D := by
  constructor
  · intro h
    have hD : minimumDistortion p d ≤ D := by
      by_contra! hD
      exact ENNReal.top_ne_zero ((rateDistortion_top_iff p d D).mpr hD ▸ h)
    obtain ⟨W, hW, hRW⟩ := rateDistortion_attained p d hD
    have hI : mutualInformation (channelJoint p W) = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp (hRW.symm.trans h)) (mutualInformation_nonneg _)
    refine le_trans ?_ hW
    rw [channelDistortion, independent_distortion p d _ (channelJoint_fst p W) hI]
    calc
      _ = ∑ y, ((channelJoint p W).map Prod.snd y).toReal * zeroRateBudget p d := by
        rw [← Finset.sum_mul, sum_mass_toReal, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (zeroRateBudget_le p d y) ENNReal.toReal_nonneg
  · intro hD
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset β)) Finset.univ_nonempty
      (constantDistortion p d)
    have hyD : channelDistortion p d (fun _ => PMF.pure y) ≤ D := by
      rwa [channelDistortion_deterministic, ← constantDistortion, ← hy]
    have hu := rateDistortion_le_of_feasible p d _ hyD
    rw [constantChannel_information_eq_zero, ENNReal.ofReal_zero] at hu
    exact nonpos_iff_eq_zero.mp hu

private def blendPMF {δ : Type*} [Fintype δ] (a b : ℝ≥0) (hab : a + b = 1) (P Q : PMF δ) : PMF δ :=
  PMF.ofFintype (fun z => (a : ℝ≥0∞) * P z + (b : ℝ≥0∞) * Q z) (by
    have hp : ∑ z, P z = 1 := by simpa only [tsum_fintype] using P.tsum_coe
    have hq : ∑ z, Q z = 1 := by simpa only [tsum_fintype] using Q.tsum_coe
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp, hq, mul_one, mul_one]
    exact_mod_cast hab)

omit [Nonempty β] in
/-- Mix the two rows at each input, with the same weights for all inputs. -/
def mixChannel (a b : ℝ≥0) (hab : a + b = 1) (W V : α → PMF β) : α → PMF β :=
  fun x => blendPMF a b hab (W x) (V x)

omit [Nonempty β] [Fintype α] in
theorem mixChannel_mass (a b : ℝ≥0) (hab : a + b = 1) (W V : α → PMF β) (x : α) (y : β) :
    mixChannel a b hab W V x y = (a : ℝ≥0∞) * W x y + (b : ℝ≥0∞) * V x y :=
  rfl

omit [Nonempty β] [Fintype α] in
theorem mixChannel_joint_mass (p : PMF α) (a b : ℝ≥0) (hab : a + b = 1) (W V : α → PMF β)
    (z : α × β) :
    channelJoint p (mixChannel a b hab W V) z =
      (a : ℝ≥0∞) * channelJoint p W z + (b : ℝ≥0∞) * channelJoint p V z := by
  rcases z with ⟨x, y⟩
  simp only [channelJoint_mass, mixChannel_mass, mul_add]
  ring

private theorem mix_toReal (a b : ℝ≥0) {u v : ℝ≥0∞} (hu : u ≠ ∞) (hv : v ≠ ∞) :
    ((a : ℝ≥0∞) * u + (b : ℝ≥0∞) * v).toReal = (a : ℝ) * u.toReal + (b : ℝ) * v.toReal := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hu) (ENNReal.mul_ne_top ENNReal.coe_ne_top hv)]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem mix_toNNReal (a b : ℝ≥0) {u v : ℝ≥0∞} (hu : u ≠ ∞) (hv : v ≠ ∞) :
    ((a : ℝ≥0∞) * u + (b : ℝ≥0∞) * v).toNNReal = a * u.toNNReal + b * v.toNNReal := by
  rw [ENNReal.toNNReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hu) (ENNReal.mul_ne_top ENNReal.coe_ne_top hv)]
  simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]

omit [Nonempty β] in
theorem mixChannel_distortion (p : PMF α) (d : α → β → ℝ) (a b : ℝ≥0) (hab : a + b = 1)
    (W V : α → PMF β) :
    channelDistortion p d (mixChannel a b hab W V) =
      (a : ℝ) * channelDistortion p d W + (b : ℝ) * channelDistortion p d V := by
  unfold channelDistortion jointDistortion
  simp_rw [mixChannel_joint_mass,
    mix_toReal a b ((channelJoint p W).apply_ne_top _) ((channelJoint p V).apply_ne_top _),
    add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem atom_mix_le (a b u₀ u₁ v₀ v₁ : ℝ≥0)
    (h₀ : v₀ = 0 → u₀ = 0) (h₁ : v₁ = 0 → u₁ = 0) :
    relativeEntropyAtomReal (a * u₀ + b * u₁) (a * v₀ + b * v₁) ≤
      (a : ℝ) * relativeEntropyAtomReal u₀ v₀ + (b : ℝ) * relativeEntropyAtomReal u₁ v₁ := by
  let u (i : Bool) := bif i then a * u₀ else b * u₁
  let v (i : Bool) := bif i then a * v₀ else b * v₁
  have hz (i : Bool) (_ : i ∈ Finset.univ) : v i = 0 → u i = 0 := by
    cases i with
    | false =>
      simp only [u, v, Bool.cond_false, mul_eq_zero]
      exact Or.imp_right h₁
    | true =>
      simp only [u, v, Bool.cond_true, mul_eq_zero]
      exact Or.imp_right h₀
  simpa only [Fintype.univ_bool, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    Finset.sum_singleton, u, v, Bool.cond_true, Bool.cond_false, relativeEntropyAtomReal_scale] using
      finiteLogSumReal (Finset.univ : Finset Bool) u v hz

omit [Nonempty β] in
private def referenceLaw (J : PMF (α × β)) : PMF (α × β) :=
  productLaw (J.map Prod.fst) (J.map Prod.snd)

omit [Nonempty β] in
private theorem mutualInformation_atom_sum (J : PMF (α × β)) :
    mutualInformation J = ∑ z, relativeEntropyAtomReal (J z).toNNReal (referenceLaw J z).toNNReal := by
  rw [mutualInformation, klDivergence_toReal _ _ (support_joint_subset_product J)]
  simp only [relativeEntropyAtomReal, referenceLaw, ENNReal.coe_toNNReal_eq_toReal, Finset.sum_div]

omit [Nonempty β] in
private theorem reference_zero_implies_cell_zero (J : PMF (α × β)) (z : α × β)
    (h : (referenceLaw J z).toNNReal = 0) : (J z).toNNReal = 0 := by
  have hzero : referenceLaw J z = 0 := by
    rw [ENNReal.toNNReal_eq_zero_iff, or_iff_left ((referenceLaw J).apply_ne_top z)] at h
    exact h
  have hz : J z = 0 := by
    by_contra hj
    have hr := support_joint_subset_product J ((J.mem_support_iff z).mpr hj)
    exact ((referenceLaw J).mem_support_iff z).mp hr hzero
  simp [hz]

omit [Nonempty β] in
/-- For fixed input weights, mutual information is convex in the test channel.
The joint and its product reference mix with the same weights. -/
theorem mixChannel_information_le (p : PMF α) (a b : ℝ≥0) (hab : a + b = 1) (W V : α → PMF β) :
    mutualInformation (channelJoint p (mixChannel a b hab W V)) ≤
      (a : ℝ) * mutualInformation (channelJoint p W) + (b : ℝ) * mutualInformation (channelJoint p V) := by
  let P := channelJoint p W
  let Q := channelJoint p V
  let M := channelJoint p (mixChannel a b hab W V)
  have hj (z : α × β) : M z = (a : ℝ≥0∞) * P z + (b : ℝ≥0∞) * Q z :=
    mixChannel_joint_mass p a b hab W V z
  have hr (z : α × β) : referenceLaw M z = (a : ℝ≥0∞) * referenceLaw P z + (b : ℝ≥0∞) * referenceLaw Q z := by
    have hS (y : β) : M.map Prod.snd y = (a : ℝ≥0∞) * P.map Prod.snd y + (b : ℝ≥0∞) * Q.map Prod.snd y := by
      simp only [snd_mass, hj, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hP : P.map Prod.fst = p := channelJoint_fst p W
    have hQ : Q.map Prod.fst = p := channelJoint_fst p V
    have hM : M.map Prod.fst = p := channelJoint_fst p _
    simp only [referenceLaw, productLaw_mass, hS, hP, hQ, hM, mul_add]
    ring
  change mutualInformation M ≤ (a : ℝ) * mutualInformation P + (b : ℝ) * mutualInformation Q
  simp only [mutualInformation_atom_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [hj, hr, mix_toNNReal a b (P.apply_ne_top z) (Q.apply_ne_top z),
    mix_toNNReal a b ((referenceLaw P).apply_ne_top z) ((referenceLaw Q).apply_ne_top z)]
  exact atom_mix_le a b _ _ _ _ (reference_zero_implies_cell_zero P z) (reference_zero_implies_cell_zero Q z)

theorem rateDistortion_convex (p : PMF α) (d : α → β → ℝ) :
    ConvexOn ℝ (Ici (minimumDistortion p d)) (fun D => (rateDistortion p d D).toReal) := by
  refine ⟨convex_Ici _, ?_⟩
  intro D hD E hE a b ha hb hab
  obtain ⟨W, hW, hRW⟩ := rateDistortion_attained p d (show minimumDistortion p d ≤ D from hD)
  obtain ⟨V, hV, hRV⟩ := rateDistortion_attained p d (show minimumDistortion p d ≤ E from hE)
  let u : ℝ≥0 := ⟨a, ha⟩
  let v : ℝ≥0 := ⟨b, hb⟩
  have huv : u + v = 1 := NNReal.eq hab
  let Z := mixChannel u v huv W V
  have hZ : channelDistortion p d Z ≤ a • D + b • E := by
    change channelDistortion p d (mixChannel u v huv W V) ≤ a • D + b • E
    rw [mixChannel_distortion, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hW ha) (mul_le_mul_of_nonneg_left hV hb)
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top (rateDistortion_le_of_feasible p d Z hZ)
  rw [ENNReal.toReal_ofReal (mutualInformation_nonneg _)] at hR
  change (rateDistortion p d (a • D + b • E)).toReal ≤
    a • (rateDistortion p d D).toReal + b • (rateDistortion p d E).toReal
  rw [hRW, hRV, ENNReal.toReal_ofReal (mutualInformation_nonneg _),
    ENNReal.toReal_ofReal (mutualInformation_nonneg _), smul_eq_mul, smul_eq_mul]
  exact hR.trans (mixChannel_information_le p u v huv W V)

/-- Math Workspace anchor: #h-93cb02685380eeaa

The two distortion thresholds govern feasibility and zero rate. On its
finite domain the attained optimal rate is monotone and convex.
-/
theorem finite_rate_distortion (p : PMF α) (d : α → β → ℝ) :
    (∀ D, (∃ W, channelDistortion p d W ≤ D) ↔ minimumDistortion p d ≤ D) ∧
    (∀ D, minimumDistortion p d ≤ D → ∃ W, channelDistortion p d W ≤ D ∧
      rateDistortion p d D = ENNReal.ofReal (mutualInformation (channelJoint p W))) ∧
    Antitone (rateDistortion p d) ∧
    ConvexOn ℝ (Ici (minimumDistortion p d)) (fun D => (rateDistortion p d D).toReal) ∧
    (∀ D, rateDistortion p d D = 0 ↔ zeroRateBudget p d ≤ D) :=
  ⟨feasible_iff_minimumDistortion_le p d, fun _ => rateDistortion_attained p d,
    rateDistortion_antitone p d, rateDistortion_convex p d, rateDistortion_eq_zero_iff p d⟩

end

end MathLibrary.InformationTheory.RateDistortion
