import MathLibrary.GeometricMeasureTheory.TwoBranchSquarePushforward.TwoBranchSquareGeometry
import MathLibrary.GeometricMeasureTheory.TwoBranchSquarePushforward.WeightedSquareBranch

namespace MathLibrary.GeometricMeasureTheory

open Filter MathLibrary.Analysis MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem affineHeight_pos_of_abs_le {s b c : ℝ} (hs : |s| ≤ b) (hc : |c| * b < 1) :
    0 < 1 + c * s := by
  have hProd : |c * s| < 1 := calc
    _ = |c| * |s| := abs_mul c s
    _ ≤ |c| * b := mul_le_mul_of_nonneg_left hs (abs_nonneg c)
    _ < 1 := hc
  linarith [neg_abs_le (c * s)]

/-- The original affine density is positive on the entire genuine Euclidean
cylinder under the textbook bound on its slope.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchSourceWeight_pos {m : ℕ} {D : Set 𝔼[m]} {a b c : ℝ} (hab : a < b)
    (hc : |c| * b < 1) {x : 𝔼[m + 1]} (hx : x ∈ twoBranchCylinder D a b) :
    0 < 1 + c * x (Fin.last m) := by
  have hs : x (Fin.last m) ∈ Ioo (-a) b := hx.1
  exact affineHeight_pos_of_abs_le (abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩) hc

/-- The actual weighted restriction of ambient Euclidean volume.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
noncomputable def twoBranchSourceMeasure {m : ℕ} (D : Set 𝔼[m]) (a b c : ℝ) : Measure 𝔼[m + 1] :=
  ((volume : Measure 𝔼[m + 1]).restrict (twoBranchCylinder D a b)).withDensity
    (fun x => affineHeightWeight c (x (Fin.last m)))

/-- The true pushforward of the weighted source measure by the square of
the last Euclidean coordinate.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
noncomputable def twoBranchSquarePushforward {m : ℕ} (D : Set 𝔼[m]) (a b c : ℝ) : Measure ℝ :=
  Measure.map twoBranchSquareHeight (twoBranchSourceMeasure D a b c)

/-- Density with both contributing square-root branches and the actual
Lebesgue volume of the horizontal base.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
noncomputable def twoBranchSquareDensity {m : ℕ} (D : Set 𝔼[m]) (a b c : ℝ) : ℝ → ℝ≥0∞ :=
  (volume D) • (weightedSquareBranchDensity a (-c) + weightedSquareBranchDensity b c)

private theorem twoBranchSquareDensity_measurable {m : ℕ} (D : Set 𝔼[m]) (a b c : ℝ) :
    Measurable (twoBranchSquareDensity D a b c) := by
  change Measurable (fun t => volume D * (weightedSquareBranchDensity a (-c) t + weightedSquareBranchDensity b c t))
  exact measurable_const.mul ((weightedSquareBranchDensity_measurable _ _).add
    (weightedSquareBranchDensity_measurable _ _))

private theorem twoBranch_lastCoordinate_measurable (m : ℕ) :
    Measurable (fun x : 𝔼[m + 1] => x (Fin.last m)) :=
  measurable_fst.comp (measurePreserving_euclidean_pivot_prod (Fin.last m)).measurable

private theorem map_lastCoordinate_twoBranchSource {m : ℕ} {D : Set 𝔼[m]} (hD : MeasurableSet D)
    (a b c : ℝ) :
    Measure.map (fun x : 𝔼[m + 1] => x (Fin.last m)) (twoBranchSourceMeasure D a b c) =
      (volume D) • (((volume : Measure ℝ).restrict (Ioo (-a) b)).withDensity (affineHeightWeight c)) := by
  ext S hS
  rw [Measure.map_apply (twoBranch_lastCoordinate_measurable m) hS, twoBranchSourceMeasure,
    withDensity_apply _ (hS.preimage (twoBranch_lastCoordinate_measurable m)),
    Measure.restrict_restrict (hS.preimage (twoBranch_lastCoordinate_measurable m)),
    Measure.smul_apply, withDensity_apply _ hS, Measure.restrict_restrict hS, smul_eq_mul]
  let A := S ∩ Ioo (-a) b
  let e := euclidean_pivot_prod (Fin.last m)
  let w : ℝ × 𝔼[m] → ℝ≥0∞ := fun z => affineHeightWeight c z.1
  have hA : MeasurableSet A := hS.inter measurableSet_Ioo
  have hW : Measurable w := (affineHeightWeight_measurable c).comp measurable_fst
  have hPre : (fun x : 𝔼[m + 1] => x (Fin.last m)) ⁻¹' S ∩ twoBranchCylinder D a b =
      e ⁻¹' (A ×ˢ D) := by
    ext x
    simp only [A, e, twoBranchCylinder, mem_inter_iff, mem_preimage, mem_prod,
      euclidean_pivot_prod_apply, and_assoc]
  rw [hPre]
  calc
    _ = ∫⁻ z in A ×ˢ D, w z ∂(volume : Measure ℝ).prod volume :=
      (measurePreserving_euclidean_pivot_prod (Fin.last m)).setLIntegral_comp_preimage (hA.prod hD) hW
    _ = ∫⁻ s in A, affineHeightWeight c s * volume D := by
      rw [setLIntegral_prod w hW.aemeasurable]
      simp only [w, lintegral_const, Measure.restrict_apply_univ]
    _ = _ := by
      rw [lintegral_mul_const _ (affineHeightWeight_measurable _), mul_comm]

private theorem twoBranch_restrict_split (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (volume : Measure ℝ).restrict (Ioo (-a) b) =
      volume.restrict (Ioo (-a) 0) + volume.restrict (Ioo 0 b) := by
  have hUnion : Ioc (-a) 0 ∪ Ioo 0 b = Ioo (-a) b := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioo]
    constructor
    · rintro (⟨hlt, hle⟩ | ⟨hpos, hlt⟩)
      · exact ⟨hlt, hle.trans_lt hb⟩
      · exact ⟨by linarith, hlt⟩
    · intro ht
      by_cases h : t ≤ 0
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, ht.2⟩
  have hDisjoint : Disjoint (Ioc (-a) 0) (Ioo 0 b) :=
    disjoint_left.2 fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂.1
  have hLeft : (volume : Measure ℝ).restrict (Ioc (-a) 0) = volume.restrict (Ioo (-a) 0) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [← hUnion, Measure.restrict_union hDisjoint measurableSet_Ioo, hLeft]

/-- The actual pushforward equals the measure with the stated density. A
measure equality gives the formula on every Borel height set at once.

Math Workspace anchor: h-117334cb638a5015
-/
theorem twoBranchSquarePushforward_eq_withDensity {m : ℕ} {D : Set 𝔼[m]} (hD : MeasurableSet D)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℝ) :
    twoBranchSquarePushforward D a b c = (volume : Measure ℝ).withDensity (twoBranchSquareDensity D a b c) := by
  have hSquare : Measurable (fun s : ℝ => s ^ 2) := (continuous_id.pow 2).measurable
  change Measure.map ((fun s : ℝ => s ^ 2) ∘ (fun x : 𝔼[m + 1] => x (Fin.last m))) _ = _
  rw [← Measure.map_map hSquare (twoBranch_lastCoordinate_measurable m),
    map_lastCoordinate_twoBranchSource hD, Measure.map_smul, twoBranch_restrict_split a b ha (ha.trans hab),
    withDensity_add_measure, Measure.map_add _ _ hSquare,
    weightedNegativeSquareBranch_pushforward ha c, weightedSquareBranch_pushforward (ha.trans hab) c,
    twoBranchSquareDensity]
  let p := weightedSquareBranchDensity a (-c)
  let q := weightedSquareBranchDensity b c
  have hp : Measurable p := weightedSquareBranchDensity_measurable _ _
  have hq : Measurable q := weightedSquareBranchDensity_measurable _ _
  have hSum : Measurable (p + q) := hp.add hq
  change (volume D) • (volume.withDensity p + volume.withDensity q) =
    volume.withDensity ((volume D) • (p + q))
  rw [withDensity_smul _ hSum, withDensity_add_left hp q]

/-- The genuine pushforward has no atom, including at the critical height
zero.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchSquarePushforward_singleton {m : ℕ} {D : Set 𝔼[m]} (hD : MeasurableSet D)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (c t : ℝ) :
    twoBranchSquarePushforward D a b c {t} = 0 := by
  rw [twoBranchSquarePushforward_eq_withDensity hD ha hab]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton t)

/-- In the two-sheet region the opposite linear shifts cancel exactly.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchSquareDensity_overlap {m : ℕ} (D : Set 𝔼[m]) {a b c t : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : |c| * b < 1) (ht : t ∈ Ioo (0 : ℝ) (a ^ 2)) :
    twoBranchSquareDensity D a b c t = volume D * ENNReal.ofReal (1 / Real.sqrt t) := by
  have hb : 0 < b := ha.trans hab
  have hRootBound : Real.sqrt t < a := (Real.sqrt_lt' ha).2 ht.2
  have hPos : t ∈ Ioo (0 : ℝ) (b ^ 2) := ⟨ht.1, (Real.sqrt_lt' hb).1 (hRootBound.trans hab)⟩
  have hAbs : |Real.sqrt t| ≤ b := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith
  have hPlus := affineHeight_pos_of_abs_le hAbs hc
  have hMinus : 0 < 1 + (-c) * Real.sqrt t :=
    affineHeight_pos_of_abs_le hAbs (by simpa only [abs_neg] using hc)
  have hDen : 0 < 2 * Real.sqrt t := mul_pos (by norm_num) (Real.sqrt_pos.2 ht.1)
  have hCancel :
      (1 + (-c) * Real.sqrt t) / (2 * Real.sqrt t) +
        (1 + c * Real.sqrt t) / (2 * Real.sqrt t) = 1 / Real.sqrt t := by
    rw [← add_div, show 1 + (-c) * Real.sqrt t + (1 + c * Real.sqrt t) = 2 by ring]
    field_simp [(Real.sqrt_pos.2 ht.1).ne']
  simp only [twoBranchSquareDensity, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    weightedSquareBranchDensity, indicator_of_mem ht, indicator_of_mem hPos]
  rw [← ENNReal.ofReal_add (div_nonneg hMinus.le hDen.le) (div_nonneg hPlus.le hDen.le), hCancel]

/-- Above the end of the negative branch the positive branch is the only
one contributing. This representative also specifies the endpoint
`t = a²`.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchSquareDensity_positive_only {m : ℕ} (D : Set 𝔼[m]) {a b c t : ℝ}
    (ha : 0 < a) (hlt : a ^ 2 ≤ t) (hgt : t < b ^ 2) :
    twoBranchSquareDensity D a b c t = volume D * ENNReal.ofReal ((1 + c * Real.sqrt t) / (2 * Real.sqrt t)) := by
  have hPos : t ∈ Ioo (0 : ℝ) (b ^ 2) := ⟨(pow_pos ha 2).trans_le hlt, hgt⟩
  have hNeg : t ∉ Ioo (0 : ℝ) (a ^ 2) := fun ht => not_lt_of_ge hlt ht.2
  simp [twoBranchSquareDensity, smul_eq_mul, weightedSquareBranchDensity, hNeg, hPos]

/-- No sheet contributes outside the full positive range of heights.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchSquareDensity_outside {m : ℕ} (D : Set 𝔼[m]) {a b c t : ℝ}
    (ha : 0 < a) (hab : a < b) (ht : t ∉ Ioo (0 : ℝ) (b ^ 2)) :
    twoBranchSquareDensity D a b c t = 0 := by
  have hSq := (sq_lt_sq₀ ha.le (ha.trans hab).le).2 hab
  have hNeg : t ∉ Ioo (0 : ℝ) (a ^ 2) := fun h => ht ⟨h.1, h.2.trans hSq⟩
  simp [twoBranchSquareDensity, weightedSquareBranchDensity, hNeg, ht]

/-- The three density regimes in the solution, with the base volume as a
genuine finite real number. A choice of density at the separating endpoint
is immaterial to the measure.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem twoBranchSquareDensity_ae_piecewise {m : ℕ} {D : Set 𝔼[m]} (hDFinite : volume D < ⊤)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : |c| * b < 1) :
    twoBranchSquareDensity D a b c =ᵐ[(volume : Measure ℝ)]
      (fun t => if t ∈ Ioo (0 : ℝ) (a ^ 2) then ENNReal.ofReal ((volume D).toReal / Real.sqrt t)
        else if t ∈ Ioo (a ^ 2) (b ^ 2) then
          ENNReal.ofReal ((volume D).toReal * (1 + c * Real.sqrt t) / (2 * Real.sqrt t)) else 0) := by
  have hAE : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a ^ 2 := by rw [ae_iff]; simp
  have hFactor (w : ℝ) : volume D * ENNReal.ofReal w = ENNReal.ofReal ((volume D).toReal * w) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hDFinite.ne]
  filter_upwards [hAE] with t ht
  by_cases h₁ : t ∈ Ioo (0 : ℝ) (a ^ 2)
  · rw [if_pos h₁, twoBranchSquareDensity_overlap D ha hab hc h₁, hFactor, mul_one_div]
  · rw [if_neg h₁]
    by_cases h₂ : t ∈ Ioo (a ^ 2) (b ^ 2)
    · rw [if_pos h₂, twoBranchSquareDensity_positive_only D ha h₂.1.le h₂.2, hFactor, mul_div_assoc']
    · have h₀ : t ∉ Ioo (0 : ℝ) (b ^ 2) := by
        rintro ⟨ht₀, htB⟩
        have htA : a ^ 2 ≤ t := le_of_not_gt fun h => h₁ ⟨ht₀, h⟩
        exact h₂ ⟨lt_of_le_of_ne htA ht.symm, htB⟩
      rw [if_neg h₂, twoBranchSquareDensity_outside D ha hab h₀]

private theorem branch_coefficient_pos {r c : ℝ} (hr : 0 < r) (hc : |c| * r < 1) :
    0 < r + c * r ^ 2 / 2 := by
  have hBound : |r / 2| ≤ r := by rw [abs_of_nonneg (half_pos hr).le]; linarith
  have hPos := affineHeight_pos_of_abs_le hBound hc
  calc
    0 < r * (1 + c * (r / 2)) := mul_pos hr hPos
    _ = _ := by ring

/-- Integrating a single inverse-derivative branch gives its elementary
affine interval mass.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem weightedSquareBranchDensity_lintegral {r c : ℝ} (hr : 0 < r) (hc : |c| * r < 1) :
    (∫⁻ t, weightedSquareBranchDensity r c t) = ENNReal.ofReal (r + c * r ^ 2 / 2) := by
  have hOn (s : ℝ) (hs : s ∈ Ioo 0 r) : 0 ≤ 1 + c * s :=
    (affineHeight_pos_of_abs_le (by rw [abs_of_nonneg hs.1.le]; exact hs.2.le) hc).le
  calc
    _ = ((volume : Measure ℝ).withDensity (weightedSquareBranchDensity r c)) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = _ := by
      have hSquare : Measurable (fun s : ℝ => s ^ 2) := (continuous_id.pow 2).measurable
      rw [← weightedSquareBranch_pushforward hr, Measure.map_apply hSquare MeasurableSet.univ,
        preimage_univ, affineHeightWeight_interval_mass hr.le c hOn,
        affineHeight_intervalIntegral]
      simp

/-- The branch integrals give the source's total mass, which is also the
actual one-dimensional affine integral over the uncut interval.

Math Workspace anchor: h-117334cb638a5015
-/
theorem twoBranchSquarePushforward_mass {m : ℕ} {D : Set 𝔼[m]} (hD : MeasurableSet D)
    (hDPos : 0 < volume D) (hDFinite : volume D < ⊤)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : |c| * b < 1) :
    twoBranchSquarePushforward D a b c univ =
      volume D * ENNReal.ofReal (a - c * a ^ 2 / 2 + b + c * b ^ 2 / 2) ∧
    twoBranchSquarePushforward D a b c univ =
      volume D * ENNReal.ofReal (∫ s in (-a)..b, 1 + c * s) ∧
    0 < twoBranchSquarePushforward D a b c univ ∧ twoBranchSquarePushforward D a b c univ < ⊤ := by
  have hb := ha.trans hab
  have hca : |(-c)| * a < 1 := by
    rw [abs_neg]
    exact (mul_le_mul_of_nonneg_left hab.le (abs_nonneg c)).trans_lt hc
  have hm := branch_coefficient_pos ha hca
  have hp := branch_coefficient_pos hb hc
  have hMass : twoBranchSquarePushforward D a b c univ =
      volume D * ENNReal.ofReal (a - c * a ^ 2 / 2 + b + c * b ^ 2 / 2) := by
    rw [twoBranchSquarePushforward_eq_withDensity hD ha hab, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    change (∫⁻ t, volume D * (weightedSquareBranchDensity a (-c) t + weightedSquareBranchDensity b c t)) = _
    rw [lintegral_const_mul _ ((weightedSquareBranchDensity_measurable _ _).add
        (weightedSquareBranchDensity_measurable _ _)),
      lintegral_add_left (weightedSquareBranchDensity_measurable _ _),
      weightedSquareBranchDensity_lintegral ha hca, weightedSquareBranchDensity_lintegral hb hc,
      ← ENNReal.ofReal_add hm.le hp.le]
    congr 2
    ring
  have hAffine : (∫ s in (-a)..b, 1 + c * s) = a - c * a ^ 2 / 2 + b + c * b ^ 2 / 2 := by
    rw [affineHeight_intervalIntegral]
    ring
  refine ⟨hMass, hAffine.symm ▸ hMass, ?_, ?_⟩
  · rw [hMass]
    exact ENNReal.mul_pos hDPos.ne' (ENNReal.ofReal_pos.2 (by linarith only [hm, hp])).ne'
  · rw [hMass]
    exact ENNReal.mul_lt_top hDFinite ENNReal.ofReal_lt_top

end MathLibrary.GeometricMeasureTheory
