import MathLibrary.Geometry.CompactConvexSegmentExtrusion
import MathLibrary.Geometry.GramProjectionVolume

namespace MathLibrary.Geometry

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Pointwise

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gram volume of the vectors of a list, with repeated entries kept as separate slots. -/
def listGramVolume (vs : List E) : ℝ := realGramVolume vs.get

private theorem real_gram_volume_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : J ≃ I) (w : I → E) :
    realGramVolume (w ∘ e) = realGramVolume w := by
  have h : Matrix.gram ℝ (w ∘ e) = (Matrix.gram ℝ w).submatrix e e := rfl
  rw [realGramVolume, realGramVolume, h, Matrix.det_submatrix_equiv_self]

private def firstGramIndex (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.succ (fun _ => 0)
  invFun := Fin.cases (.inr ()) Sum.inl
  left_inv := by rintro (i | u) <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem list_gram_volume_cons_zero (vs : List E) : listGramVolume (0 :: vs) = 0 := by
  apply real_gram_volume_eq_zero_of_dependent
  intro h
  exact h.ne_zero 0 rfl

variable [FiniteDimensional ℝ E]

private theorem list_gram_volume_restrict (v : E) (vs : List E) :
    listGramVolume (vs.map (directionalOrthogonalProjection v)) =
      realGramVolume ((ℝ ∙ v)ᗮ.orthogonalProjection ∘ vs.get) := by
  let p := directionalOrthogonalProjection v
  let e : Fin (vs.map p).length ≃ Fin vs.length := finCongr (List.length_map p)
  have he (i : Fin vs.length) : (vs.map p).get (e.symm i) = p (vs.get i) := by
    simp [e]
  have hm : Matrix.gram ℝ ((vs.map p).get ∘ e.symm) =
      Matrix.gram ℝ ((ℝ ∙ v)ᗮ.orthogonalProjection ∘ vs.get) := by
    ext i j
    simp only [Matrix.gram_apply, Function.comp_apply, he]
    exact (stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).repr.inner_map_map _ _
  calc
    listGramVolume (vs.map p) = realGramVolume ((vs.map p).get ∘ e.symm) :=
      (real_gram_volume_reindex e.symm (vs.map p).get).symm
    _ = _ := congrArg (fun M : Matrix (Fin vs.length) (Fin vs.length) ℝ => Real.sqrt M.det) hm

private theorem list_gram_volume_cons (v : E) (hv : v ≠ 0) (vs : List E) :
    listGramVolume (v :: vs) = ‖v‖ * listGramVolume (vs.map (directionalOrthogonalProjection v)) := by
  have h : (v :: vs).get ∘ firstGramIndex vs.length = Sum.elim vs.get (fun _ : Unit => v) := by
    funext i
    cases i <;> rfl
  calc
    listGramVolume (v :: vs) = realGramVolume ((v :: vs).get ∘ firstGramIndex vs.length) :=
      (real_gram_volume_reindex (firstGramIndex vs.length) (v :: vs).get).symm
    _ = _ := by
      rw [h, real_gram_perpendicular_volume vs.get v hv, list_gram_volume_restrict]

/-- The volume of the Euclidean unit ball, including the zero dimensional ball. -/
def euclideanUnitBallVolume (d : ℕ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem euclideanUnitBallVolume_zero : euclideanUnitBallVolume 0 = 1 := by
  rw [euclideanUnitBallVolume, volume_euclideanSpace_eq_dirac]
  exact Measure.dirac_apply_of_mem (Metric.mem_closedBall_self zero_le_one)

private def steinerTerm (d : ℕ) (r : ℝ) (ws : List E) : ℝ≥0∞ :=
  euclideanUnitBallVolume (d - ws.length) * ENNReal.ofReal (r ^ (d - ws.length)) *
    ENNReal.ofReal (listGramVolume ws)

omit [FiniteDimensional ℝ E] in
private theorem steinerTerm_cons_zero (d : ℕ) (r : ℝ) (ws : List E) :
    steinerTerm d r (0 :: ws) = 0 := by
  simp [steinerTerm, list_gram_volume_cons_zero]

private theorem steinerTerm_cons (v : E) (hv : v ≠ 0) (ws : List E) (r : ℝ) :
    steinerTerm (Module.finrank ℝ E) r (v :: ws) =
      ENNReal.ofReal ‖v‖ * steinerTerm (Module.finrank ℝ (ℝ ∙ v)ᗮ) r
        (ws.map (directionalOrthogonalProjection v)) := by
  have hdim := directional_projection_dimension v hv
  have he : Module.finrank ℝ E - (ws.length + 1) = Module.finrank ℝ (ℝ ∙ v)ᗮ - ws.length := by
    omega
  simp only [steinerTerm, List.length_cons, List.length_map, he, list_gram_volume_cons v hv,
    ENNReal.ofReal_mul (norm_nonneg v)]
  ac_rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sum_paired_sublists (f : List E → ℝ≥0∞) (v : E) (L : List (List E)) :
    (((L.flatMap fun x => [x, v :: x]).map f).sum) =
      (L.map f).sum + (L.map fun x => f (v :: x)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, ih, add_assoc]
    rw [add_left_comm (f (v :: x)) (xs.map f).sum]

private theorem steiner_unit_ball {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] :
    volume (Metric.closedBall (0 : F) 1) = euclideanUnitBallVolume (Module.finrank ℝ F) := by
  let b := (stdOrthonormalBasis ℝ F).repr
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) 1
  have hb : b '' Metric.closedBall (0 : F) 1 = S := by
    simpa only [map_zero] using b.image_closedBall (0 : F) 1
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  calc
    volume (Metric.closedBall (0 : F) 1) = volume (b ⁻¹' S) := by
      rw [← hb, Set.preimage_image_eq _ b.injective]
    _ = volume S := b.measurePreserving.measure_preimage hS.nullMeasurableSet

theorem rounded_zonotope_volume_dimension_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (xs : List F) (r : ℝ) (hd : Module.finrank ℝ F = 0) :
    volume (zonotopeOfGenerators xs + r • Metric.closedBall (0 : F) 1) = 1 := by
  letI : Subsingleton F := Module.finrank_zero_iff.mp hd
  have hball : (0 : F) ∈ Metric.closedBall (0 : F) 1 := Metric.mem_closedBall_self zero_le_one
  have hscaled : (0 : F) ∈ r • Metric.closedBall (0 : F) 1 :=
    ⟨0, hball, smul_zero r⟩
  have hbody : (zonotopeOfGenerators xs + r • Metric.closedBall (0 : F) 1).Nonempty :=
    ⟨0 + 0, Set.add_mem_add (zero_mem_zonotopeOfGenerators xs) hscaled⟩
  rw [Subsingleton.eq_univ_of_nonempty hbody,
    ← Subsingleton.eq_univ_of_nonempty ⟨0, hball⟩, steiner_unit_ball,
    hd, euclideanUnitBallVolume_zero]

private theorem rounded_zonotope_steiner_aux (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F] (xs : List F), xs.length = n →
      ∀ (r : ℝ), 0 ≤ r →
      volume (zonotopeOfGenerators xs + r • Metric.closedBall (0 : F) 1) =
        (xs.sublists.map (steinerTerm (Module.finrank ℝ F) r)).sum := by
  induction n with
  | zero =>
    intro F _ _ _ _ _ xs hn r hr
    have hx : xs = [] := List.length_eq_zero_iff.mp hn
    subst xs
    have hGram : listGramVolume ([] : List F) = 1 := by
      let emptyFamily : Fin 0 → F := ([] : List F).get
      exact real_gram_volume_empty emptyFamily
    simp only [zonotopeOfGenerators, zero_add, List.sublists_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, steinerTerm, List.length_nil, Nat.sub_zero, hGram,
      ENNReal.ofReal_one, mul_one]
    rw [Measure.addHaar_smul_of_nonneg volume hr, steiner_unit_ball, mul_comm]
  | succ n ih =>
    intro F _ _ _ _ _ xs hn r hr
    obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < xs.length)
    have hlen : vs.length = n := Nat.succ.inj hn
    have hold := ih vs hlen r hr
    rw [List.sublists_cons, List.bind_eq_flatMap, sum_paired_sublists]
    by_cases hv : v = 0
    · subst v
      have hbody : zonotopeOfGenerators ((0 : F) :: vs) = zonotopeOfGenerators vs := by
        simp only [zonotopeOfGenerators, segment_same, Set.singleton_zero, zero_add]
      rw [hbody, hold]
      simp [steinerTerm_cons_zero]
    · let p := directionalOrthogonalProjection v
      have hp := ih (vs.map p) (by simpa) r hr
      have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℝ ∙ v)ᗮ))) =
          Module.finrank ℝ (ℝ ∙ v)ᗮ := finrank_euclideanSpace_fin
      rw [rounded_zonotope_cons_volume vs v hv r, hold, hp]
      change _ + ENNReal.ofReal ‖v‖ *
        (((vs.map p).sublists).map
          (steinerTerm (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℝ ∙ v)ᗮ)))) r)).sum =
        _
      rw [hd, List.sublists_map, List.map_map, ← List.sum_map_mul_left]
      congr 2
      apply List.map_congr_left
      intro ws _
      exact (steinerTerm_cons v hv ws r).symm

/-- The rounded zonotope volume as a sum over all positional subsets of the
generator list. Values with more vectors than the dimension vanish. -/
theorem rounded_zonotope_steiner_sublists {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (xs : List F) (r : ℝ) (hr : 0 ≤ r) :
    volume (zonotopeOfGenerators xs + r • Metric.closedBall (0 : F) 1) =
      (xs.sublists.map fun ws => euclideanUnitBallVolume (Module.finrank ℝ F - ws.length) *
        ENNReal.ofReal (r ^ (Module.finrank ℝ F - ws.length)) * ENNReal.ofReal (listGramVolume ws)).sum :=
  rounded_zonotope_steiner_aux xs.length xs rfl r hr

theorem list_gram_volume_eq_zero_of_long (xs : List E) (h : Module.finrank ℝ E < xs.length) :
    listGramVolume xs = 0 := by
  apply real_gram_volume_eq_zero_of_dependent
  intro hi
  exact (not_le_of_gt h) (by simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sum_groups_by_length (L : List (List E)) (d : ℕ) (f : List E → ℝ≥0∞)
    (hz : ∀ ws ∈ L, d < ws.length → f ws = 0) :
    (L.map f).sum = ∑ k ∈ Finset.range (d + 1),
      ((L.filter fun ws => ws.length == k).map f).sum := by
  classical
  induction L with
  | nil => simp
  | cons w ws ih =>
    have htail := ih (fun u hu => hz u (List.mem_cons_of_mem w hu))
    simp only [List.map_cons, List.sum_cons]
    rw [htail]
    have hhead (k : ℕ) :
        (((w :: ws).filter fun u => u.length == k).map f).sum =
          (if w.length = k then f w else 0) + ((ws.filter fun u => u.length == k).map f).sum := by
      by_cases hk : w.length = k <;> simp [hk]
    simp only [hhead, Finset.sum_add_distrib, Finset.sum_ite_eq]
    by_cases hw : w.length ∈ Finset.range (d + 1)
    · simp [hw]
    · have hgt : d < w.length := by
        rw [Finset.mem_range] at hw
        omega
      simp [hw, hz w (List.mem_cons_self) hgt]

/-- The Steiner polynomial of an actual zonotope rounded by a Euclidean
ball, grouped by the number of selected generator slots. -/
theorem rounded_zonotope_steiner {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (xs : List F) (r : ℝ) (hr : 0 ≤ r) :
    volume (zonotopeOfGenerators xs + r • Metric.closedBall (0 : F) 1) =
      ∑ k ∈ Finset.range (Module.finrank ℝ F + 1),
        euclideanUnitBallVolume (Module.finrank ℝ F - k) *
        ENNReal.ofReal (r ^ (Module.finrank ℝ F - k)) *
        (((xs.sublists.filter fun ws => ws.length == k).map fun ws =>
          ENNReal.ofReal (listGramVolume ws)).sum) := by
  rw [rounded_zonotope_steiner_aux xs.length xs rfl r hr, sum_groups_by_length _ (Module.finrank ℝ F)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ws hw
    have hlen : ws.length = k := by simpa using (List.mem_filter.mp hw).2
    simp only [steinerTerm, hlen]
  · intro ws _ hlong
    simp [steinerTerm, list_gram_volume_eq_zero_of_long ws hlong]

/-- At radius zero, only the sublists of ambient dimension contribute. -/
theorem zonotope_volume_top_gram {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (xs : List F) :
    volume (zonotopeOfGenerators xs) =
      (((xs.sublists.filter fun ws => ws.length == Module.finrank ℝ F).map fun ws =>
        ENNReal.ofReal (listGramVolume ws)).sum) := by
  let d := Module.finrank ℝ F
  let c := fun k => ((xs.sublists.filter fun ws => ws.length == k).map fun ws =>
    ENNReal.ofReal (listGramVolume ws)).sum
  have hball : (Metric.closedBall (0 : F) 1).Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have h := rounded_zonotope_steiner xs 0 le_rfl
  rw [Set.zero_smul_set hball, add_zero] at h
  change volume (zonotopeOfGenerators xs) =
    ∑ k ∈ Finset.range (d + 1), euclideanUnitBallVolume (d - k) *
      ENNReal.ofReal ((0 : ℝ) ^ (d - k)) * c k at h
  have hk (k : ℕ) (hmem : k ∈ Finset.range (d + 1)) :
      euclideanUnitBallVolume (d - k) * ENNReal.ofReal ((0 : ℝ) ^ (d - k)) * c k =
        if k = d then c d else 0 := by
    by_cases he : k = d
    · subst k
      simp [euclideanUnitBallVolume_zero]
    · have hh : d - k ≠ 0 := by
        rw [Finset.mem_range] at hmem
        omega
      simp [he, zero_pow hh]
  rw [h, Finset.sum_congr rfl hk]
  simp [c, d]

omit [FiniteDimensional ℝ E] in
/-- A full-size generator sublist contributes the absolute determinant
in any ambient orthonormal frame. -/
theorem list_gram_volume_full_eq_abs_det (xs : List E) (hs : xs.length = Module.finrank ℝ E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    listGramVolume xs =
      |(Matrix.of fun i j => b.repr (xs.get ((finCongr hs).symm j)) i).det| := by
  calc
    listGramVolume xs = realGramVolume (xs.get ∘ (finCongr hs).symm) :=
      (real_gram_volume_reindex (finCongr hs).symm xs.get).symm
    _ = _ := real_gram_volume_eq_abs_det b _

end

end MathLibrary.Geometry
