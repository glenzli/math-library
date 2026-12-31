import MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatio
import MathLibrary.AffineProjectiveGeometry.ProjectiveDualJoins
import Mathlib.LinearAlgebra.Determinant

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveDualTransversal

open Module ProjectivePlaneDuality ProjectiveDualJoins ProjectiveCrossRatio
open scoped Matrix

noncomputable section

section DeterminantMap

variable {V : Type*}

attribute [local simp] Matrix.cons_val_two

private theorem triple_update_last (q w v x : V) :
    Function.update ![q, w, v] (2 : Fin 3) x = ![q, w, x] := by
  funext i
  fin_cases i <;> simp [Fin.ext_iff]

private theorem triple_update_middle (q w v x : V) :
    Function.update ![q, w, v] (1 : Fin 3) x = ![q, x, v] := by
  funext i
  fin_cases i <;> simp [Fin.ext_iff]

variable [AddCommGroup V] [Module ℝ V]

/-- For fixed `q`, the determinant supplies a linear map `w ↦ (v ↦ det[q,w,v])`. -/
def determinantPencil (b : Basis (Fin 3) ℝ V) (q : V) : V →ₗ[ℝ] Dual ℝ V where
  toFun w := b.det.toMultilinearMap.toLinearMap ![q, w, 0] 2
  map_add' x y := by
    ext v
    change b.det (Function.update ![q, x + y, 0] (2 : Fin 3) v) =
      b.det (Function.update ![q, x, 0] (2 : Fin 3) v) + b.det (Function.update ![q, y, 0] (2 : Fin 3) v)
    simp only [triple_update_last]
    simpa only [triple_update_middle] using b.det.map_update_add (![q, 0, v]) 1 x y
  map_smul' r x := by
    ext v
    change b.det (Function.update ![q, r • x, 0] (2 : Fin 3) v) =
      r • b.det (Function.update ![q, x, 0] (2 : Fin 3) v)
    simp only [triple_update_last]
    simpa only [triple_update_middle] using b.det.map_update_smul (![q, 0, v]) 1 r x

/-- The pencil map evaluates to the determinant in the selected ambient basis. -/
theorem determinantPencil_apply (b : Basis (Fin 3) ℝ V) (q w v : V) :
    determinantPencil b q w v = b.det ![q, w, v] := by
  change b.det (Function.update ![q, w, 0] (2 : Fin 3) v) = _
  rw [triple_update_last]

/-- The chosen ambient basis exhibits dimension three. -/
theorem dimension_of_basis (b : Basis (Fin 3) ℝ V) : finrank ℝ V = 3 := by
  rw [finrank_eq_card_basis b, Fintype.card_fin]

private theorem pencil_at_center (b : Basis (Fin 3) ℝ V) (q w : V) :
    determinantPencil b q w q = 0 := by
  rw [determinantPencil_apply]
  exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 2) (by simp) (by decide)

private theorem pencil_at_argument (b : Basis (Fin 3) ℝ V) (q w : V) :
    determinantPencil b q w w = 0 := by
  rw [determinantPencil_apply]
  exact b.det.map_eq_zero_of_eq _ (i := 1) (j := 2) (by simp) (by decide)

variable [FiniteDimensional ℝ V]

private def pencilToLine (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0) :
    L.val →ₗ[ℝ] (dualLine (dimension_of_basis b) (Projectivization.mk ℝ q hq)).val :=
  ((determinantPencil b q).comp L.val.subtype).codRestrict _ fun w => by
    rw [dualLine_mk_ker_eval, LinearMap.mem_ker, Dual.eval_apply]
    exact pencil_at_center b q w.val

private theorem pencilToLine_eq_zero (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0)
    (hqL : q ∉ L.val) (w : L.val) (hw : pencilToLine b L hq w = 0) : w = 0 := by
  apply Subtype.ext
  change w.val = 0
  by_contra hn
  let pairs : Fin 2 → V := ![q, w.val]
  have hpair : LinearIndependent ℝ pairs := by
    apply linearIndependent_fin2.mpr
    refine ⟨hn, ?_⟩
    intro r hr
    change r • w.val = q at hr
    exact hqL (hr ▸ L.val.smul_mem r w.property)
  let W := Submodule.span ℝ (Set.range pairs)
  have hd : finrank ℝ W = 2 := by simpa [W] using finrank_span_eq_card hpair
  have htop : W ≠ ⊤ := by
    intro ht
    rw [ht, finrank_top, dimension_of_basis b] at hd
    omega
  obtain ⟨v, _, hv⟩ := SetLike.not_le_iff_exists.mp (fun (he : (⊤ : Submodule ℝ V) ≤ W) => htop (top_le_iff.mp he))
  let triple : Fin 3 → V := ![q, w.val, v]
  have hinit : Fin.init triple = pairs := by
    funext i
    fin_cases i <;> rfl
  have htriple : LinearIndependent ℝ triple := by
    rw [linearIndependent_fin_succ', hinit]
    exact ⟨hpair, hv⟩
  have hc : Fintype.card (Fin 3) = finrank ℝ V := by rw [Fintype.card_fin, dimension_of_basis b]
  have hdet := ((b.is_basis_iff_det).mp ⟨htriple, htriple.span_eq_top_of_card_eq_finrank hc⟩).ne_zero
  have hz := congrArg (fun f : (dualLine (dimension_of_basis b) (Projectivization.mk ℝ q hq)).val => f.val v) hw
  change determinantPencil b q w.val v = 0 at hz
  rw [determinantPencil_apply] at hz
  exact hdet hz

private theorem pencilToLine_inj (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0)
    (hqL : q ∉ L.val) : Function.Injective (pencilToLine b L hq) := by
  intro x y he
  apply sub_eq_zero.mp
  apply pencilToLine_eq_zero b L hq hqL
  rw [map_sub, he, sub_self]

/-- A center outside the original line induces the determinant isomorphism of the two line spaces. -/
def pencilEquiv (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0) (hqL : q ∉ L.val) :
    L.val ≃ₗ[ℝ] (dualLine (dimension_of_basis b) (Projectivization.mk ℝ q hq)).val := by
  let K := dualLine (dimension_of_basis b) (Projectivization.mk ℝ q hq)
  let f : L.val →ₗ[ℝ] K.val := pencilToLine b L hq
  have hinj : Function.Injective f := pencilToLine_inj b L hq hqL
  have hdim : finrank ℝ L.val = finrank ℝ K.val := L.property.trans K.property.symm
  exact LinearEquiv.ofInjectiveOfFinrankEq (K := ℝ) (V := L.val) (V' := K.val) f hinj hdim

/-- The underlying functional of the isomorphism is the determinant functional. -/
theorem pencilEquiv_apply (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0) (hqL : q ∉ L.val)
    (w : L.val) (v : V) : (pencilEquiv b L hq hqL w).val v = b.det ![q, w.val, v] := by
  change (((pencilEquiv b L hq hqL).toLinearMap w).val v) = _
  rw [pencilEquiv, LinearEquiv.coe_ofInjectiveOfFinrankEq]
  exact determinantPencil_apply b q w.val v

end DeterminantMap

section LinePoints

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The inclusion of points of a line into its ambient projective space. -/
def embedPoint (L : Line V) : Projectivization ℝ L.val → Projectivization ℝ V :=
  Projectivization.map L.val.subtype Subtype.coe_injective

/-- Every point obtained from the two-dimensional line space is incident with the line. -/
theorem embedPoint_incident (L : Line V) (P : Projectivization ℝ L.val) : Incident (embedPoint L P) L := by
  induction P using Projectivization.ind with
  | h w hw =>
    rw [embedPoint, Projectivization.map_mk, mk_incident_iff]
    exact w.property

private theorem representative_mem (L : Line V) (P : Projectivization ℝ V) (hP : Incident P L) : P.rep ∈ L.val :=
  (mk_incident_iff P.rep_nonzero L).mp (by simpa only [Projectivization.mk_rep] using hP)

/-- Lift a point incident with a line to the projectivization of its underlying plane. -/
def liftPoint (L : Line V) (P : Projectivization ℝ V) (hP : Incident P L) : Projectivization ℝ L.val :=
  Projectivization.mk ℝ ⟨P.rep, representative_mem L P hP⟩ (fun h => P.rep_nonzero (congrArg Subtype.val h))

@[simp] theorem embedPoint_liftPoint (L : Line V) (P : Projectivization ℝ V) (hP : Incident P L) :
    embedPoint L (liftPoint L P hP) = P := by
  rw [embedPoint, liftPoint, Projectivization.map_mk]
  exact Projectivization.mk_rep P

/-- Lifting any injective family of points on a line preserves distinctness. -/
theorem liftPoint_injective (L : Line V) {ι : Type*} (P : ι → Projectivization ℝ V)
    (hP : Function.Injective P) (hi : ∀ i, Incident (P i) L) :
    Function.Injective fun i => liftPoint L (P i) (hi i) := by
  intro i j h
  apply hP
  simpa only [embedPoint_liftPoint] using congrArg (embedPoint L) h

end LinePoints

section CrossRatioOnLine

variable {W U : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]

/-- Coordinates for a projective point of an abstract two-dimensional real space. -/
def chartPoint (b : Basis (Fin 2) ℝ W) : Projectivization ℝ W → Point :=
  Projectivization.map b.equivFun.toLinearMap b.equivFun.injective

private theorem chart_injective (b : Basis (Fin 2) ℝ W) : Function.Injective (chartPoint b) :=
  Projectivization.map_injective _ b.equivFun.injective

private theorem ordered_distinct (p : Fin 4 → Point) (h : Function.Injective p) :
    FourDistinct (p 0) (p 1) (p 2) (p 3) :=
  ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩

/-- The chapter-three cross ratio in a chosen basis of the underlying plane, in the given order. -/
@[irreducible] def lineCrossRatio (b : Basis (Fin 2) ℝ W) (P : Fin 4 → Projectivization ℝ W) (hP : Function.Injective P) : ℝ :=
  crossRatio (chartPoint b (P 0)) (chartPoint b (P 1)) (chartPoint b (P 2)) (chartPoint b (P 3))
    (ordered_distinct _ ((chart_injective b).comp hP))

private def equivCoordinates (b : Basis (Fin 2) ℝ W) (c : Basis (Fin 2) ℝ U) (e : W ≃ₗ[ℝ] U) :
    Coordinates ≃ₗ[ℝ] Coordinates := b.equivFun.symm.trans (e.trans c.equivFun)

private def equivMatrix (b : Basis (Fin 2) ℝ W) (c : Basis (Fin 2) ℝ U) (e : W ≃ₗ[ℝ] U) :
    ProjectiveMatrix := Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (equivCoordinates b c e))

private theorem equivMatrix_mulVec (b : Basis (Fin 2) ℝ W) (c : Basis (Fin 2) ℝ U) (e : W ≃ₗ[ℝ] U) (w : W) :
    (equivMatrix b c e).val *ᵥ b.equivFun w = c.equivFun (e w) := by
  change (Matrix.GeneralLinearGroup.toLin (equivMatrix b c e)).toLinearEquiv (b.equivFun w) = _
  simp [equivMatrix, equivCoordinates, LinearEquiv.trans_apply]

private theorem chart_transform (b : Basis (Fin 2) ℝ W) (c : Basis (Fin 2) ℝ U) (e : W ≃ₗ[ℝ] U)
    (P : Projectivization ℝ W) :
    chartPoint c (Projectivization.map e.toLinearMap e.injective P) = transform (equivMatrix b c e) (chartPoint b P) := by
  induction P using Projectivization.ind with
  | h w hw =>
    rw [chartPoint, chartPoint, Projectivization.map_mk, Projectivization.map_mk, Projectivization.map_mk,
      transform_mk]
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    exact ⟨1, by rw [one_smul]; exact equivMatrix_mulVec b c e w⟩

private theorem crossRatio_congr {A B C D A' B' C' D' : Point}
    (ha : A = A') (hb : B = B') (hc : C = C') (hd : D = D')
    {h : FourDistinct A B C D} {h' : FourDistinct A' B' C' D'} :
    crossRatio A B C D h = crossRatio A' B' C' D' h' := by
  subst A' B' C' D'
  rfl

/-- Independently chosen bases give equal cross ratios under an arbitrary linear equivalence of two planes. -/
theorem lineCrossRatio_equiv (b : Basis (Fin 2) ℝ W) (c : Basis (Fin 2) ℝ U) (e : W ≃ₗ[ℝ] U)
    (P : Fin 4 → Projectivization ℝ W) (hP : Function.Injective P) :
    lineCrossRatio c (fun i => Projectivization.map e.toLinearMap e.injective (P i))
      ((Projectivization.map_injective _ e.injective).comp hP) = lineCrossRatio b P hP := by
  unfold lineCrossRatio
  let M := equivMatrix b c e
  let p := fun i => chartPoint b (P i)
  have hp := ordered_distinct p ((chart_injective b).comp hP)
  calc
    _ = crossRatio (transform M (p 0)) (transform M (p 1)) (transform M (p 2)) (transform M (p 3)) (hp.transform M) :=
      crossRatio_congr (chart_transform b c e (P 0)) (chart_transform b c e (P 1))
        (chart_transform b c e (P 2)) (chart_transform b c e (P 3))
    _ = _ := crossRatio_transform hp M

end CrossRatioOnLine

section Transversal

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem pencil_point_incident (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0) (hqL : q ∉ L.val)
    (P : Projectivization ℝ L.val) :
    let K := dualLine (dimension_of_basis b) (Projectivization.mk ℝ q hq)
    let e := pencilEquiv b L hq hqL
    Incident (embedPoint K (Projectivization.map e.toLinearMap e.injective P))
      (dualLine (dimension_of_basis b) (embedPoint L P)) := by
  induction P using Projectivization.ind with
  | h w hw =>
    simp only [embedPoint, Projectivization.map_mk, mk_incident_iff, dualLine_mk_ker_eval,
      LinearMap.mem_ker, Dual.eval_apply]
    change (pencilEquiv b L hq hqL w).val w.val = 0
    rw [pencilEquiv_apply, ← determinantPencil_apply]
    exact pencil_at_argument b q w.val

/-- A point on the original line determines exactly one intersection with a transversal. -/
theorem transversal_intersection (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0) (hqL : q ∉ L.val)
    (P : Projectivization ℝ L.val) (S : Projectivization ℝ (Dual ℝ V)) :
    let K := dualLine (dimension_of_basis b) (Projectivization.mk ℝ q hq)
    let e := pencilEquiv b L hq hqL
    Incident S (dualLine (dimension_of_basis b) (embedPoint L P)) ∧ Incident S K ↔
      S = embedPoint K (Projectivization.map e.toLinearMap e.injective P) := by
  dsimp only
  let hd := dimension_of_basis b
  let e := pencilEquiv b L hq hqL
  let K := dualLine hd (Projectivization.mk ℝ q hq)
  let R := embedPoint K (Projectivization.map e.toLinearMap e.injective P)
  change Incident S (dualLine hd (embedPoint L P)) ∧ Incident S K ↔ S = R
  have hi : Incident R (dualLine hd (embedPoint L P)) ∧ Incident R K :=
    ⟨pencil_point_incident b L hq hqL P, embedPoint_incident _ _⟩
  have hne : dualLine hd (embedPoint L P) ≠ K := by
    intro he
    have hp := (incident_dual_iff hd (embedPoint L P) L).mp (embedPoint_incident L P)
    rw [he] at hp
    exact hqL ((mk_incident_iff hq L).mp ((incident_dual_iff hd _ L).mpr hp))
  obtain ⟨T, _, hu⟩ := exists_unique_intersection (dual_dimension hd) hne
  exact ⟨fun hx => (hu S hx).trans (hu R hi).symm, by rintro rfl; exact hi⟩

/-- The four intersections exist uniquely, are distinct, and preserve the ordered cross ratio. -/
def TransversalCrossRatio (hd : finrank ℝ V = 3) (L : Line V) (K : Line (Dual ℝ V))
    (P : Fin 4 → Projectivization ℝ V) (hP : Function.Injective P) (hi : ∀ i, Incident (P i) L)
    (bL : Basis (Fin 2) ℝ L.val) (bK : Basis (Fin 2) ℝ K.val) : Prop :=
  ∃ (R : Fin 4 → Projectivization ℝ K.val) (hR : Function.Injective R),
    (∀ i S, Incident S (dualLine hd (P i)) ∧ Incident S K ↔ S = embedPoint K (R i)) ∧
      lineCrossRatio bK R hR = lineCrossRatio bL (fun i => liftPoint L (P i) (hi i)) (liftPoint_injective L P hP hi)

private theorem transversal_crossRatio_mk (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0) (hqL : q ∉ L.val)
    (P : Fin 4 → Projectivization ℝ V) (hP : Function.Injective P) (hi : ∀ i, Incident (P i) L)
    (bL : Basis (Fin 2) ℝ L.val) :
    ∀ bK, TransversalCrossRatio (dimension_of_basis b) L (dualLine (dimension_of_basis b) (Projectivization.mk ℝ q hq))
      P hP hi bL bK := by
  intro bK
  let K := dualLine (dimension_of_basis b) (Projectivization.mk ℝ q hq)
  let e : L.val ≃ₗ[ℝ] K.val := pencilEquiv b L hq hqL
  let p : Fin 4 → Projectivization ℝ L.val := fun i => liftPoint L (P i) (hi i)
  let R : Fin 4 → Projectivization ℝ K.val := fun i => Projectivization.map e.toLinearMap e.injective (p i)
  have hp : Function.Injective p := liftPoint_injective L P hP hi
  have hR : Function.Injective R := (Projectivization.map_injective _ e.injective).comp hp
  have hCross := lineCrossRatio_equiv (W := L.val) (U := K.val) bL bK e p hp
  have hIncident (i : Fin 4) (S : Projectivization ℝ (Dual ℝ V)) :
      Incident S (dualLine (dimension_of_basis b) (P i)) ∧ Incident S K ↔ S = embedPoint K (R i) := by
    have he : embedPoint L (p i) = P i := embedPoint_liftPoint L (P i) (hi i)
    have h := transversal_intersection b L hq hqL (p i) S
    dsimp only at h
    rw [he] at h
    exact h
  exact ⟨R, hR, hIncident, hCross⟩

/-- Math Workspace anchor: h-4268b7d12418e621. A line avoiding the dual of the original line
gives distinct intersections of the same cross ratio. -/
theorem transversal_crossRatio (b : Basis (Fin 3) ℝ V) (L : Line V) (K : Line (Dual ℝ V))
    (hK : ¬ Incident (dualPoint (dimension_of_basis b) L) K)
    (P : Fin 4 → Projectivization ℝ V) (hP : Function.Injective P) (hi : ∀ i, Incident (P i) L)
    (bL : Basis (Fin 2) ℝ L.val) (bK : Basis (Fin 2) ℝ K.val) :
    TransversalCrossRatio (dimension_of_basis b) L K P hP hi bL bK := by
  let hd := dimension_of_basis b
  obtain ⟨Q, rfl⟩ := (dualLine_bijective hd).surjective K
  have hqL : Q.rep ∉ L.val := by
    intro h
    apply hK
    apply (incident_dual_iff hd Q L).mp
    rw [← Projectivization.mk_rep Q, mk_incident_iff]
    exact h
  have hResult := transversal_crossRatio_mk b L Q.rep_nonzero hqL P hP hi bL
  rw [Projectivization.mk_rep] at hResult
  exact hResult bK

/-- If the transversal contains the common dual point, a different dual line meets it at that point alone. -/
theorem degenerate_distinct_intersection (b : Basis (Fin 3) ℝ V) (L : Line V) (K : Line (Dual ℝ V))
    (hK : Incident (dualPoint (dimension_of_basis b) L) K) (P : Projectivization ℝ V) (hP : Incident P L)
    (hne : dualLine (dimension_of_basis b) P ≠ K) (S : Projectivization ℝ (Dual ℝ V)) :
    Incident S (dualLine (dimension_of_basis b) P) ∧ Incident S K ↔ S = dualPoint (dimension_of_basis b) L := by
  let hd := dimension_of_basis b
  have hD : Incident (dualPoint hd L) (dualLine hd P) ∧ Incident (dualPoint hd L) K :=
    ⟨(incident_dual_iff hd P L).mp hP, hK⟩
  obtain ⟨T, _, hu⟩ := exists_unique_intersection (dual_dimension hd) hne
  exact ⟨fun hs => (hu S hs).trans (hu _ hD).symm, by rintro rfl; exact hD⟩

/-- A coincident dual line has the whole transversal as intersection. -/
theorem degenerate_coincident_intersection (b : Basis (Fin 3) ℝ V) (K : Line (Dual ℝ V))
    (P : Projectivization ℝ V) (he : dualLine (dimension_of_basis b) P = K) (S : Projectivization ℝ (Dual ℝ V)) :
    Incident S (dualLine (dimension_of_basis b) P) ∧ Incident S K ↔ Incident S K := by
  rw [he, and_self]

/-- A transversal through the common dual point cannot yield four distinct, uniquely determined intersections. -/
theorem degenerate_no_distinct_crossRatio (b : Basis (Fin 3) ℝ V) (L : Line V) (K : Line (Dual ℝ V))
    (hK : Incident (dualPoint (dimension_of_basis b) L) K)
    (P : Fin 4 → Projectivization ℝ V) (hi : ∀ i, Incident (P i) L) :
    ¬ ∃ R : Fin 4 → Projectivization ℝ (Dual ℝ V), Function.Injective R ∧
      ∀ i S, Incident S (dualLine (dimension_of_basis b) (P i)) ∧ Incident S K ↔ S = R i := by
  rintro ⟨R, hR, hx⟩
  let D := dualPoint (dimension_of_basis b) L
  have eq (i : Fin 4) : D = R i := (hx i D).mp ⟨(incident_dual_iff _ _ _).mp (hi i), hK⟩
  exact (show (0 : Fin 4) ≠ 1 by decide) (hR ((eq 0).symm.trans (eq 1)))

end Transversal

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveDualTransversal
