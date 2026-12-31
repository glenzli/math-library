import MathLibrary.AffineProjectiveGeometry.ProjectiveJoiningAndSection
import MathLibrary.AffineProjectiveGeometry.ProjectiveDualMotion

namespace MathLibrary.AffineProjectiveGeometry.PencilPerspectiveCharacterization

open Module ProjectivePlaneDuality ProjectiveDualJoins ProjectiveDualTransversal PencilParameterSpaces
open ProjectiveJoiningAndSection
open scoped Matrix

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The actual point-row equivalence induced by the given linear equivalence. -/
def rowCorrespondence {L M : Line V} (e : L.val ≃ₗ[ℝ] M.val) : PointRow L ≃ PointRow M :=
  (pointRowParameters L).symm.trans ((projectivizeEquiv e).trans (pointRowParameters M))

private def rowPoint (L : Line V) (w : L.val) (hw : w ≠ 0) : PointRow L :=
  pointRowParameters L (Projectivization.mk ℝ w hw)

private theorem val_ne_zero {L : Line V} {w : L.val} (hw : w ≠ 0) : w.val ≠ 0 := fun h => hw (Subtype.ext h)

private theorem rowPoint_val (L : Line V) (w : L.val) (hw : w ≠ 0) :
    (rowPoint L w hw).val = Projectivization.mk ℝ w.val (val_ne_zero hw) := rfl

private theorem rowCorrespondence_rowPoint {L M : Line V} (e : L.val ≃ₗ[ℝ] M.val) (w : L.val) (hw : w ≠ 0) :
    rowCorrespondence e (rowPoint L w hw) = rowPoint M (e w) (e.map_ne_zero_iff.mpr hw) := by
  simp only [rowCorrespondence, rowPoint, Equiv.trans_apply, Equiv.symm_apply_apply, projectivizeEquiv_mk]

private theorem rep_mem (L : Line V) (S : Projectivization ℝ V) (hS : Incident S L) : S.rep ∈ L.val := by
  apply (mk_incident_iff S.rep_nonzero L).mp
  rwa [Projectivization.mk_rep]

private def commonRepresentative (L : Line V) (S : Projectivization ℝ V) (hS : Incident S L) : L.val :=
  ⟨S.rep, rep_mem L S hS⟩

private theorem commonRepresentative_ne (L : Line V) (S : Projectivization ℝ V) (hS : Incident S L) :
    commonRepresentative L S hS ≠ 0 := fun he => S.rep_nonzero (congrArg Subtype.val he)

private theorem rowPoint_common (L : Line V) (S : Projectivization ℝ V) (hS : Incident S L) :
    rowPoint L (commonRepresentative L S hS) (commonRepresentative_ne L S hS) = ⟨S, hS⟩ := by
  apply Subtype.ext
  rw [rowPoint_val]
  exact Projectivization.mk_rep S

variable [FiniteDimensional ℝ V]

private theorem common_point_unique (hd : finrank ℝ V = 3) {L M : Line V} (hLM : L ≠ M)
    {S Q : Projectivization ℝ V} (hS₁ : Incident S L) (hS₂ : Incident S M)
    (hQ₁ : Incident Q L) (hQ₂ : Incident Q M) : Q = S := by
  obtain ⟨T, _, hu⟩ := exists_unique_intersection hd hLM
  exact (hu Q ⟨hQ₁, hQ₂⟩).trans (hu S ⟨hS₁, hS₂⟩).symm

private theorem common_vector_proportional (hd : finrank ℝ V = 3) {L M : Line V} (hLM : L ≠ M)
    (S : Projectivization ℝ V) (hS₁ : Incident S L) (hS₂ : Incident S M) {w : V}
    (hwL : w ∈ L.val) (hwM : w ∈ M.val) : ∃ r : ℝ, r • S.rep = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  have he := common_point_unique hd hLM hS₁ hS₂ ((mk_incident_iff hw L).mpr hwL) ((mk_incident_iff hw M).mpr hwM)
  exact (Projectivization.mk_eq_mk_iff' ℝ w S.rep hw S.rep_nonzero).mp (he.trans (Projectivization.mk_rep S).symm)

omit [FiniteDimensional ℝ V] in
/-- If the common point is fixed, a scalar normalization fixes its chosen nonzero vector. -/
theorem normalize_common_representative {L M : Line V} (e : L.val ≃ₗ[ℝ] M.val)
    (S : Projectivization ℝ V) (hS₁ : Incident S L) (hS₂ : Incident S M)
    (hFixed : (rowCorrespondence e ⟨S, hS₁⟩).val = S) :
    ∃ E : L.val ≃ₗ[ℝ] M.val, rowCorrespondence E = rowCorrespondence e ∧
      E (commonRepresentative L S hS₁) = commonRepresentative M S hS₂ := by
  let s := commonRepresentative L S hS₁
  have hs : s ≠ 0 := commonRepresentative_ne L S hS₁
  have hs' : (e s).val ≠ 0 := val_ne_zero (e.map_ne_zero_iff.mpr hs)
  have he : Projectivization.mk ℝ (e s).val hs' = S := by
    have h := hFixed
    rw [← rowPoint_common L S hS₁, rowCorrespondence_rowPoint, rowPoint_val] at h
    exact h
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hs' S.rep_nonzero).mp
    (he.trans (Projectivization.mk_rep S).symm)
  have hrn : r ≠ 0 := by
    rintro rfl
    exact hs' (hr.symm.trans (zero_smul ℝ S.rep))
  let E : L.val ≃ₗ[ℝ] M.val := e.trans (LinearEquiv.smulOfUnit (Units.mk0 r⁻¹ (inv_ne_zero hrn)))
  have hE (w : L.val) : (E w).val = r⁻¹ • (e w).val := rfl
  refine ⟨E, ?_, Subtype.ext ?_⟩
  · apply Equiv.ext
    intro X
    obtain ⟨Y, rfl⟩ := (pointRowParameters L).surjective X
    rw [← Projectivization.mk_rep Y]
    change rowCorrespondence E (rowPoint L Y.rep Y.rep_nonzero) = rowCorrespondence e (rowPoint L Y.rep Y.rep_nonzero)
    rw [rowCorrespondence_rowPoint, rowCorrespondence_rowPoint]
    apply Subtype.ext
    rw [rowPoint_val, rowPoint_val]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨r⁻¹, (hE Y.rep).symm⟩
  · change (E s).val = S.rep
    rw [hE, ← hr, smul_smul, inv_mul_cancel₀ hrn, one_smul]

private theorem exists_outside_vector {L M : Line V} (hne : L ≠ M) : ∃ u : L.val, u.val ∉ M.val := by
  have hn : ¬ L.val ≤ M.val := by
    intro h
    exact hne (Subtype.ext (Submodule.eq_of_le_of_finrank_le h (M.property.trans L.property.symm).le))
  obtain ⟨u, hu, huM⟩ := SetLike.not_le_iff_exists.mp hn
  exact ⟨⟨u, hu⟩, huM⟩

omit [FiniteDimensional ℝ V] in
private theorem outside_pair_basis {L M : Line V} (S : Projectivization ℝ V) (hS₁ : Incident S L) (hS₂ : Incident S M)
    (u : L.val) (huM : u.val ∉ M.val) :
    ∃ b : Basis (Fin 2) ℝ L.val, b 0 = commonRepresentative L S hS₁ ∧ b 1 = u := by
  let s := commonRepresentative L S hS₁
  have hLI : LinearIndependent ℝ (![s, u] : Fin 2 → L.val) :=
    (LinearIndependent.pair_iff' (commonRepresentative_ne L S hS₁)).mpr fun r he => by
      have h := congrArg Subtype.val he
      change r • S.rep = u.val at h
      exact huM (h ▸ M.val.smul_mem r (rep_mem M S hS₂))
  have hcard : Fintype.card (Fin 2) = finrank ℝ L.val := by rw [Fintype.card_fin, L.property]
  let b := basisOfLinearIndependentOfCardEqFinrank hLI hcard
  have he := coe_basisOfLinearIndependentOfCardEqFinrank hLI hcard
  exact ⟨b, congrFun he 0, congrFun he 1⟩

private theorem image_outside_source (hd : finrank ℝ V = 3) {L M : Line V} (hne : L ≠ M)
    (S : Projectivization ℝ V) (hS₁ : Incident S L) (hS₂ : Incident S M) (e : L.val ≃ₗ[ℝ] M.val)
    (he : e (commonRepresentative L S hS₁) = commonRepresentative M S hS₂) (u : L.val) (huM : u.val ∉ M.val) :
    (e u).val ∉ L.val := by
  intro h
  obtain ⟨r, hr⟩ := common_vector_proportional hd hne S hS₁ hS₂ h (e u).property
  have heq : r • (commonRepresentative M S hS₂) = e u := Subtype.ext hr
  rw [← he, ← map_smul] at heq
  have hu := congrArg Subtype.val (e.injective heq)
  change r • S.rep = u.val at hu
  exact huM (hu ▸ M.val.smul_mem r (rep_mem M S hS₂))

/-- An exterior point is a center precisely when each original point and its image lie on a line through it. -/
def IsProjectionCenter (L M : Line V) (F : PointRow L → PointRow M) (C : Projectivization ℝ V) : Prop :=
  ¬ Incident C L ∧ ¬ Incident C M ∧
    ∀ X : PointRow L, ∃ N : Line V, Incident C N ∧ Incident X.val N ∧ Incident (F X).val N

/-- For an exterior center this incidence criterion is exactly the unique section of the center join. -/
theorem center_matches_projection (b : Basis (Fin 3) ℝ V) (L M : Line V) (F : PointRow L → PointRow M)
    {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val) (hcM : c ∉ M.val) :
    IsProjectionCenter L M F (Projectivization.mk ℝ c hc) ↔ ∀ X, F X = centralProjection b L M hc hcL hcM X := by
  constructor
  · intro h X
    obtain ⟨N, hCN, hXN, hFN⟩ := h.2.2 X
    rw [(centerJoin_unique b L hc hcL X N).mp ⟨hCN, hXN⟩] at hFN
    exact Subtype.ext ((centralProjection_incident b L M hc hcL hcM X (F X).val).mp ⟨hFN, (F X).property⟩)
  · intro he
    refine ⟨fun h => hcL ((mk_incident_iff hc L).mp h), fun h => hcM ((mk_incident_iff hc M).mp h), ?_⟩
    intro X
    let N := centerJoin b L hc hcL X
    exact ⟨N.val, N.property, centerJoin_incident b L hc hcL X,
      ((centralProjection_incident b L M hc hcL hcM X (F X).val).mpr (congrArg Subtype.val (he X))).1⟩

private theorem center_from_vector_difference (b : Basis (Fin 3) ℝ V) {L M : Line V} (e : L.val ≃ₗ[ℝ] M.val)
    {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val) (hcM : c ∉ M.val)
    (hDelta : ∀ w : L.val, ∃ r : ℝ, (e w).val = w.val + r • c) :
    IsProjectionCenter L M (rowCorrespondence e) (Projectivization.mk ℝ c hc) := by
  refine ⟨fun h => hcL ((mk_incident_iff hc L).mp h), fun h => hcM ((mk_incident_iff hc M).mp h), ?_⟩
  intro X
  obtain ⟨P, rfl⟩ := (pointRowParameters L).surjective X
  rw [← Projectivization.mk_rep P]
  let w := P.rep
  have hw : w ≠ 0 := P.rep_nonzero
  change ∃ N : Line V, Incident (Projectivization.mk ℝ c hc) N ∧ Incident (rowPoint L w hw).val N ∧
    Incident (rowCorrespondence e (rowPoint L w hw)).val N
  let N := centerJoin b L hc hcL (rowPoint L w hw)
  have hX := centerJoin_incident b L hc hcL (rowPoint L w hw)
  have hcN : c ∈ N.val.val := (mk_incident_iff hc N.val).mp N.property
  have hwN : w.val ∈ N.val.val := (mk_incident_iff (val_ne_zero hw) N.val).mp hX
  refine ⟨N.val, N.property, hX, ?_⟩
  rw [rowCorrespondence_rowPoint, rowPoint_val, mk_incident_iff]
  obtain ⟨r, hr⟩ := hDelta w
  rw [hr]
  exact N.val.val.add_mem hwN (N.val.val.smul_mem r hcN)

/-- A projective correspondence fixing the common point has an exterior center. -/
theorem exists_center_of_fixed (b : Basis (Fin 3) ℝ V) {L M : Line V} (hne : L ≠ M) (e : L.val ≃ₗ[ℝ] M.val)
    (S : Projectivization ℝ V) (hS₁ : Incident S L) (hS₂ : Incident S M) (hf : (rowCorrespondence e ⟨S, hS₁⟩).val = S) :
    ∃ C, IsProjectionCenter L M (rowCorrespondence e) C := by
  obtain ⟨E, hE, hFixed⟩ := normalize_common_representative e S hS₁ hS₂ hf
  obtain ⟨u, huM⟩ := exists_outside_vector hne
  have huL := image_outside_source (dimension_of_basis b) hne S hS₁ hS₂ E hFixed u huM
  let c := (E u).val - u.val
  have hcL : c ∉ L.val := by
    intro h
    have hx := L.val.add_mem h u.property
    change (E u).val - u.val + u.val ∈ L.val at hx
    exact huL (by simpa only [sub_add_cancel] using hx)
  have hcM : c ∉ M.val := by
    intro h
    have hx := M.val.sub_mem (E u).property h
    change (E u).val - ((E u).val - u.val) ∈ M.val at hx
    exact huM (by simpa only [sub_sub_cancel] using hx)
  have hc : c ≠ 0 := fun he => hcL (he.symm ▸ L.val.zero_mem)
  obtain ⟨a, ha, ha'⟩ := outside_pair_basis S hS₁ hS₂ u huM
  have hDelta (w : L.val) : ∃ r : ℝ, (E w).val = w.val + r • c := by
    let s := commonRepresentative L S hS₁
    let α := a.repr w 0
    let β := a.repr w 1
    have hw : α • s + β • u = w := by
      have h := a.sum_repr w
      rw [Fin.sum_univ_two, ha, ha'] at h
      exact h
    refine ⟨β, ?_⟩
    rw [← hw, map_add, map_smul, map_smul]
    change α • (E s).val + β • (E u).val = α • s.val + β • u.val + β • ((E u).val - u.val)
    rw [show E s = commonRepresentative M S hS₂ from hFixed]
    change α • S.rep + β • (E u).val = α • S.rep + β • u.val + β • ((E u).val - u.val)
    rw [smul_sub]
    abel
  rw [← hE]
  exact ⟨Projectivization.mk ℝ c hc, center_from_vector_difference b E hc hcL hcM hDelta⟩

/-- Every center sends the intersection of the base lines to itself. -/
theorem center_fixes_common (hd : finrank ℝ V = 3) {L M : Line V} (F : PointRow L → PointRow M)
    {C S : Projectivization ℝ V} (hC : IsProjectionCenter L M F C)
    (hS₁ : Incident S L) (hS₂ : Incident S M) : (F ⟨S, hS₁⟩).val = S := by
  obtain ⟨N, hCN, hSN, hFN⟩ := hC.2.2 ⟨S, hS₁⟩
  have hn : N ≠ M := fun he => hC.2.1 (he ▸ hCN)
  exact common_point_unique hd hn hSN hS₂ hFN (F ⟨S, hS₁⟩).property

private theorem two_outside_points {L M : Line V} (hne : L ≠ M) (S : Projectivization ℝ V)
    (hS₁ : Incident S L) (hS₂ : Incident S M) :
    ∃ X Y : PointRow L, X.val ≠ Y.val ∧ ¬ Incident X.val M ∧ ¬ Incident Y.val M := by
  obtain ⟨u, huM⟩ := exists_outside_vector hne
  let s := commonRepresentative L S hS₁
  let t := s + u
  have htM : t.val ∉ M.val := by
    intro h
    have he := M.val.sub_mem h (rep_mem M S hS₂)
    change S.rep + u.val - S.rep ∈ M.val at he
    exact huM (by simpa only [add_sub_cancel_left] using he)
  have hu : u ≠ 0 := fun he => huM ((congrArg Subtype.val he).symm ▸ M.val.zero_mem)
  have ht : t ≠ 0 := fun he => htM ((congrArg Subtype.val he).symm ▸ M.val.zero_mem)
  let X := rowPoint L u hu
  let Y := rowPoint L t ht
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro he
    have he' : X = Y := Subtype.ext he
    have hp : Projectivization.mk ℝ u hu = Projectivization.mk ℝ t ht := (pointRowParameters L).injective he'
    obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ u t hu ht).mp hp
    obtain ⟨a, ha, ha'⟩ := outside_pair_basis S hS₁ hS₂ u huM
    have hs0 : a.repr s 0 = 1 := by rw [show s = a 0 from ha.symm, Basis.repr_self]; simp
    have hu0 : a.repr u 0 = 0 := by rw [← ha', Basis.repr_self]; simp
    have hz := congrArg (fun w : L.val => a.repr w 0) hr
    have hr0 : r = 0 := by simpa [t, hs0, hu0, smul_eq_mul] using hz
    exact hu (by simpa [hr0] using hr.symm)
  · exact fun h => huM ((mk_incident_iff (val_ne_zero hu) M).mp h)
  · exact fun h => htM ((mk_incident_iff (val_ne_zero ht) M).mp h)

private theorem image_point_avoids_source (hd : finrank ℝ V = 3) {L M : Line V} (hne : L ≠ M)
    (F : PointRow L ≃ PointRow M) (S : Projectivization ℝ V) (hS₁ : Incident S L) (hS₂ : Incident S M)
    (hFixed : (F ⟨S, hS₁⟩).val = S) (X : PointRow L) (hX : ¬ Incident X.val M) :
    ¬ Incident (F X).val L := by
  intro hi
  have hSame := common_point_unique hd hne hS₁ hS₂ hi (F X).property
  have he : X = ⟨S, hS₁⟩ := F.injective (Subtype.ext (hSame.trans hFixed.symm))
  apply hX
  rw [he]
  exact hS₂

private theorem center_on_join {L M : Line V} (F : PointRow L ≃ PointRow M)
    (C : Projectivization ℝ V) (hC : IsProjectionCenter L M F C) (P : PointRow L)
    (hne : P.val ≠ (F P).val) : Incident C (joinLine P.val (F P).val hne) := by
  obtain ⟨N, hCN, hPN, hQN⟩ := hC.2.2 P
  have he := eq_joinLine_of_incident hne N hPN hQN
  exact he ▸ hCN

/-- The intersection of two distinct joins makes any exterior projection center unique. -/
theorem projection_center_unique (hd : finrank ℝ V = 3) {L M : Line V} (hne : L ≠ M)
    (F : PointRow L ≃ PointRow M) (S : Projectivization ℝ V) (hS₁ : Incident S L) (hS₂ : Incident S M)
    (hFixed : (F ⟨S, hS₁⟩).val = S) {C D : Projectivization ℝ V}
    (hC : IsProjectionCenter L M F C) (hD : IsProjectionCenter L M F D) : C = D := by
  obtain ⟨X, Y, hXY, hXM, hYM⟩ := two_outside_points hne S hS₁ hS₂
  have hFX := image_point_avoids_source hd hne F S hS₁ hS₂ hFixed X hXM
  have hFY := image_point_avoids_source hd hne F S hS₁ hS₂ hFixed Y hYM
  have hnX : X.val ≠ (F X).val := fun he => hFX (he ▸ X.property)
  have hnY : Y.val ≠ (F Y).val := fun he => hFY (he ▸ Y.property)
  let JX := joinLine X.val (F X).val hnX
  let JY := joinLine Y.val (F Y).val hnY
  have hJ : JX ≠ JY := by
    intro he
    have hYJ : Incident Y.val JX := he.symm ▸ (joinLine_incident hnY).1
    have hx := eq_joinLine_of_incident hXY JX (joinLine_incident hnX).1 hYJ
    have hL := eq_joinLine_of_incident hXY L X.property Y.property
    have hJoin : Incident (F X).val JX := (joinLine_incident hnX).2
    have hEq : JX = L := hx.trans hL.symm
    rw [hEq] at hJoin
    exact hFX hJoin
  exact common_point_unique hd hJ (center_on_join F D hD X hnX) (center_on_join F D hD Y hnY)
    (center_on_join F C hC X hnX) (center_on_join F C hC Y hnY)

/-- Math Workspace anchor: h-1ee47531c70ed1e2. A projective correspondence is an actual
central projection exactly when it fixes the common point. -/
theorem perspective_iff_fixed (b : Basis (Fin 3) ℝ V) {L M : Line V} (hne : L ≠ M) (F : PointRow L ≃ PointRow M)
    (hProjective : IsProjectiveCorrespondence (fun P => (pointRowParameters M).symm (F (pointRowParameters L P))))
    (S : Projectivization ℝ V) (hS₁ : Incident S L) (hS₂ : Incident S M) :
    (∃! C, IsProjectionCenter L M F C) ↔ (F ⟨S, hS₁⟩).val = S := by
  constructor
  · rintro ⟨C, hC, _⟩
    exact center_fixes_common (dimension_of_basis b) F hC hS₁ hS₂
  · intro hFixed
    obtain ⟨_, _, e, he⟩ := hProjective
    have hF : F = rowCorrespondence e := by
      apply Equiv.ext
      intro X
      obtain ⟨P, rfl⟩ := (pointRowParameters L).surjective X
      apply (pointRowParameters M).symm.injective
      have h := congrFun he P
      simpa only [rowCorrespondence, Equiv.trans_apply, Equiv.symm_apply_apply] using h
    have h' : (rowCorrespondence e ⟨S, hS₁⟩).val = S := hF ▸ hFixed
    obtain ⟨C, hC⟩ := exists_center_of_fixed b hne e S hS₁ hS₂ h'
    have hCenter : IsProjectionCenter L M F C := hF.symm ▸ hC
    exact ⟨C, hCenter, fun D hD => projection_center_unique (dimension_of_basis b) hne F S hS₁ hS₂ hFixed hD hCenter⟩

end

end MathLibrary.AffineProjectiveGeometry.PencilPerspectiveCharacterization
