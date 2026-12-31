import MathLibrary.AffineProjectiveGeometry.ProjectiveConicDefinition
import MathLibrary.AffineProjectiveGeometry.ProjectiveDualJoins
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveConicIncidence

open Module ProjectiveConicDefinition ProjectivePlaneDuality ProjectiveDualJoins
open scoped Matrix

noncomputable section

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- The homogeneous coordinate space has real dimension three. -/
theorem coordinates_finrank : finrank ℝ Coordinates = 3 := by
  norm_num [Coordinates, Module.finrank_pi]

/-- A vector is in the radical exactly when it belongs to the matrix kernel. -/
theorem radical_iff_mulVec_zero (q : Form) (p : Coordinates) :
    QuadraticMap.associated q p = 0 ↔ q.toMatrix' *ᵥ p = 0 := by
  constructor
  · intro h
    funext i
    have hi := LinearMap.congr_fun h (Pi.single i 1)
    rw [LinearMap.zero_apply, QuadraticMap.associated_isSymm ℝ q p,
      associated_eq_dotProduct, single_one_dotProduct] at hi
    exact hi
  · intro h
    apply LinearMap.ext
    intro r
    rw [LinearMap.zero_apply, QuadraticMap.associated_isSymm ℝ q p r,
      associated_eq_dotProduct, h, dotProduct_zero]

/-- The singular projective points are precisely the nonzero matrix-kernel directions. -/
theorem mk_mem_singularLocus_iff_mulVec_zero (q : Equation) {p : Coordinates} (hp : p ≠ 0) :
    Projectivization.mk ℝ p hp ∈ singularLocus q ↔ q.val.toMatrix' *ᵥ p = 0 :=
  (mk_mem_singularLocus_iff q hp).trans (radical_iff_mulVec_zero q.val p)

/-- An invertible coefficient matrix induces a nondegenerate bilinear form. -/
theorem associated_nondegenerate (q : Equation) (hq : Nondegenerate q) :
    (QuadraticMap.associated q.val).Nondegenerate := by
  have h := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' q.val.toMatrix'
    ((nondegenerate_iff_det_ne_zero q).mp hq)
  change (Matrix.toBilin' (LinearMap.BilinForm.toMatrix' (QuadraticMap.associated q.val))).Nondegenerate at h
  rwa [Matrix.toBilin'_toMatrix'] at h

/-- A two-dimensional subspace cannot be totally isotropic for a nondegenerate form. -/
theorem no_totally_isotropic_line (q : Equation) (hq : Nondegenerate q) (L : Line Coordinates) :
    ¬ ∀ p ∈ L.val, q.val p = 0 := by
  intro hL
  let B := QuadraticMap.associated q.val
  let dual := LinearMap.BilinForm.toDual B (associated_nondegenerate q hq)
  have hmap : L.val.map dual.toLinearMap ≤ L.val.dualAnnihilator := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro r hr
    change QuadraticMap.associated q.val p r = 0
    rw [associated_polarization, hL _ (L.val.add_mem hp hr), hL _ hp, hL _ hr]
    norm_num
  have hle := Submodule.finrank_mono hmap
  rw [LinearEquiv.finrank_map_eq, L.property] at hle
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq L.val
  rw [L.property, coordinates_finrank] at hdim
  omega

/-- Math Workspace anchor: h-adeabefd70a15f37. No whole real projective line lies on a
nondegenerate conic. -/
theorem no_line_subset_conic (q : Equation) (hq : Nondegenerate q) (L : Line Coordinates) :
    ¬ (↑L.val.projectivization : Set (Projectivization ℝ Coordinates)) ⊆ conic q := by
  intro hL
  apply no_totally_isotropic_line q hq L
  intro p hp
  by_cases hzero : p = 0
  · simp [hzero]
  exact (mk_mem_conic_iff q hzero).mp (hL ((mk_incident_iff hzero L).mpr hp))

/-- Restricting the quadratic form to a two-vector span gives its two square terms and mixed term. -/
theorem form_two_coordinates (q : Form) (s t : ℝ) (p r : Coordinates) :
    q (s • p + t • r) = s ^ 2 * q p + 2 * s * t * QuadraticMap.associated q p r + t ^ 2 * q r := by
  have h := associated_polarization q (s • p) (t • r)
  rw [map_smul (QuadraticMap.associated q (s • p)) t r,
    map_smul (QuadraticMap.associated q) s p, LinearMap.smul_apply,
    q.map_smul s p, q.map_smul t r] at h
  simp only [smul_eq_mul] at h
  linear_combination -2 * h

private theorem line_vector_combination (L : Line Coordinates) {P Q : Projectivization ℝ Coordinates}
    (hne : P ≠ Q) (hP : Incident P L) (hQ : Incident Q L) {v : Coordinates} (hv : v ∈ L.val) :
    ∃ s t : ℝ, s • P.rep + t • Q.rep = v := by
  rw [eq_joinLine_of_incident hne L hP hQ] at hv
  change v ∈ P.submodule ⊔ Q.submodule at hv
  rw [P.submodule_eq, Q.submodule_eq, Submodule.mem_sup] at hv
  obtain ⟨x, hx, y, hy, hxy⟩ := hv
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨s, t, hxy⟩

/-- The mixed coefficient of the two distinct points of a secant cannot vanish. -/
theorem secant_mixed_ne_zero (q : Equation) (hq : Nondegenerate q) (L : Line Coordinates)
    {P Q : Projectivization ℝ Coordinates} (hne : P ≠ Q) (hP : Incident P L) (hQ : Incident Q L)
    (hPc : P ∈ conic q) (hQc : Q ∈ conic q) : QuadraticMap.associated q.val P.rep Q.rep ≠ 0 := by
  intro hB
  apply no_totally_isotropic_line q hq L
  intro v hv
  obtain ⟨s, t, rfl⟩ := line_vector_combination L hne hP hQ hv
  change q.val P.rep = 0 at hPc
  change q.val Q.rep = 0 at hQc
  simp [form_two_coordinates, hPc, hQc, hB]

private theorem eq_of_rep_multiple {P R : Projectivization ℝ Coordinates} (c : ℝ)
    (h : c • P.rep = R.rep) : R = P := by
  rw [← Projectivization.mk_rep R, ← Projectivization.mk_rep P]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ R.rep_nonzero P.rep_nonzero).mpr ⟨c, h⟩

/-- A line containing two distinct conic points meets the conic exactly at that pair. -/
theorem line_intersection_eq_pair (q : Equation) (hq : Nondegenerate q) (L : Line Coordinates)
    {P Q : Projectivization ℝ Coordinates} (hne : P ≠ Q) (hP : Incident P L) (hQ : Incident Q L)
    (hPc : P ∈ conic q) (hQc : Q ∈ conic q) :
    (↑L.val.projectivization : Set (Projectivization ℝ Coordinates)) ∩ conic q = {P, Q} := by
  have hB := secant_mixed_ne_zero q hq L hne hP hQ hPc hQc
  ext R
  constructor
  · rintro ⟨hR, hRc⟩
    have hv : R.rep ∈ L.val := by
      change Incident R L at hR
      rw [← Projectivization.mk_rep R, mk_incident_iff] at hR
      exact hR
    obtain ⟨s, t, hst⟩ := line_vector_combination L hne hP hQ hv
    change q.val R.rep = 0 at hRc
    change q.val P.rep = 0 at hPc
    change q.val Q.rep = 0 at hQc
    rw [← hst, form_two_coordinates, hPc, hQc, mul_zero, mul_zero, zero_add, add_zero] at hRc
    have hz : s = 0 ∨ t = 0 := by
      simp only [mul_eq_zero, two_ne_zero, false_or, hB, or_false] at hRc
      exact hRc
    rcases hz with hs | ht
    · right
      exact eq_of_rep_multiple t (by simpa only [hs, zero_smul, zero_add] using hst)
    · left
      exact eq_of_rep_multiple s (by simpa only [ht, zero_smul, add_zero] using hst)
  · intro hR
    rcases (Set.mem_insert_iff.mp hR) with rfl | hR
    · exact ⟨hP, hPc⟩
    · rcases Set.mem_singleton_iff.mp hR with rfl
      exact ⟨hQ, hQc⟩

/-- A real projective line meets a nondegenerate conic in at most two distinct real points. -/
theorem line_intersection_encard_le_two (q : Equation) (hq : Nondegenerate q) (L : Line Coordinates) :
    ((↑L.val.projectivization : Set (Projectivization ℝ Coordinates)) ∩ conic q).encard ≤ 2 := by
  by_cases h : ((↑L.val.projectivization : Set (Projectivization ℝ Coordinates)) ∩ conic q).encard ≤ 1
  · exact h.trans (by norm_num)
  obtain ⟨P, Q, hP, hQ, hne⟩ := Set.one_lt_encard_iff.mp (lt_of_not_ge h)
  rw [line_intersection_eq_pair q hq L hne hP.1 hQ.1 hP.2 hQ.2, Set.encard_pair hne]

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveConicIncidence
