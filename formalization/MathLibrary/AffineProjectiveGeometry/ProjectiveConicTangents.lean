import MathLibrary.AffineProjectiveGeometry.ProjectiveConicIncidence

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveConicTangents

open ProjectiveConicDefinition ProjectiveConicIncidence ProjectivePlaneDuality ProjectiveDualJoins

noncomputable section

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- At a conic point the restricted quadratic form contains the parameter `t` as a factor. -/
theorem restriction_factor (q : Equation) {P : Projectivization ℝ Coordinates} (hP : P ∈ conic q)
    (r : Coordinates) (s t : ℝ) :
    q.val (s • P.rep + t • r) = t * (2 * s * QuadraticMap.associated q.val P.rep r + t * q.val r) := by
  change q.val P.rep = 0 at hP
  rw [form_two_coordinates, hP]
  ring

/-- The restriction has a double root at `[1:0]` when it is a nonzero multiple of `t²` in
homogeneous coordinates with that first representative. -/
def IsTangent (q : Equation) (P : Projectivization ℝ Coordinates) (L : Line Coordinates) : Prop :=
  Incident P L ∧ ∃ r ∈ L.val, r ∉ P.submodule ∧ ∃ c : ℝ, c ≠ 0 ∧
    ∀ s t : ℝ, q.val (s • P.rep + t • r) = c * t ^ 2

/-- Nondegeneracy ensures that pairing with a projective representative gives a nonzero functional. -/
theorem associated_at_rep_ne_zero (q : Equation) (hq : Nondegenerate q)
    (P : Projectivization ℝ Coordinates) : QuadraticMap.associated q.val P.rep ≠ 0 := by
  intro h
  apply P.rep_nonzero
  exact (associated_nondegenerate q hq).1 P.rep (fun r => LinearMap.congr_fun h r)

/-- The line defined by the associated linear functional at `P`. -/
def tangentLine (q : Equation) (hq : Nondegenerate q) (P : Projectivization ℝ Coordinates) :
    Line Coordinates :=
  functionalLine coordinates_finrank (QuadraticMap.associated q.val P.rep) (associated_at_rep_ne_zero q hq P)

/-- Representatives of the line determined by `P` are exactly the vectors annihilated by `B(P,-)`. -/
theorem mem_tangentLine_iff (q : Equation) (hq : Nondegenerate q)
    (P : Projectivization ℝ Coordinates) (r : Coordinates) :
    r ∈ (tangentLine q hq P).val ↔ QuadraticMap.associated q.val P.rep r = 0 := Iff.rfl

/-- The projective line equation tests incidence by pairing the two representatives. -/
theorem incident_tangentLine_iff (q : Equation) (hq : Nondegenerate q)
    (P Q : Projectivization ℝ Coordinates) :
    Incident Q (tangentLine q hq P) ↔ QuadraticMap.associated q.val P.rep Q.rep = 0 := by
  conv_lhs => rw [← Projectivization.mk_rep Q]
  exact mk_incident_functionalLine_iff coordinates_finrank Q.rep_nonzero _ _

/-- The projective line equation is valid for any chosen nonzero representatives. -/
theorem mk_incident_tangentLine_iff (q : Equation) (hq : Nondegenerate q) {p r : Coordinates}
    (hp : p ≠ 0) (hr : r ≠ 0) :
    Incident (Projectivization.mk ℝ r hr) (tangentLine q hq (Projectivization.mk ℝ p hp)) ↔
      QuadraticMap.associated q.val p r = 0 := by
  rw [tangentLine, mk_incident_functionalLine_iff]
  obtain ⟨k, hk⟩ := Projectivization.exists_smul_eq_mk_rep ℝ p hp
  rw [← hk]
  change QuadraticMap.associated q.val ((k : ℝ) • p) r = 0 ↔ _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right k.ne_zero]

private theorem rep_mem_point (P : Projectivization ℝ Coordinates) : P.rep ∈ P.submodule := by
  rw [P.submodule_eq]
  exact Submodule.mem_span_singleton_self _

private theorem exists_complementary_vector (P : Projectivization ℝ Coordinates) (L : Line Coordinates) :
    ∃ r ∈ L.val, r ∉ P.submodule := by
  by_contra! h
  have hd := Submodule.finrank_mono (show L.val ≤ P.submodule from h)
  rw [L.property, P.finrank_submodule] at hd
  omega

private theorem mk_ne_of_notMem {r : Coordinates} (hr : r ≠ 0)
    (P : Projectivization ℝ Coordinates) (hn : r ∉ P.submodule) :
    Projectivization.mk ℝ r hr ≠ P := by
  intro h
  apply hn
  rw [← h, Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self _

private theorem line_eq_sup (P : Projectivization ℝ Coordinates) (L : Line Coordinates)
    (hP : Incident P L) {r : Coordinates} (hrL : r ∈ L.val) (hrP : r ∉ P.submodule) :
    L.val = P.submodule ⊔ Submodule.span ℝ {r} := by
  have hr : r ≠ 0 := fun h => hrP (h.symm ▸ P.submodule.zero_mem)
  let R := Projectivization.mk ℝ r hr
  have hR : Incident R L := (mk_incident_iff hr L).mpr hrL
  have hne : P ≠ R := (mk_ne_of_notMem hr P hrP).symm
  have he := congrArg Subtype.val (eq_joinLine_of_incident hne L hP hR)
  change L.val = P.submodule ⊔ (Projectivization.mk ℝ r hr).submodule at he
  rwa [Projectivization.submodule_mk] at he

private theorem line_vector_combination (P : Projectivization ℝ Coordinates) (L : Line Coordinates)
    (hP : Incident P L) {r : Coordinates} (hrL : r ∈ L.val) (hrP : r ∉ P.submodule)
    {v : Coordinates} (hv : v ∈ L.val) : ∃ s t : ℝ, s • P.rep + t • r = v := by
  rw [line_eq_sup P L hP hrL hrP, P.submodule_eq, Submodule.mem_sup] at hv
  obtain ⟨x, hx, y, hy, hxy⟩ := hv
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨s, t, hxy⟩

/-- Every direction complementary to `P` in a line detects the double root by the same condition. -/
theorem tangent_iff_bilin_zero_of_basis (q : Equation) (hq : Nondegenerate q)
    {P : Projectivization ℝ Coordinates} (hPc : P ∈ conic q) (L : Line Coordinates)
    (hP : Incident P L) {r : Coordinates} (hrL : r ∈ L.val) (hrP : r ∉ P.submodule) :
    IsTangent q P L ↔ QuadraticMap.associated q.val P.rep r = 0 := by
  constructor
  · rintro ⟨_, v, hvL, hvP, c, _, he⟩
    have hzero := he 0 1
    have hone := he 1 1
    rw [restriction_factor q hPc] at hzero hone
    simp only [mul_zero, zero_mul, one_mul, mul_one, zero_add, one_pow] at hzero hone
    have hB : QuadraticMap.associated q.val P.rep v = 0 := by linarith only [hzero, hone]
    have hself : QuadraticMap.associated q.val P.rep P.rep = 0 :=
      (QuadraticMap.associated_eq_self_apply ℝ q.val P.rep).trans hPc
    obtain ⟨s, t, hst⟩ := line_vector_combination P L hP hvL hvP hrL
    simp only [← hst, map_add, map_smul, hself, hB, smul_zero, add_zero]
  · intro hB
    have hr : q.val r ≠ 0 := by
      intro hr
      apply no_totally_isotropic_line q hq L
      intro v hv
      obtain ⟨s, t, rfl⟩ := line_vector_combination P L hP hrL hrP hv
      simp [restriction_factor q hPc, hB, hr]
    refine ⟨hP, r, hrL, hrP, q.val r, hr, fun s t => ?_⟩
    rw [restriction_factor q hPc, hB]
    ring

/-- Math Workspace anchor: h-9730c0ce649d6471. The unique double-root line is given by `B(P,-)=0`. -/
theorem tangent_iff_eq_tangentLine (q : Equation) (hq : Nondegenerate q)
    {P : Projectivization ℝ Coordinates} (hPc : P ∈ conic q) (L : Line Coordinates) :
    IsTangent q P L ↔ L = tangentLine q hq P := by
  have hT : Incident P (tangentLine q hq P) := (incident_tangentLine_iff q hq P P).mpr
    ((QuadraticMap.associated_eq_self_apply ℝ q.val P.rep).trans hPc)
  constructor
  · intro h
    obtain ⟨r, hrL, hrP⟩ := exists_complementary_vector P L
    have hrT := (mem_tangentLine_iff q hq P r).mpr ((tangent_iff_bilin_zero_of_basis q hq hPc L
      h.1 hrL hrP).mp h)
    apply Subtype.ext
    exact (line_eq_sup P L h.1 hrL hrP).trans (line_eq_sup P _ hT hrT hrP).symm
  · rintro rfl
    obtain ⟨r, hrT, hrP⟩ := exists_complementary_vector P (tangentLine q hq P)
    exact (tangent_iff_bilin_zero_of_basis q hq hPc _ hT hrT hrP).mpr
      ((mem_tangentLine_iff q hq P r).mp hrT)

/-- The tangent through a real point of a nondegenerate conic exists and is unique. -/
theorem exists_unique_tangent (q : Equation) (hq : Nondegenerate q)
    {P : Projectivization ℝ Coordinates} (hPc : P ∈ conic q) : ∃! L, IsTangent q P L :=
  ⟨tangentLine q hq P, (tangent_iff_eq_tangentLine q hq hPc _).mpr rfl,
    fun L hL => (tangent_iff_eq_tangentLine q hq hPc L).mp hL⟩

/-- Every other line through the conic point meets the conic at exactly one further real point. -/
theorem exists_unique_second_point (q : Equation) (hq : Nondegenerate q)
    {P : Projectivization ℝ Coordinates} (hPc : P ∈ conic q) (L : Line Coordinates)
    (hP : Incident P L) (hL : ¬ IsTangent q P L) :
    ∃! Q, Q ≠ P ∧ Incident Q L ∧ Q ∈ conic q := by
  obtain ⟨r, hrL, hrP⟩ := exists_complementary_vector P L
  have hB : QuadraticMap.associated q.val P.rep r ≠ 0 :=
    fun hz => hL ((tangent_iff_bilin_zero_of_basis q hq hPc L hP hrL hrP).mpr hz)
  let t := -(2 * QuadraticMap.associated q.val P.rep r)
  let w := q.val r • P.rep + t • r
  have ht : t ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hB)
  have hwP : w ∉ P.submodule := by
    intro h
    have hs : q.val r • P.rep ∈ P.submodule := P.submodule.smul_mem _ (rep_mem_point P)
    exact hrP ((P.submodule.smul_mem_iff ht).mp ((P.submodule.add_mem_iff_right hs).mp h))
  have hw : w ≠ 0 := fun h => hwP (h.symm ▸ P.submodule.zero_mem)
  let Q := Projectivization.mk ℝ w hw
  have hQP : Q ≠ P := mk_ne_of_notMem hw P hwP
  have hQL : Incident Q L := (mk_incident_iff hw L).mpr
    (L.val.add_mem (L.val.smul_mem _ ((incident_iff_le P L).mp hP (rep_mem_point P))) (L.val.smul_mem _ hrL))
  have hQc : Q ∈ conic q := (mk_mem_conic_iff q hw).mpr (by
    change q.val (q.val r • P.rep + t • r) = 0
    rw [restriction_factor q hPc]
    dsimp only [t]
    ring)
  refine ⟨Q, ⟨hQP, hQL, hQc⟩, ?_⟩
  rintro R ⟨hRP, hRL, hRc⟩
  have hR : R ∈ (↑L.val.projectivization : Set (Projectivization ℝ Coordinates)) ∩ conic q := ⟨hRL, hRc⟩
  rw [line_intersection_eq_pair q hq L hQP.symm hP hQL hPc hQc] at hR
  exact Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hR).resolve_left hRP)

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveConicTangents
