import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Subspace

namespace MathLibrary.AffineProjectiveGeometry.ProjectivePlaneDuality

open Module

noncomputable section

/-- A projective line is the projectivization of a two-dimensional subspace. -/
abbrev Line (V : Type*) [AddCommGroup V] [Module ℝ V] := {L : Submodule ℝ V // finrank ℝ L = 2}

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Incidence is membership in the projectivized line. -/
def Incident (P : Projectivization ℝ V) (L : Line V) : Prop := P ∈ L.val.projectivization

theorem incident_iff_le (P : Projectivization ℝ V) (L : Line V) : Incident P L ↔ P.submodule ≤ L.val :=
  Submodule.mem_projectivization_iff_submodule_le L.val P

theorem mk_incident_iff {v : V} (hv : v ≠ 0) (L : Line V) :
    Incident (Projectivization.mk ℝ v hv) L ↔ v ∈ L.val :=
  Submodule.mk_mem_projectivization_iff L.val hv

/-- The dual of a real vector space of dimension three also has dimension three. -/
theorem dual_dimension (hDim : finrank ℝ V = 3) : finrank ℝ (Dual ℝ V) = 3 := by
  rw [Subspace.dual_finrank_eq, hDim]

variable [FiniteDimensional ℝ V]

section FunctionalEquations

private theorem functional_ker_finrank (hDim : finrank ℝ V = 3) {f : Dual ℝ V} (hf : f ≠ 0) :
    finrank ℝ f.ker = 2 := by
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hf), finrank_top, finrank_self, hDim] at hr
  omega

/-- The equation defined by a nonzero functional gives a projective line. -/
def functionalLine (hDim : finrank ℝ V = 3) (f : Dual ℝ V) (hf : f ≠ 0) : Line V :=
  ⟨f.ker, functional_ker_finrank hDim hf⟩

/-- A representative is on a functional line precisely when the functional vanishes on it. -/
theorem mk_incident_functionalLine_iff (hDim : finrank ℝ V = 3) {v : V} (hv : v ≠ 0) (f : Dual ℝ V) (hf : f ≠ 0) :
    Incident (Projectivization.mk ℝ v hv) (functionalLine hDim f hf) ↔ f v = 0 :=
  mk_incident_iff hv (functionalLine hDim f hf)

private theorem line_ann_finrank (hDim : finrank ℝ V = 3) (L : Line V) : finrank ℝ L.val.dualAnnihilator = 1 := by
  have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq L.val
  rw [L.property, hDim] at hr
  omega

/-- The dual point of a line is its actual one-dimensional space of vanishing functionals. -/
def dualPoint (hDim : finrank ℝ V = 3) (L : Line V) : Projectivization ℝ (Dual ℝ V) :=
  Projectivization.mk'' L.val.dualAnnihilator (line_ann_finrank hDim L)

theorem dualPoint_submodule (hDim : finrank ℝ V = 3) (L : Line V) :
    (dualPoint hDim L).submodule = L.val.dualAnnihilator := Projectivization.submodule_mk'' _ _

/-- The dual point is the projective class of precisely the nonzero functionals defining the line. -/
theorem dualPoint_eq_mk_iff (hDim : finrank ℝ V = 3) (L : Line V) (f : Dual ℝ V) (hf : f ≠ 0) :
    dualPoint hDim L = Projectivization.mk ℝ f hf ↔ L.val = f.ker := by
  constructor
  · intro h
    have hspan : L.val.dualAnnihilator = ℝ ∙ f := by
      rw [← dualPoint_submodule hDim L, h, Projectivization.submodule_mk]
    have hmem : f ∈ L.val.dualAnnihilator := by
      rw [hspan]
      exact Submodule.mem_span_singleton_self _
    rw [Submodule.mem_dualAnnihilator] at hmem
    apply Submodule.eq_of_le_of_finrank_le
    · exact fun v hv => hmem v hv
    · rw [functional_ker_finrank hDim hf, L.property]
  · intro h
    have hmem : f ∈ L.val.dualAnnihilator := by
      rw [h, Submodule.mem_dualAnnihilator]
      exact fun _ hv => hv
    apply Projectivization.submodule_injective
    rw [dualPoint_submodule hDim L, Projectivization.submodule_mk]
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hf, line_ann_finrank hDim L]

/-- Any nonzero representative of the dual point is an equation for the original line. -/
theorem functionalLine_dualPoint (hDim : finrank ℝ V = 3) (L : Line V) :
    functionalLine hDim (dualPoint hDim L).rep (dualPoint hDim L).rep_nonzero = L := by
  apply Subtype.ext
  let Q := dualPoint hDim L
  exact ((dualPoint_eq_mk_iff hDim L Q.rep Q.rep_nonzero).mp (Projectivization.mk_rep Q).symm).symm

/-- Math Workspace anchor: h-c683d39c2d4bfb0c. Every projective line has one projective class of equations. -/
theorem exists_unique_functional_equation (hDim : finrank ℝ V = 3) (L : Line V) :
    ∃! Q : Projectivization ℝ (Dual ℝ V), functionalLine hDim Q.rep Q.rep_nonzero = L := by
  refine ⟨dualPoint hDim L, functionalLine_dualPoint hDim L, ?_⟩
  intro P h
  have hker : L.val = P.rep.ker := (congrArg Subtype.val h).symm
  exact (((dualPoint_eq_mk_iff hDim L P.rep P.rep_nonzero).mpr hker).trans (Projectivization.mk_rep P)).symm

end FunctionalEquations

section DualIncidence

private theorem point_ann_finrank (hDim : finrank ℝ V = 3) (P : Projectivization ℝ V) :
    finrank ℝ P.submodule.dualAnnihilator = 2 := by
  have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq P.submodule
  rw [P.finrank_submodule, hDim] at hr
  omega

/-- Math Workspace anchor: h-cbc284bbd4a96d63. The dual line comprises the functionals vanishing at a point. -/
def dualLine (hDim : finrank ℝ V = 3) (P : Projectivization ℝ V) : Line (Dual ℝ V) :=
  ⟨P.submodule.dualAnnihilator, point_ann_finrank hDim P⟩

/-- A represented point has the expected dual line of functionals. -/
theorem dualLine_mk (hDim : finrank ℝ V = 3) {v : V} (hv : v ≠ 0) :
    (dualLine hDim (Projectivization.mk ℝ v hv)).val = (ℝ ∙ v).dualAnnihilator := by
  change (Projectivization.mk ℝ v hv).submodule.dualAnnihilator = _
  rw [Projectivization.submodule_mk]

/-- A represented point's dual line is the kernel of evaluation on its representative. -/
theorem dualLine_mk_ker_eval (hDim : finrank ℝ V = 3) {v : V} (hv : v ≠ 0) :
    (dualLine hDim (Projectivization.mk ℝ v hv)).val = LinearMap.ker (Dual.eval ℝ V v) := by
  rw [dualLine_mk]
  ext f
  rw [Submodule.mem_dualAnnihilator, LinearMap.mem_ker, Dual.eval_apply]
  constructor
  · exact fun h => h _ (Submodule.mem_span_singleton_self _)
  · intro h w hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, h, smul_zero]

/-- Math Workspace anchor: h-98f34ac6f22ff6fc. Incidence reverses under duality. -/
theorem incident_dual_iff (hDim : finrank ℝ V = 3) (P : Projectivization ℝ V) (L : Line V) :
    Incident P L ↔ Incident (dualPoint hDim L) (dualLine hDim P) := by
  simp only [incident_iff_le, dualPoint_submodule]
  exact Subspace.dualAnnihilator_le_dualAnnihilator_iff.symm

/-- Duality gives a bijection from projective lines to dual points. -/
def dualPointEquiv (hDim : finrank ℝ V = 3) : Line V ≃ Projectivization ℝ (Dual ℝ V) where
  toFun := dualPoint hDim
  invFun Q := functionalLine hDim Q.rep Q.rep_nonzero
  left_inv := functionalLine_dualPoint hDim
  right_inv Q := ((dualPoint_eq_mk_iff hDim _ _ Q.rep_nonzero).mpr rfl).trans (Projectivization.mk_rep Q)

/-- Duality gives a bijection from projective points to dual lines. -/
theorem dualLine_bijective (hDim : finrank ℝ V = 3) : Function.Bijective (dualLine (V := V) hDim) := by
  constructor
  · intro P Q h
    apply Projectivization.submodule_injective
    exact Subspace.dualAnnihilator_inj.mp (congrArg Subtype.val h)
  · intro L
    have hr := Subspace.finrank_add_finrank_dualCoannihilator_eq L.val
    rw [L.property, hDim] at hr
    have hrank : finrank ℝ L.val.dualCoannihilator = 1 := by omega
    refine ⟨Projectivization.mk'' L.val.dualCoannihilator hrank, Subtype.ext ?_⟩
    change (Projectivization.mk'' L.val.dualCoannihilator hrank).submodule.dualAnnihilator = L.val
    rw [Projectivization.submodule_mk'', Subspace.dualCoannihilator_dualAnnihilator_eq]

/-- Evaluating at each point gives its canonical point in the double dual projective plane. -/
def evaluationPoint (P : Projectivization ℝ V) : Projectivization ℝ (Dual ℝ (Dual ℝ V)) :=
  Projectivization.map (Dual.eval ℝ V) (Module.evalEquiv ℝ V).injective P

private theorem evaluationPoint_submodule (P : Projectivization ℝ V) :
    (evaluationPoint P).submodule = P.submodule.map (Dual.eval ℝ V) := by
  induction P using Projectivization.ind with
  | h v hv => simp [evaluationPoint, Projectivization.map_mk, Submodule.map_span]

/-- Taking the dual line and then its dual point is evaluation in the double dual. -/
theorem double_dual_point (hDim : finrank ℝ V = 3) (P : Projectivization ℝ V) :
    dualPoint (dual_dimension hDim) (dualLine hDim P) = evaluationPoint P := by
  apply Projectivization.submodule_injective
  rw [dualPoint_submodule, evaluationPoint_submodule]
  exact Subspace.dualAnnihilator_dualAnnihilator_eq_map P.submodule

/-- Taking the dual point and then its dual line transports the original line by evaluation. -/
theorem double_dual_line (hDim : finrank ℝ V = 3) (L : Line V) :
    (dualLine (dual_dimension hDim) (dualPoint hDim L)).val = L.val.map (Dual.eval ℝ V) := by
  change (dualPoint hDim L).submodule.dualAnnihilator = _
  rw [dualPoint_submodule, Subspace.dualAnnihilator_dualAnnihilator_eq_map]

end DualIncidence

end

end MathLibrary.AffineProjectiveGeometry.ProjectivePlaneDuality
