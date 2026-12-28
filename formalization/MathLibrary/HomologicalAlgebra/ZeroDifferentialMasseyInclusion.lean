import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-! # A strict inclusion of zero-differential Massey products

Use the real graded exterior algebras on one and two rational generators.
In zero differential every homogeneous element is a cycle and there are
no boundaries. The full defining-system set for ([a],0,[a]) is computed
in their true degree-two cohomology quotients. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
open Module ExteriorAlgebra
open scoped ExteriorAlgebra
namespace MathLibrary.HomologicalAlgebra.ZeroDifferentialMasseyInclusion

noncomputable section
abbrev V (n : ℕ) := Fin n → ℚ
abbrev A (n : ℕ) := ExteriorAlgebra ℚ (V n)
abbrev Deg (n j : ℕ) := ⋀[ℚ]^j (V n)
abbrev genBasis (n : ℕ) := Pi.basisFun ℚ (Fin n)

/-- Genuine exterior degree-one generators. -/
def gen (n : ℕ) (i : Fin n) : Deg n 1 :=
  ⟨ExteriorAlgebra.ι ℚ (genBasis n i),by
    change ExteriorAlgebra.ι ℚ (genBasis n i) ∈ (LinearMap.range (ExteriorAlgebra.ι ℚ : V n →ₗ[ℚ] A n))^1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _⟩

abbrev a1 := gen 1 0
abbrev a2 := gen 2 0
abbrev e := gen 2 1

def includeV : V 1 →ₗ[ℚ] V 2 where
  toFun v i := if i = 0 then v 0 else 0
  map_add' u v := by funext i; by_cases h : i=0 <;> simp [h]
  map_smul' r v := by funext i; by_cases h : i=0 <;> simp [h]

def retractV : V 2 →ₗ[ℚ] V 1 :=
  LinearMap.pi (fun _ => LinearMap.proj (0 : Fin 2))

theorem inclusion_split : retractV.comp includeV = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i
  rfl

def inclusion : A 1 →ₐ[ℚ] A 2 := ExteriorAlgebra.map includeV

theorem inclusion_injective : Function.Injective inclusion :=
  ExteriorAlgebra.map_injective ⟨retractV,inclusion_split⟩

theorem includeV_a : includeV (genBasis 1 0) = genBasis 2 0 := by
  funext i
  fin_cases i <;> simp [includeV,Pi.basisFun_apply]

theorem inclusion_a : inclusion a1.val = a2.val := by
  change ExteriorAlgebra.map includeV (ExteriorAlgebra.ι ℚ (genBasis 1 0)) =
    ExteriorAlgebra.ι ℚ (genBasis 2 0)
  rw [ExteriorAlgebra.map_apply_ι,includeV_a]

/-- The true zero differential on the exterior grading. -/
def d (n j : ℕ) : Deg n j →ₗ[ℚ] Deg n (j+1) := 0

theorem all_cycles (n j : ℕ) : LinearMap.ker (d n j) = ⊤ := by
  simp [d]

theorem no_boundaries (n j : ℕ) : LinearMap.range (d n j) = ⊥ := by
  simp [d]

/-- Since all cycles equal the homogeneous space and all boundaries
are zero, its actual cohomology is this quotient by zero. -/
abbrev H (n j : ℕ) := Deg n j ⧸ (⊥ : Submodule ℚ (Deg n j))

def cohomEquiv (n j : ℕ) : H n j ≃ₗ[ℚ] Deg n j :=
  Submodule.quotEquivOfEqBot (⊥ : Submodule ℚ (Deg n j)) rfl

def hclass {n j : ℕ} (v : Deg n j) : H n j := Submodule.Quotient.mk v

theorem cohomClass (n j : ℕ) (v : Deg n j) :
    cohomEquiv n j (hclass v) = v :=
  Submodule.quotEquivOfEqBot_apply_mk (⊥ : Submodule ℚ (Deg n j)) rfl v

/-- All degree-two vectors of the actual exterior algebra on one
generator vanish: its genuine exterior-power basis has empty index. -/
theorem source_deg2_zero (v : Deg 1 2) : v = 0 := by
  let B := (genBasis 1).exteriorPower 2
  apply B.repr.injective
  apply Finsupp.ext
  intro s
  have hs : s.val.card = 2 := s.property
  have hle := Finset.card_le_univ s.val
  rw [Fintype.card_fin] at hle
  omega

def twoIndex : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ,by simp⟩

theorem twoIndex_unique (s : Set.powersetCard (Fin 2) 2) : s = twoIndex :=
  Subtype.ext (Finset.eq_univ_of_card _ (s.property.trans (Fintype.card_fin 2).symm))

/-- Exterior multiplication of the actual homogeneous one-vectors, into
the actual degree-two submodule. -/
def mul11 (n : ℕ) (a b : Deg n 1) : Deg n 2 :=
  ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩

def ae : Deg 2 2 := mul11 2 a2 e

/-- The sole element of the genuine degree-two exterior basis is ae:
the order embedding of the full two-element ordered set is the identity. -/
theorem exterior_basis_ae : (genBasis 2).exteriorPower 2 twoIndex = ae := by
  apply Subtype.ext
  rw [exteriorPower.basis_apply]
  change ((exteriorPower.ιMulti ℚ 2)
    (genBasis 2 ∘ (Set.powersetCard.ofFinEmbEquiv.symm twoIndex))).val = _
  rw [exteriorPower.ιMulti_apply_coe]
  let t := Set.powersetCard.ofFinEmbEquiv.symm twoIndex
  have ht0 : t 0 = 0 := by
    have h := t.strictMono (show (0:Fin 2)<1 by decide)
    apply Fin.ext
    have h0 := (t 0).isLt
    have h1 := (t 1).isLt
    exact (by omega)
  have ht1 : t 1 = 1 := by
    have h := t.strictMono (show (0:Fin 2)<1 by decide)
    apply Fin.ext
    have h0 := (t 0).isLt
    have h1 := (t 1).isLt
    exact (by omega)
  change ExteriorAlgebra.ιMulti ℚ 2 (genBasis 2 ∘ t) =
    ExteriorAlgebra.ι ℚ (genBasis 2 0) * ExteriorAlgebra.ι ℚ (genBasis 2 1)
  rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply,mul_one]
  change ExteriorAlgebra.ι ℚ (genBasis 2 (t 0)) *
    ExteriorAlgebra.ι ℚ (genBasis 2 (t 1)) = _
  rw [ht0,ht1]

theorem ae_ne_zero : ae ≠ 0 := by
  rw [← exterior_basis_ae]
  exact ((genBasis 2).exteriorPower 2).ne_zero twoIndex

/-- Every degree-two element is a unique scalar multiple of ae. -/
theorem degree2_span_ae (z : Deg 2 2) : ∃ q : ℚ, q • ae = z := by
  let B := (genBasis 2).exteriorPower 2
  refine ⟨B.repr z twoIndex,?_⟩
  apply B.repr.injective
  apply Finsupp.ext
  intro s
  rw [twoIndex_unique s,← exterior_basis_ae]
  simp [B]

/-- For the actual triple (a,0,a) of degree one, both adjacent products
are zero. In the zero-differential DGA every pair u,v in degree one is
a legitimate defining system. The sign from p=1 is plus. -/
theorem adjacent_zero (n : ℕ) (a : Deg n 1) :
    mul11 n a 0 = 0 ∧ mul11 n 0 a = 0 := by
  constructor <;> apply Subtype.ext <;> simp [mul11]

theorem all_defining_systems (n : ℕ) (a u v : Deg n 1) :
    d n 1 u = mul11 n a 0 ∧ d n 1 v = mul11 n 0 a := by
  rw [(adjacent_zero n a).1,(adjacent_zero n a).2]
  exact ⟨rfl,rfl⟩

/-- Literal formula (38.1) in the actual degree-two component. -/
def value (n : ℕ) (a u v : Deg n 1) : Deg n 2 :=
  mul11 n u a + mul11 n a v

/-- The entire set of defining-system values, with the genuine
cohomology quotient by boundaries (zero in this example). -/
def massey (n : ℕ) (a : Deg n 1) : Set (H n 2) :=
  Set.range (fun uv : Deg n 1 × Deg n 1 => hclass (value n a uv.1 uv.2))

theorem source_massey : massey 1 a1 = {0} := by
  ext z
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩
    change hclass (value 1 a1 u v) ∈ ({0} : Set (H 1 2))
    rw [source_deg2_zero (value 1 a1 u v)]
    simp [hclass]
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst z
    exact ⟨(0,0),by change hclass (value 1 a1 0 0) = 0; rw [source_deg2_zero (value 1 a1 0 0)]; simp [hclass]⟩

def aeClass : H 2 2 := hclass ae

theorem aeClass_ne_zero : aeClass ≠ 0 := by
  intro h
  have hz := congrArg (cohomEquiv 2 2) h
  rw [aeClass,cohomClass,(cohomEquiv 2 2).map_zero] at hz
  exact ae_ne_zero hz

/-- The defining system u=0,v=q e realizes precisely q ae. -/
theorem target_value (q : ℚ) : value 2 a2 0 (q • e) = q • ae := by
  apply Subtype.ext
  change (0 : A 2) * a2.val + a2.val * (q • e.val) = q • (a2.val*e.val)
  rw [zero_mul,zero_add,mul_smul_comm]

/-- Every target defining-system value lies in the ae-line, and every
multiple is attained. This proves the whole Massey set, not just a
single nonzero witness. -/
theorem target_massey : massey 2 a2 = (ℚ ∙ aeClass : Submodule ℚ (H 2 2)) := by
  ext z
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩
    obtain ⟨q,hq⟩ := degree2_span_ae (value 2 a2 u v)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨q,?_⟩
    change q • (Submodule.Quotient.mk ae : H 2 2) = Submodule.Quotient.mk (value 2 a2 u v)
    rw [← Submodule.Quotient.mk_smul,hq]
  · intro h
    obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp h
    refine ⟨(0,q • e),?_⟩
    change hclass (value 2 a2 0 (q • e)) = q • aeClass
    rw [target_value]
    rfl

/-- The map on true degree-two cohomology is the restriction of the
actual induced exterior algebra map, via the zero-differential
cohomology identifications. -/
theorem grade_map_actual (n : ℕ) (z : Deg 1 n) :
    (exteriorPower.map n includeV z).val = inclusion z.val := by
  have he :
      (Deg 2 n).subtype.comp (exteriorPower.map n includeV) =
        inclusion.toLinearMap.comp (Deg 1 n).subtype := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℚ n (V 1))
    rintro _ ⟨a,rfl⟩
    change (exteriorPower.map n includeV (exteriorPower.ιMulti ℚ n a)).val =
      inclusion ((exteriorPower.ιMulti ℚ n a).val)
    rw [exteriorPower.map_apply_ιMulti,exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe,inclusion,ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun he z

def HmapAt (n : ℕ) : H 1 n →ₗ[ℚ] H 2 n :=
  (cohomEquiv 2 n).symm.toLinearMap.comp
    ((exteriorPower.map n includeV).comp (cohomEquiv 1 n).toLinearMap)

abbrev Hmap := HmapAt 2

theorem cohomology_map_a : HmapAt 1 (hclass a1) = hclass a2 := by
  apply (cohomEquiv 2 1).injective
  change (cohomEquiv 2 1) ((cohomEquiv 2 1).symm
    (exteriorPower.map 1 includeV (cohomEquiv 1 1 (hclass a1)))) =
      cohomEquiv 2 1 (hclass a2)
  rw [LinearEquiv.apply_symm_apply,cohomClass,cohomClass]
  apply Subtype.ext
  rw [grade_map_actual,inclusion_a]

theorem strict_massey_inclusion :
    Hmap '' (massey 1 a1) ⊂ massey 2 a2 := by
  rw [source_massey,Set.image_singleton,Hmap.map_zero,target_massey,Set.ssubset_def]
  constructor
  · intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Submodule.zero_mem _
  · intro h
    have hz := h (Submodule.mem_span_singleton_self aeClass)
    exact aeClass_ne_zero (Set.mem_singleton_iff.mp hz)

end
end MathLibrary.HomologicalAlgebra.ZeroDifferentialMasseyInclusion
