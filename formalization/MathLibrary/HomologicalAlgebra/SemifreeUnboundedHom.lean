import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject
open scoped DirectSum

namespace MathLibrary.HomologicalAlgebra.SemifreeUnboundedHom

local notation "A" => ModuleCat ℤ
local notation "K" => CochainComplex A ℤ
local notation "Z" => ModuleCat.of ℤ ℤ

abbrev freePair := ModuleCat.of ℤ (ℤ × ℤ)
abbrev residueModule (l : ℕ) := ModuleCat.of ℤ (ZMod l)

def pairDifferential (l : ℕ) : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  ((l : ℤ) • LinearMap.snd ℤ ℤ ℤ).prod 0

theorem pairDifferential_apply (l : ℕ) (a b : ℤ) :
    pairDifferential l (a,b) = ((l:ℤ)*b,0) := rfl

theorem pairDifferential_square (l : ℕ) :
    (pairDifferential l).comp (pairDifferential l) = 0 := by
  apply LinearMap.ext
  rintro ⟨a,b⟩
  simp [pairDifferential_apply]

/-- The degreewise two-basis-vector model of the sum of all translated
two-term resolutions: the second generator maps to l times the next
first generator. It is unbounded in both directions. -/
noncomputable def P (l : ℕ) : K where
  X _ := freePair
  d i j := if j=i+1 then ModuleCat.ofHom (pairDifferential l) else 0
  d_comp_d' i j k _ _ := by
    split_ifs <;> try simp
    apply ModuleCat.hom_ext
    exact pairDifferential_square l
  shape i j h := by
    have hn : j ≠ i+1 := by
      intro e
      exact h (by simp [ComplexShape.up_Rel,e])
    rw [if_neg hn]

@[simp] theorem P_d_next (l : ℕ) (i : ℤ) :
    (P l).d i (i+1) = ModuleCat.ofHom (pairDifferential l) := by simp [P]

theorem P_d_apply (l : ℕ) (i : ℤ) (a b : ℤ) :
    (P l).d i (i+1) (a,b) = ((l:ℤ)*b,0) := by rw [P_d_next]; rfl

/-- The actual target with one residue module in every cochain degree. -/
noncomputable def X (l : ℕ) : K where
  X _ := residueModule l
  d _ _ := 0

@[simp] theorem X_d (l : ℕ) (i j : ℤ) : (X l).d i j = 0 := rfl

def reduction (l : ℕ) : (ℤ × ℤ) →ₗ[ℤ] ZMod l :=
  (Int.castAddHom (ZMod l)).toIntLinearMap.comp (LinearMap.fst ℤ ℤ ℤ)

theorem reduction_apply (l : ℕ) (a b : ℤ) : reduction l (a,b) = (a : ZMod l) := rfl

/-- Actual augmentation to the zero-differential unbounded complex. -/
noncomputable def augmentation (l : ℕ) : P l ⟶ X l where
  f _ := ModuleCat.ofHom (reduction l)
  comm' i j hij := by
    have h : j=i+1 := by simpa [ComplexShape.up_Rel,eq_comm] using hij
    subst j
    rw [X_d,comp_zero,P_d_next]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a,b⟩
    change 0 = reduction l (pairDifferential l (a,b))
    simp [pairDifferential_apply,reduction_apply]

def kernelMap (l : ℕ) : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  ((l:ℤ) • LinearMap.fst ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ)

theorem kernelMap_apply (l : ℕ) (a b : ℤ) : kernelMap l (a,b) = ((l:ℤ)*a,b) := rfl

noncomputable def kernelInclusion (l : ℕ) : P 1 ⟶ P l where
  f _ := ModuleCat.ofHom (kernelMap l)
  comm' i j hij := by
    have h : j=i+1 := by simpa [ComplexShape.up_Rel,eq_comm] using hij
    subst j
    rw [P_d_next,P_d_next]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a,b⟩
    change pairDifferential l (kernelMap l (a,b)) = kernelMap l (pairDifferential 1 (a,b))
    simp [pairDifferential_apply,kernelMap_apply]

noncomputable def resolutionSequence (l : ℕ) : ShortComplex K :=
  ShortComplex.mk (kernelInclusion l) (augmentation l) (by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a,b⟩
    change reduction l (kernelMap l (a,b)) = 0
    simp [kernelMap_apply,reduction_apply])

theorem resolutionSequence_exact (l : ℕ) (hl : l ≠ 0) :
    (resolutionSequence l).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    rintro ⟨a,b⟩
    change ((a : ZMod l) = 0) ↔ (∃ x : ℤ × ℤ, kernelMap l x = (a,b))
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(q,b),rfl⟩
    · rintro ⟨⟨x,y⟩,h⟩
      exact ⟨x,(congrArg Prod.fst h).symm⟩
  · apply (ModuleCat.mono_iff_injective _).2
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change ((l:ℤ)*a,b) = ((l:ℤ)*c,d) at h
    have ha : (l:ℤ)*a=(l:ℤ)*c := congrArg (fun t : ℤ × ℤ => t.1) h
    have hb : b=d := congrArg (fun t : ℤ × ℤ => t.2) h
    exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast hl) ha) hb
  · apply (ModuleCat.epi_iff_surjective _).2
    intro x
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective x
    exact ⟨(a,0),ha⟩

theorem kernel_acyclic : (P 1).Acyclic := by
  rw [HomologicalComplex.acyclic_iff]
  intro i
  rw [(P 1).exactAt_iff' (i-1) i (i+1) ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (i-1) i by simp [ComplexShape.up_Rel]))
    ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i+1) by simp [ComplexShape.up_Rel]))]
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rintro ⟨a,b⟩
  change (P 1).d i (i+1) (a,b) = 0 ↔ (∃ x, (P 1).d (i-1) i x = (a,b))
  have hp : (P 1).d (i-1) i = ModuleCat.ofHom (pairDifferential 1) := by
    simp [P]
  rw [P_d_next,hp]
  -- We use the literal pair-coordinate equality.
  change ((1:ℤ)*b,0) = (0,0) ↔ (∃ x : ℤ × ℤ, pairDifferential 1 x = (a,b))
  constructor
  · intro h
    have hb : b=0 := by simpa using congrArg Prod.fst h
    exact ⟨(0,a),by simp [pairDifferential_apply,hb]⟩
  · rintro ⟨⟨x,y⟩,h⟩
    have hb : b=0 := (congrArg Prod.snd h).symm
    simp [hb]

theorem augmentation_quasiIso (l : ℕ) (hl : l ≠ 0) :
    QuasiIso (augmentation l) where
  quasiIsoAt i := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let h := resolutionSequence_exact l hl
    have h0 : IsZero ((P 1).homology i) := (kernel_acyclic i).isZero_homology
    have h1 : IsZero ((P 1).homology (i+1)) := (kernel_acyclic (i+1)).isZero_homology
    have hm : Mono (homologyMap (augmentation l) i) :=
      (h.homology_exact₂ i).mono_g_iff.2 (h0.eq_of_src _ _)
    have he : Epi (homologyMap (augmentation l) i) :=
      (h.homology_exact₃ i (i+1) (by simp [ComplexShape.up_Rel])).epi_f_iff.2 (h1.eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _



/-- Every cycle in an arbitrary acyclic target module complex has an actual
boundary preimage (the only lifting used for the two semifree layers). -/
theorem liftCycle (Y : K) (hY : Y.Acyclic) (i : ℤ) (v : Y.X i)
    (hv : Y.d i (i+1) v = 0) : ∃ w : Y.X (i-1), Y.d (i-1) i w = v := by
  have h := hY i
  rw [Y.exactAt_iff' (i-1) i (i+1) ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (i-1) i by simp [ComplexShape.up_Rel]))
    ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i+1) by simp [ComplexShape.up_Rel])),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h
  exact (h v).mp hv

def liftPair (M : A) (a b : M) : freePair ⟶ M :=
  ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf ℤ ℕ M).symm a |>.coprod
    ((LinearMap.ringLmapEquivSelf ℤ ℕ M).symm b))

theorem liftPair_apply (M : A) (a b : M) (x y : ℤ) :
    liftPair M a b (x,y) = x • a + y • b := by
  change ((LinearMap.ringLmapEquivSelf ℤ ℕ M).symm a |>.coprod
    ((LinearMap.ringLmapEquivSelf ℤ ℕ M).symm b)) (x,y) = _
  simp [LinearMap.coprod_apply,LinearMap.ringLmapEquivSelf_symm_apply]
  exact congrArg₂ (· + ·) (int_smul_eq_zsmul M.isModule x a) (int_smul_eq_zsmul M.isModule y b)

theorem map_pair_eval (M : A) (f : freePair ⟶ M) (x y : ℤ) :
    f (x,y) = x • f (1,0) + y • f (0,1) := by
  have h : (x,y) = x • ((1,0):ℤ×ℤ) + y • ((0,1):ℤ×ℤ) := by simp
  change f.hom (x,y) = _
  conv_lhs => rw [h,map_add,map_zsmul,map_zsmul]

theorem top_cycle (l : ℕ) {Y : K} (g : P l ⟶ Y) (i : ℤ) :
    Y.d i (i+1) (g.f i (1,0)) = 0 := by
  have h := ConcreteCategory.congr_hom (g.comm i (i+1)) ((1,0):ℤ×ℤ)
  change Y.d i (i+1) (g.f i (1,0)) = g.f (i+1) ((P l).d i (i+1) (1,0)) at h
  rw [P_d_apply,mul_zero] at h
  exact h.trans (show (g.f (i+1)).hom 0 = 0 from map_zero _)

theorem bottom_differential (l : ℕ) {Y : K} (g : P l ⟶ Y) (i : ℤ) :
    Y.d i (i+1) (g.f i (0,1)) = (l:ℤ) • g.f (i+1) (1,0) := by
  have h := ConcreteCategory.congr_hom (g.comm i (i+1)) ((0,1):ℤ×ℤ)
  change Y.d i (i+1) (g.f i (0,1)) = g.f (i+1) ((P l).d i (i+1) (0,1)) at h
  rw [P_d_apply,mul_one] at h
  rw [h]
  change (g.f (i+1)).hom ((l:ℤ),0) = _
  have hh : ((l:ℤ),0) = (l:ℤ) • ((1,0):ℤ × ℤ) := by simp
  rw [hh,map_zsmul]

/-- The two actual semifree layers give K-projectivity even though the
complex is unbounded above and below.  First lift top-generator cycles;
then lift the corrected bottom-generator cycles. -/
theorem P_KProjective (l : ℕ) : (P l).IsKProjective where
  nonempty_homotopy_zero {Y} g hY := by
    have ha (i : ℤ) := liftCycle Y hY i (g.f i (1,0)) (top_cycle l g i)
    choose a ha using ha
    let nextA (i : ℤ) : Y.X i := eqToHom (congrArg Y.X (show i+1-1=i by omega)) (a (i+1))
    have hnext (i : ℤ) : Y.d i (i+1) (nextA i) = g.f (i+1) (1,0) := by
      have he : i+1-1=i := by omega
      unfold nextA
      rw [← ConcreteCategory.comp_apply]
      change ((Y.XIsoOfEq he).hom ≫ Y.d i (i+1)) (a (i+1)) = _
      rw [Y.XIsoOfEq_hom_comp_d]
      exact ha (i+1)
    have hbcycle (i : ℤ) :
        Y.d i (i+1) (g.f i (0,1) - (l:ℤ) • nextA i) = 0 := by
      change (Y.d i (i+1)).hom (_ - _) = _
      rw [map_sub,map_zsmul,bottom_differential,hnext,sub_self]
    have hb (i : ℤ) := liftCycle Y hY i (g.f i (0,1) - (l:ℤ) • nextA i) (hbcycle i)
    choose b hb using hb
    let hmap (i : ℤ) : freePair ⟶ Y.X (i-1) := liftPair _ (a i) (b i)
    let h (i j : ℤ) : (P l).X i ⟶ Y.X j :=
      if e : j=i-1 then hmap i ≫ eqToHom (congrArg Y.X e.symm) else 0
    have hp (i : ℤ) : h i (i-1) = hmap i := by simp [h]
    have hn (i : ℤ) : h (i+1) i = hmap (i+1) ≫
        eqToHom (congrArg Y.X (show i+1-1=i by omega)) := by
      unfold h
      rw [dif_pos (show i=i+1-1 by omega)]
    refine ⟨{hom := h, zero := ?_, comm := ?_}⟩
    · intro i j hij
      have hne : j ≠ i-1 := by
        intro e
        apply hij
        simp [ComplexShape.up_Rel,e]
      exact dif_neg hne
    · intro i
      rw [dNext_eq h (show (ComplexShape.up ℤ).Rel i (i+1) by simp [ComplexShape.up_Rel]),
        prevD_eq h (show (ComplexShape.up ℤ).Rel (i-1) i by simp [ComplexShape.up_Rel]),
        P_d_next,hn,hp,zero_f,add_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨x,y⟩
      change g.f i (x,y) = (eqToHom (congrArg Y.X (show i+1-1=i by omega))).hom (hmap (i+1) ((l:ℤ)*y,0)) +
        Y.d (i-1) i (hmap i (x,y))
      have hg := map_pair_eval (Y.X i) (show freePair ⟶ Y.X i from g.f i) x y
      change g.f i (x,y) = _ at hg
      rw [hg]
      have hxy : hmap i (x,y) = x • a i + y • b i := liftPair_apply _ _ _ _ _
      have hnextxy : hmap (i+1) ((l:ℤ)*y,0) = ((l:ℤ)*y) • a (i+1) := by
        have hh := liftPair_apply (Y.X (i+1-1)) (a (i+1)) (b (i+1)) ((l:ℤ)*y) 0
        rw [zero_smul,add_zero] at hh
        exact hh
      rw [hxy,hnextxy]
      -- Both maps in the equation are linear on integer coefficients.
      change x • g.f i (1,0) + y • g.f i (0,1) =
        (eqToHom (congrArg Y.X (show i+1-1=i by omega))).hom (((l:ℤ)*y) • a (i+1)) +
        (Y.d (i-1) i).hom (x • a i + y • b i)
      rw [map_zsmul,map_add,map_zsmul,map_zsmul,ha,hb,mul_comm (l:ℤ) y,mul_smul]
      change _ = y • ((l:ℤ) • nextA i) + (x • g.f i (1,0) +
        y • (g.f i (0,1)-(l:ℤ) • nextA i))
      rw [zsmul_sub]
      abel





section SemifreeLayers

/-- The first layer has one freely generated cycle in every degree, with
zero differential. The second layer adds the other generator in every
degree. The graded split sequence and the differential formula below
verify the exact two-step semifree filtration. -/
noncomputable def firstLayer : K where
  X _ := Z
  d _ _ := 0

noncomputable def firstLayerInclusion (l : ℕ) : firstLayer ⟶ P l where
  f _ := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
  comm' i j hij := by
    have h : j=i+1 := by simpa [ComplexShape.up_Rel,eq_comm] using hij
    subst j
    change ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ) ≫ (P l).d i (i+1) = 0 ≫ _
    rw [P_d_next,zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change pairDifferential l (a,0) = 0
    simp [pairDifferential_apply]

noncomputable def secondLayerProjection (l : ℕ) : P l ⟶ firstLayer where
  f _ := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
  comm' i j hij := by
    have h : j=i+1 := by simpa [ComplexShape.up_Rel,eq_comm] using hij
    subst j
    change _ ≫ 0 = (P l).d i (i+1) ≫ ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
    rw [P_d_next,comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a,b⟩
    rfl

noncomputable def layerSequence (l : ℕ) : ShortComplex K :=
  ShortComplex.mk (firstLayerInclusion l) (secondLayerProjection l) (by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl)

theorem layerSequence_exact (l : ℕ) : (layerSequence l).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    rintro ⟨a,b⟩
    change b=0 ↔ ∃ c : ℤ, (c,0) = (a,b)
    exact ⟨fun h => ⟨a,by simp [h]⟩,fun ⟨c,h⟩ => (congrArg (fun t : ℤ×ℤ => t.2) h).symm⟩
  · apply (ModuleCat.mono_iff_injective _).2
    intro a b h
    exact congrArg (fun t : ℤ×ℤ => t.1) h
  · apply (ModuleCat.epi_iff_surjective _).2
    intro b
    exact ⟨(0,b),rfl⟩

/-- Graded splitting into two actual rank-one free modules. -/
theorem layer_split (l : ℕ) (i : ℤ) :
    (firstLayerInclusion l).f i ≫ ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ) = 𝟙 Z ∧
    ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ) ≫ (secondLayerProjection l).f i = 𝟙 Z ∧
    ((ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ) ≫ (firstLayerInclusion l).f i) : (P l).X i ⟶ (P l).X i) +
    ((secondLayerProjection l).f i ≫ ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ) : (P l).X i ⟶ (P l).X i) =
      𝟙 ((P l).X i) := by
  refine ⟨?_,?_,?_⟩ <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext
  · intro a; rfl
  · intro a; rfl
  · rintro ⟨a,b⟩; change (a,0)+(0,b)=(a,b); simp

/-- The differential of the new generator is in the old layer, and the
old generators have differential zero. -/
theorem layer_differential (l : ℕ) (i : ℤ) :
    (P l).d i (i+1) = (secondLayerProjection l).f i ≫
      ModuleCat.ofHom ((l:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫
      (firstLayerInclusion l).f (i+1) := by
  rw [P_d_next]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a,b⟩
  rfl

end SemifreeLayers



section ShiftedSum

/-- The summand translated to top degree j consists precisely of the top
coordinate in degree j and bottom coordinate in degree j-1. -/
def summandSub (j i : ℤ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {x | (i ≠ j → x.1 = 0) ∧ (i+1 ≠ j → x.2 = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,hb⟩ ⟨hc,hd⟩
    exact ⟨fun h => by simp [ha h,hc h],fun h => by simp [hb h,hd h]⟩
  smul_mem' := by
    rintro r a ⟨ha,hb⟩
    exact ⟨fun h => by simp [ha h],fun h => by simp [hb h]⟩

theorem summandD_mem (l : ℕ) (j i k : ℤ) (x : summandSub j i) :
    (P l).d i k x.val ∈ summandSub j k := by
  by_cases hk : k=i+1
  · subst k
    obtain ⟨ha,hb⟩ := x.property
    rcases x with ⟨⟨a,b⟩,hx⟩
    rw [P_d_apply]
    exact ⟨fun h => by
      have hz : b = 0 := hb h
      simp [hz],fun _ => rfl⟩
  · have hz : (P l).d i k = 0 := by change (if k=i+1 then ModuleCat.ofHom _ else 0) = 0; rw [if_neg hk]
    rw [hz]
    exact (summandSub j k).zero_mem

/-- Actual two-term subcomplex in degrees j-1 and j. -/
noncomputable def summand (l : ℕ) (j : ℤ) : K where
  X i := ModuleCat.of ℤ (summandSub j i)
  d i k := ModuleCat.ofHom (((P l).d i k).hom.comp (summandSub j i).subtype |>.codRestrict
    (summandSub j k) (summandD_mem l j i k))
  d_comp_d' i k m _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((P l).d_comp_d i k m) x.val
  shape i k h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (P l).d i k x.val = 0
    rw [(P l).shape i k h]
    rfl

noncomputable def summandInclusion (l : ℕ) (j : ℤ) : summand l j ⟶ P l where
  f i := ModuleCat.ofHom (summandSub j i).subtype
  comm' _ _ _ := rfl

theorem summand_support (l : ℕ) (j i : ℤ) (h₁ : i ≠ j) (h₂ : i+1 ≠ j) :
    IsZero ((summand l j).X i) := by
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨⟨a,b⟩,h⟩
  apply Subtype.ext
  change (a,b) = (0,0)
  exact Prod.ext (h.1 h₁) (h.2 h₂)

/-- The top and bottom natural coordinate identifications with a copy of Z. -/
noncomputable def summandTop (l : ℕ) (j : ℤ) : (summand l j).X j ≅ Z := by
  refine (LinearEquiv.ofBijective ((LinearMap.fst ℤ ℤ ℤ).comp (summandSub j j).subtype) ?_).toModuleIso
  constructor
  · rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩ h
    apply Subtype.ext
    exact Prod.ext h ((ha.2 (by omega)).trans (hc.2 (by omega)).symm)
  · intro a
    exact ⟨⟨(a,0),⟨fun h => (h rfl).elim,fun _ => rfl⟩⟩,rfl⟩

noncomputable def summandBottom (l : ℕ) (j : ℤ) : (summand l j).X (j-1) ≅ Z := by
  refine (LinearEquiv.ofBijective ((LinearMap.snd ℤ ℤ ℤ).comp (summandSub j (j-1)).subtype) ?_).toModuleIso
  constructor
  · rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩ h
    apply Subtype.ext
    exact Prod.ext ((ha.1 (by omega)).trans (hc.1 (by omega)).symm) h
  · intro b
    exact ⟨⟨(0,b),⟨fun _ => rfl,fun h => (h (by omega)).elim⟩⟩,rfl⟩

/-- This genuine two-term summand has precisely the multiplication-by-l
differential from its bottom copy of Z to its top copy. -/
theorem summand_d_formula (l : ℕ) (j : ℤ) :
    (summand l j).d (j-1) j ≫ (summandTop l j).hom =
      (summandBottom l j).hom ≫ ModuleCat.ofHom ((l:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨⟨a,b⟩,h⟩
  change ((P l).d (j-1) j (a,b)).1 = (l:ℤ)*b
  have hD : (P l).d (j-1) j = ModuleCat.ofHom (pairDifferential l) := by simp [P]
  rw [hD]
  rfl

/-- Actual finite coordinate projection at degree i onto summand j. -/
def subProjection (j i : ℤ) : (ℤ × ℤ) →ₗ[ℤ] summandSub j i :=
  (((if i=j then LinearMap.fst ℤ ℤ ℤ else 0).prod
      (if i+1=j then LinearMap.snd ℤ ℤ ℤ else 0))).codRestrict (summandSub j i) (by
    intro x
    constructor
    · intro h; simp [if_neg h]
    · intro h; simp [if_neg h])

theorem subProjection_apply (j i : ℤ) (x : ℤ × ℤ) :
    (subProjection j i x).val = (if i=j then x.1 else 0,if i+1=j then x.2 else 0) := by
  unfold subProjection
  split_ifs <;> rfl

theorem subProjection_same (j i : ℤ) (x : summandSub j i) :
    subProjection j i x.val = x := by
  apply Subtype.ext
  rw [subProjection_apply]
  apply Prod.ext
  · change (if i=j then x.val.1 else 0) = x.val.1
    split_ifs with h
    · rfl
    · exact (x.property.1 h).symm
  · change (if i+1=j then x.val.2 else 0) = x.val.2
    split_ifs with h
    · rfl
    · exact (x.property.2 h).symm

theorem subProjection_other (j k i : ℤ) (h : j ≠ k) (x : summandSub j i) :
    subProjection k i x.val = 0 := by
  apply Subtype.ext
  rw [subProjection_apply]
  change (_, _) = (0,0)
  apply Prod.ext
  · change (if i=k then x.val.1 else 0) = 0
    split_ifs with hi
    · exact x.property.1 (by omega)
    · rfl
  · change (if i+1=k then x.val.2 else 0) = 0
    split_ifs with hi
    · exact x.property.2 (by omega)
    · rfl

noncomputable def coordinateProjection (l : ℕ) (j i : ℤ) :
    (P l).X i ⟶ (summand l j).X i := ModuleCat.ofHom (subProjection j i)

theorem inclusion_projection_self (l : ℕ) (j i : ℤ) :
    (summandInclusion l j).f i ≫ coordinateProjection l j i = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact subProjection_same j i

theorem inclusion_projection_other (l : ℕ) (j k i : ℤ) (h : j ≠ k) :
    (summandInclusion l j).f i ≫ coordinateProjection l k i = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact subProjection_other j k i h

/-- At each degree only two summands are nonzero, and the two canonical
projections followed by inclusions resolve the identity. -/
theorem componentDecomposition (l : ℕ) (i : ℤ) :
    coordinateProjection l i i ≫ (summandInclusion l i).f i +
    coordinateProjection l (i+1) i ≫ (summandInclusion l (i+1)).f i = 𝟙 ((P l).X i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a,b⟩
  change (subProjection i i (a,b)).val + (subProjection (i+1) i (a,b)).val = (a,b)
  rw [subProjection_apply,subProjection_apply]
  simp

theorem degreeHom_ext (l : ℕ) (i : ℤ) {M : A} (f g : (P l).X i ⟶ M)
    (h : ∀ j, (summandInclusion l j).f i ≫ f = (summandInclusion l j).f i ≫ g) :
    f = g := by
  calc
    f = 𝟙 _ ≫ f := (id_comp _).symm
    _ = _ := by rw [← componentDecomposition l i,Preadditive.add_comp,assoc,assoc,h i,h (i+1),
      ← assoc,← assoc,← Preadditive.add_comp,componentDecomposition,id_comp]

noncomputable def assemble (l : ℕ) {Y : K} (f : ∀ j, summand l j ⟶ Y) (i : ℤ) :
    (P l).X i ⟶ Y.X i :=
  coordinateProjection l i i ≫ (f i).f i +
    coordinateProjection l (i+1) i ≫ (f (i+1)).f i

theorem assemble_inclusion (l : ℕ) {Y : K} (f : ∀ j, summand l j ⟶ Y) (j i : ℤ) :
    (summandInclusion l j).f i ≫ assemble l f i = (f j).f i := by
  by_cases hj : j=i
  · subst j
    rw [assemble,Preadditive.comp_add,← assoc,← assoc,inclusion_projection_self,
      inclusion_projection_other _ _ _ _ (by omega),id_comp,zero_comp,add_zero]
  · by_cases hk : j=i+1
    · subst j
      rw [assemble,Preadditive.comp_add,← assoc,← assoc,inclusion_projection_other _ _ _ _ (by omega),
        inclusion_projection_self,zero_comp,id_comp,zero_add]
    · exact (summand_support l j i (by omega) (by omega)).eq_of_src _ _

noncomputable def summandDesc (l : ℕ) {Y : K} (f : ∀ j, summand l j ⟶ Y) : P l ⟶ Y where
  f i := assemble l f i
  comm' i k hij := by
    apply degreeHom_ext
    intro j
    rw [← assoc,assemble_inclusion]
    rw [← assoc ((summandInclusion l j).f i) ((P l).d i k) (assemble l f k)]
    rw [(summandInclusion l j).comm i k,assoc,assemble_inclusion]
    exact (f j).comm i k

theorem summandDesc_inclusion (l : ℕ) {Y : K} (f : ∀ j, summand l j ⟶ Y) (j : ℤ) :
    summandInclusion l j ≫ summandDesc l f = f j := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact assemble_inclusion l f j i

/-- Actual coproduct of all translated two-term resolutions. -/
noncomputable def shiftedSumIsColimit (l : ℕ) :
    IsColimit (Cofan.mk (P l) (summandInclusion l)) :=
  mkCofanColimit _ (fun Y => summandDesc l Y.inj)
    (fun Y j => summandDesc_inclusion l Y.inj j)
    (fun Y f h => by
      apply HomologicalComplex.Hom.ext
      funext i
      apply degreeHom_ext
      intro j
      exact (congrArg (fun t : summand l j ⟶ Y.pt => t.f i) (h j)).trans
        (assemble_inclusion l Y.inj j i).symm)

end ShiftedSum

section HomCalculation

open CochainComplex.HomComplex

noncomputable abbrev target (l : ℕ) : K :=
  (CochainComplex.singleFunctor A 0).obj (residueModule l)

theorem precomp_d_zero (l : ℕ) (i j : ℤ) (f : (P l).X j ⟶ residueModule l) :
    (P l).d i j ≫ f = 0 := by
  by_cases h : j=i+1
  · subst j
    rw [P_d_next]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a,b⟩
    change f.hom (pairDifferential l (a,b)) = 0
    rw [pairDifferential_apply]
    have he : ((l:ℤ)*b,0) = (l:ℤ) • ((b,0):ℤ×ℤ) := by simp
    rw [he,map_zsmul,zsmul_eq_mul]
    simp [Int.cast_natCast]
  · change (if j=i+1 then ModuleCat.ofHom (pairDifferential l) else 0) ≫ f = 0
    rw [if_neg h,zero_comp]

theorem cochain_delta_zero (l : ℕ) (n m : ℤ) (z : Cochain (P l) (target l) n) :
    δ n m z = 0 := by
  obtain ⟨f,rfl⟩ := Cochain.toSingleMk_surjective z (-n) (by omega : -n+n=0)
  rw [Cochain.δ_toSingleMk f _ m (-m) (by omega),precomp_d_zero]
  simp

/-- The actual Hom complex has zero differential in every degree, not just
an abstract complex with the same cardinalities. -/
theorem hom_differential_zero (l : ℕ) (n m : ℤ) :
    (CochainComplex.HomComplex (P l) (target l)).d n m = 0 := by
  apply AddCommGrpCat.hom_ext
  ext z
  exact cochain_delta_zero l n m z

set_option maxHeartbeats 1000000 in
noncomputable def pairHomCoordinate (l : ℕ) :
    (freePair ⟶ residueModule l) ≃+ (ZMod l × ZMod l) where
  toFun f := (f (1,0),f (0,1))
  invFun t := liftPair (residueModule l) t.1 t.2
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a,b⟩
    exact (liftPair_apply _ _ _ _ _).trans (map_pair_eval _ f a b).symm
  right_inv t := by
    change (liftPair (residueModule l) t.1 t.2 (1,0),liftPair (residueModule l) t.1 t.2 (0,1)) = t
    rw [liftPair_apply,liftPair_apply]
    simp
  map_add' f g := rfl

/-- Each actual cochain group is the two copies of ZMod l contributed by
the two generators in degree -n. -/
noncomputable def cochainCoordinate (l : ℕ) (n : ℤ) :
    Cochain (P l) (target l) n ≃+ (ZMod l × ZMod l) :=
  (Cochain.toSingleEquiv (p := -n) (q := 0) (n := n) (by omega) :
    Cochain (P l) (target l) n ≃+ ((P l).X (-n) ⟶ residueModule l)).trans (pairHomCoordinate l)

/-- All integer degrees of the genuine Hom complex cohomology. -/
noncomputable def homologyCoordinate (l : ℕ) (n : ℤ) :
    (CochainComplex.HomComplex (P l) (target l)).homology n ≃+ (ZMod l × ZMod l) := by
  let H := CochainComplex.HomComplex (P l) (target l)
  let e : H.homology n ≅ H.X n :=
    (H.isoHomologyπ (n-1) n ((ComplexShape.up ℤ).prev_eq' (by simp [ComplexShape.up_Rel]))
      (hom_differential_zero l _ _)).symm ≪≫
    H.iCyclesIso n (n+1) ((ComplexShape.up ℤ).next_eq' (by simp [ComplexShape.up_Rel]))
      (hom_differential_zero l _ _)
  exact e.addCommGroupIsoToAddEquiv.trans (cochainCoordinate l n)

end HomCalculation

attribute [local instance] HasDerivedCategory.standard

/-- Actual derived replacement and actual K-projectivity, jointly allowing
the unbounded Hom calculation to be read as derived Hom. -/
noncomputable def resolutionDerivedIso (l : ℕ) (hl : l ≠ 0) :
    DerivedCategory.Q.obj (P l) ≅ DerivedCategory.Q.obj (X l) := by
  letI : QuasiIso (augmentation l) := augmentation_quasiIso l hl
  letI : IsIso (DerivedCategory.Q.map (augmentation l)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 inferInstance
  exact asIso (DerivedCategory.Q.map (augmentation l))

/-- The original prime case has an actual K-projective quasi-isomorphic
replacement and the computed genuine Hom cohomology in every integer degree. -/
theorem completeCalculation (l : ℕ) (hl : Nat.Prime l) :
    QuasiIso (augmentation l) ∧ (P l).IsKProjective ∧
      (∀ n : ℤ, Nonempty ((CochainComplex.HomComplex (P l) (target l)).homology n ≃+
        (ZMod l × ZMod l))) :=
  ⟨augmentation_quasiIso l hl.ne_zero,P_KProjective l,fun n => ⟨homologyCoordinate l n⟩⟩

end MathLibrary.HomologicalAlgebra.SemifreeUnboundedHom
