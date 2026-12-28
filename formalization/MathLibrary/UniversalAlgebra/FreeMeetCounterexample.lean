import MathLibrary.UniversalAlgebra.CongruenceCRT
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype

namespace MathLibrary.UniversalAlgebra.FreeMeetCounterexample

open FirstOrder

/-- Math Workspace anchor: h-b1d608c36a962ff1 MeetSymbol. -/
inductive MeetSymbol : ℕ → Type
  | meet : MeetSymbol 2

/-- Math Workspace anchor: h-b1d608c36a962ff1 meetLanguage. -/
def meetLanguage : Language where
  Functions := MeetSymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-b1d608c36a962ff1 ThreeFree. -/
inductive ThreeFree
  | x | y | z | xy | xz | yz | xyz
  deriving DecidableEq, Fintype

/-- Math Workspace anchor: h-b1d608c36a962ff1 TwoFree. -/
inductive TwoFree
  | u | v | uv
  deriving DecidableEq, Fintype

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeBits. -/
def threeBits : ThreeFree → Bool × Bool × Bool
  | .x => (true,false,false)
  | .y => (false,true,false)
  | .z => (false,false,true)
  | .xy => (true,true,false)
  | .xz => (true,false,true)
  | .yz => (false,true,true)
  | .xyz => (true,true,true)

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeOfBits. -/
def threeOfBits : Bool × Bool × Bool → ThreeFree
  | (true,false,false) => .x
  | (false,true,false) => .y
  | (false,false,true) => .z
  | (true,true,false) => .xy
  | (true,false,true) => .xz
  | (false,true,true) => .yz
  | (true,true,true) => .xyz
  | (false,false,false) => .x

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeUnion. -/
def threeUnion (a b : ThreeFree) : ThreeFree :=
  threeOfBits ((threeBits a).1 || (threeBits b).1,
    (threeBits a).2.1 || (threeBits b).2.1,(threeBits a).2.2 || (threeBits b).2.2)

/-- Math Workspace anchor: h-b1d608c36a962ff1 twoUnion. -/
def twoUnion : TwoFree → TwoFree → TwoFree
  | .u,.u => .u
  | .v,.v => .v
  | _,_ => .uv

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeFreeStructure. -/
instance threeFreeStructure : meetLanguage.Structure ThreeFree where
  funMap f x := match f with | .meet => threeUnion (x 0) (x 1)
  RelMap r := Empty.elim r

/-- Math Workspace anchor: h-b1d608c36a962ff1 twoFreeStructure. -/
instance twoFreeStructure : meetLanguage.Structure TwoFree where
  funMap f x := match f with | .meet => twoUnion (x 0) (x 1)
  RelMap r := Empty.elim r

/-- Math Workspace anchor: h-b1d608c36a962ff1 semilatticeMeetStructure. -/
@[reducible] def semilatticeMeetStructure (A : Type*) [SemilatticeInf A] :
    meetLanguage.Structure A where
  funMap f x := match f with | .meet => x 0 ⊓ x 1
  RelMap r := Empty.elim r

attribute [local instance] semilatticeMeetStructure languageQuotientStructure

/-- Math Workspace anchor: h-b1d608c36a962ff1 three_bits_union. -/
theorem three_bits_union (a b : ThreeFree) :
    threeBits (threeUnion a b) = ((threeBits a).1 || (threeBits b).1,
      (threeBits a).2.1 || (threeBits b).2.1,(threeBits a).2.2 || (threeBits b).2.2) := by
  cases a <;> cases b <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 three_free_card. -/
theorem three_free_card : Fintype.card ThreeFree = 7 := by decide

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeUnion_comm. -/
theorem threeUnion_comm (a b : ThreeFree) : threeUnion a b = threeUnion b a := by
  cases a <;> cases b <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeUnion_assoc. -/
theorem threeUnion_assoc (a b c : ThreeFree) :
    threeUnion (threeUnion a b) c = threeUnion a (threeUnion b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeUnion_idem. -/
theorem threeUnion_idem (a : ThreeFree) : threeUnion a a = a := by
  cases a <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeEval. -/
def threeEval {A : Type*} [SemilatticeInf A] (a b c : A) : ThreeFree → A
  | .x => a | .y => b | .z => c
  | .xy => a ⊓ b | .xz => a ⊓ c | .yz => b ⊓ c | .xyz => a ⊓ b ⊓ c

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeFreeEvaluation. -/
def threeFreeEvaluation {A : Type*} [SemilatticeInf A] (a b c : A) :
    ThreeFree →[meetLanguage] A where
  toFun := threeEval a b c
  map_fun' := by
    intro n f v
    cases f
    change threeEval a b c (threeUnion (v 0) (v 1)) =
      threeEval a b c (v 0) ⊓ threeEval a b c (v 1)
    cases v 0 <;> cases v 1 <;>
      simp [threeEval,threeUnion,threeBits,threeOfBits,inf_comm,inf_left_comm]

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeFree_evaluation_on_generators. -/
theorem threeFree_evaluation_on_generators {A : Type*} [SemilatticeInf A] (a b c : A) :
    threeFreeEvaluation a b c .x = a ∧ threeFreeEvaluation a b c .y = b ∧ threeFreeEvaluation a b c .z = c :=
  ⟨rfl,rfl,rfl⟩

/-- Math Workspace anchor: h-b1d608c36a962ff1 threeFree_evaluation_unique. -/
theorem threeFree_evaluation_unique {A : Type*} [SemilatticeInf A] (a b c : A)
    (f : ThreeFree →[meetLanguage] A) (hx : f .x=a) (hy : f .y=b) (hz : f .z=c) :
    f = threeFreeEvaluation a b c := by
  have hm (u v : ThreeFree) : f (threeUnion u v) = f u ⊓ f v :=
    f.map_fun' MeetSymbol.meet ![u,v]
  apply DFunLike.ext
  intro s
  cases s
  · exact hx
  · exact hy
  · exact hz
  · exact (hm .x .y).trans (congrArg₂ (· ⊓ ·) hx hy)
  · exact (hm .x .z).trans (congrArg₂ (· ⊓ ·) hx hz)
  · exact (hm .y .z).trans (congrArg₂ (· ⊓ ·) hy hz)
  · exact (hm .xy .z).trans (congrArg₂ (· ⊓ ·)
      ((hm .x .y).trans (congrArg₂ (· ⊓ ·) hx hy)) hz)

/-- Math Workspace anchor: h-b1d608c36a962ff1 twoUnion_comm. -/
theorem twoUnion_comm (a b : TwoFree) : twoUnion a b = twoUnion b a := by
  cases a <;> cases b <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 twoUnion_assoc. -/
theorem twoUnion_assoc (a b c : TwoFree) :
    twoUnion (twoUnion a b) c = twoUnion a (twoUnion b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 twoUnion_idem. -/
theorem twoUnion_idem (a : TwoFree) : twoUnion a a = a := by
  cases a <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 twoEval. -/
def twoEval {A : Type*} [SemilatticeInf A] (a b : A) : TwoFree → A
  | .u => a | .v => b | .uv => a ⊓ b

/-- Math Workspace anchor: h-b1d608c36a962ff1 twoFreeEvaluation. -/
def twoFreeEvaluation {A : Type*} [SemilatticeInf A] (a b : A) :
    TwoFree →[meetLanguage] A where
  toFun := twoEval a b
  map_fun' := by
    intro n f v
    cases f
    change twoEval a b (twoUnion (v 0) (v 1)) = twoEval a b (v 0) ⊓ twoEval a b (v 1)
    cases v 0 <;> cases v 1 <;> simp [twoEval,twoUnion,inf_comm]

/-- Math Workspace anchor: h-b1d608c36a962ff1 twoFree_evaluation_on_generators. -/
theorem twoFree_evaluation_on_generators {A : Type*} [SemilatticeInf A] (a b : A) :
    twoFreeEvaluation a b .u = a ∧ twoFreeEvaluation a b .v = b := ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-b1d608c36a962ff1 twoFree_evaluation_unique. -/
theorem twoFree_evaluation_unique {A : Type*} [SemilatticeInf A] (a b : A)
    (f : TwoFree →[meetLanguage] A) (hu : f .u=a) (hv : f .v=b) :
    f = twoFreeEvaluation a b := by
  have hm : f (twoUnion .u .v) = f .u ⊓ f .v := f.map_fun' MeetSymbol.meet ![.u,.v]
  apply DFunLike.ext
  intro s
  cases s
  · exact hu
  · exact hv
  · exact hm.trans (congrArg₂ (· ⊓ ·) hu hv)

/-- Math Workspace anchor: h-b1d608c36a962ff1 two_free_card. -/
theorem two_free_card : Fintype.card TwoFree = 3 := by decide

/-- Math Workspace anchor: h-b1d608c36a962ff1 three_bits_nonempty. -/
theorem three_bits_nonempty (a : ThreeFree) :
    (threeBits a).1 || (threeBits a).2.1 || (threeBits a).2.2 = true := by
  cases a <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 three_bits_inverse. -/
theorem three_bits_inverse (a : ThreeFree) : threeOfBits (threeBits a) = a := by
  cases a <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 three_bits_surject_nonempty. -/
theorem three_bits_surject_nonempty (b : Bool × Bool × Bool)
    (hb : b.1 || b.2.1 || b.2.2 = true) : threeBits (threeOfBits b) = b := by
  rcases b with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> simp at hb ⊢ <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 mergeXZ. -/
def mergeXZ : ThreeFree → TwoFree
  | .x | .z | .xz => .u
  | .y => .v
  | _ => .uv

/-- Math Workspace anchor: h-b1d608c36a962ff1 mergeXY. -/
def mergeXY : ThreeFree → TwoFree
  | .x | .y | .xy => .u
  | .z => .v
  | _ => .uv

/-- Math Workspace anchor: h-b1d608c36a962ff1 mergeYZ. -/
def mergeYZ : ThreeFree → TwoFree
  | .y | .z | .yz => .u
  | .x => .v
  | _ => .uv

/-- Math Workspace anchor: h-b1d608c36a962ff1 mergeXZHom. -/
def mergeXZHom : ThreeFree →[meetLanguage] TwoFree where
  toFun := mergeXZ
  map_fun' := by
    intro n f v
    cases f
    change mergeXZ (threeUnion (v 0) (v 1)) = twoUnion (mergeXZ (v 0)) (mergeXZ (v 1))
    cases v 0 <;> cases v 1 <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 mergeXYHom. -/
def mergeXYHom : ThreeFree →[meetLanguage] TwoFree where
  toFun := mergeXY
  map_fun' := by
    intro n f v
    cases f
    change mergeXY (threeUnion (v 0) (v 1)) = twoUnion (mergeXY (v 0)) (mergeXY (v 1))
    cases v 0 <;> cases v 1 <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 mergeYZHom. -/
def mergeYZHom : ThreeFree →[meetLanguage] TwoFree where
  toFun := mergeYZ
  map_fun' := by
    intro n f v
    cases f
    change mergeYZ (threeUnion (v 0) (v 1)) = twoUnion (mergeYZ (v 0)) (mergeYZ (v 1))
    cases v 0 <;> cases v 1 <;> rfl

/-- Math Workspace anchor: h-b1d608c36a962ff1 mergeXZ_surjective. -/
theorem mergeXZ_surjective : Function.Surjective mergeXZHom := by
  intro b
  cases b
  · exact ⟨.x,rfl⟩
  · exact ⟨.y,rfl⟩
  · exact ⟨.xy,rfl⟩

/-- Math Workspace anchor: h-b1d608c36a962ff1 mergeXY_surjective. -/
theorem mergeXY_surjective : Function.Surjective mergeXYHom := by
  intro b
  cases b
  · exact ⟨.x,rfl⟩
  · exact ⟨.z,rfl⟩
  · exact ⟨.xz,rfl⟩

/-- Math Workspace anchor: h-b1d608c36a962ff1 mergeYZ_surjective. -/
theorem mergeYZ_surjective : Function.Surjective mergeYZHom := by
  intro b
  cases b
  · exact ⟨.y,rfl⟩
  · exact ⟨.x,rfl⟩
  · exact ⟨.xy,rfl⟩

/-- Math Workspace anchor: h-b1d608c36a962ff1 renameKernelQuotientEquiv. -/
noncomputable def renameKernelQuotientEquiv (f : ThreeFree →[meetLanguage] TwoFree)
    (hf : Function.Surjective f) :
    Quotient (languageHomKernel f).val ≃[meetLanguage] TwoFree where
  toEquiv := Setoid.quotientKerEquivOfSurjective f hf
  map_fun' := by
    intro n g xs
    change f (Language.Structure.funMap (L:=meetLanguage) g (fun i => (xs i).out)) =
      Language.Structure.funMap (L:=meetLanguage) g (fun i => Setoid.kerLift f (xs i))
    have h := f.map_fun' g (fun i => (xs i).out)
    change f (Language.Structure.funMap (L:=meetLanguage) g (fun i => (xs i).out)) =
      Language.Structure.funMap (L:=meetLanguage) g (fun i => f (xs i).out) at h
    rw [h]
    congr 1
    funext i
    exact congrArg (Setoid.kerLift f) (Quotient.out_eq (xs i))
  map_rel' := fun r _ => Empty.elim r

local notation "Con" => AlgebraCongruence (interpretedFinitaryOperations meetLanguage ThreeFree)

/-- Math Workspace anchor: h-b1d608c36a962ff1 principal. -/
def principal (a b : ThreeFree) : Con :=
  ⟨principalLanguageCongruence meetLanguage a b,principal_language_congruence_compatible a b⟩

/-- Math Workspace anchor: h-b1d608c36a962ff1 principal_contains. -/
theorem principal_contains (a b : ThreeFree) : (principal a b).val.r a b :=
  principal_language_congruence_contains a b

/-- Math Workspace anchor: h-b1d608c36a962ff1 principal_least. -/
theorem principal_least {a b : ThreeFree} (C : Con) (h : C.val.r a b) : principal a b ≤ C :=
  principal_language_congruence_least C.property h

/-- Math Workspace anchor: h-b1d608c36a962ff1 congruence_union_right. -/
theorem congruence_union_right (C : Con) {a b : ThreeFree}
    (h : C.val.r a b) (c : ThreeFree) : C.val.r (threeUnion a c) (threeUnion b c) :=
  C.property.compatible 2
    (Language.Structure.funMap (L:=meetLanguage) MeetSymbol.meet) ⟨MeetSymbol.meet,rfl⟩ ![a,c] ![b,c]
    (by intro i; fin_cases i; exact h; exact C.val.refl' c)

/-- Math Workspace anchor: h-b1d608c36a962ff1 alpha. -/
def alpha : Con := principal .x .z
/-- Math Workspace anchor: h-b1d608c36a962ff1 beta. -/
def beta : Con := principal .x .y
/-- Math Workspace anchor: h-b1d608c36a962ff1 gamma. -/
def gamma : Con := principal .y .z

/-- Math Workspace anchor: h-b1d608c36a962ff1 alpha_kernel. -/
theorem alpha_kernel : alpha = languageHomKernel mergeXZHom := by
  apply le_antisymm
  · exact principal_least _ rfl
  · apply (AlgebraCongruence.le_iff _).2
    intro a b h
    change mergeXZ a = mergeXZ b at h
    have hxz : alpha.val.r .x .z := principal_contains _ _
    have hx_xz : alpha.val.r .x .xz := congruence_union_right alpha hxz .x
    have hz_xz : alpha.val.r .z .xz := alpha.val.trans' (alpha.val.symm' hxz) hx_xz
    have hxy_yz : alpha.val.r .xy .yz := congruence_union_right alpha hxz .y
    have hxy_xyz : alpha.val.r .xy .xyz := congruence_union_right alpha hx_xz .y
    have hyz_xyz : alpha.val.r .yz .xyz := alpha.val.trans' (alpha.val.symm' hxy_yz) hxy_xyz
    cases a <;> cases b <;> simp [mergeXZ] at h <;>
      first | exact alpha.val.refl' _ | exact hxz | exact hx_xz | exact hz_xz | exact hxy_yz |
        exact hxy_xyz | exact hyz_xyz | exact alpha.val.symm' hxz | exact alpha.val.symm' hx_xz |
        exact alpha.val.symm' hz_xz | exact alpha.val.symm' hxy_yz | exact alpha.val.symm' hxy_xyz |
        exact alpha.val.symm' hyz_xyz

/-- Math Workspace anchor: h-b1d608c36a962ff1 beta_kernel. -/
theorem beta_kernel : beta = languageHomKernel mergeXYHom := by
  apply le_antisymm
  · exact principal_least _ rfl
  · apply (AlgebraCongruence.le_iff _).2
    intro a b h
    change mergeXY a = mergeXY b at h
    have hxy : beta.val.r .x .y := principal_contains _ _
    have hx_xy : beta.val.r .x .xy := congruence_union_right beta hxy .x
    have hy_xy : beta.val.r .y .xy := beta.val.trans' (beta.val.symm' hxy) hx_xy
    have hxz_yz : beta.val.r .xz .yz := congruence_union_right beta hxy .z
    have hxz_xyz : beta.val.r .xz .xyz := congruence_union_right beta hx_xy .z
    have hyz_xyz : beta.val.r .yz .xyz := beta.val.trans' (beta.val.symm' hxz_yz) hxz_xyz
    cases a <;> cases b <;> simp [mergeXY] at h <;>
      first | exact beta.val.refl' _ | exact hxy | exact hx_xy | exact hy_xy | exact hxz_yz |
        exact hxz_xyz | exact hyz_xyz | exact beta.val.symm' hxy | exact beta.val.symm' hx_xy |
        exact beta.val.symm' hy_xy | exact beta.val.symm' hxz_yz | exact beta.val.symm' hxz_xyz |
        exact beta.val.symm' hyz_xyz

/-- Math Workspace anchor: h-b1d608c36a962ff1 gamma_kernel. -/
theorem gamma_kernel : gamma = languageHomKernel mergeYZHom := by
  apply le_antisymm
  · exact principal_least _ rfl
  · apply (AlgebraCongruence.le_iff _).2
    intro a b h
    change mergeYZ a = mergeYZ b at h
    have hyz : gamma.val.r .y .z := principal_contains _ _
    have hy_yz : gamma.val.r .y .yz := congruence_union_right gamma hyz .y
    have hz_yz : gamma.val.r .z .yz := gamma.val.trans' (gamma.val.symm' hyz) hy_yz
    have hxy_xz : gamma.val.r .xy .xz := congruence_union_right gamma hyz .x
    have hxy_xyz : gamma.val.r .xy .xyz := congruence_union_right gamma hy_yz .x
    have hxz_xyz : gamma.val.r .xz .xyz := gamma.val.trans' (gamma.val.symm' hxy_xz) hxy_xyz
    cases a <;> cases b <;> simp [mergeYZ] at h <;>
      first | exact gamma.val.refl' _ | exact hyz | exact hy_yz | exact hz_yz | exact hxy_xz |
        exact hxy_xyz | exact hxz_xyz | exact gamma.val.symm' hyz | exact gamma.val.symm' hy_yz |
        exact gamma.val.symm' hz_yz | exact gamma.val.symm' hxy_xz | exact gamma.val.symm' hxy_xyz |
        exact gamma.val.symm' hxz_xyz

/-- Math Workspace anchor: h-b1d608c36a962ff1 alphaQuotientEquiv. -/
noncomputable def alphaQuotientEquiv : Quotient alpha.val ≃[meetLanguage] TwoFree := by
  rw [alpha_kernel]
  exact renameKernelQuotientEquiv mergeXZHom mergeXZ_surjective

/-- Math Workspace anchor: h-b1d608c36a962ff1 betaQuotientEquiv. -/
noncomputable def betaQuotientEquiv : Quotient beta.val ≃[meetLanguage] TwoFree := by
  rw [beta_kernel]
  exact renameKernelQuotientEquiv mergeXYHom mergeXY_surjective

/-- Math Workspace anchor: h-b1d608c36a962ff1 gammaQuotientEquiv. -/
noncomputable def gammaQuotientEquiv : Quotient gamma.val ≃[meetLanguage] TwoFree := by
  rw [gamma_kernel]
  exact renameKernelQuotientEquiv mergeYZHom mergeYZ_surjective

/-- Math Workspace anchor: h-b1d608c36a962ff1 alpha_x_class. -/
theorem alpha_x_class (a : ThreeFree) :
    alpha.val.r .x a ↔ a=.x ∨ a=.z ∨ a=.xz := by
  rw [alpha_kernel]
  change mergeXZ .x = mergeXZ a ↔ _
  cases a <;> decide

/-- Math Workspace anchor: h-b1d608c36a962ff1 beta_injective_on_alpha_x_class. -/
theorem beta_injective_on_alpha_x_class {a b : ThreeFree}
    (ha : alpha.val.r .x a) (hb : alpha.val.r .x b) (h : beta.val.r a b) : a=b := by
  rw [alpha_x_class] at ha hb
  rw [beta_kernel] at h
  change mergeXY a = mergeXY b at h
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> simp [mergeXY] at h ⊢

/-- Math Workspace anchor: h-b1d608c36a962ff1 gamma_injective_on_alpha_x_class. -/
theorem gamma_injective_on_alpha_x_class {a b : ThreeFree}
    (ha : alpha.val.r .x a) (hb : alpha.val.r .x b) (h : gamma.val.r a b) : a=b := by
  rw [alpha_x_class] at ha hb
  rw [gamma_kernel] at h
  change mergeYZ a = mergeYZ b at h
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> simp [mergeYZ] at h ⊢

/-- Math Workspace anchor: h-b1d608c36a962ff1 free_meet_left_relation. -/
theorem free_meet_left_relation :
    (alpha ⊓ (beta ⊔ gamma)).val.r .x .z := by
  rw [congruence_inf_val]
  refine ⟨principal_contains _ _,?_⟩
  exact (beta ⊔ gamma).val.trans'
    ((AlgebraCongruence.le_iff _).1 le_sup_left _ _ (principal_contains _ _))
    ((AlgebraCongruence.le_iff _).1 le_sup_right _ _ (principal_contains _ _))

/-- Math Workspace anchor: h-b1d608c36a962ff1 free_meet_right_not_relation. -/
theorem free_meet_right_not_relation :
    ¬ ((alpha ⊓ beta) ⊔ (alpha ⊓ gamma)).val.r .x .z := by
  intro h
  rw [congruence_sup_val,congruence_inf_val,congruence_inf_val] at h
  rw [Setoid.sup_eq_eqvGen] at h
  change Relation.EqvGen (fun a b => (alpha.val.r a b ∧ beta.val.r a b) ∨
    (alpha.val.r a b ∧ gamma.val.r a b)) .x .z at h
  have hstrong : ∀ a b : ThreeFree, Relation.EqvGen (fun a b =>
      (alpha.val.r a b ∧ beta.val.r a b) ∨ (alpha.val.r a b ∧ gamma.val.r a b)) a b →
      (alpha.val.r .x a → a=b) ∧ (alpha.val.r .x b → a=b) := by
    intro a b hp
    induction hp with
    | rel a b hab =>
      rcases hab with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact ⟨fun ha => beta_injective_on_alpha_x_class ha (alpha.val.trans' ha h1) h2,
          fun hb => beta_injective_on_alpha_x_class (alpha.val.trans' hb (alpha.val.symm' h1)) hb h2⟩
      · exact ⟨fun ha => gamma_injective_on_alpha_x_class ha (alpha.val.trans' ha h1) h2,
          fun hb => gamma_injective_on_alpha_x_class (alpha.val.trans' hb (alpha.val.symm' h1)) hb h2⟩
    | refl a => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | symm a b hab ih =>
      exact ⟨fun hb => (ih.2 hb).symm,fun ha => (ih.1 ha).symm⟩
    | trans a b c hab hbc ih1 ih2 =>
      constructor
      · intro ha
        have he := ih1.1 ha
        subst b
        exact ih2.1 ha
      · intro hc
        have he := ih2.2 hc
        subst b
        exact ih1.2 hc
  have he := (hstrong _ _ h).1 (alpha.val.refl' _)
  cases he

/-- Math Workspace anchor: h-b1d608c36a962ff1 free_meet_congruence_lattice_not_distributive. -/
theorem free_meet_congruence_lattice_not_distributive :
    ¬ CongruenceDistributive meetLanguage ThreeFree := by
  intro h
  letI := congruenceDistribLattice h
  have hh : alpha ⊓ (beta ⊔ gamma) = (alpha ⊓ beta) ⊔ (alpha ⊓ gamma) := inf_sup_left _ _ _
  exact free_meet_right_not_relation (hh ▸ free_meet_left_relation)

end MathLibrary.UniversalAlgebra.FreeMeetCounterexample
