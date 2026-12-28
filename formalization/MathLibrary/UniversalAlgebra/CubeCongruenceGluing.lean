import MathLibrary.UniversalAlgebra.CongruenceCRT
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace MathLibrary.UniversalAlgebra.CubeCongruenceGluing

open FirstOrder
universe u v w
variable (K : Type u) [Field K]

/-- Math Workspace anchor: h-473e8ec63f643f77 FieldModuleSymbol. -/
inductive FieldModuleSymbol (K : Type u) : ℕ → Type u
  | zero : FieldModuleSymbol K 0
  | add : FieldModuleSymbol K 2
  | neg : FieldModuleSymbol K 1
  | smul : K → FieldModuleSymbol K 1

/-- Math Workspace anchor: h-473e8ec63f643f77 fieldModuleLanguage. -/
def fieldModuleLanguage (K : Type u) : Language.{u,0} where
  Functions := FieldModuleSymbol K
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-473e8ec63f643f77 fieldModuleStructure. -/
@[reducible] def fieldModuleStructure (M : Type v) [AddCommGroup M] [Module K M] :
    (fieldModuleLanguage K).Structure M where
  funMap f := match f with
    | .zero => fun _ => 0
    | .add => fun x => x 0 + x 1
    | .neg => fun x => -x 0
    | .smul r => fun x => r • x 0
  RelMap r := Empty.elim r

attribute [local instance] fieldModuleStructure languageQuotientStructure

omit [Field K] in
/-- Math Workspace anchor: h-473e8ec63f643f77 module_language_algebraic. -/
theorem module_language_algebraic : (fieldModuleLanguage K).IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Math Workspace anchor: h-473e8ec63f643f77 linearFieldHom. -/
def linearFieldHom {M : Type v} {N : Type w} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) : M →[fieldModuleLanguage K] N where
  toFun := f
  map_fun' := by
    intro n g x
    cases g with
    | zero => exact f.map_zero
    | add => exact f.map_add _ _
    | neg => exact f.map_neg _
    | smul r => exact f.map_smul r _
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-473e8ec63f643f77 Cube. -/
abbrev Cube := K × K × K
/-- Math Workspace anchor: h-473e8ec63f643f77 Pair. -/
abbrev Pair := K × K

/-- Math Workspace anchor: h-473e8ec63f643f77 xCoord. -/
def xCoord : Cube K →ₗ[K] K := LinearMap.fst K K (K × K)
/-- Math Workspace anchor: h-473e8ec63f643f77 yCoord. -/
def yCoord : Cube K →ₗ[K] K := (LinearMap.fst K K K).comp (LinearMap.snd K K (K × K))
/-- Math Workspace anchor: h-473e8ec63f643f77 zCoord. -/
def zCoord : Cube K →ₗ[K] K := (LinearMap.snd K K K).comp (LinearMap.snd K K (K × K))

/-- Math Workspace anchor: h-473e8ec63f643f77 dropX. -/
def dropX : Cube K →ₗ[K] Pair K := (yCoord K).prod (zCoord K)
/-- Math Workspace anchor: h-473e8ec63f643f77 dropY. -/
def dropY : Cube K →ₗ[K] Pair K := (xCoord K).prod (zCoord K)
/-- Math Workspace anchor: h-473e8ec63f643f77 dropZ. -/
def dropZ : Cube K →ₗ[K] Pair K := (xCoord K).prod (yCoord K)
/-- Math Workspace anchor: h-473e8ec63f643f77 diagonalReadout. -/
def diagonalReadout : Cube K →ₗ[K] Pair K := (xCoord K - yCoord K).prod (zCoord K)

local notation "Con" => AlgebraCongruence (interpretedFinitaryOperations (fieldModuleLanguage K) (Cube K))

/-- Math Workspace anchor: h-473e8ec63f643f77 omitX. -/
def omitX : Con := languageHomKernel (linearFieldHom K (dropX K))
/-- Math Workspace anchor: h-473e8ec63f643f77 omitY. -/
def omitY : Con := languageHomKernel (linearFieldHom K (dropY K))
/-- Math Workspace anchor: h-473e8ec63f643f77 omitZ. -/
def omitZ : Con := languageHomKernel (linearFieldHom K (dropZ K))
/-- Math Workspace anchor: h-473e8ec63f643f77 keepX. -/
def keepX : Con := languageHomKernel (linearFieldHom K (xCoord K))
/-- Math Workspace anchor: h-473e8ec63f643f77 keepY. -/
def keepY : Con := languageHomKernel (linearFieldHom K (yCoord K))
/-- Math Workspace anchor: h-473e8ec63f643f77 keepZ. -/
def keepZ : Con := languageHomKernel (linearFieldHom K (zCoord K))
/-- Math Workspace anchor: h-473e8ec63f643f77 diagLine. -/
def diagLine : Con := languageHomKernel (linearFieldHom K (diagonalReadout K))

/-- Math Workspace anchor: h-473e8ec63f643f77 omitX_rel. -/
theorem omitX_rel (x y : Cube K) : (omitX K).val.r x y ↔ x.2 = y.2 := Iff.rfl
/-- Math Workspace anchor: h-473e8ec63f643f77 omitY_rel. -/
theorem omitY_rel (x y : Cube K) : (omitY K).val.r x y ↔ x.1 = y.1 ∧ x.2.2 = y.2.2 :=
  ⟨fun h => Prod.mk.inj h, fun h => Prod.ext h.1 h.2⟩
/-- Math Workspace anchor: h-473e8ec63f643f77 omitZ_rel. -/
theorem omitZ_rel (x y : Cube K) : (omitZ K).val.r x y ↔ x.1 = y.1 ∧ x.2.1 = y.2.1 :=
  ⟨fun h => Prod.mk.inj h, fun h => Prod.ext h.1 h.2⟩
/-- Math Workspace anchor: h-473e8ec63f643f77 keepX_rel. -/
theorem keepX_rel (x y : Cube K) : (keepX K).val.r x y ↔ x.1 = y.1 := Iff.rfl
/-- Math Workspace anchor: h-473e8ec63f643f77 keepY_rel. -/
theorem keepY_rel (x y : Cube K) : (keepY K).val.r x y ↔ x.2.1 = y.2.1 := Iff.rfl
/-- Math Workspace anchor: h-473e8ec63f643f77 keepZ_rel. -/
theorem keepZ_rel (x y : Cube K) : (keepZ K).val.r x y ↔ x.2.2 = y.2.2 := Iff.rfl
/-- Math Workspace anchor: h-473e8ec63f643f77 diag_rel. -/
theorem diag_rel (x y : Cube K) : (diagLine K).val.r x y ↔
    x.1-x.2.1 = y.1-y.2.1 ∧ x.2.2 = y.2.2 := ⟨fun h => Prod.mk.inj h, fun h => Prod.ext h.1 h.2⟩

/-- Math Workspace anchor: h-473e8ec63f643f77 omission_join_XY. -/
theorem omission_join_XY : omitX K ⊔ omitY K = keepZ K := by
  apply le_antisymm
  · apply sup_le
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h => (keepZ_rel K x y).2 (congrArg Prod.snd ((omitX_rel K x y).1 h)))
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h => (keepZ_rel K x y).2 ((omitY_rel K x y).1 h).2)
  · apply (AlgebraCongruence.le_iff _).2
    intro x y h
    let r : Cube K := (y.1,x.2)
    exact (omitX K ⊔ omitY K).val.trans'
      ((AlgebraCongruence.le_iff _).1 le_sup_left x r ((omitX_rel K x r).2 rfl))
      ((AlgebraCongruence.le_iff _).1 le_sup_right r y ((omitY_rel K r y).2 ⟨rfl,(keepZ_rel K x y).1 h⟩))

/-- Math Workspace anchor: h-473e8ec63f643f77 omission_join_XZ. -/
theorem omission_join_XZ : omitX K ⊔ omitZ K = keepY K := by
  apply le_antisymm
  · apply sup_le
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h =>
        (keepY_rel K x y).2 (congrArg Prod.fst ((omitX_rel K x y).1 h)))
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h => (keepY_rel K x y).2 ((omitZ_rel K x y).1 h).2)
  · apply (AlgebraCongruence.le_iff _).2
    intro x y h
    let r : Cube K := (y.1,x.2)
    exact (omitX K ⊔ omitZ K).val.trans'
      ((AlgebraCongruence.le_iff _).1 le_sup_left x r ((omitX_rel K x r).2 rfl))
      ((AlgebraCongruence.le_iff _).1 le_sup_right r y ((omitZ_rel K r y).2 ⟨rfl,(keepY_rel K x y).1 h⟩))

/-- Math Workspace anchor: h-473e8ec63f643f77 omission_join_YZ. -/
theorem omission_join_YZ : omitY K ⊔ omitZ K = keepX K := by
  apply le_antisymm
  · apply sup_le
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h => (keepX_rel K x y).2 ((omitY_rel K x y).1 h).1)
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h => (keepX_rel K x y).2 ((omitZ_rel K x y).1 h).1)
  · apply (AlgebraCongruence.le_iff _).2
    intro x y h
    let r : Cube K := (x.1,y.2.1,x.2.2)
    exact (omitY K ⊔ omitZ K).val.trans'
      ((AlgebraCongruence.le_iff _).1 le_sup_left x r ((omitY_rel K x r).2 ⟨rfl,rfl⟩))
      ((AlgebraCongruence.le_iff _).1 le_sup_right r y ((omitZ_rel K r y).2 ⟨(keepX_rel K x y).1 h,rfl⟩))

/-- Math Workspace anchor: h-473e8ec63f643f77 quotient_pair_of_omissions. -/
theorem quotient_pair_of_omissions (a b c : Pair K) :
    (∃! x : Cube K, dropX K x = a ∧ dropY K x = b ∧ dropZ K x = c) ↔
      a.2 = b.2 ∧ a.1 = c.2 ∧ b.1 = c.1 := by
  constructor
  · rintro ⟨x,⟨ha,hb,hc⟩,_⟩
    have ha' : (x.2.1,x.2.2) = a := ha
    have hb' : (x.1,x.2.2) = b := hb
    have hc' : (x.1,x.2.1) = c := hc
    rw [← ha',← hb',← hc']
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hz,hy,hx⟩
    refine ⟨(b.1,a.1,a.2),⟨rfl,?_,?_⟩,?_⟩
    · exact Prod.ext rfl hz
    · exact Prod.ext hx hy
    · intro x hx'
      have ha : (x.2.1,x.2.2) = a := hx'.1
      have hb : (x.1,x.2.2) = b := hx'.2.1
      apply Prod.ext
      · exact congrArg (fun p : Pair K => p.1) hb
      · exact ha

/-- Math Workspace anchor: h-473e8ec63f643f77 omitXY_meet. -/
theorem omitXY_meet : omitX K ⊓ omitY K = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro x y h
  rw [congruence_inf_val] at h
  exact (AlgebraCongruence.bot_rel_iff _ x y).2
    (Prod.ext ((omitY_rel K x y).1 h.2).1 ((omitX_rel K x y).1 h.1))

/-- Math Workspace anchor: h-473e8ec63f643f77 diag_join_X. -/
theorem diag_join_X : diagLine K ⊔ omitX K = keepZ K := by
  apply le_antisymm
  · apply sup_le
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h => (keepZ_rel K x y).2 ((diag_rel K x y).1 h).2)
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h => (keepZ_rel K x y).2 (congrArg Prod.snd ((omitX_rel K x y).1 h)))
  · apply (AlgebraCongruence.le_iff _).2
    intro x y h
    let r : Cube K := (x.1-x.2.1+y.2.1,y.2)
    exact (diagLine K ⊔ omitX K).val.trans'
      ((AlgebraCongruence.le_iff _).1 le_sup_left x r ((diag_rel K x r).2 ⟨by dsimp [r]; ring,(keepZ_rel K x y).1 h⟩))
      ((AlgebraCongruence.le_iff _).1 le_sup_right r y ((omitX_rel K r y).2 rfl))

/-- Math Workspace anchor: h-473e8ec63f643f77 diag_join_Y. -/
theorem diag_join_Y : diagLine K ⊔ omitY K = keepZ K := by
  apply le_antisymm
  · apply sup_le
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h => (keepZ_rel K x y).2 ((diag_rel K x y).1 h).2)
    · exact (AlgebraCongruence.le_iff _).2 (fun x y h => (keepZ_rel K x y).2 ((omitY_rel K x y).1 h).2)
  · apply (AlgebraCongruence.le_iff _).2
    intro x y h
    let r : Cube K := (y.1,y.1-x.1+x.2.1,y.2.2)
    exact (diagLine K ⊔ omitY K).val.trans'
      ((AlgebraCongruence.le_iff _).1 le_sup_left x r ((diag_rel K x r).2 ⟨by dsimp [r]; ring,(keepZ_rel K x y).1 h⟩))
      ((AlgebraCongruence.le_iff _).1 le_sup_right r y ((omitY_rel K r y).2 ⟨rfl,rfl⟩))

/-- Math Workspace anchor: h-473e8ec63f643f77 diagLine_ne_keepZ. -/
theorem diagLine_ne_keepZ : diagLine K ≠ keepZ K := by
  intro h
  have hr : (keepZ K).val.r (0,0,0) (1,0,0) := (keepZ_rel K _ _).2 rfl
  rw [← h] at hr
  have he := ((diag_rel K _ _).1 hr).1
  change (0:K)-0 = 1-0 at he
  simp at he

/-- Math Workspace anchor: h-473e8ec63f643f77 cube_congruence_not_distributive. -/
theorem cube_congruence_not_distributive :
    ¬ CongruenceDistributive (fieldModuleLanguage K) (Cube K) := by
  intro h
  have hh := h (diagLine K) (omitX K) (omitY K)
  rw [diag_join_X,diag_join_Y,omitXY_meet,sup_bot_eq,inf_idem] at hh
  have hle : diagLine K ≤ keepZ K :=
    (AlgebraCongruence.le_iff _).2 (fun x y hxy => (keepZ_rel K x y).2 ((diag_rel K x y).1 hxy).2)
  exact diagLine_ne_keepZ K (le_antisymm hle hh)

/-- Math Workspace anchor: h-473e8ec63f643f77 linearKernelQuotientEquiv. -/
noncomputable def linearKernelQuotientEquiv {M : Type v} [AddCommGroup M] [Module K M]
    (f : Cube K →ₗ[K] M) (hf : Function.Surjective f) :
    Quotient (languageHomKernel (linearFieldHom K f)).val ≃[fieldModuleLanguage K] M where
  toEquiv := Setoid.quotientKerEquivOfSurjective f hf
  map_fun' := by
    intro n g xs
    change f (Language.Structure.funMap (L:=fieldModuleLanguage K) g (fun i => (xs i).out)) =
      Language.Structure.funMap (L:=fieldModuleLanguage K) g (fun i => Setoid.kerLift f (xs i))
    have h := (linearFieldHom K f).map_fun' g (fun i => (xs i).out)
    change f (Language.Structure.funMap (L:=fieldModuleLanguage K) g (fun i => (xs i).out)) =
      Language.Structure.funMap (L:=fieldModuleLanguage K) g (fun i => f (xs i).out) at h
    rw [h]
    congr 1
    funext i
    exact congrArg (Setoid.kerLift f) (Quotient.out_eq (xs i))
  map_rel' := fun r _ => Empty.elim r

/-- Math Workspace anchor: h-473e8ec63f643f77 omitXQuotient. -/
noncomputable def omitXQuotient : Quotient (omitX K).val ≃[fieldModuleLanguage K] Pair K :=
  linearKernelQuotientEquiv K (dropX K) (fun a => ⟨(0,a),rfl⟩)

/-- Math Workspace anchor: h-473e8ec63f643f77 omitYQuotient. -/
noncomputable def omitYQuotient : Quotient (omitY K).val ≃[fieldModuleLanguage K] Pair K :=
  linearKernelQuotientEquiv K (dropY K) (fun a => ⟨(a.1,0,a.2),rfl⟩)

/-- Math Workspace anchor: h-473e8ec63f643f77 omitZQuotient. -/
noncomputable def omitZQuotient : Quotient (omitZ K).val ≃[fieldModuleLanguage K] Pair K :=
  linearKernelQuotientEquiv K (dropZ K) (fun a => ⟨(a.1,a.2,0),rfl⟩)

/-- Math Workspace anchor: h-473e8ec63f643f77 keepXQuotient. -/
noncomputable def keepXQuotient : Quotient (keepX K).val ≃[fieldModuleLanguage K] K :=
  linearKernelQuotientEquiv K (xCoord K) (fun a => ⟨(a,0,0),rfl⟩)

/-- Math Workspace anchor: h-473e8ec63f643f77 keepYQuotient. -/
noncomputable def keepYQuotient : Quotient (keepY K).val ≃[fieldModuleLanguage K] K :=
  linearKernelQuotientEquiv K (yCoord K) (fun a => ⟨(0,a,0),rfl⟩)

/-- Math Workspace anchor: h-473e8ec63f643f77 keepZQuotient. -/
noncomputable def keepZQuotient : Quotient (keepZ K).val ≃[fieldModuleLanguage K] K :=
  linearKernelQuotientEquiv K (zCoord K) (fun a => ⟨(0,0,a),rfl⟩)

/-- Math Workspace anchor: h-473e8ec63f643f77 quotient_omitX_on_mk. -/
theorem quotient_omitX_on_mk (a : Cube K) :
    omitXQuotient K (Quotient.mk _ a) = dropX K a := rfl
/-- Math Workspace anchor: h-473e8ec63f643f77 quotient_omitY_on_mk. -/
theorem quotient_omitY_on_mk (a : Cube K) :
    omitYQuotient K (Quotient.mk _ a) = dropY K a := rfl
/-- Math Workspace anchor: h-473e8ec63f643f77 quotient_omitZ_on_mk. -/
theorem quotient_omitZ_on_mk (a : Cube K) :
    omitZQuotient K (Quotient.mk _ a) = dropZ K a := rfl
/-- Math Workspace anchor: h-473e8ec63f643f77 quotient_keepX_on_mk. -/
theorem quotient_keepX_on_mk (a : Cube K) :
    keepXQuotient K (Quotient.mk _ a) = xCoord K a := rfl
/-- Math Workspace anchor: h-473e8ec63f643f77 quotient_keepY_on_mk. -/
theorem quotient_keepY_on_mk (a : Cube K) :
    keepYQuotient K (Quotient.mk _ a) = yCoord K a := rfl
/-- Math Workspace anchor: h-473e8ec63f643f77 quotient_keepZ_on_mk. -/
theorem quotient_keepZ_on_mk (a : Cube K) :
    keepZQuotient K (Quotient.mk _ a) = zCoord K a := rfl

/-- Math Workspace anchor: h-473e8ec63f643f77 cubeCongruence. -/
def cubeCongruence : Fin 3 → Con := ![omitX K,omitY K,omitZ K]

/-- Math Workspace anchor: h-473e8ec63f643f77 representatives. -/
def representatives (a b c : Pair K) : Fin 3 → Cube K :=
  ![(0,a.1,a.2),(b.1,0,b.2),(c.1,c.2,0)]

/-- Math Workspace anchor: h-473e8ec63f643f77 cube_pairwise_compatibility_iff. -/
theorem cube_pairwise_compatibility_iff (a b c : Pair K) :
    RepresentativeCompatibility (cubeCongruence K) (representatives K a b c) ↔
      a.2 = b.2 ∧ a.1 = c.2 ∧ b.1 = c.1 := by
  constructor
  · intro h
    have hz := h 0 1
    have hy := h 0 2
    have hx := h 1 2
    change (omitX K ⊔ omitY K).val.r (0,a.1,a.2) (b.1,0,b.2) at hz
    change (omitX K ⊔ omitZ K).val.r (0,a.1,a.2) (c.1,c.2,0) at hy
    change (omitY K ⊔ omitZ K).val.r (b.1,0,b.2) (c.1,c.2,0) at hx
    rw [omission_join_XY] at hz
    rw [omission_join_XZ] at hy
    rw [omission_join_YZ] at hx
    exact ⟨hz,hy,hx⟩
  · rintro ⟨hz,hy,hx⟩ i j
    fin_cases i <;> fin_cases j
    · exact (omitX K ⊔ omitX K).val.refl' _
    · change (omitX K ⊔ omitY K).val.r (0,a.1,a.2) (b.1,0,b.2)
      rw [omission_join_XY]
      exact hz
    · change (omitX K ⊔ omitZ K).val.r (0,a.1,a.2) (c.1,c.2,0)
      rw [omission_join_XZ]
      exact hy
    · change (omitY K ⊔ omitX K).val.r (b.1,0,b.2) (0,a.1,a.2)
      rw [sup_comm,omission_join_XY]
      exact hz.symm
    · exact (omitY K ⊔ omitY K).val.refl' _
    · change (omitY K ⊔ omitZ K).val.r (b.1,0,b.2) (c.1,c.2,0)
      rw [omission_join_YZ]
      exact hx
    · change (omitZ K ⊔ omitX K).val.r (c.1,c.2,0) (0,a.1,a.2)
      rw [sup_comm,omission_join_XZ]
      exact hy.symm
    · change (omitZ K ⊔ omitY K).val.r (c.1,c.2,0) (b.1,0,b.2)
      rw [sup_comm,omission_join_YZ]
      exact hx.symm
    · exact (omitZ K ⊔ omitZ K).val.refl' _

/-- Math Workspace anchor: h-473e8ec63f643f77 representative_gluing_iff_readouts. -/
theorem representative_gluing_iff_readouts (a b c : Pair K) (x : Cube K) :
    (∀ i, (cubeCongruence K i).val.r x (representatives K a b c i)) ↔
      dropX K x = a ∧ dropY K x = b ∧ dropZ K x = c := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨ha,hb,hc⟩ i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

/-- Math Workspace anchor: h-473e8ec63f643f77 actual_cube_quotient_gluing_iff. -/
theorem actual_cube_quotient_gluing_iff (a b c : Pair K) :
    (∃! x : Cube K, ∀ i,
       Quotient.mk (cubeCongruence K i).val x =
         Quotient.mk (cubeCongruence K i).val (representatives K a b c i)) ↔
      RepresentativeCompatibility (cubeCongruence K) (representatives K a b c) := by
  have h (x : Cube K) :
      (∀ i, Quotient.mk (cubeCongruence K i).val x =
        Quotient.mk (cubeCongruence K i).val (representatives K a b c i)) ↔
      dropX K x = a ∧ dropY K x = b ∧ dropZ K x = c := by
    rw [← representative_gluing_iff_readouts]
    exact ⟨fun hr i => Quotient.exact (hr i),fun hr i => Quotient.sound (hr i)⟩
  simp_rw [h,cube_pairwise_compatibility_iff]
  exact quotient_pair_of_omissions K a b c

/-- Math Workspace anchor: h-473e8ec63f643f77 commonQuotientXY. -/
noncomputable def commonQuotientXY :
    Quotient (omitX K ⊔ omitY K).val ≃[fieldModuleLanguage K] K := by
  rw [omission_join_XY]
  exact keepZQuotient K

/-- Math Workspace anchor: h-473e8ec63f643f77 commonQuotientXZ. -/
noncomputable def commonQuotientXZ :
    Quotient (omitX K ⊔ omitZ K).val ≃[fieldModuleLanguage K] K := by
  rw [omission_join_XZ]
  exact keepYQuotient K

/-- Math Workspace anchor: h-473e8ec63f643f77 commonQuotientYZ. -/
noncomputable def commonQuotientYZ :
    Quotient (omitY K ⊔ omitZ K).val ≃[fieldModuleLanguage K] K := by
  rw [omission_join_YZ]
  exact keepXQuotient K

/-- Math Workspace anchor: h-473e8ec63f643f77 diag_meet_X. -/
theorem diag_meet_X : diagLine K ⊓ omitX K = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro x y h
  rw [congruence_inf_val] at h
  have hxy := (omitX_rel K x y).1 h.2
  have hd := ((diag_rel K x y).1 h.1).1
  rw [hxy] at hd
  exact (AlgebraCongruence.bot_rel_iff _ x y).2
    (Prod.ext (sub_left_inj.mp hd) hxy)

/-- Math Workspace anchor: h-473e8ec63f643f77 diag_meet_Y. -/
theorem diag_meet_Y : diagLine K ⊓ omitY K = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AlgebraCongruence.le_iff _).2
  intro x y h
  rw [congruence_inf_val] at h
  have hxy := (omitY_rel K x y).1 h.2
  have hd := ((diag_rel K x y).1 h.1).1
  rw [hxy.1] at hd
  exact (AlgebraCongruence.bot_rel_iff _ x y).2
    (Prod.ext hxy.1 (Prod.ext (sub_right_injective hd) hxy.2))

/-- Math Workspace anchor: h-473e8ec63f643f77 actual_cube_quotients_match. -/
theorem actual_cube_quotients_match
    (qx : Quotient (omitX K).val) (qy : Quotient (omitY K).val) (qz : Quotient (omitZ K).val) :
    (∃! x : Cube K, Quotient.mk _ x = qx ∧ Quotient.mk _ x = qy ∧ Quotient.mk _ x = qz) ↔
      (omitXQuotient K qx).2 = (omitYQuotient K qy).2 ∧
      (omitXQuotient K qx).1 = (omitZQuotient K qz).2 ∧
      (omitYQuotient K qy).1 = (omitZQuotient K qz).1 := by
  have hx (x : Cube K) : Quotient.mk _ x = qx ↔ dropX K x = omitXQuotient K qx := by
    rw [← quotient_omitX_on_mk]
    exact (omitXQuotient K).injective.eq_iff.symm
  have hy (x : Cube K) : Quotient.mk _ x = qy ↔ dropY K x = omitYQuotient K qy := by
    rw [← quotient_omitY_on_mk]
    exact (omitYQuotient K).injective.eq_iff.symm
  have hz (x : Cube K) : Quotient.mk _ x = qz ↔ dropZ K x = omitZQuotient K qz := by
    rw [← quotient_omitZ_on_mk]
    exact (omitZQuotient K).injective.eq_iff.symm
  simp_rw [hx,hy,hz]
  exact quotient_pair_of_omissions K _ _ _

/-- Math Workspace anchor: h-473e8ec63f643f77 omitX_axis_difference. -/
theorem omitX_axis_difference (x y : Cube K) :
    (omitX K).val.r x y ↔ ∃ d : K, x-y = (d,0,0) := by
  constructor
  · intro h
    have hx := (omitX_rel K x y).1 h
    refine ⟨x.1-y.1,?_⟩
    change (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2) = _
    rw [hx]
    simp
  · rintro ⟨d,h⟩
    have hz : x.2.2-y.2.2=0 := congrArg (fun p : Cube K => p.2.2) h
    have hy : x.2.1-y.2.1=0 := congrArg (fun p : Cube K => p.2.1) h
    exact (omitX_rel K x y).2 (Prod.ext (sub_eq_zero.mp hy) (sub_eq_zero.mp hz))

/-- Math Workspace anchor: h-473e8ec63f643f77 omitY_axis_difference. -/
theorem omitY_axis_difference (x y : Cube K) :
    (omitY K).val.r x y ↔ ∃ d : K, x-y = (0,d,0) := by
  constructor
  · intro h
    have hx := (omitY_rel K x y).1 h
    refine ⟨x.2.1-y.2.1,?_⟩
    change (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2) = _
    rw [hx.1,hx.2]
    simp
  · rintro ⟨d,h⟩
    have hx : x.1-y.1=0 := congrArg (fun p : Cube K => p.1) h
    have hz : x.2.2-y.2.2=0 := congrArg (fun p : Cube K => p.2.2) h
    exact (omitY_rel K x y).2 ⟨sub_eq_zero.mp hx,sub_eq_zero.mp hz⟩

/-- Math Workspace anchor: h-473e8ec63f643f77 omitZ_axis_difference. -/
theorem omitZ_axis_difference (x y : Cube K) :
    (omitZ K).val.r x y ↔ ∃ d : K, x-y = (0,0,d) := by
  constructor
  · intro h
    have hx := (omitZ_rel K x y).1 h
    refine ⟨x.2.2-y.2.2,?_⟩
    change (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2) = _
    rw [hx.1,hx.2]
    simp
  · rintro ⟨d,h⟩
    have hx : x.1-y.1=0 := congrArg (fun p : Cube K => p.1) h
    have hy : x.2.1-y.2.1=0 := congrArg (fun p : Cube K => p.2.1) h
    exact (omitZ_rel K x y).2 ⟨sub_eq_zero.mp hx,sub_eq_zero.mp hy⟩

/-- Math Workspace anchor: h-473e8ec63f643f77 diagonal_axis_difference. -/
theorem diagonal_axis_difference (x y : Cube K) :
    (diagLine K).val.r x y ↔ ∃ d : K, x-y = (d,d,0) := by
  constructor
  · intro h
    have hx := (diag_rel K x y).1 h
    refine ⟨x.1-y.1,?_⟩
    change (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2) = _
    have he : x.2.1-y.2.1 = x.1-y.1 := by
      calc
        _ = x.1-y.1 - ((x.1-x.2.1)-(y.1-y.2.1)) := by ring
        _ = _ := by rw [hx.1]; simp
    rw [hx.2,he]
    simp
  · rintro ⟨d,h⟩
    have hx : x.1-y.1=d := congrArg (fun p : Cube K => p.1) h
    have hy : x.2.1-y.2.1=d := congrArg (fun p : Cube K => p.2.1) h
    have hz : x.2.2-y.2.2=0 := congrArg (fun p : Cube K => p.2.2) h
    apply (diag_rel K x y).2
    refine ⟨?_, sub_eq_zero.mp hz⟩
    calc
      x.1-x.2.1 = (y.1-y.2.1)+(x.1-y.1)-(x.2.1-y.2.1) := by ring
      _ = y.1-y.2.1 := by rw [hx,hy]; ring

end MathLibrary.UniversalAlgebra.CubeCongruenceGluing
