import MathLibrary.UniversalAlgebra.CongruenceCounterexamples

namespace MathLibrary.UniversalAlgebra.PairQuotientRepresentatives

open FirstOrder CongruenceCounterexamples
attribute [local instance] languageQuotientStructure algebraProductStructure
universe u v a

section Pair

variable {L : Language.{u,v}} {A : Type a} [L.Structure A]
local notation "ConA" => AlgebraCongruence (interpretedFinitaryOperations L A)

/-- Math Workspace anchor: h-54cd1516adb2b41f pairQuotientDiagonal. -/
noncomputable def pairQuotientDiagonal (hL : L.IsAlgebraic) (C D : ConA) :
    A →[L] (Quotient C.val × Quotient D.val) where
  toFun a := (Quotient.mk C.val a, Quotient.mk D.val a)
  map_fun' := by
    intro n f xs
    exact Prod.ext ((languageQuotientProjection hL C.property).map_fun' f xs)
      ((languageQuotientProjection hL D.property).map_fun' f xs)
  map_rel' := fun r _ _ => (hL _).elim r

/-- Math Workspace anchor: h-54cd1516adb2b41f pair_quotient_diagonal_value. -/
theorem pair_quotient_diagonal_value (hL : L.IsAlgebraic) (C D : ConA) (x : A) :
    pairQuotientDiagonal hL C D x = (Quotient.mk C.val x,Quotient.mk D.val x) := rfl

/-- Math Workspace anchor: h-54cd1516adb2b41f pair_quotient_diagonal_eq_iff. -/
theorem pair_quotient_diagonal_eq_iff (hL : L.IsAlgebraic) (C D : ConA) (x a b : A) :
    pairQuotientDiagonal hL C D x = (Quotient.mk C.val a,Quotient.mk D.val b) ↔
      C.val.r a x ∧ D.val.r x b := by
  constructor
  · intro h
    exact ⟨C.val.symm' (Quotient.exact (congrArg Prod.fst h)),
      Quotient.exact (congrArg Prod.snd h)⟩
  · rintro ⟨ha,hb⟩
    exact Prod.ext (Quotient.sound (C.val.symm' ha)) (Quotient.sound hb)

/-- Math Workspace anchor: h-54cd1516adb2b41f pair_quotient_diagonal_surjective_iff. -/
theorem pair_quotient_diagonal_surjective_iff (hL : L.IsAlgebraic) (C D : ConA) :
    Function.Surjective (pairQuotientDiagonal hL C D) ↔
      ∀ a b : A, ∃ x, C.val.r a x ∧ D.val.r x b := by
  constructor
  · intro h a b
    obtain ⟨x,hx⟩ := h (Quotient.mk C.val a,Quotient.mk D.val b)
    exact ⟨x,(pair_quotient_diagonal_eq_iff hL C D x a b).1 hx⟩
  · intro h q
    obtain ⟨a,ha⟩ := Quotient.exists_rep q.1
    obtain ⟨b,hb⟩ := Quotient.exists_rep q.2
    obtain ⟨x,hx⟩ := h a b
    exact ⟨x,((pair_quotient_diagonal_eq_iff hL C D x a b).2 hx).trans (Prod.ext ha hb)⟩

/-- Math Workspace anchor: h-54cd1516adb2b41f pair_quotient_representatives_unique. -/
theorem pair_quotient_representatives_unique (hL : L.IsAlgebraic) (C D : ConA)
    (hS : Function.Surjective (pairQuotientDiagonal hL C D)) (hMeet : C ⊓ D = ⊥)
    (a b : A) : ∃! x, C.val.r a x ∧ D.val.r x b := by
  obtain ⟨x,hx⟩ := (pair_quotient_diagonal_surjective_iff hL C D).1 hS a b
  refine ⟨x,hx,?_⟩
  intro y hy
  have hC : C.val.r y x := C.val.trans' (C.val.symm' hy.1) hx.1
  have hD : D.val.r y x := D.val.trans' hy.2 (D.val.symm' hx.2)
  have h : (C ⊓ D).val.r y x := by
    rw [congruence_inf_val]
    exact ⟨hC,hD⟩
  rw [hMeet] at h
  exact (AlgebraCongruence.bot_rel_iff _ _ _).1 h

end Pair

section Cube

attribute [local instance] latticeStructure

/-- Math Workspace anchor: h-54cd1516adb2b41f ChainCube. -/
abbrev ChainCube := Bool × Bool × Bool

/-- Math Workspace anchor: h-54cd1516adb2b41f cubeFirstProjection. -/
noncomputable def cubeFirstProjection : ChainCube →[latticeLanguage] Bool where
  toFun := Prod.fst
  map_fun' := by intro n f xs; cases f <;> rfl
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-54cd1516adb2b41f cubeSecondProjection. -/
noncomputable def cubeSecondProjection : ChainCube →[latticeLanguage] Bool where
  toFun x := x.2.1
  map_fun' := by intro n f xs; cases f <;> rfl
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-54cd1516adb2b41f firstCubeCongruence. -/
noncomputable def firstCubeCongruence :
    AlgebraCongruence (interpretedFinitaryOperations latticeLanguage ChainCube) :=
  languageHomKernel cubeFirstProjection

/-- Math Workspace anchor: h-54cd1516adb2b41f secondCubeCongruence. -/
noncomputable def secondCubeCongruence :
    AlgebraCongruence (interpretedFinitaryOperations latticeLanguage ChainCube) :=
  languageHomKernel cubeSecondProjection

/-- Math Workspace anchor: h-54cd1516adb2b41f first_cube_congruence_rel. -/
theorem first_cube_congruence_rel (x y : ChainCube) :
    firstCubeCongruence.val.r x y ↔ x.1=y.1 := Iff.rfl

/-- Math Workspace anchor: h-54cd1516adb2b41f second_cube_congruence_rel. -/
theorem second_cube_congruence_rel (x y : ChainCube) :
    secondCubeCongruence.val.r x y ↔ x.2.1=y.2.1 := Iff.rfl

/-- Math Workspace anchor: h-54cd1516adb2b41f first_cube_congruence_nontrivial. -/
theorem first_cube_congruence_nontrivial : firstCubeCongruence ≠ ⊥ ∧ firstCubeCongruence ≠ ⊤ := by
  constructor
  · intro h
    have hr : firstCubeCongruence.val.r (false,false,false) (false,false,true) := rfl
    rw [h] at hr
    have he := (AlgebraCongruence.bot_rel_iff _ _ _).1 hr
    exact (by decide : ((false,false,false) : ChainCube) ≠ (false,false,true)) he
  · intro h
    have hr : firstCubeCongruence.val.r (false,false,false) (true,false,false) := by
      rw [h]; exact congruence_top_rel _ _
    exact Bool.noConfusion ((first_cube_congruence_rel _ _).1 hr)

/-- Math Workspace anchor: h-54cd1516adb2b41f second_cube_congruence_nontrivial. -/
theorem second_cube_congruence_nontrivial : secondCubeCongruence ≠ ⊥ ∧ secondCubeCongruence ≠ ⊤ := by
  constructor
  · intro h
    have hr : secondCubeCongruence.val.r (false,false,false) (false,false,true) := rfl
    rw [h] at hr
    have he := (AlgebraCongruence.bot_rel_iff _ _ _).1 hr
    exact (by decide : ((false,false,false) : ChainCube) ≠ (false,false,true)) he
  · intro h
    have hr : secondCubeCongruence.val.r (false,false,false) (false,true,false) := by
      rw [h]; exact congruence_top_rel _ _
    exact Bool.noConfusion ((second_cube_congruence_rel _ _).1 hr)

/-- Math Workspace anchor: h-54cd1516adb2b41f cube_lattice_language_algebraic. -/
theorem cube_lattice_language_algebraic : latticeLanguage.IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Math Workspace anchor: h-54cd1516adb2b41f cubePairDiagonal. -/
noncomputable def cubePairDiagonal : ChainCube →[latticeLanguage]
    (Quotient firstCubeCongruence.val × Quotient secondCubeCongruence.val) :=
  pairQuotientDiagonal cube_lattice_language_algebraic firstCubeCongruence secondCubeCongruence

/-- Math Workspace anchor: h-54cd1516adb2b41f cube_joint_representatives. -/
theorem cube_joint_representatives (a b : ChainCube) :
    firstCubeCongruence.val.r a (a.1,b.2.1,false) ∧
      secondCubeCongruence.val.r (a.1,b.2.1,false) b := ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-54cd1516adb2b41f cube_pair_diagonal_surjective. -/
theorem cube_pair_diagonal_surjective : Function.Surjective cubePairDiagonal :=
  (pair_quotient_diagonal_surjective_iff _ _ _).2
    (fun a b => ⟨(a.1,b.2.1,false),cube_joint_representatives a b⟩)

/-- Math Workspace anchor: h-54cd1516adb2b41f cube_pair_diagonal_repeated_value. -/
theorem cube_pair_diagonal_repeated_value :
    cubePairDiagonal (false,false,false) = cubePairDiagonal (false,false,true) :=
  Prod.ext (Quotient.sound rfl) (Quotient.sound rfl)

/-- Math Workspace anchor: h-54cd1516adb2b41f cube_pair_diagonal_not_injective. -/
theorem cube_pair_diagonal_not_injective : ¬ Function.Injective cubePairDiagonal :=
  fun h => (by decide : ((false,false,false) : ChainCube) ≠ (false,false,true))
    (h cube_pair_diagonal_repeated_value)

end Cube

end MathLibrary.UniversalAlgebra.PairQuotientRepresentatives
