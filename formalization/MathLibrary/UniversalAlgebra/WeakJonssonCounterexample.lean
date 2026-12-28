import MathLibrary.UniversalAlgebra.EmptySignatureCongruence

namespace MathLibrary.UniversalAlgebra.WeakJonssonCounterexample

open FirstOrder EmptySignatureCongruence
attribute [local instance] Language.emptyStructure

universe u v w
variable {L : Language.{u,v}} {A : Type w} [L.Structure A]

/-- Math Workspace anchor: h-017e805fe5aafff1 WeakJonssonIdentities. -/
def WeakJonssonIdentities {N : ℕ} (t : Fin (N+1) → L.Term (Fin 3)) : Prop :=
  (∀ x y z : A, (t 0).realize ![x,y,z] = x) ∧
  (∀ x y z : A, (t (Fin.last N)).realize ![x,y,z] = z) ∧
  (∀ i : Fin N, i.val % 2 = 0 → ∀ x z : A,
    (t i.castSucc).realize ![x,x,z] = (t i.succ).realize ![x,x,z]) ∧
  (∀ i : Fin N, i.val % 2 = 1 → ∀ x z : A,
    (t i.castSucc).realize ![x,z,z] = (t i.succ).realize ![x,z,z])

/-- Math Workspace anchor: h-017e805fe5aafff1 full_jonsson_iff_weak_and_middle. -/
theorem full_jonsson_iff_weak_and_middle {N : ℕ} (t : Fin (N+1) → L.Term (Fin 3)) :
    JonssonIdentities (A:=A) t ↔
      WeakJonssonIdentities (A:=A) t ∧
      ∀ (i : Fin (N+1)) (x y : A), (t i).realize ![x,y,x] = x := by
  unfold JonssonIdentities WeakJonssonIdentities
  tauto

/-- Math Workspace anchor: h-017e805fe5aafff1 projectionJonsson. -/
def projectionJonsson (L : Language.{u,v}) : Fin (2+1) → L.Term (Fin 3) :=
  Language.Term.var

/-- Math Workspace anchor: h-017e805fe5aafff1 projection_jonsson_weak. -/
theorem projection_jonsson_weak :
    WeakJonssonIdentities (A:=A) (projectionJonsson L) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,?_,?_⟩
  · intro i hi x z
    fin_cases i
    · rfl
    · contradiction
  · intro i hi x z
    fin_cases i
    · contradiction
    · rfl

/-- Math Workspace anchor: h-017e805fe5aafff1 projection_jonsson_middle_fails. -/
theorem projection_jonsson_middle_fails [Nontrivial A] :
    ¬ (∀ (i : Fin 3) (x y : A), (projectionJonsson L i).realize ![x,y,x]=x) := by
  intro h
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A
  exact hxy (h 1 x y).symm

/-- Math Workspace anchor: h-017e805fe5aafff1 projection_jonsson_not_full. -/
theorem projection_jonsson_not_full [Nontrivial A] :
    ¬ JonssonIdentities (A:=A) (projectionJonsson L) := by
  intro h
  exact projection_jonsson_middle_fails (L:=L) h.2.2.1

/-- Math Workspace anchor: h-017e805fe5aafff1 EquationalWeakJonssonTerms. -/
def EquationalWeakJonssonTerms (E : EquationalTheory L) : Prop :=
  ∃ N : ℕ, ∃ t : Fin (N+1) → L.Term (Fin 3),
    ∀ (A : Type u) [L.Structure A], Nonempty A → SatisfiesEquations E A →
      WeakJonssonIdentities (A:=A) t

/-- Math Workspace anchor: h-017e805fe5aafff1 all_equational_classes_have_weak_jonsson. -/
theorem all_equational_classes_have_weak_jonsson (E : EquationalTheory L) :
    EquationalWeakJonssonTerms E :=
  ⟨2,projectionJonsson L,fun _ _ _ _ => projection_jonsson_weak⟩

/-- Math Workspace anchor: h-017e805fe5aafff1 originalPath. -/
def originalPath : Fin 3 → Fin 3 := ![0,2,1]

/-- Math Workspace anchor: h-017e805fe5aafff1 projectionMiddlePath. -/
def projectionMiddlePath (i : Fin 3) : Fin 3 :=
  (projectionJonsson Language.empty 1).realize ![(0:Fin 3),originalPath i,1]

/-- Math Workspace anchor: h-017e805fe5aafff1 projection_middle_path_unchanged. -/
theorem projection_middle_path_unchanged (i : Fin 3) : projectionMiddlePath i = originalPath i := rfl

/-- Math Workspace anchor: h-017e805fe5aafff1 original_path_alpha_endpoints. -/
theorem original_path_alpha_endpoints : alpha.val.r (originalPath 0) (originalPath 2) :=
  (alpha_explicit _ _).2 (by decide)

/-- Math Workspace anchor: h-017e805fe5aafff1 original_path_beta_step. -/
theorem original_path_beta_step : beta.val.r (originalPath 0) (originalPath 1) :=
  (beta_explicit _ _).2 (by decide)

/-- Math Workspace anchor: h-017e805fe5aafff1 original_path_gamma_step. -/
theorem original_path_gamma_step : gamma.val.r (originalPath 1) (originalPath 2) :=
  (gamma_explicit _ _).2 (by decide)

/-- Math Workspace anchor: h-017e805fe5aafff1 transformed_path_middle_outside_alpha. -/
theorem transformed_path_middle_outside_alpha :
    ¬ alpha.val.r (originalPath 0) (projectionMiddlePath 1) := by
  rw [projection_middle_path_unchanged,alpha_explicit]
  decide

/-- Math Workspace anchor: h-017e805fe5aafff1 transformed_path_middle_identity_fails. -/
theorem transformed_path_middle_identity_fails :
    (projectionJonsson Language.empty 1).realize ![(0:Fin 3),2,0] ≠ 0 := by decide

/-- Math Workspace anchor: h-017e805fe5aafff1 transformed_path_beta_preserved. -/
theorem transformed_path_beta_preserved :
    beta.val.r (projectionMiddlePath 0) (projectionMiddlePath 1) := original_path_beta_step

/-- Math Workspace anchor: h-017e805fe5aafff1 transformed_path_gamma_preserved. -/
theorem transformed_path_gamma_preserved :
    gamma.val.r (projectionMiddlePath 1) (projectionMiddlePath 2) := original_path_gamma_step

/-- Math Workspace anchor: h-017e805fe5aafff1 transformed_path_first_not_alpha_beta. -/
theorem transformed_path_first_not_alpha_beta :
    ¬ (alpha ⊓ beta).val.r (projectionMiddlePath 0) (projectionMiddlePath 1) := by
  intro h
  rw [congruence_inf_val] at h
  exact transformed_path_middle_outside_alpha h.1

/-- Math Workspace anchor: h-017e805fe5aafff1 transformed_path_second_not_alpha_gamma. -/
theorem transformed_path_second_not_alpha_gamma :
    ¬ (alpha ⊓ gamma).val.r (projectionMiddlePath 1) (projectionMiddlePath 2) := by
  intro h
  rw [congruence_inf_val] at h
  have hα := alpha.val.trans' original_path_alpha_endpoints (alpha.val.symm' h.1)
  exact transformed_path_middle_outside_alpha hα

/-- Math Workspace anchor: h-017e805fe5aafff1 weakened_criterion_counterexample. -/
theorem weakened_criterion_counterexample :
    EquationalWeakJonssonTerms twoPointEquationalTheory ∧
      ¬ EquationalCongruenceDistributive twoPointEquationalTheory :=
  ⟨all_equational_classes_have_weak_jonsson _,two_point_generated_equational_class_not_distributive⟩

/-- Math Workspace anchor: h-017e805fe5aafff1 two_point_theory_no_full_jonsson. -/
theorem two_point_theory_no_full_jonsson :
    ¬ EquationalJonssonTerms twoPointEquationalTheory :=
  fun h => two_point_generated_equational_class_not_distributive
    (equational_congruence_distributive_from_jonsson h)

end MathLibrary.UniversalAlgebra.WeakJonssonCounterexample
