import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Category Limits ZeroObject HomologicalComplex

namespace MathLibrary.HomologicalAlgebra.ShortExactChainContraction

section General
variable {A : Type*} [Category* A] [Abelian A]

/-- The original general statement is the identity case of Mathlib's actual
bounded-above projective K-projectivity theorem, not a new proof of that theorem. -/
noncomputable def boundedAcyclicContraction (P : CochainComplex A ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ n : ℤ, Projective (P.X n)] (hP : P.Acyclic) :
    Homotopy (𝟙 P) (0 : P ⟶ P) := by
  letI := CochainComplex.isKProjective_of_projective P d
  exact CochainComplex.IsKProjective.homotopyZero (𝟙 P) hP

variable (S : ShortComplex A)

/-- Place an actual short complex in chain degrees 2, 1, 0. -/
noncomputable def terms : ℕ → A
  | 0 => S.X₃
  | 1 => S.X₂
  | 2 => S.X₁
  | _+3 => 0

noncomputable def differential : ∀ n, terms S (n+1) ⟶ terms S n
  | 0 => S.g
  | 1 => S.f
  | _+2 => 0

noncomputable def chain : ChainComplex A ℕ :=
  ChainComplex.of (terms S) (differential S) (by
    intro n
    cases n with
    | zero => exact S.zero
    | succ n => cases n <;> simp [differential])

theorem chain_d (n : ℕ) : (chain S).d (n+1) n = differential S n :=
  ChainComplex.of_d _ _ _ n

theorem chain_zero_above (n : ℕ) : IsZero ((chain S).X (n+3)) := isZero_zero _

/-- The exact row is genuinely acyclic, including both endpoint degrees. -/
theorem chain_acyclic (hS : S.ShortExact) : (chain S).Acyclic := by
  let K := chain S
  intro n
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' K 1 0 0 (by simp) (by simp)]
    have hz : K.d 0 0 = 0 := ChainComplex.of_d_ne _ _ _ (by decide)
    refine (ShortComplex.exact_iff_epi (S := K.sc' 1 0 0) hz).2 ?_
    change Epi (K.d 1 0)
    rw [chain_d]
    exact hS.epi_g
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' K (n+2) (n+1) n (by simp) (by simp)]
    cases n with
    | zero =>
      let e : K.sc' 2 1 0 ≅ S := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by change (𝟙 _) ≫ S.f = K.d 2 1 ≫ (𝟙 _)
            rw [Category.id_comp,Category.comp_id,chain_d]
            rfl)
        (by change (𝟙 _) ≫ S.g = K.d 1 0 ≫ (𝟙 _)
            rw [Category.id_comp,Category.comp_id,chain_d]
            rfl)
      exact (ShortComplex.exact_iff_of_iso e).2 hS.exact
    | succ n =>
      cases n with
      | zero =>
        have hz : K.d 3 2 = 0 := chain_d S 2
        refine (ShortComplex.exact_iff_mono (S := K.sc' 3 2 1) hz).2 ?_
        change Mono (K.d 2 1)
        rw [chain_d]
        exact hS.mono_f
      | succ n =>
        apply ShortComplex.exact_of_isZero_X₂
        exact chain_zero_above S n

/-- A contraction's degree-zero component is a section of the real last map. -/
theorem contraction_section (h : Homotopy (𝟙 (chain S)) (0 : chain S ⟶ chain S)) :
    (h.hom 0 1 : S.X₃ ⟶ S.X₂) ≫ S.g = 𝟙 S.X₃ := by
  have h0 := h.comm 0
  rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,zero_add] at h0
  change 𝟙 ((chain S).X 0) = h.hom 0 1 ≫ (chain S).d 1 0 + 0 at h0
  rw [add_zero,chain_d] at h0
  exact h0.symm

/-- The original two nonzero homotopy components, with the splitting section
at 0→1 and splitting retraction at 1→2. -/
noncomputable def splitHom (s : S.Splitting) : ∀ i j, (chain S).X i ⟶ (chain S).X j
  | 0, 1 => s.s
  | 1, 2 => s.r
  | _, _ => 0

theorem splitHom_zero (s : S.Splitting) (i j : ℕ)
    (h : ¬(ComplexShape.down ℕ).Rel j i) : splitHom S s i j = 0 := by
  rcases i with _ | _ | i
  · rcases j with _ | _ | j
    · rfl
    · exact (h (by simp)).elim
    · rfl
  · rcases j with _ | _ | _ | j
    · rfl
    · rfl
    · exact (h (by simp)).elim
    · rfl
  · rfl

/-- Verify the three actual homotopy equations and the zero tail. -/
noncomputable def splitContraction (s : S.Splitting) :
    Homotopy (𝟙 (chain S)) (0 : chain S ⟶ chain S) where
  hom := splitHom S s
  zero := splitHom_zero S s
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,zero_add,chain_d]
      change 𝟙 S.X₃ = s.s ≫ S.g + 0
      rw [add_zero,s.s_g]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,chain_d,chain_d]
      cases n with
      | zero =>
        change 𝟙 S.X₂ = S.g ≫ s.s + s.r ≫ S.f + 0
        rw [add_zero,add_comm,s.id]
      | succ n =>
        cases n with
        | zero =>
          change 𝟙 S.X₁ = S.f ≫ s.r + (0 : S.X₁ ⟶ (0 : A)) ≫ (0 : (0 : A) ⟶ S.X₁) + (0 : S.X₁ ⟶ S.X₁)
          rw [zero_comp,add_zero,add_zero,s.f_r]
        | succ n =>
          exact (chain_zero_above S n).eq_of_src _ _

/-- A true chain contraction exists precisely when the last arrow splits. -/
theorem contractible_iff_section (hS : S.ShortExact) :
    Nonempty (Homotopy (𝟙 (chain S)) (0 : chain S ⟶ chain S)) ↔
      ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.hom 0 1, contraction_section S h⟩
  · rintro ⟨s, hs⟩
    exact ⟨splitContraction S (ShortComplex.Splitting.ofExactOfSection S
      hS.exact s hs hS.mono_f)⟩

end General

noncomputable abbrev cyclic (m : ℕ) := chain (cyclicIntegerSequence m)

theorem cyclic_acyclic (m : ℕ) (hm : 2 ≤ m) : (cyclic m).Acyclic :=
  chain_acyclic _ (cyclicIntegerSequence_shortExact (by omega))

theorem cyclic_no_section (m : ℕ) (hm : 2 ≤ m) :
    ¬ ∃ s : (cyclicIntegerSequence m).X₃ ⟶ (cyclicIntegerSequence m).X₂,
      s ≫ (cyclicIntegerSequence m).g = 𝟙 _ := by
  rintro ⟨s, hs⟩
  letI : Projective (cyclicIntegerSequence m).X₂ := by
    change Projective (ModuleCat.of ℤ ℤ)
    infer_instance
  let r : Retract (cyclicIntegerSequence m).X₃ (cyclicIntegerSequence m).X₂ :=
    ⟨s, (cyclicIntegerSequence m).g, hs⟩
  exact not_projective_zmod hm r.projective

theorem cyclic_not_contractible (m : ℕ) (hm : 2 ≤ m) :
    ¬ Nonempty (Homotopy (𝟙 (cyclic m)) (0 : cyclic m ⟶ cyclic m)) :=
  fun h => cyclic_no_section m hm
    ((contractible_iff_section _ (cyclicIntegerSequence_shortExact (by omega))).1 h)

/-- Precisely the degree-zero term, not the two integer terms, violates the
termwise projectivity hypothesis. -/
theorem cyclic_projective_terms (m : ℕ) (hm : 2 ≤ m) (i : ℕ) :
    Projective ((cyclic m).X i) ↔ i ≠ 0 := by
  cases i with
  | zero => simp only [ne_eq,not_true_eq_false,iff_false]; exact not_projective_zmod hm
  | succ i =>
    have h : Projective ((cyclic m).X (i+1)) := by
      rcases i with _ | _ | i
      · change Projective (ModuleCat.of ℤ ℤ)
        infer_instance
      · change Projective (ModuleCat.of ℤ ℤ)
        infer_instance
      · change Projective (0 : ModuleCat ℤ)
        infer_instance
    simp [h]

end MathLibrary.HomologicalAlgebra.ShortExactChainContraction
