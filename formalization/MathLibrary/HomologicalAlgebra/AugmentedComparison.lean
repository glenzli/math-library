import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Tactic.Abel

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category HomologicalComplex

namespace MathLibrary.HomologicalAlgebra

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The exactness condition at degree zero of an augmented chain complex. -/
noncomputable def augmentedComparisonShortComplex {N : C} {Q : ChainComplex C ℕ}
    (q : Q ⟶ (ChainComplex.single₀ C).obj N) : ShortComplex C :=
  ShortComplex.mk (Q.d 1 0) (q.f 0) ((ChainComplex.toSingle₀Equiv Q N q).2)

private theorem augmentedComparison_exact_succ {Q : ChainComplex C ℕ}
    (hQ : ∀ i : ℕ, Q.ExactAt (i + 1)) (i : ℕ) : (Q.sc' (i + 2) (i + 1) i).Exact :=
  (HomologicalComplex.exactAt_iff' Q (i + 2) (i + 1) i (by simp) (by simp)).1 (hQ i)

/-- A map from the object resolved by a projective resolution to the
augmentation object of an exact chain complex admits an augmented lift. -/
noncomputable def augmentedComparisonLift {M N : C} (f : M ⟶ N)
    (P : ProjectiveResolution M) {Q : ChainComplex C ℕ}
    (q : Q ⟶ (ChainComplex.single₀ C).obj N) [Epi (q.f 0)]
    (h₀ : (augmentedComparisonShortComplex q).Exact)
    (hQ : ∀ i : ℕ, Q.ExactAt (i + 1)) :
    Σ' v : P.complex ⟶ Q, v ≫ q = P.π ≫ (ChainComplex.single₀ C).map f := by
  let base : P.complex.X 0 ⟶ ((ChainComplex.single₀ C).obj N).X 0 := P.π.f 0 ≫ f
  let v₀ : P.complex.X 0 ⟶ Q.X 0 := Projective.factorThru base (q.f 0)
  have hv₀ : v₀ ≫ q.f 0 = P.π.f 0 ≫ f := Projective.factorThru_comp base (q.f 0)
  have hz₁ : (P.complex.d 1 0 ≫ v₀) ≫ (augmentedComparisonShortComplex q).g = 0 := by
    change (P.complex.d 1 0 ≫ v₀) ≫ q.f 0 = 0
    rw [assoc, hv₀]
    simpa only [Limits.zero_comp] using P.complex_d_comp_π_f_zero_assoc f
  let v₁ : P.complex.X 1 ⟶ Q.X 1 := h₀.liftFromProjective (P.complex.d 1 0 ≫ v₀) hz₁
  have hv₁ : v₁ ≫ Q.d 1 0 = P.complex.d 1 0 ≫ v₀ :=
    h₀.liftFromProjective_comp _ _
  let v := ChainComplex.mkHom _ _ v₀ v₁ hv₁ fun n ⟨a, b, w⟩ => by
    let h := augmentedComparison_exact_succ hQ n
    have hz : (P.complex.d (n + 2) (n + 1) ≫ b) ≫ (Q.sc' (n + 2) (n + 1) n).g = 0 := by
      change (P.complex.d (n + 2) (n + 1) ≫ b) ≫ Q.d (n + 1) n = 0
      simp [w]
    exact ⟨h.liftFromProjective _ hz, h.liftFromProjective_comp _ _⟩
  refine ⟨v, ?_⟩
  ext
  simpa [v] using hv₀

/-- Two chain maps from the projective resolution into the exact augmented
target are homotopic whenever they induce the same augmentation map. -/
noncomputable def augmentedComparisonHomotopy {M N : C} (P : ProjectiveResolution M)
    {Q : ChainComplex C ℕ} (q : Q ⟶ (ChainComplex.single₀ C).obj N)
    (h₀ : (augmentedComparisonShortComplex q).Exact)
    (hQ : ∀ i : ℕ, Q.ExactAt (i + 1))
    (f g : P.complex ⟶ Q) (hfg : f ≫ q = g ≫ q) :
    Homotopy f g := by
  let e := f - g
  have he : e ≫ q = 0 := by simp [e, Preadditive.sub_comp, hfg]
  have hz₀ : e.f 0 ≫ (augmentedComparisonShortComplex q).g = 0 :=
    HomologicalComplex.congr_hom he 0
  let s₀ : P.complex.X 0 ⟶ Q.X 1 := h₀.liftFromProjective (e.f 0) hz₀
  have hs₀ : s₀ ≫ Q.d 1 0 = e.f 0 := h₀.liftFromProjective_comp _ _
  let exact₁ := augmentedComparison_exact_succ hQ 0
  have hz₁ : (e.f 1 - P.complex.d 1 0 ≫ s₀) ≫ (Q.sc' 2 1 0).g = 0 := by
    change (e.f 1 - P.complex.d 1 0 ≫ s₀) ≫ Q.d 1 0 = 0
    rw [Preadditive.sub_comp, assoc, e.comm, hs₀, sub_self]
  let s₁ : P.complex.X 1 ⟶ Q.X 2 := exact₁.liftFromProjective _ hz₁
  have hs₁ : s₁ ≫ Q.d 2 1 = e.f 1 - P.complex.d 1 0 ≫ s₀ :=
    exact₁.liftFromProjective_comp _ _
  refine Homotopy.equivSubZero.invFun (Homotopy.mkInductive e s₀ hs₀.symm s₁ ?_ ?_)
  · rw [hs₁]
    abel
  · intro n ⟨a, b, w⟩
    let h := augmentedComparison_exact_succ hQ (n + 1)
    have hz : (e.f (n + 2) - P.complex.d (n + 2) (n + 1) ≫ b) ≫
        (Q.sc' (n + 3) (n + 2) (n + 1)).g = 0 := by
      change (e.f (n + 2) - P.complex.d (n + 2) (n + 1) ≫ b) ≫ Q.d (n + 2) (n + 1) = 0
      simp [w]
    let s : P.complex.X (n + 2) ⟶ Q.X (n + 3) := h.liftFromProjective _ hz
    have hs : s ≫ Q.d (n + 3) (n + 2) = e.f (n + 2) - P.complex.d (n + 2) (n + 1) ≫ b :=
      h.liftFromProjective_comp _ _
    refine ⟨s, ?_⟩
    rw [hs]
    abel

end MathLibrary.HomologicalAlgebra
