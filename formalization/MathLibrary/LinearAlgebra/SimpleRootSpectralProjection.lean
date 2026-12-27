import MathLibrary.LinearAlgebra.FaddeevAdjugate
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace

namespace MathLibrary.LinearAlgebra

open Polynomial
open scoped BigOperators Matrix

private theorem charmatrix_eq_smul_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charmatrix = (X : ℂ[X]) • 1 - (C : ℂ →+* ℂ[X]).mapMatrix A := by
  rw [Matrix.charmatrix, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

private theorem eval_charmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (θ : ℂ) :
    (evalRingHom θ).mapMatrix A.charmatrix = θ • 1 - A := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, Matrix.smul_apply]
  · simp [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, Matrix.smul_apply, h]

private theorem adjugate_acts_on_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (θ : ℂ) (v : Fin n → ℂ) (hv : A *ᵥ v = θ • v) :
    (θ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate *ᵥ v =
      A.charpoly.derivative.eval θ • v := by
  let D := A.charmatrix
  let w : Fin n → ℂ[X] := fun i ↦ C (v i)
  have hconst : ((C : ℂ →+* ℂ[X]).mapMatrix A) *ᵥ w = C θ • w := by
    funext i
    change (A.map (C : ℂ →+* ℂ[X]) *ᵥ ((C : ℂ →+* ℂ[X]) ∘ v)) i = (C θ • w) i
    rw [← RingHom.map_mulVec _ _ _ i, hv]
    simp only [w, Pi.smul_apply, smul_eq_mul, map_mul]
  have hD : D *ᵥ w = (X - C θ) • w := by
    change A.charmatrix *ᵥ w = _
    rw [charmatrix_eq_smul_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hconst, sub_smul]
  have hprod : (X - C θ) • (D.adjugate *ᵥ w) = A.charpoly • w := by
    calc
      _ = D.adjugate *ᵥ (D *ᵥ w) := by rw [hD, Matrix.mulVec_smul]
      _ = _ := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
  have h_eval_adj :
      (evalRingHom θ).mapMatrix D.adjugate = (θ • 1 - A).adjugate := by
    change (evalRingHom θ).mapMatrix A.charmatrix.adjugate = _
    rw [RingHom.map_adjugate, eval_charmatrix]
  have h_eval_w : (evalRingHom θ) ∘ w = v := by
    funext j
    exact Polynomial.eval_C
  funext i
  have hp := congrFun hprod i
  change (X - C θ) * (D.adjugate *ᵥ w) i = A.charpoly * C (v i) at hp
  have hp' : ((D.adjugate *ᵥ w) i).eval θ = A.charpoly.derivative.eval θ * v i := by
    simpa only [derivative_mul, derivative_X_sub_C, derivative_C, one_mul, mul_zero, add_zero,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] using
        congrArg (fun p : ℂ[X] ↦ p.derivative.eval θ) hp
  have h_eval :
      ((D.adjugate *ᵥ w) i).eval θ = ((θ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate *ᵥ v) i := by
    change (evalRingHom θ) ((D.adjugate *ᵥ w) i) = _
    rw [RingHom.map_mulVec, h_eval_w, ← RingHom.mapMatrix_apply, h_eval_adj]
  exact h_eval.symm.trans hp'

private theorem other_genEigenspace_le_ker {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T F : Module.End ℂ V} {θ μ : ℂ} (hμ : μ ≠ θ)
    (h_action : ∀ v, F (T v) = θ • F v) : T.maxGenEigenspace μ ≤ F.ker := by
  intro v hv
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace T μ v).mp hv
  have hstep (x : V) : F ((T - μ • (1 : Module.End ℂ V)) x) = (θ - μ) • F x := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
      h_action, sub_smul]
  have hpow (k : ℕ) (x : V) :
      F (((T - μ • (1 : Module.End ℂ V)) ^ k) x) = (θ - μ) ^ k • F x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, hstep, ih, pow_succ', mul_smul]
  have hzero := hpow m v
  rw [hm, map_zero] at hzero
  exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hzero.symm).resolve_left
    (pow_ne_zero m (sub_ne_zero.mpr hμ.symm)))

private theorem ker_eq_other_genEigenspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {T F : Module.End ℂ V} {θ : ℂ}
    (h_simple : T.maxGenEigenspace θ = T.eigenspace θ)
    (hproj : LinearMap.IsProj (T.eigenspace θ) F)
    (h_action : ∀ v, F (T v) = θ • F v) :
    F.ker = ⨆ μ : {μ : ℂ // μ ≠ θ}, T.maxGenEigenspace μ.1 := by
  let S := ⨆ μ : {μ : ℂ // μ ≠ θ}, T.maxGenEigenspace μ.1
  have hS : S ≤ F.ker := iSup_le fun μ ↦ other_genEigenspace_le_ker μ.2 h_action
  have hspan : T.eigenspace θ ⊔ S = ⊤ := by
    apply top_unique
    rw [← T.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ = θ
    · rw [hμ, h_simple]
      exact le_sup_left
    · exact (le_iSup (fun μ : {μ : ℂ // μ ≠ θ} ↦ T.maxGenEigenspace μ.1)
        ⟨μ, hμ⟩).trans le_sup_right
  refine le_antisymm ?_ hS
  intro x hx
  have hxspan : x ∈ T.eigenspace θ ⊔ S := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨e, he, s, hs, rfl⟩ := Submodule.mem_sup.mp hxspan
  have hz := LinearMap.mem_ker.mp hx
  rw [map_add, hproj.map_id e he, LinearMap.mem_ker.mp (hS hs), add_zero] at hz
  simpa only [hz, zero_add] using hs

/-- The normalized Faddeev adjugate at a simple characteristic root. -/
noncomputable def simple_root_spectral_projection {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (θ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (A.charpoly.derivative.eval θ)⁻¹ •
    ∑ k ∈ Finset.range n, θ ^ (n - 1 - k) • (faddeev_leverrier_state A k).2

/-- Math Workspace anchor: h-3384339c45b0408d. At a simple characteristic root the
normalized adjugate is the rank-one projection onto its eigenspace along the
other generalized eigenspaces. -/
theorem simple_root_spectral_projection_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (θ : ℂ) (hroot : A.charpoly.IsRoot θ) (hsimple : A.charpoly.derivative.eval θ ≠ 0) :
    let T : Module.End ℂ (Fin n → ℂ) := A.toLin'
    let P : Matrix (Fin n) (Fin n) ℂ := simple_root_spectral_projection A θ
    P = (A.charpoly.derivative.eval θ)⁻¹ • (θ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate ∧
      LinearMap.range P.toLin' = T.eigenspace θ ∧
      LinearMap.ker P.toLin' = (⨆ μ : {μ : ℂ // μ ≠ θ}, T.maxGenEigenspace μ.1) ∧
      P * P = P ∧ A * P = θ • P ∧ P * A = θ • P ∧ P.rank = 1 ∧ P.trace = 1 := by
  let T : Module.End ℂ (Fin n → ℂ) := A.toLin'
  let P : Matrix (Fin n) (Fin n) ℂ := simple_root_spectral_projection A θ
  let F := P.toLin'
  have hP : P = (A.charpoly.derivative.eval θ)⁻¹ •
      (θ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate := by
    simp only [P, simple_root_spectral_projection, faddeev_adjugate]
  have hdet : (θ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 := by
    simpa only [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal] using hroot
  have hAP : A * P = θ • P := by
    have hz : (θ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) * P = 0 := by
      rw [hP, Matrix.mul_smul, Matrix.mul_adjugate, hdet, zero_smul, smul_zero]
    rw [sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] at hz
    exact hz.symm
  have hPA : P * A = θ • P := by
    have hz : P * (θ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) = 0 := by
      rw [hP, Matrix.smul_mul, Matrix.adjugate_mul, hdet, zero_smul, smul_zero]
    rw [mul_sub, Matrix.mul_smul, mul_one, sub_eq_zero] at hz
    exact hz.symm
  have hp (v : Fin n → ℂ) : F (T v) = θ • F v := by
    change P *ᵥ (A *ᵥ v) = θ • (P *ᵥ v)
    rw [Matrix.mulVec_mulVec, hPA, Matrix.smul_mulVec]
  have hproj : LinearMap.IsProj (T.eigenspace θ) F := by
    constructor
    · intro v
      apply Module.End.mem_eigenspace_iff.mpr
      change A *ᵥ (P *ᵥ v) = θ • (P *ᵥ v)
      rw [Matrix.mulVec_mulVec, hAP, Matrix.smul_mulVec]
    · intro v hv
      have h_eigen : A *ᵥ v = θ • v := Module.End.mem_eigenspace_iff.mp hv
      change P *ᵥ v = v
      rw [hP, Matrix.smul_mulVec, adjugate_acts_on_eigenvector A θ v h_eigen,
        smul_smul, inv_mul_cancel₀ hsimple, one_smul]
  have hmult : A.charpoly.rootMultiplicity θ = 1 := by
    have hmonic := A.charpoly_monic.ne_zero
    have hlo := (Polynomial.rootMultiplicity_pos hmonic).mpr hroot
    have hhi : A.charpoly.rootMultiplicity θ ≤ 1 := by
      apply le_of_not_gt
      intro hgt
      exact hsimple ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hmonic).mp hgt).2
    exact le_antisymm hhi hlo
  have hGdim : Module.finrank ℂ (T.maxGenEigenspace θ) = 1 := by
    simpa only [LinearMap.finrank_maxGenEigenspace_eq, T, Matrix.charpoly_toLin'] using hmult
  have hEig : T.HasEigenvalue θ := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly T θ).mpr
    simpa only [T, Matrix.charpoly_toLin'] using hroot
  have hEdim : 1 ≤ Module.finrank ℂ (T.eigenspace θ) :=
    Submodule.one_le_finrank_iff.mpr (Module.End.hasEigenvalue_iff.mp hEig)
  have h_max : T.maxGenEigenspace θ = T.eigenspace θ := by
    symm
    exact Submodule.eq_of_le_of_finrank_le Module.End.eigenspace_le_maxGenEigenspace
      (hGdim.symm ▸ hEdim)
  have hdim : Module.finrank ℂ (T.eigenspace θ) = 1 := by rw [← h_max, hGdim]
  have hidem : P * P = P := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    exact hproj.isIdempotentElem.eq
  have hrank : P.rank = 1 := by
    change Module.finrank ℂ (LinearMap.range F) = 1
    rw [hproj.range, hdim]
  have htrace : P.trace = 1 := by
    simpa only [F, Matrix.trace_toLin'_eq, hdim, Nat.cast_one] using hproj.trace
  exact ⟨hP, hproj.range, ker_eq_other_genEigenspaces h_max hproj hp, hidem, hAP, hPA, hrank, htrace⟩

end MathLibrary.LinearAlgebra
