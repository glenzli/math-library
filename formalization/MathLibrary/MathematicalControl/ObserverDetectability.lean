import MathLibrary.MathematicalControl.LuenbergerGramObserver
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Detectability of a continuous-time observer

The observation kernel is invariant under the plant and is untouched by output injection.
The observable quotient and the restricted hidden dynamics give the two factors of the
closed-loop characteristic polynomial.
-/

namespace MathLibrary.MathematicalControl

open Matrix Module Polynomial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)

/-- The finite observation kernel is invisible at the output and invariant under the generator.
Math Workspace anchor: h-88a35592386ffb3e. -/
theorem observationKernel_invariant {x : Fin n → ℝ} (hx : x ∈ observationKernel A C n) :
    C *ᵥ x = 0 ∧ A *ᵥ x ∈ observationKernel A C n := by
  have hx' : x ∈ observationKernel A C (n + 1) := by
    rwa [observationKernel_at_dimension A C (n + 1) (by omega)]
  rw [observationKernel_succ] at hx'
  exact hx'

private theorem outputAt_zero_of_mem (x : Fin n → ℝ) (hx : x ∈ observationKernel A C n) (k : ℕ) :
    outputAt A C x k = 0 := by
  have h := (outputs_eq_all_iff_sub_mem_kernel A C x 0).2 (by simpa only [sub_zero] using hx) k
  have hz : outputAt A C 0 k = 0 := by simp only [outputAt_eq_power, Matrix.mulVec_zero]
  exact h.trans hz

/-- The original generator restricted to the unobservable state subspace.
Math Workspace anchor: h-88a35592386ffb3e. -/
def observerHiddenGenerator : Module.End ℝ (observationKernel A C n) :=
  A.mulVecLin.restrict (fun _ hx => (observationKernel_invariant A C hx).2)

/-- Detectability is the open left-half-plane condition on the unobservable restriction.
Math Workspace anchor: h-88a35592386ffb3e. -/
def IsDetectable : Prop :=
  ∀ z : ℂ, ((observerHiddenGenerator A C).charpoly.map Complex.ofRealHom).IsRoot z → z.re < 0

private theorem quotient_section {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Submodule ℝ V) :
    ∃ s : (V ⧸ N) →ₗ[ℝ] V, ∀ q, N.mkQ (s q) = q := by
  obtain ⟨s, hs⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  exact ⟨s, fun q => DFunLike.congr_fun hs q⟩

private def quotientKernelEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Submodule ℝ V)
    (s : (V ⧸ N) →ₗ[ℝ] V) (hs : ∀ q, N.mkQ (s q) = q) : ((V ⧸ N) × N) ≃ₗ[ℝ] V := by
  let g := s.coprod N.subtype
  have hn (v : N) : N.mkQ (v : V) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact v.property
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · rintro ⟨q, u⟩ ⟨q', u'⟩ hu
    change s q + (u : V) = s q' + (u' : V) at hu
    have hq := congrArg N.mkQ hu
    simp only [map_add, hs, hn, add_zero] at hq
    subst q'
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hu))
  · intro x
    let q := N.mkQ x
    have hx : x - s q ∈ N := by
      have hx' : x - s q ∈ N.mkQ.ker := by rw [LinearMap.mem_ker, map_sub, hs, sub_self]
      simpa only [Submodule.ker_mkQ] using hx'
    exact ⟨⟨q, ⟨x - s q, hx⟩⟩, by change s q + (x - s q) = x; abel⟩

private theorem invariant_charpoly_factor {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (N : Submodule ℝ V) (f : Module.End ℝ V) (hf : N ≤ N.comap f) :
    f.charpoly = (N.mapQ N f hf).charpoly * (f.restrict (p := N) (q := N) (fun _ hx => hf hx)).charpoly := by
  let qf := N.mapQ N f hf
  let kf : Module.End ℝ N := f.restrict (fun _ hx => hf hx)
  obtain ⟨s, hs⟩ := quotient_section N
  let e := quotientKernelEquiv N s hs
  have he (w : (V ⧸ N) × N) : e w = s w.1 + (w.2 : V) := rfl
  have hn (v : N) : N.mkQ (v : V) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact v.property
  have hepc (w : (V ⧸ N) × N) : N.mkQ (e w) = w.1 := by rw [he, map_add, hn, hs, add_zero]
  let g := e.symm.conj f
  have htop (w : (V ⧸ N) × N) : (g w).1 = qf w.1 := by
    rw [← hepc (g w)]
    change N.mkQ (e (e.symm (f (e w)))) = qf w.1
    rw [LinearEquiv.apply_symm_apply, ← hepc w]
    rfl
  have hright (v : N) : g (0, v) = (0, kf v) := by
    apply e.injective
    change e (e.symm (f (e (0, v)))) = e (0, kf v)
    rw [LinearEquiv.apply_symm_apply, he, he]
    simp only [map_zero, zero_add]
    rfl
  let lower : (V ⧸ N) →ₗ[ℝ] N := (LinearMap.snd ℝ (V ⧸ N) N).comp (g.comp (LinearMap.inl ℝ (V ⧸ N) N))
  let bq := Module.finBasis ℝ (V ⧸ N)
  let bk := Module.finBasis ℝ N
  have hmat : LinearMap.toMatrix (bq.prod bk) (bq.prod bk) g =
      Matrix.fromBlocks (LinearMap.toMatrix bq bq qf) 0 (LinearMap.toMatrix bq bk lower) (LinearMap.toMatrix bk bk kf) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, htop, hright, lower]
  rw [← e.symm.charpoly_conj f, ← LinearMap.charpoly_toMatrix g (bq.prod bk), hmat,
    Matrix.charpoly_fromBlocks_zero₁₂, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

private abbrev quotientState := (Fin n → ℝ) ⧸ observationKernel A C n

private def quotientGenerator : Module.End ℝ (quotientState A C) :=
  (observationKernel A C n).mapQ (observationKernel A C n) A.mulVecLin
    (fun _ hx => (observationKernel_invariant A C hx).2)

private def quotientOutput : quotientState A C →ₗ[ℝ] (Fin p → ℝ) :=
  (observationKernel A C n).liftQ C.mulVecLin (fun _ hx => (observationKernel_invariant A C hx).1)

private def quotientObserverBasis := Module.finBasis ℝ (quotientState A C)

private def quotientObserverA : Matrix (Fin (Module.finrank ℝ (quotientState A C)))
    (Fin (Module.finrank ℝ (quotientState A C))) ℝ :=
  LinearMap.toMatrix (quotientObserverBasis A C) (quotientObserverBasis A C) (quotientGenerator A C)

private def quotientObserverC : Matrix (Fin p) (Fin (Module.finrank ℝ (quotientState A C))) ℝ :=
  LinearMap.toMatrix (quotientObserverBasis A C) (Pi.basisFun ℝ (Fin p)) (quotientOutput A C)

private theorem quotient_observable : observable (quotientObserverA A C) (quotientObserverC A C) := by
  let N := observationKernel A C n
  let b := quotientObserverBasis A C
  let E := quotientGenerator A C
  let H := quotientOutput A C
  let Ao := quotientObserverA A C
  let Co := quotientObserverC A C
  have hA (q : quotientState A C) : Ao *ᵥ b.equivFun q = b.equivFun (E q) :=
    LinearMap.toMatrix_mulVec_repr b b E q
  have hC (q : quotientState A C) : Co *ᵥ b.equivFun q = H q := by
    simpa only [Pi.basisFun_repr] using LinearMap.toMatrix_mulVec_repr b (Pi.basisFun ℝ (Fin p)) H q
  have hp (q : quotientState A C) (k : ℕ) : Ao ^ k *ᵥ b.equivFun q = b.equivFun ((E ^ k) q) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' Ao, ← Matrix.mulVec_mulVec, ih, hA, pow_succ' E, Module.End.mul_apply]
  have hq (v : Fin n → ℝ) (k : ℕ) : (E ^ k) (N.mkQ v) = N.mkQ (A ^ k *ᵥ v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' E, Module.End.mul_apply, ih, pow_succ' A, ← Matrix.mulVec_mulVec]
      rfl
  have hout (v : Fin n → ℝ) (k : ℕ) : outputAt Ao Co (b.equivFun (N.mkQ v)) k = outputAt A C v k := by
    rw [outputAt_eq_power, hp, hq, hC, outputAt_eq_power]
    rfl
  change observable Ao Co
  rw [observable_iff_kernel_at_dimension]
  refine bot_unique fun x hx => ?_
  let q := b.equivFun.symm x
  obtain ⟨v, hv⟩ := N.mkQ_surjective q
  have hrepr : b.equivFun (N.mkQ v) = x := by rw [hv]; exact b.equivFun.apply_symm_apply x
  have hzero : ∀ k : Fin n, outputAt A C v k = 0 := by
    intro k
    rw [← hout, hrepr]
    exact outputAt_zero_of_mem Ao Co x hx k
  have hvN := (mem_observationKernel_iff A C v n).2 hzero
  have hz : N.mkQ v = 0 := by
    rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
  change x = 0
  rw [← hrepr, hz, map_zero]

private theorem hurwitz_iff_complex_roots {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) :
    IsHurwitz F ↔ ∀ z : ℂ, (F.mulVecLin.charpoly.map Complex.ofRealHom).IsRoot z → z.re < 0 := by
  unfold IsHurwitz
  have hcp : (complexLift F).charpoly = F.mulVecLin.charpoly.map Complex.ofRealHom := by
    change (F.map Complex.ofRealHom).charpoly = _
    rw [Matrix.charpoly_map, Matrix.charpoly_mulVecLin]
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp]

private theorem observerError_charpoly (L : Matrix (Fin n) (Fin p) ℝ) :
    (A - L * C).mulVecLin.charpoly =
      (quotientGenerator A C - ((observationKernel A C n).mkQ.comp L.mulVecLin).comp
        (quotientOutput A C)).charpoly * (observerHiddenGenerator A C).charpoly := by
  let N := observationKernel A C n
  let F := (A - L * C).mulVecLin
  have hinv : N ≤ N.comap F := by
    intro x hx
    change (A - L * C) *ᵥ x ∈ N
    obtain ⟨hCx, hAx⟩ := observationKernel_invariant A C hx
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hCx, Matrix.mulVec_zero, sub_zero]
    exact hAx
  have hq : N.mapQ N F hinv = quotientGenerator A C - (N.mkQ.comp L.mulVecLin).comp (quotientOutput A C) := by
    apply LinearMap.ext
    intro q
    obtain ⟨v, rfl⟩ := N.mkQ_surjective q
    change N.mkQ ((A - L * C) *ᵥ v) = N.mkQ (A *ᵥ v) - N.mkQ (L *ᵥ (C *ᵥ v))
    rw [← map_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  have hk : F.restrict (p := N) (q := N) (fun _ hx => hinv hx) = observerHiddenGenerator A C := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (A - L * C) *ᵥ (x : Fin n → ℝ) = A *ᵥ (x : Fin n → ℝ)
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, (observationKernel_invariant A C x.property).1,
      Matrix.mulVec_zero, sub_zero]
  rw [invariant_charpoly_factor N F hinv, hq, hk]

private theorem quotient_feedback_exists :
    ∃ L : (Fin p → ℝ) →ₗ[ℝ] quotientState A C,
      ∀ z : ℂ, (((quotientGenerator A C - L.comp (quotientOutput A C)).charpoly).map Complex.ofRealHom).IsRoot z →
        z.re < 0 := by
  let b := quotientObserverBasis A C
  let Ao := quotientObserverA A C
  let Co := quotientObserverC A C
  let N := Module.finrank ℝ (quotientState A C)
  have hob : observationKernel Ao Co N = ⊥ := (observable_iff_kernel_at_dimension Ao Co).1 (quotient_observable A C)
  have hstable : ∃ L : Matrix (Fin N) (Fin p) ℝ, IsHurwitz (Ao - L * Co) := by
    by_cases hn : 0 < N
    · exact ⟨observerGramGain Ao Co (‖Ao‖ + 1), observerGram_error_hurwitz Ao Co _ hn (by linarith) hob⟩
    · letI : IsEmpty (Fin N) := ⟨fun i => by have hi := i.isLt; omega⟩
      exact ⟨0, by simp [IsHurwitz]⟩
  obtain ⟨L, hL⟩ := hstable
  let Lq := L.toLin (Pi.basisFun ℝ (Fin p)) b
  have hmat : LinearMap.toMatrix b b (quotientGenerator A C - Lq.comp (quotientOutput A C)) = Ao - L * Co := by
    rw [map_sub, LinearMap.toMatrix_comp b (Pi.basisFun ℝ (Fin p)) b, LinearMap.toMatrix_toLin]
    rfl
  refine ⟨Lq, fun z hz => ?_⟩
  apply (hurwitz_iff_complex_roots (Ao - L * Co)).1 hL z
  rwa [Matrix.charpoly_mulVecLin, ← hmat, LinearMap.charpoly_toMatrix]

/-- A Hurwitz output-injection gain exists exactly when the invisible restriction is Hurwitz.
Math Workspace anchor: h-88a35592386ffb3e. -/
theorem observer_detectable_iff_exists_hurwitz : IsDetectable A C ↔
    ∃ L : Matrix (Fin n) (Fin p) ℝ, IsHurwitz (A - L * C) := by
  constructor
  · intro hdet
    obtain ⟨Lq, hLq⟩ := quotient_feedback_exists A C
    let N := observationKernel A C n
    obtain ⟨s, hs⟩ := quotient_section N
    let L := LinearMap.toMatrix' (s.comp Lq)
    have hL : L.mulVecLin = s.comp Lq := Matrix.toLin'_toMatrix' _
    have hq : N.mkQ.comp L.mulVecLin = Lq := by
      rw [hL]
      apply LinearMap.ext
      intro y
      exact hs (Lq y)
    refine ⟨L, (hurwitz_iff_complex_roots (A - L * C)).2 fun z hz => ?_⟩
    rw [observerError_charpoly, hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hz
    exact hz.elim (fun h => hLq z h) (fun h => hdet z h)
  · rintro ⟨L, hL⟩ z hz
    apply (hurwitz_iff_complex_roots (A - L * C)).1 hL z
    rw [observerError_charpoly, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
    exact Or.inr hz

/-- A trivial observation kernel makes the plant detectable, including the zero state space.
Math Workspace anchor: h-88a35592386ffb3e. -/
theorem observer_detectable_of_observationKernel_bot (h : observationKernel A C n = ⊥) :
    IsDetectable A C := by
  apply (observer_detectable_iff_exists_hurwitz A C).2
  by_cases hn : 0 < n
  · exact ⟨observerGramGain A C (‖A‖ + 1), observerGram_error_hurwitz A C _ hn (by linarith) h⟩
  · letI : IsEmpty (Fin n) := ⟨fun i => by have hi := i.isLt; omega⟩
    exact ⟨0, by simp [IsHurwitz]⟩

end

end MathLibrary.MathematicalControl
