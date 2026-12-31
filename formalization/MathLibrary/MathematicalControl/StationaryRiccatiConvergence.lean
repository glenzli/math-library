import MathLibrary.MathematicalControl.StationaryRiccatiBalance
import MathLibrary.MathematicalControl.StationaryRiccatiMonotonicity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence of bounded constant-weight Riccati iterates

For a bound on each quadratic form, polarization of the limits on coordinate vectors
constructs the limiting matrix. Positive input weight permits the limit in the inverse.
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix
open scoped Matrix Topology

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)

private theorem continuous_controlQuadratic (x : Fin n → ℝ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => controlQuadratic M x) :=
  continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

private theorem posSemidef_of_tendsto {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hlim : Tendsto M atTop (𝓝 P)) (hsem : ∀ᶠ k in atTop, (M k).PosSemidef) : P.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · have ht : Tendsto (fun k => (M k)ᴴ) atTop (𝓝 Pᴴ) :=
      (continuous_id.matrix_conjTranspose).continuousAt.tendsto.comp hlim
    exact tendsto_nhds_unique (ht.congr' (hsem.mono fun _ hk => hk.1)) hlim
  · intro x
    have hx : Tendsto (fun k => controlQuadratic (M k) x) atTop (𝓝 (controlQuadratic P x)) :=
      (continuous_controlQuadratic x).continuousAt.tendsto.comp hlim
    have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hx
      (hsem.mono fun _ hk => by simpa only [controlQuadratic, star_trivial] using hk.dotProduct_mulVec_nonneg x)
    simpa only [star_trivial] using hh

private theorem controlQuadratic_stdBasis_sub (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (i j : Fin n) :
    M i j = (controlQuadratic M (Pi.single i 1 + Pi.single j 1) -
      controlQuadratic M (Pi.single i 1) - controlQuadratic M (Pi.single j 1)) / 2 := by
  have ht : Mᵀ = M := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  have hij : M j i = M i j := congrFun (congrFun ht i) j
  simp only [controlQuadratic, Matrix.mulVec_add, Matrix.mulVec_single_one, dotProduct_add, add_dotProduct,
    single_dotProduct, one_mul, Matrix.col_apply, hij]
  ring

private theorem tendsto_matrix_mul {d e f : Type*} [Fintype e]
    {X : ℕ → Matrix d e ℝ} {Y : ℕ → Matrix e f ℝ} {x : Matrix d e ℝ} {y : Matrix e f ℝ}
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun k => X k * Y k) atTop (𝓝 (x * y)) := by
  have hc : Continuous (fun p : Matrix d e ℝ × Matrix e f ℝ => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact hc.continuousAt.tendsto.comp (hx.prodMk_nhds hy)

private theorem stationaryRiccati_tendsto_step {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hlim : Tendsto M atTop (𝓝 P)) (hR : R.PosDef) (hP : P.PosSemidef) :
    Tendsto (fun k => riccatiStep A B Q R (M k)) atTop (𝓝 (riccatiStep A B Q R P)) := by
  let S := riccatiInputWeight B R P
  have hS_cont : Continuous (fun Z : Matrix (Fin n) (Fin n) ℝ => riccatiInputWeight B R Z) := by
    unfold riccatiInputWeight
    exact continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hS : Tendsto (fun k => riccatiInputWeight B R (M k)) atTop (𝓝 S) :=
    hS_cont.continuousAt.tendsto.comp hlim
  have hdet : S.det ≠ 0 := (riccatiInputWeight_posDef B hR hP).det_pos.ne'
  have hinv : Tendsto (fun k => (riccatiInputWeight B R (M k))⁻¹) atTop (𝓝 (S⁻¹)) :=
    (continuousAt_matrix_inv S (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).tendsto.comp hS
  have hcross_cont : Continuous (fun Z : Matrix (Fin n) (Fin n) ℝ => Bᵀ * Z * A) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hcross := hcross_cont.continuousAt.tendsto.comp hlim
  have hK : Tendsto (fun k => riccatiFeedback A B R (M k)) atTop (𝓝 (riccatiFeedback A B R P)) :=
    tendsto_matrix_mul hinv hcross
  have hKt := (continuous_id.matrix_transpose).continuousAt.tendsto.comp hK
  have hstate_cont : Continuous (fun Z : Matrix (Fin n) (Fin n) ℝ => Q + Aᵀ * Z * A) :=
    continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  exact (hstate_cont.continuousAt.tendsto.comp hlim).sub (tendsto_matrix_mul (tendsto_matrix_mul hKt hS) hK)

/-- Bounded quadratic forms force matrix convergence to a fixed point that dominates the state weight.
Math Workspace anchor: h-16f9d1a82b7231fc. -/
theorem stationaryRiccatiIterate_converges_of_bounded (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hbound : ∀ x, BddAbove (Set.range fun k => controlQuadratic (stationaryRiccatiIterate A B Q R k) x)) :
    ∃ P, Tendsto (stationaryRiccatiIterate A B Q R) atTop (𝓝 P) ∧
      (P - Q).PosSemidef ∧ P.PosSemidef ∧ IsStationaryRiccati A B Q P R := by
  let M := stationaryRiccatiIterate A B Q R
  let qlim (x : Fin n → ℝ) := ⨆ k, controlQuadratic (M k) x
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (qlim (Pi.single i 1 + Pi.single j 1) - qlim (Pi.single i 1) - qlim (Pi.single j 1)) / 2
  have hql (x : Fin n → ℝ) : Tendsto (fun k => controlQuadratic (M k) x) atTop (𝓝 (qlim x)) := by
    apply tendsto_atTop_ciSup _ (hbound x)
    intro k l hkl
    have hm := (stationaryRiccatiIterate_sub_posSemidef A B Q R hQ hR hkl).dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hm
    exact sub_nonneg.mp hm
  have hp (k : ℕ) : (M k).PosSemidef := stationaryRiccatiIterate_posSemidef A B Q R k hQ hR
  have hlim : Tendsto M atTop (𝓝 P) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    have hx := ((((hql (Pi.single i 1 + Pi.single j 1)).sub (hql (Pi.single i 1))).sub
      (hql (Pi.single j 1))).div_const 2)
    apply hx.congr'
    filter_upwards with k
    exact (controlQuadratic_stdBasis_sub (M k) (hp k).1 i j).symm
  have hP : P.PosSemidef := posSemidef_of_tendsto hlim (Filter.Eventually.of_forall hp)
  have h₁ : M 1 = Q := by simp [M, stationaryRiccatiIterate, riccatiStep, riccatiFeedback]
  have hd : (P - Q).PosSemidef := by
    apply posSemidef_of_tendsto (hlim.sub tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [← h₁]
    exact stationaryRiccatiIterate_sub_posSemidef A B Q R hQ hR hk
  have hshift : Tendsto (fun k : ℕ => M (k + 1)) atTop (𝓝 P) := hlim.comp (tendsto_add_atTop_nat 1)
  exact ⟨P, hlim, hd, hP, tendsto_nhds_unique hshift (stationaryRiccati_tendsto_step A B Q R hlim hR hP)⟩

end

end MathLibrary.MathematicalControl
