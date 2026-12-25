import MathLibrary.LinearAlgebra.PrincipalAngles
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Alternating projections and optimal relaxation

The results concern actual orthogonal projections on finite-dimensional real inner
product spaces, their affine iteration, and relaxation of a complete projection round.
-/

open AffineSubspace EuclideanGeometry Filter Set
open scoped NNReal Topology RealInnerProductSpace

namespace MathLibrary.LinearAlgebra.AlternatingProjections

noncomputable section

section Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One complete round, projecting first onto `V` and then onto `U`. -/
def round (U V : Submodule ℝ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    H →L[ℝ] H := U.starProjection * V.starProjection

private theorem projection_mul_of_ge [CompleteSpace H] {U V : Submodule ℝ H}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U ≤ V) :
    V.starProjection * U.starProjection = U.starProjection := by
  have hUV : U.starProjection * V.starProjection = U.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le h
  simpa only [star_mul, (isSelfAdjoint_starProjection U).star_eq,
    (isSelfAdjoint_starProjection V).star_eq] using congrArg star hUV

section CStar

variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]

private theorem norm_self_adjoint_pow {T : R} (hT : IsSelfAdjoint T) {m : ℕ} (hm : 0 < m) :
    ‖T^m‖ = ‖T‖^m := by
  rcases eq_zero_or_norm_pos T with rfl | hTpos
  · simp [hm.ne']
  let k := 2^m - m
  have hmk : m+k = 2^m := Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  apply le_antisymm (norm_pow_le' T hm)
  refine le_of_mul_le_mul_right ?_ (pow_pos hTpos k)
  calc
    ‖T‖^m * ‖T‖^k = ‖T^(m+k)‖ := by rw [hmk, hT.norm_pow_two_pow, ← hmk, pow_add]
    _ ≤ ‖T^m‖ * ‖T‖^k := by
      rw [pow_add]
      letI : Nontrivial R := nontrivial_of_ne T 0 (norm_pos_iff.mp hTpos)
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le T k) (norm_nonneg _))

omit [StarRing R] [CStarRing R] in
private theorem product_power_form {P Q : R} (hP : IsIdempotentElem P) (m : ℕ) :
    (P*Q)^(m+1) = (P*Q*P)^m * (P*Q) := by
  let F := P*Q
  let K := P*Q*P
  have h : K*F = F*F := by
    change P*Q*P*(P*Q) = P*Q*(P*Q)
    calc
      _ = P*Q*(P*P)*Q := by noncomm_ring
      _ = _ := by rw [hP.eq]; noncomm_ring
  change F^(m+1) = K^m * F
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ F (m+1), ih, mul_assoc, ← h, ← mul_assoc, ← pow_succ]

private theorem norm_projection_product_pow {P Q : R} (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) (hPs : IsSelfAdjoint P) (hQs : IsSelfAdjoint Q) (m : ℕ) :
    ‖(P*Q)^(m+1)‖ = ‖P*Q‖^(2*m+1) := by
  let F := P*Q
  let K := P*Q*P
  have hKs : IsSelfAdjoint K := by
    show star (P*Q*P) = P*Q*P
    rw [star_mul, star_mul, hPs.star_eq, hQs.star_eq, mul_assoc]
  have hFK : F * star F = K := by
    change P*Q * star (P*Q) = P*Q*P
    rw [star_mul, hPs.star_eq, hQs.star_eq]
    calc
      _ = P*(Q*Q)*P := by noncomm_ring
      _ = _ := by rw [hQ.eq]
  have hNorm : ‖K‖ = ‖F‖^2 := by
    rw [← hFK, CStarRing.norm_self_mul_star, pow_two]
  have hProd : F^(m+1) * star (F^(m+1)) = K^(2*m+1) := by
    change (P*Q)^(m+1) * star ((P*Q)^(m+1)) = _
    rw [product_power_form hP, star_mul, star_pow, hKs.star_eq]
    change K^m * F * (star F * K^m) = _
    calc
      _ = K^m * (F * star F) * K^m := by noncomm_ring
      _ = _ := by rw [hFK, ← pow_succ, ← pow_add]; congr 1; omega
  change ‖F^(m+1)‖ = ‖F‖^(2*m+1)
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp
  rw [pow_two ‖F^(m+1)‖, ← CStarRing.norm_self_mul_star, hProd,
    norm_self_adjoint_pow hKs (by omega), hNorm, ← pow_mul, ← pow_mul]
  congr 1
  omega

end CStar

section Powers

variable [FiniteDimensional ℝ H]
variable (U V : Submodule ℝ H)

private theorem projection_difference_idempotent {S T : Submodule ℝ H} (h : S ≤ T) :
    IsIdempotentElem (T.starProjection - S.starProjection) := by
  have hST : S.starProjection * T.starProjection = S.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le h
  change (T.starProjection - S.starProjection) * (T.starProjection - S.starProjection) = _
  rw [sub_mul, mul_sub, mul_sub, T.isIdempotentElem_starProjection.eq,
    S.isIdempotentElem_starProjection.eq, hST, projection_mul_of_ge h, sub_self, sub_zero]

private theorem projection_difference_self_adjoint {S T : Submodule ℝ H} :
    IsSelfAdjoint (T.starProjection - S.starProjection) :=
  (isSelfAdjoint_starProjection T).sub (isSelfAdjoint_starProjection S)

/-- The norm of one round after subtracting the common orthogonal projection. -/
def error_radius : ℝ := ‖round U V - (U ⊓ V).starProjection‖

private theorem projected_product_difference :
    let P := U.starProjection - (U ⊓ V).starProjection
    let Q := V.starProjection - (U ⊓ V).starProjection
    P*Q = round U V - (U ⊓ V).starProjection := by
  have hCV : (U ⊓ V).starProjection * V.starProjection = (U ⊓ V).starProjection :=
    Submodule.starProjection_comp_starProjection_of_le inf_le_right
  dsimp only
  rw [sub_mul, mul_sub, mul_sub, projection_mul_of_ge (inf_le_left : U ⊓ V ≤ U), hCV,
    (U ⊓ V).isIdempotentElem_starProjection.eq, sub_self, sub_zero]
  rfl

/-- Subtracting the common projection commutes with taking any positive power of
one complete round. -/
theorem round_power_sub_projection (m : ℕ) (hm : 0 < m) :
    round U V ^ m - (U ⊓ V).starProjection =
      (round U V - (U ⊓ V).starProjection)^m := by
  let A := round U V
  let C := (U ⊓ V).starProjection
  let F := A - C
  have hAC : A*C = C := by
    change (U.starProjection * V.starProjection) * (U ⊓ V).starProjection = _
    rw [mul_assoc, projection_mul_of_ge (inf_le_right : U ⊓ V ≤ V),
      projection_mul_of_ge (inf_le_left : U ⊓ V ≤ U)]
  have hCA : C*A = C := by
    have hCU : C * U.starProjection = C := Submodule.starProjection_comp_starProjection_of_le
      (inf_le_left : U ⊓ V ≤ U)
    have hCV : C * V.starProjection = C := Submodule.starProjection_comp_starProjection_of_le
      (inf_le_right : U ⊓ V ≤ V)
    change (U ⊓ V).starProjection * (U.starProjection * V.starProjection) = _
    rw [← mul_assoc, hCU, hCV]
  have hCC : C*C = C := (U ⊓ V).isIdempotentElem_starProjection.eq
  have hFC : F*C = 0 := by rw [show F = A - C from rfl, sub_mul, hAC, hCC, sub_self]
  have hCF : C*F = 0 := by rw [show F = A - C from rfl, mul_sub, hCA, hCC, sub_self]
  have happ (k : ℕ) : A^(k+1) = F^(k+1) + C := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      have hFpot : F^(k+1)*C = 0 := by rw [pow_succ, mul_assoc, hFC, mul_zero]
      calc
        A^(k+1+1) = (F^(k+1)+C)*(F+C) := by
          rw [pow_succ A, ih, show F + C = A by simp [F]]
        _ = F^(k+1+1) + C := by
          rw [add_mul, mul_add, mul_add, hFpot, hCF, hCC, add_zero, zero_add,
            ← pow_succ F (k+1)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change A^(k+1) - C = F^(k+1)
  rw [happ, add_sub_cancel_right]

/-- The exact ambient operator-norm error from the actual one-round norm. -/
theorem round_power_norm_error (m : ℕ) (hm : 0 < m) :
    ‖round U V ^ m - (U ⊓ V).starProjection‖ = error_radius U V ^ (2*m-1) := by
  let C := U ⊓ V
  let P := U.starProjection - C.starProjection
  let Q := V.starProjection - C.starProjection
  have hPQ : P*Q = round U V - C.starProjection := projected_product_difference U V
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [round_power_sub_projection U V _ hm, error_radius, ← hPQ]
  rw [show 2*(k+1)-1 = 2*k+1 by omega]
  exact norm_projection_product_pow
    (projection_difference_idempotent (inf_le_left : C ≤ U))
    (projection_difference_idempotent (inf_le_right : C ≤ V))
    projection_difference_self_adjoint projection_difference_self_adjoint k

set_option backward.isDefEq.respectTransparency false in
private theorem norm_restriction_eq_projection (T : H →L[ℝ] H) :
    ‖T.comp U.subtypeL‖ = ‖T * U.starProjection‖ := by
  let L := T.comp U.subtypeL
  have hComp : L.comp U.orthogonalProjection = T * U.starProjection := rfl
  have hRestrict : (T * U.starProjection).comp U.subtypeL = L := by
    ext x
    change T (U.starProjection (x : H)) = T (x : H)
    rw [U.starProjection_mem_subspace_eq_self]
  apply le_antisymm
  · calc
      ‖L‖ = ‖(T * U.starProjection).comp U.subtypeL‖ := congrArg norm hRestrict.symm
      _ ≤ ‖T * U.starProjection‖ * ‖U.subtypeL‖ := (T * U.starProjection).opNorm_comp_le U.subtypeL
      _ ≤ ‖T * U.starProjection‖ := mul_le_of_le_one_right (norm_nonneg _) U.norm_subtypeL_le
  · calc
      ‖T * U.starProjection‖ = ‖L.comp U.orthogonalProjection‖ := congrArg norm hComp.symm
      _ ≤ ‖L‖ * ‖U.orthogonalProjection‖ := L.opNorm_comp_le U.orthogonalProjection
      _ ≤ ‖L‖ := mul_le_of_le_one_right (norm_nonneg L) U.orthogonalProjection_norm_le

set_option backward.isDefEq.respectTransparency false in
/-- The error restricted to initial values in `U` takes the even power of the
one-round radius. -/
theorem round_power_norm_error_on_left (m : ℕ) (hm : 0 < m) :
    ‖(round U V ^ m - (U ⊓ V).starProjection).comp U.subtypeL‖ = error_radius U V ^ (2*m) := by
  let C := U ⊓ V
  let P := U.starProjection - C.starProjection
  let Q := V.starProjection - C.starProjection
  let F := P * Q
  let K := P * Q * P
  have hPQ : P * Q = round U V - C.starProjection := projected_product_difference U V
  have hQU : Q * C.starProjection = 0 := by
    change (V.starProjection - C.starProjection) * C.starProjection = 0
    rw [sub_mul, projection_mul_of_ge (inf_le_right : C ≤ V),
      C.isIdempotentElem_starProjection.eq, sub_self]
  have hFK : F * U.starProjection = K := by
    change P * Q * U.starProjection = P * Q * (U.starProjection - C.starProjection)
    rw [mul_sub (P*Q) U.starProjection C.starProjection, mul_assoc P Q C.starProjection,
      hQU, mul_zero, sub_zero]
  have hKs : IsSelfAdjoint K := by
    have hPs : IsSelfAdjoint P := projection_difference_self_adjoint
    have hQs : IsSelfAdjoint Q := projection_difference_self_adjoint
    show star (P*Q*P) = P*Q*P
    rw [star_mul, star_mul, hPs.star_eq, hQs.star_eq, mul_assoc]
  have hFstar : F * star F = K := by
    have hPs : IsSelfAdjoint P := projection_difference_self_adjoint
    have hQs : IsSelfAdjoint Q := projection_difference_self_adjoint
    have hQQ : Q * Q = Q := (projection_difference_idempotent (inf_le_right : C ≤ V)).eq
    change P * Q * star (P * Q) = P * Q * P
    rw [star_mul, hPs.star_eq, hQs.star_eq, ← mul_assoc, mul_assoc P Q Q, hQQ]
  have hNorm : ‖K‖ = ‖F‖^2 := by
    rw [← hFstar, CStarRing.norm_self_mul_star (x := F), pow_two]
  have hFPow : F^m * U.starProjection = K^m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    change (P*Q)^(k+1) * U.starProjection = _
    rw [product_power_form (projection_difference_idempotent (inf_le_left : C ≤ U))]
    change K^k * F * U.starProjection = _
    rw [mul_assoc, hFK, ← pow_succ]
  rw [norm_restriction_eq_projection U, round_power_sub_projection U V m hm, error_radius, ← hPQ]
  change ‖F^m * U.starProjection‖ = ‖F‖^(2*m)
  rw [hFPow, norm_self_adjoint_pow hKs hm, hNorm, ← pow_mul]

/-- Operator-norm convergence follows from a strict one-round radius bound. -/
theorem round_tendsto_projection_of_radius_lt_one (hρ : error_radius U V < 1) :
    Tendsto (fun m : ℕ => round U V ^ m) atTop (𝓝 (U ⊓ V).starProjection) := by
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hρ
  have h' : Tendsto (fun m : ℕ => (round U V - (U ⊓ V).starProjection)^m +
      (U ⊓ V).starProjection) atTop (𝓝 (U ⊓ V).starProjection) := by
    simpa only [zero_add] using h.add (tendsto_const_nhds (x := (U ⊓ V).starProjection))
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  exact (eq_add_of_sub_eq (round_power_sub_projection U V m hm)).symm

end Powers

end Algebra

section Affine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The alternating iteration of the actual orthogonal affine projections. -/
def affine_iterates (U V : AffineSubspace ℝ H) [Nonempty U] [Nonempty V] (x : H) : ℕ → H
  | 0 => x
  | m+1 => orthogonalProjection U (orthogonalProjection V (affine_iterates U V x m))

/-- The smallest displacement of an ordered pair in the two affine subspaces. -/
def affine_gap (U V : AffineSubspace ℝ H) (u₀ v₀ : H) : H :=
  (U.direction ⊔ V.direction)ᗮ.starProjection (v₀-u₀)

/-- A nearest pair realizes the perpendicular displacement, and every nearest pair
is a simultaneous translation of it in the common direction. -/
theorem exists_affine_closest_pair {U V : AffineSubspace ℝ H} {u₀ v₀ : H}
    (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ V) :
    ∃ u ∈ U, ∃ v ∈ V, v-u = affine_gap U V u₀ v₀ ∧
      (∀ x ∈ U, ∀ y ∈ V, ‖affine_gap U V u₀ v₀‖ ≤ ‖y-x‖) ∧
      (∀ x ∈ U, ∀ y ∈ V, ‖y-x‖ = ‖affine_gap U V u₀ v₀‖ ↔
        ∃ c ∈ U.direction ⊓ V.direction, x = u+c ∧ y = v+c) := by
  let W := U.direction ⊔ V.direction
  let q := v₀-u₀
  let w := affine_gap U V u₀ v₀
  have hW : W.starProjection q ∈ W := W.starProjection_apply_mem q
  obtain ⟨a, ha, b, hb, hq⟩ := Submodule.mem_sup.mp hW
  let u := u₀+a
  let v := v₀-b
  have hu : u ∈ U := by
    simpa only [u, vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction ha hu₀
  have hv : v ∈ V := by
    simpa only [v, vadd_eq_add, sub_eq_add_neg, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (V.direction.neg_mem hb) hv₀
  have hw : v-u = w := by
    change v-u = Wᗮ.starProjection q
    rw [Submodule.starProjection_orthogonal, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ← hq]
    dsimp [u, v, q]
    abel
  have hwmem : w ∈ Wᗮ := Wᗮ.starProjection_apply_mem q
  have hPyth {x y : H} (hx : x ∈ U) (hy : y ∈ V) :
      ‖y-x‖^2 = ‖y-x-w‖^2 + ‖w‖^2 := by
    have hd : y-x-w ∈ W := by
      rw [← hw, show y-x-(v-u) = (y-v)-(x-u) by abel]
      exact W.sub_mem ((show V.direction ≤ W from le_sup_right) (V.vsub_mem_direction hy hv))
        ((show U.direction ≤ W from le_sup_left) (U.vsub_mem_direction hx hu))
    have hi := (W.mem_orthogonal w).mp hwmem _ hd
    simpa only [sub_add_cancel, pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y-x-w) w hi
  refine ⟨u, hu, v, hv, hw, ?_, ?_⟩
  · intro x hx y hy
    have h := hPyth hx hy
    nlinarith [norm_nonneg w, norm_nonneg (y-x), sq_nonneg ‖y-x-w‖]
  · intro x hx y hy
    constructor
    · intro h
      change ‖y-x‖ = ‖w‖ at h
      have hsq := hPyth hx hy
      have hzero : y-x-w = 0 := by
        apply norm_eq_zero.mp
        rw [h] at hsq
        nlinarith [norm_nonneg (y-x-w)]
      have hShift : y-v = x-u := by
        rw [← hw] at hzero
        have h' := sub_eq_zero.mp hzero
        calc
          y-v = (y-x)-(v-u)+(x-u) := by abel
          _ = x-u := by rw [h', sub_self, zero_add]
      refine ⟨x-u, ⟨U.vsub_mem_direction hx hu, ?_⟩, by abel, ?_⟩
      · rw [← hShift]
        exact V.vsub_mem_direction hy hv
      · rw [← hShift]
        abel
    · rintro ⟨c, _, rfl, rfl⟩
      rw [add_sub_add_right_eq_sub, hw]

/-- Center an affine projection at a nearest pair displacement perpendicular to
its direction. -/
theorem affine_projection_center {S : AffineSubspace ℝ H} [Nonempty S] {p q : H}
    (hq : q ∈ S) (hpq : p-q ∈ S.directionᗮ) (x : H) :
    (orthogonalProjection S x : H) = q + S.direction.starProjection (x-p) := by
  rw [orthogonalProjection_apply_mem _ hq]
  change S.direction.starProjection (x-q) + q = _
  have hZero : S.direction.starProjection (p-q) = 0 := by
    apply Submodule.eq_starProjection_of_mem_orthogonal S.direction.zero_mem
    simpa only [sub_zero] using hpq
  rw [show x-q = (x-p)+(p-q) by abel, map_add, hZero, add_zero, add_comm]

/-- The linear part of the alternating affine iteration is the actual composition
of the two orthogonal projections onto the direction subspaces. -/
theorem affine_iterates_formula {U V : AffineSubspace ℝ H} [Nonempty U] [Nonempty V]
    {u v : H} (hu : u ∈ U) (hv : v ∈ V) (h : v-u ∈ (U.direction ⊔ V.direction)ᗮ)
    (x : H) (m : ℕ) :
    affine_iterates U V x m = u + ((U.direction.starProjection * V.direction.starProjection)^m) (x-u) := by
  have hU : v-u ∈ U.directionᗮ := Submodule.orthogonal_le le_sup_left h
  have hV : u-v ∈ V.directionᗮ := by
    rw [← neg_sub]
    exact V.directionᗮ.neg_mem (Submodule.orthogonal_le le_sup_right h)
  let F := U.direction.starProjection * V.direction.starProjection
  induction m with
  | zero => simp [affine_iterates]
  | succ m ih =>
    change (orthogonalProjection U (orthogonalProjection V (affine_iterates U V x m)) : H) =
      u + (F^(m+1)) (x-u)
    rw [affine_projection_center hu hU, affine_projection_center hv hV, add_sub_cancel_left, ih,
      add_sub_cancel_left, pow_succ', ContinuousLinearMap.mul_apply]
    rfl

/-- At a point common to two affine subspaces, their affine intersection uses the
orthogonal projection onto the common direction. -/
theorem affine_intersection_projection {U V : AffineSubspace ℝ H}
    [Nonempty ↥(U ⊓ V : AffineSubspace ℝ H)]
    {u : H} (hu : u ∈ U) (hv : u ∈ V) (x : H) :
    (orthogonalProjection (U ⊓ V) x : H) = u + (U.direction ⊓ V.direction).starProjection (x-u) := by
  rw [orthogonalProjection_apply_mem _ ((AffineSubspace.mem_inf_iff _ _ _).mpr ⟨hu,hv⟩)]
  change (U ⊓ V).direction.starProjection (x-u) + u = _
  rw [AffineSubspace.direction_inf_of_mem hu hv, add_comm]

end Affine

section Relaxation

/-- The optimal real parameter for an interval of positive residual eigenvalues. -/
def best_parameter (a b : ℝ) : ℝ := 2 / (a+b)

/-- The one-round optimal contraction factor associated with the interval. -/
def best_factor (a b : ℝ) : ℝ := (b-a) / (a+b)

private theorem interval_abs_bound {a b w x : ℝ} (hx : x ∈ Icc a b) :
    |1-w*x| ≤ max |1-w*a| |1-w*b| := by
  let M := max |1-w*a| |1-w*b|
  have ha := abs_le.mp (show |1-w*a| ≤ M from le_max_left _ _)
  have hb := abs_le.mp (show |1-w*b| ≤ M from le_max_right _ _)
  apply abs_le.mpr
  rcases le_or_gt 0 w with hw | hw
  · exact ⟨hb.1.trans (by linarith [mul_le_mul_of_nonneg_left hx.2 hw]),
      (show 1-w*x ≤ 1-w*a by linarith [mul_le_mul_of_nonneg_left hx.1 hw]).trans ha.2⟩
  · exact ⟨ha.1.trans (by linarith [mul_le_mul_of_nonpos_left hx.1 hw.le]),
      (show 1-w*x ≤ 1-w*b by linarith [mul_le_mul_of_nonpos_left hx.2 hw.le]).trans hb.2⟩

/-- The optimal parameter balances the signed multipliers of the two extremal
residual eigenvalues. -/
theorem best_parameter_multipliers {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 - best_parameter a b * a = best_factor a b ∧
      1 - best_parameter a b * b = -best_factor a b := by
  have hsum : a+b ≠ 0 := (add_pos ha (ha.trans_le hab)).ne'
  constructor <;> dsimp only [best_parameter, best_factor] <;> field_simp [hsum] <;> ring

private theorem best_factor_le_endpoints {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (w : ℝ) :
    best_factor a b ≤ max |1-w*a| |1-w*b| := by
  let M := max |1-w*a| |1-w*b|
  have hb := ha.trans_le hab
  have hsum : 0 < a+b := add_pos ha hb
  apply (div_le_iff₀ hsum).mpr
  calc
    b-a = |b*(1-w*a)-a*(1-w*b)| := by
      rw [show b*(1-w*a)-a*(1-w*b) = b-a by ring, abs_of_nonneg (sub_nonneg.mpr hab)]
    _ ≤ |b*(1-w*a)|+|a*(1-w*b)| := abs_sub _ _
    _ = b*|1-w*a|+a*|1-w*b| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ ≤ b*M+a*M := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le)
    _ = M*(a+b) := by ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
/-- The pointwise coordinate bound for a diagonal operator in an orthonormal basis. -/
private theorem norm_le_of_diagonal_coordinates {ι : Type*} [Fintype ι]
    (basis : OrthonormalBasis ι ℝ H) (T : H →L[ℝ] H) (d : ι → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hBounds : ∀ i, |d i| ≤ M)
    (hCoords : ∀ x i, basis.repr (T x) i = d i * basis.repr x i) : ‖T‖ ≤ M := by
  have hNormSq (x : H) : ‖x‖^2 = ∑ i, (basis.repr x i)^2 := by
    rw [← basis.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
  apply T.opNorm_le_bound hM
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [mul_pow, hNormSq (T x), hNormSq x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hCoords, mul_pow, ← sq_abs (d i)]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hM).mpr (hBounds i)) (sq_nonneg _)

omit [FiniteDimensional ℝ H] in
private theorem coordinates_of_diagonal_basis {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ H)
    (T : H →L[ℝ] H) (d : ι → ℝ) (h : ∀ i, T (basis i) = d i • basis i) (x : H) (i : ι) :
    basis.repr (T x) i = d i * basis.repr x i := by
  classical
  have hExpand : T x = ∑ j, (basis.repr x j * d j) • basis j := by
    conv_lhs => rw [← basis.sum_repr x]
    simp only [map_sum, map_smul, h, smul_smul]
  rw [basis.repr_apply_apply, hExpand, inner_sum]
  simp only [real_inner_smul_right, orthonormal_iff_ite.mp basis.orthonormal]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    rw [if_neg hj.symm, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

/-- An affine polynomial in a symmetric operator has operator norm equal to the
larger absolute value at its two actual extremal eigenvalues. -/
theorem relaxed_norm_eq_extrema (D : H →L[ℝ] H) (hD : D.toLinearMap.IsSymmetric) {a b : ℝ}
    (hRange : ∀ i : Fin (Module.finrank ℝ H), hD.eigenvalues rfl i ∈ Icc a b)
    (hLow : ∃ i : Fin (Module.finrank ℝ H), hD.eigenvalues rfl i = a)
    (hHigh : ∃ i : Fin (Module.finrank ℝ H), hD.eigenvalues rfl i = b) (w : ℝ) :
    ‖(1 : H →L[ℝ] H) - w • D‖ = max |1-w*a| |1-w*b| := by
  let basis := hD.eigenvectorBasis rfl
  let values := hD.eigenvalues rfl
  let R : H →L[ℝ] H := 1-w • D
  let M := max |1-w*a| |1-w*b|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hCoord (x : H) (i : Fin (Module.finrank ℝ H)) :
      basis.repr (R x) i = (1-w*values i)*basis.repr x i := by
    change basis.repr (x-w • D x) i = _
    have hDCoord : basis.repr (D x) i = values i * basis.repr x i :=
      hD.eigenvectorBasis_apply_self_apply rfl x i
    simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hDCoord]
    ring
  have hMultiplier (i : Fin (Module.finrank ℝ H)) : |1-w*values i| ≤ M := interval_abs_bound (hRange i)
  apply le_antisymm
  · exact norm_le_of_diagonal_coordinates basis R _ hM hMultiplier hCoord
  · have hBelow (i : Fin (Module.finrank ℝ H)) : |1-w*values i| ≤ ‖R‖ := by
      have hR : R (basis i) = (1-w*values i) • basis i := by
        change basis i-w • D (basis i) = _
        have hT : D (basis i) = values i • basis i := hD.apply_eigenvectorBasis rfl i
        rw [hT, smul_smul, sub_smul, one_smul]
      have h := R.le_opNorm (basis i)
      rw [hR, norm_smul, basis.orthonormal.norm_eq_one i, mul_one, mul_one, Real.norm_eq_abs] at h
      exact h
    obtain ⟨i, hI⟩ := hLow
    obtain ⟨j, hJ⟩ := hHigh
    exact max_le (by simpa only [values, hI] using hBelow i) (by simpa only [values, hJ] using hBelow j)

/-- The optimal parameter attains the displayed operator norm, and every real
parameter gives at least that norm. -/
theorem optimal_relaxation (D : H →L[ℝ] H) (hD : D.toLinearMap.IsSymmetric) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hRange : ∀ i : Fin (Module.finrank ℝ H), hD.eigenvalues rfl i ∈ Icc a b)
    (hLow : ∃ i : Fin (Module.finrank ℝ H), hD.eigenvalues rfl i = a)
    (hHigh : ∃ i : Fin (Module.finrank ℝ H), hD.eigenvalues rfl i = b) :
    ‖(1 : H →L[ℝ] H) - best_parameter a b • D‖ = best_factor a b ∧
      ∀ w : ℝ, best_factor a b ≤ ‖(1 : H →L[ℝ] H) - w • D‖ := by
  have he := best_parameter_multipliers ha hab
  have hq : 0 ≤ best_factor a b := div_nonneg (sub_nonneg.mpr hab) (add_nonneg ha.le (ha.le.trans hab))
  constructor
  · rw [relaxed_norm_eq_extrema D hD hRange hLow hHigh, he.1, he.2, abs_neg, abs_of_nonneg hq, max_self]
  · intro w
    rw [relaxed_norm_eq_extrema D hD hRange hLow hHigh]
    exact best_factor_le_endpoints ha hab w

end Relaxation

section Residual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable (U V : Submodule ℝ H)

/-- The noncommon part of the first space. -/
def active_subspace : Submodule ℝ H := U ⊓ (U ⊓ V)ᗮ

private theorem product_preserves_active (x : active_subspace U V) :
    (U.starProjection * V.starProjection) (x : H) ∈ active_subspace U V := by
  refine ⟨U.starProjection_apply_mem _, ?_⟩
  apply ((U ⊓ V).mem_orthogonal _).mpr
  intro c hc
  change ⟪c, U.starProjection (V.starProjection (x : H))⟫ = 0
  rw [← U.inner_starProjection_left_eq_right,
    U.starProjection_eq_self_iff.mpr hc.1, ← V.inner_starProjection_left_eq_right,
    V.starProjection_eq_self_iff.mpr hc.2]
  exact ((U ⊓ V).mem_orthogonal _).mp x.property.2 c hc

/-- Restriction of the unrelaxed round to the noncommon part of `U`. -/
def active_round : active_subspace U V →L[ℝ] active_subspace U V :=
  (active_subspace U V).orthogonalProjection.comp
    ((U.starProjection * V.starProjection).comp (active_subspace U V).subtypeL)

/-- The actual residual operator between the two subspaces. -/
def residual : active_subspace U V →L[ℝ] active_subspace U V := 1 - active_round U V

private theorem active_round_apply (x : active_subspace U V) :
    ((active_round U V x : active_subspace U V) : H) = U.starProjection (V.starProjection (x : H)) :=
  (active_subspace U V).starProjection_eq_self_iff.mpr (product_preserves_active U V x)

private theorem active_round_is_symmetric : (active_round U V).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪((active_round U V x : active_subspace U V) : H), (y : H)⟫ =
    ⟪(x : H), ((active_round U V y : active_subspace U V) : H)⟫
  rw [active_round_apply, active_round_apply, U.inner_starProjection_left_eq_right,
    U.starProjection_eq_self_iff.mpr y.property.1, V.inner_starProjection_left_eq_right,
    ← U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr x.property.1]

/-- The residual on the noncommon part of the first space is symmetric. -/
theorem residual_is_symmetric : (residual U V).toLinearMap.IsSymmetric := by
  exact LinearMap.IsSymmetric.id.sub (active_round_is_symmetric U V)

/-- Its quadratic form is the decrease in squared norm caused by projecting onto `V`. -/
theorem residual_quadratic_form (x : active_subspace U V) :
    ⟪residual U V x, x⟫ = ‖x‖^2 - ‖V.starProjection (x : H)‖^2 := by
  change ⟪(x : H) - ((active_round U V x : active_subspace U V) : H), (x : H)⟫ = _
  rw [inner_sub_left, real_inner_self_eq_norm_sq, active_round_apply,
    U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr x.property.1]
  have h := V.re_inner_starProjection_eq_normSq (x : H)
  exact congrArg (fun r : ℝ => ‖(x : H)‖^2-r) h

/-- Nonzero residual directions have strictly positive quadratic form. -/
theorem residual_quadratic_pos (x : active_subspace U V) (hx : x ≠ 0) :
    0 < ⟪residual U V x, x⟫ := by
  have hxV : (x : H) ∉ V := by
    intro hV
    have hin : (x : H) ∈ U ⊓ V := ⟨x.property.1,hV⟩
    have h := ((U ⊓ V).mem_orthogonal (x : H)).mp x.property.2 _ hin
    rw [inner_self_eq_zero] at h
    exact hx (Subtype.ext h)
  have hNorm : ‖V.starProjection (x : H)‖ < ‖(x : H)‖ :=
    lt_of_le_of_ne (V.norm_starProjection_apply_le _) (fun h => hxV ((V.mem_iff_norm_starProjection _).mpr h))
  rw [residual_quadratic_form]
  change 0 < ‖(x : H)‖^2 - ‖V.starProjection (x : H)‖^2
  exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hNorm)

/-- Every residual eigenvalue is in `(0,1]`, including the eigenvalue one on an
unpaired direction of `U`. -/
theorem residual_eigenvalue_mem (i : Fin (Module.finrank ℝ (active_subspace U V))) :
    (residual_is_symmetric U V).eigenvalues rfl i ∈ Ioc 0 1 := by
  let h := residual_is_symmetric U V
  let basis := h.eigenvectorBasis rfl
  let e := h.eigenvalues rfl i
  have hB : residual U V (basis i) = e • basis i := h.apply_eigenvectorBasis rfl i
  have hNorm : ‖basis i‖ = 1 := basis.orthonormal.norm_eq_one i
  have hPos := residual_quadratic_pos U V (basis i) (basis.orthonormal.ne_zero i)
  have hQuad := residual_quadratic_form U V (basis i)
  rw [hB, real_inner_smul_left, real_inner_self_eq_norm_sq, hNorm, one_pow, mul_one] at hPos hQuad
  exact ⟨hPos, hQuad.trans_le (sub_le_self _ (sq_nonneg _))⟩

/-- The affine combination of the identity with an entire alternating round. -/
def relaxed_round (w : ℝ) : H →L[ℝ] H := (1-w) • (1 : H →L[ℝ] H) + w • (U.starProjection * V.starProjection)

/-- Restricting a relaxed round to the actual active subspace gives `I - ωD`. -/
theorem relaxed_round_on_active (w : ℝ) (x : active_subspace U V) :
    (((1 - w • residual U V) x : active_subspace U V) : H) = relaxed_round U V w (x : H) := by
  have h := active_round_apply U V x
  change (x : H) - w • ((x : H) - ((active_round U V x : active_subspace U V) : H)) =
    (1-w) • (x : H) + w • U.starProjection (V.starProjection (x : H))
  rw [h]
  module

/-- Every point in the intersection is fixed, for every real relaxation parameter. -/
theorem relaxed_round_fixes_common (w : ℝ) {x : H} (hx : x ∈ U ⊓ V) :
    relaxed_round U V w x = x := by
  change (1-w) • x + w • U.starProjection (V.starProjection x) = _
  rw [V.starProjection_eq_self_iff.mpr hx.2, U.starProjection_eq_self_iff.mpr hx.1]
  module

/-- The common component of the input is preserved for every real parameter. -/
theorem relaxed_round_preserves_common_projection (w : ℝ) (x : H) :
    (U ⊓ V).starProjection (relaxed_round U V w x) = (U ⊓ V).starProjection x := by
  let C := U ⊓ V
  have hU : C.starProjection (U.starProjection (V.starProjection x)) =
      C.starProjection (V.starProjection x) :=
    congrArg (fun T : H →L[ℝ] H => T (V.starProjection x))
      (Submodule.starProjection_comp_starProjection_of_le (inf_le_left : C ≤ U))
  have hV : C.starProjection (V.starProjection x) = C.starProjection x :=
    congrArg (fun T : H →L[ℝ] H => T x)
      (Submodule.starProjection_comp_starProjection_of_le (inf_le_right : C ≤ V))
  change C.starProjection ((1-w) • x + w • U.starProjection (V.starProjection x)) = _
  rw [map_add, map_smul, map_smul, hU, hV]
  module

/-- A direction in the first space perpendicular to the whole second space has
residual eigenvalue one, whether or not there is a paired principal angle. -/
theorem residual_eq_self_of_mem_right_orthogonal (x : active_subspace U V) (hx : (x : H) ∈ Vᗮ) :
    residual U V x = x := by
  apply Subtype.ext
  change (x : H) - ((active_round U V x : active_subspace U V) : H) = (x : H)
  rw [active_round_apply, Submodule.eq_starProjection_of_mem_orthogonal V.zero_mem
    (show (x : H) - 0 ∈ Vᗮ by simpa only [sub_zero] using hx), map_zero, sub_zero]

/-- Under reverse containment all of the remaining directions are unpaired, and
the residual is the identity on the actual active subspace. -/
theorem residual_eq_one_of_right_le (h : V ≤ U) : residual U V = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change residual U V x = x
  apply residual_eq_self_of_mem_right_orthogonal
  have hx := x.property.2
  simpa only [inf_eq_right.mpr h] using hx

end Residual

section Applications

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private theorem projection_congr {S T : Submodule ℝ H} (h : S = T) :
    S.starProjection = T.starProjection := by
  subst T
  rfl

/-- For nested subspaces, one complete round is already the common projection,+and its residual radius is zero. -/
theorem round_eq_intersection_of_nested {U V : Submodule ℝ H} (h : U ≤ V ∨ V ≤ U) :
    round U V = (U ⊓ V).starProjection ∧ error_radius U V = 0 := by
  have h' : round U V = (U ⊓ V).starProjection := by
    rcases h with h | h
    · exact (Submodule.starProjection_comp_starProjection_of_le h).trans
        (projection_congr (inf_eq_left.mpr h).symm)
    · exact (projection_mul_of_ge h).trans (projection_congr (inf_eq_right.mpr h).symm)
  exact ⟨h', by simp [error_radius, h']⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite-dimensional active subspace with a nonzero direction realizes the
two extremal residual eigenvalues and the exact optimal one-round contraction. -/
theorem optimal_relaxation_for_subspaces (U V : Submodule ℝ H)
    [Nontrivial ↥(active_subspace U V)] :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b ≤ 1 ∧
      (∀ i : Fin (Module.finrank ℝ (active_subspace U V)),
        (residual_is_symmetric U V).eigenvalues rfl i ∈ Icc a b) ∧
      (∃ i : Fin (Module.finrank ℝ (active_subspace U V)),
        (residual_is_symmetric U V).eigenvalues rfl i = a) ∧
      (∃ i : Fin (Module.finrank ℝ (active_subspace U V)),
        (residual_is_symmetric U V).eigenvalues rfl i = b) ∧
      ‖1 - best_parameter a b • residual U V‖ = best_factor a b ∧
      (∀ w : ℝ, best_factor a b ≤ ‖1 - w • residual U V‖) ∧ best_factor a b < 1 := by
  let values := (residual_is_symmetric U V).eigenvalues rfl
  let S := Finset.univ.image values
  have hFin : 0 < Module.finrank ℝ (active_subspace U V) := Module.finrank_pos
  have hS : S.Nonempty := ⟨values ⟨0,hFin⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let a := S.min' hS
  let b := S.max' hS
  have hLow : ∃ i, values i = a := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.min'_mem hS)
    exact ⟨i, hi⟩
  have hHigh : ∃ i, values i = b := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.max'_mem hS)
    exact ⟨i, hi⟩
  have ha : 0 < a := by
    obtain ⟨i, hi⟩ := hLow
    rw [← hi]
    exact (residual_eigenvalue_mem U V i).1
  have hb : b ≤ 1 := by
    obtain ⟨i, hi⟩ := hHigh
    rw [← hi]
    exact (residual_eigenvalue_mem U V i).2
  have hab : a ≤ b := S.min'_le_max' hS
  have hRange (i : Fin (Module.finrank ℝ (active_subspace U V))) : values i ∈ Icc a b := by
    have hi : values i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact ⟨S.min'_le _ hi, S.le_max' _ hi⟩
  have hOpt := optimal_relaxation (residual U V) (residual_is_symmetric U V) ha hab hRange hLow hHigh
  refine ⟨a, b, ha, hab, hb, hRange, hLow, hHigh, hOpt.1, hOpt.2, ?_⟩
  apply (div_lt_iff₀ (add_pos ha (ha.trans_le hab))).mpr
  linarith

set_option maxHeartbeats 600000 in
/-- If the distance-minimizing displacement is perpendicular to both directions,
the affine iterates converge to the corresponding common-direction translate. -/
theorem affine_iterates_tendsto_from_pair {U V : AffineSubspace ℝ H} [Nonempty U] [Nonempty V]
    {u v : H} (hu : u ∈ U) (hv : v ∈ V) (h : v-u ∈ (U.direction ⊔ V.direction)ᗮ)
    (hρ : error_radius U.direction V.direction < 1) (x : H) :
    let c := (U.direction ⊓ V.direction).starProjection (x-u)
    Tendsto (affine_iterates U V x) atTop (𝓝 (u+c)) ∧
      Tendsto (fun m => (orthogonalProjection V (affine_iterates U V x m) : H)) atTop (𝓝 (v+c)) := by
  intro c
  have hc : c ∈ V.direction :=
    (inf_le_right : U.direction ⊓ V.direction ≤ V.direction)
      ((U.direction ⊓ V.direction).starProjection_apply_mem (x-u))
  let eval := ContinuousLinearMap.apply ℝ H (x-u)
  have hOp := round_tendsto_projection_of_radius_lt_one U.direction V.direction hρ
  have hEval : Tendsto (fun m : ℕ => ((round U.direction V.direction)^m) (x-u)) atTop (𝓝 c) :=
    (eval.continuous.tendsto ((U.direction ⊓ V.direction).starProjection)).comp hOp
  have hIn : Tendsto (affine_iterates U V x) atTop (𝓝 (u+c)) := by
    have hF : Tendsto (fun m : ℕ => u + ((round U.direction V.direction)^m) (x-u))
        atTop (𝓝 (u+c)) := tendsto_const_nhds.add hEval
    exact hF.congr' (Filter.Eventually.of_forall fun m => (affine_iterates_formula hu hv h x m).symm)
  refine ⟨hIn, ?_⟩
  have hV : u-v ∈ V.directionᗮ := by
    rw [← neg_sub]
    exact V.directionᗮ.neg_mem (Submodule.orthogonal_le le_sup_right h)
  have hCont : Continuous (fun y : H => v + V.direction.starProjection (y-u)) :=
    continuous_const.add (V.direction.starProjection.continuous.comp (continuous_id.sub continuous_const))
  have hLim := (hCont.tendsto (u+c)).comp hIn
  simpa only [Function.comp_def, add_sub_cancel_left, V.direction.starProjection_eq_self_iff.mpr hc,
    affine_projection_center hv hV] using hLim

end Applications

section PrincipalRadius

open MathLibrary.LinearAlgebra.PrincipalAngles

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable (U V : Submodule ℝ H)

private def noncommon_cosine (i : Fin (Module.finrank ℝ U)) : ℝ≥0 :=
  ⟨if principal_cosine U V i = 1 then 0 else principal_cosine U V i, by
    split_ifs
    · exact le_rfl
    · exact (principal_cosine_mem_unit_interval U V i).1⟩

private def ordered_principal_radius : ℝ :=
  ↑((Finset.univ : Finset (Fin (Module.finrank ℝ U))).sup (noncommon_cosine U V))

/-- The largest principal cosine strictly below one, with the smaller space first
and zero as the value of an empty maximum. -/
def principal_error_radius : ℝ :=
  if Module.finrank ℝ U ≤ Module.finrank ℝ V then ordered_principal_radius U V
  else ordered_principal_radius V U

private theorem ordered_radius_lt_one : ordered_principal_radius U V < 1 := by
  classical
  let s : Finset (Fin (Module.finrank ℝ U)) := Finset.univ
  change (↑(s.sup (noncommon_cosine U V)) : ℝ) < 1
  by_cases hs : s.Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup s hs (noncommon_cosine U V)
    rw [hi]
    change (if principal_cosine U V i = 1 then 0 else principal_cosine U V i) < 1
    split_ifs with h
    · norm_num
    · exact lt_of_le_of_ne (principal_cosine_mem_unit_interval U V i).2 h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sup_empty]
    norm_num

private theorem round_on_principal_left (p : PrincipalBasisPair U V) (i : Fin (Module.finrank ℝ U)) :
    round U V (p.left i : H) = principal_cosine U V i ^ 2 • (p.left i : H) := by
  change U.starProjection (V.starProjection (p.left i : H)) = _
  rw [p.right_projection i, map_smul, p.left_projection i, smul_smul, pow_two]

private theorem left_principal_projection_common (p : PrincipalBasisPair U V)
    (i : Fin (Module.finrank ℝ U)) :
    (U ⊓ V).starProjection (p.left i : H) =
      if principal_cosine U V i = 1 then (p.left i : H) else 0 := by
  by_cases he : principal_cosine U V i = 1
  · rw [if_pos he, Submodule.starProjection_eq_self_iff]
    refine ⟨(p.left i).property, ?_⟩
    rw [p.common_line i he]
    exact (p.right (Fin.castLE p.dimension_le i)).property
  · rw [if_neg he]
    apply Submodule.eq_starProjection_of_mem_orthogonal (U ⊓ V).zero_mem
    rw [sub_zero]
    apply ((U ⊓ V).mem_orthogonal _).mpr
    intro y hy
    have hPair : ⟪y, round U V (p.left i : H)⟫ = ⟪y, (p.left i : H)⟫ := by
      change ⟪y, U.starProjection (V.starProjection (p.left i : H))⟫ = _
      rw [← U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr hy.1,
        ← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hy.2]
    rw [round_on_principal_left U V p i, real_inner_smul_right] at hPair
    have hc := principal_cosine_mem_unit_interval U V i
    have hSq : principal_cosine U V i ^ 2 ≠ 1 := by
      have hlt := (sq_lt_sq₀ hc.1 zero_le_one).mpr (lt_of_le_of_ne hc.2 he)
      simpa only [one_pow] using hlt.ne
    have hProduct : (principal_cosine U V i ^ 2 - 1) * ⟪y, (p.left i : H)⟫ = 0 := by
      rw [sub_mul, one_mul, hPair, sub_self]
    exact (mul_eq_zero.mp hProduct).resolve_left (sub_ne_zero.mpr hSq)

/-- A noncommon paired principal direction has residual eigenvalue `sin² θ`. -/
theorem paired_principal_residual_action (p : PrincipalBasisPair U V)
    (i : Fin (Module.finrank ℝ U)) (hi : principal_cosine U V i < 1) :
    ∃ z : active_subspace U V, (z : H) = p.left i ∧
      residual U V z = Real.sin (principal_angle U V i)^2 • z := by
  have hC : (U ⊓ V).starProjection (p.left i : H) = 0 := by
    rw [left_principal_projection_common U V p i, if_neg hi.ne]
  have hOrth := Submodule.sub_starProjection_mem_orthogonal (K := U ⊓ V) (p.left i : H)
  rw [hC, sub_zero] at hOrth
  let z : active_subspace U V := ⟨p.left i, (p.left i).property, hOrth⟩
  refine ⟨z, rfl, ?_⟩
  have hc := principal_cosine_mem_unit_interval U V i
  have hcos : Real.cos (principal_angle U V i) = principal_cosine U V i := by
    rw [principal_angle, Real.cos_arccos (by linarith [hc.1]) hc.2]
  have hSinSq := Real.sin_sq_add_cos_sq (principal_angle U V i)
  rw [hcos] at hSinSq
  have hSq : Real.sin (principal_angle U V i)^2 = 1 - principal_cosine U V i^2 := by linarith
  apply Subtype.ext
  change (z : H) - ((active_round U V z : active_subspace U V) : H) = _
  rw [active_round_apply]
  change (p.left i : H) - round U V (p.left i : H) =
    Real.sin (principal_angle U V i)^2 • (p.left i : H)
  rw [round_on_principal_left U V p i, hSq]
  module

set_option backward.isDefEq.respectTransparency false in
private theorem norm_of_range_projection {S : Submodule ℝ H} (T : S →L[ℝ] H)
    (hT : ∀ x, T x ∈ S) : ‖S.orthogonalProjection.comp T‖ = ‖T‖ := by
  let L := S.orthogonalProjection.comp T
  have he (x : S) : ‖L x‖ = ‖T x‖ := by
    change ‖S.starProjection (T x)‖ = _
    rw [S.starProjection_eq_self_iff.mpr (hT x)]
  refine le_antisymm (L.opNorm_le_bound (norm_nonneg T) ?_) (T.opNorm_le_bound (norm_nonneg L) ?_)
  · intro x
    rw [he x]
    exact T.le_opNorm x
  · intro x
    rw [← he x]
    exact L.le_opNorm x

set_option backward.isDefEq.respectTransparency false in
private theorem error_radius_eq_ordered (hUV : Module.finrank ℝ U ≤ Module.finrank ℝ V) :
    error_radius U V = ordered_principal_radius U V := by
  classical
  obtain ⟨p⟩ := principal_basis_pair_nonempty U V hUV
  let F := round U V - (U ⊓ V).starProjection
  let E := F.comp U.subtypeL
  let K := U.orthogonalProjection.comp E
  let g := noncommon_cosine U V
  let r := ordered_principal_radius U V
  have hRange (x : U) : E x ∈ U := by
    change U.starProjection (V.starProjection (x : H)) - (U ⊓ V).starProjection (x : H) ∈ U
    exact U.sub_mem (U.starProjection_apply_mem _)
      ((inf_le_left : U ⊓ V ≤ U) ((U ⊓ V).starProjection_apply_mem _))
  have hKNorm : ‖K‖ = error_radius U V ^ 2 := by
    have h := round_power_norm_error_on_left U V 1 Nat.zero_lt_one
    rw [pow_one] at h
    change ‖E‖ = _ at h
    exact (norm_of_range_projection E hRange).trans h
  have hDiag (i : Fin (Module.finrank ℝ U)) : K (p.left i) = (g i : ℝ)^2 • p.left i := by
    apply Subtype.ext
    change U.starProjection (E (p.left i)) = _
    rw [U.starProjection_eq_self_iff.mpr (hRange _)]
    change round U V (p.left i : H) - (U ⊓ V).starProjection (p.left i : H) =
      (g i : ℝ)^2 • (p.left i : H)
    rw [round_on_principal_left U V p i, left_principal_projection_common U V p i]
    change _ = (if principal_cosine U V i = 1 then 0 else principal_cosine U V i)^2 • (p.left i : H)
    split_ifs with he
    · simp [he]
    · rw [sub_zero]
  have hRnonneg : 0 ≤ r := NNReal.coe_nonneg _
  have hGle (i : Fin (Module.finrank ℝ U)) : (g i : ℝ) ≤ r := by
    apply NNReal.coe_le_coe.mpr
    exact Finset.le_sup (Finset.mem_univ i)
  have hUp : ‖K‖ ≤ r^2 :=
    norm_le_of_diagonal_coordinates p.left K (fun i => (g i : ℝ)^2) (sq_nonneg r)
      (fun i => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact (sq_le_sq₀ (NNReal.coe_nonneg _) hRnonneg).mpr (hGle i))
      (coordinates_of_diagonal_basis p.left K _ hDiag)
  have hDown : r^2 ≤ ‖K‖ := by
    let s : Finset (Fin (Module.finrank ℝ U)) := Finset.univ
    by_cases hs : s.Nonempty
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup s hs g
      have hiR : r = (g i : ℝ) := congrArg NNReal.toReal hi
      have h := K.le_opNorm (p.left i)
      rw [hDiag, norm_smul, p.left.orthonormal.norm_eq_one i, mul_one, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hiR] at h
      exact h
    · have hR0 : r = 0 := by
        change (↑(s.sup g) : ℝ) = 0
        rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sup_empty]
        rfl
      simpa only [hR0, zero_pow (by decide : 2 ≠ 0)] using (norm_nonneg K)
  apply (sq_eq_sq₀ (norm_nonneg F) hRnonneg).mp
  exact hKNorm.symm.trans (le_antisymm hUp hDown)

private theorem error_radius_comm : error_radius U V = error_radius V U := by
  have hAdj : star (round U V - (U ⊓ V).starProjection) = round V U - (V ⊓ U).starProjection := by
    rw [star_sub, round, star_mul, (isSelfAdjoint_starProjection U).star_eq,
      (isSelfAdjoint_starProjection V).star_eq, (isSelfAdjoint_starProjection (U ⊓ V)).star_eq,
      projection_congr (inf_comm U V)]
    rfl
  exact (norm_star _).symm.trans (congrArg norm hAdj)

/-- The measured one-round error radius is exactly the largest noncommon principal
cosine, even when either subspace is zero. -/
theorem error_radius_eq_principal : error_radius U V = principal_error_radius U V := by
  unfold principal_error_radius
  split_ifs with h
  · exact error_radius_eq_ordered U V h
  · exact (error_radius_comm U V).trans (error_radius_eq_ordered V U (le_of_not_ge h))

/-- The noncommon principal radius is strictly less than one. -/
theorem principal_error_radius_lt_one : principal_error_radius U V < 1 := by
  unfold principal_error_radius
  split_ifs
  · exact ordered_radius_lt_one U V
  · exact ordered_radius_lt_one V U

set_option backward.isDefEq.respectTransparency false in
/-- Sharp power laws for the ambient and first-subspace operator errors. -/
theorem exact_alternating_projection_error (m : ℕ) (hm : 0 < m) :
    ‖round U V ^ m - (U ⊓ V).starProjection‖ = principal_error_radius U V ^ (2*m-1) ∧
      ‖(round U V ^ m - (U ⊓ V).starProjection).comp U.subtypeL‖ = principal_error_radius U V ^ (2*m) := by
  rw [← error_radius_eq_principal U V]
  exact ⟨round_power_norm_error U V m hm, round_power_norm_error_on_left U V m hm⟩

/-- The actual powers of the full round converge in operator norm to the common
projection in finite dimensions. -/
theorem alternating_projection_converges :
    Tendsto (fun m : ℕ => round U V ^ m) atTop (𝓝 (U ⊓ V).starProjection) := by
  apply round_tendsto_projection_of_radius_lt_one
  rw [error_radius_eq_principal]
  exact principal_error_radius_lt_one U V

/-- Both actual affine sequences converge from every initial point whenever the
chosen pair realizes the smallest perpendicular displacement. -/
theorem affine_iterates_converge_from_closest {S T : AffineSubspace ℝ H} [Nonempty S] [Nonempty T]
    {u v u₀ v₀ : H} (hu : u ∈ S) (hv : v ∈ T) (hGap : v-u = affine_gap S T u₀ v₀) (x : H) :
    let c := (S.direction ⊓ T.direction).starProjection (x-u)
    Tendsto (affine_iterates S T x) atTop (𝓝 (u+c)) ∧
      Tendsto (fun m => (orthogonalProjection T (affine_iterates S T x m) : H)) atTop (𝓝 (v+c)) := by
  have hPerp : v-u ∈ (S.direction ⊔ T.direction)ᗮ := by
    rw [hGap]
    exact (S.direction ⊔ T.direction)ᗮ.starProjection_apply_mem _
  apply affine_iterates_tendsto_from_pair hu hv hPerp
  rw [error_radius_eq_principal]
  exact principal_error_radius_lt_one S.direction T.direction

end PrincipalRadius

section Lines

open scoped InnerProductSpace
open MathLibrary.LinearAlgebra.PrincipalAngles

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private theorem powers_on_eigenvector (T : H →L[ℝ] H) {x : H} {a : ℝ} (h : T x = a • x)
    (m : ℕ) : (T^m) x = a^m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ' T, ContinuousLinearMap.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

omit [FiniteDimensional ℝ H] in
private theorem paired_powers (T : H →L[ℝ] H) {u v : H} {c : ℝ}
    (hu : T u = c^2 • u) (hv : T v = c • u) (m : ℕ) (hm : 0 < m) :
    (T^m) v = c^(2*m-1) • u ∧ (T^m) u = c^(2*m) • u := by
  have hU (k : ℕ) : (T^k) u = c^(2*k) • u := by
    rw [powers_on_eigenvector T hu, ← pow_mul]
  refine ⟨?_, hU m⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ T, ContinuousLinearMap.mul_apply, hv, map_smul, hU, smul_smul, ← pow_succ']
  congr 2

/-- On a noncommon paired principal mode the two unit initial directions give
the odd and even exponents, respectively. -/
theorem principal_mode_errors {U V : Submodule ℝ H} (p : PrincipalBasisPair U V)
    (i : Fin (Module.finrank ℝ U)) (hi : principal_cosine U V i < 1) (m : ℕ) (hm : 0 < m) :
    let c := principal_cosine U V i
    let u : H := p.left i
    let v : H := p.right (Fin.castLE p.dimension_le i)
    (round U V^m - (U ⊓ V).starProjection) v = c^(2*m-1) • u ∧
      (round U V^m - (U ⊓ V).starProjection) u = c^(2*m) • u := by
  intro c u v
  have hu : round U V u = c^2 • u := round_on_principal_left U V p i
  have hv : round U V v = c • u := by
    change U.starProjection (V.starProjection v) = _
    rw [V.starProjection_eq_self_iff.mpr (p.right (Fin.castLE p.dimension_le i)).property,
      p.left_projection i]
  have hcu : (U ⊓ V).starProjection u = 0 := by
    rw [left_principal_projection_common U V p i, if_neg hi.ne]
  have hcv : (U ⊓ V).starProjection v = 0 := by
    apply Submodule.eq_starProjection_of_mem_orthogonal (U ⊓ V).zero_mem
    rw [sub_zero]
    apply ((U ⊓ V).mem_orthogonal _).mpr
    intro y hy
    have hOrth : ⟪y, u⟫ = 0 := by
      have h := Submodule.sub_starProjection_mem_orthogonal (K := U ⊓ V) u
      rw [hcu, sub_zero] at h
      exact ((U ⊓ V).mem_orthogonal _).mp h _ hy
    calc
      ⟪y, v⟫ = ⟪U.starProjection y, v⟫ := by rw [U.starProjection_eq_self_iff.mpr hy.1]
      _ = ⟪y, U.starProjection v⟫ := U.inner_starProjection_left_eq_right _ _
      _ = 0 := by rw [p.left_projection i, real_inner_smul_right, hOrth, mul_zero]
  simpa only [ContinuousLinearMap.sub_apply, hcu, hcv, sub_zero] using paired_powers (round U V) hu hv m hm

omit [FiniteDimensional ℝ H] in
private theorem round_two_unit_lines {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    round (ℝ ∙ u) (ℝ ∙ v) = ⟪u,v⟫ • InnerProductSpace.rankOne ℝ u v := by
  apply ContinuousLinearMap.ext
  intro x
  change (ℝ ∙ u).starProjection ((ℝ ∙ v).starProjection x) = _
  rw [Submodule.starProjection_unit_singleton ℝ hv, map_smul, Submodule.starProjection_unit_singleton ℝ hu]
  simp only [ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply, smul_smul, mul_comm]

omit [FiniteDimensional ℝ H] in
private theorem two_line_round_on_left {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    round (ℝ ∙ u) (ℝ ∙ v) u = ⟪u,v⟫^2 • u := by
  rw [round_two_unit_lines hu hv, ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply,
    real_inner_comm v u, smul_smul, pow_two]

omit [FiniteDimensional ℝ H] in
private theorem two_lines_inf_eq_bot {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u,v⟫^2 ≠ 1) : (ℝ ∙ u) ⊓ (ℝ ∙ v) = ⊥ := by
  let U := ℝ ∙ u
  let V := ℝ ∙ v
  apply le_antisymm ?_ bot_le
  intro x hx
  have hFix : round U V x = x := by
    change U.starProjection (V.starProjection x) = x
    rw [V.starProjection_eq_self_iff.mpr hx.2, U.starProjection_eq_self_iff.mpr hx.1]
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx.1
  have hMul : (⟪u,v⟫^2 - 1) • (b • u) = 0 := by
    rw [map_smul, two_line_round_on_left hu hv] at hFix
    rw [sub_smul, one_smul, smul_comm (⟪u,v⟫^2) b u, hFix, sub_self]
  exact (Submodule.mem_bot ℝ).mpr ((smul_eq_zero.mp hMul).resolve_left (sub_ne_zero.mpr h))

/-- For lines at `π/3`, the two specified unit starts have the textbook iterates
and norms, and the start in the second line attains the ambient error norm. -/
theorem line_angle_pi_div_three_iterates {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hAngle : InnerProductGeometry.angle u v = Real.pi/3) (m : ℕ) (hm : 0 < m) :
    let U := ℝ ∙ u
    let V := ℝ ∙ v
    (round U V^m) v = (1/2 : ℝ)^(2*m-1) • u ∧
      (round U V^m) u = (1/2 : ℝ)^(2*m) • u ∧
      ‖(round U V^m) v‖ = (1/2 : ℝ)^(2*m-1) ∧
      ‖(round U V^m) u‖ = (1/2 : ℝ)^(2*m) ∧
      U ⊓ V = ⊥ ∧ ‖(round U V^m) v‖ = ‖round U V^m - (U ⊓ V).starProjection‖ := by
  intro U V
  have hc : ⟪u,v⟫ = 1/2 := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv, hAngle, Real.cos_pi_div_three]
  have hRight : round U V v = (1/2 : ℝ) • u := by
    change round (ℝ ∙ u) (ℝ ∙ v) v = _
    rw [round_two_unit_lines hu hv, ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply,
      real_inner_self_eq_norm_sq, hv, one_pow, one_smul, hc]
  have hLeft : round U V u = (1/2 : ℝ)^2 • u := by
    change round (ℝ ∙ u) (ℝ ∙ v) u = _
    rw [two_line_round_on_left hu hv, hc]
  have hC : U ⊓ V = ⊥ := two_lines_inf_eq_bot hu hv (by rw [hc]; norm_num)
  have hRadius : error_radius U V = 1/2 := by
    rw [error_radius, projection_congr hC, Submodule.starProjection_bot, sub_zero]
    change ‖round (ℝ ∙ u) (ℝ ∙ v)‖ = _
    rw [round_two_unit_lines hu hv, hc, norm_smul, InnerProductSpace.norm_rankOne, hu, hv,
      one_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  have hP := paired_powers (round U V) hLeft hRight m hm
  have hNorm (j : ℕ) : ‖(1/2 : ℝ)^j • u‖ = (1/2 : ℝ)^j := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) _)]
  refine ⟨hP.1, hP.2, ?_, ?_, hC, ?_⟩
  · rw [hP.1, hNorm]
  · rw [hP.2, hNorm]
  · rw [hP.1, hNorm, round_power_norm_error U V m hm, hRadius]

end Lines

section OneDimensional

open MathLibrary.LinearAlgebra.PrincipalAngles

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- On a one-dimensional active space, exactly one real parameter annihilates the
error after a single complete relaxed round. -/
theorem one_dimensional_relaxation (U V : Submodule ℝ H)
    (hd : Module.finrank ℝ (active_subspace U V) = 1) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ residual U V = a • (1 : active_subspace U V →L[ℝ] active_subspace U V) ∧
      ∀ w : ℝ, (1 - w • residual U V = 0 ↔ w = 1/a) := by
  let h := residual_is_symmetric U V
  let basis := h.eigenvectorBasis rfl
  let index : Fin (Module.finrank ℝ (active_subspace U V)) := ⟨0, by omega⟩
  let a := h.eigenvalues rfl index
  have ha : a ∈ Ioc 0 1 := residual_eigenvalue_mem U V index
  have hB (i : Fin (Module.finrank ℝ (active_subspace U V))) :
      residual U V (basis i) = a • basis i := by
    have hi : i = index := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    rw [hi]
    exact h.apply_eigenvectorBasis rfl index
  have hEq : residual U V = a • 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change residual U V x = a • x
    rw [← basis.sum_repr x, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hB, smul_comm (basis.repr x i) a]
  refine ⟨a, ha.1, ha.2, hEq, ?_⟩
  intro w
  have hForm : 1 - w • residual U V = (1-w*a) • 1 := by
    rw [hEq, smul_smul]
    module
  rw [hForm]
  constructor
  · intro he
    have hv := congrArg (fun E : active_subspace U V →L[ℝ] active_subspace U V => E (basis index)) he
    change (1-w*a) • basis index = 0 at hv
    have hω := (smul_eq_zero.mp hv).resolve_right (basis.orthonormal.ne_zero index)
    exact (eq_div_iff ha.1.ne').mpr (by linarith)
  · rintro rfl
    rw [one_div, inv_mul_cancel₀ ha.1.ne', sub_self]
    exact zero_smul ℝ (1 : active_subspace U V →L[ℝ] active_subspace U V)

/-- The threshold for the one-step parameter in a paired direction, measured by
its genuine angle in the positive half of the cosine range. -/
theorem one_direction_parameter_angle {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi/2)) :
    let a := Real.sin θ ^ 2
    0 < a ∧ (1/a = 1 ↔ θ = Real.pi/2) ∧ (2 < 1/a ↔ θ < Real.pi/4) := by
  intro a
  have hπ := Real.pi_pos
  have hSin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have ha : 0 < a := pow_pos hSin 2
  have hDomain : θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hθ.1], hθ.2⟩
  have hHalf : Real.pi/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith, le_rfl⟩
  have hQuarter : Real.pi/4 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith, by linarith⟩
  have hSinQuarter : 0 ≤ Real.sin (Real.pi/4) := le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hSqQuarter : Real.sin (Real.pi/4)^2 = 1/2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨ha, ?_, ?_⟩
  · rw [div_eq_iff ha.ne', one_mul]
    constructor
    · intro he
      have h1 : Real.sin θ = 1 :=
        (sq_eq_sq₀ hSin.le zero_le_one).mp (by simpa only [one_pow] using he.symm)
      exact Real.strictMonoOn_sin.injOn hDomain hHalf (h1.trans Real.sin_pi_div_two.symm)
    · rintro rfl
      simp [a]
  · rw [lt_div_iff₀ ha]
    have hOrder : a < (1/2 : ℝ) ↔ θ < Real.pi/4 := by
      change Real.sin θ^2 < (1/2 : ℝ) ↔ _
      rw [← hSqQuarter, sq_lt_sq₀ hSin.le hSinQuarter, Real.strictMonoOn_sin.lt_iff_lt hDomain hQuarter]
    exact Iff.trans (by constructor <;> intro h <;> linarith) hOrder

/-- For a smaller subspace contained in the larger, every paired cosine equals one. -/
theorem principal_cosine_eq_one_of_le {U V : Submodule ℝ H} (h : U ≤ V)
    (i : Fin (Module.finrank ℝ U)) : principal_cosine U V i = 1 := by
  obtain ⟨p⟩ := principal_basis_pair_nonempty U V (Submodule.finrank_mono h)
  have hu := round_on_principal_left U V p i
  rw [show round U V = U.starProjection from Submodule.starProjection_comp_starProjection_of_le h,
    U.starProjection_eq_self_iff.mpr (p.left i).property] at hu
  have hZero : (principal_cosine U V i ^ 2 - 1) • (p.left i : H) = 0 := by
    rw [sub_smul, one_smul, ← hu, sub_self]
  have hNonzero : (p.left i : H) ≠ 0 := by
    intro e
    exact p.left.orthonormal.ne_zero i (Subtype.ext e)
  have hSq := sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_right hNonzero)
  exact (sq_eq_sq₀ (principal_cosine_mem_unit_interval U V i).1 zero_le_one).mp
    (by simpa only [one_pow] using hSq)

/-- Reverse containment can have exclusively zero principal angles while the
noncommon residual is the identity. These unit directions are unpaired. -/
theorem reverse_containment_unit_residual {U V : Submodule ℝ H} (h : V ≤ U) :
    residual U V = 1 ∧ ∀ i : Fin (Module.finrank ℝ V), principal_angle V U i = 0 := by
  refine ⟨residual_eq_one_of_right_le U V h, fun i => ?_⟩
  rw [principal_angle, principal_cosine_eq_one_of_le h, Real.arccos_one]

end OneDimensional

section CoordinateExamples

open Matrix
open MathLibrary.LinearAlgebra.PrincipalAngles

private def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a,b,c]

private theorem vec3_norm_sq (a b c : ℝ) : ‖vec3 a b c‖^2 = a^2+b^2+c^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem vec3_inner (a b c d e f : ℝ) : ⟪vec3 a b c, vec3 d e f⟫ = a*d+b*e+c*f := by
  calc
    _ = (vec3 d e f).ofLp ⬝ᵥ star (vec3 a b c).ofLp :=
      EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) _ _
    _ = _ := by simp [vec3, dotProduct, Fin.sum_univ_three, mul_comm]

set_option maxHeartbeats 800000 in
/-- For the two specified skew affine lines, the nearest pair is unique and the
actual affine iterates have the displayed coordinates for every round. -/
theorem concrete_affine_lines :
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1,0,0]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1/2,Real.sqrt 3/2,0]
    let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0,0,1]
    let U := AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin 3)) (ℝ ∙ u)
    let V := AffineSubspace.mk' d (ℝ ∙ v)
    affine_gap U V 0 d = d ∧ ‖d‖ = 1 ∧
      (∀ x ∈ U, ∀ y ∈ V, 1 ≤ ‖y-x‖ ∧ (‖y-x‖ = 1 ↔ x = 0 ∧ y = d)) ∧
      (∀ m : ℕ, affine_iterates U V ((2 : ℝ) • u) m = (2*(1/4 : ℝ)^m) • u ∧
        (orthogonalProjection V (affine_iterates U V ((2 : ℝ) • u) m) : EuclideanSpace ℝ (Fin 3)) =
          d + (1/4 : ℝ)^m • v) := by
  intro u v d U V
  have hDU : U.direction = ℝ ∙ u := AffineSubspace.direction_mk' _ _
  have hDV : V.direction = ℝ ∙ v := AffineSubspace.direction_mk' _ _
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖vec3 1 0 0‖^2 = _
    rw [vec3_norm_sq]
    norm_num
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖vec3 (1/2) (Real.sqrt 3/2) 0‖^2 = _
    norm_num [vec3_norm_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hd : ‖d‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖vec3 0 0 1‖^2 = _
    rw [vec3_norm_sq]
    norm_num
  have hc : ⟪u,v⟫ = (1/2 : ℝ) := by
    change ⟪vec3 1 0 0, vec3 (1/2) (Real.sqrt 3/2) 0⟫ = _
    rw [vec3_inner]
    ring
  have hUd : d ∈ U.directionᗮ := by
    rw [hDU, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪vec3 1 0 0, vec3 0 0 1⟫ = 0
    rw [vec3_inner]
    ring
  have hVd : d ∈ V.directionᗮ := by
    rw [hDV, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪vec3 (1/2) (Real.sqrt 3/2) 0, vec3 0 0 1⟫ = 0
    rw [vec3_inner]
    ring
  have hPerp : d ∈ (U.direction ⊔ V.direction)ᗮ := by
    apply ((U.direction ⊔ V.direction).mem_orthogonal d).mpr
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    rw [inner_add_left, (U.direction.mem_orthogonal d).mp hUd _ ha,
      (V.direction.mem_orthogonal d).mp hVd _ hb, zero_add]
  have hGap : affine_gap U V 0 d = d := by
    change (U.direction ⊔ V.direction)ᗮ.starProjection (d-0) = d
    rw [sub_zero, Submodule.starProjection_eq_self_iff]
    exact hPerp
  have hC : U.direction ⊓ V.direction = ⊥ := by
    rw [hDU, hDV]
    exact two_lines_inf_eq_bot hu hv (by rw [hc]; norm_num)
  have hU₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U := AffineSubspace.self_mem_mk' _ _
  have hV₀ : d ∈ V := AffineSubspace.self_mem_mk' _ _
  obtain ⟨u', _, v', _, _, hMin, hAll⟩ := exists_affine_closest_pair hU₀ hV₀
  obtain ⟨z, hz, hzu, hzv⟩ := (hAll 0 hU₀ d hV₀).mp (by rw [sub_zero, hGap])
  have hz₀ : z = 0 := (Submodule.mem_bot ℝ).mp (hC ▸ hz)
  have hUprime : u' = 0 := by simpa only [hz₀, add_zero] using hzu.symm
  have hVprime : v' = d := by simpa only [hz₀, add_zero] using hzv.symm
  refine ⟨hGap, hd, ?_, ?_⟩
  · intro x hx y hy
    have hle := hMin x hx y hy
    rw [hGap, hd] at hle
    have hEq := hAll x hx y hy
    rw [hGap, hd, hUprime, hVprime] at hEq
    refine ⟨hle, hEq.trans ?_⟩
    constructor
    · rintro ⟨z', hz', rfl, rfl⟩
      have hz'₀ := (Submodule.mem_bot ℝ).mp (hC ▸ hz')
      simp [hz'₀]
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, (U.direction ⊓ V.direction).zero_mem, by simp, by simp⟩
  · intro m
    have hStep : round U.direction V.direction u = (1/4 : ℝ) • u := by
      have hEq : round U.direction V.direction = round (ℝ ∙ u) (ℝ ∙ v) :=
        (congrArg (fun P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) => round P V.direction) hDU).trans
          (congrArg (fun P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) => round (ℝ ∙ u) P) hDV)
      rw [hEq]
      rw [two_line_round_on_left hu hv, hc]
      norm_num
    have hp : d-0 ∈ (U.direction ⊔ V.direction)ᗮ := by simpa only [sub_zero] using hPerp
    have hX : affine_iterates U V ((2 : ℝ) • u) m = (2*(1/4 : ℝ)^m) • u := by
      rw [affine_iterates_formula hU₀ hV₀ hp, sub_zero, zero_add, map_smul]
      change (2 : ℝ) • (((round U.direction V.direction)^m) u) = _
      rw [powers_on_eigenvector _ hStep, smul_smul]
    refine ⟨hX, ?_⟩
    have hVperp : (0 : EuclideanSpace ℝ (Fin 3))-d ∈ V.directionᗮ := by
      rw [zero_sub]
      exact V.directionᗮ.neg_mem hVd
    rw [affine_projection_center hV₀ hVperp, hX, sub_zero, map_smul]
    rw [projection_congr hDV, Submodule.starProjection_unit_singleton ℝ hv]
    change d+(2*(1/4 : ℝ)^m) • (⟪v,u⟫ • v) = _
    have hcv : ⟪v,u⟫ = 1/2 := (real_inner_comm u v).trans hc
    rw [hcv, smul_smul]
    congr 2
    ring

/-- A real two-dimensional reverse-containment instance with one residual
coordinate and no nonzero angle in the standard principal-angle table. -/
theorem reverse_containment_two_dimensional_counterexample :
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1,0]
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
    let V := ℝ ∙ e
    Module.finrank ℝ V = 1 ∧ Module.finrank ℝ (active_subspace U V) = 1 ∧
      residual U V = 1 ∧ ∀ i : Fin (Module.finrank ℝ V), principal_angle V U i = 0 := by
  intro e U V
  have hE : e ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    change (1 : ℝ) = 0 at h0
    exact one_ne_zero h0
  have hV : Module.finrank ℝ V = 1 := finrank_span_singleton hE
  have hVU : V ≤ U := le_top
  have hW : active_subspace U V = Vᗮ := by simp [active_subspace, U]
  have hDim : Module.finrank ℝ (active_subspace U V) = 1 := by
    rw [hW]
    have h := V.finrank_add_finrank_orthogonal
    rw [hV, finrank_euclideanSpace, Fintype.card_fin] at h
    omega
  have h := reverse_containment_unit_residual hVU
  exact ⟨hV, hDim, h.1, h.2⟩

end CoordinateExamples

section TwoPlanes

open MathLibrary.LinearAlgebra.PrincipalAngles

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private theorem norm_diagonal_at_dominating_index {ι : Type*} [Fintype ι]
    (basis : OrthonormalBasis ι ℝ H) (T : H →L[ℝ] H) (d : ι → ℝ)
    (h : ∀ i, T (basis i) = d i • basis i) (j : ι) (hMax : ∀ i, |d i| ≤ |d j|) :
    ‖T‖ = |d j| := by
  have hLower := T.le_opNorm (basis j)
  rw [h, norm_smul, basis.orthonormal.norm_eq_one j, mul_one, mul_one, Real.norm_eq_abs] at hLower
  exact le_antisymm (norm_le_of_diagonal_coordinates basis T d (abs_nonneg _) hMax
    (coordinates_of_diagonal_basis basis T d h)) hLower

set_option backward.isDefEq.respectTransparency false in
/-- For two planes with the stated principal angles and zero intersection, the
ordinary rate is `3/4`, and the optimum is `1/2` with opposite signed multipliers. -/
theorem two_plane_relaxation {U V : Submodule ℝ H}
    (hU : Module.finrank ℝ U = 2) (hV : Module.finrank ℝ V = 2) (hC : U ⊓ V = ⊥)
    (h₁ : principal_angle U V (Fin.cast hU.symm (0 : Fin 2)) = Real.pi/6)
    (h₂ : principal_angle U V (Fin.cast hU.symm (1 : Fin 2)) = Real.pi/3) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (active_subspace U V),
      ‖active_round U V‖ = 3/4 ∧ ‖1 - (2 : ℝ) • residual U V‖ = 1/2 ∧
      (1 - (2 : ℝ) • residual U V) (b 0) = (1/2 : ℝ) • b 0 ∧
      (1 - (2 : ℝ) • residual U V) (b 1) = (-1/2 : ℝ) • b 1 ∧
      ∀ w : ℝ, (1/2 : ℝ) ≤ ‖1 - w • residual U V‖ := by
  obtain ⟨p⟩ := principal_basis_pair_nonempty U V (by rw [hU,hV])
  have hW : active_subspace U V = U := by simp [active_subspace, hC]
  let e := finCongr hU
  let b := (p.left.reindex e).map (LinearIsometryEquiv.ofEq U (active_subspace U V) hW.symm)
  let d : Fin 2 → ℝ := ![3/4,1/4]
  have hCos (i : Fin 2) : principal_cosine U V (e.symm i)^2 = d i := by
    let j := e.symm i
    have hj := principal_cosine_mem_unit_interval U V j
    have hcos : Real.cos (principal_angle U V j) = principal_cosine U V j := by
      rw [principal_angle, Real.cos_arccos (by linarith [hj.1]) hj.2]
    change principal_cosine U V j^2 = d i
    rw [← hcos]
    fin_cases i
    · change Real.cos (principal_angle U V (Fin.cast hU.symm (0 : Fin 2)))^2 = 3/4
      rw [h₁, Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · change Real.cos (principal_angle U V (Fin.cast hU.symm (1 : Fin 2)))^2 = 1/4
      rw [h₂, Real.cos_pi_div_three]
      norm_num
  have hB (i : Fin 2) : (b i : H) = (p.left (e.symm i) : H) := by
    simp [b]
  have hAct (i : Fin 2) : active_round U V (b i) = d i • b i := by
    apply Subtype.ext
    rw [active_round_apply]
    change round U V (b i : H) = d i • (b i : H)
    rw [hB, round_on_principal_left, hCos]
  let R (w : ℝ) : active_subspace U V →L[ℝ] active_subspace U V := 1 - w • residual U V
  have hR (w : ℝ) (i : Fin 2) : R w (b i) = (1-w*(1-d i)) • b i := by
    change b i - w • (b i - active_round U V (b i)) = _
    rw [hAct]
    module
  have hNormAct : ‖active_round U V‖ = 3/4 := by
    have h := norm_diagonal_at_dominating_index b (active_round U V) d hAct 0
      (by intro i; fin_cases i <;> norm_num [d])
    norm_num [d] at h
    exact h
  have hM₀ : R 2 (b 0) = (1/2 : ℝ) • b 0 := by rw [hR]; norm_num [d]
  have hM₁ : R 2 (b 1) = (-1/2 : ℝ) • b 1 := by rw [hR]; norm_num [d]
  have hNormOpt : ‖R 2‖ = 1/2 := by
    have h := norm_diagonal_at_dominating_index b (R 2) (fun i => 1-2*(1-d i)) (hR 2) 0
      (by intro i; fin_cases i <;> norm_num [d])
    norm_num [d] at h
    exact h
  refine ⟨b, hNormAct, hNormOpt, hM₀, hM₁, ?_⟩
  intro w
  have hBelow (i : Fin 2) : |1-w*(1-d i)| ≤ ‖R w‖ := by
    have h := (R w).le_opNorm (b i)
    rw [hR, norm_smul, b.orthonormal.norm_eq_one i, mul_one, mul_one, Real.norm_eq_abs] at h
    exact h
  have hl : |1-w*(1/4)| ≤ ‖R w‖ := by
    convert hBelow 0 using 2
    norm_num [d]
  have hh : |1-w*(3/4)| ≤ ‖R w‖ := by
    convert hBelow 1 using 2
    norm_num [d]
  have hOpt := best_factor_le_endpoints (a := 1/4) (b := 3/4) (by norm_num) (by norm_num) w
  have hFactor : best_factor (1/4) (3/4) = 1/2 := by norm_num [best_factor]
  rw [← hFactor]
  exact hOpt.trans (max_le hl hh)

end TwoPlanes

end
end MathLibrary.LinearAlgebra.AlternatingProjections
