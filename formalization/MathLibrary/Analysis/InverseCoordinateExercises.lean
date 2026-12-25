import MathLibrary.Analysis.InverseImplicit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-! # Explicit coordinate changes and inverse differentials -/

open Filter Set
open scoped Asymptotics Topology

namespace MathLibrary.Analysis

private abbrev Pair := ℝ × ℝ

private noncomputable def coordinateMatrix (a b c d : ℝ) : Pair →L[ℝ] Pair :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (a • x + b • y).prod (c • x + d • y)

private theorem coordinateMatrix_apply (a b c d : ℝ) (p : Pair) :
    coordinateMatrix a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
  simp [coordinateMatrix, smul_eq_mul]

/-- The sum and product map on real coordinates. -/
noncomputable def sumProductCoordinates (p : Pair) : Pair := (p.1 + p.2, p.1 * p.2)

private theorem sumProductCoordinates_derivative (p : Pair) :
    HasFDerivAt sumProductCoordinates (coordinateMatrix 1 1 p.2 p.1) p := by
  let x : Pair →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y : Pair →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun q : Pair ↦ q.1) x p := x.hasFDerivAt
  have hy : HasFDerivAt (fun q : Pair ↦ q.2) y p := y.hasFDerivAt
  have h := (hx.add hy).prodMk (hx.mul hy)
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  rw [coordinateMatrix_apply]
  ext <;> simp [x, y, smul_eq_mul]
  ring

/-- Sum and product give coordinates on the ordered half-plane. Their
image, positive-root inverse, and inverse differential are explicit. -/
theorem sum_product_coordinate_inverse :
    let U : Set Pair := {p | p.2 < p.1}
    let V : Set Pair := {p | 0 < p.1 ^ 2 - 4 * p.2}
    let ψ : Pair → Pair := fun p ↦
      ((p.1 + Real.sqrt (p.1 ^ 2 - 4 * p.2)) / 2, (p.1 - Real.sqrt (p.1 ^ 2 - 4 * p.2)) / 2)
    IsOpen U ∧ IsOpen V ∧ MapsTo sumProductCoordinates U V ∧ MapsTo ψ V U ∧
    LeftInvOn ψ sumProductCoordinates U ∧ RightInvOn ψ sumProductCoordinates V ∧
    ContDiffOn ℝ 1 sumProductCoordinates U ∧ ContDiffOn ℝ 1 ψ V ∧ ψ (3, 2) = (2, 1) ∧
    (∃ B : Pair →L[ℝ] Pair, HasFDerivAt ψ B (3, 2) ∧
      ∀ v, B v = (2 * v.1 - v.2, -v.1 + v.2)) ∧
    (∀ p : Pair, sumProductCoordinates (p.2, p.1) = sumProductCoordinates p) := by
  intro U V ψ
  let Δ (p : Pair) := p.1 ^ 2 - 4 * p.2
  have hUc : IsOpen U := isOpen_lt continuous_snd continuous_fst
  have hΔC : ContDiff ℝ 1 Δ := by dsimp [Δ]; fun_prop
  have hVc : IsOpen V := isOpen_lt continuous_const hΔC.continuous
  have hP : ContDiff ℝ 1 sumProductCoordinates := by unfold sumProductCoordinates; fun_prop
  have hΔp (p : Pair) : Δ (sumProductCoordinates p) = (p.1 - p.2) ^ 2 := by
    dsimp [Δ, sumProductCoordinates]
    ring
  have hInto : MapsTo sumProductCoordinates U V := by
    intro p hp
    change 0 < Δ (sumProductCoordinates p)
    rw [hΔp]
    exact sq_pos_of_ne_zero (sub_pos.mpr hp).ne'
  have hBack : MapsTo ψ V U := by
    intro p hp
    have hs := Real.sqrt_pos.mpr hp
    dsimp [U, ψ]
    linarith
  have hLeft : LeftInvOn ψ sumProductCoordinates U := by
    intro p hp
    have hs : Real.sqrt (Δ (sumProductCoordinates p)) = p.1 - p.2 := by
      rw [hΔp, Real.sqrt_sq (sub_nonneg.mpr hp.le)]
    change ((p.1 + p.2 + Real.sqrt (Δ (sumProductCoordinates p))) / 2,
      (p.1 + p.2 - Real.sqrt (Δ (sumProductCoordinates p))) / 2) = p
    rw [hs]
    ext <;> dsimp <;> ring
  have hRight : RightInvOn ψ sumProductCoordinates V := by
    intro p hp
    have hΔ : 0 ≤ Δ p := (show 0 < Δ p from hp).le
    have hs := Real.sq_sqrt hΔ
    dsimp [Δ] at hs
    ext <;> dsimp [sumProductCoordinates, ψ] <;> nlinarith
  have hsmooth (p : Pair) (hp : p ∈ V) : ContDiffAt ℝ 1 ψ p := by
    have hroot : ContDiffAt ℝ 1 (fun z ↦ Real.sqrt (Δ z)) p :=
      hΔC.contDiffAt.sqrt (show 0 < Δ p from hp).ne'
    have hx : ContDiffAt ℝ 1 Prod.fst p := contDiff_fst.contDiffAt
    exact ((hx.add hroot).div_const 2).prodMk ((hx.sub hroot).div_const 2)
  have hb : ((3, 2) : Pair) ∈ V := by norm_num [V]
  have hbase : ψ (3, 2) = (2, 1) := by norm_num [ψ]
  let A := coordinateMatrix 1 1 1 2
  let B := coordinateMatrix 2 (-1) (-1) 1
  have hA : HasFDerivAt sumProductCoordinates A (ψ (3, 2)) := by
    rw [hbase]
    exact sumProductCoordinates_derivative (2, 1)
  have hD : DifferentiableAt ℝ ψ (3, 2) := (hsmooth _ hb).differentiableAt (by decide)
  let D := fderiv ℝ ψ (3, 2)
  have hcomp := hA.comp (3, 2) hD.hasFDerivAt
  have hId : HasFDerivAt (id : Pair → Pair) (A.comp D) (3, 2) := by
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hVc.mem_nhds hb] with p hp
    exact (hRight hp).symm
  have hmatrix : A.comp D = ContinuousLinearMap.id ℝ Pair :=
    hId.unique (hasFDerivAt_id (3, 2))
  have hBA (p : Pair) : B (A p) = p := by
    dsimp only [B, A]
    rw [coordinateMatrix_apply, coordinateMatrix_apply]
    ext <;> dsimp <;> ring
  have hDB : D = B := by
    apply ContinuousLinearMap.ext
    intro t
    have ht : A (D t) = t := congrArg (fun K : Pair →L[ℝ] Pair ↦ K t) hmatrix
    exact (hBA (D t)).symm.trans (congrArg B ht)
  refine ⟨hUc, hVc, hInto, hBack, hLeft, hRight, hP.contDiffOn,
    fun p hp ↦ (hsmooth p hp).contDiffWithinAt, hbase, ⟨B, ?_, ?_⟩, ?_⟩
  · exact hDB ▸ hD.hasFDerivAt
  · intro v
    rw [show B = coordinateMatrix 2 (-1) (-1) 1 from rfl, coordinateMatrix_apply]
    ext <;> dsimp <;> ring
  · intro p
    simp [sumProductCoordinates, add_comm, mul_comm]

/-- Keeping the first coordinate fails near the east point of the unit
circle. Keeping the second coordinate gives a smooth half-plane chart,
whose image of the circle is the slice with second coordinate equal to one. -/
theorem circle_change_of_coordinates :
    let Q : Pair → Pair := fun p ↦ (p.2, p.1 ^ 2 + p.2 ^ 2)
    let U : Set Pair := {p | 0 < p.1}
    let V : Set Pair := {z | z.1 ^ 2 < z.2}
    let ψ : Pair → Pair := fun z ↦ (Real.sqrt (z.2 - z.1 ^ 2), z.1)
    (∀ N : Set Pair, N ∈ 𝓝 ((1, 0) : Pair) →
      ¬ InjOn (fun p : Pair ↦ (p.1, p.1 ^ 2 + p.2 ^ 2)) N) ∧
    IsOpen U ∧ IsOpen V ∧ ((1, 0) : Pair) ∈ U ∧ MapsTo Q U V ∧ MapsTo ψ V U ∧
    LeftInvOn ψ Q U ∧ RightInvOn ψ Q V ∧
    ContDiffOn ℝ 1 Q U ∧ ContDiffOn ℝ 1 ψ V ∧
    (∃ A : Pair →L[ℝ] Pair, HasFDerivAt Q A (1, 0) ∧ ∀ v, A v = (v.2, 2 * v.1)) ∧
    Q '' {p | p ∈ U ∧ p.1 ^ 2 + p.2 ^ 2 = 1} = {z | z ∈ V ∧ z.2 = 1} := by
  intro Q U V ψ
  let Δ (z : Pair) := z.2 - z.1 ^ 2
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hV : IsOpen V := isOpen_lt (continuous_fst.pow 2) continuous_snd
  have hQ : ContDiff ℝ 1 Q := by dsimp [Q]; fun_prop
  have hΔ : ContDiff ℝ 1 Δ := by dsimp [Δ]; fun_prop
  have hQmaps : MapsTo Q U V := by
    intro p hp
    have hp' : 0 < p.1 := hp
    exact lt_add_of_pos_left _ (sq_pos_of_pos hp')
  have hψmaps : MapsTo ψ V U := fun _ hz ↦ Real.sqrt_pos.mpr (sub_pos.mpr hz)
  have hLeft : LeftInvOn ψ Q U := by
    intro p hp
    change (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 - p.2 ^ 2), p.2) = p
    rw [add_sub_cancel_right, Real.sqrt_sq (show 0 ≤ p.1 from hp.le)]
  have hRight : RightInvOn ψ Q V := by
    intro z hz
    change (z.1, Real.sqrt (z.2 - z.1 ^ 2) ^ 2 + z.1 ^ 2) = z
    rw [Real.sq_sqrt (sub_nonneg.mpr hz.le), sub_add_cancel]
  have hψ : ContDiffOn ℝ 1 ψ V := by
    intro z hz
    have hroot : ContDiffAt ℝ 1 (fun y ↦ Real.sqrt (Δ y)) z :=
      hΔ.contDiffAt.sqrt (show 0 < Δ z from sub_pos.mpr hz).ne'
    exact (hroot.prodMk contDiff_fst.contDiffAt).contDiffWithinAt
  refine ⟨?_, hU, hV, by norm_num [U], hQmaps, hψmaps, hLeft, hRight, hQ.contDiffOn, hψ, ?_, ?_⟩
  · intro N hN hInj
    have hplus : ContinuousAt (fun t : ℝ ↦ ((1 : ℝ), t)) 0 := by fun_prop
    have hminus : ContinuousAt (fun t : ℝ ↦ ((1 : ℝ), -t)) 0 := by fun_prop
    have hp : ∀ᶠ t : ℝ in 𝓝 0, ((1 : ℝ), t) ∈ N := hplus.tendsto hN
    have hm : ∀ᶠ t : ℝ in 𝓝 0, ((1 : ℝ), -t) ∈ N := hminus.tendsto (by simpa using hN)
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ((1 : ℝ), t) ∈ N ∧ ((1 : ℝ), -t) ∈ N ∧ 0 < t := by
      filter_upwards [nhdsWithin_le_nhds hp, nhdsWithin_le_nhds hm, self_mem_nhdsWithin]
        with t hpt hmt ht
      exact ⟨hpt, hmt, ht⟩
    obtain ⟨t, hpt, hmt, ht⟩ := hnear.exists
    have hEq := hInj hpt hmt (by simp only [neg_sq])
    have heqt := congrArg Prod.snd hEq
    change t = -t at heqt
    linarith
  · let x : Pair →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let y : Pair →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    let A := coordinateMatrix 0 1 2 0
    have hx : HasFDerivAt (fun p : Pair ↦ p.1) x (1, 0) := x.hasFDerivAt
    have hy : HasFDerivAt (fun p : Pair ↦ p.2) y (1, 0) := y.hasFDerivAt
    refine ⟨A, ?_, fun v ↦ ?_⟩
    · convert hy.prodMk ((hx.pow 2).add (hy.pow 2)) using 1
      apply ContinuousLinearMap.ext
      intro v
      simp [A, coordinateMatrix, x, y, smul_eq_mul]
    · simp only [A, coordinateMatrix_apply, zero_mul, one_mul, zero_add, add_zero]
  · ext z
    constructor
    · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
      exact ⟨hQmaps hp, hc⟩
    · rintro ⟨hz, hc⟩
      refine ⟨ψ z, ⟨hψmaps hz, ?_⟩, hRight hz⟩
      change (Q (ψ z)).2 = 1
      rw [hRight hz, hc]

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def axes : Plane ≃L[ℝ] Pair :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The polynomial map `(x,y) ↦ (x+xy,y+x²)` on the Euclidean plane. -/
noncomputable def mixedPolynomialCoordinates (p : Plane) : Plane :=
  WithLp.toLp 2 ![p 0 + p 0 * p 1, p 1 + p 0 ^ 2]

/-- The local inverse at `(1,1)` has the prescribed linear expansion in
the Euclidean norm. Its differential is read from the inverse matrix. -/
theorem mixed_polynomial_local_inverse_expansion :
    let a : Plane := WithLp.toLp 2 ![1, 0]
    let b : Plane := WithLp.toLp 2 ![1, 1]
    mixedPolynomialCoordinates a = b ∧
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (e : Plane → Plane) = mixedPolynomialCoordinates ∧ a ∈ e.source ∧ b ∈ e.target ∧
      e.symm b = a ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      (∃ B : Plane →L[ℝ] Plane, HasFDerivAt e.symm B b ∧
        ∀ v : Plane, B v = WithLp.toLp 2 ![-v 0 + v 1, 2 * v 0 - v 1]) ∧
      (fun h : Plane ↦ e.symm (b + h) - WithLp.toLp 2 ![1 - h 0 + h 1, 2 * h 0 - h 1])
        =o[𝓝 0] fun h : Plane ↦ h := by
  intro a b
  let f (p : Pair) : Pair := (p.1 + p.1 * p.2, p.2 + p.1 ^ 2)
  have hf : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  have hC : ContDiff ℝ 1 mixedPolynomialCoordinates :=
    axes.symm.toContinuousLinearMap.contDiff.comp (hf.comp axes.toContinuousLinearMap.contDiff)
  have hab : mixedPolynomialCoordinates a = b := by
    ext i
    fin_cases i <;> norm_num [a, b, mixedPolynomialCoordinates, PiLp.toLp_apply]
  let A₀ := coordinateMatrix 1 1 2 1
  let B₀ := coordinateMatrix (-1) 1 2 (-1)
  let A := axes.symm.toContinuousLinearMap.comp (A₀.comp axes.toContinuousLinearMap)
  let B := axes.symm.toContinuousLinearMap.comp (B₀.comp axes.toContinuousLinearMap)
  let x : Pair →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y : Pair →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun p : Pair ↦ p.1) x (1, 0) := x.hasFDerivAt
  have hy : HasFDerivAt (fun p : Pair ↦ p.2) y (1, 0) := y.hasFDerivAt
  have hA₀ : HasFDerivAt f A₀ (1, 0) := by
    convert (hx.add (hx.mul hy)).prodMk (hy.add (hx.pow 2)) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [A₀, coordinateMatrix, x, y, smul_eq_mul]
    ring
  have hA : HasFDerivAt mixedPolynomialCoordinates A a := by
    have hp : HasFDerivAt f A₀ (axes a) := hA₀
    change HasFDerivAt (axes.symm ∘ f ∘ axes) A a
    exact axes.symm.toContinuousLinearMap.hasFDerivAt.comp a
      (hp.comp a axes.toContinuousLinearMap.hasFDerivAt)
  have hL₀ (p : Pair) : B₀ (A₀ p) = p := by
    dsimp only [B₀, A₀]
    rw [coordinateMatrix_apply, coordinateMatrix_apply]
    ext <;> dsimp <;> ring
  have hR₀ (p : Pair) : A₀ (B₀ p) = p := by
    dsimp only [B₀, A₀]
    rw [coordinateMatrix_apply, coordinateMatrix_apply]
    ext <;> dsimp <;> ring
  have hL : Function.LeftInverse B A := by
    intro t
    change axes.symm (B₀ (axes (axes.symm (A₀ (axes t))))) = t
    rw [axes.apply_symm_apply, hL₀, axes.symm_apply_apply]
  have hR : Function.RightInverse B A := by
    intro t
    change axes.symm (A₀ (axes (axes.symm (B₀ (axes t))))) = t
    rw [axes.apply_symm_apply, hR₀, axes.symm_apply_apply]
  let Ae := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hL.injective)
    (LinearMap.range_eq_top.mpr hR.surjective)
  have hInvertible : (fderiv ℝ mixedPolynomialCoordinates a).IsInvertible := ⟨Ae, hA.fderiv.symm⟩
  obtain ⟨e, he, ha, hb₀, _, _, hCs, hDs⟩ :=
    exists_lipschitz_contDiff_local_inverse isOpen_univ hC.contDiffOn (mem_univ a) hInvertible
  have hb : b ∈ e.target := hab ▸ hb₀
  have hbase : e.symm b = a := by simpa only [he, hab] using e.left_inv ha
  obtain ⟨A', hA', hD⟩ := hDs b hb
  have hA'₁ : (A' : Plane →L[ℝ] Plane) = A := by rwa [hbase, hA.fderiv] at hA'
  have hB' : (A'.symm : Plane →L[ℝ] Plane) = B := by
    apply ContinuousLinearMap.ext
    intro v
    apply A'.injective
    change A' (A'.symm v) = A' (B v)
    rw [A'.apply_symm_apply]
    exact ((congrArg (fun C : Plane →L[ℝ] Plane ↦ C (B v)) hA'₁).trans (hR v)).symm
  have hDi := ((hCs b hb).contDiffAt (e.open_target.mem_nhds hb)).differentiableAt (by decide)
  have hHas : HasFDerivAt e.symm B b := (hD.trans hB') ▸ hDi.hasFDerivAt
  have hBcoords (v : Plane) : B v = WithLp.toLp 2 ![-v 0 + v 1, 2 * v 0 - v 1] := by
    apply axes.injective
    change axes (axes.symm (B₀ (axes v))) = _
    rw [axes.apply_symm_apply, show B₀ = coordinateMatrix (-1) 1 2 (-1) from rfl, coordinateMatrix_apply]
    ext <;> dsimp [axes] <;> ring
  have hExpand (v : Plane) : a + B v = WithLp.toLp 2 ![1 - v 0 + v 1, 2 * v 0 - v 1] := by
    rw [hBcoords]
    ext i
    fin_cases i <;> simp [a]
    ring
  refine ⟨hab, e, he, ha, hb, hbase, hCs, ⟨B, hHas, hBcoords⟩, ?_⟩
  simpa only [hbase, sub_add_eq_sub_sub, ← hExpand] using
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hHas)

end MathLibrary.Analysis
