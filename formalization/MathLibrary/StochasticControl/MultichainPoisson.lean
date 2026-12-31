import MathLibrary.StochasticControl.MultichainAbsorption

/-! The absorption projection, Cesàro gain and normalized Poisson equation. -/

open Filter
open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.AverageCost.Kernel

noncomputable section

variable {S : Type*} [Fintype S]

/-- The stationary mean of a column restricted to a closed class. -/
def ClosedClass.classMean {P : Kernel S} (C : P.ClosedClass) (f : S → ℝ) : ℝ :=
  C.stationaryLaw.mean (fun z : ↥C.val => f z)

theorem ClosedClass.classMean_expect {P : Kernel S} (C : P.ClosedClass) (f : S → ℝ) :
    C.classMean (P.expect f) = C.classMean f := by
  unfold ClosedClass.classMean
  rw [← P.restrict_expect C.property.2.1 f]
  exact C.stationaryLaw_spec (fun z => f z)

theorem ClosedClass.classMean_sub {P : Kernel S} (C : P.ClosedClass) (f g : S → ℝ) :
    C.classMean (f - g) = C.classMean f - C.classMean g :=
  C.stationaryLaw.mean_sub _ _

theorem ClosedClass.classMean_const {P : Kernel S} (C : P.ClosedClass) (c : ℝ) :
    C.classMean (fun _ => c) = c :=
  C.stationaryLaw.mean_const _

/-- Math Workspace anchor: h-972e5278386d520b

Take stationary means in the closed classes and mix them by entry probabilities. -/
def recurrentProjection (P : Kernel S) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f x := ∑ C : P.ClosedClass, P.entryProbability C.val x * C.classMean f
  map_add' f g := by
    funext x
    simp only [ClosedClass.classMean, Pi.add_apply, mean_add, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    simp only [ClosedClass.classMean, Pi.smul_apply, smul_eq_mul, mean_scale, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem recurrentProjection_apply (P : Kernel S) (f : S → ℝ) (x : S) :
    P.recurrentProjection f x = ∑ C : P.ClosedClass, P.entryProbability C.val x * C.classMean f :=
  rfl

/-- Math Workspace anchor: h-972e5278386d520b

The projection on a closed class is its stationary mean. -/
theorem recurrentProjection_on_class {P : Kernel S} (C : P.ClosedClass) (f : S → ℝ)
    {x : S} (hx : x ∈ C.val) : P.recurrentProjection f x = C.classMean f := by
  classical
  rw [recurrentProjection_apply, Finset.sum_eq_single C]
  · simp [class_entryProbability_boundary C C hx]
  · intro D _ h
    simp [class_entryProbability_boundary D C hx, h]
  · intro h
    exact (h (Finset.mem_univ C)).elim

/-- Math Workspace anchor: h-972e5278386d520b

Projected columns are harmonic. -/
theorem expect_recurrentProjection (P : Kernel S) (f : S → ℝ) :
    P.expect (P.recurrentProjection f) = P.recurrentProjection f := by
  funext x
  change (P x).mean (fun y => ∑ C : P.ClosedClass, P.entryProbability C.val y * C.classMean f) =
    ∑ C : P.ClosedClass, P.entryProbability C.val x * C.classMean f
  rw [mean_finite_sum]
  apply Finset.sum_congr rfl
  intro C _
  simp_rw [mul_comm _ (C.classMean f)]
  rw [mean_scale]
  exact congrArg (C.classMean f * ·) (congrFun C.property.2.1.entryProbability_harmonic x)

/-- Math Workspace anchor: h-972e5278386d520b

Taking one step before the projection leaves the projection unchanged. -/
theorem recurrentProjection_expect (P : Kernel S) (f : S → ℝ) :
    P.recurrentProjection (P.expect f) = P.recurrentProjection f := by
  funext x
  simp only [recurrentProjection_apply, ClosedClass.classMean_expect]

/-- Math Workspace anchor: h-972e5278386d520b

Applying the absorption projection twice equals applying it once. -/
theorem recurrentProjection_idempotent (P : Kernel S) (f : S → ℝ) :
    P.recurrentProjection (P.recurrentProjection f) = P.recurrentProjection f := by
  funext x
  rw [recurrentProjection_apply, recurrentProjection_apply P f]
  apply Finset.sum_congr rfl
  intro C _
  congr 1
  unfold ClosedClass.classMean
  have h : (fun z : ↥C.val => P.recurrentProjection f z) = fun _ => C.classMean f :=
    funext fun z => recurrentProjection_on_class C f z.property
  rw [h, C.stationaryLaw.mean_const]
  rfl

theorem ClosedClass.harmonic_classMean {P : Kernel S} (C : P.ClosedClass)
    {f : S → ℝ} (hf : P.expect f = f) {x : S} (hx : x ∈ C.val) :
    C.classMean f = f x := by
  have h : (P.restrict C.property.2.1).expect (fun z : ↥C.val => f z) = fun z : ↥C.val => f z := by
    rw [P.restrict_expect, hf]
  obtain ⟨c, hc⟩ := harmonic_constant C.irreducible h
  unfold ClosedClass.classMean
  rw [hc, C.stationaryLaw.mean_const]
  exact (congrFun hc ⟨x, hx⟩).symm

/-- Math Workspace anchor: h-e81efa73dcd42342

The projection fixes every harmonic column. -/
theorem recurrentProjection_eq_of_harmonic [Nonempty S] {P : Kernel S} {f : S → ℝ}
    (hf : P.expect f = f) : P.recurrentProjection f = f := by
  apply harmonic_eq_of_recurrent (P.expect_recurrentProjection f) hf
  intro x hx
  obtain ⟨C, hxC⟩ := mem_recurrentStates.mp hx
  exact (recurrentProjection_on_class C f hxC).trans (C.harmonic_classMean hf hxC)

/-- Math Workspace anchor: h-cf6125eeade89800

Each closed class may be given an independent constant in a harmonic column. -/
theorem harmonic_of_class_constants (P : Kernel S) (c : P.ClosedClass → ℝ) :
    ∃ u : S → ℝ, P.expect u = u ∧ ∀ (C : P.ClosedClass) (x : S), x ∈ C.val → u x = c C := by
  classical
  let f (x : S) := if h : ∃ C : P.ClosedClass, x ∈ C.val then c h.choose else 0
  refine ⟨P.recurrentProjection f, P.expect_recurrentProjection f, fun C x hx => ?_⟩
  rw [recurrentProjection_on_class C f hx]
  have hf : (fun z : ↥C.val => f z) = fun _ => c C := by
    funext z
    have hz : ∃ D : P.ClosedClass, (z : S) ∈ D.val := ⟨C, z.property⟩
    exact (dif_pos hz).trans (congrArg c (ClosedClass.eq_of_mem hz.choose_spec z.property))
  unfold ClosedClass.classMean
  rw [hf, C.stationaryLaw.mean_const]

private def expectLinear (P : Kernel S) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun := P.expect
  map_add' := P.expect_add
  map_smul' a f := P.expect_scale a f

private theorem expectLinear_apply (P : Kernel S) (f : S → ℝ) :
    expectLinear P f = P.expect f := rfl

/-- Adding the absorption projection makes the Poisson operator invertible. -/
private def normalizedPoissonMap (P : Kernel S) : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  LinearMap.id - expectLinear P + P.recurrentProjection

private theorem normalizedPoissonMap_apply (P : Kernel S) (f : S → ℝ) :
    normalizedPoissonMap P f = f - P.expect f + P.recurrentProjection f := rfl

private theorem recurrentProjection_normalizedPoissonMap (P : Kernel S) (f : S → ℝ) :
    P.recurrentProjection (normalizedPoissonMap P f) = P.recurrentProjection f := by
  rw [normalizedPoissonMap_apply, map_add, map_sub, recurrentProjection_expect,
    recurrentProjection_idempotent, sub_self, zero_add]

private theorem normalizedPoissonMap_injective [Nonempty S] (P : Kernel S) :
    Function.Injective (normalizedPoissonMap P) := by
  apply (injective_iff_map_eq_zero (normalizedPoissonMap P)).2
  intro f hf
  have hproj : P.recurrentProjection f = 0 := by
    rw [← recurrentProjection_normalizedPoissonMap, hf, map_zero]
  have hharm : P.expect f = f := by
    rw [normalizedPoissonMap_apply, hproj, add_zero] at hf
    exact (sub_eq_zero.mp hf).symm
  exact (recurrentProjection_eq_of_harmonic hharm).symm.trans hproj

/-- Math Workspace anchor: h-e81efa73dcd42342

The centered vector Poisson equation has a unique solution. -/
theorem multichain_poisson [Nonempty S] (P : Kernel S) (r : S → ℝ) :
    ∃! h : S → ℝ, h - P.expect h = r - P.recurrentProjection r ∧ P.recurrentProjection h = 0 := by
  obtain ⟨h, hh⟩ := LinearMap.surjective_of_injective (normalizedPoissonMap_injective P)
    (r - P.recurrentProjection r)
  have hp : P.recurrentProjection h = 0 := by
    rw [← recurrentProjection_normalizedPoissonMap, hh, map_sub,
      recurrentProjection_idempotent, sub_self]
  refine ⟨h, ⟨?_, hp⟩, ?_⟩
  · simpa only [normalizedPoissonMap_apply, hp, add_zero] using hh
  · intro f hf
    apply normalizedPoissonMap_injective P
    rw [hh, normalizedPoissonMap_apply, hf.2, add_zero, hf.1]

/-- Math Workspace anchor: h-e81efa73dcd42342

All other solutions differ by a harmonic column. -/
theorem multichain_poisson_difference (P : Kernel S) {h f v : S → ℝ}
    (hh : h - P.expect h = v) :
    f - P.expect f = v ↔ P.expect (f - h) = f - h := by
  rw [expect_sub, ← hh]
  constructor <;> intro he <;> funext x <;>
    have hx := congrFun he x <;> simp only [Pi.sub_apply] at hx ⊢ <;> linarith only [hx]

/-- Math Workspace anchor: h-e6213b412e969aee

Subtract the harmonic projection from any unnormalized solution. -/
theorem multichain_poisson_normalize (P : Kernel S) {r f : S → ℝ}
    (hf : f - P.expect f = r - P.recurrentProjection r) :
    (f - P.recurrentProjection f) - P.expect (f - P.recurrentProjection f) =
      r - P.recurrentProjection r ∧ P.recurrentProjection (f - P.recurrentProjection f) = 0 := by
  constructor
  · rw [expect_sub, expect_recurrentProjection, ← hf]
    abel
  · rw [map_sub, recurrentProjection_idempotent, sub_self]

/-- The exact finite ledger for a harmonic gain column and any Poisson solution. -/
theorem multichain_poisson_ledger (P : Kernel S) {r h : S → ℝ}
    (hh : h - P.expect h = r - P.recurrentProjection r) (N : ℕ) (x : S) :
    P.ledger r N x = (N : ℝ) * P.recurrentProjection r x + h x - (P.power N).expect h x := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
      rw [P.ledger_succ, P.power_succ_expect, Nat.cast_succ]
      change r x + P.expect (P.ledger r N) x = _
      rw [show P.ledger r N = (fun y => (N : ℝ) * P.recurrentProjection r y) + h -
          (P.power N).expect h from funext ih, P.expect_sub, P.expect_add, P.expect_scale,
          P.expect_recurrentProjection]
      have hx := congrFun hh x
      simp only [Pi.add_apply, Pi.sub_apply] at hx ⊢
      linarith only [hx]

/-- The step-normalized expected ledger converges to the absorption-weighted gain. -/
theorem multichain_expected_average [Nonempty S] (P : Kernel S) (r : S → ℝ) (x : S) :
    Tendsto (fun N : ℕ => P.ledger r N x / N) atTop (𝓝 (P.recurrentProjection r x)) := by
  obtain ⟨h, ⟨hh, _⟩, _⟩ := P.multichain_poisson r
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (span h / ε) 0)
  refine ⟨N₀, fun N hN => ?_⟩
  have hcast : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := ((le_max_right _ _).trans_lt hN₀).trans_le hcast
  rw [Real.dist_eq, multichain_poisson_ledger P hh]
  have he : ((N : ℝ) * P.recurrentProjection r x + h x - (P.power N).expect h x) / N -
      P.recurrentProjection r x = (h x - (P.power N).expect h x) / N := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hpos]
  refine (div_le_div_of_nonneg_right (endpoint_span_bound P h N x) hpos.le).trans_lt ?_
  rw [div_lt_iff₀ hpos, mul_comm]
  exact (div_lt_iff₀ hε).mp (((le_max_left _ _).trans_lt hN₀).trans_le hcast)

/-- Math Workspace anchor: h-e6213b412e969aee

A scalar gain is possible exactly when every recurrent class has that mean. -/
theorem scalar_poisson_iff_classMeans [Nonempty S] (P : Kernel S) (r : S → ℝ) (g : ℝ) :
    (∃ h : S → ℝ, h - P.expect h = r - fun _ => g) ↔
      ∀ C : P.ClosedClass, C.classMean r = g := by
  constructor
  · rintro ⟨h, hh⟩ C
    have hmean := congrArg C.classMean hh
    rw [C.classMean_sub, C.classMean_sub, C.classMean_expect, C.classMean_const, sub_self] at hmean
    exact sub_eq_zero.mp hmean.symm
  · intro hmean
    have hproj : P.recurrentProjection r = fun _ => g := by
      funext x
      simp only [recurrentProjection_apply, hmean, ← Finset.sum_mul, P.sum_class_entryProbabilities,
        one_mul]
    obtain ⟨h, ⟨hh, _⟩, _⟩ := P.multichain_poisson r
    exact ⟨h, hproj ▸ hh⟩

end

end MathLibrary.StochasticControl.AverageCost.Kernel
