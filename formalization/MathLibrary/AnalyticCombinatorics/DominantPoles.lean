import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

set_option autoImplicit false
open Polynomial Finset Set Filter
open scoped Topology Polynomial Asymptotics
noncomputable section
namespace MathLibrary.AnalyticCombinatorics

def poleSet (Q : ℂ[X]) : Finset ℂ := Q.roots.toFinset
def poleMultiplicity (Q : ℂ[X]) (a : ℂ) : ℕ := Q.rootMultiplicity a
def poleFactor (a : ℂ) : ℂ[X] := X-C a

def poleProduct (Q : ℂ[X]) : ℂ[X] :=
  ∏ a ∈ poleSet Q, (poleFactor a)^(poleMultiplicity Q a)

def poleRest (Q : ℂ[X]) (a : ℂ) : ℂ[X] :=
  ∏ b ∈ (poleSet Q).erase a, (poleFactor b)^(poleMultiplicity Q b)

def rationalFunction (P Q : ℂ[X]) (z : ℂ) : ℂ := P.eval z / Q.eval z

def clearedNumerator (Q H : ℂ[X]) (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ) : ℂ[X] :=
  H * poleProduct Q +
    ∑ a ∈ poleSet Q, ∑ j, C (c a j) * (poleFactor a)^j.val * poleRest Q a

def normalizedPoleCoeff (Q : ℂ[X]) (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (a : ℂ) (j : Fin (poleMultiplicity Q a)) : ℂ :=
  c a j.rev / (-a)^(j.val+1)

private theorem pole_mem_root (Q : ℂ[X]) (hQ : Q ≠ 0) {a : ℂ} :
    a ∈ poleSet Q ↔ Q.eval a = 0 := by
  rw [poleSet, Multiset.mem_toFinset, Polynomial.mem_roots hQ]
  rfl

private theorem pole_multiplicity_pos (Q : ℂ[X]) (hQ : Q ≠ 0) {a : ℂ}
    (ha : a ∈ poleSet Q) : 0 < poleMultiplicity Q a :=
  (Polynomial.rootMultiplicity_pos hQ).2 ((pole_mem_root Q hQ).mp ha)

private theorem poleSet_nonzero (Q : ℂ[X]) (hQ0 : Q.eval 0 ≠ 0)
    {a : ℂ} (ha : a ∈ poleSet Q) : a ≠ 0 := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  intro h; subst a
  exact hQ0 ((pole_mem_root Q hQ).mp ha)

private theorem denominator_factorization (Q : ℂ[X]) :
    Q = C Q.leadingCoeff * poleProduct Q := by
  conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots, Polynomial.prod_multiset_root_eq_finset_root]
  rfl

private theorem root_factorization (Q : ℂ[X]) {a : ℂ} (ha : a ∈ poleSet Q) :
    poleProduct Q = (poleFactor a)^(poleMultiplicity Q a) * poleRest Q a := by
  symm
  exact Finset.mul_prod_erase (poleSet Q) (fun b => (poleFactor b)^(poleMultiplicity Q b)) ha

private theorem poleRest_eval_ne_zero (Q : ℂ[X]) (a : ℂ) :
    (poleRest Q a).eval a ≠ 0 := by
  rw [poleRest, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  rw [Polynomial.eval_pow, poleFactor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)

private theorem smaller_degree_constant (p : ℂ[X]) (hp : p.degree < (1:WithBot ℕ)) :
    p = C (p.coeff 0) := by
  by_cases h0 : p=0
  · simp [h0]
  rw [Polynomial.degree_eq_natDegree h0] at hp
  apply Polynomial.eq_C_of_natDegree_le_zero
  have hh : p.natDegree < 1 := WithBot.coe_lt_coe.mp hp
  omega

private theorem poleFactor_pairwise (Q : ℂ[X]) :
    Set.Pairwise (↑(poleSet Q)) (fun a b => IsCoprime (poleFactor a) (poleFactor b)) := by
  intro a ha b hb hab
  exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr hab).isUnit)

/-- Math Workspace anchor: h-ec924b631691a7f6 -/
theorem rational_partial_fraction_cleared (P Q : ℂ[X]) :
    ∃ H c, C Q.leadingCoeff⁻¹ * P = clearedNumerator Q H c := by
  classical
  obtain ⟨H,r,hr,he⟩ :=
    Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow
      (s := poleSet Q) (g := poleFactor) (C Q.leadingCoeff⁻¹ * P)
      (fun a ha => monic_X_sub_C a) (poleFactor_pairwise Q) (poleMultiplicity Q)
  refine ⟨H,fun a j => (r a j).coeff 0,?_⟩
  rw [he, clearedNumerator, poleProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro j hj
  rw [← smaller_degree_constant (r a j) (by simpa [poleFactor] using hr a ha j)]
  rfl

/-- Math Workspace anchor: h-751e43f837c2f2e2 -/
theorem rational_partial_fraction_cleared_unique (Q H₁ H₂ : ℂ[X])
    (c₁ c₂ : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (h : clearedNumerator Q H₁ c₁ = clearedNumerator Q H₂ c₂) :
    H₁ = H₂ ∧ ∀ a ∈ poleSet Q, c₁ a = c₂ a := by
  have hdeg (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ) :
      ∀ a ∈ poleSet Q, ∀ j, (C (c a j)).degree < (poleFactor a).degree := by
    intro a ha j
    rw [poleFactor, degree_X_sub_C]
    exact (degree_C_le : (C (c a j)).degree ≤ 0).trans_lt (by decide)
  obtain ⟨he, hcs⟩ := Polynomial.quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique
      (g:=poleFactor) (fun a ha => monic_X_sub_C a) (poleFactor_pairwise Q)
      (hdeg c₁) (hdeg c₂) h
  refine ⟨he,?_⟩
  intro a ha
  funext j
  exact C_injective (congrFun (hcs a ha) j)

private theorem cleared_eval_at_root (Q H : ℂ[X])
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    {a : ℂ} (ha : a ∈ poleSet Q) (hm : 0 < poleMultiplicity Q a) :
    (clearedNumerator Q H c).eval a =
      c a ⟨0,hm⟩ * (poleRest Q a).eval a := by
  classical
  rw [clearedNumerator, root_factorization Q ha]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_finset_sum, Polynomial.eval_C, poleFactor, Polynomial.eval_sub,
    Polynomial.eval_X, sub_self, zero_pow hm.ne', zero_mul, mul_zero, zero_add]
  have hother (b : ℂ) (hb : b ∈ poleSet Q) (hba : b ≠ a) : (poleRest Q b).eval a = 0 := by
    have ha' : a ∈ (poleSet Q).erase b := Finset.mem_erase.mpr ⟨hba.symm,ha⟩
    rw [poleRest, Polynomial.eval_prod]
    apply Finset.prod_eq_zero ha'
    rw [Polynomial.eval_pow, poleFactor, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow hm.ne']
  rw [Finset.sum_eq_single a]
  · rw [Fintype.sum_eq_single ⟨0,hm⟩]
    · simp
    · intro j hne
      have hj : j.val ≠ 0 := by
        intro hz; apply hne; exact Fin.ext hz
      simp [zero_pow hj]
  · intro b hb hba
    simp [hother b hb hba]
  · exact fun h => (h ha).elim

/-- Math Workspace anchor: h-ec924b631691a7f6 -/
theorem rational_partial_fraction_top_nonzero (P Q H : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0) (hcop : IsCoprime P Q)
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (hc : C Q.leadingCoeff⁻¹ * P = clearedNumerator Q H c)
    (a : ℂ) (ha : a ∈ poleSet Q) :
    c a ⟨0,pole_multiplicity_pos Q (by rintro rfl; simp at hQ0) ha⟩ ≠ 0 := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  have hm := pole_multiplicity_pos Q hQ ha
  have hP : P.eval a ≠ 0 := by
    have h := aeval_ne_zero_of_isCoprime hcop a
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      h.resolve_right (by simpa only [Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id] using (not_ne_iff.mpr ((pole_mem_root Q hQ).mp ha)))
  have he := congrArg (Polynomial.eval a) hc
  rw [Polynomial.eval_mul, Polynomial.eval_C, cleared_eval_at_root Q H c ha hm] at he
  intro hz
  rw [hz, zero_mul] at he
  exact (mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr hQ)) hP) he


/-- Math Workspace anchor: h-ec924b631691a7f6 -/
theorem rational_partial_fraction_pointwise (P Q H : ℂ[X])
    (hQ : Q ≠ 0)
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (hc : C Q.leadingCoeff⁻¹ * P = clearedNumerator Q H c)
    (z : ℂ) (hz : Q.eval z ≠ 0) :
    rationalFunction P Q z =
      H.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        c a j.rev / (z-a)^(j.val+1) := by
  classical
  have hprod : (poleProduct Q).eval z ≠ 0 := by
    intro hz0
    apply hz
    conv_lhs => rw [denominator_factorization Q]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hz0, mul_zero]
  have hp : rationalFunction P Q z =
      (C Q.leadingCoeff⁻¹ * P).eval z / (poleProduct Q).eval z := by
    rw [rationalFunction, Polynomial.eval_mul, Polynomial.eval_C]
    conv_lhs => rw [denominator_factorization Q, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [leadingCoeff_ne_zero.mpr hQ]
  rw [hp, hc, clearedNumerator]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finset_sum,
    Polynomial.eval_C, Polynomial.eval_pow, poleFactor, Polynomial.eval_sub, Polynomial.eval_X]
  rw [add_div, mul_div_cancel_right₀ _ hprod, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : z-a ≠ 0 := by
    intro h
    apply hz
    have : z=a := sub_eq_zero.mp h
    rw [this]
    exact (pole_mem_root Q hQ).mp ha
  have hre : (poleProduct Q).eval z = (z-a)^(poleMultiplicity Q a)*(poleRest Q a).eval z := by
    rw [root_factorization Q ha, Polynomial.eval_mul, Polynomial.eval_pow,
      poleFactor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hr : (poleRest Q a).eval z ≠ 0 := by
    intro h; exact hprod (by rw [hre,h,mul_zero])
  rw [Finset.sum_div, ← Equiv.sum_comp Fin.revPerm]
  apply Fintype.sum_congr
  intro j
  rw [Fin.revPerm_apply, hre]
  field_simp
  rw [mul_assoc, ← pow_add, Fin.val_rev, Nat.sub_add_cancel (by have := j.isLt; omega)]

/-- Math Workspace anchor: h-ec924b631691a7f6 -/
theorem rational_partial_fraction_normalized (P Q H : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0)
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (hc : C Q.leadingCoeff⁻¹ * P = clearedNumerator Q H c)
    (z : ℂ) (hz : Q.eval z ≠ 0) :
    rationalFunction P Q z =
      H.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        normalizedPoleCoeff Q c a j / (1-z/a)^(j.val+1) := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  rw [rational_partial_fraction_pointwise P Q H hQ c hc z hz]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Fintype.sum_congr
  intro j
  have ha0 := poleSet_nonzero Q hQ0 ha
  rw [normalizedPoleCoeff, div_div, ← mul_pow]
  congr 2
  field_simp
  ring

/-- The coefficient of the highest normalized pole term is genuinely the
nonzero limit of the rational function after removing the pole, along
the punctured neighborhood.
Math Workspace anchor: h-ec924b631691a7f6 -/
theorem rational_partial_fraction_top_limit (P Q H : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0) (hcop : IsCoprime P Q)
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (hc : C Q.leadingCoeff⁻¹ * P = clearedNumerator Q H c)
    (a : ℂ) (ha : a ∈ poleSet Q) :
    let hm := pole_multiplicity_pos Q (by rintro rfl; simp at hQ0) ha
    let A := c a ⟨0,hm⟩ / (-a)^(poleMultiplicity Q a)
    A ≠ 0 ∧ Tendsto (fun z : ℂ => (1-z/a)^(poleMultiplicity Q a)*rationalFunction P Q z)
      (𝓝[≠] a) (𝓝 A) := by
  dsimp
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  have ha0 := poleSet_nonzero Q hQ0 ha
  have hm := pole_multiplicity_pos Q hQ ha
  have hlc := leadingCoeff_ne_zero.mpr hQ
  have hr := poleRest_eval_ne_zero Q a
  have he := congrArg (Polynomial.eval a) hc
  rw [Polynomial.eval_mul, Polynomial.eval_C, cleared_eval_at_root Q H c ha hm] at he
  refine ⟨div_ne_zero (rational_partial_fraction_top_nonzero P Q H hQ0 hcop c hc a ha)
    (pow_ne_zero _ (neg_ne_zero.mpr ha0)),?_⟩
  have factor (z : ℂ) : Q.eval z =
      Q.leadingCoeff*(z-a)^(poleMultiplicity Q a)*(poleRest Q a).eval z := by
    conv_lhs => rw [denominator_factorization Q, root_factorization Q ha]
    simp [poleFactor,mul_assoc]
  have hcont : ContinuousAt (fun z : ℂ =>
      (Q.leadingCoeff⁻¹ * P.eval z / (poleRest Q a).eval z) / (-a)^(poleMultiplicity Q a)) a := by
    have hpcont : ContinuousAt (fun z : ℂ => Q.leadingCoeff⁻¹ * P.eval z) a := by fun_prop
    have hrcont : ContinuousAt (fun z : ℂ => (poleRest Q a).eval z) a := by fun_prop
    exact (hpcont.div hrcont hr).div_const _
  have hlim : Tendsto (fun z : ℂ =>
      (Q.leadingCoeff⁻¹ * P.eval z / (poleRest Q a).eval z) / (-a)^(poleMultiplicity Q a))
      (𝓝[≠] a) (𝓝 (c a ⟨0,hm⟩ / (-a)^(poleMultiplicity Q a))) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    have hval : Q.leadingCoeff⁻¹*P.eval a/(poleRest Q a).eval a = c a ⟨0,hm⟩ := by
      rw [he, mul_div_cancel_right₀ _ hr]
    rw [hval] at ht
    exact ht
  refine hlim.congr' ?_
  have hRest : ∀ᶠ z in 𝓝 a, (poleRest Q a).eval z ≠ 0 :=
    ((show ContinuousAt (fun z : ℂ => (poleRest Q a).eval z) a by fun_prop).eventually_ne hr)
  filter_upwards [nhdsWithin_le_nhds hRest, self_mem_nhdsWithin] with z hz hz'
  have hza : z-a ≠ 0 := sub_ne_zero.mpr (by simpa using hz')
  have hp : 1-z/a = (z-a)/(-a) := by field_simp; ring
  rw [rationalFunction, factor, hp, div_pow]
  field_simp


/-- Actual analytic Taylor expansion of the polynomial part. -/
private theorem polynomial_series (H : ℂ[X]) :
    HasFPowerSeriesAt (fun z : ℂ => H.eval z)
      (FormalMultilinearSeries.ofScalars ℂ (H.coeff)) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ H.coeff
  have hp : p.radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
    filter_upwards [eventually_ge_atTop (H.natDegree+1)] with n hn
    apply FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨⊤, ⟨by rw [hp], by simp, ?_⟩⟩
  intro y hy
  change HasSum (fun n => p n fun _ => y) (H.eval (0+y))
  simp only [zero_add, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [Polynomial.eval_eq_sum_range]
  exact hasSum_sum_of_ne_finset_zero (s := Finset.range (H.natDegree+1)) (fun n hn => by
    rw [coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range, not_lt] at hn; omega), zero_mul])

private theorem series_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ → ℂ) (b : ι → ℕ → ℂ)
    (h : ∀ i ∈ s, HasFPowerSeriesAt (f i) (FormalMultilinearSeries.ofScalars ℂ (b i)) 0) :
    HasFPowerSeriesAt (fun z => ∑ i ∈ s, f i z)
      (FormalMultilinearSeries.ofScalars ℂ fun n => ∑ i ∈ s, b i n) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    have hz := polynomial_series (0:ℂ[X])
    simpa using hz
  | insert i s hi ih =>
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hsum := (h i (Finset.mem_insert_self i s)).add hs
    rw [← FormalMultilinearSeries.ofScalars_add] at hsum
    simpa [Finset.sum_insert hi, Pi.add_apply] using hsum

private theorem normalized_pole_term_series (a C₀ : ℂ) (ha : a ≠ 0) (j : ℕ) :
    HasFPowerSeriesAt (fun z : ℂ => C₀/(1-z/a)^(j+1))
      (FormalMultilinearSeries.ofScalars ℂ
        fun n => C₀ * ((n+j).choose j:ℂ) * a⁻¹^n) 0 := by
  have h := (Complex.one_div_sub_pow_hasFPowerSeriesOnBall_zero j ha).hasFPowerSeriesAt
  have hp := h.const_smul (c:=C₀*a^(j+1))
  rw [← FormalMultilinearSeries.ofScalars_smul] at hp
  have he : ((C₀*a^(j+1)) • (fun n : ℕ => (a^(n+j+1))⁻¹*((j+n).choose j:ℂ))) =
      (fun n : ℕ => C₀*((n+j).choose j:ℂ)*a⁻¹^n) := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, Nat.add_comm j n]
    have he : a^(n+j+1) = a^n * a^(j+1) := by
      rw [show n+j+1 = n+(j+1) by omega, pow_add]
    rw [he, inv_pow]
    field_simp [ha]
  rw [he] at hp
  convert hp using 1
  funext z
  change C₀/(1-z/a)^(j+1) = (C₀*a^(j+1))*(1/(a-z)^(j+1))
  have hez : 1-z/a = (a-z)/a := by field_simp
  rw [hez, div_pow]
  field

/-- The coefficient extraction in (2.1) is the genuine Taylor series of
the actual rational function at the origin.
Math Workspace anchor: h-ec924b631691a7f6 -/
theorem rational_partial_fraction_series (P Q H : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0)
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (hc : C Q.leadingCoeff⁻¹ * P = clearedNumerator Q H c) :
    HasFPowerSeriesAt (rationalFunction P Q)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        H.coeff n + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
          normalizedPoleCoeff Q c a j * ((n+j.val).choose j.val:ℂ) * a⁻¹^n) 0 := by
  classical
  have hsum := series_finset_sum (poleSet Q)
    (fun a z => ∑ j : Fin (poleMultiplicity Q a),
      normalizedPoleCoeff Q c a j/(1-z/a)^(j.val+1))
    (fun a n => ∑ j : Fin (poleMultiplicity Q a),
      normalizedPoleCoeff Q c a j*((n+j.val).choose j.val:ℂ)*a⁻¹^n)
    (fun a ha => series_finset_sum Finset.univ
      (fun j : Fin (poleMultiplicity Q a) => fun z => normalizedPoleCoeff Q c a j/(1-z/a)^(j.val+1))
      (fun j n => normalizedPoleCoeff Q c a j*((n+j.val).choose j.val:ℂ)*a⁻¹^n)
      (fun j hj => normalized_pole_term_series a _ (poleSet_nonzero Q hQ0 ha) j.val))
  have h := (polynomial_series H).add hsum
  rw [← FormalMultilinearSeries.ofScalars_add] at h
  apply h.congr
  filter_upwards [Q.continuousAt.eventually_ne hQ0] with z hz
  exact (rational_partial_fraction_normalized P Q H hQ0 c hc z hz).symm

/-- The actual finite pole set and its multiplicities, polynomial part,
Taylor coefficients, and highest Laurent limits are all produced from
the reduced rational function. This also allows a constant denominator,
so the two sums in Lemma 2.3 are then empty.
Math Workspace anchor: h-ec924b631691a7f6 -/
theorem rational_partial_fraction_full (P Q : ℂ[X]) (hQ0 : Q.eval 0 ≠ 0) (hcop : IsCoprime P Q) :
    ∃ (H : ℂ[X]) (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ),
      (∀ z, Q.eval z ≠ 0 → rationalFunction P Q z =
      H.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        normalizedPoleCoeff Q c a j/(1-z/a)^(j.val+1)) ∧
      HasFPowerSeriesAt (rationalFunction P Q)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        H.coeff n + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
          normalizedPoleCoeff Q c a j * ((n+j.val).choose j.val:ℂ) * a⁻¹^n) 0 ∧
      (∀ (a : ℂ) (ha : a ∈ poleSet Q),
        let hm := pole_multiplicity_pos Q (by rintro rfl; simp at hQ0) ha
        let A := c a ⟨0,hm⟩ / (-a)^(poleMultiplicity Q a)
        A ≠ 0 ∧ Tendsto (fun z : ℂ => (1-z/a)^(poleMultiplicity Q a)*
          rationalFunction P Q z) (𝓝[≠] a) (𝓝 A)) := by
  obtain ⟨H,c,hc⟩ := rational_partial_fraction_cleared P Q
  refine ⟨H,c,fun z hz => rational_partial_fraction_normalized P Q H hQ0 c hc z hz,
    rational_partial_fraction_series P Q H hQ0 c hc,?_⟩
  intro a ha
  exact rational_partial_fraction_top_limit P Q H hQ0 hcop c hc a ha


/-- Math Workspace anchor: h-ec924b631691a7f6 -/
theorem isCoprime_iff_no_common_complex_root (P Q : ℂ[X]) :
    IsCoprime P Q ↔ ∀ a : ℂ, P.eval a ≠ 0 ∨ Q.eval a ≠ 0 := by
  constructor
  · intro h a
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
      using aeval_ne_zero_of_isCoprime h a
  · intro h
    rw [← gcd_isUnit_iff]
    by_contra hu
    have hd : (gcd P Q).degree ≠ 0 :=
      fun hdeg => hu (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg)
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (gcd P Q) hd
    obtain ⟨p,hp⟩ := gcd_dvd_left P Q
    obtain ⟨q,hq⟩ := gcd_dvd_right P Q
    have he : (gcd P Q).eval a = 0 := ha
    rcases h a with hP|hQ
    · apply hP; rw [hp, Polynomial.eval_mul, he, zero_mul]
    · apply hQ; rw [hq, Polynomial.eval_mul, he, zero_mul]

/-- Math Workspace anchor: h-ec924b631691a7f6 -/
theorem normalizedPoleCoeff_highest (Q : ℂ[X])
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (a : ℂ) (hm : 0 < poleMultiplicity Q a) :
    let j : Fin (poleMultiplicity Q a) := ⟨0,hm⟩
    normalizedPoleCoeff Q c a j.rev = c a j / (-a)^(poleMultiplicity Q a) := by
  dsimp [normalizedPoleCoeff]
  rw [Fin.rev_rev]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ poleMultiplicity Q a)]

/-- Math Workspace anchor: h-ec924b631691a7f6 -/
theorem rational_partial_fraction_lemma_2_3 (P Q : ℂ[X]) (hQ0 : Q.eval 0 ≠ 0)
    (hcop : ∀ a : ℂ, P.eval a ≠ 0 ∨ Q.eval a ≠ 0) :
    ∃ (H : ℂ[X]) (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ),
      (∀ z, Q.eval z ≠ 0 → rationalFunction P Q z =
      H.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        normalizedPoleCoeff Q c a j/(1-z/a)^(j.val+1)) ∧
      HasFPowerSeriesAt (rationalFunction P Q)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        H.coeff n + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
          normalizedPoleCoeff Q c a j * ((n+j.val).choose j.val:ℂ) * a⁻¹^n) 0 ∧
      (∀ (a : ℂ) (ha : a ∈ poleSet Q),
        let hm := pole_multiplicity_pos Q (by rintro rfl; simp at hQ0) ha
        let j : Fin (poleMultiplicity Q a) := ⟨0,hm⟩
        normalizedPoleCoeff Q c a j.rev ≠ 0 ∧
          Tendsto (fun z : ℂ => (1-z/a)^(poleMultiplicity Q a)*rationalFunction P Q z)
            (𝓝[≠] a) (𝓝 (normalizedPoleCoeff Q c a j.rev))) := by
  obtain ⟨H,c,h,hseries,htop⟩ := rational_partial_fraction_full P Q hQ0
    ((isCoprime_iff_no_common_complex_root P Q).mpr hcop)
  refine ⟨H,c,h,hseries,?_⟩
  intro a ha
  have hm := pole_multiplicity_pos Q (by rintro rfl; simp at hQ0) ha
  dsimp
  have he := normalizedPoleCoeff_highest Q c a hm
  dsimp at he
  rw [he]
  exact htop a ha

/-- Math Workspace anchor: h-ec924b631691a7f6 -/
theorem constant_denominator_no_poles (Q : ℂ[X]) (hq : Q.natDegree = 0) :
    poleSet Q = ∅ := by
  rw [poleSet]
  conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hq, Polynomial.roots_C]
  rfl


/-- The normalized representation is unique, not just the cleared polynomial identity:
use equality on the complement of the actual finite root set to recover a
polynomial identity and then invoke Mathlib's unique decomposition.
Math Workspace anchor: h-751e43f837c2f2e2 -/
theorem rational_partial_fraction_normalized_unique (Q H₁ H₂ : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0)
    (c₁ c₂ : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (he : ∀ z : ℂ, Q.eval z ≠ 0 →
      H₁.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        normalizedPoleCoeff Q c₁ a j/(1-z/a)^(j.val+1) =
      H₂.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        normalizedPoleCoeff Q c₂ a j/(1-z/a)^(j.val+1)) :
    H₁ = H₂ ∧ ∀ a ∈ poleSet Q, c₁ a = c₂ a := by
  classical
  let P₁ := C Q.leadingCoeff * clearedNumerator Q H₁ c₁
  let P₂ := C Q.leadingCoeff * clearedNumerator Q H₂ c₂
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  have hlc := leadingCoeff_ne_zero.mpr hQ
  have hc₁ : C Q.leadingCoeff⁻¹ * P₁ = clearedNumerator Q H₁ c₁ := by
    dsimp [P₁]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, one_mul]
  have hc₂ : C Q.leadingCoeff⁻¹ * P₂ = clearedNumerator Q H₂ c₂ := by
    dsimp [P₂]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, one_mul]
  have hp : P₁=P₂ := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hInf := (Set.infinite_univ : (Set.univ : Set ℂ).Infinite).diff (poleSet Q).finite_toSet
    apply hInf.mono
    intro z hz
    have hzQ : Q.eval z ≠ 0 := fun h => hz.2 ((pole_mem_root Q hQ).mpr h)
    have h1 := rational_partial_fraction_normalized P₁ Q H₁ hQ0 c₁ hc₁ z hzQ
    have h2 := rational_partial_fraction_normalized P₂ Q H₂ hQ0 c₂ hc₂ z hzQ
    have h := h1.trans ((he z hzQ).trans h2.symm)
    change P₁.eval z = P₂.eval z
    apply (div_left_inj' hzQ).mp
    exact h
  apply rational_partial_fraction_cleared_unique Q H₁ H₂ c₁ c₂
  rw [← hc₁, ← hc₂, hp]

/-- Math Workspace anchor: h-751e43f837c2f2e2 -/
theorem normalizedPoleCoeff_unique (Q H₁ H₂ : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0)
    (c₁ c₂ : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (he : ∀ z : ℂ, Q.eval z ≠ 0 →
      H₁.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        normalizedPoleCoeff Q c₁ a j/(1-z/a)^(j.val+1) =
      H₂.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        normalizedPoleCoeff Q c₂ a j/(1-z/a)^(j.val+1)) :
    H₁ = H₂ ∧ ∀ a ∈ poleSet Q, ∀ j : Fin (poleMultiplicity Q a),
      normalizedPoleCoeff Q c₁ a j = normalizedPoleCoeff Q c₂ a j := by
  obtain ⟨hh, hc⟩ := rational_partial_fraction_normalized_unique Q H₁ H₂ hQ0 c₁ c₂ he
  exact ⟨hh,fun a ha j => by simp [normalizedPoleCoeff, hc a ha]⟩


def rationalCoefficient (Q H : ℂ[X]) (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (n : ℕ) : ℂ :=
  H.coeff n + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
    normalizedPoleCoeff Q c a j * ((n+j.val).choose j.val:ℂ) * a⁻¹^n

def poleCoeffTerm (a C₀ : ℂ) (j n : ℕ) : ℂ :=
    C₀ * ((n+j).choose j : ℂ) * a⁻¹^n

private theorem binomial_coeff_bigO_pow (a C₀ : ℂ) (j : ℕ) :
    (poleCoeffTerm a C₀ j) =O[atTop] (fun n : ℕ => (n:ℂ)^j*a⁻¹^n) := by
  apply Asymptotics.IsBigO.of_bound (‖C₀‖*((j:ℝ)+1)^j)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hchoose : ((n+j).choose j:ℝ) ≤ ((j:ℝ)+1)^j*(n:ℝ)^j := by
    have hb : ((n+j).choose j:ℝ) ≤ ((n:ℝ)+(j:ℝ))^j := by
      exact_mod_cast Nat.choose_le_pow (n+j) j
    have hmul : (n:ℝ)+(j:ℝ) ≤ ((j:ℝ)+1)*(n:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    exact hb.trans (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmul _)
  simp only [poleCoeffTerm, norm_mul, norm_pow, Complex.norm_natCast, norm_inv]
  calc
    ‖C₀‖ * ((n+j).choose j:ℝ)*‖a‖⁻¹^n ≤
        ‖C₀‖ * (((j:ℝ)+1)^j*(n:ℝ)^j)*‖a‖⁻¹^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchoose (norm_nonneg _)) (by positivity)
    _ = _ := by ring

private theorem same_ring_pole_bigO (a C₀ : ℂ) {j d : ℕ} (hjd : j ≤ d)
    (R : ℝ) (ha : ‖a‖ = R) (hR : 0 < R) :
    (poleCoeffTerm a C₀ j) =O[atTop] (fun n : ℕ => (n:ℝ)^d * R⁻¹^n) := by
  apply (binomial_coeff_bigO_pow a C₀ j).trans
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, ha, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)), abs_of_pos hR]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn' hjd) (pow_nonneg (inv_nonneg.mpr hR.le) _)

private theorem farther_pole_bigO (a C₀ : ℂ) (j d : ℕ) (R : ℝ)
    (hRa : R < ‖a‖) (hR : 0 < R) :
    (poleCoeffTerm a C₀ j) =O[atTop] (fun n : ℕ => (n:ℝ)^d * R⁻¹^n) := by
  have hsmall : ‖a⁻¹‖ < R⁻¹ := by rw [norm_inv]; exact inv_strictAnti₀ hR hRa
  have h := (binomial_coeff_bigO_pow a C₀ j).trans
    (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt j hsmall).isBigO
  apply h.trans
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.mpr hR),
    abs_mul, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)), one_mul]
  exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn'))

def nextRing (Q : ℂ[X]) (ρ : ℂ) (R : ℝ) : Finset ℂ :=
  (poleSet Q).erase ρ |>.filter fun a => ‖a‖ = R

def IsNextPoleRadius (Q : ℂ[X]) (ρ : ℂ) (R : ℝ) (m : ℕ) : Prop :=
  0 < R ∧ 0 < m ∧
  (∀ a ∈ (poleSet Q).erase ρ, R ≤ ‖a‖) ∧
  (∃ a ∈ (poleSet Q).erase ρ, ‖a‖ = R) ∧
  (∀ a ∈ nextRing Q ρ R, poleMultiplicity Q a ≤ m) ∧
  (∃ a ∈ nextRing Q ρ R, poleMultiplicity Q a = m)

/-- Math Workspace anchor: h-f34c0bd78f36ef7e -/
theorem actual_next_radius_exists (Q : ℂ[X]) (hQ0 : Q.eval 0 ≠ 0)
    (ρ : ℂ) (hrest : ((poleSet Q).erase ρ).Nonempty) :
    ∃ R m, IsNextPoleRadius Q ρ R m := by
  classical
  let S := (poleSet Q).erase ρ
  let R := (S.image norm).min' (hrest.image norm)
  have hRmem : R ∈ S.image norm := Finset.min'_mem _ _
  obtain ⟨a,ha,hRa⟩ := Finset.mem_image.mp hRmem
  have hRpos : 0 < R := by rw [← hRa]; exact norm_pos_iff.mpr (poleSet_nonzero Q hQ0 (Finset.mem_of_mem_erase ha))
  have hnext : (nextRing Q ρ R).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hRa⟩⟩
  let m := ((nextRing Q ρ R).image (poleMultiplicity Q)).max' (hnext.image _)
  obtain ⟨b,hb,hmb⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hnext.image (poleMultiplicity Q)))
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  change poleMultiplicity Q b = m at hmb
  have hm : 0 < m := by
    rw [← hmb]
    exact pole_multiplicity_pos Q hQ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1)
  refine ⟨R,m,hRpos,hm,?_,⟨a,ha,hRa⟩,?_,⟨b,hb,hmb⟩⟩
  · intro b hb
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
  · intro b hb
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩)

private theorem polynomial_coeff_bigO (H : ℂ[X]) (f : ℕ → ℝ) :
    (fun n => H.coeff n) =O[atTop] f := by
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [eventually_ge_atTop (H.natDegree+1)] with n hn
  rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

def dominantConstant (Q : ℂ[X]) (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (ρ : ℂ) (hm : poleMultiplicity Q ρ = 1) : ℂ :=
  normalizedPoleCoeff Q c ρ ⟨0,by omega⟩

private theorem dominant_coeff_separation (Q H : ℂ[X])
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (ρ : ℂ) (hρ : ρ ∈ poleSet Q) (hm1 : poleMultiplicity Q ρ = 1) (n : ℕ) :
    rationalCoefficient Q H c n - dominantConstant Q c ρ hm1*ρ⁻¹^n =
      H.coeff n + ∑ a ∈ (poleSet Q).erase ρ, ∑ j : Fin (poleMultiplicity Q a),
        poleCoeffTerm a (normalizedPoleCoeff Q c a j) j.val n := by
  classical
  rw [rationalCoefficient, ← Finset.sum_erase_add _ _ hρ]
  have he : (∑ j : Fin (poleMultiplicity Q ρ),
      normalizedPoleCoeff Q c ρ j*((n+j.val).choose j.val:ℂ)*ρ⁻¹^n) =
      dominantConstant Q c ρ hm1*ρ⁻¹^n := by
    let j0 : Fin (poleMultiplicity Q ρ) := ⟨0,by omega⟩
    rw [Fintype.sum_eq_single j0]
    · simp [dominantConstant,j0]
    · intro j hj
      exfalso
      apply hj
      apply Fin.ext
      have := j.isLt
      dsimp [j0]
      omega
  rw [he, ← add_assoc, add_sub_cancel_right]
  rfl

/-- Math Workspace anchor: h-f34c0bd78f36ef7e -/
theorem dominant_simple_pole_error (Q H : ℂ[X])
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (ρ : ℂ) (hρ : ρ ∈ poleSet Q) (hm1 : poleMultiplicity Q ρ = 1)
    (R : ℝ) (m : ℕ) (hRm : IsNextPoleRadius Q ρ R m) :
    (fun n => rationalCoefficient Q H c n-dominantConstant Q c ρ hm1*ρ⁻¹^n) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(m-1)*R⁻¹^n) := by
  obtain ⟨hR,hm,hRle,_,hml,_⟩ := hRm
  have hsum : (fun n : ℕ => ∑ a ∈ (poleSet Q).erase ρ, ∑ j : Fin (poleMultiplicity Q a),
      poleCoeffTerm a (normalizedPoleCoeff Q c a j) j.val n) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(m-1)*R⁻¹^n) := by
    apply Asymptotics.IsBigO.sum
    intro a ha
    apply Asymptotics.IsBigO.sum
    intro j hj
    rcases (hRle a ha).eq_or_lt with he|hlt
    · have hmem : a ∈ nextRing Q ρ R := Finset.mem_filter.mpr ⟨ha,he.symm⟩
      have hjd : j.val ≤ m-1 := by have := j.isLt; have := hml a hmem; omega
      exact same_ring_pole_bigO a _ hjd R he.symm hR
    · exact farther_pole_bigO a _ j.val (m-1) R hlt hR
  exact ((polynomial_coeff_bigO H _).add hsum).congr_left
    (fun n => (dominant_coeff_separation Q H c ρ hρ hm1 n).symm)

/-- Math Workspace anchor: h-f34c0bd78f36ef7e -/
theorem dominant_simple_pole_only (Q H : ℂ[X])
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (ρ : ℂ) (hρ : ρ ∈ poleSet Q) (hm1 : poleMultiplicity Q ρ = 1)
    (honly : (poleSet Q).erase ρ = ∅) :
    ∀ᶠ n : ℕ in atTop, rationalCoefficient Q H c n = dominantConstant Q c ρ hm1*ρ⁻¹^n := by
  filter_upwards [eventually_ge_atTop (H.natDegree+1)] with n hn
  have h := dominant_coeff_separation Q H c ρ hρ hm1 n
  rw [honly, Finset.sum_empty, add_zero, coeff_eq_zero_of_natDegree_lt (by omega)] at h
  exact sub_eq_zero.mp h


/-- Math Workspace anchor: h-f34c0bd78f36ef7e -/
theorem dominant_simple_constant_derivative (P Q H : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0)
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (hc : C Q.leadingCoeff⁻¹ * P = clearedNumerator Q H c)
    (ρ : ℂ) (hρ : ρ ∈ poleSet Q) (hm1 : poleMultiplicity Q ρ = 1) :
    Q.derivative.eval ρ ≠ 0 ∧
      dominantConstant Q c ρ hm1 = -P.eval ρ/(ρ*Q.derivative.eval ρ) := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  have hρ0 := poleSet_nonzero Q hQ0 hρ
  have hrest := poleRest_eval_ne_zero Q ρ
  have hlc := leadingCoeff_ne_zero.mpr hQ
  have hp : Q.derivative.eval ρ = Q.leadingCoeff*(poleRest Q ρ).eval ρ := by
    conv_lhs => rw [denominator_factorization Q, root_factorization Q hρ, hm1, pow_one]
    simp [poleFactor, Polynomial.derivative_mul]
  refine ⟨by rw [hp]; exact mul_ne_zero hlc hrest,?_⟩
  have hm := pole_multiplicity_pos Q hQ hρ
  have he := congrArg (Polynomial.eval ρ) hc
  rw [Polynomial.eval_mul, Polynomial.eval_C, cleared_eval_at_root Q H c hρ hm] at he
  have hA : dominantConstant Q c ρ hm1 =
      c ρ ⟨0,hm⟩ / (-ρ)^(poleMultiplicity Q ρ) := by
    have heq := normalizedPoleCoeff_highest Q c ρ hm
    dsimp at heq
    rw [← heq, dominantConstant]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev, hm1]
  rw [hA, hp]
  have hcc : c ρ ⟨0,hm⟩ = (Q.leadingCoeff⁻¹ * P.eval ρ) / (poleRest Q ρ).eval ρ :=
    (eq_div_iff hrest).mpr he.symm
  rw [hcc, hm1, pow_one]
  field_simp

/-- Math Workspace anchor: h-f34c0bd78f36ef7e -/
theorem dominant_simple_constant_limit (P Q H : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0) (hcop : IsCoprime P Q)
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (hc : C Q.leadingCoeff⁻¹ * P = clearedNumerator Q H c)
    (ρ : ℂ) (hρ : ρ ∈ poleSet Q) (hm1 : poleMultiplicity Q ρ = 1) :
    dominantConstant Q c ρ hm1 ≠ 0 ∧
    Tendsto (fun z : ℂ => (1-z/ρ)*rationalFunction P Q z)
      (𝓝[≠] ρ) (𝓝 (dominantConstant Q c ρ hm1)) := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  have hm := pole_multiplicity_pos Q hQ hρ
  have htop := rational_partial_fraction_top_limit P Q H hQ0 hcop c hc ρ hρ
  dsimp at htop
  have he := normalizedPoleCoeff_highest Q c ρ hm
  dsimp at he
  have hA : dominantConstant Q c ρ hm1 =
      normalizedPoleCoeff Q c ρ ((⟨0,hm⟩ : Fin (poleMultiplicity Q ρ)).rev) := by
    unfold dominantConstant
    congr 1
    apply Fin.ext
    simp [Fin.val_rev, hm1]
  rw [hA,he]
  simpa only [hm1,pow_one] using htop

/-- Math Workspace anchor: h-f34c0bd78f36ef7e -/
theorem dominant_simple_pole_asymptotic (Q H : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0)
    (c : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (ρ : ℂ) (hρ : ρ ∈ poleSet Q) (hm1 : poleMultiplicity Q ρ = 1)
    (hnear : ∀ a ∈ (poleSet Q).erase ρ, ‖ρ‖ < ‖a‖)
    (hA : dominantConstant Q c ρ hm1 ≠ 0) :
    Tendsto (fun n : ℕ => rationalCoefficient Q H c n /
      (dominantConstant Q c ρ hm1*ρ⁻¹^n)) atTop (𝓝 1) := by
  classical
  let A := dominantConstant Q c ρ hm1
  have hρ0 := poleSet_nonzero Q hQ0 hρ
  have hA0 : A ≠ 0 := hA
  have hmain (n : ℕ) : A*ρ⁻¹^n ≠ 0 :=
    mul_ne_zero hA0 (pow_ne_zero _ (inv_ne_zero hρ0))
  by_cases hS : ((poleSet Q).erase ρ).Nonempty
  · obtain ⟨R,m,hRm⟩ := actual_next_radius_exists Q hQ0 ρ hS
    obtain ⟨hR,hm,hrl,⟨a,ha,hRa⟩,hml,hmx⟩ := hRm
    have hRρ : ‖ρ‖ < R := by rw [← hRa]; exact hnear a ha
    have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
    have hO := dominant_simple_pole_error Q H c ρ hρ hm1 R m ⟨hR,hm,hrl,⟨a,ha,hRa⟩,hml,hmx⟩
    have hsmall : ‖R⁻¹‖ < ‖ρ‖⁻¹ := by
      simp only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact inv_strictAnti₀ hρpos hRρ
    have hsmall' : (fun n : ℕ => (n:ℝ)^(m-1)*R⁻¹^n) =o[atTop]
        (fun n : ℕ => ‖ρ‖⁻¹^n) := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt _ hsmall
    have hcompare : (fun n : ℕ => ‖ρ‖⁻¹^n) =O[atTop]
        (fun n : ℕ => A*ρ⁻¹^n) := by
      apply Asymptotics.IsBigO.of_bound (‖A‖⁻¹)
      filter_upwards with n
      simp only [norm_mul,norm_pow,norm_inv,Real.norm_eq_abs,abs_of_pos hρpos]
      rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA0), one_mul]
    have hr := (hO.trans_isLittleO hsmall').trans_isBigO hcompare
    have h := hr.tendsto_div_nhds_zero
    have hr1 := h.add_const (1:ℂ)
    refine (show Tendsto (fun n => (rationalCoefficient Q H c n -
      A*ρ⁻¹^n)/(A*ρ⁻¹^n)+1) atTop (𝓝 1) by simpa using hr1).congr ?_
    intro n
    field_simp [hmain n]
    ring
  · have honly := Finset.not_nonempty_iff_eq_empty.mp hS
    have h := dominant_simple_pole_only Q H c ρ hρ hm1 honly
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with n hn
    change 1 = rationalCoefficient Q H c n/(A*ρ⁻¹^n)
    rw [hn]
    exact (div_self (hmain n)).symm


/-- Proposition 2.4: an actual rational function with a unique simple dominant pole.
The exact leading coefficient is the nonzero Laurent limit and the derivative
formula. The next-radius/multiplicity bound uses the actual least farther
radius and the largest multiplicity on precisely that circle.
Math Workspace anchor: h-f34c0bd78f36ef7e -/
theorem rational_dominant_simple_pole (P Q : ℂ[X]) (hQ0 : Q.eval 0 ≠ 0)
    (hcop : ∀ a : ℂ, P.eval a ≠ 0 ∨ Q.eval a ≠ 0)
    (ρ : ℂ) (hρ : ρ ∈ poleSet Q) (hm1 : poleMultiplicity Q ρ = 1)
    (hnear : ∀ a ∈ (poleSet Q).erase ρ, ‖ρ‖ < ‖a‖) :
    ∃ H c,
      HasFPowerSeriesAt (rationalFunction P Q)
        (FormalMultilinearSeries.ofScalars ℂ (rationalCoefficient Q H c)) 0 ∧
      let A := dominantConstant Q c ρ hm1
      A ≠ 0 ∧ Q.derivative.eval ρ ≠ 0 ∧ A = -P.eval ρ/(ρ*Q.derivative.eval ρ) ∧
      Tendsto (fun z : ℂ => (1-z/ρ)*rationalFunction P Q z) (𝓝[≠] ρ) (𝓝 A) ∧
      (((poleSet Q).erase ρ = ∅) →
        ∀ᶠ n : ℕ in atTop, rationalCoefficient Q H c n = A*ρ⁻¹^n) ∧
      (((poleSet Q).erase ρ).Nonempty →
        ∃ R m, ‖ρ‖ < R ∧ IsNextPoleRadius Q ρ R m ∧
          (fun n => rationalCoefficient Q H c n - A*ρ⁻¹^n) =O[atTop]
            (fun n : ℕ => (n:ℝ)^(m-1)*R⁻¹^n)) ∧
      Tendsto (fun n : ℕ => rationalCoefficient Q H c n/(A*ρ⁻¹^n)) atTop (𝓝 1) := by
  obtain ⟨H,c,hc⟩ := rational_partial_fraction_cleared P Q
  have hlim := dominant_simple_constant_limit P Q H hQ0
    ((isCoprime_iff_no_common_complex_root P Q).mpr hcop) c hc ρ hρ hm1
  have hderiv := dominant_simple_constant_derivative P Q H hQ0 c hc ρ hρ hm1
  refine ⟨H,c,rational_partial_fraction_series P Q H hQ0 c hc,
    hlim.1,hderiv.1,hderiv.2,hlim.2,
    dominant_simple_pole_only Q H c ρ hρ hm1,?_,
    dominant_simple_pole_asymptotic Q H hQ0 c ρ hρ hm1 hnear hlim.1⟩
  intro hs
  obtain ⟨R,m,hRm⟩ := actual_next_radius_exists Q hQ0 ρ hs
  obtain ⟨hR,hm,hrl,⟨a,ha,hRa⟩,hml,hmx⟩ := hRm
  have hsl : ‖ρ‖ < R := by rw [← hRa]; exact hnear a ha
  exact ⟨R,m,hsl,⟨hR,hm,hrl,⟨a,ha,hRa⟩,hml,hmx⟩,
    dominant_simple_pole_error Q H c ρ hρ hm1 R m ⟨hR,hm,hrl,⟨a,ha,hRa⟩,hml,hmx⟩⟩


def unnormalizePoleCoeff (Q : ℂ[X]) (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (a : ℂ) (j : Fin (poleMultiplicity Q a)) : ℂ :=
  A a j.rev * (-a)^(j.rev.val+1)

private theorem normalize_unnormalize_poleCoeff (Q : ℂ[X])
    (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (a : ℂ) (ha : a ≠ 0) (j : Fin (poleMultiplicity Q a)) :
    normalizedPoleCoeff Q (unnormalizePoleCoeff Q A) a j = A a j := by
  unfold normalizedPoleCoeff unnormalizePoleCoeff
  rw [Fin.rev_rev, mul_div_cancel_right₀ _ (pow_ne_zero _ (neg_ne_zero.mpr ha))]

/-- Math Workspace anchor: h-751e43f837c2f2e2 -/
theorem arbitrary_normalized_partial_fraction_unique (Q H₁ H₂ : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0)
    (A₁ A₂ : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (he : ∀ z : ℂ, Q.eval z ≠ 0 →
      H₁.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        A₁ a j/(1-z/a)^(j.val+1) =
      H₂.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        A₂ a j/(1-z/a)^(j.val+1)) :
    H₁ = H₂ ∧ ∀ a ∈ poleSet Q, A₁ a = A₂ a := by
  classical
  have hn (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ) (z : ℂ) :
      (∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
        normalizedPoleCoeff Q (unnormalizePoleCoeff Q A) a j/(1-z/a)^(j.val+1))
      = ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a), A a j/(1-z/a)^(j.val+1) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Fintype.sum_congr
    intro j
    rw [normalize_unnormalize_poleCoeff Q A a (poleSet_nonzero Q hQ0 ha) j]
  have h := normalizedPoleCoeff_unique Q H₁ H₂ hQ0
    (unnormalizePoleCoeff Q A₁) (unnormalizePoleCoeff Q A₂) (fun z hz => by rw [hn,hn]; exact he z hz)
  refine ⟨h.1,?_⟩
  intro a ha
  funext j
  have hj := h.2 a ha j
  rw [normalize_unnormalize_poleCoeff Q A₁ a (poleSet_nonzero Q hQ0 ha) j,
      normalize_unnormalize_poleCoeff Q A₂ a (poleSet_nonzero Q hQ0 ha) j] at hj
  exact hj

/-- Proposition 5.2 also asserts uniqueness of the arbitrary normalized coefficients
on the true pole set. Since the source does not assert uniqueness of values
outside that set, the conclusion deliberately restricts equality to its members.
Math Workspace anchor: h-751e43f837c2f2e2 -/
theorem rational_partial_fraction_unique_5_2 (P Q : ℂ[X])
    (hQ0 : Q.eval 0 ≠ 0)
    (hcop : ∀ a : ℂ, P.eval a ≠ 0 ∨ Q.eval a ≠ 0)
    (hQnonconst : Q.degree ≠ 0) :
    (poleSet Q).Nonempty ∧
    ∃ (H : ℂ[X]) (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ),
      (∀ z, Q.eval z ≠ 0 → rationalFunction P Q z =
        H.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
          A a j/(1-z/a)^(j.val+1)) ∧
      HasFPowerSeriesAt (rationalFunction P Q)
        (FormalMultilinearSeries.ofScalars ℂ fun n =>
          H.coeff n + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
            A a j * ((n+j.val).choose j.val:ℂ) * a⁻¹^n) 0 ∧
      (∀ (a : ℂ) (ha : a ∈ poleSet Q),
        let hm := pole_multiplicity_pos Q (by rintro rfl; simp at hQ0) ha
        let j : Fin (poleMultiplicity Q a) := ⟨0,hm⟩
        A a j.rev ≠ 0 ∧
          Tendsto (fun z : ℂ => (1-z/a)^(poleMultiplicity Q a)*rationalFunction P Q z)
            (𝓝[≠] a) (𝓝 (A a j.rev))) ∧
      (∀ (H' : ℂ[X]) (A' : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ),
        (∀ z, Q.eval z ≠ 0 → rationalFunction P Q z =
          H'.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
            A' a j/(1-z/a)^(j.val+1)) →
        H=H' ∧ ∀ a ∈ poleSet Q, A a=A' a) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root Q hQnonconst
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  refine ⟨⟨a,(pole_mem_root Q hQ).mpr ha⟩,?_⟩
  obtain ⟨H,c,he,hs,ht⟩ := rational_partial_fraction_lemma_2_3 P Q hQ0 hcop
  refine ⟨H,normalizedPoleCoeff Q c,he,hs,ht,?_⟩
  intro H' A' he'
  exact arbitrary_normalized_partial_fraction_unique Q H H' hQ0 (normalizedPoleCoeff Q c) A'
    (fun z hz => (he z hz).symm.trans (he' z hz))


def exercise21_numerator : ℂ[X] := 1 + C 4*X^2
def exercise21_denominator : ℂ[X] := 1-C 2*X
def exercise21_cancelling : ℂ[X] := 1-C 7*X
def exercise21_function (z : ℂ) : ℂ :=
    rationalFunction (exercise21_cancelling*exercise21_numerator)
      (exercise21_cancelling*exercise21_denominator) z

/-- Math Workspace anchor: h-9461092d9b3ba203 -/
theorem exercise21_reduce (z : ℂ) (hz : (exercise21_cancelling*exercise21_denominator).eval z ≠ 0) :
    exercise21_function z = rationalFunction exercise21_numerator exercise21_denominator z := by
  have h1 : exercise21_cancelling.eval z ≠ 0 := (mul_ne_zero_iff.mp (by
    simpa only [Polynomial.eval_mul] using hz)).1
  have h2 : exercise21_denominator.eval z ≠ 0 := (mul_ne_zero_iff.mp (by
    simpa only [Polynomial.eval_mul] using hz)).2
  rw [exercise21_function,rationalFunction,rationalFunction,Polynomial.eval_mul,Polynomial.eval_mul]
  field_simp

/-- Math Workspace anchor: h-9461092d9b3ba203 -/
theorem exercise21_pole :
    poleSet exercise21_denominator = {1/2} ∧
      poleMultiplicity exercise21_denominator (1/2) = 1 ∧
      exercise21_numerator.eval (1/2) = 2 := by
  have he : exercise21_denominator = C (-2)*(X-C (1/2:ℂ)) := by
    unfold exercise21_denominator
    norm_num [mul_sub, ← C_mul]
    ring
  have hr : exercise21_denominator.roots = {1/2} := by
    rw [he, Polynomial.roots_C_mul _ (by norm_num : (-2:ℂ) ≠ 0), Polynomial.roots_X_sub_C]
  refine ⟨by rw [poleSet,hr]; simp,?_ ,?_⟩
  · rw [poleMultiplicity, ← Polynomial.count_roots,hr]; simp
  · norm_num [exercise21_numerator]

/-- Math Workspace anchor: h-9461092d9b3ba203 -/
theorem exercise21_partial_fraction (z : ℂ) (hz : exercise21_denominator.eval z ≠ 0) :
    rationalFunction exercise21_numerator exercise21_denominator z =
      (-1-2*z)+2/(1-2*z) := by
  have he : (1:ℂ)-2*z ≠ 0 := by simpa [exercise21_denominator] using hz
  simp only [rationalFunction, exercise21_numerator, exercise21_denominator, Polynomial.eval_add,
    Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  field_simp [he, show 1-z*2 ≠ 0 by rwa [mul_comm z]]
  ring

def exercise21_coeff (n : ℕ) : ℂ :=
  if n=0 then 1 else if n=1 then 2 else (2:ℂ)^(n+1)

/-- Math Workspace anchor: h-9461092d9b3ba203 -/
theorem exercise21_true_series :
    HasFPowerSeriesAt exercise21_function (FormalMultilinearSeries.ofScalars ℂ exercise21_coeff) 0 := by
  let H : ℂ[X] := -1-C 2*X
  have h1 := polynomial_series H
  have h2 := normalized_pole_term_series (1/2:ℂ) 2 (by norm_num) 0
  have h2' : HasFPowerSeriesAt (fun z : ℂ => 2/(1-2*z))
      (FormalMultilinearSeries.ofScalars ℂ fun n => (2:ℂ)^(n+1)) 0 := by
    convert h2 using 1
    · ext z; ring_nf
    · apply (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mpr
      funext n
      norm_num [pow_succ, mul_comm]
  have hs := h1.add h2'
  rw [← FormalMultilinearSeries.ofScalars_add] at hs
  have hc : H.coeff + (fun n => (2:ℂ)^(n+1)) = exercise21_coeff := by
    funext n
    cases n with
    | zero => norm_num [H,exercise21_coeff]
    | succ n =>
      cases n with
      | zero => norm_num [H,exercise21_coeff, coeff_X, coeff_one]
      | succ n => simp [Pi.add_apply,H,exercise21_coeff,coeff_one]
  rw [hc] at hs
  apply hs.congr
  have hx : (exercise21_cancelling*exercise21_denominator).eval 0 ≠ 0 := by
    simp [exercise21_cancelling,exercise21_denominator]
  filter_upwards [(exercise21_cancelling*exercise21_denominator).continuousAt.eventually_ne hx] with z hz
  have hd : exercise21_denominator.eval z ≠ 0 := (mul_ne_zero_iff.mp (by
    simpa only [Polynomial.eval_mul] using hz)).2
  rw [exercise21_reduce z hz,exercise21_partial_fraction z hd]
  simp [H]


/-- Math Workspace anchor: h-9461092d9b3ba203 -/
theorem exercise21_removable_extension :
    AnalyticAt ℂ (rationalFunction exercise21_numerator exercise21_denominator) (1/7) ∧
    exercise21_function =ᶠ[𝓝[≠] (1/7:ℂ)]
      rationalFunction exercise21_numerator exercise21_denominator := by
  have hden : exercise21_denominator.eval (1/7:ℂ) ≠ 0 := by norm_num [exercise21_denominator]
  have hp : AnalyticAt ℂ (fun z : ℂ => exercise21_numerator.eval z) (1/7) := by
    simpa using (analyticAt_id (𝕜 := ℂ) (z := (1/7:ℂ))).aeval_polynomial exercise21_numerator
  have hq : AnalyticAt ℂ (fun z : ℂ => exercise21_denominator.eval z) (1/7) := by
    simpa using (analyticAt_id (𝕜 := ℂ) (z := (1/7:ℂ))).aeval_polynomial exercise21_denominator
  refine ⟨hp.div hq hden,?_⟩
  have hg := exercise21_denominator.continuousAt.eventually_ne hden
  filter_upwards [nhdsWithin_le_nhds hg, self_mem_nhdsWithin] with z hz hz'
  have hc : exercise21_cancelling.eval z ≠ 0 := by
    intro he
    apply hz'
    simp only [Set.mem_singleton_iff]
    simp [exercise21_cancelling] at he
    linear_combination -he/7
  exact exercise21_reduce z (by rw [Polynomial.eval_mul]; exact mul_ne_zero hc hz)

/-- Math Workspace anchor: h-9461092d9b3ba203 -/
theorem exercise21_pole_limit :
    Tendsto (fun z : ℂ => (1-2*z)*exercise21_function z)
      (𝓝[≠] (1/2:ℂ)) (𝓝 2) := by
  have hcancel : exercise21_cancelling.eval (1/2:ℂ) ≠ 0 := by
    norm_num [exercise21_cancelling]
  have hcont : Tendsto (fun z : ℂ => exercise21_numerator.eval z)
      (𝓝[≠] (1/2:ℂ)) (𝓝 2) := by
    have ht : Tendsto (fun z : ℂ => exercise21_numerator.eval z)
        (𝓝[≠] (1/2:ℂ)) (𝓝 (exercise21_numerator.eval (1/2))) :=
      exercise21_numerator.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [exercise21_pole.2.2] using ht
  apply hcont.congr'
  filter_upwards [nhdsWithin_le_nhds
    (exercise21_cancelling.continuousAt.eventually_ne hcancel), self_mem_nhdsWithin]
    with z hc hz
  have hd : exercise21_denominator.eval z ≠ 0 := by
    intro he
    apply hz
    simp only [Set.mem_singleton_iff]
    simp [exercise21_denominator] at he
    linear_combination -he/2
  rw [exercise21_reduce z (by rw [Polynomial.eval_mul]; exact mul_ne_zero hc hd)]
  unfold rationalFunction
  have hd' : (1:ℂ)-2*z ≠ 0 := by simpa [exercise21_denominator] using hd
  simp only [exercise21_denominator, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp

end MathLibrary.AnalyticCombinatorics
