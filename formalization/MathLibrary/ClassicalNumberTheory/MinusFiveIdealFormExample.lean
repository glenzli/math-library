import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MathLibrary.ClassicalNumberTheory
open scoped Matrix

abbrev MinusFiveOrder := Zsqrtd (-5)
private def beta : MinusFiveOrder := ⟨1,1⟩

/-- Actual ideal in the source's already identified coordinate order ℤ[√−5].
Math Workspace anchor: h-7208dea51584e117 -/
def minusFiveIdeal : Ideal MinusFiveOrder :=
  Ideal.span ({2,beta} : Set MinusFiveOrder)

private def modTwo : MinusFiveOrder →+* ZMod 2 :=
  Zsqrtd.lift ⟨1,by decide⟩

private theorem modTwo_apply (z : MinusFiveOrder) :
    modTwo z=(z.re:ZMod 2)+(z.im:ZMod 2) := by
  change (z.re:ZMod 2)+(z.im:ZMod 2)*1=_
  ring

private theorem two_mem : (2:MinusFiveOrder)∈minusFiveIdeal :=
  Ideal.subset_span (by simp)
private theorem beta_mem : beta∈minusFiveIdeal := Ideal.subset_span (by simp)

private theorem ideal_eq_ker : minusFiveIdeal=RingHom.ker modTwo := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · change modTwo 2=0
      decide
    · change modTwo beta=0
      decide
  · intro z hz
    change modTwo z=0 at hz
    rw [modTwo_apply,← Int.cast_add] at hz
    have hd : (2:ℤ)∣z.re+z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have he : z.re=2*((z.re-z.im)/2)+z.im := by
      obtain ⟨k,hk⟩ := hd
      omega
    let s : ℤ := (z.re-z.im)/2
    let t : ℤ := z.im
    have hrep : z=(s:MinusFiveOrder)*2+(t:MinusFiveOrder)*beta := by
      apply Zsqrtd.ext
      · simp [s,t,beta,Zsqrtd.re_mul,Zsqrtd.re_add]
        linarith
      · simp [s,t,beta,Zsqrtd.im_mul,Zsqrtd.im_add]
    rw [hrep]
    exact minusFiveIdeal.add_mem (minusFiveIdeal.mul_mem_left _ two_mem)
      (minusFiveIdeal.mul_mem_left _ beta_mem)

/-- Actual integer coordinate basis: both the coefficients' existence and
their uniqueness are forced by the original two coordinates.
Math Workspace anchor: h-7208dea51584e117 -/
theorem minus_five_ideal_basis_coordinates (z : MinusFiveOrder) :
    z∈minusFiveIdeal ↔ ∃! st : ℤ×ℤ, z.re=2*st.1+st.2 ∧ z.im=st.2 := by
  constructor
  · intro hz
    rw [ideal_eq_ker] at hz
    change modTwo z=0 at hz
    rw [modTwo_apply,← Int.cast_add] at hz
    have hd : (2:ℤ)∣z.re+z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have he : z.re=2*((z.re-z.im)/2)+z.im := by
      obtain ⟨k,hk⟩ := hd
      omega
    refine ⟨((z.re-z.im)/2,z.im),⟨he,rfl⟩,?_⟩
    intro st hs
    apply Prod.ext <;> omega
  · rintro ⟨⟨s,t⟩,⟨hs,ht⟩,_⟩
    have hrep : z=(s:MinusFiveOrder)*2+(t:MinusFiveOrder)*beta := by
      apply Zsqrtd.ext
      · simp [beta,Zsqrtd.re_mul,Zsqrtd.re_add]
        linarith
      · simp [beta,Zsqrtd.im_mul,Zsqrtd.im_add,ht]
    rw [hrep]
    exact minusFiveIdeal.add_mem (minusFiveIdeal.mul_mem_left _ two_mem)
      (minusFiveIdeal.mul_mem_left _ beta_mem)

/-- The real index of the actual ideal is two via its quotient, not a
generator's element norm; the coordinate basis matrix also has determinant two.
Math Workspace anchor: h-7208dea51584e117 -/
theorem minus_five_ideal_index :
    Nat.card (MinusFiveOrder ⧸ minusFiveIdeal)=2 ∧
    (!![2,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ).det=2 := by
  constructor
  · rw [ideal_eq_ker]
    have hsurj : Function.Surjective modTwo := by
      intro z
      fin_cases z
      · exact ⟨0,by decide⟩
      · exact ⟨1,by decide⟩
    rw [Nat.card_congr (modTwo.quotientKerEquivOfSurjective hsurj).toEquiv]
    simp
  · norm_num [Matrix.det_fin_two_of]

/-- The coordinate form uses the actual complex vectors and their positive
orientation, normalizing by the actual ideal index two.
Math Workspace anchor: h-7208dea51584e117 -/
theorem minus_five_ideal_complex_form :
    let α : ℂ := 2
    let β : ℂ := 1+Complex.I*(Real.sqrt 5:ℂ)
    (star α*β).im=2*Real.sqrt 5 ∧ 0<(star α*β).im ∧
    (∀ x y : ℝ, ‖(x:ℂ)*α+(y:ℂ)*β‖^2/2=2*x^2+2*x*y+3*y^2) := by
  dsimp only
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hspos : 0<Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_,?_,?_⟩
  · norm_num [Complex.mul_im,Complex.add_im,Complex.add_re,Complex.mul_re]
  · norm_num [Complex.mul_im,Complex.add_im,Complex.add_re,Complex.mul_re]
  · intro x y
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    nlinarith [congrArg (fun t : ℝ => t*y^2) hs]

/-- Exact discriminant, primitive coefficients and the reduced boundary.
Math Workspace anchor: h-7208dea51584e117 -/
theorem minus_five_ideal_form_coefficients :
    (2:ℤ)^2-4*2*3= -20 ∧
    Int.gcd (Int.gcd 2 2 : ℤ) 3=1 ∧
    |(2:ℤ)|=2 ∧ (2:ℤ)≤3 ∧ 0≤(2:ℤ) := by decide

/-- The actual coordinate ideal is nonprincipal, as recalled in the paired
answer: any generator would have norm dividing both four and six, and
norm one is impossible for a proper ideal while norm two is impossible.
Math Workspace anchor: h-7208dea51584e117 -/
theorem minus_five_ideal_not_principal (z : MinusFiveOrder) :
    minusFiveIdeal≠Ideal.span ({z} : Set MinusFiveOrder) := by
  intro hI
  have hz : z∈minusFiveIdeal := hI.symm ▸ Ideal.mem_span_singleton_self z
  have hd4 : z.norm∣(4:ℤ) := by
    have h : (2:MinusFiveOrder)∈Ideal.span ({z} : Set MinusFiveOrder) := hI ▸ two_mem
    obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp h
    have he := congrArg Zsqrtd.norm hs
    refine ⟨s.norm,?_⟩
    rw [Zsqrtd.norm_mul] at he
    simpa [Zsqrtd.norm_def] using he
  have hd6 : z.norm∣(6:ℤ) := by
    have h : beta∈Ideal.span ({z} : Set MinusFiveOrder) := hI ▸ beta_mem
    obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp h
    have he := congrArg Zsqrtd.norm hs
    refine ⟨s.norm,?_⟩
    rw [Zsqrtd.norm_mul] at he
    simpa [Zsqrtd.norm_def,beta] using he
  have hd2 : z.norm∣(2:ℤ) := by
    simpa using dvd_sub hd6 hd4
  have hnonneg : 0≤z.norm := Zsqrtd.norm_nonneg (by norm_num) _
  have hne : z.norm≠0 := by
    intro he
    rw [he] at hd4
    simp at hd4
  have hle : z.norm≤2 := Int.le_of_dvd (by norm_num) hd2
  have hcases : z.norm=1 ∨ z.norm=2 := by omega
  rcases hcases with he|he
  · have hu : IsUnit z := (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mp he
    have h0 : modTwo z=0 := by
      rw [ideal_eq_ker] at hz
      exact hz
    have hu' := hu.map modTwo
    rw [h0] at hu'
    simp at hu'
  · have heq : z.re^2+5*z.im^2=2 := by
      rw [Zsqrtd.norm_def] at he
      nlinarith
    have hi : z.im=0 := by
      by_contra h
      have hh : 1≤z.im^2 := by
        rcases lt_or_gt_of_ne h with hneg|hpos <;> nlinarith
      nlinarith [sq_nonneg z.re]
    rw [hi] at heq
    have hbound : -1≤z.re ∧ z.re≤1 := by
      constructor <;> by_contra! h <;> nlinarith
    have hres : z.re= -1 ∨ z.re=0 ∨ z.re=1 := by omega
    rcases hres with hr|hr|hr <;> rw [hr] at heq <;> norm_num at heq

end MathLibrary.ClassicalNumberTheory
