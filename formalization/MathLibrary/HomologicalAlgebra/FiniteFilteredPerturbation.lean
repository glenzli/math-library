import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # Finite filtered perturbation: actual nilpotence and finite inverse.
Exercise 36.2. The filtration is reindexed by naturals: level 0 is the
textbook's F₋₁, and level N+1 is F_N. All maps are actual linear
endomorphisms of the underlying module (in particular of the underlying
module of a graded complex). Multiplication is composition. -/
namespace MathLibrary.HomologicalAlgebra.FiniteFilteredPerturbation
open scoped BigOperators
open Finset

universe u v
variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
local notation "E" => Module.End R M

/-- A true submodule filtration, shifted by one so the bottom level is 0. -/
def Preserves (F : ℕ → Submodule R M) (f : E) : Prop :=
  ∀ (j : ℕ) (x : M), x ∈ F j → f x ∈ F j

/-- Strictly decreases the filtration by at least one step. -/
def Lowers (F : ℕ → Submodule R M) (f : E) : Prop :=
  ∀ (j : ℕ) (x : M), x ∈ F (j+1) → f x ∈ F j

variable {F : ℕ → Submodule R M}

theorem lowers_preserves (h0 : F 0 = ⊥) (hmono : Monotone F) {f : E} (hf : Lowers F f) :
    Preserves F f := by
  intro j x hx
  cases j with
  | zero =>
    rw [h0,Submodule.mem_bot] at hx
    subst x
    rw [map_zero]; exact (F 0).zero_mem
  | succ j => exact hmono (Nat.le_succ j) (hf j x hx)

theorem preserves_one : Preserves F (1 : E) := by
  intro j x hx; simpa using hx

theorem preserves_mul {f g : E} (hf : Preserves F f) (hg : Preserves F g) : Preserves F (f*g) := by
  intro j x hx; exact hf j (g x) (hg j x hx)

theorem lowers_mul_preserves {f g : E} (hf : Lowers F f) (hg : Preserves F g) : Lowers F (f*g) := by
  intro j x hx; exact hf j (g x) (hg (j+1) x hx)

theorem preserves_mul_lowers {f g : E} (hf : Preserves F f) (hg : Lowers F g) : Lowers F (f*g) := by
  intro j x hx; exact hf j (g x) (hg j x hx)

theorem preserves_neg {f : E} (hf : Preserves F f) : Preserves F (-f) := by
  intro j x hx; exact (F j).neg_mem (hf j x hx)

theorem preserves_pow {f : E} (hf : Preserves F f) (n : ℕ) : Preserves F (f^n) := by
  induction n with
  | zero => simpa using (preserves_one (F:=F))
  | succ n ih => rw [pow_succ']; exact preserves_mul hf ih

/-- Iteration on actual linear maps shifts through precisely k layers. -/
theorem lowers_pow_apply {f : E} (hf : Lowers F f) (k j : ℕ) (x : M)
    (hx : x ∈ F (j+k)) : (f^k) x ∈ F j := by
  induction k generalizing j with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    apply hf j
    apply ih (j+1)
    rwa [show j+1+k = j+(k+1) by omega]

/-- If the top of this shifted filtration is N+1, its decreasing
endomorphisms are genuinely nilpotent of exponent at most N+1. -/
theorem lowers_nilpotent (N : ℕ) (h0 : F 0 = ⊥) (hN : F (N+1) = ⊤)
    {f : E} (hf : Lowers F f) : f^(N+1)=0 := by
  ext x
  have hx : x∈F (0+(N+1)) := by simp [hN]
  have hy := lowers_pow_apply hf (N+1) 0 x hx
  rw [h0,Submodule.mem_bot] at hy
  exact hy

theorem perturbation_nilpotent (N : ℕ) (h0 : F 0 = ⊥) (hN : F (N+1) = ⊤)
    {δ h : E} (hδ : Lowers F δ) (hh : Preserves F h) :
    (δ*h)^(N+1)=0 ∧ (h*δ)^(N+1)=0 :=
  ⟨lowers_nilpotent N h0 hN (lowers_mul_preserves hδ hh),
   lowers_nilpotent N h0 hN (preserves_mul_lowers hh hδ)⟩

/-- The finite geometric inverse uses precisely the alternating powers. -/
def series (N : ℕ) (f : E) : E := ∑ j ∈ range (N+1), (-f)^j

theorem series_left_inverse (N : ℕ) (f : E) (hf : f^(N+1)=0) :
    (1+f)*series N f = 1 := by
  have hn : (-f)^(N+1)=0 := by rw [neg_pow,hf,mul_zero]
  have ht := mul_neg_geom_sum (-f) (N+1)
  rw [sub_neg_eq_add,hn,sub_zero] at ht
  exact ht

theorem series_right_inverse (N : ℕ) (f : E) (hf : f^(N+1)=0) :
    series N f*(1+f)=1 := by
  have hn : (-f)^(N+1)=0 := by rw [neg_pow,hf,mul_zero]
  have ht := geom_sum_mul_neg (-f) (N+1)
  rw [sub_neg_eq_add,hn,sub_zero] at ht
  exact ht

/-- An actual unit of the noncommutative endomorphism ring. -/
def seriesUnit (N : ℕ) (f : E) (hf : f^(N+1)=0) : Eˣ :=
  Units.mk (1+f) (series N f) (series_left_inverse N f hf) (series_right_inverse N f hf)

theorem seriesUnit_value (N : ℕ) (f : E) (hf : f^(N+1)=0) :
    (seriesUnit N f hf : E) = 1+f := rfl

theorem seriesUnit_inverse (N : ℕ) (f : E) (hf : f^(N+1)=0) :
    (↑((seriesUnit N f hf)⁻¹ : Eˣ) : E) = series N f := rfl

/-- The intertwining identity moves δ past the noncommuting two-factor
powers, without assuming that h and δ commute. -/
theorem power_intertwine (δ h : E) (j : ℕ) : (-(δ*h))^j*δ=δ*(-(h*δ))^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_assoc,ih]
    noncomm_ring

/-- The actual perturbation operator, with the left inverse coordinate. -/
def correction (N : ℕ) (δ h : E) : E := series N (δ*h)*δ

theorem correction_right (N : ℕ) (δ h : E) : correction N δ h = δ*series N (h*δ) := by
  unfold correction series
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro j hj
  exact power_intertwine δ h j

theorem correction_left_expansion (N : ℕ) (δ h : E) :
    correction N δ h = ∑ j ∈ range (N+1), (-1 : E)^j*(δ*h)^j*δ := by
  unfold correction series
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [neg_pow]

theorem correction_right_expansion (N : ℕ) (δ h : E) :
    correction N δ h = ∑ j ∈ range (N+1), (-1 : E)^j*δ*(h*δ)^j := by
  unfold correction series
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [neg_pow]
  have hh : (δ*h)^j*δ=δ*(h*δ)^j := by
    clear hj
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',pow_succ',mul_assoc,ih]; noncomm_ring
  rw [mul_assoc,hh,← mul_assoc]

/-- Both expressions really use inverses of 1+δh and 1+hδ. -/
theorem correction_inverse_forms (N : ℕ) {δ h : E}
    (hl : (δ*h)^(N+1)=0) (hr : (h*δ)^(N+1)=0) :
    correction N δ h = (↑((seriesUnit N (δ*h) hl)⁻¹ : Eˣ) : E)*δ ∧
    correction N δ h = δ*(↑((seriesUnit N (h*δ) hr)⁻¹ : Eˣ) : E) := by
  exact ⟨rfl,correction_right N δ h⟩

theorem correction_left_identity (N : ℕ) {δ h : E} (hl : (δ*h)^(N+1)=0) :
    (1+δ*h)*correction N δ h=δ := by
  rw [correction,← mul_assoc,series_left_inverse N (δ*h) hl,one_mul]

theorem correction_right_identity (N : ℕ) {δ h : E} (hr : (h*δ)^(N+1)=0) :
    correction N δ h*(1+h*δ)=δ := by
  rw [correction_right,mul_assoc,series_right_inverse N (h*δ) hr,mul_one]

/-- Every term contains at least one decreasing δ and all other factors
preserve filtration, hence so does the sum in the strict sense. -/
theorem correction_lowers (N : ℕ) (h0 : F 0=⊥) (hm : Monotone F) {δ h : E}
    (hd : Lowers F δ) (hh : Preserves F h) : Lowers F (correction N δ h) := by
  intro j x hx
  unfold correction series
  rw [sum_mul,LinearMap.sum_apply]
  apply (F j).sum_mem
  intro k hk
  have hp : Preserves F (-(δ*h)) := preserves_neg (lowers_preserves h0 hm (lowers_mul_preserves hd hh))
  exact preserves_mul_lowers (preserves_pow hp k) hd j x hx

/-- The last term can be omitted: already N composite steps followed by δ
make N+1 genuine filtration decreases. -/
theorem last_summand_zero (N : ℕ) (h0 : F 0=⊥) (hN : F (N+1)=⊤) {δ h : E}
    (hd : Lowers F δ) (hh : Preserves F h) : (-(δ*h))^N*δ=0 := by
  ext x
  have hx : x∈F (N+1) := by simp [hN]
  have hy : δ x∈F (0+N) := by simpa using hd N x hx
  have hl : Lowers F (-(δ*h)) := fun j y hy => (F j).neg_mem (lowers_mul_preserves hd hh j y hy)
  have hz := lowers_pow_apply hl N 0 (δ x) hy
  rw [h0,Submodule.mem_bot] at hz
  exact hz

theorem last_summand_zero_right (N : ℕ) (h0 : F 0=⊥) (hN : F (N+1)=⊤) {δ h : E}
    (hd : Lowers F δ) (hh : Preserves F h) : δ*(-(h*δ))^N=0 := by
  rw [← power_intertwine δ h N]
  exact last_summand_zero N h0 hN hd hh

theorem correction_short_expansion (N : ℕ) (h0 : F 0=⊥) (hN : F (N+1)=⊤) {δ h : E}
    (hd : Lowers F δ) (hh : Preserves F h) :
    correction N δ h = ∑ j ∈ range N, (-1 : E)^j*(δ*h)^j*δ := by
  rw [correction_left_expansion,sum_range_succ]
  have hz := last_summand_zero N h0 hN hd hh
  rw [neg_pow] at hz
  rw [hz,add_zero]

/-- Complete exercise 36.2, expressed in the actual endomorphism ring of
an arbitrary module with a finite ascending submodule filtration. -/
theorem finite_filtered_correction (N : ℕ) (h0 : F 0=⊥) (hN : F (N+1)=⊤) (hm : Monotone F)
    {δ h : E} (hd : Lowers F δ) (hh : Preserves F h) :
    (δ*h)^(N+1)=0 ∧ (h*δ)^(N+1)=0 ∧
    IsUnit (1+δ*h) ∧ IsUnit (1+h*δ) ∧
    correction N δ h = (∑ j ∈ range (N+1), (-1 : E)^j*(δ*h)^j*δ) ∧
    correction N δ h = (∑ j ∈ range (N+1), (-1 : E)^j*δ*(h*δ)^j) ∧
    Lowers F (correction N δ h) := by
  obtain ⟨hl,hr⟩ := perturbation_nilpotent N h0 hN hd hh
  exact ⟨hl,hr,⟨seriesUnit N (δ*h) hl,rfl⟩,⟨seriesUnit N (h*δ) hr,rfl⟩,
    correction_left_expansion N δ h,correction_right_expansion N δ h,
    correction_lowers N h0 hm hd hh⟩

end MathLibrary.HomologicalAlgebra.FiniteFilteredPerturbation
