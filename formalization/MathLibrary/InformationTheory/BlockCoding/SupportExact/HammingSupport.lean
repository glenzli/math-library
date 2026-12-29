import MathLibrary.InformationTheory.BlockCoding.Converse.Model

/-!
# Exact Hamming recovery on the positive support

Separate embeddings into a common alphabet allow the input and reproduction
alphabets to differ. Reproduction only needs to contain the source support.
-/

open scoped BigOperators ENNReal
open Classical Set

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β γ : Type*} {n M : ℕ}

/-- Hamming distortion for input and output alphabets with a common set of labels. -/
def labeledHamming (input : α ↪ γ) (output : β ↪ γ) (x : α) (y : β) : ℝ :=
  if input x = output y then 0 else 1

theorem labeledHamming_nonneg (input : α ↪ γ) (output : β ↪ γ) (x : α) (y : β) :
    0 ≤ labeledHamming input output x y := by
  unfold labeledHamming
  split <;> norm_num

theorem labeledHamming_eq_zero_iff (input : α ↪ γ) (output : β ↪ γ) (x : α) (y : β) :
    labeledHamming input output x y = 0 ↔ input x = output y := by
  by_cases h : input x = output y <;> simp [labeledHamming, h]

/-- At least one output letter represents each positive-probability input letter. -/
def ReproductionContainsSupport (p : PMF α) (input : α ↪ γ) (output : β ↪ γ) : Prop :=
  ∀ x ∈ p.support, ∃ y, input x = output y

def reproductionOfSupportedLetter (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) (x : p.support) : β :=
  Classical.choose (hcover x x.property)

theorem reproductionOfSupportedLetter_label (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) (x : p.support) :
    input x = output (reproductionOfSupportedLetter p input output hcover x) :=
  Classical.choose_spec (hcover x x.property)

private theorem word_hamming_nonneg (input : α ↪ γ) (output : β ↪ γ)
    (x : Fin n → α) (y : Fin n → β) :
    0 ≤ wordDistortion (labeledHamming input output) x y :=
  div_nonneg (Finset.sum_nonneg (fun i _ => labeledHamming_nonneg input output (x i) (y i))) (Nat.cast_nonneg n)

theorem word_hamming_zero_iff (input : α ↪ γ) (output : β ↪ γ) (hn : 0 < n)
    (x : Fin n → α) (y : Fin n → β) :
    wordDistortion (labeledHamming input output) x y = 0 ↔ ∀ i, input (x i) = output (y i) := by
  constructor
  · intro h i
    have hs : (∑ j, labeledHamming input output (x j) (y j)) = 0 :=
      (div_eq_zero_iff.mp h).resolve_right (Nat.cast_ne_zero.mpr hn.ne')
    exact (labeledHamming_eq_zero_iff input output (x i) (y i)).1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        labeledHamming_nonneg input output (x j) (y j))).1 hs i (Finset.mem_univ i))
  · intro h
    unfold wordDistortion
    rw [Finset.sum_eq_zero (fun i _ => (labeledHamming_eq_zero_iff input output (x i) (y i)).2 (h i)),
      zero_div]

variable [Fintype α]

theorem iidLaw_mem_support_iff (p : PMF α) (x : Fin n → α) :
    x ∈ (iidLaw p n).support ↔ ∀ i, x i ∈ p.support := by
  simp only [PMF.mem_support_iff, iidLaw_mass, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]

theorem iidLaw_support_cardinality (p : PMF α) (n : ℕ) :
    Nat.card ((iidLaw p n).support) = (Nat.card p.support) ^ n := by
  let e : (iidLaw p n).support ≃ (Fin n → p.support) :=
    { toFun := fun x i => ⟨x.val i, (iidLaw_mem_support_iff p x.val).1 x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, (iidLaw_mem_support_iff p _).2 (fun i => (x i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

theorem expected_hamming_nonneg (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (C : Code α β n M) : 0 ≤ C.expectedDistortion p (labeledHamming input output) :=
  Finset.sum_nonneg (fun x _ => mul_nonneg ENNReal.toReal_nonneg (word_hamming_nonneg input output x _))

/-- Exact zero expected distortion means exact recovery of every supported word. -/
theorem expected_hamming_zero_iff (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hn : 0 < n) (C : Code α β n M) :
    C.expectedDistortion p (labeledHamming input output) = 0 ↔
      ∀ x ∈ (iidLaw p n).support, ∀ i, input (x i) = output (C.reconstruct x i) := by
  constructor
  · intro h x hx
    have hp : 0 < (iidLaw p n x).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hx) ((iidLaw p n).apply_ne_top x)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ =>
      mul_nonneg ENNReal.toReal_nonneg (word_hamming_nonneg input output w (C.reconstruct w)))).1
      h x (Finset.mem_univ x)
    exact (word_hamming_zero_iff input output hn x (C.reconstruct x)).1
      ((mul_eq_zero.mp hterm).resolve_left hp.ne')
  · intro h
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ (iidLaw p n).support
    · rw [(word_hamming_zero_iff input output hn x (C.reconstruct x)).2 (h x hx), mul_zero]
    · have he : iidLaw p n x = 0 := (PMF.apply_eq_zero_iff _ _).2 hx
      rw [he, ENNReal.toReal_zero, zero_mul]

theorem zero_hamming_requires_support_cardinality (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hn : 0 < n) (C : Code α β n M) (hzero : C.expectedDistortion p (labeledHamming input output) = 0) :
    (Nat.card p.support) ^ n ≤ M := by
  let encodeOnSupport (x : (iidLaw p n).support) := C.encode x.val
  have hinj : Function.Injective encodeOnSupport := by
    intro x x' h
    have hr := (expected_hamming_zero_iff p input output hn C).1 hzero
    have hrec : C.reconstruct x.val = C.reconstruct x'.val := congrArg C.decode h
    apply Subtype.ext
    funext i
    exact input.injective ((hr x.val x.property i).trans
      ((congrArg (fun w : Fin n → β => output (w i)) hrec).trans (hr x'.val x'.property i).symm))
  have hcard := Nat.card_le_card_of_injective encodeOnSupport hinj
  rw [iidLaw_support_cardinality p n, Nat.card_fin] at hcard
  exact hcard

theorem zero_hamming_with_support_cardinality (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) (hn : 0 < n) :
    ∃ C : Code α β n ((Nat.card p.support) ^ n), C.expectedDistortion p (labeledHamming input output) = 0 := by
  let S := (iidLaw p n).support
  letI : Fintype S := Fintype.ofFinite S
  have hs : Fintype.card S = (Nat.card p.support) ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact iidLaw_support_cardinality p n
  let e := Fintype.equivFinOfCardEq hs
  obtain ⟨w, hw⟩ := (iidLaw p n).support_nonempty
  let default := e ⟨w, hw⟩
  let decoder (j : Fin ((Nat.card p.support) ^ n)) (i : Fin n) : β :=
    let x := e.symm j
    reproductionOfSupportedLetter p input output hcover
      ⟨x.val i, (iidLaw_mem_support_iff p x.val).1 x.property i⟩
  let C : Code α β n ((Nat.card p.support) ^ n) :=
    ⟨fun x => if hx : x ∈ (iidLaw p n).support then e ⟨x, hx⟩ else default, decoder⟩
  refine ⟨C, (expected_hamming_zero_iff p input output hn C).2 ?_⟩
  intro x hx i
  change input (x i) = output (decoder (if hx' : x ∈ (iidLaw p n).support then e ⟨x, hx'⟩ else default) i)
  rw [dif_pos hx]
  simp only [decoder, Equiv.symm_apply_apply]
  exact reproductionOfSupportedLetter_label p input output hcover
    ⟨x i, (iidLaw_mem_support_iff p x).1 hx i⟩

end

end MathLibrary.InformationTheory.BlockCoding
