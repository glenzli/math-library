import MathLibrary.ClassicalNumberTheory.GaussianNormUnits

namespace MathLibrary.ClassicalNumberTheory

/-- The literal Bézout identity, greatest common divisor condition and actual
Mathlib gcd association for the source exercise.
Math Workspace anchor: h-77de5022aa231bb4 -/
theorem gaussian_gcd_associate_example : 
    let a : GaussianInt := ⟨9,3⟩
    let b : GaussianInt := ⟨6,2⟩
    let d : GaussianInt := ⟨3,1⟩
    a-b=d ∧ b=2*d ∧ d∣a ∧ d∣b ∧
      (∀ c : GaussianInt, c∣a → c∣b → c∣d) ∧
      Associated (EuclideanDomain.gcd a b) d := by
  dsimp only
  have hsub : (⟨9,3⟩:GaussianInt)-⟨6,2⟩=⟨3,1⟩ := by decide
  have hb : (⟨6,2⟩:GaussianInt)=2*⟨3,1⟩ := by decide
  have hda : (⟨3,1⟩:GaussianInt)∣⟨9,3⟩ := ⟨3,by decide⟩
  have hdb : (⟨3,1⟩:GaussianInt)∣⟨6,2⟩ := ⟨2,by decide⟩
  have hcommon : ∀ c : GaussianInt, c∣(⟨9,3⟩:GaussianInt) → c∣(⟨6,2⟩:GaussianInt) → c∣(⟨3,1⟩:GaussianInt) := by
    intro c ha hb'
    rw [← hsub]
    exact dvd_sub ha hb'
  refine ⟨hsub,hb,hda,hdb,hcommon,?_⟩
  apply associated_of_dvd_dvd
  · exact hcommon _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  · exact EuclideanDomain.dvd_gcd hda hdb

/-- Exactly the four associates listed by the original answer; the displayed
list has no duplicates and all its members have norm ten.
Math Workspace anchor: h-77de5022aa231bb4 -/
theorem gaussian_gcd_associate_example_four :
    (∀ z : GaussianInt, Associated (⟨3,1⟩:GaussianInt) z ↔
      z=⟨3,1⟩ ∨ z=⟨-3,-1⟩ ∨ z=⟨-1,3⟩ ∨ z=⟨1,-3⟩) ∧
    ([⟨3,1⟩,⟨-3,-1⟩,⟨-1,3⟩,⟨1,-3⟩] : List GaussianInt).Nodup ∧
    (∀ z : GaussianInt, Associated (⟨3,1⟩:GaussianInt) z → z.norm=10) := by
  have hfour : ∀ z : GaussianInt, Associated (⟨3,1⟩:GaussianInt) z ↔
      z=⟨3,1⟩ ∨ z=⟨-3,-1⟩ ∨ z=⟨-1,3⟩ ∨ z=⟨1,-3⟩ := by
    intro z
    constructor
    · rintro ⟨u,hu⟩
      have h := (gaussian_unit_four (u:GaussianInt)).1.mp u.isUnit
      rcases h with h|h|h|h
      · left; rw [← hu,h]; decide
      · right; left; rw [← hu,h]; decide
      · right; right; left; rw [← hu,h]; decide
      · right; right; right; rw [← hu,h]; decide
    · intro h
      have helper (w z : GaussianInt) (hw : IsUnit w) (hzw : (⟨3,1⟩:GaussianInt)*w=z) :
          Associated (⟨3,1⟩:GaussianInt) z := by
        obtain ⟨u,hu⟩ := hw
        exact ⟨u,by rw [hu,hzw]⟩
      rcases h with rfl|rfl|rfl|rfl
      · exact helper ⟨1,0⟩ _ ((gaussian_unit_four _).1.mpr (Or.inl rfl)) (by decide)
      · exact helper ⟨-1,0⟩ _ ((gaussian_unit_four _).1.mpr (Or.inr (Or.inl rfl))) (by decide)
      · exact helper ⟨0,1⟩ _ ((gaussian_unit_four _).1.mpr (Or.inr (Or.inr (Or.inl rfl)))) (by decide)
      · exact helper ⟨0,-1⟩ _ ((gaussian_unit_four _).1.mpr (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
  refine ⟨hfour,by decide,?_⟩
  intro z h
  rcases (hfour z).mp h with rfl|rfl|rfl|rfl <;> decide

end MathLibrary.ClassicalNumberTheory
