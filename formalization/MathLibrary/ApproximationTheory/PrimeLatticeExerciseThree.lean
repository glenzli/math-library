import MathLibrary.ApproximationTheory.PrimeLatticeFractionalSelection

namespace MathLibrary.ApproximationTheory.PrimeLatticeExerciseThree
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMean
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalSelection
open scoped BigOperators Classical
noncomputable section

/-- Math Workspace anchor: h-33f0a4aed5bb87fd -/
theorem l_ex80_3_numbers :
    (1:ℝ)/4<4/15 ∧ (4:ℝ)/15<2/7 ∧ (4:ℝ)/15≤1 ∧
      1/(2*(4/15:ℝ))=15/8 ∧ (7:ℝ)/4<15/8 := by
  norm_num

/-- Math Workspace anchor: h-33f0a4aed5bb87fd -/
theorem l_ex80_3_admissible {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hm : lPrimeMinSmooth hd s=2) :
    1/(2*lPrimeMinSmooth hd s)<(4:ℝ)/15 ∧ (4:ℝ)/15≤1 ∧
      lPrimeMinSmooth hd s-(1:ℝ)/4<1/(2*(4/15:ℝ)) := by
  rw [hm]
  norm_num

/-- Math Workspace anchor: h-33f0a4aed5bb87fd -/
theorem l_ex80_3_coordinates {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hm : lPrimeMinSmooth hd s=2) (i : Fin d) :
    2≤s i ∧ 1/2<s i ∧ (16:ℝ)/15≤2*s i*(4/15:ℝ) ∧ 1<2*s i*(4/15:ℝ) := by
  have H := (l_prime_min_spec hd s).2 i
  rw [hm] at H
  exact ⟨H,by linarith,by linarith,by linarith⟩

/-- Math Workspace anchor: h-33f0a4aed5bb87fd -/
theorem l_ex80_3_actual_sum {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hm : lPrimeMinSmooth hd s=2) :
    Summable (fun k : {k : lFrequency d // k≠0}=>(lWeight s k)^(-(4/15:ℝ))) ∧
      lFracS s (4/15)=(∏ i,(1+2*(riemannZeta ((8*s i/15:ℝ):ℂ)).re))-1 := by
  have hs (i : Fin d) : 1/2<s i := (l_ex80_3_coordinates hd hm i).2.1
  have hl := (l_ex80_3_admissible hd hm).1
  refine ⟨l_frac_S_summable hd hs hl,?_⟩
  rw [l_frac_S_exact hd hs hl]
  have he (i : Fin d) : (2*(s i*(4/15:ℝ)):ℝ)=8*s i/15 := by ring
  simp_rw [lFracA,he]

/-- Math Workspace anchor: h-33f0a4aed5bb87fd -/
def lEx80ExplicitConstant {d : ℕ} (s : Fin d → ℝ) : ℝ :=
  (2*((∏ i,(1+2*(riemannZeta ((8*s i/15:ℝ):ℂ)).re))-1))^(15/8:ℝ)

/-- Math Workspace anchor: h-33f0a4aed5bb87fd -/
theorem l_ex80_3_constant_eq {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hm : lPrimeMinSmooth hd s=2) :
    lEx80ExplicitConstant s=(2*lFracS s (4/15))^(1/(2*(4/15:ℝ))) := by
  rw [lEx80ExplicitConstant,(l_ex80_3_actual_sum hd hm).2,l_ex80_3_numbers.2.2.2.1]

/-- Math Workspace anchor: h-33f0a4aed5bb87fd -/
theorem l_ex80_3_constant_nonneg {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hm : lPrimeMinSmooth hd s=2) : 0≤lEx80ExplicitConstant s := by
  rw [l_ex80_3_constant_eq hd hm]
  exact Real.rpow_nonneg (mul_nonneg (by norm_num) (l_frac_S_nonneg s (4/15))) _

/-- Math Workspace anchor: h-33f0a4aed5bb87fd -/
theorem l_ex80_3_fixed_generator {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hm : lPrimeMinSmooth hd s=2) (p : ℕ) (hp : p.Prime) :
    ∃ z : lPrimeGenerator p d,
      lPrimeDetError s z≤lEx80ExplicitConstant s*(p:ℝ)^(-(15/8:ℝ)) ∧
      ∀ θ : lTorus d,lEDet s p (lPrimeLift z.val) θ≤
        lEx80ExplicitConstant s*(p:ℝ)^(-(15/8:ℝ)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hs (i : Fin d) : 1/2<s i := (l_ex80_3_coordinates hd hm i).2.1
  obtain ⟨hl,h1,_⟩:=l_ex80_3_admissible hd hm
  obtain ⟨z,_,hz⟩:=l_frac_exists_fixed_generator (p:=p) hd hs hl h1
  rw [←l_ex80_3_constant_eq hd hm,l_ex80_3_numbers.2.2.2.1] at hz
  refine ⟨z,hz,fun θ=>?_⟩
  rw [←l_prime_det_err_shift_eq hd hs z θ]
  exact hz

/-- Math Workspace anchor: h-33f0a4aed5bb87fd -/
theorem l_ex80_3_fixed_constant {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hm : lPrimeMinSmooth hd s=2) :
    ∃ C : ℝ, C=lEx80ExplicitConstant s ∧ 0≤C ∧
      ∀ p : ℕ,p.Prime → ∃ z : lPrimeGenerator p d,
        lPrimeDetError s z≤C*(p:ℝ)^(-(15/8:ℝ)) := by
  refine ⟨lEx80ExplicitConstant s,rfl,l_ex80_3_constant_nonneg hd hm,?_⟩
  intro p hp
  obtain ⟨z,hz,_⟩:=l_ex80_3_fixed_generator hd hm p hp
  exact ⟨z,hz⟩

end
end MathLibrary.ApproximationTheory.PrimeLatticeExerciseThree
