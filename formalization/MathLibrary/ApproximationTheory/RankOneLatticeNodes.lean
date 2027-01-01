import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.Basic

namespace MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MeasureTheory
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
def lNode {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) (ℓ : ℕ) :
    UnitAddTorus (Fin d) :=
  fun i => θ i + (((ℓ : ℝ)*(z i : ℝ)/(N : ℝ)) : UnitAddCircle)

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
def lRule {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d))
    (f : UnitAddTorus (Fin d) → ℂ) : ℂ :=
  (1/(N : ℂ)) * ∑ ℓ ∈ Finset.range N, f (lNode N z θ ℓ)

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
def lRuleCLM {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) :
    C(UnitAddTorus (Fin d),ℂ) →L[ℂ] ℂ :=
  (1/(N : ℂ)) • ∑ ℓ ∈ Finset.range N, ContinuousMap.evalCLM ℂ (lNode N z θ ℓ)

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_rule_CLM_apply {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d))
    (f : C(UnitAddTorus (Fin d),ℂ)) : lRuleCLM N z θ f = lRule N z θ f := by
  simp only [lRuleCLM,lRule,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousMap.evalCLM_apply,smul_eq_mul]

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_rule_sum {ι : Type*} {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d))
    {g : ι → C(UnitAddTorus (Fin d),ℂ)} {f : C(UnitAddTorus (Fin d),ℂ)}
    (h : HasSum g f) : HasSum (fun j => lRule N z θ (g j)) (lRule N z θ f) := by
  simpa only [l_rule_CLM_apply] using (lRuleCLM N z θ).hasSum h

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_rule_fin_sum {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d))
    (f : UnitAddTorus (Fin d) → ℂ) :
    lRule N z θ f=(1/(N : ℂ))*∑ ℓ : Fin N,f (lNode N z θ ℓ.val) := by
  rw [lRule,Fin.sum_univ_eq_sum_range (fun ℓ : ℕ => f (lNode N z θ ℓ)) N]

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_rule_constant {d : ℕ} {N : ℕ} (hN : 0 < N) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) (c : ℂ) :
    lRule N z θ (fun _ => c)=c := by
  have hn : (N : ℂ)≠0 := by exact_mod_cast hN.ne'
  simp only [lRule,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp [hn]

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_node_zero {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) :
    lNode N z θ 0=θ := by
  funext i
  simp only [lNode,Nat.cast_zero,zero_mul,zero_div,AddCircle.coe_zero,add_zero]

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_node_eq_iff {d : ℕ} {N : ℕ} (hN : 0 < N) (z : Fin d → ℤ)
    (θ : UnitAddTorus (Fin d)) (a b : ℕ) :
    lNode N z θ a = lNode N z θ b ↔ ∀ i, (N : ℤ)∣((a : ℤ)-(b : ℤ))*z i := by
  have hn : (N : ℝ)≠0 := by exact_mod_cast hN.ne'
  constructor
  · intro h i
    have hc : (((a : ℝ)*(z i : ℝ)/(N : ℝ)) : UnitAddCircle) =
        (((b : ℝ)*(z i : ℝ)/(N : ℝ)) : UnitAddCircle) := add_left_cancel (congrFun h i)
    have hz : ((((a : ℝ)*(z i : ℝ)/(N : ℝ)-(b : ℝ)*(z i : ℝ)/(N : ℝ)) : ℝ) : UnitAddCircle)=0 := by
      rw [AddCircle.coe_sub,hc,sub_self]
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    have H : (m : ℝ) = ((a : ℝ)-(b : ℝ))*(z i : ℝ)/(N : ℝ) := by
      rw [zsmul_eq_mul,mul_one,← sub_div,← sub_mul] at hm
      exact hm
    have hreal : ((a : ℝ)-(b : ℝ))*(z i : ℝ) = (N : ℝ)*(m : ℝ) := by
      simpa only [mul_comm] using ((eq_div_iff hn).mp H).symm
    exact ⟨m,by exact_mod_cast hreal⟩
  · intro h
    funext i
    obtain ⟨m,hm⟩ := h i
    have hreal : ((a : ℝ)-(b : ℝ))*(z i : ℝ) = (N : ℝ)*(m : ℝ) := by exact_mod_cast hm
    have hz : ((((a : ℝ)*(z i : ℝ)/(N : ℝ)-(b : ℝ)*(z i : ℝ)/(N : ℝ)) : ℝ) : UnitAddCircle)=0 := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      refine ⟨m,?_⟩
      rw [zsmul_eq_mul,mul_one,← sub_div,← sub_mul]
      exact (eq_div_iff hn).mpr (by simpa only [mul_comm] using hreal.symm)
    rw [AddCircle.coe_sub] at hz
    exact congrArg (θ i + ·) (sub_eq_zero.mp hz)

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
def lGeneratorGCD {d : ℕ} (N : ℕ) (z : Fin d → ℤ) : ℕ :=
  Nat.gcd N (Finset.univ.gcd (fun i => (z i).natAbs))

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_gcd_dvd_N {d : ℕ} (N : ℕ) (z : Fin d → ℤ) : lGeneratorGCD N z ∣ N :=
  Nat.gcd_dvd_left _ _

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_gcd_dvd_coord {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    (lGeneratorGCD N z : ℤ) ∣ z i := by
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_natCast]
  exact (Nat.gcd_dvd_right N _).trans (Finset.gcd_dvd (Finset.mem_univ i))

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_gcd_greatest {d : ℕ} (N : ℕ) (z : Fin d → ℤ) {g : ℕ}
    (hN : g ∣ N) (hz : ∀ i, (g : ℤ) ∣ z i) : g ∣ lGeneratorGCD N z := by
  apply Nat.dvd_gcd hN
  apply Finset.dvd_gcd
  intro i _
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (hz i)

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_coordinate_coprime_cancel {d : ℕ} {N : ℕ} {z : Fin d → ℤ}
    (hg : lGeneratorGCD N z=1) {h : ℤ}
    (hd : ∀ i, (N : ℤ) ∣ h*z i) : (N : ℤ) ∣ h := by
  have H : N ∣ (Finset.univ : Finset (Fin d)).gcd (fun i => h.natAbs * (z i).natAbs) := by
    apply Finset.dvd_gcd
    intro i _
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (hd i)
  rw [Finset.gcd_mul_left,normalize_eq] at H
  have hc : Nat.Coprime N (Finset.univ.gcd (fun i => (z i).natAbs)) := hg
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact hc.dvd_of_dvd_mul_right H

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_nodes_injective {d : ℕ} {N : ℕ} (hN : 0 < N) (z : Fin d → ℤ)
    (θ : UnitAddTorus (Fin d)) (hg : lGeneratorGCD N z=1) :
    Function.Injective (fun ℓ : Fin N => lNode N z θ ℓ.val) := by
  intro a b hab
  have H := l_coordinate_coprime_cancel hg ((l_node_eq_iff hN z θ a.val b.val).mp hab)
  have ha := a.isLt
  have hb := b.isLt
  have hab0 : ((a.val : ℤ)-(b.val : ℤ))=0 := by
    by_cases h : (0 : ℤ) ≤ (a.val : ℤ)-(b.val : ℤ)
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h (by omega) H
    · have hn : -((a.val : ℤ)-(b.val : ℤ))=0 :=
        Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) (dvd_neg.mpr H)
      omega
  exact Fin.ext (by omega)

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
def lDistinctNodes {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) :
    Finset (UnitAddTorus (Fin d)) :=
  Finset.univ.image (fun ℓ : Fin N => lNode N z θ ℓ.val)

/-- Math Workspace anchor: h-adae7fd986addcc4 -/
theorem l_distinct_node_card {d : ℕ} {N : ℕ} (hN : 0 < N) (z : Fin d → ℤ)
    (θ : UnitAddTorus (Fin d)) (hg : lGeneratorGCD N z=1) :
    (lDistinctNodes N z θ).card=N := by
  unfold lDistinctNodes
  rw [Finset.card_image_of_injective _ (l_nodes_injective hN z θ hg),Finset.card_univ,Fintype.card_fin]

end
end MathLibrary.ApproximationTheory.RankOneLatticeNodes
