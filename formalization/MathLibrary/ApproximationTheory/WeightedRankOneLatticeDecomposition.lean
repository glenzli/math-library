import MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
import Mathlib.Algebra.BigOperators.Fin

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_dot_split {d : ℕ} (k : lFrequency (d+1)) (u : lFrequency d) (z : ℤ) :
    lDot k (Fin.snoc u z)=lDot (Fin.init k) u+k (Fin.last d)*z := by
  simp only [lDot,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,Fin.init]

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_weight_split {d : ℕ} (s γ : Fin (d+1) → ℝ) (k : lFrequency (d+1)) :
    lWeightedInvWeight s γ k=lWeightedInvWeight (Fin.init s) (Fin.init γ) (Fin.init k)*
      lWeightedInvFactor (s (Fin.last d)) (γ (Fin.last d)) (k (Fin.last d)) := by
  simp only [lWeightedInvWeight,Fin.prod_univ_castSucc,Fin.init]

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
def lCBCZeroDual {d : ℕ} (N : ℕ) (u : lFrequency d) (z : ℤ) : Set (lFrequency (d+1)) :=
  lDualNonzero N (Fin.snoc u z) ∩ {k | k (Fin.last d)=0}

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
def lCBCNewDual {d : ℕ} (N : ℕ) (u : lFrequency d) (z : ℤ) : Set (lFrequency (d+1)) :=
  lDualNonzero N (Fin.snoc u z) ∩ {k | k (Fin.last d)≠0}

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_zero_mem {d : ℕ} (N : ℕ) (u : lFrequency d) (z : ℤ) (k : lFrequency (d+1)) :
    k∈lCBCZeroDual N u z ↔ Fin.init k∈lDualNonzero N u ∧ k (Fin.last d)=0 := by
  change (k∈lDual N (Fin.snoc u z) ∧ k≠0) ∧ k (Fin.last d)=0 ↔
    (Fin.init k∈lDual N u ∧ Fin.init k≠0) ∧ k (Fin.last d)=0
  rw [l_dual_iff,l_dual_iff,l_cbc_dot_split]
  by_cases h : k (Fin.last d)=0
  · have hz : k=0 ↔ Fin.init k=0 := by
      constructor
      · intro hk
        subst k
        rfl
      · intro hk
        calc
          k = Fin.snoc (Fin.init k) (k (Fin.last d)) := (Fin.snoc_init_self k).symm
          _ = 0 := by rw [hk,h]; exact Fin.snoc_init_self (0:lFrequency (d+1))
    simp only [h,zero_mul,add_zero,hz,ne_eq, and_true]
  · simp only [h,and_false]

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_new_mem {d : ℕ} (N : ℕ) (u : lFrequency d) (z : ℤ) (k : lFrequency (d+1)) :
    k∈lCBCNewDual N u z ↔ k (Fin.last d)≠0 ∧
      (N : ℤ) ∣ lDot (Fin.init k) u+k (Fin.last d)*z := by
  change (k∈lDual N (Fin.snoc u z) ∧ k≠0) ∧ k (Fin.last d)≠0 ↔ _
  rw [l_dual_iff,l_cbc_dot_split]
  constructor
  · rintro ⟨⟨hd,_⟩,h⟩
    exact ⟨h,hd⟩
  · rintro ⟨h,hd⟩
    exact ⟨⟨hd,fun hk=>h (by rw [hk,Pi.zero_apply])⟩,h⟩

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
def lCBCZeroEquiv {d : ℕ} (N : ℕ) (u : lFrequency d) (z : ℤ) :
    ↥(lDualNonzero N u) ≃ ↥(lCBCZeroDual N u z) where
  toFun k := ⟨Fin.snoc k.val 0,(l_cbc_zero_mem N u z _).mpr
    ⟨by rw [Fin.init_snoc]; exact k.property,Fin.snoc_last _ _⟩⟩
  invFun k := ⟨Fin.init k.val,((l_cbc_zero_mem N u z _).mp k.property).1⟩
  left_inv k := by
    apply Subtype.ext
    change Fin.init (Fin.snoc (α:=fun _ : Fin (d+1)=>ℤ) k.val (0:ℤ))=k.val
    exact Fin.init_snoc (α:=fun _ : Fin (d+1)=>ℤ) 0 k.val
  right_inv k := by
    apply Subtype.ext
    change Fin.snoc (Fin.init k.val) 0=k.val
    rw [←((l_cbc_zero_mem N u z _).mp k.property).2,Fin.snoc_init_self]

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
def lCBCDelta {d : ℕ} (s γ : Fin (d+1) → ℝ) (N : ℕ) (u : lFrequency d) (z : ℤ) : ℝ :=
  ∑' k : ↥(lCBCNewDual N u z),lWeightedInvWeight s γ k.val

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_delta_summable {d : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (N : ℕ) (u : lFrequency d) (z : ℤ) :
    Summable (fun k : ↥(lCBCNewDual N u z)=>lWeightedInvWeight s γ k.val) :=
  (l_weighted_product_sum hs hg).1.subtype _

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_delta_nonneg {d : ℕ} (s : Fin (d+1) → ℝ) {γ : Fin (d+1) → ℝ}
    (hg : ∀ i,0<γ i) (N : ℕ) (u : lFrequency d) (z : ℤ) : 0≤lCBCDelta s γ N u z :=
  tsum_nonneg (fun k=>(l_weighted_product_pos s hg k.val).le)

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_zero_mass {d : ℕ} (s γ : Fin (d+1) → ℝ) (N : ℕ) (u : lFrequency d) (z : ℤ) :
    (∑' k : ↥(lCBCZeroDual N u z),lWeightedInvWeight s γ k.val)=
      lWeightedDetMass (Fin.init s) (Fin.init γ) N u := by
  let e := lCBCZeroEquiv N u z
  calc
    _ = ∑' k : ↥(lDualNonzero N u),lWeightedInvWeight s γ (e k).val := (e.tsum_eq _).symm
    _ = _ := by
      unfold lWeightedDetMass
      apply tsum_congr
      intro k
      have he : (e k).val=Fin.snoc (α:=fun _ : Fin (d+1)=>ℤ) k.val (0:ℤ) := rfl
      rw [he,l_cbc_weight_split,Fin.init_snoc,Fin.snoc_last,l_weighted_inv_zero,mul_one]

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_mask_summable {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (U : Set (lFrequency d)) :
    Summable (U.indicator (lWeightedInvWeight s γ)) := by
  apply (l_weighted_product_sum hs hg).1.of_nonneg_of_le
  · intro k
    by_cases hk : k∈U
    · rw [Set.indicator_of_mem hk]
      exact (l_weighted_product_pos s hg k).le
    · rw [Set.indicator_of_notMem hk]
  · intro k
    by_cases hk : k∈U
    · rw [Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk]
      exact (l_weighted_product_pos s hg k).le

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_mass_split {d : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (N : ℕ) (u : lFrequency d) (z : ℤ) :
    lWeightedDetMass s γ N (Fin.snoc u z)=lWeightedDetMass (Fin.init s) (Fin.init γ) N u+
      lCBCDelta s γ N u z := by
  rw [←l_cbc_zero_mass s γ N u z]
  unfold lWeightedDetMass lCBCDelta
  rw [tsum_subtype (lDualNonzero N (Fin.snoc u z)) (lWeightedInvWeight s γ),
    tsum_subtype (lCBCZeroDual N u z) (lWeightedInvWeight s γ),
    tsum_subtype (lCBCNewDual N u z) (lWeightedInvWeight s γ),
    ←(l_cbc_mask_summable hs hg (lCBCZeroDual N u z)).tsum_add
      (l_cbc_mask_summable hs hg (lCBCNewDual N u z))]
  apply tsum_congr
  intro k
  by_cases hD : k∈lDualNonzero N (Fin.snoc u z) <;> by_cases hL : k (Fin.last d)=0 <;>
    simp [Set.indicator,lCBCZeroDual,lCBCNewDual,hD,hL]

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_mass_zero (s γ : Fin 0 → ℝ) (N : ℕ) (u : lFrequency 0) :
    lWeightedDetMass s γ N u=0 := by
  letI : IsEmpty ↥(lDualNonzero N u) := ⟨fun k=>k.property.2 (funext (fun i=>Fin.elim0 i))⟩
  unfold lWeightedDetMass
  exact tsum_empty

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
def lCBCSquaredRisk {d : ℕ} (s γ : Fin d → ℝ) (N : ℕ) (u : lFrequency d) (θ : lTorus d) : ℝ :=
  if d=0 then 0 else lWeightedEDet s γ N u θ ^ 2

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_squared_risk_eq {d N : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d) (θ : lTorus d) :
    lCBCSquaredRisk s γ N u θ=lWeightedDetMass s γ N u := by
  by_cases hd : d=0
  · subst d
    rw [lCBCSquaredRisk,if_pos rfl,l_cbc_mass_zero]
  · rw [lCBCSquaredRisk,if_neg hd]
    exact (l_weighted_det_exact_square (Nat.pos_of_ne_zero hd) hs hg hN u θ).2.1

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_squared_risk_split {d N : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d) (z : ℤ)
    (θ : lTorus (d+1)) (θ' : lTorus d) :
    lCBCSquaredRisk s γ N (Fin.snoc u z) θ=lCBCSquaredRisk (Fin.init s) (Fin.init γ) N u θ'+
      lCBCDelta s γ N u z := by
  have hp : lCBCSquaredRisk (Fin.init s) (Fin.init γ) N u θ'=
      lWeightedDetMass (Fin.init s) (Fin.init γ) N u :=
    l_cbc_squared_risk_eq (s:=Fin.init s) (γ:=Fin.init γ)
      (fun i=>hs i.castSucc) (fun i=>hg i.castSucc) hN u θ'
  rw [l_cbc_squared_risk_eq hs hg hN,hp,l_cbc_mass_split hs hg N u z]

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_minimization_iff {d N : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d)
    (θ : lTorus (d+1)) (a b : ℤ) :
    lCBCSquaredRisk s γ N (Fin.snoc u a) θ≤lCBCSquaredRisk s γ N (Fin.snoc u b) θ ↔
      lCBCDelta s γ N u a≤lCBCDelta s γ N u b := by
  rw [l_cbc_squared_risk_split hs hg hN u a θ 0,l_cbc_squared_risk_split hs hg hN u b θ 0]
  exact add_le_add_iff_left _

/-- Math Workspace anchor: h-8ecaca5e282bd308 -/
theorem l_cbc_candidate_minimizer_iff {d N : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d)
    (θ : lTorus (d+1)) (C : Set ℤ) (z : ℤ) :
    (z∈C ∧ ∀ y∈C,lCBCSquaredRisk s γ N (Fin.snoc u z) θ≤
      lCBCSquaredRisk s γ N (Fin.snoc u y) θ) ↔
    (z∈C ∧ ∀ y∈C,lCBCDelta s γ N u z≤lCBCDelta s γ N u y) := by
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨hz,fun y hy=>(l_cbc_minimization_iff hs hg hN u θ z y).mp (h y hy)⟩
  · rintro ⟨hz,h⟩
    exact ⟨hz,fun y hy=>(l_cbc_minimization_iff hs hg hN u θ z y).mpr (h y hy)⟩

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
