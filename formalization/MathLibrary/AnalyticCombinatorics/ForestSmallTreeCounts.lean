import MathLibrary.AnalyticCombinatorics.ForestSmallTreeProfile

namespace MathLibrary.AnalyticCombinatorics

open Finset ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

/-- Genuine pushforward of the limit law by one count coordinate (size j+1). Math Workspace anchor: h-875b616f5b6ceb8a -/
def forestSmallTreeCoordinatePMF (j : ℕ) : PMF ℕ :=
  forestSmallTreeLimitPMF.map (fun c => c j)

/-- Math Workspace anchor: h-875b616f5b6ceb8a -/
theorem forestSmallTreeCoordinatePMF_eq (j : ℕ) :
    forestSmallTreeCoordinatePMF j=poissonPMF (forestSmallTreePoissonRate j) := by
  classical
  ext k
  let S : Finset ℕ := {j}
  let v : S → ℕ := fun _ => k
  have h : forestSmallTreeCoordinatePMF j k = forestSmallTreeMarginal S v := by
    rw [forestSmallTreeCoordinatePMF,forestSmallTreeMarginal,PMF.map_apply,PMF.map_apply]
    apply tsum_congr
    intro c
    have hiff : v=(fun s:S => c s.val) ↔ k=c j := by
      constructor
      · intro h
        exact congrFun h ⟨j,by simp [S]⟩
      · intro h
        funext s
        have hj : s.val=j := Finset.mem_singleton.mp (show s.val∈({j}:Finset ℕ) from s.property)
        simpa [v,hj] using h
    by_cases he : k=c j <;> simp [he,hiff]
  rw [h,forestSmallTreeMarginal_exact]
  change ∏ i ∈ S.attach,poissonPMF (forestSmallTreePoissonRate i.val) k=_
  rw [Finset.prod_attach S (fun i : ℕ => poissonPMF (forestSmallTreePoissonRate i) k)]
  simp [S]

/-- The true first-moment series of an arbitrary Poisson PMF. Math Workspace anchor: h-875b616f5b6ceb8a -/
theorem forestPoisson_first_hasSum (r : ℝ≥0) :
    HasSum (fun k : ℕ => (k:ℝ)*(poissonPMF r k).toReal) (r:ℝ) := by
  have hterm (k : ℕ) : ((k+1:ℕ):ℝ)*(poissonPMF r (k+1)).toReal =
      (r:ℝ)*poissonPMFReal r k := by
    rw [←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg,
      poissonPMFReal,poissonPMFReal,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have h : (k.factorial:ℝ)≠0 := by positivity
    have hk : (k:ℝ)+1≠0 := by positivity
    field_simp
  let f := fun k : ℕ => (k:ℝ)*(poissonPMF r k).toReal
  have hs : HasSum (fun k : ℕ => f (k+1)) (r:ℝ) := by
    simp_rw [f,hterm]
    simpa only [mul_one] using (poissonPMFRealSum r).mul_left (r:ℝ)
  have hsum : Summable f := (summable_nat_add_iff 1).mp hs.summable
  have htotal : (∑' k,f k)=(r:ℝ) := by
    rw [hsum.tsum_eq_zero_add,hs.tsum_eq]
    simp [f]
  simpa only [htotal] using hsum.hasSum

/-- Math Workspace anchor: h-875b616f5b6ceb8a -/
theorem forestSmallTreeCoordinate_mean_hasSum (j : ℕ) :
    HasSum (fun k : ℕ => (k:ℝ)*(forestSmallTreeCoordinatePMF j k).toReal)
      (forestSmallTreeRate j) := by
  rw [forestSmallTreeCoordinatePMF_eq]
  exact forestPoisson_first_hasSum (forestSmallTreePoissonRate j)

/-- Math Workspace anchor: h-875b616f5b6ceb8a -/
theorem forestSmallTreeRate_one_two :
    forestSmallTreeRate 0=Real.exp (-1) ∧
      forestSmallTreeRate 1=Real.exp (-2)/2 := by
  simp only [forestSmallTreeRate,zero_add]
  constructor
  · rw [criticalUnrootedTreeWeight_formula 1 (by decide),treeRho]
    norm_num
  · norm_num only [Nat.reduceAdd]
    rw [criticalUnrootedTreeWeight_formula 2 (by decide),treeRho]
    norm_num
    rw [pow_two,←Real.exp_add]
    norm_num
    ring

/-- Exact actual finite means of singleton and two-vertex residual counts. Math Workspace anchor: h-875b616f5b6ceb8a -/
theorem forestSmallTreeCount_means :
    HasSum (fun k : ℕ => (k:ℝ)*(forestSmallTreeCoordinatePMF 0 k).toReal) (Real.exp (-1)) ∧
      HasSum (fun k : ℕ => (k:ℝ)*(forestSmallTreeCoordinatePMF 1 k).toReal) (Real.exp (-2)/2) := by
  exact ⟨forestSmallTreeRate_one_two.1 ▸ forestSmallTreeCoordinate_mean_hasSum 0,
    forestSmallTreeRate_one_two.2 ▸ forestSmallTreeCoordinate_mean_hasSum 1⟩

/-- True cylinder mass; coordinates j≥2 are unrestricted. Math Workspace anchor: h-875b616f5b6ceb8a -/
def forestSmallTreeNoSingletonOneDouble : ENNReal :=
  ∑' c : ℕ →₀ ℕ, if c 0=0 ∧ c 1=1 then forestSmallTreeLimitPMF c else 0

/-- Math Workspace anchor: h-875b616f5b6ceb8a -/
theorem forestSmallTreeNoSingletonOneDouble_exact :
    forestSmallTreeNoSingletonOneDouble.toReal =
      (Real.exp (-2)/2)*Real.exp (-(Real.exp (-1))-(Real.exp (-2)/2)) := by
  classical
  let S : Finset ℕ := {0,1}
  let v : S → ℕ := fun i => i.val
  have he : forestSmallTreeNoSingletonOneDouble=forestSmallTreeMarginal S v := by
    rw [forestSmallTreeNoSingletonOneDouble,forestSmallTreeMarginal,PMF.map_apply]
    apply tsum_congr
    intro c
    have hiff : v=(fun i:S => c i.val) ↔ c 0=0 ∧ c 1=1 := by
      constructor
      · intro h
        exact ⟨(congrFun h ⟨0,by simp [S]⟩).symm,(congrFun h ⟨1,by simp [S]⟩).symm⟩
      · rintro ⟨h0,h1⟩
        funext i
        have hi : i.val=0 ∨ i.val=1 := (Finset.mem_insert.mp (show i.val∈({0,1}:Finset ℕ) from i.property)).imp id Finset.mem_singleton.mp
        rcases hi with hi | hi <;> simp [v,hi,h0,h1]
    by_cases h : c 0=0 ∧ c 1=1 <;> simp [h,hiff]
  rw [he,forestSmallTreeMarginal_exact]
  change (∏ i ∈ S.attach,poissonPMF (forestSmallTreePoissonRate i.val) i.val).toReal=_
  rw [Finset.prod_attach S (fun i : ℕ => poissonPMF (forestSmallTreePoissonRate i) i)]
  simp only [S,Finset.prod_insert (by decide : 0∉({1}:Finset ℕ)),Finset.prod_singleton,
    ENNReal.toReal_mul,←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  simp only [poissonPMFReal,forestSmallTreePoissonRate,NNReal.coe_mk,forestSmallTreeRate_one_two.1,
    forestSmallTreeRate_one_two.2,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,
    mul_one,div_one]
  rw [←mul_assoc,←Real.exp_add]
  rw [show -Real.exp (-1)+ -(Real.exp (-2)/2)= -Real.exp (-1)-Real.exp (-2)/2 by ring]
  ring

end
end MathLibrary.AnalyticCombinatorics
