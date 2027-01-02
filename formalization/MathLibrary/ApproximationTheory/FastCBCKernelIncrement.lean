import MathLibrary.ApproximationTheory.FastCBCKernelMean

namespace MathLibrary.ApproximationTheory.FastCBCKernelIncrement
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.FastCBCPeriodicKernel
open MathLibrary.ApproximationTheory.FastCBCKernelMean
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-3c2dd811f2a6bd3a -/
def lCBCPrefixArray {d : ℕ} (s γ : Fin d → ℝ) (N : ℕ) (u : lFrequency d) (ℓ : ℕ) : ℝ :=
  ∏ i,lCBCKernelCos (s i) (γ i) ((ℓ:ℝ)*(u i:ℝ)/(N:ℝ))

/-- Math Workspace anchor: h-3c2dd811f2a6bd3a -/
theorem l_cbc_prefix_empty (s γ : Fin 0 → ℝ) (N ℓ : ℕ) (u : lFrequency 0) :
    lCBCPrefixArray s γ N u ℓ=1 := by
  simp [lCBCPrefixArray]

/-- Math Workspace anchor: h-3c2dd811f2a6bd3a -/
theorem l_cbc_kernel_product_snoc {d : ℕ} (s γ : Fin (d+1) → ℝ)
    (N : ℕ) (u : lFrequency d) (z : ℤ) (ℓ : ℕ) :
    lCBCPrefixArray s γ N (Fin.snoc u z) ℓ=
      lCBCPrefixArray (Fin.init s) (Fin.init γ) N u ℓ*
        lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((ℓ:ℝ)*(z:ℝ)/(N:ℝ)) := by
  simp only [lCBCPrefixArray,Fin.prod_univ_castSucc,Fin.init,Fin.snoc_castSucc,Fin.snoc_last]

/-- Math Workspace anchor: h-3c2dd811f2a6bd3a -/
theorem l_cbc_prefix_array_mean {d N : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d) :
    1+lWeightedDetMass s γ N u=(1/(N:ℝ))*(∑ ℓ∈Finset.range N,lCBCPrefixArray s γ N u ℓ) :=
  l_cbc_real_kernel_mass hs hg hN u

/-- Math Workspace anchor: h-3c2dd811f2a6bd3a -/
theorem l_cbc_kernel_mean_difference (N : ℕ) (v φ : ℕ → ℝ) :
    (1/(N:ℝ))*(∑ ℓ∈Finset.range N,v ℓ*φ ℓ)-
      (1/(N:ℝ))*(∑ ℓ∈Finset.range N,v ℓ)=
      (1/(N:ℝ))*(∑ ℓ∈Finset.range N,v ℓ*(φ ℓ-1)) := by
  rw [←mul_sub,←Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun ℓ _=>by ring)

/-- Math Workspace anchor: h-3c2dd811f2a6bd3a -/
theorem l_cbc_kernel_delta_exact {d N : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d) (z : ℤ) :
    lCBCDelta s γ N u z=
      (1/(N:ℝ))*(∑ ℓ∈Finset.range N,
        lCBCPrefixArray (Fin.init s) (Fin.init γ) N u ℓ*
          (lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((ℓ:ℝ)*(z:ℝ)/(N:ℝ))-1)) := by
  have hp := l_cbc_prefix_array_mean (s:=Fin.init s) (γ:=Fin.init γ)
    (fun i=>hs i.castSucc) (fun i=>hg i.castSucc) hN u
  have hf := l_cbc_prefix_array_mean hs hg hN (Fin.snoc u z)
  simp_rw [l_cbc_kernel_product_snoc] at hf
  calc
    _ = (1+lWeightedDetMass s γ N (Fin.snoc u z))-
        (1+lWeightedDetMass (Fin.init s) (Fin.init γ) N u) := by
      rw [l_cbc_mass_split hs hg N u z]
      ring
    _ = (1/(N:ℝ))*(∑ ℓ∈Finset.range N,
          lCBCPrefixArray (Fin.init s) (Fin.init γ) N u ℓ*
            lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((ℓ:ℝ)*(z:ℝ)/(N:ℝ)))-
        (1/(N:ℝ))*(∑ ℓ∈Finset.range N,lCBCPrefixArray (Fin.init s) (Fin.init γ) N u ℓ) := by
      rw [hf,hp]
    _ = _ := l_cbc_kernel_mean_difference N (lCBCPrefixArray (Fin.init s) (Fin.init γ) N u)
      (fun ℓ=>lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((ℓ:ℝ)*(z:ℝ)/(N:ℝ)))

/-- Math Workspace anchor: h-3c2dd811f2a6bd3a -/
theorem l_cbc_kernel_delta_finite_index {d N : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d) (z : ℤ) :
    lCBCDelta s γ N u z=
      (1/(N:ℝ))*(∑ ℓ : Fin N,
        lCBCPrefixArray (Fin.init s) (Fin.init γ) N u ℓ.val*
          (lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((ℓ.val:ℝ)*(z:ℝ)/(N:ℝ))-1)) := by
  rw [l_cbc_kernel_delta_exact hs hg hN u z,
    Fin.sum_univ_eq_sum_range (fun ℓ : ℕ=>
      lCBCPrefixArray (Fin.init s) (Fin.init γ) N u ℓ*
        (lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((ℓ:ℝ)*(z:ℝ)/(N:ℝ))-1)) N]

/-- Math Workspace anchor: h-3c2dd811f2a6bd3a -/
theorem l_cbc_kernel_risk_increment {d N : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d) (z : ℤ)
    (θ : lTorus (d+1)) (θ' : lTorus d) :
    lCBCSquaredRisk s γ N (Fin.snoc u z) θ=
      lCBCSquaredRisk (Fin.init s) (Fin.init γ) N u θ'+
        (1/(N:ℝ))*(∑ ℓ∈Finset.range N,
          lCBCPrefixArray (Fin.init s) (Fin.init γ) N u ℓ*
            (lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((ℓ:ℝ)*(z:ℝ)/(N:ℝ))-1)) := by
  rw [←l_cbc_kernel_delta_exact hs hg hN u z]
  exact l_cbc_squared_risk_split hs hg hN u z θ θ'

end
end MathLibrary.ApproximationTheory.FastCBCKernelIncrement
