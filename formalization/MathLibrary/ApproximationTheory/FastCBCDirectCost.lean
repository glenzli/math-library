import MathLibrary.ApproximationTheory.FastCBCKernelIncrement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.ApproximationTheory.FastCBCDirectCost
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.FastCBCPeriodicKernel
open MathLibrary.ApproximationTheory.FastCBCKernelIncrement
open Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_kernel_sample_mod {s γ : ℝ} (hs : 1/2<s) (hg : 0<γ)
    {N : ℕ} (hN : 0<N) (ℓ z : ℕ) :
    lCBCKernelCos s γ ((ℓ:ℝ)*(z:ℝ)/(N:ℝ))=
      lCBCKernelCos s γ ((((ℓ*z)%N:ℕ):ℝ)/(N:ℝ)) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hv : (((ℓ*z)%N:ℕ):ℝ)+(N:ℝ)*(((ℓ*z)/N:ℕ):ℝ)=(ℓ:ℝ)*(z:ℝ) := by
    exact_mod_cast Nat.mod_add_div (ℓ*z) N
  have harg : (ℓ:ℝ)*(z:ℝ)/(N:ℝ)=(((ℓ*z)%N:ℕ):ℝ)/(N:ℝ)+(((ℓ*z)/N:ℕ):ℝ) := by
    apply (div_eq_iff hn).2
    rw [add_mul,div_mul_cancel₀ _ hn,mul_comm (((ℓ*z)/N:ℕ):ℝ) (N:ℝ)]
    exact hv.symm
  rw [harg]
  simpa only [mul_one] using
    ((l_cbc_kernel_cos_periodic hs hg).nat_mul ((ℓ*z)/N))
      ((((ℓ*z)%N:ℕ):ℝ)/(N:ℝ))

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_sample_index_lt {N : ℕ} (hN : 0<N) (ℓ z : ℕ) :
    (ℓ*z)%N<N := Nat.mod_lt _ hN

/- Unit-cost arithmetic primitives; array access and candidate iteration are not
arithmetic on sample values. Natural multiplication and remainder are counted
as one operation each as well. The reciprocal is an already computed input. -/
/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCNatMulCost (a b : ℕ) : ℕ × ℕ := (a*b,1)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCNatModCost (a b : ℕ) : ℕ × ℕ := (a%b,1)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCRealSubCost (a b : ℝ) : ℝ × ℕ := (a-b,1)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCRealMulCost (a b : ℝ) : ℝ × ℕ := (a*b,1)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCRealAddCost (a b : ℝ) : ℝ × ℕ := (a+b,1)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCRealDivCost (a b : ℝ) : ℝ × ℕ := (a/b,1)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCDirectTerm (N : ℕ) (v φ : ℕ → ℝ) (ℓ z : ℕ) : ℝ × ℕ :=
  let m := lCBCNatMulCost ℓ z
  let r := lCBCNatModCost m.1 N
  let w := lCBCRealSubCost (φ r.1) 1
  let p := lCBCRealMulCost (v ℓ) w.1
  (p.1,m.2+r.2+w.2+p.2)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_term_value_cost (N : ℕ) (v φ : ℕ → ℝ) (ℓ z : ℕ) :
    lCBCDirectTerm N v φ ℓ z=(v ℓ*(φ ((ℓ*z)%N)-1),4) := rfl

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCDirectFold (N : ℕ) (v φ : ℕ → ℝ) (z : ℕ) : ℕ → ℝ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let a := lCBCDirectFold N v φ z n
    let t := lCBCDirectTerm N v φ n z
    let b := lCBCRealAddCost a.1 t.1
    (b.1,a.2+t.2+b.2)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_fold_value_cost (N : ℕ) (v φ : ℕ → ℝ) (z n : ℕ) :
    lCBCDirectFold N v φ z n=(
      (∑ ℓ∈Finset.range n,v ℓ*(φ ((ℓ*z)%N)-1)),5*n) := by
  induction n with
  | zero => simp [lCBCDirectFold]
  | succ n ih =>
    simp [lCBCDirectFold,ih,l_cbc_direct_term_value_cost,lCBCRealAddCost,
      Finset.sum_range_succ,Nat.mul_succ,Nat.add_assoc]

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCDirectCandidate (N : ℕ) (v φ : ℕ → ℝ) (q : ℝ) (z : ℕ) : ℝ × ℕ :=
  let raw := lCBCDirectFold N v φ z N
  let scaled := lCBCRealMulCost q raw.1
  (scaled.1,raw.2+scaled.2)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_candidate_value_cost (N : ℕ) (v φ : ℕ → ℝ) (q : ℝ) (z : ℕ) :
    lCBCDirectCandidate N v φ q z=(
      q*(∑ ℓ∈Finset.range N,v ℓ*(φ ((ℓ*z)%N)-1)),5*N+1) := by
  simp [lCBCDirectCandidate,l_cbc_direct_fold_value_cost,lCBCRealMulCost]

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_candidate_native {d N : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d) (z : ℕ) :
    (lCBCDirectCandidate N (lCBCPrefixArray (Fin.init s) (Fin.init γ) N u)
      (fun j=>lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((j:ℝ)/(N:ℝ)))
      (1/(N:ℝ)) z).1=lCBCDelta s γ N u (z:ℤ) := by
  rw [l_cbc_direct_candidate_value_cost,l_cbc_kernel_delta_exact hs hg hN u (z:ℤ)]
  change (1/(N:ℝ))*(∑ ℓ∈Finset.range N,
    lCBCPrefixArray (Fin.init s) (Fin.init γ) N u ℓ*
      (lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((((ℓ*z)%N:ℕ):ℝ)/(N:ℝ))-1))=_
  congr 1
  apply Finset.sum_congr rfl
  intro ℓ _
  simp only [Int.cast_natCast]
  rw [l_cbc_kernel_sample_mod (hs (Fin.last d)) (hg (Fin.last d)) hN ℓ z]

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCDirectTable (N : ℕ) (v φ : ℕ → ℝ) (q : ℝ) :
    Fin (N-1) → ℝ × ℕ :=
  fun i=>lCBCDirectCandidate N v φ q (i.val+1)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_candidate_range {N : ℕ} (i : Fin (N-1)) :
    (0 < i.val+1) ∧ (i.val+1 < N) := by
  have h := i.isLt
  omega

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_index_iff {N z : ℕ} :
    (∃ i : Fin (N-1),i.val+1=z) ↔ 0<z ∧ z<N := by
  constructor
  · rintro ⟨i,rfl⟩
    exact l_cbc_direct_candidate_range i
  · rintro ⟨hz,hN⟩
    refine ⟨⟨z-1,by omega⟩,?_⟩
    change z-1+1=z
    omega

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_indices_injective (N : ℕ) :
    Function.Injective (fun i : Fin (N-1)=>i.val+1) := by
  intro i j h
  change i.val+1=j.val+1 at h
  exact Fin.ext (Nat.add_right_cancel h)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_table_native {d N : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d)
    (i : Fin (N-1)) :
    (lCBCDirectTable N (lCBCPrefixArray (Fin.init s) (Fin.init γ) N u)
      (fun j=>lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((j:ℝ)/(N:ℝ)))
      (1/(N:ℝ)) i).1=lCBCDelta s γ N u ((i.val+1:ℕ):ℤ) :=
  l_cbc_direct_candidate_native hs hg hN u (i.val+1)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCDirectBatchCost (N : ℕ) (v φ : ℕ → ℝ) (q : ℝ) : ℕ :=
  ∑ i : Fin (N-1),(lCBCDirectTable N v φ q i).2

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_batch_cost (N : ℕ) (v φ : ℕ → ℝ) (q : ℝ) :
    lCBCDirectBatchCost N v φ q=(N-1)*(5*N+1) := by
  simp [lCBCDirectBatchCost,lCBCDirectTable,l_cbc_direct_candidate_value_cost]

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_batch_bound {N : ℕ} (hN : 0<N) (v φ : ℕ → ℝ) (q : ℝ) :
    lCBCDirectBatchCost N v φ q≤6*N^2 := by
  rw [l_cbc_direct_batch_cost]
  calc
    _ ≤ N*(6*N) := Nat.mul_le_mul (Nat.sub_le N 1) (by omega)
    _ = _ := by ring

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_batch_bigO (v φ : ℕ → ℕ → ℝ) (q : ℕ → ℝ) :
    (fun N : ℕ=>(lCBCDirectBatchCost N (v N) (φ N) (q N):ℝ)) =O[atTop]
      (fun N : ℕ=>(N:ℝ)^2) := by
  apply IsBigO.of_bound 6
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg (N:ℝ))]
  exact_mod_cast l_cbc_direct_batch_bound (show 0<N by omega) (v N) (φ N) (q N)

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
def lCBCDirectPreparedCost (N : ℕ) (v φ : ℕ → ℝ) : ℕ :=
  let q := lCBCRealDivCost 1 (N:ℝ)
  q.2+lCBCDirectBatchCost N v φ q.1

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_prepared_cost (N : ℕ) (v φ : ℕ → ℝ) :
    lCBCDirectPreparedCost N v φ=1+(N-1)*(5*N+1) := by
  simp [lCBCDirectPreparedCost,lCBCRealDivCost,l_cbc_direct_batch_cost]

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_prepared_bound {N : ℕ} (hN : 0<N) (v φ : ℕ → ℝ) :
    lCBCDirectPreparedCost N v φ≤7*N^2 := by
  change 1+lCBCDirectBatchCost N v φ (1/(N:ℝ))≤_
  have h := l_cbc_direct_batch_bound hN v φ (1/(N:ℝ))
  have hsq : 1≤N^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hN hN
  omega

/-- Math Workspace anchor: h-4c51f0c04004fc78 -/
theorem l_cbc_direct_prepared_bigO (v φ : ℕ → ℕ → ℝ) :
    (fun N : ℕ=>(lCBCDirectPreparedCost N (v N) (φ N):ℝ)) =O[atTop]
      (fun N : ℕ=>(N:ℝ)^2) := by
  apply IsBigO.of_bound 7
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg (N:ℝ))]
  exact_mod_cast l_cbc_direct_prepared_bound (show 0<N by omega) (v N) (φ N)

end
end MathLibrary.ApproximationTheory.FastCBCDirectCost
