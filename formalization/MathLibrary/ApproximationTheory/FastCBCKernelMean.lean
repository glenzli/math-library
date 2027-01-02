import MathLibrary.ApproximationTheory.FastCBCPeriodicKernel
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace MathLibrary.ApproximationTheory.FastCBCKernelMean
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.FastCBCPeriodicKernel
open Filter UnitAddTorus
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_complex_product_absolute (d : ℕ) (f : Fin d → ℤ → ℂ)
    (hs : ∀ i,Summable (fun m=>‖f i m‖)) :
    Summable (fun k : lFrequency d=>‖∏ i,f i (k i)‖) := by
  have H := (l_finite_product_sum d (fun i m=>‖f i m‖)
    (fun i m=>norm_nonneg (f i m)) hs).1
  exact H.congr (fun k=>(norm_prod Finset.univ (fun i=>f i (k i))).symm)

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_complex_product_tsum (d : ℕ) (f : Fin d → ℤ → ℂ)
    (hs : ∀ i,Summable (fun m=>‖f i m‖)) :
    (∑' k : lFrequency d,∏ i,f i (k i))=∏ i,∑' m : ℤ,f i m := by
  induction d with
  | zero =>
    letI : Unique (lFrequency 0) := ⟨⟨fun i=>Fin.elim0 i⟩,fun k=>funext fun i=>Fin.elim0 i⟩
    letI : Fintype (lFrequency 0) := Fintype.ofSubsingleton default
    simp [tsum_fintype]
  | succ d ih =>
    let g : Fin d → ℤ → ℂ := fun i=>f i.succ
    have hga : Summable (fun k : lFrequency d=>‖∏ i,g i (k i)‖) :=
      l_cbc_complex_product_absolute d g (fun i=>hs i.succ)
    have he := ih g (fun i=>hs i.succ)
    let e : ℤ × lFrequency d ≃ lFrequency (d+1) := Fin.consEquiv (fun _=>ℤ)
    let G : lFrequency (d+1) → ℂ := fun k=>∏ i,f i (k i)
    have hsplit (p : ℤ × lFrequency d) : G (e p)=f 0 p.1*∏ i,g i (p.2 i) := by
      unfold G e g
      rw [Fin.prod_univ_succ]
      simp
    change (∑' k,G k)=_
    calc
      _ = ∑' p : ℤ × lFrequency d,G (e p) := (e.tsum_eq G).symm
      _ = ∑' p : ℤ × lFrequency d,(f 0 p.1*∏ i,g i (p.2 i)) := tsum_congr hsplit
      _ = (∑' m : ℤ,f 0 m)*(∑' k : lFrequency d,∏ i,g i (k i)) :=
        (tsum_mul_tsum_of_summable_norm (hs 0) hga).symm
      _ = _ := by rw [he,Fin.prod_univ_succ]

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
def lCBCTensorTerm {d : ℕ} (s γ : Fin d → ℝ) (k : lFrequency d) (x : Fin d → ℝ) : ℂ :=
  ∏ i,lCBCKernelTerm (s i) (γ i) (k i) (x i)

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_tensor_norm {d : ℕ} (s : Fin d → ℝ) {γ : Fin d → ℝ}
    (hg : ∀ i,0<γ i) (k : lFrequency d) (x : Fin d → ℝ) :
    ‖lCBCTensorTerm s γ k x‖=lWeightedInvWeight s γ k := by
  unfold lCBCTensorTerm lWeightedInvWeight
  rw [norm_prod]
  exact Finset.prod_congr rfl (fun i _=>l_cbc_kernel_term_norm (s i) (hg i) (k i) (x i))

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_tensor_absolute {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (x : Fin d → ℝ) :
    Summable (fun k : lFrequency d=>‖lCBCTensorTerm s γ k x‖) := by
  exact (l_weighted_product_sum hs hg).1.congr (fun k=>(l_cbc_tensor_norm s hg k x).symm)

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_tensor_tsum {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (x : Fin d → ℝ) :
    (∑' k : lFrequency d,lCBCTensorTerm s γ k x)=
      ∏ i,lCBCKernelC (s i) (γ i) (x i) :=
  l_cbc_complex_product_tsum d (fun i m=>lCBCKernelTerm (s i) (γ i) m (x i))
    (fun i=>(l_cbc_kernel_absolute (hs i) (hg i) (x i)).1)

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_tensor_uniform {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) :
    TendstoUniformly
      (fun t : Finset (lFrequency d)=>fun x : Fin d → ℝ=>∑ k∈t,lCBCTensorTerm s γ k x)
      (fun x : Fin d → ℝ=>∏ i,lCBCKernelC (s i) (γ i) (x i)) atTop := by
  have H : TendstoUniformly
      (fun t : Finset (lFrequency d)=>fun x : Fin d → ℝ=>∑ k∈t,lCBCTensorTerm s γ k x)
      (fun x : Fin d → ℝ=>∑' k : lFrequency d,lCBCTensorTerm s γ k x) atTop :=
    tendstoUniformly_tsum (l_weighted_product_sum hs hg).1
      (fun k x=>(l_cbc_tensor_norm s hg k x).le)
  have hfun : (fun x : Fin d → ℝ=>∑' k : lFrequency d,lCBCTensorTerm s γ k x)=
      (fun x : Fin d → ℝ=>∏ i,lCBCKernelC (s i) (γ i) (x i)) :=
    funext (l_cbc_tensor_tsum hs hg)
  rw [hfun] at H
  exact H

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_phase_tensor {d : ℕ} (k : lFrequency d) (x : Fin d → ℝ) :
    (∏ i,lCBCPhase (k i) (x i))=mFourier k (fun i=>(x i : UnitAddCircle)) := by
  rw [l_mode_exp]
  simp only [lCBCPhase]
  rw [←Complex.exp_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_tensor_character {d : ℕ} (s γ : Fin d → ℝ) (k : lFrequency d) (x : Fin d → ℝ) :
    lCBCTensorTerm s γ k x=Complex.ofReal (lWeightedInvWeight s γ k)*
      mFourier k (fun i=>(x i : UnitAddCircle)) := by
  have hw : (∏ i,Complex.ofReal (lWeightedInvFactor (s i) (γ i) (k i)))=
      Complex.ofReal (lWeightedInvWeight s γ k) := by
    unfold lWeightedInvWeight
    exact (map_prod Complex.ofRealHom _ _).symm
  unfold lCBCTensorTerm lCBCKernelTerm
  rw [Finset.prod_mul_distrib,hw,l_cbc_phase_tensor]

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_lattice_tensor_term {d : ℕ} (s γ : Fin d → ℝ) (N : ℕ) (z k : lFrequency d) (ℓ : ℕ) :
    lCBCTensorTerm s γ k (fun i=>(ℓ:ℝ)*(z i:ℝ)/(N:ℝ))=
      Complex.ofReal (lWeightedInvWeight s γ k)*lRoot N z k^ℓ := by
  rw [l_cbc_tensor_character,l_offset_mode]

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_lattice_expansion {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (N : ℕ) (z : lFrequency d) (ℓ : ℕ) :
    (∏ i,lCBCKernelC (s i) (γ i) ((ℓ:ℝ)*(z i:ℝ)/(N:ℝ)))=
      ∑' k : lFrequency d,(Complex.ofReal (lWeightedInvWeight s γ k)*lRoot N z k^ℓ) := by
  rw [←l_cbc_tensor_tsum hs hg (fun i=>(ℓ:ℝ)*(z i:ℝ)/(N:ℝ))]
  exact tsum_congr (fun k=>l_cbc_lattice_tensor_term s γ N z k ℓ)

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_lattice_frequency_summable {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (N : ℕ) (z : lFrequency d) (ℓ : ℕ) :
    Summable (fun k : lFrequency d=>Complex.ofReal (lWeightedInvWeight s γ k)*lRoot N z k^ℓ) :=
  ((l_cbc_tensor_absolute hs hg (fun i=>(ℓ:ℝ)*(z i:ℝ)/(N:ℝ))).of_norm).congr
    (fun k=>l_cbc_lattice_tensor_term s γ N z k ℓ)

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_finite_average_exchange {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (N : ℕ) (z : lFrequency d) :
    (1/(N:ℂ))*(∑ ℓ∈Finset.range N,∏ i,lCBCKernelC (s i) (γ i) ((ℓ:ℝ)*(z i:ℝ)/(N:ℝ)))=
      ∑' k : lFrequency d,(Complex.ofReal (lWeightedInvWeight s γ k)*
        ((1/(N:ℂ))*(∑ ℓ∈Finset.range N,lRoot N z k^ℓ))) := by
  calc
    _ = (1/(N:ℂ))*(∑ ℓ∈Finset.range N,∑' k : lFrequency d,
        (Complex.ofReal (lWeightedInvWeight s γ k)*lRoot N z k^ℓ)) := by
      congr 1
      exact Finset.sum_congr rfl (fun ℓ _=>l_cbc_lattice_expansion hs hg N z ℓ)
    _ = (1/(N:ℂ))*(∑' k : lFrequency d,∑ ℓ∈Finset.range N,
        Complex.ofReal (lWeightedInvWeight s γ k)*lRoot N z k^ℓ) := by
      rw [Summable.tsum_finsetSum (fun ℓ _=>l_cbc_lattice_frequency_summable hs hg N z ℓ)]
    _ = _ := by
      rw [←tsum_mul_left]
      apply tsum_congr
      intro k
      rw [←Finset.mul_sum]
      ring

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_root_average {d N : ℕ} (hN : 0<N) (z k : lFrequency d) :
    (1/(N:ℂ))*(∑ ℓ∈Finset.range N,lRoot N z k^ℓ)=if k∈lDual N z then 1 else 0 := by
  rw [l_geometric_mode_sum hN z k]
  by_cases hk : k∈lDual N z
  · simp only [if_pos hk]
    exact one_div_mul_cancel (by exact_mod_cast hN.ne' : (N:ℂ)≠0)
  · simp only [if_neg hk,mul_zero]

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_dual_mask_mass {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (N : ℕ) (z : lFrequency d) :
    (∑' k : lFrequency d,(lDual N z).indicator (lWeightedInvWeight s γ) k)=
      1+lWeightedDetMass s γ N z := by
  let f := (lDual N z).indicator (lWeightedInvWeight s γ)
  have hf : Summable f := l_cbc_mask_summable hs hg (lDual N z)
  have hz : f 0=1 := by
    unfold f
    rw [Set.indicator_of_mem (l_dual_zero N z),l_weighted_product_zero]
  change (∑' k,f k)=_
  calc
    _ = f 0+(∑' k : lFrequency d,if k=0 then 0 else f k) := hf.tsum_eq_add_tsum_ite 0
    _ = 1+(∑' k : lFrequency d,(lDualNonzero N z).indicator (lWeightedInvWeight s γ) k) := by
      rw [hz]
      congr 1
      apply tsum_congr
      intro k
      by_cases hk : k=0 <;> by_cases hd : k∈lDual N z <;> simp [f,Set.indicator,lDualNonzero,hk,hd]
    _ = _ := by
      unfold lWeightedDetMass
      rw [tsum_subtype]

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_complex_kernel_average {d N : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (z : lFrequency d) :
    (1/(N:ℂ))*(∑ ℓ∈Finset.range N,∏ i,lCBCKernelC (s i) (γ i) ((ℓ:ℝ)*(z i:ℝ)/(N:ℝ)))=
      Complex.ofReal (1+lWeightedDetMass s γ N z) := by
  rw [l_cbc_finite_average_exchange hs hg N z]
  calc
    _ = ∑' k : lFrequency d,Complex.ofReal ((lDual N z).indicator (lWeightedInvWeight s γ) k) := by
      apply tsum_congr
      intro k
      rw [l_cbc_root_average hN z k]
      by_cases hk : k∈lDual N z <;> simp [Set.indicator,hk]
    _ = _ := by rw [←Complex.ofReal_tsum,l_cbc_dual_mask_mass hs hg N z]

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_real_kernel_product {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (x : Fin d → ℝ) :
    Complex.ofReal (∏ i,lCBCKernelCos (s i) (γ i) (x i))=
      ∏ i,lCBCKernelC (s i) (γ i) (x i) := by
  change Complex.ofRealHom (∏ i,lCBCKernelCos (s i) (γ i) (x i))=_
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _=>(l_cbc_kernel_cos_eq (hs i) (hg i) (x i)).symm)

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_real_kernel_mass {d N : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (z : lFrequency d) :
    1+lWeightedDetMass s γ N z=
      (1/(N:ℝ))*(∑ ℓ∈Finset.range N,∏ i,lCBCKernelCos (s i) (γ i) ((ℓ:ℝ)*(z i:ℝ)/(N:ℝ))) := by
  apply Complex.ofReal_injective
  rw [←l_cbc_complex_kernel_average hs hg hN z,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_natCast]
  congr 1
  have H : Complex.ofReal (∑ ℓ∈Finset.range N,∏ i,lCBCKernelCos (s i) (γ i) ((ℓ:ℝ)*(z i:ℝ)/(N:ℝ)))=
      ∑ ℓ∈Finset.range N,∏ i,lCBCKernelC (s i) (γ i) ((ℓ:ℝ)*(z i:ℝ)/(N:ℝ)) := by
    change Complex.ofRealHom (∑ ℓ∈Finset.range N,∏ i,lCBCKernelCos (s i) (γ i) ((ℓ:ℝ)*(z i:ℝ)/(N:ℝ)))=_
    rw [map_sum]
    exact Finset.sum_congr rfl (fun ℓ _=>l_cbc_real_kernel_product hs hg (fun i=>(ℓ:ℝ)*(z i:ℝ)/(N:ℝ)))
  exact H.symm

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_real_kernel_squared_risk {d N : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (z : lFrequency d) (θ : lTorus d) :
    1+lCBCSquaredRisk s γ N z θ=
      (1/(N:ℝ))*(∑ ℓ∈Finset.range N,∏ i,lCBCKernelCos (s i) (γ i) ((ℓ:ℝ)*(z i:ℝ)/(N:ℝ))) := by
  rw [l_cbc_squared_risk_eq hs hg hN z θ]
  exact l_cbc_real_kernel_mass hs hg hN z

/-- Math Workspace anchor: h-8e7ace8aef5d7938 -/
theorem l_cbc_real_kernel_worst_error {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (z : lFrequency d) (θ : lTorus d) :
    1+lWeightedEDet s γ N z θ^2=
      (1/(N:ℝ))*(∑ ℓ∈Finset.range N,∏ i,lCBCKernelCos (s i) (γ i) ((ℓ:ℝ)*(z i:ℝ)/(N:ℝ))) := by
  rw [(l_weighted_det_exact_square hd hs hg hN z θ).2.1]
  exact l_cbc_real_kernel_mass hs hg hN z

end
end MathLibrary.ApproximationTheory.FastCBCKernelMean
