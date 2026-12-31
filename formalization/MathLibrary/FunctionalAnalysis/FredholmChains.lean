-- Exercise 14.4: full stabilization and direct-sum splitting.
import MathLibrary.FunctionalAnalysis.FredholmClosedRange
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
local notation "Op" => X →L[𝕜] X

def fredholmChainN (K:Op) (n:ℕ) : Submodule 𝕜 X :=
  LinearMap.ker ((fredholmDefect K)^n).toLinearMap

def fredholmChainY (K:Op) (n:ℕ) : Submodule 𝕜 X :=
  LinearMap.range ((fredholmDefect K)^n).toLinearMap

theorem fredholmChainN_mono (K:Op) : Monotone (fredholmChainN K) := by
  intro m n h
  simpa only [fredholmChainN,ContinuousLinearMap.coe_pow] using
    ((fredholmDefect K).toLinearMap.iterateKer.monotone h)

theorem fredholmChainY_anti (K:Op) : Antitone (fredholmChainY K) := by
  intro m n h
  simpa only [fredholmChainY,ContinuousLinearMap.coe_pow] using
    ((fredholmDefect K).toLinearMap.iterateRange.monotone h :
      ((fredholmDefect K).toLinearMap^n).range≤((fredholmDefect K).toLinearMap^m).range)

theorem fredholmChain_power_compact (K:Op) (hK:IsCompactOperator K) (n:ℕ) :
    IsCompactOperator (1-(fredholmDefect K)^n : Op) := by
  induction n with
  | zero => simpa using (isCompactOperator_zero : IsCompactOperator (0:X→X))
  | succ n ih =>
    have h := ih.add (hK.clm_comp ((fredholmDefect K)^n))
    have he : (1-(fredholmDefect K)^(n+1):Op) =
        (1-(fredholmDefect K)^n)+((fredholmDefect K)^n)*K := by
      simp only [pow_succ,fredholmDefect]
      noncomm_ring
    rw [he]
    exact h

theorem fredholmChainN_closed (K:Op) (n:ℕ) : IsClosed (fredholmChainN K n:Set X) :=
  ((fredholmDefect K)^n).isClosed_ker

theorem fredholmChainY_closed (K:Op) (hK:IsCompactOperator K) (n:ℕ) :
    IsClosed (fredholmChainY K n:Set X) := by
  have hc := fredholmDefect_range_closed (1-(fredholmDefect K)^n) (fredholmChain_power_compact K hK n)
  have he : fredholmDefect (1-(fredholmDefect K)^n)=(fredholmDefect K)^n := by
    unfold fredholmDefect
    abel
  rw [he] at hc
  exact hc

theorem fredholmChainN_T (K:Op) (n:ℕ) (x:X) :
    x∈fredholmChainN K (n+1) ↔ fredholmDefect K x∈fredholmChainN K n := by
  change ((fredholmDefect K)^(n+1)) x=0 ↔ ((fredholmDefect K)^n) (fredholmDefect K x)=0
  rw [pow_succ,ContinuousLinearMap.mul_apply]

theorem fredholmChainY_succ (K:Op) (n:ℕ) :
    fredholmChainY K (n+1)=(fredholmChainY K n).map (fredholmDefect K).toLinearMap := by
  simpa only [fredholmChainY,ContinuousLinearMap.coe_pow] using
    (LinearMap.iterateRange_succ (f:=(fredholmDefect K).toLinearMap) (n:=n))

theorem fredholmChainY_T (K:Op) (n:ℕ) (x:X) (hx:x∈fredholmChainY K n) :
    fredholmDefect K x∈fredholmChainY K (n+1) := by
  rw [fredholmChainY_succ]
  exact ⟨x,hx,rfl⟩

theorem fredholmChainN_K (K:Op) (n:ℕ) (x:X) (hx:x∈fredholmChainN K n) :
    K x∈fredholmChainN K n := by
  have hTx : fredholmDefect K x∈fredholmChainN K n :=
    (fredholmChainN_T K n x).mp ((fredholmChainN_mono K (by omega)) hx)
  have he : K x=x-fredholmDefect K x := by rw [fredholmDefect_apply]; abel
  rw [he]
  exact Submodule.sub_mem _ hx hTx

theorem fredholmChainY_K (K:Op) (n:ℕ) (x:X) (hx:x∈fredholmChainY K n) :
    K x∈fredholmChainY K n := by
  have hTx : fredholmDefect K x∈fredholmChainY K n :=
    (fredholmChainY_anti K (by omega)) (fredholmChainY_T K n x hx)
  have he : K x=x-fredholmDefect K x := by rw [fredholmDefect_apply]; abel
  rw [he]
  exact Submodule.sub_mem _ hx hTx

/-- Riesz in the larger submodule, with its inherited norm and the actual smaller subspace. -/
theorem fredholmChain_riesz_between (A B:Submodule 𝕜 X) (h:A<B)
    (hA:IsClosed (A:Set X)) :
    ∃ x:X,x∈B ∧ ‖x‖=1 ∧ ∀ y∈A,(1/2:ℝ)<‖x-y‖ := by
  let M := A.comap B.subtype
  have hM : IsClosed (M:Set B) := hA.preimage continuous_subtype_val
  have hp : M≠⊤ := by
    intro he
    have hle : B≤A := by
      intro x hx
      have hm : (⟨x,hx⟩:B)∈M := by rw [he]; trivial
      exact hm
    exact h.not_ge hle
  obtain ⟨x,hx,hfar⟩ := riesz_strict_infDist M hM hp (1/2) (by norm_num) (by norm_num)
  refine ⟨x,x.property,hx,fun y hy => ?_⟩
  let v : B := ⟨y,h.le hy⟩
  have hv : v∈M := hy
  have hdist := Metric.infDist_le_dist_of_mem (x:=x) (show v∈(M:Set B) from hv)
  change Metric.infDist x (M:Set B) ≤ dist (x:X) y at hdist
  rw [dist_eq_norm] at hdist
  exact hfar.trans_le hdist

theorem fredholmChainN_some_eq (K:Op) (hK:IsCompactOperator K) :
    ∃ n,fredholmChainN K (n+1)=fredholmChainN K n := by
  by_contra! h
  have hp (n:ℕ) : fredholmChainN K n<fredholmChainN K (n+1) :=
    lt_of_le_of_ne (fredholmChainN_mono K (by omega)) (Ne.symm (h n))
  choose x hx hnorm hfar using fun n => fredholmChain_riesz_between _ _ (hp n) (fredholmChainN_closed K n)
  have hb := (compactOperator_sequence_bounded_iff x).mpr ⟨1,fun n=>(hnorm n).le⟩
  apply fredholmCompact_no_separated K hK x hb (1/2) (by norm_num)
  intro n m hnm
  have ht (i j:ℕ) (hij:i<j) : (1/2:ℝ)<‖K (x j)-K (x i)‖ := by
    have hTx : fredholmDefect K (x j)∈fredholmChainN K j := (fredholmChainN_T K j _).mp (hx j)
    have hKx : K (x i)∈fredholmChainN K j :=
      (fredholmChainN_mono K (by omega)) (fredholmChainN_K K (i+1) _ (hx i))
    have he : K (x j)-K (x i)=x j-(fredholmDefect K (x j)+K (x i)) := by
      rw [fredholmDefect_apply]
      abel
    rw [he]
    exact hfar j _ (Submodule.add_mem _ hTx hKx)
  rcases lt_or_gt_of_ne hnm with hnm|hmn
  · rw [norm_sub_rev]; exact ht n m hnm
  · exact ht m n hmn

theorem fredholmChainY_some_eq (K:Op) (hK:IsCompactOperator K) :
    ∃ n,fredholmChainY K (n+1)=fredholmChainY K n := by
  by_contra! h
  have hp (n:ℕ) : fredholmChainY K (n+1)<fredholmChainY K n :=
    lt_of_le_of_ne (fredholmChainY_anti K (by omega)) (h n)
  choose x hx hnorm hfar using fun n => fredholmChain_riesz_between _ _ (hp n) (fredholmChainY_closed K hK (n+1))
  have hb := (compactOperator_sequence_bounded_iff x).mpr ⟨1,fun n=>(hnorm n).le⟩
  apply fredholmCompact_no_separated K hK x hb (1/2) (by norm_num)
  intro n m hnm
  have ht (i j:ℕ) (hij:i<j) : (1/2:ℝ)<‖K (x i)-K (x j)‖ := by
    have hTx : fredholmDefect K (x i)∈fredholmChainY K (i+1) := fredholmChainY_T K i _ (hx i)
    have hKx : K (x j)∈fredholmChainY K (i+1) :=
      (fredholmChainY_anti K (by omega)) (fredholmChainY_K K j _ (hx j))
    have he : K (x i)-K (x j)=x i-(fredholmDefect K (x i)+K (x j)) := by
      rw [fredholmDefect_apply]
      abel
    rw [he]
    exact hfar i _ (Submodule.add_mem _ hTx hKx)
  rcases lt_or_gt_of_ne hnm with hnm|hmn
  · exact ht n m hnm
  · rw [norm_sub_rev]; exact ht m n hmn

theorem fredholmChainN_step (K:Op) (n:ℕ)
    (h:fredholmChainN K (n+1)=fredholmChainN K n) :
    fredholmChainN K (n+2)=fredholmChainN K (n+1) := by
  ext x
  calc
    x∈fredholmChainN K (n+2) ↔ fredholmDefect K x∈fredholmChainN K (n+1) := fredholmChainN_T K (n+1) x
    _ ↔ fredholmDefect K x∈fredholmChainN K n := by rw [h]
    _ ↔ x∈fredholmChainN K (n+1) := (fredholmChainN_T K n x).symm

theorem fredholmChainY_step (K:Op) (n:ℕ)
    (h:fredholmChainY K (n+1)=fredholmChainY K n) :
    fredholmChainY K (n+2)=fredholmChainY K (n+1) := by
  calc
    fredholmChainY K (n+2) = (fredholmChainY K (n+1)).map (fredholmDefect K).toLinearMap := fredholmChainY_succ K (n+1)
    _ = (fredholmChainY K n).map (fredholmDefect K).toLinearMap := by rw [h]
    _ = fredholmChainY K (n+1) := (fredholmChainY_succ K n).symm

theorem fredholmChainN_stabilizes (K:Op) (hK:IsCompactOperator K) :
    ∃ n,∀ m≥n,fredholmChainN K m=fredholmChainN K n := by
  obtain ⟨n,hn⟩:=fredholmChainN_some_eq K hK
  have hs (i:ℕ) : fredholmChainN K (n+i+1)=fredholmChainN K (n+i) := by
    induction i with
    | zero => simpa using hn
    | succ i ih => simpa [Nat.add_assoc] using fredholmChainN_step K (n+i) ih
  have he (i:ℕ) : fredholmChainN K (n+i)=fredholmChainN K n := by
    induction i with
    | zero => simp
    | succ i ih => rw [show n+(i+1)=n+i+1 by omega,hs,ih]
  refine ⟨n,fun m hm=>?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact he i

theorem fredholmChainY_stabilizes (K:Op) (hK:IsCompactOperator K) :
    ∃ n,∀ m≥n,fredholmChainY K m=fredholmChainY K n := by
  obtain ⟨n,hn⟩:=fredholmChainY_some_eq K hK
  have hs (i:ℕ) : fredholmChainY K (n+i+1)=fredholmChainY K (n+i) := by
    induction i with
    | zero => simpa using hn
    | succ i ih => simpa [Nat.add_assoc] using fredholmChainY_step K (n+i) ih
  have he (i:ℕ) : fredholmChainY K (n+i)=fredholmChainY K n := by
    induction i with
    | zero => simp
    | succ i ih => rw [show n+(i+1)=n+i+1 by omega,hs,ih]
  refine ⟨n,fun m hm=>?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact he i

theorem fredholmChain_split (K:Op) (n:ℕ)
    (hN:fredholmChainN K (n+n)=fredholmChainN K n)
    (hY:fredholmChainY K (n+n)=fredholmChainY K n) :
    IsCompl (fredholmChainN K n) (fredholmChainY K n) := by
  let T := fredholmDefect K
  constructor
  · rw [Submodule.disjoint_def]
    intro y hyN hyY
    obtain ⟨x,hx⟩ := hyY
    have hxN : x∈fredholmChainN K (n+n) := by
      change (T^(n+n)) x=0
      rw [pow_add,ContinuousLinearMap.mul_apply]
      change (T^n) x=y at hx
      rw [hx]
      exact hyN
    rw [hN] at hxN
    exact hx.symm.trans hxN
  · rw [codisjoint_iff]
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hy : (T^n) x ∈ fredholmChainY K (n+n) := by rw [hY]; exact ⟨x,rfl⟩
    obtain ⟨z,hz⟩:=hy
    change (T^(n+n)) z=(T^n) x at hz
    rw [pow_add,ContinuousLinearMap.mul_apply] at hz
    refine Submodule.mem_sup.mpr ⟨x-(T^n) z,?_,(T^n) z,⟨z,rfl⟩,by abel⟩
    change (T^n) (x-(T^n) z)=0
    rw [map_sub,hz,sub_self]

theorem fredholmChain_source_ex14_4 (K:Op) (hK:IsCompactOperator K) :
    ∃ n,∀ m≥n,fredholmChainN K m=fredholmChainN K n ∧
      fredholmChainY K m=fredholmChainY K n ∧
      IsCompl (fredholmChainN K m) (fredholmChainY K m) := by
  obtain ⟨a,ha⟩:=fredholmChainN_stabilizes K hK
  obtain ⟨b,hb⟩:=fredholmChainY_stabilizes K hK
  let n:=max a b
  refine ⟨n,fun m hm=>?_⟩
  have han : a≤n := le_max_left _ _
  have hbn : b≤n := le_max_right _ _
  have hN : fredholmChainN K m=fredholmChainN K n :=
    (ha m (han.trans hm)).trans (ha n han).symm
  have hY : fredholmChainY K m=fredholmChainY K n :=
    (hb m (hbn.trans hm)).trans (hb n hbn).symm
  refine ⟨hN,hY,fredholmChain_split K m ?_ ?_⟩
  · exact (ha (m+m) (by omega)).trans (ha m (han.trans hm)).symm
  · exact (hb (m+m) (by omega)).trans (hb m (hbn.trans hm)).symm
end MathLibrary.FunctionalAnalysis
