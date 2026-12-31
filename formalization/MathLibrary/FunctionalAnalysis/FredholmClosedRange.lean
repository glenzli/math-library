-- Proposition 14.2, all four assertions for real/complex Banach spaces.
import MathLibrary.FunctionalAnalysis.RieszSeparation
import MathLibrary.FunctionalAnalysis.CompactOperatorSequences
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Banach

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
local notation "Op" => X →L[𝕜] X

def fredholmDefect (K:Op) : Op := 1-K

theorem fredholmDefect_apply (K:Op) (x:X) : fredholmDefect K x=x-K x := by
  rfl

theorem fredholmDefect_decompose (K:Op) (x:X) : x=fredholmDefect K x+K x := by
  rw [fredholmDefect_apply]
  abel

theorem fredholmDefect_ker_closed (K:Op) :
    IsClosed (LinearMap.ker (fredholmDefect K).toLinearMap : Set X) :=
  (fredholmDefect K).isClosed_ker

theorem fredholmDefect_ker_fixed (K:Op)
    (x:LinearMap.ker (fredholmDefect K).toLinearMap) : K (x:X)=x := by
  have hx : fredholmDefect K (x:X)=0 := x.property
  rw [fredholmDefect_apply,sub_eq_zero] at hx
  exact hx.symm

/-- Bounded input sequences mapped by compact K cannot remain uniformly separated. -/
theorem fredholmCompact_no_separated (K:Op) (hK:IsCompactOperator K)
    (x:ℕ→X) (hbounded:Bornology.IsBounded (range x))
    (δ:ℝ) (hδ:0<δ)
    (hsep:∀ n m, n≠m→δ<‖K (x n)-K (x m)‖) : False := by
  obtain ⟨y,φ,hφ,hy⟩ := (compactOperator_iff_boundedSequence K).mp hK x hbounded
  have hc := hy.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨N,hN⟩ := hc δ hδ
  have ht : ‖K (x (φ (N+1)))-K (x (φ N))‖<δ := by
    simpa only [dist_eq_norm] using hN (N+1) (by omega)
  exact (not_lt_of_ge ht.le) (hsep _ _ (hφ.injective.ne (by omega)))

theorem fredholmDefect_ker_finite (K:Op) (hK:IsCompactOperator K) :
    FiniteDimensional 𝕜 (LinearMap.ker (fredholmDefect K).toLinearMap) := by
  by_contra hinf
  obtain ⟨v,hv,hsep⟩:=riesz_infinite_unit_separated hinf
  let x : ℕ→X := fun n => v n
  apply fredholmCompact_no_separated K hK x
    ((compactOperator_sequence_bounded_iff x).mpr ⟨1,fun n => (hv n).le⟩) (1/2) (by norm_num)
  intro n m hnm
  change (1/2:ℝ)<‖K (v n:X)-K (v m:X)‖
  rw [fredholmDefect_ker_fixed,fredholmDefect_ker_fixed]
  exact hsep n m hnm

theorem fredholmDefect_same_coset (K:Op) (x y:X)
    (h:(Submodule.Quotient.mk x : X ⧸ LinearMap.ker (fredholmDefect K).toLinearMap)=Submodule.Quotient.mk y) :
    fredholmDefect K x=fredholmDefect K y := by
  have he := (Submodule.Quotient.eq _).mp h
  change fredholmDefect K (x-y)=0 at he
  rwa [map_sub,sub_eq_zero] at he

/-- Estimate in the actual quotient norm. The proof rescales and chooses actual lifts,
then extracts a compact subsequence. -/
theorem fredholmDefect_quotient_estimate (K:Op) (hK:IsCompactOperator K) :
    ∃ C:ℝ,0<C ∧ ∀ x:X,
      ‖(Submodule.Quotient.mk x:X ⧸ LinearMap.ker (fredholmDefect K).toLinearMap)‖
          ≤ C*‖fredholmDefect K x‖ := by
  let T := fredholmDefect K
  let N := LinearMap.ker T.toLinearMap
  letI : IsClosed (N:Set X) := fredholmDefect_ker_closed K
  let Q : X →ₗ[𝕜] X ⧸ N := N.mkQ
  change ∃ C:ℝ,0<C ∧ ∀ x:X,‖Q x‖≤C*‖T x‖
  by_contra! h
  have hh (n:ℕ) : ∃ x:X, (n+1:ℝ)*‖T x‖<‖Q x‖ :=
    h (n+1) (by positivity)
  choose x hx using hh
  have hunit (n:ℕ) : ∃ u:X, ‖u‖<2 ∧ ‖Q u‖=1 ∧
      ‖T u‖ < 1/((n:ℝ)+1) := by
    have hn : 0<‖Q (x n)‖ := (mul_nonneg (by positivity) (norm_nonneg _)).trans_lt (hx n)
    let r : 𝕜 := ((‖Q (x n)‖⁻¹ : ℝ):𝕜)
    let y := r • x n
    have hr : ‖r‖=‖Q (x n)‖⁻¹ := by
      dsimp [r]; rw [RCLike.norm_ofReal,abs_of_nonneg (by positivity)]
    have hy : ‖Q y‖=1 := by
      dsimp [y]; rw [map_smul,norm_smul,hr,inv_mul_cancel₀ hn.ne']
    obtain ⟨u,hu,hu'⟩ := Submodule.Quotient.norm_mk_lt (Q y) (show (0:ℝ)<1 by norm_num)
    have hQu : Q u=Q y := hu
    have hTu : T u=T y := fredholmDefect_same_coset K u y hu
    rw [hy] at hu'
    refine ⟨u,by linarith,by rw [hQu,hy],?_⟩
    rw [hTu]
    dsimp [y]
    rw [map_smul,norm_smul,hr]
    rw [←div_eq_inv_mul]
    apply (div_lt_div_iff₀ hn (by positivity : 0<(n:ℝ)+1)).mpr
    simpa [mul_comm] using hx n
  choose u hu hQu hTu using hunit
  have hb := (compactOperator_sequence_bounded_iff u).mpr ⟨2,fun n => (hu n).le⟩
  have ht : Tendsto (fun n => T (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hTu n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z,φ,hφ,hKlim⟩ := (compactOperator_iff_boundedSequence K).mp hK u hb
  have hTl:=ht.comp hφ.tendsto_atTop
  have hU : Tendsto (u ∘ φ) atTop (𝓝 z) := by
    convert hTl.add hKlim using 1
    · funext n; exact fredholmDefect_decompose K (u (φ n))
    · simp
  have hz : T z=0 := tendsto_nhds_unique
    (T.continuous.continuousAt.tendsto.comp hU) hTl
  have hQz : Q z=0 := (Submodule.Quotient.mk_eq_zero N).mpr hz
  have hQc : Continuous Q := continuous_quot_mk
  have hL : Tendsto (fun n => ‖Q (u (φ n))‖) atTop (𝓝 0) := by
    simpa [hQz] using (hQc.continuousAt.tendsto.comp hU).norm
  have hconst : Tendsto (fun n:ℕ => ‖Q (u (φ n))‖) atTop (𝓝 (1:ℝ)) := by
    simpa only [hQu] using tendsto_const_nhds
  have he : (0:ℝ)=1 := tendsto_nhds_unique hL hconst
  norm_num at he

theorem fredholmDefect_distance_estimate (K:Op) (hK:IsCompactOperator K) :
    ∃ C:ℝ,0<C ∧ ∀ x:X,
      Metric.infDist x (LinearMap.ker (fredholmDefect K).toLinearMap : Set X)
        ≤ C*‖fredholmDefect K x‖ := by
  obtain ⟨C,hC,h⟩ := fredholmDefect_quotient_estimate K hK
  refine ⟨C,hC,fun x => ?_⟩
  have he : ‖(Submodule.Quotient.mk x:X ⧸ LinearMap.ker (fredholmDefect K).toLinearMap)‖ =
      Metric.infDist x (LinearMap.ker (fredholmDefect K).toLinearMap : Set X) :=
    QuotientAddGroup.norm_mk x
  rw [←he]
  exact h x

theorem fredholmDefect_range_closed (K:Op) (hK:IsCompactOperator K) :
    IsClosed (LinearMap.range (fredholmDefect K).toLinearMap : Set X) := by
  let T := fredholmDefect K
  let N := LinearMap.ker T.toLinearMap
  letI : IsClosed (N:Set X) := fredholmDefect_ker_closed K
  let Q : X →ₗ[𝕜] X ⧸ N := N.mkQ
  apply IsSeqClosed.isClosed
  intro y z hy hlim
  have hpre (n:ℕ) : ∃ x:X, T x=y n := hy n
  choose x hx using hpre
  obtain ⟨C,hC,hEst⟩ := fredholmDefect_quotient_estimate K hK
  have hh (n:ℕ) : ∃ u:X, T u=y n ∧ ‖u‖<C*‖y n‖+1 := by
    obtain ⟨u,hu,hu'⟩ := Submodule.Quotient.norm_mk_lt (Q (x n)) (show (0:ℝ)<1 by norm_num)
    have hT := fredholmDefect_same_coset K u (x n) hu
    refine ⟨u,hT.trans (hx n),?_⟩
    have hh : ‖Q (x n)‖ ≤ C*‖y n‖ := by simpa [Q,N,T,hx n] using hEst (x n)
    linarith
  choose u hu hnorm using hh
  have hbounded : Bornology.IsBounded (range y) := Metric.isBounded_range_of_tendsto y hlim
  obtain ⟨R,hR⟩ := (compactOperator_sequence_bounded_iff y).mp hbounded
  have hb : Bornology.IsBounded (range u) :=
    (compactOperator_sequence_bounded_iff u).mpr ⟨C*R+1,fun n => by
      linarith [hnorm n,mul_le_mul_of_nonneg_left (hR n) hC.le]⟩
  obtain ⟨w,φ,hφ,hklim⟩ := (compactOperator_iff_boundedSequence K).mp hK u hb
  have ht : Tendsto (fun n=>T (u (φ n))) atTop (𝓝 z) := by
    simpa only [hu] using hlim.comp hφ.tendsto_atTop
  have hU : Tendsto (u ∘ φ) atTop (𝓝 (z+w)) := by
    convert ht.add hklim using 1
    funext n
    exact fredholmDefect_decompose K (u (φ n))
  refine ⟨z+w,?_⟩
  exact tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hU) ht

theorem fredholmDefect_range_quotient_finite (K:Op) (hK:IsCompactOperator K) :
    FiniteDimensional 𝕜 (X ⧸ LinearMap.range (fredholmDefect K).toLinearMap) := by
  let T := fredholmDefect K
  let Y := LinearMap.range T.toLinearMap
  letI : IsClosed (Y:Set X) := fredholmDefect_range_closed K hK
  let Q : X →ₗ[𝕜] X ⧸ Y := Y.mkQ
  change FiniteDimensional 𝕜 (X ⧸ Y)
  by_contra hinf
  obtain ⟨v,hv,hsep⟩:=riesz_infinite_unit_separated hinf
  have hrep (n:ℕ) : ∃ x:X,Q x=v n ∧ ‖x‖<2 := by
    obtain ⟨u,hu,hn⟩ := Submodule.Quotient.norm_mk_lt (v n) (show (0:ℝ)<1 by norm_num)
    rw [hv n] at hn
    exact ⟨u,hu,by linarith⟩
  choose x hx hnorm using hrep
  have hQK (n:ℕ) : Q (K (x n))=v n := by
    have hQT : Q (T (x n))=0 :=
      (Submodule.Quotient.mk_eq_zero Y).mpr (show T (x n)∈Y from ⟨x n,rfl⟩)
    have he := congrArg Q (fredholmDefect_decompose K (x n))
    rw [map_add,hQT,zero_add,hx] at he
    exact he.symm
  have hb := (compactOperator_sequence_bounded_iff x).mpr ⟨2,fun n=>(hnorm n).le⟩
  apply fredholmCompact_no_separated K hK x hb (1/2) (by norm_num)
  intro n m hnm
  have h := Submodule.Quotient.norm_mk_le Y (K (x n)-K (x m))
  change ‖Q (K (x n)-K (x m))‖≤_ at h
  rw [map_sub,hQK,hQK] at h
  exact (hsep n m hnm).trans_le h

theorem fredholmDefect_source_14_2 (K:Op) (hK:IsCompactOperator K) :
    FiniteDimensional 𝕜 (LinearMap.ker (fredholmDefect K).toLinearMap) ∧
    (∃ C:ℝ,0<C ∧ ∀ x:X,
       Metric.infDist x (LinearMap.ker (fredholmDefect K).toLinearMap : Set X)
         ≤ C*‖fredholmDefect K x‖) ∧
    IsClosed (LinearMap.range (fredholmDefect K).toLinearMap : Set X) ∧
    FiniteDimensional 𝕜 (X ⧸ LinearMap.range (fredholmDefect K).toLinearMap) :=
  ⟨fredholmDefect_ker_finite K hK,fredholmDefect_distance_estimate K hK,
    fredholmDefect_range_closed K hK,fredholmDefect_range_quotient_finite K hK⟩
end MathLibrary.FunctionalAnalysis
