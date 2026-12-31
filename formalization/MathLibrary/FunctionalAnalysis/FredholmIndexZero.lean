-- Theorem 14.4: actual index zero, Banach adjoint kernel and compatibility.
import MathLibrary.FunctionalAnalysis.FredholmBijection
import MathLibrary.FunctionalAnalysis.BidualNaturality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
noncomputable section
open Set Module Function
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 X:Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
local notation "Op" => X →L[𝕜] X
local notation "D" => StrongDual 𝕜 X

/-- Index zero from the finite-dimensional stable kernel, not assuming it.
The two stable summands of Ex14.4 permit an exact finite-dimensional rank-nullity
calculation; the complement need not be orthogonal. -/
theorem fredholmDefect_index_zero (K:Op) (hK:IsCompactOperator K) :
    finrank 𝕜 (LinearMap.ker (fredholmDefect K).toLinearMap)=
      finrank 𝕜 (X ⧸ LinearMap.range (fredholmDefect K).toLinearMap) := by
  let T := fredholmDefect K
  let N := LinearMap.ker T.toLinearMap
  let Y := LinearMap.range T.toLinearMap
  obtain ⟨n,hn⟩:=fredholmChain_source_ex14_4 K hK
  let m := n+1
  let S := fredholmChainN K m
  let H := fredholmChainY K m
  have hsplit : IsCompl S H := (hn m (by dsimp [m]; omega)).2.2
  have hN : N≤S := by
    have h := fredholmChainN_mono K (show 1≤m by dsimp [m]; omega)
    simpa only [fredholmChainN,pow_one] using h
  have hY : H≤Y := by
    have h := fredholmChainY_anti K (show 1≤m by dsimp [m]; omega)
    simpa only [fredholmChainY,pow_one] using h
  have hSfinite : FiniteDimensional 𝕜 S := by
    have h := fredholmDefect_ker_finite (1-T^m) (fredholmChain_power_compact K hK m)
    have he : fredholmDefect (1-T^m)=T^m := by unfold fredholmDefect; abel
    rw [he] at h
    exact h
  letI : FiniteDimensional 𝕜 S := hSfinite
  have hTs : ∀ x∈S,T x∈S := fun x hx =>
    (fredholmChainN_T K m x).mp ((fredholmChainN_mono K (by omega)) hx)
  have hTh : ∀ x∈H,T x∈H := fun x hx =>
    (fredholmChainY_anti K (by omega)) (fredholmChainY_T K m x hx)
  let A : S→ₗ[𝕜] S := T.toLinearMap.restrict hTs
  let B : S→ₗ[𝕜] X ⧸ Y := Y.mkQ.comp S.subtype
  have hBsurj : Surjective B := by
    intro q
    obtain ⟨x,rfl⟩ := Y.mkQ_surjective q
    have hx : x∈S⊔H := by rw [hsplit.sup_eq_top]; trivial
    obtain ⟨s,hs,t,ht,hst⟩:=Submodule.mem_sup.mp hx
    refine ⟨⟨s,hs⟩,?_⟩
    change Y.mkQ s = Y.mkQ x
    rw [←hst,map_add]
    have hq : Y.mkQ t=0 := (Submodule.Quotient.mk_eq_zero Y).mpr (hY ht)
    rw [hq,add_zero]
  have hkerA : LinearMap.ker A = N.comap S.subtype := by
    ext x
    change A x=0 ↔ T (x:X)=0
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      apply Subtype.ext
      exact h
  have hkerB : LinearMap.ker B=LinearMap.range A := by
    ext x
    constructor
    · intro hx
      have hq : Y.mkQ (x:X)=0 := hx
      obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero Y).mp hq
      have hy' : y∈S⊔H := by rw [hsplit.sup_eq_top];trivial
      obtain ⟨s,hs,t,ht,hst⟩:=Submodule.mem_sup.mp hy'
      have he : T s+T t=(x:X) := by
        rw [←map_add,hst]
        exact hy
      have hTt : T t∈S := by
        have hdiff:=Submodule.sub_mem S x.property (hTs s hs)
        have h : (x:X)-T s=T t := by rw [←he]; abel
        rwa [h] at hdiff
      have ht0 : T t=0 := Submodule.disjoint_def.mp hsplit.disjoint _ hTt (hTh t ht)
      refine ⟨⟨s,hs⟩,?_⟩
      apply Subtype.ext
      rw [ht0,add_zero] at he
      exact he
    · rintro ⟨s,rfl⟩
      change Y.mkQ (T (s:X))=0
      exact (Submodule.Quotient.mk_eq_zero Y).mpr ⟨s,rfl⟩
  have hA := LinearMap.finrank_range_add_finrank_ker A
  have hB := LinearMap.finrank_range_add_finrank_ker B
  rw [hkerB,LinearMap.range_eq_top.mpr hBsurj,finrank_top] at hB
  have hAker : finrank 𝕜 (LinearMap.ker A)=finrank 𝕜 N := by
    rw [hkerA]
    exact (Submodule.comapSubtypeEquivOfLe hN).finrank_eq
  change finrank 𝕜 N = finrank 𝕜 (X ⧸ Y)
  omega

/-- Actual continuous quotient map, with the exact standard quotient norm bound. -/
def fredholmQuotientCLM (Y:Submodule 𝕜 X) [IsClosed (Y:Set X)] :
    X→L[𝕜] X ⧸ Y :=
  Y.mkQ.mkContinuous 1 (fun x=>by simpa only [one_mul] using Submodule.Quotient.norm_mk_le Y x)

theorem fredholmDualAnn_iff (T:Op) (g:D) :
    g∈LinearMap.ker (dualPullback T).toLinearMap ↔
    ∀ y∈LinearMap.range T.toLinearMap,g y=0 := by
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩:=hy
    have h0 : dualPullback T g=0 := h
    exact congrArg (fun l:D=>l x) h0
  · intro h
    change dualPullback T g=0
    ext x
    exact h (T x) ⟨x,rfl⟩

/-- Each algebraic functional on the finite-dimensional true quotient is
continuous, and pullback through Q gives the actual Banach adjoint kernel. -/
def fredholmDualFactor (T:Op) [IsClosed (LinearMap.range T.toLinearMap:Set X)]
    [FiniteDimensional 𝕜 (X ⧸ LinearMap.range T.toLinearMap)] :
    Dual 𝕜 (X ⧸ LinearMap.range T.toLinearMap) →ₗ[𝕜]
      LinearMap.ker (dualPullback T).toLinearMap := by
  let Y := LinearMap.range T.toLinearMap
  let Q := fredholmQuotientCLM Y
  let F : Dual 𝕜 (X ⧸ Y)→ₗ[𝕜] D :=
    { toFun := fun eta => (LinearMap.toContinuousLinearMap eta).comp Q
      map_add' := by intro a b; ext x; rfl
      map_smul' := by intro a b; ext x; rfl }
  refine F.codRestrict _ fun eta=>?_
  apply (fredholmDualAnn_iff T _).mpr
  intro y hy
  change eta (Y.mkQ y)=0
  have hq : Y.mkQ y=0 := (Submodule.Quotient.mk_eq_zero Y).mpr hy
  rw [hq,map_zero]

theorem fredholmDualFactor_apply (T:Op) [IsClosed (LinearMap.range T.toLinearMap:Set X)]
    [FiniteDimensional 𝕜 (X ⧸ LinearMap.range T.toLinearMap)]
    (eta:Dual 𝕜 (X ⧸ LinearMap.range T.toLinearMap)) (x:X) :
    (fredholmDualFactor T eta:D) x=eta ((LinearMap.range T.toLinearMap).mkQ x) := by
  simp [fredholmDualFactor,fredholmQuotientCLM,LinearMap.coe_toContinuousLinearMap']

theorem fredholmDualFactor_bijective (T:Op) [IsClosed (LinearMap.range T.toLinearMap:Set X)]
    [FiniteDimensional 𝕜 (X ⧸ LinearMap.range T.toLinearMap)] :
    Bijective (fredholmDualFactor T) := by
  let Y:=LinearMap.range T.toLinearMap
  constructor
  · intro eta theta h
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩:=Y.mkQ_surjective q
    simpa only [fredholmDualFactor_apply] using congrArg (fun g:LinearMap.ker (dualPullback T).toLinearMap=>(g:D) x) h
  · intro g
    have hann := (fredholmDualAnn_iff T (g:D)).mp g.property
    let eta : Dual 𝕜 (X ⧸ Y) := Y.liftQ (g:D).toLinearMap fun y hy=>hann y hy
    refine ⟨eta,?_⟩
    apply Subtype.ext
    ext x
    rw [fredholmDualFactor_apply]
    rfl

theorem fredholmDefect_dual_dimension (K:Op) (hK:IsCompactOperator K) :
    FiniteDimensional 𝕜 (LinearMap.ker (dualPullback (fredholmDefect K)).toLinearMap) ∧
    finrank 𝕜 (LinearMap.ker (dualPullback (fredholmDefect K)).toLinearMap)=
      finrank 𝕜 (X ⧸ LinearMap.range (fredholmDefect K).toLinearMap) := by
  let T:=fredholmDefect K
  letI : IsClosed (LinearMap.range T.toLinearMap:Set X) := fredholmDefect_range_closed K hK
  letI : FiniteDimensional 𝕜 (X ⧸ LinearMap.range T.toLinearMap) :=
    fredholmDefect_range_quotient_finite K hK
  let e := LinearEquiv.ofBijective (fredholmDualFactor T) (fredholmDualFactor_bijective T)
  refine ⟨LinearEquiv.finiteDimensional e,?_⟩
  rw [←e.finrank_eq,Subspace.dual_finrank_eq]

theorem fredholmDefect_compatibility (K:Op) (hK:IsCompactOperator K) (y:X) :
    (∃ x:X,fredholmDefect K x=y) ↔
    ∀ g:LinearMap.ker (dualPullback (fredholmDefect K)).toLinearMap,(g:D) y=0 := by
  let T:=fredholmDefect K
  let Y:=LinearMap.range T.toLinearMap
  letI : IsClosed (Y:Set X) := fredholmDefect_range_closed K hK
  letI : FiniteDimensional 𝕜 (X ⧸ Y) := fredholmDefect_range_quotient_finite K hK
  constructor
  · rintro ⟨x,rfl⟩ g
    exact (fredholmDualAnn_iff T (g:D)).mp g.property _ ⟨x,rfl⟩
  · intro h
    by_contra hn
    have hq : Y.mkQ y≠0 := by
      intro hz
      exact hn ((Submodule.Quotient.mk_eq_zero Y).mp hz)
    obtain ⟨eta,hne⟩ := Projective.exists_dual_ne_zero 𝕜 hq
    exact hne (by simpa only [fredholmDualFactor_apply] using h (fredholmDualFactor T eta))

theorem fredholmDefect_all_solutions (K:Op) (x₀ y:X) (h₀:fredholmDefect K x₀=y) :
    ∀ x:X,fredholmDefect K x=y ↔
      ∃ n:LinearMap.ker (fredholmDefect K).toLinearMap,x=x₀+(n:X) := by
  intro x
  constructor
  · intro h
    have hn : x-x₀∈LinearMap.ker (fredholmDefect K).toLinearMap := by
      change fredholmDefect K (x-x₀)=0
      rw [map_sub,h,h₀,sub_self]
    refine ⟨⟨x-x₀,hn⟩,?_⟩
    change x=x₀+(x-x₀)
    abel
  · rintro ⟨n,rfl⟩
    have hz : fredholmDefect K (n:X)=0 := n.property
    rw [map_add,h₀,hz,add_zero]

theorem fredholmDefect_source_14_4 [CompleteSpace X] (K:Op) (hK:IsCompactOperator K) :
    FiniteDimensional 𝕜 (LinearMap.ker (fredholmDefect K).toLinearMap) ∧
    FiniteDimensional 𝕜 (X ⧸ LinearMap.range (fredholmDefect K).toLinearMap) ∧
    FiniteDimensional 𝕜 (LinearMap.ker (dualPullback (fredholmDefect K)).toLinearMap) ∧
    finrank 𝕜 (LinearMap.ker (fredholmDefect K).toLinearMap)=finrank 𝕜 (X ⧸ LinearMap.range (fredholmDefect K).toLinearMap) ∧
    finrank 𝕜 (X ⧸ LinearMap.range (fredholmDefect K).toLinearMap)=finrank 𝕜 (LinearMap.ker (dualPullback (fredholmDefect K)).toLinearMap) ∧
    (∀ y:X,(∃ x:X,fredholmDefect K x=y) ↔
      ∀ g:LinearMap.ker (dualPullback (fredholmDefect K)).toLinearMap,(g:D) y=0) ∧
    ((LinearMap.ker (fredholmDefect K).toLinearMap=⊥) →
      (∀ y:X,∃! x:X,fredholmDefect K x=y) ∧
      ∃ S:Op,fredholmDefect K*S=1 ∧ S*fredholmDefect K=1) ∧
    ((LinearMap.ker (fredholmDefect K).toLinearMap≠⊥) → ∃ y:X, ¬∃ x:X,fredholmDefect K x=y) ∧
    (∀ x₀ y:X,fredholmDefect K x₀=y → ∀ x:X,fredholmDefect K x=y ↔
      ∃ n:LinearMap.ker (fredholmDefect K).toLinearMap,x=x₀+(n:X)) := by
  have hd:=fredholmDefect_dual_dimension K hK
  refine ⟨fredholmDefect_ker_finite K hK,fredholmDefect_range_quotient_finite K hK,
    hd.1,fredholmDefect_index_zero K hK,hd.2.symm,fredholmDefect_compatibility K hK,?_,?_,
    fredholmDefect_all_solutions K⟩
  · intro hN
    have hi : Injective (fredholmDefect K) := LinearMap.ker_eq_bot.mp hN
    have hU := fredholmDefect_injective_unit K hK hi
    have hb := ContinuousLinearMap.isUnit_iff_bijective.mp hU
    refine ⟨fun y=>?_,isUnit_iff_exists.mp hU⟩
    obtain ⟨x,hx⟩ := hb.2 y
    exact ⟨x,hx,fun z hz=>hi (hz.trans hx.symm)⟩
  · intro hN
    by_contra! hs
    have hi := fredholmDefect_surjective_injective K hK hs
    exact hN (LinearMap.ker_eq_bot.mpr hi)
end MathLibrary.FunctionalAnalysis
