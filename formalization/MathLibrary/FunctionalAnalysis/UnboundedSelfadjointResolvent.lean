-- Candidate Theorem 17.2; actual partially defined operators and bounded inverse in H.
import MathLibrary.FunctionalAnalysis.UnboundedAdjointOrthogonalRange
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Symmetry in the original (possibly proper) domain gives real diagonal inner products. -/
theorem partialShift_norm_sq (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H))
    (hs : A ≤ A.adjoint) (z : ℂ) (x : A.domain) :
    ‖partialShift A z x‖ ^ 2 =
      ‖partialShift A (z.re : ℂ) x‖ ^ 2 + |z.im| ^ 2 * ‖(x : H)‖ ^ 2 := by
  let u : A.adjoint.domain := Submodule.inclusion hs.1 x
  have hf := LinearPMap.adjoint_isFormalAdjoint hd u x
  have hAu : A.adjoint u = A x := (LinearPMap.apply_comp_inclusion hs x).symm
  change ⟪A.adjoint u, (x : H)⟫ = ⟪(x : H), A x⟫ at hf
  rw [hAu] at hf
  have him : (⟪A x, (x : H)⟫).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    exact (inner_conj_symm (x : H) (A x)).trans hf.symm
  let v := A x - (z.re : ℂ) • (x : H)
  have hv : (⟪v, (x : H)⟫).im = 0 := by
    have hscalar := inner_smul_left (𝕜:=ℂ) (x:H) (x:H) (z.re:ℂ)
    change (⟪A x - (z.re:ℂ) • (x:H), (x:H)⟫).im=0
    rw [inner_sub_left,hscalar]
    have hr : (starRingEnd ℂ (z.re:ℂ)).im=0 := by simp
    have hi : (⟪(x:H),(x:H)⟫).im=0 := inner_self_im (𝕜:=ℂ) (x:H)
    rw [Complex.sub_im,him,Complex.mul_im,hr,hi]
    ring
  have hdecomp : partialShift A z x = v - ((z.im : ℂ) * Complex.I) • (x : H) := by
    calc
      partialShift A z x = A x - ((z.re : ℂ) + (z.im : ℂ)*Complex.I) • (x:H) := by
        rw [Complex.re_add_im,partialShift_apply]
      _ = _ := by rw [add_smul]; dsimp [v]; abel
  rw [hdecomp, @norm_sub_sq ℂ]
  have hcross : (⟪v, ((z.im : ℂ) * Complex.I) • (x : H)⟫).re = 0 := by
    rw [inner_smul_right]
    simp [Complex.mul_re, Complex.mul_im, hv]
  change RCLike.re (⟪v, ((z.im : ℂ) * Complex.I) • (x : H)⟫) = 0 at hcross
  rw [hcross, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  change ‖v‖ ^ 2 - 2 * 0 + (|z.im| * ‖(x : H)‖) ^ 2 = ‖v‖ ^ 2 + |z.im| ^ 2 * ‖(x : H)‖ ^ 2
  ring

theorem partialShift_lower_bound (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H))
    (hs : A ≤ A.adjoint) (z : ℂ) (x : A.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖partialShift A z x‖ := by
  have he := partialShift_norm_sq A hd hs z x
  have hn : 0 ≤ |z.im| * ‖(x : H)‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  apply (sq_le_sq₀ hn (norm_nonneg _)).mp
  rw [he]
  rw [mul_pow]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem partialShift_injective (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H))
    (hs : A ≤ A.adjoint) (z : ℂ) (hz : z.im ≠ 0) : Function.Injective (partialShift A z) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have he := partialShift_lower_bound A hd hs z x
  rw [hx, norm_zero] at he
  have hp : 0 < |z.im| := abs_pos.mpr hz
  have hn : ‖(x : H)‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! h
    exact (not_lt_of_ge he) (mul_pos hp h)
  exact Subtype.ext (norm_eq_zero.mp hn)

/-- Closed graph and genuine lower bound force the actual shifted range closed. -/
theorem partialShift_closed_range (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H))
    (hs : A ≤ A.adjoint) (hc : A.IsClosed) (z : ℂ) (hz : z.im ≠ 0) :
    IsClosed (LinearMap.range (partialShift A z) : Set H) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u y hu huy
  choose x hx using hu
  have hxC : CauchySeq (fun n => (x n : H)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp : 0 < |z.im| := abs_pos.mpr hz
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp huy.cauchySeq (|z.im| * ε) (mul_pos hp hε)
    refine ⟨N,fun m hm n hn => ?_⟩
    have hbound := partialShift_lower_bound A hd hs z (x m - x n)
    rw [map_sub,hx m,hx n] at hbound
    change |z.im| * ‖(x m : H) - (x n : H)‖ ≤ ‖u m - u n‖ at hbound
    rw [dist_eq_norm]
    have hh := hN m hm n hn
    rw [dist_eq_norm] at hh
    exact lt_of_mul_lt_mul_left (hbound.trans_lt hh) hp.le
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hxC
  have hAx : (fun n=>A (x n)) = fun n=>u n+z • (x n : H) := by
    funext n
    have h := hx n
    rw [partialShift_apply, sub_eq_iff_eq_add] at h
    exact h
  have hAz : Tendsto (fun n=>A (x n)) atTop (𝓝 (y+z • a)) := by
    rw [hAx]
    exact huy.add (ha.const_smul z)
  have hc' : IsClosed (A.graph : Set (H × H)) := hc
  have hgraph : (a,y+z • a) ∈ A.graph :=
    hc'.mem_of_tendsto (ha.prodMk_nhds hAz) (Eventually.of_forall (fun n=>A.mem_graph (x n)))
  obtain ⟨b,hb,hAb⟩ := (A.mem_graph_iff.mp hgraph)
  refine ⟨b,?_⟩
  rw [partialShift_apply,hAb,hb,add_sub_cancel_right]

/-- The two nonreal range tests really characterize selfadjointness. -/
theorem partialSelfadjoint_surjective (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : Function.Surjective (partialShift A z) := by
  have hd := hA.dense_domain
  have he : A.adjoint=A := LinearPMap.isSelfAdjoint_def.mp hA
  have hs : A≤A.adjoint := by rw [he]
  have hc := partialShift_closed_range A hd hs hA.isClosed z hz
  let K := LinearMap.range (partialShift A z)
  letI : CompleteSpace K := hc.completeSpace_coe
  have hK : K.orthogonal=⊥ := by
    change (LinearMap.range (partialShift A z)).orthogonal=⊥
    rw [unboundedAdjoint_shift_orthogonal_range A hd z,he]
    have hz' : (star z).im ≠ 0 := by simpa [Complex.star_def] using hz
    rw [LinearMap.ker_eq_bot.mpr (partialShift_injective A hd hs (star z) hz'), Submodule.map_bot]
  exact LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp hK)

theorem partialSelfadjoint_of_two_ranges (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H))
    (hs : A≤A.adjoint) (hm : Function.Surjective (partialShift A Complex.I))
    (hp : Function.Surjective (partialShift A (-Complex.I))) : IsSelfAdjoint A := by
  have hker : (LinearMap.ker (partialShift A.adjoint Complex.I)).map A.adjoint.domain.subtype=⊥ := by
    have h := unboundedAdjoint_shift_orthogonal_range A hd (-Complex.I)
    rw [LinearMap.range_eq_top.mpr hp, Submodule.top_orthogonal_eq_bot] at h
    simpa [Complex.star_def] using h.symm
  apply LinearPMap.isSelfAdjoint_def.mpr
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hs
  apply le_antisymm hs.1
  intro y hy
  let v : A.adjoint.domain := ⟨y,hy⟩
  obtain ⟨x,hx⟩ := hm (partialShift A.adjoint Complex.I v)
  let u : A.adjoint.domain := Submodule.inclusion hs.1 x
  have hu : partialShift A.adjoint Complex.I u=partialShift A Complex.I x := by
    simp only [partialShift_apply]
    rw [← LinearPMap.apply_comp_inclusion hs x]
    rfl
  have hw : v-u ∈ LinearMap.ker (partialShift A.adjoint Complex.I) := by
    rw [LinearMap.mem_ker,map_sub,hu,hx,sub_self]
  have hw' : (↑(v-u) : H) ∈ (LinearMap.ker (partialShift A.adjoint Complex.I)).map A.adjoint.domain.subtype :=
    ⟨v-u,hw,rfl⟩
  rw [hker,Submodule.mem_bot] at hw'
  change y-(x:H)=0 at hw'
  rw [sub_eq_zero.mp hw']
  exact x.property

/-- Genuine bounded inverse as H→H, with image in the actual domain and both inverse identities. -/
theorem partialSelfadjoint_resolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : ∃ R : H →L[ℂ] H,
      (∀ y, ∃ x : A.domain, (x : H)=R y ∧ partialShift A z x=y) ∧
      (∀ x : A.domain, R (partialShift A z x)=(x : H)) ∧ ‖R‖≤1/|z.im| := by
  have hd := hA.dense_domain
  have hs : A≤A.adjoint := by rw [LinearPMap.isSelfAdjoint_def.mp hA]
  let E := LinearEquiv.ofBijective (partialShift A z)
    ⟨partialShift_injective A hd hs z hz,partialSelfadjoint_surjective A hA z hz⟩
  let L : H →ₗ[ℂ] H := A.domain.subtype.comp E.symm.toLinearMap
  have hL (y:H) : ‖L y‖≤(1/|z.im|)*‖y‖ := by
    have h := partialShift_lower_bound A hd hs z (E.symm y)
    change |z.im| * ‖L y‖≤‖E (E.symm y)‖ at h
    rw [E.apply_symm_apply] at h
    have hp := abs_pos.mpr hz
    rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ hp]
    linarith
  let R := L.mkContinuous (1/|z.im|) hL
  refine ⟨R,?_,?_,L.mkContinuous_norm_le (by positivity) hL⟩
  · intro y
    exact ⟨E.symm y,rfl,E.apply_symm_apply y⟩
  · intro x
    change (↑(E.symm (E x)):H)=(x:H)
    rw [E.symm_apply_apply]

theorem partialSelfadjoint_source_17_2 (A : H →ₗ.[ℂ] H)
    (hd : Dense (A.domain : Set H)) (hs : A≤A.adjoint) :
    (IsSelfAdjoint A ↔ Function.Surjective (partialShift A Complex.I) ∧
      Function.Surjective (partialShift A (-Complex.I))) ∧
    (IsSelfAdjoint A → ∀ z : ℂ, z.im≠0 → ∃ R : H →L[ℂ] H,
      (∀ y, ∃ x : A.domain, (x : H)=R y ∧ partialShift A z x=y) ∧
      (∀ x : A.domain, R (partialShift A z x)=(x : H)) ∧ ‖R‖≤1/|z.im|) := by
  constructor
  · constructor
    · intro h
      exact ⟨partialSelfadjoint_surjective A h Complex.I (by simp),
        partialSelfadjoint_surjective A h (-Complex.I) (by simp)⟩
    · rintro ⟨hm,hp⟩
      exact partialSelfadjoint_of_two_ranges A hd hs hm hp
  · intro h z hz
    exact partialSelfadjoint_resolvent A h z hz
end MathLibrary.FunctionalAnalysis
