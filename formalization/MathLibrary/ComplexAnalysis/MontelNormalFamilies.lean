import MathLibrary.ComplexAnalysis.LocallyUniformHolomorphicLimits
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Analysis.Normed.Group.Bounded

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function Topology
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-352c78b4311af896 -/
def IsLocallyUniformlyBoundedFamily (S : Set (ℂ → ℂ)) (U : Set ℂ) : Prop :=
  ∀ K : Set ℂ, K.Nonempty → K ⊆ U → IsCompact K →
    ∃ M : ℝ, ∀ g ∈ S, ∀ z ∈ K, ‖g z‖ ≤ M

/-- Math Workspace anchor: h-352c78b4311af896 -/
def IsFiniteNormalFamily (S : Set (ℂ → ℂ)) (U : Set ℂ) : Prop :=
  ∀ F : ℕ → ℂ → ℂ, (∀ n, F n ∈ S) →
    ∃ (f : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (F ∘ φ) f atTop U

/-- Math Workspace anchor: h-352c78b4311af896 -/
theorem locallyUniformlyBoundedFamily_iff_compact_sup {S : Set (ℂ→ℂ)} {U : Set ℂ}
    (hHol : ∀ g ∈ S, DifferentiableOn ℂ g U) :
    IsLocallyUniformlyBoundedFamily S U ↔
      ∀ K : Set ℂ, K.Nonempty → K ⊆ U → IsCompact K →
        ∃ M : ℝ, ∀ g ∈ S, sSup (Set.range (fun z : K => ‖g z‖)) ≤ M := by
  constructor
  · intro hb K hne hKU hK
    obtain ⟨M,hM⟩ := hb K hne hKU hK
    refine ⟨M,?_⟩
    intro g hg
    have hnon : (Set.range (fun z : K => ‖g z‖)).Nonempty := by
      obtain ⟨z,hz⟩ := hne
      exact ⟨‖g z‖,⟨⟨z,hz⟩,rfl⟩⟩
    apply csSup_le hnon
    rintro _ ⟨z,rfl⟩
    exact hM g hg z z.property
  · intro hb K hne hKU hK
    obtain ⟨M,hM⟩ := hb K hne hKU hK
    refine ⟨M,?_⟩
    intro g hg z hz
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ((hHol g hg).continuousOn.mono hKU)
    have hbd : BddAbove (Set.range (fun z : K => ‖g z‖)) := by
      refine ⟨C,?_⟩
      rintro _ ⟨w,rfl⟩
      exact hC w w.property
    exact (le_csSup hbd ⟨⟨z,hz⟩,rfl⟩).trans (hM g hg)

private theorem family_deriv_bound {S : Set (ℂ→ℂ)} {U : Set ℂ}
    (hU : IsOpen U) (hb : IsLocallyUniformlyBoundedFamily S U)
    (hHol : ∀ g ∈ S, DifferentiableOn ℂ g U) (a : ℂ) (ha : a ∈ U) :
    ∃ (r L : ℝ), 0 < r ∧ 0 ≤ L ∧ ball a r ⊆ U ∧
      ∀ g ∈ S, ∀ x ∈ ball a r, ‖g x-g a‖ ≤ L*‖x-a‖ := by
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU a ha
  let r := R/3
  have hr : 0<r := by dsimp [r]; positivity
  have hrU : closedBall a (2*r) ⊆ U := by
    apply (closedBall_subset_ball (show 2*r<R by dsimp [r]; linarith)).trans hRU
  obtain ⟨M,hM⟩ := hb (closedBall a (2*r)) ⟨a,mem_closedBall_self (by positivity)⟩ hrU
    (isCompact_closedBall _ _)
  let L := (max M 0)/r
  have hL : 0≤L := div_nonneg (le_max_right M 0) hr.le
  refine ⟨r,L,hr,hL,ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hrU),?_⟩
  intro g hg x hx
  have hdiff : ∀ w ∈ ball a r, DifferentiableAt ℂ g w := by
    intro w hw
    have hwU := hrU (closedBall_subset_closedBall (show r≤2*r by linarith) (ball_subset_closedBall hw))
    exact (hHol g hg).differentiableAt (hU.mem_nhds hwU)
  have hdb : ∀ w ∈ ball a r, ‖deriv g w‖ ≤ L := by
    intro w hw
    have hsub : closedBall w r ⊆ closedBall a (2*r) := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      have hw' := mem_ball.mp hw
      linarith [dist_triangle z w a]
    have hcl := (hHol g hg).diffContOnCl_ball (hsub.trans hrU)
    have hnorm : ∀ z ∈ sphere w r, ‖g z‖ ≤ max M 0 :=
      fun z hz => (hM g hg z (hsub (sphere_subset_closedBall hz))).trans (le_max_left _ _)
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hr hcl hnorm
  exact (convex_ball a r).norm_image_sub_le_of_norm_deriv_le hdiff hdb (mem_ball_self hr) hx

private theorem normal_of_bounded {S : Set (ℂ→ℂ)} {U : Set ℂ}
    (hU : IsOpen U) (hHol : ∀ g ∈ S, DifferentiableOn ℂ g U)
    (hB : IsLocallyUniformlyBoundedFamily S U) :
    IsFiniteNormalFamily S U := by
  classical
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let Fmap (g : ℂ→ℂ) (hg : g ∈ S) : C(U,ℂ) :=
    ⟨fun z => g z,(hHol g hg).continuousOn.restrict⟩
  intro F hF
  let G : ℕ → C(U,ℂ) := fun n => Fmap (F n) (hF n)
  let T : Set C(U,ℂ) := Set.range G
  have hEqui : Equicontinuous ((↑) : T→U→ℂ) := by
    intro a
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨r,L,hr,hL,_,hbound⟩ := family_deriv_bound hU hB hHol (a:ℂ) a.property
    let δ := min r (ε/(L+1))
    have hd : 0<δ := lt_min hr (by positivity)
    refine ⟨δ,hd,?_⟩
    intro x hx g
    obtain ⟨n,hn⟩ := g.property
    have hx' : dist (x:ℂ) (a:ℂ) < δ := hx
    have hxr : (x:ℂ) ∈ ball (a:ℂ) r := mem_ball.mpr (hx'.trans_le (min_le_left _ _))
    have hb := hbound (F n) (hF n) x hxr
    have hsmall : ‖(x:ℂ)-(a:ℂ)‖ < ε/(L+1) := by
      rw [← dist_eq_norm]
      exact hx'.trans_le (min_le_right _ _)
    have hprod := (lt_div_iff₀ (by positivity : 0<L+1)).mp hsmall
    have hfinal : ‖F n x-F n a‖ < ε := by nlinarith [norm_nonneg ((x:ℂ)-(a:ℂ))]
    change dist ((g:C(U,ℂ)) a) ((g:C(U,ℂ)) x) < ε
    rw [← hn,dist_comm,dist_eq_norm]
    exact hfinal
  have hcompact : IsCompact (closure T) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set U | IsCompact K}) (F := fun g : C(U,ℂ) => (g : U→ℂ))
    · exact fun K hK => hK
    · refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,?_⟩
      change IsClosed (Set.range (ContinuousMap.toUniformOnFunIsCompact : C(U,ℂ) → _))
      rw [ContinuousMap.range_toUniformOnFunIsCompact]
      exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith
    · exact fun K _ => hEqui.equicontinuousOn K
    · intro K hK x hx
      obtain ⟨M,hM⟩ := hB {(x:ℂ)} ⟨x,by simp⟩ (by simp [x.property]) isCompact_singleton
      refine ⟨closedBall 0 M,isCompact_closedBall _ _,?_⟩
      intro g hg
      obtain ⟨n,rfl⟩ := hg
      apply mem_closedBall_zero_iff.mpr
      exact hM (F n) (hF n) x (by simp)
  obtain ⟨g,hg,φ,hφ,hconv⟩ := hcompact.isSeqCompact (x := G) (fun n => subset_closure ⟨n,rfl⟩)
  let f : ℂ→ℂ := fun z => if hz : z∈U then g ⟨z,hz⟩ else 0
  refine ⟨f,φ,hφ,?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv
  have he : f ∘ ((↑) : U→ℂ) = (g : U→ℂ) := by
    funext z
    simp [f,z.property]
  rw [he]
  exact h

private theorem bounded_of_normal {S : Set (ℂ→ℂ)} {U : Set ℂ}
    (hU : IsOpen U) (hHol : ∀ g ∈ S, DifferentiableOn ℂ g U)
    (hN : IsFiniteNormalFamily S U) :
    IsLocallyUniformlyBoundedFamily S U := by
  classical
  intro K hne hKU hK
  by_contra h
  push Not at h
  have he : ∀ n : ℕ, ∃ g ∈ S, ∃ z ∈ K, (n:ℝ)<‖g z‖ := fun n => h n
  choose F hF z hz hb using he
  obtain ⟨f,φ,hφ,ht⟩ := hN F hF
  have hd : DifferentiableOn ℂ f U :=
    ht.differentiableOn (Filter.Eventually.of_forall fun n => hHol _ (hF (φ n))) hU
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hKU)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ht K hKU hK
  have he' := (Metric.tendstoUniformlyOn_iff.mp hu) 1 zero_lt_one
  obtain ⟨N,hN'⟩ := Filter.eventually_atTop.mp he'
  obtain ⟨m,hm⟩ := exists_nat_gt (M+1)
  let n := max N m
  have hn : N≤n := le_max_left _ _
  have hm' : (M+1)<(n:ℝ) := hm.trans_le (by exact_mod_cast le_max_right N m)
  have hφn : n≤φ n := hφ.le_apply
  have herr := hN' n hn (z (φ n)) (hz (φ n))
  rw [dist_eq_norm] at herr
  have htri := norm_sub_le (F (φ n) (z (φ n))-f (z (φ n))) (-f (z (φ n)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
  change ‖f (z (φ n))-F (φ n) (z (φ n))‖ < 1 at herr
  rw [norm_sub_rev] at herr
  have hφn' : (n:ℝ)≤(φ n:ℝ) := by exact_mod_cast hφn
  linarith [hb (φ n),hM _ (hz (φ n))]

/-- Math Workspace anchor: h-4c2f25b4c63aaef2 -/
theorem finite_montel_normal_iff_bounded {S : Set (ℂ→ℂ)} {U : Set ℂ}
    (hU : IsOpen U) (hHol : ∀ g ∈ S, DifferentiableOn ℂ g U) :
    IsFiniteNormalFamily S U ↔ IsLocallyUniformlyBoundedFamily S U :=
  ⟨bounded_of_normal hU hHol,normal_of_bounded hU hHol⟩

/-- Math Workspace anchor: h-4c2f25b4c63aaef2 -/
theorem finite_montel_holomorphic_subsequence {S : Set (ℂ→ℂ)} {U : Set ℂ}
    (hU : IsOpen U) (hHol : ∀ g ∈ S, DifferentiableOn ℂ g U)
    (hB : IsLocallyUniformlyBoundedFamily S U) (F : ℕ→ℂ→ℂ)
    (hF : ∀ n, F n ∈ S) :
    ∃ (f : ℂ→ℂ) (φ : ℕ→ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (F ∘ φ) f atTop U ∧ DifferentiableOn ℂ f U := by
  obtain ⟨f,φ,hφ,ht⟩ := (finite_montel_normal_iff_bounded hU hHol).mpr hB F hF
  exact ⟨f,φ,hφ,ht,(holomorphic_locally_uniform_limit_all_orders hU
    (fun n => hHol _ (hF (φ n))) ht).1⟩

end
end MathLibrary.ComplexAnalysis
