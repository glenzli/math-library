import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Clopen

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-ab164affa5e50480
Ordinary neighborhood germ, with actual holomorphic representative inside the given domain. -/
def IsHolomorphicGermAt (U : Set ℂ) (x : ℂ) (g : Germ (𝓝 x) ℂ) : Prop :=
  ∃ (V : Set ℂ) (f : ℂ→ℂ), IsOpen V ∧ x∈V ∧ V⊆U ∧
    DifferentiableOn ℂ f V ∧ g=(f : Germ (𝓝 x) ℂ)

/-- Math Workspace anchor: h-ab164affa5e50480 -/
theorem complex_germ_eq_iff_open {U : Set ℂ} {x : ℂ} {f g : ℂ→ℂ}
    (hU : IsOpen U) (hx : x∈U) :
    (f : Germ (𝓝 x) ℂ)=(g : Germ (𝓝 x) ℂ) ↔
      ∃ V : Set ℂ, IsOpen V ∧ x∈V ∧ V⊆U ∧ EqOn f g V := by
  rw [Germ.coe_eq]
  constructor
  · intro he
    obtain ⟨V,hV,hVo,hxV⟩ := _root_.mem_nhds_iff.mp (show {z|f z=g z}∈𝓝 x from he)
    exact ⟨V∩U,hVo.inter hU,⟨hxV,hx⟩,inter_subset_right,
      fun _ hz=>hV hz.1⟩
  · rintro ⟨V,hVo,hxV,_,he⟩
    filter_upwards [hVo.mem_nhds hxV] with z hz
    exact he hz

/-- Math Workspace anchor: h-ab164affa5e50480 -/
noncomputable def complexGermValue (x : ℂ) (g : Germ (𝓝 x) ℂ) : ℂ :=
  g.liftOn (fun f=>f x) (fun _ _ h=>h.eq_of_nhds)

/-- Math Workspace anchor: h-ab164affa5e50480 -/
theorem complexGermValue_coe (x : ℂ) (f : ℂ→ℂ) :
    complexGermValue x (f : Germ (𝓝 x) ℂ)=f x := rfl

/-- Math Workspace anchor: h-ab164affa5e50480 -/
theorem same_value_different_holomorphic_germs :
    IsHolomorphicGermAt univ 0 ((fun z : ℂ=>z) : Germ (𝓝 (0:ℂ)) ℂ) ∧
    IsHolomorphicGermAt univ 0 ((fun z : ℂ=>z^2) : Germ (𝓝 (0:ℂ)) ℂ) ∧
    complexGermValue 0 ((fun z : ℂ=>z) : Germ (𝓝 (0:ℂ)) ℂ)=
      complexGermValue 0 ((fun z : ℂ=>z^2) : Germ (𝓝 (0:ℂ)) ℂ) ∧
    ((fun z : ℂ=>z) : Germ (𝓝 (0:ℂ)) ℂ)≠
      ((fun z : ℂ=>z^2) : Germ (𝓝 (0:ℂ)) ℂ) := by
  have hd : Differentiable ℂ (fun z : ℂ=>z^2) := differentiable_id.fun_pow 2
  refine ⟨⟨univ,id,isOpen_univ,mem_univ _,subset_rfl,differentiableOn_id,rfl⟩,
    ⟨univ,fun z=>z^2,isOpen_univ,mem_univ _,subset_rfl,hd.differentiableOn,rfl⟩,?_,?_⟩
  · simp only [complexGermValue_coe,zero_pow (by norm_num : (2:ℕ)≠0)]
  · intro he
    have h := (Germ.coe_eq.mp he).deriv_eq
    have h₁ : deriv (fun z : ℂ=>z) 0=1 := (hasDerivAt_id (0:ℂ)).deriv
    have h₂ : deriv (fun z : ℂ=>z^2) 0=0 := by
      change deriv (fun z : ℂ=>id z^2) 0=0
      rw [((hasDerivAt_id (0:ℂ)).fun_pow 2).deriv]
      norm_num
    rw [h₁,h₂] at h
    exact one_ne_zero h

/-- Math Workspace anchor: h-da62cc82a49dfee2
A continuous path and a genuinely dependent germ family, locally represented by one holomorphic function on a disk. -/
def IsAnalyticContinuationAlong (U : Set ℂ) (γ : I→ℂ)
    (g₀ : Germ (𝓝 (γ 0)) ℂ) (G : ∀ t : I, Germ (𝓝 (γ t)) ℂ) : Prop :=
  Continuous γ ∧ MapsTo γ univ U ∧ G 0=g₀ ∧
    ∀ t₀ : I, ∃ (c : ℂ) (r : ℝ) (f : ℂ→ℂ) (J : Set I),
      0<r ∧ ball c r⊆U ∧ DifferentiableOn ℂ f (ball c r) ∧
      IsOpen J ∧ t₀∈J ∧ MapsTo γ J (ball c r) ∧
        ∀ t∈J, G t=(f : Germ (𝓝 (γ t)) ℂ)

/-- Math Workspace anchor: h-da62cc82a49dfee2 -/
theorem continuation_germs_holomorphic {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {G : ∀ t : I, Germ (𝓝 (γ t)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G) (t : I) :
    IsHolomorphicGermAt U (γ t) (G t) := by
  obtain ⟨c,r,f,J,_,hBU,hfd,_,ht,hmap,hrep⟩ := hG.2.2.2 t
  exact ⟨ball c r,f,isOpen_ball,hmap ht,hBU,hfd,hrep t ht⟩

/-- Math Workspace anchor: h-54fdae7d018a7c0f -/
theorem continuation_disk_intersection_germ_eq {f g : ℂ→ℂ} {c d : ℂ} {r s : ℝ}
    (hfd : DifferentiableOn ℂ f (ball c r)) (hgd : DifferentiableOn ℂ g (ball d s))
    {x y : ℂ} (hx : x∈ball c r∩ball d s) (hy : y∈ball c r∩ball d s)
    (he : (f : Germ (𝓝 x) ℂ)=(g : Germ (𝓝 x) ℂ)) :
    (f : Germ (𝓝 y) ℂ)=(g : Germ (𝓝 y) ℂ) := by
  let B := ball c r∩ball d s
  have hBo : IsOpen B := isOpen_ball.inter isOpen_ball
  have hBc : IsPreconnected B := ((convex_ball c r).inter (convex_ball d s)).isPreconnected
  have hfa := (hfd.mono inter_subset_left).analyticOnNhd hBo
  have hga := (hgd.mono inter_subset_right).analyticOnNhd hBo
  have hB : EqOn f g B := hfa.eqOn_of_preconnected_of_eventuallyEq hga hBc hx (Germ.coe_eq.mp he)
  apply Germ.coe_eq.mpr
  filter_upwards [hBo.mem_nhds hy] with z hz
  exact hB hz

/-- Math Workspace anchor: h-54fdae7d018a7c0f -/
theorem analytic_continuation_fixed_path_unique {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {G H : ∀ t : I, Germ (𝓝 (γ t)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G)
    (hH : IsAnalyticContinuationAlong U γ g₀ H) :
    G=H := by
  let E : Set I := {t | G t=H t}
  have hnear (t : I) : ∃ J : Set I, IsOpen J ∧ t∈J ∧
      ∀ s∈J, (G s=H s ↔ G t=H t) := by
    obtain ⟨c,r,f,J,_,_,hfd,hJo,htJ,hγJ,hrep⟩ := hG.2.2.2 t
    obtain ⟨d,q,g,K,_,_,hgd,hKo,htK,hγK,hrep'⟩ := hH.2.2.2 t
    let L := J∩K
    have hprop (p q : I) (hp : p∈L) (hq : q∈L) (he : G p=H p) : G q=H q := by
      have he' : (f : Germ (𝓝 (γ p)) ℂ)=(g : Germ (𝓝 (γ p)) ℂ) :=
        (hrep p hp.1).symm.trans (he.trans (hrep' p hp.2))
      have hnew := continuation_disk_intersection_germ_eq hfd hgd
        ⟨hγJ hp.1,hγK hp.2⟩ ⟨hγJ hq.1,hγK hq.2⟩ he'
      exact (hrep q hq.1).trans (hnew.trans (hrep' q hq.2).symm)
    refine ⟨L,hJo.inter hKo,⟨htJ,htK⟩,?_⟩
    intro s hs
    exact ⟨hprop s t hs ⟨htJ,htK⟩,hprop t s ⟨htJ,htK⟩ hs⟩
  have hEopen : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨J,hJo,htJ,hiff⟩ := hnear t
    exact Filter.mem_of_superset (hJo.mem_nhds htJ) fun s hs=>(hiff s hs).mpr ht
  have hEclosed : IsClosed E := by
    rw [←isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨J,hJo,htJ,hiff⟩ := hnear t
    exact Filter.mem_of_superset (hJo.mem_nhds htJ) fun s hs he=>ht ((hiff s hs).mp he)
  have h0 : (0:I)∈E := hG.2.2.1.trans hH.2.2.1.symm
  have hE : E=univ := IsClopen.eq_univ ⟨hEclosed,hEopen⟩ ⟨0,h0⟩
  funext t
  have ht : t∈E := by rw [hE]; exact mem_univ t
  exact ht

end MathLibrary.ComplexAnalysis
