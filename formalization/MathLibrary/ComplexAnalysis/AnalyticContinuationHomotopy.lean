import MathLibrary.ComplexAnalysis.AnalyticContinuationDiskChain
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-8ae1957e4c033be0
Transport of actual neighborhood germs only along equality of basepoints. -/
noncomputable def transportComplexGerm {x y : ℂ} (h : x=y) (g : Germ (𝓝 x) ℂ) :
    Germ (𝓝 y) ℂ := h ▸ g

/-- Math Workspace anchor: h-8ae1957e4c033be0 -/
theorem transportComplexGerm_coe {x y : ℂ} (h : x=y) (f : ℂ→ℂ) :
    transportComplexGerm h (f : Germ (𝓝 x) ℂ)=(f : Germ (𝓝 y) ℂ) := by
  subst y
  rfl

/-- Math Workspace anchor: h-8ae1957e4c033be0 -/
theorem transportComplexGerm_cancel {x y : ℂ} (h : x=y) (g : Germ (𝓝 y) ℂ) :
    transportComplexGerm h (transportComplexGerm h.symm g)=g := by
  subst y
  rfl

/-- Math Workspace anchor: h-8ae1957e4c033be0 -/
theorem analytic_continuation_agrees_on_preconnected_parameter_set
    {U : Set ℂ} {γ : I→ℂ} {g₀ : Germ (𝓝 (γ 0)) ℂ}
    {G : ∀ t : I, Germ (𝓝 (γ t)) ℂ} (hG : IsAnalyticContinuationAlong U γ g₀ G)
    {L : Set I} (hL : IsPreconnected L) {c : ℂ} {r : ℝ} {f : ℂ→ℂ}
    (hf : DifferentiableOn ℂ f (ball c r)) (hmap : MapsTo γ L (ball c r))
    {t₀ : I} (ht₀ : t₀∈L) (he₀ : G t₀=(f : Germ (𝓝 (γ t₀)) ℂ)) :
    ∀ t∈L, G t=(f : Germ (𝓝 (γ t)) ℂ) := by
  letI : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hL
  let E : Set L := {t | G t.val=(f : Germ (𝓝 (γ t.val)) ℂ)}
  have hnear (t : L) : ∃ J : Set L, IsOpen J ∧ t∈J ∧ ∀ s∈J, (s∈E ↔ t∈E) := by
    obtain ⟨d,q,g,K,_,_,hg,hKo,htK,hγK,hrep⟩ := hG.2.2.2 t.val
    let J : Set L := Subtype.val ⁻¹' K
    have hprop (p q : L) (hp : p∈J) (hq : q∈J) (he : p∈E) : q∈E := by
      have hgf : (g : Germ (𝓝 (γ p.val)) ℂ)=(f : Germ (𝓝 (γ p.val)) ℂ) :=
        (hrep p.val hp).symm.trans he
      have hh := continuation_disk_intersection_germ_eq hg hf
        ⟨hγK hp,hmap p.property⟩ ⟨hγK hq,hmap q.property⟩ hgf
      exact (hrep q.val hq).trans hh
    exact ⟨J,hKo.preimage continuous_subtype_val,htK,fun s hs=>⟨hprop s t hs htK,hprop t s htK hs⟩⟩
  have hEo : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨J,hJo,htJ,hiff⟩ := hnear t
    exact Filter.mem_of_superset (hJo.mem_nhds htJ) fun s hs=>(hiff s hs).mpr ht
  have hEc : IsClosed E := by
    rw [←isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨J,hJo,htJ,hiff⟩ := hnear t
    exact Filter.mem_of_superset (hJo.mem_nhds htJ) fun s hs he=>ht ((hiff s hs).mp he)
  have hE : E=univ := IsClopen.eq_univ ⟨hEc,hEo⟩ ⟨⟨t₀,ht₀⟩,he₀⟩
  intro t ht
  have htE : (⟨t,ht⟩ : L)∈E := by rw [hE]; exact mem_univ _
  exact htE

/-- Math Workspace anchor: h-8ae1957e4c033be0 -/
theorem analytic_continuation_agrees_with_disk_chain {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {G : ∀ t : I, Germ (𝓝 (γ t)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G)
    {m : ℕ} {τ : ℕ→I} {c : Fin m→ℂ} {r : Fin m→ℝ} {f : Fin m→ℂ→ℂ}
    (hchain : IsAnalyticDiskChain U γ g₀ m τ c r f) :
    ∀ (j : Fin m) t, t∈Icc (τ j.val) (τ (j.val+1)) →
      G t=(f j : Germ (𝓝 (γ t)) ℂ) := by
  rcases hchain with ⟨hm,hmono,hτ0,hτm,hseg,hstart,hcompat⟩
  have hrep (n : ℕ) : ∀ hn : n<m, ∀ t∈Icc (τ n) (τ (n+1)),
      G t=(f ⟨n,hn⟩ : Germ (𝓝 (γ t)) ℂ) := by
    induction n with
    | zero =>
      intro hn t ht
      let j : Fin m := ⟨0,hn⟩
      have hI : IsPreconnected (Icc (τ 0) (τ (0+1))) := isPreconnected_Icc
      have h0 : (0:I)∈Icc (τ 0) (τ (0+1)) := by
        rw [hτ0]
        exact ⟨le_rfl,unitInterval.nonneg'⟩
      have he : G 0=(f j : Germ (𝓝 (γ 0)) ℂ) := hG.2.2.1.trans (hstart j rfl).symm
      exact analytic_continuation_agrees_on_preconnected_parameter_set hG hI
        (hseg j).2.2.1 (hseg j).2.2.2 h0 he t ht
    | succ n ih =>
      intro hn t ht
      let j : Fin m := ⟨n,by omega⟩
      let k : Fin m := ⟨n+1,hn⟩
      have hjend : τ (n+1)∈Icc (τ n) (τ (n+1)) :=
        ⟨(hmono (by omega : n≤m) (by omega : n+1≤m) (by omega)).le,le_rfl⟩
      have hprev : G (τ (n+1))=(f j : Germ (𝓝 (γ (τ (n+1)))) ℂ) :=
        ih j.isLt (τ (n+1)) hjend
      have he : G (τ (n+1))=(f k : Germ (𝓝 (γ (τ (n+1)))) ℂ) :=
        hprev.trans (hcompat j k rfl)
      have hkstart : τ (n+1)∈Icc (τ (n+1)) (τ (n+1+1)) :=
        ⟨le_rfl,(hmono (by omega : n+1≤m) (by omega : n+1+1≤m) (by omega)).le⟩
      exact analytic_continuation_agrees_on_preconnected_parameter_set hG isPreconnected_Icc
        (hseg k).2.2.1 (hseg k).2.2.2 hkstart he t ht
  intro j t ht
  exact hrep j.val j.isLt t ht

/-- Math Workspace anchor: h-8ae1957e4c033be0 -/
theorem analytic_chain_endpoint_germ {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {G : ∀ t : I, Germ (𝓝 (γ t)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G)
    {m : ℕ} {τ : ℕ→I} {c : Fin m→ℂ} {r : Fin m→ℝ} {f : Fin m→ℂ→ℂ}
    (hchain : IsAnalyticDiskChain U γ g₀ m τ c r f) (j : Fin m) (hj : j.val+1=m) :
    G 1=(f j : Germ (𝓝 (γ 1)) ℂ) := by
  have h1 : (1:I)∈Icc (τ j.val) (τ (j.val+1)) := by
    rw [hj,hchain.2.2.2.1]
    exact ⟨unitInterval.le_one',le_rfl⟩
  exact analytic_continuation_agrees_with_disk_chain hG hchain j 1 h1

/-- Math Workspace anchor: h-8ae1957e4c033be0 -/
theorem analytic_homotopy_chain_stable {U : Set ℂ} {H : I×I→ℂ}
    (hH : Continuous H) {a : ℂ} (ha : ∀ s : I,H (s,0)=a)
    {g₀ : Germ (𝓝 a) ℂ} {s₀ : I}
    {m : ℕ} {τ : ℕ→I} {c : Fin m→ℂ} {r : Fin m→ℝ} {f : Fin m→ℂ→ℂ}
    (hchain : IsAnalyticDiskChain U (fun t=>H (s₀,t))
      (transportComplexGerm (ha s₀).symm g₀) m τ c r f) :
    ∀ᶠ s in 𝓝 s₀, IsAnalyticDiskChain U (fun t=>H (s,t))
      (transportComplexGerm (ha s).symm g₀) m τ c r f := by
  rcases hchain with ⟨hm,hmono,hτ0,hτm,hseg,hstart,hcompat⟩
  have hstable : ∀ᶠ s in 𝓝 s₀, ∀ j : Fin m,
      MapsTo (fun t=>H (s,t)) (Icc (τ j.val) (τ (j.val+1))) (ball (c j) (r j)) := by
    apply eventually_all.mpr
    intro j
    let K := Icc (τ j.val) (τ (j.val+1))
    let B := ball (c j) (r j)
    have hn : IsOpen (H ⁻¹' B) := isOpen_ball.preimage hH
    have hprod : ({s₀} : Set I) ×ˢ K⊆H ⁻¹' B := by
      rintro ⟨s,t⟩ ⟨hs,ht⟩
      change s=s₀ at hs
      subst s
      exact (hseg j).2.2.2 ht
    obtain ⟨V,W,hVo,_,hV,hW,hVW⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hn hprod
    filter_upwards [hVo.mem_nhds (hV (mem_singleton s₀))] with s hs
    intro t ht
    exact hVW ⟨hs,hW ht⟩
  filter_upwards [hstable] with s hs
  refine ⟨hm,hmono,hτ0,hτm,fun j=>⟨(hseg j).1,(hseg j).2.1,(hseg j).2.2.1,hs j⟩,?_,?_⟩
  · intro j hj
    have h := congrArg (transportComplexGerm (ha s₀)) (hstart j hj)
    rw [transportComplexGerm_coe,transportComplexGerm_cancel] at h
    rw [←transportComplexGerm_coe (ha s).symm (f j),h]
  · intro j k hjk
    have hjend : τ (j.val+1)∈Icc (τ j.val) (τ (j.val+1)) :=
      ⟨(hmono j.isLt.le (by omega : j.val+1≤m) (by omega)).le,le_rfl⟩
    have hkstart : τ (j.val+1)∈Icc (τ k.val) (τ (k.val+1)) := by
      rw [hjk]
      exact ⟨le_rfl,(hmono k.isLt.le (by omega : k.val+1≤m) (by omega)).le⟩
    exact continuation_disk_intersection_germ_eq (hseg j).2.2.1 (hseg k).2.2.1
      ⟨(hseg j).2.2.2 hjend,(hseg k).2.2.2 hkstart⟩
      ⟨hs j hjend,hs k hkstart⟩ (hcompat j k hjk)

/-- Math Workspace anchor: h-8ae1957e4c033be0 -/
theorem analytic_continuation_fixed_endpoint_homotopy {U : Set ℂ} {a b : ℂ}
    {H : I×I→ℂ} (hH : Continuous H) (ha : ∀ s : I,H (s,0)=a) (hb : ∀ s : I,H (s,1)=b)
    {g₀ : Germ (𝓝 a) ℂ}
    {G : ∀ (s t : I), Germ (𝓝 (H (s,t))) ℂ}
    (hG : ∀ s : I,IsAnalyticContinuationAlong U (fun t=>H (s,t))
      (transportComplexGerm (ha s).symm g₀) (G s)) :
    ∀ s t : I, transportComplexGerm (hb s) (G s 1)=transportComplexGerm (hb t) (G t 1) := by
  let E := fun s : I=>transportComplexGerm (hb s) (G s 1)
  have hlocal (s₀ : I) : ∀ᶠ s in 𝓝 s₀,E s=E s₀ := by
    obtain ⟨m,τ,c,r,f,hchain⟩ := analytic_continuation_to_disk_chain (hG s₀)
    let j : Fin m := ⟨m-1,by have hm:=hchain.1; omega⟩
    have hj : j.val+1=m := by
      dsimp [j]
      have hm := hchain.1
      omega
    have hlast₀ := analytic_chain_endpoint_germ (hG s₀) hchain j hj
    filter_upwards [analytic_homotopy_chain_stable hH ha hchain] with s hs
    have hlast := analytic_chain_endpoint_germ (hG s) hs j hj
    change transportComplexGerm (hb s) (G s 1)=transportComplexGerm (hb s₀) (G s₀ 1)
    simp only [hlast,hlast₀,transportComplexGerm_coe]
  intro s t
  let T : Set I := {u|E u=E t}
  have hTo : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    filter_upwards [hlocal u] with v hv
    exact hv.trans hu
  have hTc : IsClosed T := by
    rw [←isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    filter_upwards [hlocal u] with v hv
    intro he
    exact hu (hv.symm.trans he)
  have hT : T=univ := IsClopen.eq_univ ⟨hTc,hTo⟩ ⟨t,rfl⟩
  have hs : s∈T := by rw [hT]; exact mem_univ _
  exact hs

end MathLibrary.ComplexAnalysis
