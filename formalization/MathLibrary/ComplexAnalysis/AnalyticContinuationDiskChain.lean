import MathLibrary.ComplexAnalysis.AnalyticContinuationGerms
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Filter.Finite

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-500a7ef4c1391705
An actual finite strict partition, disks, representatives, and adjacent matching germs. -/
def IsAnalyticDiskChain (U : Set ℂ) (γ : I→ℂ) (g₀ : Germ (𝓝 (γ 0)) ℂ)
    (m : ℕ) (τ : ℕ→I) (c : Fin m→ℂ) (r : Fin m→ℝ) (f : Fin m→ℂ→ℂ) : Prop :=
  0<m ∧ StrictMonoOn τ (Iic m) ∧ τ 0=0 ∧ τ m=1 ∧
    (∀ j : Fin m, 0<r j ∧ ball (c j) (r j)⊆U ∧
      DifferentiableOn ℂ (f j) (ball (c j) (r j)) ∧
      MapsTo γ (Icc (τ j.val) (τ (j.val+1))) (ball (c j) (r j))) ∧
    (∀ j : Fin m, j.val=0 → (f j : Germ (𝓝 (γ 0)) ℂ)=g₀) ∧
    ∀ j k : Fin m, j.val+1=k.val →
      (f j : Germ (𝓝 (γ (τ (j.val+1)))) ℂ)=
      (f k : Germ (𝓝 (γ (τ (j.val+1)))) ℂ)

/-- Math Workspace anchor: h-500a7ef4c1391705 -/
theorem disk_chain_partition_covers {m : ℕ} {τ : ℕ→I}
    (hm : 0<m) (hτ : τ 0=0) (hτm : τ m=1) (t : I) :
    ∃ j : Fin m, t∈Icc (τ j.val) (τ (j.val+1)) := by
  classical
  have he : ∃ k : ℕ, k<m ∧ t≤τ (k+1) := by
    refine ⟨m-1,by omega,?_⟩
    rw [show m-1+1=m by omega,hτm]
    exact unitInterval.le_one'
  let k := Nat.find he
  have hk : k<m ∧ t≤τ (k+1) := Nat.find_spec he
  refine ⟨⟨k,hk.1⟩,?_,hk.2⟩
  change τ k≤t
  by_cases hk0 : k=0
  · rw [hk0,hτ]
    exact unitInterval.nonneg'
  · by_contra! h
    have hlt : k-1< Nat.find he := by dsimp [k]; omega
    apply Nat.find_min he hlt
    exact ⟨by omega, by simpa only [show k-1+1=k by omega] using h.le⟩

/-- Math Workspace anchor: h-500a7ef4c1391705 -/
theorem analytic_continuation_to_disk_chain {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {G : ∀ t : I, Germ (𝓝 (γ t)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G) :
    ∃ (m : ℕ) (τ : ℕ→I) (c : Fin m→ℂ) (r : Fin m→ℝ) (f : Fin m→ℂ→ℂ),
      IsAnalyticDiskChain U γ g₀ m τ c r f := by
  classical
  choose c r f J hr hsub hfd hJo htJ hmap hrep using hG.2.2.2
  have hcov : (univ : Set I)⊆⋃ t : I,J t := fun t _=>mem_iUnion.mpr ⟨t,htJ t⟩
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hJo hcov
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let m := n+1
  have hm : 0<m := by dsimp [m]; omega
  have hmR : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hmne : (m:ℝ)≠0 := hmR.ne'
  have hmδ : (1:ℝ)/(m:ℝ)<δ := by simpa [m] using hn
  let τ : ℕ→I := fun k=>⟨((min k m : ℕ):ℝ)/(m:ℝ),
    div_nonneg (by positivity) hmR.le,
    (div_le_one hmR).mpr (by exact_mod_cast Nat.min_le_right k m)⟩
  have hτ (k : ℕ) (hk : k≤m) : (τ k:ℝ)=(k:ℝ)/(m:ℝ) := by
    change ((min k m : ℕ):ℝ)/(m:ℝ)=(k:ℝ)/(m:ℝ)
    rw [min_eq_left hk]
  have hτ0 : τ 0=0 := by
    apply Subtype.ext
    rw [hτ 0 (Nat.zero_le m)]
    simp
  have hτm : τ m=1 := by
    apply Subtype.ext
    rw [hτ m le_rfl]
    change (m:ℝ)/(m:ℝ)=1
    exact div_self hmne
  have hmono : StrictMonoOn τ (Iic m) := by
    intro i hi j hj hij
    change (τ i:ℝ)<(τ j:ℝ)
    rw [hτ i hi,hτ j hj]
    exact (div_lt_div_iff_of_pos_right hmR).mpr (by exact_mod_cast hij)
  choose p hp using fun j : Fin m=>hLeb (τ j.val) (mem_univ _)
  have hseg (j : Fin m) : Icc (τ j.val) (τ (j.val+1))⊆J (p j) := by
    intro t ht
    apply hp j
    rw [mem_ball]
    change dist (t:ℝ) (τ j.val:ℝ)<δ
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (τ j.val:ℝ)≤(t:ℝ) from ht.1))]
    have hhi : (t:ℝ)≤(τ (j.val+1):ℝ) := ht.2
    rw [hτ (j.val+1) (by omega : j.val+1≤m)] at hhi
    rw [hτ j.val j.isLt.le]
    have hstep : (((j.val+1:ℕ):ℝ)/(m:ℝ))-(j.val:ℝ)/(m:ℝ)=1/(m:ℝ) := by
      push_cast
      ring
    exact ((sub_le_sub_right hhi _).trans_eq hstep).trans_lt hmδ
  refine ⟨m,τ,c∘p,r∘p,f∘p,hm,hmono,hτ0,hτm,?_,?_,?_⟩
  · intro j
    exact ⟨hr (p j),hsub (p j),hfd (p j),(hmap (p j)).mono_left (hseg j)⟩
  · intro j hj
    have h0seg : (0:I)∈Icc (τ j.val) (τ (j.val+1)) := by
      rw [hj,hτ0]
      exact ⟨le_rfl,unitInterval.nonneg'⟩
    exact (hrep (p j) 0 (hseg j h0seg)).symm.trans hG.2.2.1
  · intro j k hjk
    have hsj : τ (j.val+1)∈Icc (τ j.val) (τ (j.val+1)) :=
      ⟨(hmono j.isLt.le (by omega : j.val+1≤m) (by omega)).le,le_rfl⟩
    have hsk : τ (j.val+1)∈Icc (τ k.val) (τ (k.val+1)) := by
      rw [hjk]
      exact ⟨le_rfl,(hmono k.isLt.le (by omega : k.val+1≤m) (by omega)).le⟩
    exact (hrep (p j) _ (hseg j hsj)).symm.trans (hrep (p k) _ (hseg k hsk))

/-- Math Workspace anchor: h-500a7ef4c1391705 -/
theorem disk_chain_to_analytic_continuation {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} {m : ℕ} {τ : ℕ→I} {c : Fin m→ℂ}
    {r : Fin m→ℝ} {f : Fin m→ℂ→ℂ}
    (hγ : Continuous γ) (hγU : MapsTo γ univ U)
    (hchain : IsAnalyticDiskChain U γ g₀ m τ c r f) :
    ∃ G : ∀ t : I, Germ (𝓝 (γ t)) ℂ, IsAnalyticContinuationAlong U γ g₀ G := by
  classical
  rcases hchain with ⟨hm,hmono,hτ0,hτm,hseg,hstart,hcompat⟩
  let S := fun j : Fin m=>Icc (τ j.val) (τ (j.val+1))
  let B := fun j : Fin m=>ball (c j) (r j)
  have hcover (t : I) : ∃ j : Fin m,t∈S j := disk_chain_partition_covers hm hτ0 hτm t
  choose i hi using hcover
  let G : ∀ t : I,Germ (𝓝 (γ t)) ℂ := fun t=>f (i t)
  have hordered (j k : Fin m) {t : I} (hj : t∈S j) (hk : t∈S k)
      (hjk : j.val≤k.val) :
      (f j : Germ (𝓝 (γ t)) ℂ)=(f k : Germ (𝓝 (γ t)) ℂ) := by
    by_cases he : j.val=k.val
    · rw [Fin.ext he]
    · have hsuc : j.val+1≤k.val := by omega
      have hle : τ k.val≤τ (j.val+1) := hk.1.trans hj.2
      have heq : j.val+1=k.val := by
        by_contra! h
        have hlt : j.val+1<k.val := by omega
        have H := hmono (by omega : j.val+1≤m) k.isLt.le hlt
        exact (not_lt_of_ge hle) H
      have ht : t=τ (j.val+1) := le_antisymm hj.2 (by simpa only [heq] using hk.1)
      subst t
      exact hcompat j k heq
  have hmatch (j k : Fin m) {t : I} (hj : t∈S j) (hk : t∈S k) :
      (f j : Germ (𝓝 (γ t)) ℂ)=(f k : Germ (𝓝 (γ t)) ℂ) := by
    rcases le_total j.val k.val with h|h
    · exact hordered j k hj hk h
    · exact (hordered k j hk hj h).symm
  refine ⟨G,hγ,hγU,?_,?_⟩
  · let j : Fin m := ⟨0,hm⟩
    have h0 : (0:I)∈S j := by
      change (0:I)∈Icc (τ 0) (τ (0+1))
      rw [hτ0]
      exact ⟨le_rfl,unitInterval.nonneg'⟩
    exact (hmatch (i 0) j (hi 0) h0).trans (hstart j rfl)
  · intro t
    let j := i t
    have htj : t∈S j := hi t
    have htBj : γ t∈B j := (hseg j).2.2.2 htj
    have hnear : ∀ᶠ s in 𝓝 t, ∀ k : Fin m,s∈S k → t∈S k := by
      apply eventually_all.mpr
      intro k
      by_cases ht : t∈S k
      · exact Eventually.of_forall fun _ _=>ht
      · have hc : IsClosed (S k) := isClosed_Icc
        filter_upwards [hc.isOpen_compl.mem_nhds ht] with s hs hmem
        exact (hs hmem).elim
    have hγnear : ∀ᶠ s in 𝓝 t, γ s∈B j :=
      hγ.continuousAt.eventually_mem (isOpen_ball.mem_nhds htBj)
    obtain ⟨J,hJsub,hJo,htJ⟩ := _root_.mem_nhds_iff.mp (hnear.and hγnear)
    refine ⟨c j,r j,f j,J,(hseg j).1,(hseg j).2.1,(hseg j).2.2.1,hJo,htJ,
      fun s hs=>(hJsub hs).2,?_⟩
    intro s hs
    let k := i s
    have hsk : s∈S k := hi s
    have htk : t∈S k := (hJsub hs).1 k hsk
    have hteq := hmatch k j htk htj
    have hnew := continuation_disk_intersection_germ_eq (hseg k).2.2.1 (hseg j).2.2.1
      ⟨(hseg k).2.2.2 htk,htBj⟩
      ⟨(hseg k).2.2.2 hsk,(hJsub hs).2⟩ hteq
    exact hnew

/-- Math Workspace anchor: h-500a7ef4c1391705 -/
theorem analytic_continuation_iff_finite_disk_chain {U : Set ℂ} {γ : I→ℂ}
    {g₀ : Germ (𝓝 (γ 0)) ℂ} (hγ : Continuous γ) (hγU : MapsTo γ univ U) :
    (∃ G : ∀ t : I,Germ (𝓝 (γ t)) ℂ, IsAnalyticContinuationAlong U γ g₀ G) ↔
      ∃ (m : ℕ) (τ : ℕ→I) (c : Fin m→ℂ) (r : Fin m→ℝ) (f : Fin m→ℂ→ℂ),
        IsAnalyticDiskChain U γ g₀ m τ c r f := by
  constructor
  · rintro ⟨G,hG⟩
    exact analytic_continuation_to_disk_chain hG
  · rintro ⟨m,τ,c,r,f,hchain⟩
    exact disk_chain_to_analytic_continuation hγ hγU hchain

end MathLibrary.ComplexAnalysis
