import MathLibrary.Topology.BaireSpaceStructure
import MathLibrary.Topology.CountablyInfiniteClopenPartition
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.MetricSpace.Polish

/-!
# The Baire-space homeomorphism characterization

Use the actual countably infinite clopen partitions from the preceding
lemma to build a scheme of nonempty clopens. Mathlib's CantorScheme
already proves existence, injectivity and continuity of the branch-limit
map. We additionally construct the addresses of all points and prove
the exact image of every prefix cylinder, giving surjectivity and openness
(the inverse continuity), without any compact-to-Hausdorff shortcut.
-/

open Set Filter Topology TopologicalSpace
open scoped Function ENNReal

namespace MathLibrary.Topology.BaireCharacterization

open BaireSpaceStructure CountablyInfiniteClopenPartition

private abbrev Node (X : Type*) [TopologicalSpace X] :=
  {U : Set X // U.Nonempty ∧ IsClopen U}

section Metric

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [Nonempty X]
  (hZ : IsTopologicalBasis {U : Set X | IsClopen U})
  (hNo : ∀ (x : X) (K : Set X), K ∈ 𝓝 x → ¬ IsCompact K)

private noncomputable def partition (U : Node X) (n : ℕ) : ℕ → Set X :=
  Classical.choose (exists_countablyInfinite_clopen_partition hZ hNo U.property.2 U.property.1
    (ε := (1/2 : ℝ)^(n+1)) (by positivity))

omit [Nonempty X] in
private theorem partition_spec (U : Node X) (n : ℕ) :
    (∀ k, (partition hZ hNo U n k).Nonempty ∧ IsClopen (partition hZ hNo U n k) ∧
        Bornology.IsBounded (partition hZ hNo U n k) ∧
        Metric.diam (partition hZ hNo U n k) < (1/2 : ℝ)^(n+1)) ∧
      Pairwise (Disjoint on partition hZ hNo U n) ∧
      (⋃ k, partition hZ hNo U n k) = U.val :=
  Classical.choose_spec (exists_countablyInfinite_clopen_partition hZ hNo U.property.2 U.property.1
    (ε := (1/2 : ℝ)^(n+1)) (by positivity))

private noncomputable def treeNode : List ℕ → Node X
  | [] => ⟨univ, univ_nonempty, isClopen_univ⟩
  | k :: s =>
      ⟨partition hZ hNo (treeNode s) s.length k,
        (partition_spec hZ hNo (treeNode s) s.length).1 k |>.1,
        (partition_spec hZ hNo (treeNode s) s.length).1 k |>.2.1⟩

private noncomputable def scheme (s : List ℕ) : Set X :=
  (treeNode hZ hNo s).val

private theorem scheme_child (s : List ℕ) (k : ℕ) :
    scheme hZ hNo (k :: s) =
      partition hZ hNo (treeNode hZ hNo s) s.length k := rfl

private theorem scheme_clopen (s : List ℕ) : IsClopen (scheme hZ hNo s) :=
  (treeNode hZ hNo s).property.2

private theorem scheme_nonempty (s : List ℕ) : (scheme hZ hNo s).Nonempty :=
  (treeNode hZ hNo s).property.1

private theorem scheme_union (s : List ℕ) :
    (⋃ k, scheme hZ hNo (k :: s)) = scheme hZ hNo s := by
  simp only [scheme_child]
  exact (partition_spec hZ hNo (treeNode hZ hNo s) s.length).2.2

private theorem scheme_antitone : CantorScheme.Antitone (scheme hZ hNo) := by
  intro s k
  rw [← scheme_union hZ hNo s]
  exact subset_iUnion (fun k => scheme hZ hNo (k :: s)) k

private theorem scheme_disjoint : CantorScheme.Disjoint (scheme hZ hNo) := by
  intro s a b hab
  exact (partition_spec hZ hNo (treeNode hZ hNo s) s.length).2.1 hab

private theorem scheme_child_small (s : List ℕ) (k : ℕ) :
    Bornology.IsBounded (scheme hZ hNo (k :: s)) ∧
      Metric.diam (scheme hZ hNo (k :: s)) < (1/2 : ℝ)^(s.length+1) :=
  (partition_spec hZ hNo (treeNode hZ hNo s) s.length).1 k |>.2.2

private theorem scheme_vanishing : CantorScheme.VanishingDiam (scheme hZ hNo) := by
  intro ω
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hpow := (ENNReal.tendsto_atTop_zero.mp
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ≥0∞)) (by norm_num))) ε hε
  obtain ⟨N,hN⟩ := hpow
  refine ⟨N+1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsmall := scheme_child_small hZ hNo (PiNat.res ω m) (ω m)
  rw [PiNat.res_length] at hsmall
  rw [PiNat.res_succ]
  have hbound : Metric.ediam (scheme hZ hNo (ω m :: PiNat.res ω m)) ≤
      ENNReal.ofReal ((1/2 : ℝ)^(m+1)) :=
    Metric.ediam_le_of_forall_dist_le fun x hx y hy =>
      (Metric.dist_le_diam_of_mem hsmall.1 hx hy).trans hsmall.2.le
  rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/2 : ℝ))] at hbound
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hbound
  exact hbound.trans (hN (m+1) (by omega))

private theorem scheme_total :
    (CantorScheme.inducedMap (scheme hZ hNo)).1 = univ :=
  (scheme_antitone hZ hNo).closureAntitone (fun s => (scheme_clopen hZ hNo s).isClosed)
    |>.map_of_vanishingDiam (scheme_vanishing hZ hNo) (scheme_nonempty hZ hNo)

private noncomputable def branchMap (ω : ℕ → ℕ) : X :=
  (CantorScheme.inducedMap (scheme hZ hNo)).2
    ⟨ω, (scheme_total hZ hNo).symm ▸ mem_univ ω⟩

private theorem branchMap_mem (ω : ℕ → ℕ) (n : ℕ) :
    branchMap hZ hNo ω ∈ scheme hZ hNo (PiNat.res ω n) :=
  CantorScheme.map_mem _ n

private theorem branchMap_injective : Function.Injective (branchMap hZ hNo) := by
  intro ω τ h
  have hh := (scheme_disjoint hZ hNo).map_injective h
  exact congrArg Subtype.val hh

private theorem branchMap_continuous : Continuous (branchMap hZ hNo) :=
  (scheme_vanishing hZ hNo).map_continuous.comp
    (continuous_id.subtype_mk (fun ω => (scheme_total hZ hNo).symm ▸ mem_univ ω))

private theorem point_has_child (x : X) (s : List ℕ) (hx : x ∈ scheme hZ hNo s) :
    ∃ k, x ∈ scheme hZ hNo (k :: s) := by
  rw [← scheme_union hZ hNo s] at hx
  exact mem_iUnion.mp hx

private noncomputable def pointDigit (x : X) (s : {s : List ℕ // x ∈ scheme hZ hNo s}) : ℕ :=
  Classical.choose (point_has_child hZ hNo x s.val s.property)

private theorem pointDigit_mem (x : X) (s : {s : List ℕ // x ∈ scheme hZ hNo s}) :
    x ∈ scheme hZ hNo (pointDigit hZ hNo x s :: s.val) :=
  Classical.choose_spec (point_has_child hZ hNo x s.val s.property)

private noncomputable def pointState (x : X) : ℕ → {s : List ℕ // x ∈ scheme hZ hNo s}
  | 0 => ⟨[], mem_univ x⟩
  | n+1 => ⟨pointDigit hZ hNo x (pointState x n) :: (pointState x n).val,
      pointDigit_mem hZ hNo x (pointState x n)⟩

private noncomputable def address (x : X) (n : ℕ) : ℕ :=
  pointDigit hZ hNo x (pointState hZ hNo x n)

private theorem address_res (x : X) (n : ℕ) :
    PiNat.res (address hZ hNo x) n = (pointState hZ hNo x n).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [PiNat.res_succ, ih]
      rfl

private theorem address_mem (x : X) (n : ℕ) :
    x ∈ scheme hZ hNo (PiNat.res (address hZ hNo x) n) := by
  rw [address_res]
  exact (pointState hZ hNo x n).property

private theorem branchMap_address (x : X) : branchMap hZ hNo (address hZ hNo x) = x := by
  by_contra h
  have hp : 0 < dist (branchMap hZ hNo (address hZ hNo x)) x := dist_pos.mpr h
  obtain ⟨n, hn⟩ := (scheme_vanishing hZ hNo).dist_lt _ hp (address hZ hNo x)
  exact (lt_irrefl _)
    (hn _ (branchMap_mem hZ hNo (address hZ hNo x) n) _ (address_mem hZ hNo x n))

private theorem branchMap_surjective : Function.Surjective (branchMap hZ hNo) :=
  fun x => ⟨address hZ hNo x, branchMap_address hZ hNo x⟩

private theorem res_eq_of_common_mem (ω τ : ℕ → ℕ) (n : ℕ) (x : X)
    (hω : x ∈ scheme hZ hNo (PiNat.res ω n))
    (hτ : x ∈ scheme hZ hNo (PiNat.res τ n)) :
    PiNat.res ω n = PiNat.res τ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [PiNat.res_succ] at hω hτ ⊢
      have he := ih
        ((scheme_antitone hZ hNo _ _) hω)
        ((scheme_antitone hZ hNo _ _) hτ)
      have hd : ω n = τ n := by
        by_contra hne
        rw [← he] at hτ
        exact Set.disjoint_left.mp (scheme_disjoint hZ hNo _ hne) hω hτ
      rw [he, hd]
      rfl

private theorem branchMap_image_cylinder (ω : ℕ → ℕ) (n : ℕ) :
    branchMap hZ hNo '' PiNat.cylinder ω n = scheme hZ hNo (PiNat.res ω n) := by
  rw [PiNat.cylinder_eq_res]
  apply le_antisymm
  · rintro _ ⟨τ,hτ,rfl⟩
    change PiNat.res τ n = PiNat.res ω n at hτ
    rw [← hτ]
    exact branchMap_mem hZ hNo τ n
  · intro x hx
    refine ⟨address hZ hNo x, ?_, branchMap_address hZ hNo x⟩
    exact res_eq_of_common_mem hZ hNo (address hZ hNo x) ω n x
      (address_mem hZ hNo x n) hx

private theorem branchMap_isOpenMap : IsOpenMap (branchMap hZ hNo) := by
  apply (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).isOpenMap_iff.mpr
  rintro _ ⟨ω,n,rfl⟩
  rw [branchMap_image_cylinder]
  exact (scheme_clopen hZ hNo _).isOpen

/-- Math Workspace anchor: h-f404626cefabdb75

 the actual compatible branch construction gives a
homeomorphism, not merely a continuous bijection. -/
noncomputable def homeomorphOfMetric : (ℕ → ℕ) ≃ₜ X :=
  (Equiv.ofBijective (branchMap hZ hNo)
    ⟨branchMap_injective hZ hNo, branchMap_surjective hZ hNo⟩).toHomeomorphOfContinuousOpen
    (branchMap_continuous hZ hNo) (branchMap_isOpenMap hZ hNo)

end Metric

variable {X : Type*} [TopologicalSpace X] [Nonempty X]

/-- Math Workspace anchor: h-f404626cefabdb75

 a nonempty space is homeomorphic to Baire space if and
only if it is Polish, has a clopen basis, and has no compact neighborhood
at any point. Both directions refer to its given topology. -/
theorem baire_characterization :
    Nonempty (X ≃ₜ (ℕ → ℕ)) ↔
      PolishSpace X ∧ IsTopologicalBasis {U : Set X | IsClopen U} ∧
        ∀ (x : X) (K : Set X), K ∈ 𝓝 x → ¬ IsCompact K := by
  constructor
  · rintro ⟨e⟩
    haveI : IsCompletelyMetrizableSpace (ℕ → ℕ) :=
      ⟨⟨baireMetric,rfl,baireMetric_complete⟩⟩
    haveI : PolishSpace (ℕ → ℕ) := inferInstance
    refine ⟨e.isClosedEmbedding.polishSpace, ?_, ?_⟩
    · apply (cylinder_clopen_basis.isInducing e.isInducing).of_isOpen_of_subset
        (fun _ hU => hU.isOpen)
      rintro _ ⟨U,hU,rfl⟩
      exact hU.preimage e.continuous
    · intro x K hxK hK
      have hmem : e '' K ∈ 𝓝 (e x) := by
        rw [← e.map_nhds_eq]
        exact image_mem_map hxK
      exact no_compact_neighborhood (e x) (e '' K) hmem (hK.image e.continuous)
  · rintro ⟨hP,hZ,hNo⟩
    letI : PolishSpace X := hP
    letI := upgradeIsCompletelyMetrizable X
    exact ⟨(homeomorphOfMetric hZ hNo).symm⟩

end MathLibrary.Topology.BaireCharacterization
