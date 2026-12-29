import MathLibrary.NetworkFlow.ResidualDistanceBounds
import MathLibrary.NetworkFlow.FreeArcGeometry

open Quiver

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- The actual arc labels of a residual path, in reverse traversal order.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
def capacityPathLabels {cap f : E → ℝ} {s t : V} (p : G.CapacityResidualPath cap f s t) :
    List (E ⊕ E) := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => exact []
  | cons _ a labels => exact a.val :: labels

private theorem capacityPathLabels_cons {cap f : E → ℝ} {s v w : V}
    (p : G.CapacityResidualPath cap f s v) (a : G.CapacityResidualArrow cap f v w) :
    G.capacityPathLabels (@Path.cons V (G.cost_residual_quiver (fun _ => 0) cap f) s v w p a) =
      a.val :: G.capacityPathLabels p := rfl

private theorem capacityPathLabels_length {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    (G.capacityPathLabels p).length = p.length := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => rfl
  | cons p a ih => simp [G.capacityPathLabels_cons p a, ih]

private theorem label_facts {cap f : E → ℝ} {s t : V} (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    ∀ a ∈ G.capacityPathLabels p,
      0 < cost_residual_capacity (fun _ => 0) cap f a ∧
      G.cost_residual_network.tail a ∈ p.vertices ∧ G.cost_residual_network.head a ∈ p.vertices := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => simp [capacityPathLabels]
  | cons p a ih =>
    intro b hb
    change b ∈ a.val :: G.capacityPathLabels p at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨a.property.1, (Path.mem_vertices_cons p a).mpr (.inl ?_), ?_⟩
      · rw [a.property.2.1]
        exact p.end_mem_vertices
      · exact (Path.mem_vertices_cons p a).mpr (.inr a.property.2.2)
    · obtain ⟨h, ht, hh⟩ := ih b hb
      exact ⟨h, (Path.mem_vertices_cons p a).mpr (.inl ht), (Path.mem_vertices_cons p a).mpr (.inl hh)⟩

/-- Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem label_positive_capacity {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) (a : E ⊕ E) (ha : a ∈ G.capacityPathLabels p) :
    0 < cost_residual_capacity (fun _ => 0) cap f a :=
  (G.label_facts p a ha).1

private def originalIndex : E ⊕ E → E := Sum.elim id id

/-- A residual path with distinct vertices uses at most one label of each original arc. -/
private theorem original_indices_nodup {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    p.vertices.Nodup → ((G.capacityPathLabels p).map originalIndex).Nodup := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => simp [capacityPathLabels]
  | @cons u w p a ih =>
    intro hp
    rw [Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hp
    change (originalIndex a.val :: (G.capacityPathLabels p).map originalIndex).Nodup
    refine List.nodup_cons.mpr ⟨?_, ih hp.1⟩
    intro hm
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    obtain ⟨_, hbt, hbh⟩ := G.label_facts p b hb
    have hboth : G.tail (originalIndex b) ∈ p.vertices ∧ G.head (originalIndex b) ∈ p.vertices := by
      cases b <;> simp_all [originalIndex, cost_residual_network]
    rw [heq] at hboth
    have hh : G.cost_residual_network.head a.val ∈ p.vertices := by
      cases ha : a.val <;> simp_all [originalIndex, cost_residual_network]
    rw [a.property.2.2] at hh
    exact hp.2.2 w hh w (by simp) rfl

private theorem swap_not_mem_of_mem {cap f : E → ℝ} {s t : V}
    {p : G.CapacityResidualPath cap f s t} (hp : G.IsShortestAugmentingPath p)
    {a : E ⊕ E} (ha : a ∈ G.capacityPathLabels p) : a.swap ∉ G.capacityPathLabels p := by
  intro hswap
  have hmap := G.original_indices_nodup p hp.1
  have hs : originalIndex a = originalIndex a.swap := by cases a <;> rfl
  have h := List.inj_on_of_nodup_map hmap ha hswap hs
  cases a <;> simp at h

private theorem label_advances_of_length_minimal {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    (∀ q : G.CapacityResidualPath cap f s t, p.length ≤ q.length) →
      ∀ a ∈ G.capacityPathLabels p, ∃ k : ℕ,
        G.residual_distance cap f s (G.cost_residual_network.tail a) = (k : ℕ∞) ∧
        G.residual_distance cap f s (G.cost_residual_network.head a) = ((k + 1 : ℕ) : ℕ∞) := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => simp [capacityPathLabels]
  | @cons u w p a ih =>
    intro hmin label hm
    have hprefix (q : G.CapacityResidualPath cap f s u) : p.length ≤ q.length := by
      have h := hmin (q.cons a)
      simpa using h
    change label ∈ a.val :: G.capacityPathLabels p at hm
    rcases List.mem_cons.mp hm with rfl | earlier
    · refine ⟨p.length, ?_, ?_⟩
      · rw [a.property.2.1]
        exact G.residual_distance_eq_of_length_minimal p hprefix
      · rw [a.property.2.2]
        exact G.residual_distance_eq_of_length_minimal (p.cons a) hmin
    · exact ih hprefix label earlier

/-- A shortest path visits at most one residual label for each original arc.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem shortest_path_label_count_le [Fintype E] {cap f : E → ℝ} {s t : V}
    {p : G.CapacityResidualPath cap f s t} (hp : G.IsShortestAugmentingPath p) :
    (G.capacityPathLabels p).length ≤ Fintype.card E := by
  simpa using (G.original_indices_nodup p hp.1).length_le_card

variable [Fintype V]

/-- On a shortest augmentation, each used label advances the actual residual rank by one.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem shortest_path_label_rank_advance {cap f : E → ℝ} {s t : V}
    {p : G.CapacityResidualPath cap f s t} (hp : G.IsShortestAugmentingPath p)
    {a : E ⊕ E} (ha : a ∈ G.capacityPathLabels p) :
    G.residualRank cap f s (G.cost_residual_network.head a) =
      G.residualRank cap f s (G.cost_residual_network.tail a) + 1 := by
  obtain ⟨k, hu, hv⟩ := G.label_advances_of_length_minimal p
    (G.shortest_augmenting_path_le_length hp) a ha
  unfold residualRank
  rw [hu, hv]
  rfl

variable [DecidableEq E]

omit [Fintype V] in
private theorem residual_adjustment_of_simple {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    p.vertices.Nodup → ∀ e : E,
      (Sum.inl e ∈ G.capacityPathLabels p → G.residual_path_adjustment p e = 1) ∧
      (Sum.inr e ∈ G.capacityPathLabels p → G.residual_path_adjustment p e = -1) ∧
      (Sum.inl e ∉ G.capacityPathLabels p → Sum.inr e ∉ G.capacityPathLabels p →
        G.residual_path_adjustment p e = 0) := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => simp [capacityPathLabels, residual_path_adjustment]
  | @cons u w p a ih =>
    intro hp e
    have hn := G.original_indices_nodup (p.cons a) hp
    change (originalIndex a.val :: (G.capacityPathLabels p).map originalIndex).Nodup at hn
    have hn' := (List.nodup_cons.mp hn).1
    rw [Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hp
    have old := ih hp.1 e
    rw [G.capacityPathLabels_cons p a, G.residual_path_adjustment_cons]
    change
      (Sum.inl e ∈ a.val :: G.capacityPathLabels p →
        G.residual_path_adjustment p e + residual_unit_adjustment a.val e = 1) ∧
      (Sum.inr e ∈ a.val :: G.capacityPathLabels p →
        G.residual_path_adjustment p e + residual_unit_adjustment a.val e = -1) ∧
      (Sum.inl e ∉ a.val :: G.capacityPathLabels p → Sum.inr e ∉ a.val :: G.capacityPathLabels p →
        G.residual_path_adjustment p e + residual_unit_adjustment a.val e = 0)
    by_cases he : originalIndex a.val = e
    · have hnF : Sum.inl e ∉ G.capacityPathLabels p :=
        fun h => hn' (List.mem_map.mpr ⟨Sum.inl e, h, he.symm⟩)
      have hnR : Sum.inr e ∉ G.capacityPathLabels p :=
        fun h => hn' (List.mem_map.mpr ⟨Sum.inr e, h, he.symm⟩)
      have hz := old.2.2 hnF hnR
      cases ea : a.val with
      | inl e' =>
        have he' : e' = e := by simpa [ea, originalIndex] using he
        simp [he', hnF, hnR, hz, residual_unit_adjustment]
      | inr e' =>
        have he' : e' = e := by simpa [ea, originalIndex] using he
        simp [he', hnF, hnR, hz, residual_unit_adjustment]
    · have hnF : Sum.inl e ≠ a.val := fun h => he (congrArg originalIndex h.symm)
      have hnR : Sum.inr e ≠ a.val := fun h => he (congrArg originalIndex h.symm)
      have hz : residual_unit_adjustment a.val e = 0 := by
        cases ea : a.val <;> simp_all [originalIndex, residual_unit_adjustment, eq_comm]
      simpa only [List.mem_cons, hnF, hnR, false_or, hz, add_zero] using old

omit [Fintype V] in
/-- A used label loses exactly the amount sent by a shortest augmentation.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem residual_capacity_used_after_augmentation {cap f : E → ℝ} {s t : V}
    {p : G.CapacityResidualPath cap f s t} (hp : G.IsShortestAugmentingPath p)
    {a : E ⊕ E} (ha : a ∈ G.capacityPathLabels p) (r : ℝ) :
    cost_residual_capacity (fun _ => 0) cap (G.augmented_flow p r) a =
      cost_residual_capacity (fun _ => 0) cap f a - r := by
  have hswap := G.swap_not_mem_of_mem hp ha
  cases a with
  | inl e =>
    have hd := (G.residual_adjustment_of_simple p hp.1 e).1 ha
    change cap e - (f e + r * G.residual_path_adjustment p e) = cap e - f e - r
    rw [hd]
    ring
  | inr e =>
    have hd := (G.residual_adjustment_of_simple p hp.1 e).2.1 ha
    change f e + r * G.residual_path_adjustment p e - 0 = f e - 0 - r
    rw [hd]
    ring

omit [Fintype V] in
/-- An increase of a label's own residual capacity requires using its paired reverse label.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem reverse_label_used_of_capacity_increase {cap f : E → ℝ} {s t : V}
    {p : G.CapacityResidualPath cap f s t} (hp : G.IsShortestAugmentingPath p)
    {a : E ⊕ E} {r : ℝ} (hr : 0 ≤ r)
    (h : cost_residual_capacity (fun _ => 0) cap f a <
      cost_residual_capacity (fun _ => 0) cap (G.augmented_flow p r) a) :
    a.swap ∈ G.capacityPathLabels p := by
  by_contra hn
  cases a with
  | inl e =>
    have hn' : Sum.inr e ∉ G.capacityPathLabels p := hn
    have spec := G.residual_adjustment_of_simple p hp.1 e
    have hd : 0 ≤ G.residual_path_adjustment p e := by
      by_cases hm : Sum.inl e ∈ G.capacityPathLabels p
      · rw [spec.1 hm]
        norm_num
      · rw [spec.2.2 hm hn']
    change cap e - f e < cap e - (f e + r * G.residual_path_adjustment p e) at h
    linarith [mul_nonneg hr hd]
  | inr e =>
    have hn' : Sum.inl e ∉ G.capacityPathLabels p := hn
    have spec := G.residual_adjustment_of_simple p hp.1 e
    have hd : G.residual_path_adjustment p e ≤ 0 := by
      by_cases hm : Sum.inr e ∈ G.capacityPathLabels p
      · rw [spec.2.1 hm]
        norm_num
      · rw [spec.2.2 hn' hm]
    change f e - 0 < f e + r * G.residual_path_adjustment p e - 0 at h
    linarith [mul_nonpos_of_nonneg_of_nonpos hr hd]

variable [Fintype E] [DecidableEq V]

/-- The genuine shortest-path bottleneck relation with a minimum taken over actual path labels.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
def ShortestBottleneckStep (cap : E → ℝ) (s t : V) (f f' : E → ℝ) : Prop :=
  G.FeasibleFlow s t cap f ∧ ∃ (p : G.CapacityResidualPath cap f s t) (r : ℝ),
    G.IsShortestAugmentingPath p ∧ 0 < r ∧
      (∀ a ∈ G.capacityPathLabels p, r ≤ cost_residual_capacity (fun _ => 0) cap f a) ∧
      (∃ a ∈ G.capacityPathLabels p, cost_residual_capacity (fun _ => 0) cap f a = r) ∧
      f' = G.augmented_flow p r

omit [Fintype V] in
/-- Every shortest bottleneck step satisfies all original capacities and conservation.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem shortestBottleneckStep_feasible {cap f f' : E → ℝ} {s t : V}
    (h : G.ShortestBottleneckStep cap s t f f') : G.FeasibleFlow s t cap f' := by
  obtain ⟨hf, p, r, hp, hr, hbound, _, rfl⟩ := h
  refine ⟨?_, fun v hs ht => ?_⟩
  · intro e
    have spec := G.residual_adjustment_of_simple p hp.1 e
    change 0 ≤ f e + r * G.residual_path_adjustment p e ∧
        f e + r * G.residual_path_adjustment p e ≤ cap e
    by_cases hF : Sum.inl e ∈ G.capacityPathLabels p
    · have hhi : r ≤ cap e - f e := hbound _ hF
      rw [spec.1 hF]
      constructor <;> linarith [(hf.1 e).1]
    · by_cases hR : Sum.inr e ∈ G.capacityPathLabels p
      · have hlo : r ≤ f e - 0 := hbound _ hR
        rw [spec.2.1 hR]
        constructor <;> linarith [(hf.1 e).2]
      · simpa [spec.2.2 hF hR] using hf.1 e
  · have hd := (G.residual_path_adjustment_spec (fun _ => 0) p).2.2.1 v
    rw [if_neg (Ne.symm hs), if_neg (Ne.symm ht), sub_zero] at hd
    change G.divergence (fun e => f e + (r • G.residual_path_adjustment p) e) v = 0
    rw [G.divergence_add f (r • G.residual_path_adjustment p) v,
      G.divergence_smul, hd, mul_zero, add_zero, hf.2 v hs ht]

omit [Fintype V] in
/-- A nonempty residual source-to-sink path permits a real shortest bottleneck step.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem exists_shortestBottleneckStep_of_path {cap f : E → ℝ} {s t : V} (hst : s ≠ t)
    (hf : G.FeasibleFlow s t cap f) (walk : G.CapacityResidualPath cap f s t) :
    ∃ f', G.ShortestBottleneckStep cap s t f f' := by
  classical
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  obtain ⟨p, hp⟩ := G.exists_shortest_capacity_path walk
  have hn : (G.capacityPathLabels p).toFinset.Nonempty := by
    cases p with
    | nil => exact (hst rfl).elim
    | cons p a => exact ⟨a.val, by simp [capacityPathLabels]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (G.capacityPathLabels p).toFinset
    (cost_residual_capacity (fun _ => 0) cap f) hn
  have hm : a ∈ G.capacityPathLabels p := List.mem_toFinset.mp ha
  exact ⟨G.augmented_flow p _, hf, p, _, hp, (G.label_facts p a hm).1,
    fun b hb => hmin b (List.mem_toFinset.mpr hb), ⟨a, hm, rfl⟩, rfl⟩

end MathLibrary.NetworkFlow.Network
