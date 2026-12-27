import MathLibrary.Combinatorics.IntersectingFamilies.DisjointnessGraph
import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Combinatorics.SetFamily.Intersecting

/-!
# Reversing a compression to a star

We use Mathlib's UV-compression along two singletons. When the resulting star is
centered at the inserted label, each residual set has exactly one original label.
The disjointness graph propagates that label between residual sets.
-/

open scoped FinsetFamily

namespace MathLibrary.Combinatorics.IntersectingFamilies.ReverseShifting

variable {α : Type*} [DecidableEq α]

/-- Mathlib's singleton UV-compression moves a set from the removed label to the inserted
label precisely when it contains the removed label and lacks the inserted one. -/
theorem compress_singletons {i j : α} (hij : i ≠ j) (A : Finset α) :
    UV.compress ({i} : Finset α) {j} A =
      if i ∉ A ∧ j ∈ A then insert i (A.erase j) else A := by
  have eligible : (Disjoint ({i} : Finset α) A ∧ ({j} : Finset α) ≤ A) ↔
      i ∉ A ∧ j ∈ A := by
    change (Disjoint ({i} : Finset α) A ∧ ({j} : Finset α) ⊆ A) ↔ i ∉ A ∧ j ∈ A
    rw [Finset.disjoint_singleton_left, Finset.singleton_subset_iff]
  by_cases h : i ∉ A ∧ j ∈ A
  · rw [UV.compress, if_pos (eligible.mpr h), if_pos h]
    change (A ∪ {i}) \ {j} = insert i (A.erase j)
    rw [Finset.union_singleton, Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne hij]
  · rw [UV.compress, if_neg (fun he => h (eligible.mp he)), if_neg h]

private theorem disjoint_insert_labels {i j : α} {D E : Finset α}
    (hij : i ≠ j) (hiE : i ∉ E) (hjD : j ∉ D) (hDE : Disjoint D E) :
    Disjoint (insert i D) (insert j E) := by
  rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
  exact ⟨by simp [hij, hiE], hjD, hDE⟩

variable [Fintype α]

/-- The family of all `k`-sets containing the center `c`. -/
def uniform_star (k : ℕ) (c : α) : Finset (Finset α) :=
  ((Finset.univ : Finset α).powersetCard k).filter (fun A => c ∈ A)

theorem mem_uniform_star {k : ℕ} {c : α} {A : Finset α} :
    A ∈ uniform_star k c ↔ A.card = k ∧ c ∈ A := by
  simp [uniform_star, Finset.mem_powersetCard]

/-- If a singleton compression produces the inserted-label star, each residual set was
completed by exactly one of the two labels in the original family. -/
theorem residual_pair_choice {F : Finset (Finset α)} {i j : α} {k : ℕ}
    (hij : i ≠ j) (hk : 1 ≤ k)
    (hs : 𝓒 ({i} : Finset α) {j} F = uniform_star k i)
    {D : Finset α} (hD : D.card = k - 1) (hDi : i ∉ D) (hDj : j ∉ D) :
    insert i D ∈ F ↔ insert j D ∉ F := by
  have hiOutput : insert i D ∈ 𝓒 ({i} : Finset α) {j} F := by
    rw [hs, mem_uniform_star]
    refine ⟨?_, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hDi, hD]
    omega
  have hjMissing : insert j D ∉ 𝓒 ({i} : Finset α) {j} F := by
    simp [hs, mem_uniform_star, hij, hDi]
  have hmov : UV.compress ({i} : Finset α) {j} (insert j D) = insert i D := by
    rw [compress_singletons hij]
    simp [hij, hDi, hDj]
  constructor
  · intro hi hj
    apply hjMissing
    exact UV.mem_compression.mpr (Or.inl ⟨hj, hmov.symm ▸ hi⟩)
  · intro hj
    by_contra hi
    have hpre := UV.sup_sdiff_mem_of_mem_compression_of_notMem hiOutput hi
    have hrev : (insert i D ⊔ ({j} : Finset α)) \ {i} = insert j D := by
      change (insert i D ∪ {j}) \ {i} = insert j D
      rw [Finset.union_singleton, Finset.sdiff_singleton_eq_erase,
        Finset.erase_insert_of_ne (Ne.symm hij), Finset.erase_insert hDi]
    exact hj (hrev ▸ hpre)

/-- In an intersecting family whose compression is the inserted-label star, the original
choice of label is constant across the residual sets. -/
theorem residual_labels_agree {F : Finset (Finset α)} {i j : α} {k : ℕ}
    (hij : i ≠ j) (hk : 1 ≤ k) (hn : 2 * k < Fintype.card α)
    (hF : (F : Set (Finset α)).Intersecting)
    (hs : 𝓒 ({i} : Finset α) {j} F = uniform_star k i)
    {D E : Finset α} (hD : D.card = k - 1) (hE : E.card = k - 1)
    (hDi : i ∉ D) (hDj : j ∉ D) (hEi : i ∉ E) (hEj : j ∉ E) :
    insert i D ∈ F ↔ insert i E ∈ F := by
  by_cases hr : 0 < k - 1
  · let R := ((Finset.univ : Finset α).erase i).erase j
    let Ω := ↥R
    let lift (A : Finset Ω) : Finset α := A.map (Function.Embedding.subtype (· ∈ R))
    let small (A : Finset α) : Finset Ω := A.subtype (· ∈ R)
    have restore {A : Finset α} (hAi : i ∉ A) (hAj : j ∉ A) : lift (small A) = A := by
      apply Finset.subtype_map_of_mem
      intro x hx
      have hxi : x ≠ i := fun h => hAi (h ▸ hx)
      have hxj : x ≠ j := fun h => hAj (h ▸ hx)
      simp [R, hxi, hxj]
    have shrink_card {A : Finset α} (hAi : i ∉ A) (hAj : j ∉ A) :
        (small A).card = A.card := by
      simpa only [lift, Finset.card_map] using congrArg Finset.card (restore hAi hAj)
    have lift_i (A : Finset Ω) : i ∉ lift A :=
      Finset.notMem_map_subtype_of_not_property A (by simp [R])
    have lift_j (A : Finset Ω) : j ∉ lift A :=
      Finset.notMem_map_subtype_of_not_property A (by simp [R])
    have hR : Fintype.card Ω = Fintype.card α - 2 := by
      have hj : j ∈ (Finset.univ : Finset α).erase i := by simp [Ne.symm hij]
      rw [Fintype.card_coe]
      change (((Finset.univ : Finset α).erase i).erase j).card = _
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ]
      omega
    let V := {A : Finset Ω // A.card = k - 1}
    let G := disjointness_graph Ω (k - 1) hr
    let label (A : V) := insert i (lift A.val) ∈ F
    have hConn : G.Connected := disjointness_graph_connected hr (by omega)
    have same_on_edge {A B : V} (hadj : G.Adj A B) : label A ↔ label B := by
      have hAB : Disjoint (lift A.val) (lift B.val) := (Finset.disjoint_map _).mpr hadj
      have hAcard : (lift A.val).card = k - 1 := by simpa only [lift, Finset.card_map] using A.property
      have hBcard : (lift B.val).card = k - 1 := by simpa only [lift, Finset.card_map] using B.property
      change insert i (lift A.val) ∈ F ↔ insert i (lift B.val) ∈ F
      constructor
      · intro ha
        apply (residual_pair_choice hij hk hs hBcard (lift_i _) (lift_j _)).mpr
        intro hb
        exact hF ha hb (disjoint_insert_labels hij (lift_i _) (lift_j _) hAB)
      · intro hb
        apply (residual_pair_choice hij hk hs hAcard (lift_i _) (lift_j _)).mpr
        intro ha
        exact hF hb ha (disjoint_insert_labels hij (lift_i _) (lift_j _) hAB.symm)
    have same_on_walk {A B : V} (p : G.Walk A B) : label A ↔ label B := by
      induction p with
      | nil => rfl
      | cons adj _ ih => exact (same_on_edge adj).trans ih
    let d : V := ⟨small D, (shrink_card hDi hDj).trans hD⟩
    let e : V := ⟨small E, (shrink_card hEi hEj).trans hE⟩
    obtain ⟨walk⟩ := hConn.preconnected d e
    have h := same_on_walk walk
    change insert i (lift (small D)) ∈ F ↔ insert i (lift (small E)) ∈ F at h
    simpa only [restore hDi hDj, restore hEi hEj] using h
  · have hd : D = ∅ := Finset.card_eq_zero.mp (by omega)
    have he : E = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hd, he]

/-- If a singleton compression of an intersecting uniform family is a star and the
ground set has more than twice the uniform size, the original family is a star. -/
theorem star_of_singleton_compression {F : Finset (Finset α)} {i j c : α} {k : ℕ}
    (hij : i ≠ j) (hk : 1 ≤ k) (hn : 2 * k < Fintype.card α)
    (hUniform : ∀ A ∈ F, A.card = k) (hF : (F : Set (Finset α)).Intersecting)
    (hs : 𝓒 ({i} : Finset α) {j} F = uniform_star k c) :
    ∃ d : α, F = uniform_star k d := by
  have shifted_center (A : Finset α) (hA : A ∈ F) :
      c ∈ UV.compress ({i} : Finset α) {j} A := by
    have hmem : UV.compress ({i} : Finset α) {j} A ∈ 𝓒 ({i} : Finset α) {j} F :=
      UV.compress_mem_compression hA
    rw [hs] at hmem
    exact (mem_uniform_star.mp hmem).2
  have finish (h : ∀ A ∈ F, c ∈ A) : F = uniform_star k c := by
    apply Finset.eq_of_subset_of_card_le
    · intro A hA
      exact mem_uniform_star.mpr ⟨hUniform A hA, h A hA⟩
    · rw [← hs, UV.card_compression]
  by_cases hci : c = i
  · subst c
    have has_label (A : Finset α) (hA : A ∈ F) : i ∈ A ∨ j ∈ A := by
      by_contra! h
      simpa [compress_singletons hij, h.1, h.2] using shifted_center A hA
    by_cases hi : ∃ D : Finset α, D.card = k - 1 ∧ i ∉ D ∧ j ∉ D ∧ insert i D ∈ F
    · obtain ⟨D, hD, hDi, hDj, hDF⟩ := hi
      refine ⟨i, finish ?_⟩
      intro A hA
      by_contra hAi
      have hAj : j ∈ A := (has_label A hA).resolve_left hAi
      let E := A.erase j
      have hE : E.card = k - 1 := by
        change (A.erase j).card = k - 1
        rw [Finset.card_erase_of_mem hAj, hUniform A hA]
      have hEi : i ∉ E := fun h => hAi (Finset.mem_of_mem_erase h)
      have hEj : j ∉ E := by simp [E]
      have hEF : insert i E ∈ F :=
        (residual_labels_agree hij hk hn hF hs hD hE hDi hDj hEi hEj).mp hDF
      apply (residual_pair_choice hij hk hs hE hEi hEj).mp hEF
      change insert j (A.erase j) ∈ F
      rwa [Finset.insert_erase hAj]
    · refine ⟨j, le_antisymm ?_ ?_⟩
      · intro A hA
        apply mem_uniform_star.mpr
        refine ⟨hUniform A hA, ?_⟩
        by_contra hAj
        have hAi : i ∈ A := (has_label A hA).resolve_right hAj
        let D := A.erase i
        have hD : D.card = k - 1 := by
          change (A.erase i).card = k - 1
          rw [Finset.card_erase_of_mem hAi, hUniform A hA]
        have hDi : i ∉ D := by simp [D]
        have hDj : j ∉ D := fun h => hAj (Finset.mem_of_mem_erase h)
        apply hi
        refine ⟨D, hD, hDi, hDj, ?_⟩
        change insert i (A.erase i) ∈ F
        rwa [Finset.insert_erase hAi]
      · intro A hA
        obtain ⟨hAcard, hAj⟩ := mem_uniform_star.mp hA
        by_cases hAi : i ∈ A
        · have hO : A ∈ 𝓒 ({i} : Finset α) {j} F := hs.symm ▸ mem_uniform_star.mpr ⟨hAcard, hAi⟩
          by_contra hNA
          exact (Finset.disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem hO hNA)) hAj
        · let D := A.erase j
          have hD : D.card = k - 1 := by
            change (A.erase j).card = k - 1
            rw [Finset.card_erase_of_mem hAj, hAcard]
          have hDi : i ∉ D := fun h => hAi (Finset.mem_of_mem_erase h)
          have hDj : j ∉ D := by simp [D]
          have hjIn : insert j D ∈ F := by
            by_contra h
            exact hi ⟨D, hD, hDi, hDj, (residual_pair_choice hij hk hs hD hDi hDj).mpr h⟩
          change insert j (A.erase j) ∈ F at hjIn
          rwa [Finset.insert_erase hAj] at hjIn
  · refine ⟨c, finish ?_⟩
    intro A hA
    have h := shifted_center A hA
    rw [compress_singletons hij] at h
    by_cases hcj : c = j
    · subst c
      split_ifs at h
      · simp [Ne.symm hij] at h
      · exact h
    · split_ifs at h
      · simpa [hci, hcj] using h
      · exact h

end MathLibrary.Combinatorics.IntersectingFamilies.ReverseShifting
