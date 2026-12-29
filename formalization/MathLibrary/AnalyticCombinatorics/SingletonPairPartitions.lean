import MathLibrary.AnalyticCombinatorics.StirlingPartitions
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators

/-- Exactly one structure on a genuine r-element label type, none otherwise. 
Math Workspace anchor: h-315cfa5402c9aeb7
-/
noncomputable def exactSizeLabelledClass (r : ℕ) : LabelledClass where
  obj α := PLift (Nat.card α = r)
  finite _ := Finite.of_subsingleton
  relabel e := {
    toFun := fun a => ⟨(Nat.card_congr e).symm.trans a.down⟩
    invFun := fun b => ⟨(Nat.card_congr e).trans b.down⟩
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  relabel_refl _ := Equiv.ext (fun _ => Subsingleton.elim _ _)
  relabel_trans _ _ := Equiv.ext (fun _ => Subsingleton.elim _ _)

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem exactSizeLabelled_count (r n : ℕ) :
    (exactSizeLabelledClass r).count n = if n=r then 1 else 0 := by
  by_cases h : n=r
  · letI : Nonempty (PLift (Nat.card (Fin n) = r)) := ⟨⟨(Nat.card_fin n).trans h⟩⟩
    rw [if_pos h]
    change Nat.card (PLift (Nat.card (Fin n) = r)) = 1
    exact Nat.card_unique
  · letI : IsEmpty (PLift (Nat.card (Fin n) = r)) :=
      ⟨fun x => h ((Nat.card_fin n).symm.trans x.down)⟩
    rw [if_neg h]
    change Nat.card (PLift (Nat.card (Fin n) = r)) = 0
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem exactSizeLabelled_egf (r : ℕ) :
    (exactSizeLabelledClass r).egf =
      PowerSeries.C ((r.factorial : ℚ)⁻¹) * PowerSeries.X ^ r := by
  apply PowerSeries.ext
  intro n
  rw [LabelledClass.egf, countEGF_coeff, exactSizeLabelled_count, PowerSeries.coeff_C_mul_X_pow]
  by_cases h : n=r <;> simp [h, one_div]

/-- Genuine partitions of the supplied label subset into exactly j pairs. -/
def PairOnlyPartition {α : Type} [DecidableEq α] (s : Finset α) (j : ℕ) : Type :=
  {p : PartitionsOfSize s j // ∀ t ∈ p.val.parts, t.card = 2}

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
noncomputable def pairOnlyDecorationEquiv {α : Type} [DecidableEq α] (s : Finset α) (j : ℕ) :
    UnorderedDecorated (exactSizeLabelledClass 2) s j ≃ PairOnlyPartition s j where
  toFun p := ⟨p.1, fun t ht => by
    have h := (p.2 ⟨t,ht⟩).down
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h⟩
  invFun p := ⟨p.val, fun t => ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, p.property _ t.property]⟩⟩
  left_inv p := by
    rcases p with ⟨p,d⟩
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    letI (β : Type) : Subsingleton ((exactSizeLabelledClass 2).obj β) := by
      change Subsingleton (PLift (Nat.card β = 2))
      infer_instance
    apply Subsingleton.elim
  right_inv _ := rfl

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem pairOnly_size {α : Type} [DecidableEq α] {s : Finset α} {j : ℕ}
    (p : PairOnlyPartition s j) : s.card = 2*j := by
  calc
    s.card = ∑ t ∈ p.val.val.parts, t.card := p.val.val.sum_card_parts.symm
    _ = ∑ t ∈ p.val.val.parts, 2 := Finset.sum_congr rfl p.property
    _ = 2*j := by simp [p.val.property, mul_comm]

noncomputable def purePairCount (m j : ℕ) : ℕ :=
  Nat.card (PairOnlyPartition (univ : Finset (Fin m)) j)

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem purePairCount_actual {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (j : ℕ) : Nat.card (PairOnlyPartition s j) = purePairCount s.card j := by
  rw [← Nat.card_congr (pairOnlyDecorationEquiv _ _), purePairCount,
    ← Nat.card_congr (pairOnlyDecorationEquiv _ _)]
  rw [unorderedDecorated_card_label_invariant _ (by rw [exactSizeLabelled_count]; decide) s j,
    unorderedBlockCount]

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem purePairCount_egf (j : ℕ) :
    countEGF (fun m => purePairCount m j) =
      PowerSeries.C ((2 : ℚ)^j * (j.factorial : ℚ))⁻¹ * PowerSeries.X^(2*j) := by
  -- Express the scalar reciprocal inside the constant map rather than
  -- taking the inverse of a general series.
  have h : (fun m => purePairCount m j) =
      unorderedBlockCount (exactSizeLabelledClass 2) j := by
    funext m
    exact (Nat.card_congr (pairOnlyDecorationEquiv _ _)).symm
  rw [h, unorderedBlock_egf _ (by rw [exactSizeLabelled_count]; decide), exactSizeLabelled_egf,
    mul_pow, ← pow_mul, ← map_pow]
  have hf : (2 : ℕ).factorial = 2 := rfl
  rw [hf, Nat.cast_ofNat, inv_pow]
  calc
    _ = PowerSeries.C ((2 : ℚ)^j)⁻¹ * PowerSeries.C ((j.factorial : ℚ)⁻¹) *
          PowerSeries.X ^ (2*j) := by ring
    _ = _ := by
      rw [← map_mul, mul_inv_rev, mul_comm ((2 : ℚ)^j)⁻¹]

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem purePairCount_normalized (m j : ℕ) :
    (purePairCount m j : ℚ) / (m.factorial : ℚ) =
      if m = 2*j then ((2 : ℚ)^j * (j.factorial : ℚ))⁻¹ else 0 := by
  have h := congrArg (PowerSeries.coeff m) (purePairCount_egf j)
  rw [countEGF_coeff, PowerSeries.coeff_C_mul_X_pow] at h
  exact h

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem purePairCount_zero {m j : ℕ} (hm : m ≠ 2*j) : purePairCount m j = 0 := by
  have h := purePairCount_normalized m j
  rw [if_neg hm] at h
  have hden : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hden)

/-- The actual singleton/pair partitions marked by their exact number of
two-label blocks. -/
def SingletonPairPartition {α : Type} [DecidableEq α] (s : Finset α) (j : ℕ) : Type :=
  {p : Finpartition s // (∀ t ∈ p.parts, t.card = 1 ∨ t.card = 2) ∧
    (p.parts.filter (fun t => t.card = 2)).card = j}

/-- First choose the actual labels used in pairs, then partition those
labels into actual pairs; the other labels have forced singleton blocks. -/
def PairSubsetStructure {α : Type} [DecidableEq α] (s : Finset α) (j : ℕ) : Type :=
  Σ t : {t : Finset α // t ⊆ s}, PairOnlyPartition t.val j

/-- Restrict the given genuine partition to its actual two-element blocks. 
Math Workspace anchor: h-315cfa5402c9aeb7
-/
def pairsFromSingletonPair {α : Type} [DecidableEq α] {s : Finset α} {j : ℕ}
    (p : SingletonPairPartition s j) : PairSubsetStructure s j := by
  let B := p.val.parts.filter (fun t => t.card = 2)
  let t := B.biUnion id
  have hB : B ⊆ p.val.parts := filter_subset _ _
  have ht : t ⊆ s := biUnion_subset.mpr (fun b hb => p.val.subset (hB hb))
  let P : Finpartition t :=
    p.val.ofSubset hB (Finset.sup_eq_biUnion _ _)
  exact ⟨⟨t,ht⟩, ⟨⟨P, p.property.2⟩, fun b hb => (mem_filter.mp hb).2⟩⟩

/-- Extend an actual partition of the pair labels by singleton blocks on the
exact complementary label subset. 
Math Workspace anchor: h-315cfa5402c9aeb7
-/
def singletonPairFromPairs {α : Type} [DecidableEq α] {s : Finset α} {j : ℕ}
    (u : PairSubsetStructure s j) : SingletonPairPartition s j := by
  let t := u.1.val
  let P := u.2.val.val
  let B := P.parts ∪ (s \ t).image singleton
  have hsub : ∀ b ∈ B, b ⊆ s := by
    intro b hb
    rcases mem_union.mp hb with hpair | hsingle
    · exact (P.subset hpair).trans u.1.property
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hsingle
      exact singleton_subset_iff.mpr (mem_sdiff.mp hx).1
  have huniq : ∀ x ∈ s, ∃! b, b ∈ B ∧ x ∈ b := by
    intro x hx
    by_cases ht : x ∈ t
    · obtain ⟨b,⟨hb,hxb⟩,hu⟩ := P.existsUnique_mem ht
      refine ⟨b, ⟨mem_union_left _ hb,hxb⟩, ?_⟩
      rintro c ⟨hc,hxc⟩
      rcases mem_union.mp hc with hp | hs
      · exact hu c ⟨hp,hxc⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
        have hxy := mem_singleton.mp hxc
        exact False.elim ((mem_sdiff.mp hy).2 (hxy ▸ ht))
    · refine ⟨{x},⟨mem_union_right _ (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,ht⟩,rfl⟩),
        mem_singleton_self _⟩, ?_⟩
      rintro c ⟨hc,hxc⟩
      rcases mem_union.mp hc with hp | hs
      · exact False.elim (ht (P.subset hp hxc))
      · obtain ⟨y,_,rfl⟩ := mem_image.mp hs
        rw [mem_singleton.mp hxc]
  have hne : ∅ ∉ B := by
    intro h
    rcases mem_union.mp h with hp | hs
    · exact P.empty_notMem_parts hp
    · obtain ⟨x,_,he⟩ := mem_image.mp hs
      exact singleton_ne_empty x he
  let Q := Finpartition.ofExistsUnique B hsub huniq hne
  refine ⟨Q, ?_, ?_⟩
  · intro b hb
    rcases mem_union.mp hb with hp | hs
    · exact Or.inr (u.2.property b hp)
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hs
      exact Or.inl (card_singleton x)
  · have hf : Q.parts.filter (fun b => b.card=2) = P.parts := by
      ext b
      change b ∈ B.filter (fun b => b.card=2) ↔ b ∈ P.parts
      rw [mem_filter,mem_union]
      constructor
      · rintro ⟨hp|hs,hc⟩
        · exact hp
        · obtain ⟨x,_,rfl⟩ := mem_image.mp hs
          simp at hc
      · intro hp
        exact ⟨Or.inl hp,u.2.property b hp⟩
    rw [hf]
    exact u.2.val.property


/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPairFromPairs_parts {α : Type} [DecidableEq α] {s : Finset α} {j : ℕ}
    (u : PairSubsetStructure s j) :
    (singletonPairFromPairs u).val.parts =
      u.2.val.val.parts ∪ (s \ u.1.val).image singleton := rfl

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPairFromPairs_pairs {α : Type} [DecidableEq α] {s : Finset α} {j : ℕ}
    (u : PairSubsetStructure s j) :
    (singletonPairFromPairs u).val.parts.filter (fun b => b.card=2) = u.2.val.val.parts := by
  rw [singletonPairFromPairs_parts]
  ext b
  rw [mem_filter,mem_union]
  constructor
  · rintro ⟨hp|hs,hc⟩
    · exact hp
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hs
      simp at hc
  · intro hp
    exact ⟨Or.inl hp,u.2.property b hp⟩

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem pairs_then_singletons {α : Type} [DecidableEq α] {s : Finset α} {j : ℕ}
    (p : SingletonPairPartition s j) :
    singletonPairFromPairs (pairsFromSingletonPair p) = p := by
  apply Subtype.ext
  apply Finpartition.ext
  rw [singletonPairFromPairs_parts]
  let B := p.val.parts.filter (fun t => t.card=2)
  change B ∪ (s \ B.biUnion id).image singleton = p.val.parts
  ext b
  constructor
  · intro hb
    rcases mem_union.mp hb with hpair | hsingle
    · exact (mem_filter.mp hpair).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hsingle
      obtain ⟨c,hc,hxc⟩ := p.val.exists_mem (mem_sdiff.mp hx).1
      rcases p.property.1 c hc with hc1 | hc2
      · obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp hc1
        have he := mem_singleton.mp hxc
        exact he.symm ▸ hc
      · have hm : x ∈ B.biUnion id := mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨hc,hc2⟩,hxc⟩
        exact False.elim ((mem_sdiff.mp hx).2 hm)
  · intro hb
    rcases p.property.1 b hb with hb1 | hb2
    · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hb1
      refine mem_union_right _ (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨p.val.subset hb (mem_singleton_self _),?_⟩,rfl⟩)
      intro h
      obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp h
      have he := p.val.eq_of_mem_parts (mem_filter.mp hc).1 hb hxc (mem_singleton_self _)
      exact (by simpa [he] using (mem_filter.mp hc).2)
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,hb2⟩)

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem PairSubsetStructure.ext_parts {α : Type} [DecidableEq α] {s : Finset α} {j : ℕ}
    (u v : PairSubsetStructure s j) (ht : u.1.val = v.1.val)
    (hp : u.2.val.val.parts = v.2.val.val.parts) : u = v := by
  rcases u with ⟨⟨t,ht1⟩,⟨⟨P,hP⟩,hpair⟩⟩
  rcases v with ⟨⟨t',ht2⟩,⟨⟨Q,hQ⟩,hpair'⟩⟩
  change t=t' at ht
  subst t'
  have he : P=Q := Finpartition.ext hp
  subst Q
  rfl

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletons_then_pairs {α : Type} [DecidableEq α] {s : Finset α} {j : ℕ}
    (u : PairSubsetStructure s j) :
    pairsFromSingletonPair (singletonPairFromPairs u) = u := by
  have hp := singletonPairFromPairs_pairs u
  apply PairSubsetStructure.ext_parts
  · change ((singletonPairFromPairs u).val.parts.filter (fun b => b.card=2)).biUnion id = u.1.val
    rw [hp, u.2.val.val.biUnion_parts]
  · exact hp

/-- The exact genuine decomposition of a singleton/pair partition:
take its actual pair-label subset and the actual pair partition on it. 
Math Workspace anchor: h-315cfa5402c9aeb7
-/
def singletonPairSubsetEquiv {α : Type} [DecidableEq α] (s : Finset α) (j : ℕ) :
    SingletonPairPartition s j ≃ PairSubsetStructure s j where
  toFun := pairsFromSingletonPair
  invFun := singletonPairFromPairs
  left_inv := pairs_then_singletons
  right_inv := singletons_then_pairs

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPairCount_actual_size {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (j : ℕ) :
    Nat.card (SingletonPairPartition s j) =
      s.card.choose (2*j) * purePairCount (2*j) j := by
  classical
  letI (t : {t : Finset α // t ⊆ s}) :
      Fintype (PairOnlyPartition t.val j) := by
    unfold PairOnlyPartition PartitionsOfSize
    infer_instance
  rw [Nat.card_congr (singletonPairSubsetEquiv _ _)]
  change Nat.card (Σ t : {t : Finset α // t ⊆ s}, PairOnlyPartition t.val j) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, purePairCount_actual]
  rw [← Finset.sum_subtype s.powerset (fun t => mem_powerset) (fun t => purePairCount t.card j)]
  calc
    _ = ∑ t ∈ s.powerset, if t.card=2*j then purePairCount t.card j else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t.card = 2*j
      · simp [h]
      · rw [if_neg h, purePairCount_zero h]
    _ = ∑ t ∈ s.powersetCard (2*j), purePairCount t.card j := by
      rw [← Finset.sum_filter]
      congr 1
      ext t
      simp
    _ = _ := by
      rw [Finset.sum_powersetCard (f := fun m => purePairCount m j), nsmul_eq_mul]
      simp

noncomputable def singletonPairCount (n j : ℕ) : ℕ :=
  Nat.card (SingletonPairPartition (univ : Finset (Fin n)) j)

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPairCount_choose (n j : ℕ) :
    singletonPairCount n j = n.choose (2*j) * purePairCount (2*j) j := by
  simpa only [singletonPairCount, card_univ, Fintype.card_fin] using
    singletonPairCount_actual_size (univ : Finset (Fin n)) j

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPairCount_above (n j : ℕ) (h : n < 2*j) :
    singletonPairCount n j = 0 := by
  rw [singletonPairCount_choose, Nat.choose_eq_zero_of_lt h, zero_mul]

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPairCount_exact (n j : ℕ) (h : 2*j ≤ n) :
    (singletonPairCount n j : ℚ) =
      (n.factorial : ℚ) / (((n-2*j).factorial : ℚ) * 2^j * (j.factorial : ℚ)) := by
  rw [singletonPairCount_choose, Nat.cast_mul]
  have hp := purePairCount_normalized (2*j) j
  rw [if_pos rfl] at hp
  have hchoose : (n.choose (2*j) : ℚ) * ((2*j).factorial : ℚ) * ((n-2*j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h₁ : ((2*j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₂ : ((n-2*j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₃ : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp' : (purePairCount (2*j) j : ℚ) =
      ((2*j).factorial : ℚ) / ((2 : ℚ)^j * (j.factorial : ℚ)) := by
    field_simp at hp ⊢
    exact hp
  rw [hp']
  field_simp
  exact hchoose


/-- The block series z+u z²/2: the polynomial coefficient ring represents
the independent mark u, while the power series variable is z. -/
noncomputable def singletonPairArgument : PowerSeries (Polynomial ℚ) :=
  PowerSeries.X + PowerSeries.C (Polynomial.monomial 1 (1/2 : ℚ)) * PowerSeries.X^2

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPairArgument_const_zero : singletonPairArgument.constantCoeff = 0 := by
  simp [singletonPairArgument]

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPairArgument_pow (k : ℕ) :
    singletonPairArgument^k =
      ∑ j ∈ range (k+1), PowerSeries.C (Polynomial.monomial j
        ((k.choose j : ℚ) * (1/2 : ℚ)^j)) * PowerSeries.X^(k+j) := by
  rw [singletonPairArgument, show (PowerSeries.X : PowerSeries (Polynomial ℚ)) +
      PowerSeries.C (Polynomial.monomial 1 (1/2 : ℚ)) * PowerSeries.X^2 =
      PowerSeries.C (Polynomial.monomial 1 (1/2 : ℚ)) * PowerSeries.X^2 +
        PowerSeries.X by ring, add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : 2*j + (k-j) = k+j := by omega
  rw [mul_pow, ← map_pow, Polynomial.monomial_pow, one_mul, ← pow_mul]
  have hcast : (k.choose j : PowerSeries (Polynomial ℚ)) =
      PowerSeries.C (Polynomial.C (k.choose j : ℚ)) := by simp
  rw [hcast]
  calc
    _ = (PowerSeries.C (Polynomial.C (k.choose j : ℚ)) *
      PowerSeries.C (Polynomial.monomial j ((1/2 : ℚ)^j))) *
        (PowerSeries.X^(2*j) * PowerSeries.X^(k-j)) := by ring
    _ = _ := by
      rw [← map_mul, Polynomial.C_mul_monomial, ← pow_add, he]

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPairArgument_pow_coeff (n k j : ℕ) :
    (PowerSeries.coeff n (singletonPairArgument ^ k)).coeff j =
      if j ≤ k ∧ n = k+j then (k.choose j : ℚ) * (1/2 : ℚ)^j else 0 := by
  rw [singletonPairArgument_pow, map_sum, Polynomial.finset_sum_coeff]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  by_cases h : j ∈ range (k+1)
  · rw [Finset.sum_eq_single_of_mem j h]
    · have hj : j ≤ k := Nat.le_of_lt_succ (mem_range.mp h)
      by_cases hn : n = k+j <;> simp [hj,hn]
    · intro l _ hl
      by_cases hn : n = k+l <;> simp [hn,Polynomial.coeff_monomial,hl]
  · have hj : ¬ j ≤ k := by simpa using h
    rw [if_neg (fun hh => hj hh.1)]
    apply Finset.sum_eq_zero
    intro l hl
    have hlj : l ≠ j := fun he => h (he ▸ hl)
    by_cases hn : n = k+l <;> simp [hn,Polynomial.coeff_monomial,hlj]

/-- The actual marked count in degree (n,j), normalized by n!. 
Math Workspace anchor: h-315cfa5402c9aeb7
-/
theorem singletonPairCount_normalized (n j : ℕ) :
    (singletonPairCount n j : ℚ) / (n.factorial : ℚ) =
      if 2*j ≤ n then (((n-2*j).factorial : ℚ) * 2^j * (j.factorial : ℚ))⁻¹ else 0 := by
  by_cases h : 2*j ≤ n
  · rw [if_pos h, singletonPairCount_exact n j h]
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  · rw [if_neg h, singletonPairCount_above n j (Nat.lt_of_not_ge h)]
    simp

/-- Substitution of the genuine block series into Mathlib's actual exp has
the exact coefficient prescribed by the true count of the partitions. 
Math Workspace anchor: h-315cfa5402c9aeb7
-/
theorem singletonPair_exp_coeff (n j : ℕ) :
    (PowerSeries.coeff n ((PowerSeries.exp ℚ).subst singletonPairArgument)).coeff j =
      if 2*j ≤ n then (((n-2*j).factorial : ℚ) * 2^j * (j.factorial : ℚ))⁻¹ else 0 := by
  have hs : PowerSeries.HasSubst singletonPairArgument :=
    PowerSeries.HasSubst.of_constantCoeff_zero singletonPairArgument_const_zero
  rw [PowerSeries.coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset (s := range (n+1)) _ (by
    intro k hk
    simp only [mem_coe, mem_range]
    by_contra hn
    have hnk : n < k := by omega
    have hz : PowerSeries.coeff n (singletonPairArgument ^ k) = 0 :=
      PowerSeries.coeff_of_lt_order n
        ((ENat.coe_lt_coe.mpr hnk).trans_le
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k singletonPairArgument_const_zero))
    exact hk (by dsimp only; rw [hz,smul_zero]))]
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_smul, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
    singletonPairArgument_pow_coeff, smul_eq_mul]
  by_cases hj : 2*j ≤ n
  · have hn : n-j ∈ range (n+1) := mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem (n-j) hn]
    · have hj' : j ≤ n-j := by omega
      have hn' : n = n-j+j := by omega
      rw [if_pos ⟨hj',hn'⟩, if_pos hj]
      have hc : ((n-j).choose j : ℚ) * (j.factorial : ℚ) * ((n-2*j).factorial : ℚ) =
          ((n-j).factorial : ℚ) := by
        have hh := Nat.choose_mul_factorial_mul_factorial (n := n-j) hj'
        rw [show n-j-j = n-2*j by omega] at hh
        exact_mod_cast hh
      have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnf : ((n-j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmf : ((n-2*j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [one_div (2 : ℚ), inv_pow]
      field_simp
      linear_combination hc
    · intro k _ hk
      rw [if_neg (by omega : ¬(j ≤ k ∧ n = k+j)), mul_zero]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega : ¬(j ≤ k ∧ n = k+j)), mul_zero]

/-- Math Workspace anchor: h-315cfa5402c9aeb7 -/
theorem singletonPair_marked_egf :
    markedBlockSeries (fun j n => singletonPairCount n j) =
      (PowerSeries.exp ℚ).subst singletonPairArgument := by
  apply PowerSeries.ext
  intro n
  apply Polynomial.ext
  intro j
  rw [singletonPair_exp_coeff, markedBlockSeries_coeff]
  by_cases h : j ≤ n
  · rw [if_pos h, singletonPairCount_normalized]
  · rw [if_neg h, if_neg (by omega : ¬ 2*j ≤ n)]

/-- The exact extraction in the source, including the absent coefficients
when more labels would be needed than exist. 
Math Workspace anchor: h-315cfa5402c9aeb7
-/
theorem singletonPair_marked_extract (n j : ℕ) :
    (n.factorial : ℚ) *
      (PowerSeries.coeff n ((PowerSeries.exp ℚ).subst singletonPairArgument)).coeff j =
      (singletonPairCount n j : ℚ) := by
  rw [singletonPair_exp_coeff, ← singletonPairCount_normalized]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

end MathLibrary.AnalyticCombinatorics
