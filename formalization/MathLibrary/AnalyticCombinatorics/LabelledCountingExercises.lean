import MathLibrary.AnalyticCombinatorics.StirlingPartitions
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators

/-- An actual surjection on finite label sets. -/
def Surjections (n k : ℕ) : Type := {f : Fin n → Fin k // Function.Surjective f}

noncomputable def surjectionCount (n k : ℕ) : ℕ := Nat.card (Surjections n k)

/-- Actual nonempty fibres indexed by the target labels. -/
def surjectionFibres (n k : ℕ) (f : Surjections n k) :
    IndexedBlocks (univ : Finset (Fin n)) k := by
  classical
  refine ⟨fun i => univ.filter (fun x => f.val x = i), ?_, ?_, ?_⟩
  · intro i
    exact subset_univ _
  · intro x _
    refine ⟨f.val x, by simp, ?_⟩
    intro j hj
    exact (mem_filter.mp hj).2.symm
  · intro i
    obtain ⟨x,hx⟩ := f.property i
    exact ⟨x, by simp [hx]⟩

/-- The inverse of actual taking-fibres sends a label to the unique block
index that contains it. The two constructions are equivalent, including
an empty domain and empty codomain. 
Math Workspace anchor: h-1eca87cec680d611
-/
noncomputable def surjectionFibresEquiv (n k : ℕ) :
    Surjections n k ≃ IndexedBlocks (univ : Finset (Fin n)) k :=
  Equiv.ofBijective (surjectionFibres n k) (by
    classical
    constructor
    · intro f g h
      apply Subtype.ext
      funext x
      have hm : x ∈ (surjectionFibres n k f).val (f.val x) := by simp [surjectionFibres]
      rw [h] at hm
      exact (mem_filter.mp hm).2.symm
    · intro p
      let f : Fin n → Fin k := fun x => Classical.choose (p.property.2.1 x (mem_univ _))
      have hf (x : Fin n) : x ∈ p.val (f x) :=
        (Classical.choose_spec (p.property.2.1 x (mem_univ _))).1
      have hs : Function.Surjective f := by
        intro i
        obtain ⟨x,hx⟩ := p.property.2.2 i
        exact ⟨x, (p.property.2.1 x (mem_univ _)).unique (hf x) hx⟩
      refine ⟨⟨f,hs⟩, Subtype.ext ?_⟩
      funext i
      ext x
      change x ∈ univ.filter (fun y => f y = i) ↔ x ∈ p.val i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        exact h ▸ hf x
      · intro h
        exact (p.property.2.1 x (mem_univ _)).unique (hf x) h)

/-- The actual indexed nonempty blocks carry exactly one choice of decoration
by the one-block class; this equivalence does not change any block labels. 
Math Workspace anchor: h-1eca87cec680d611
-/
def orderedOneBlockEquiv {α : Type} (s : Finset α) (k : ℕ) :
    OrderedDecorated oneNonemptyBlockClass s k ≃ IndexedBlocks s k where
  toFun p := p.1
  invFun p := ⟨p, fun i => ⟨by
    obtain ⟨x,hx⟩ := p.property.2.2 i
    exact ⟨⟨x,hx⟩⟩⟩⟩
  left_inv p := by
    cases p with
    | mk p d =>
      apply Sigma.ext rfl
      apply heq_of_eq
      letI (β : Type) : Subsingleton (oneNonemptyBlockClass.obj β) := by
        change Subsingleton (PLift (Nonempty β))
        infer_instance
      apply Subsingleton.elim
  right_inv _ := rfl

/-- Math Workspace anchor: h-1eca87cec680d611 -/
theorem surjectionCount_factorial_stirling (n k : ℕ) :
    surjectionCount n k = k.factorial * partitionCount n k := by
  rw [surjectionCount, Nat.card_congr (surjectionFibresEquiv n k),
    ← Nat.card_congr (orderedOneBlockEquiv _ _)]
  change orderedBlockCount oneNonemptyBlockClass k n = _
  rw [ordered_unordered_count, ← partitionCount_eq_unordered]

/-- The forbidden event for target label i is that i has no preimage. -/
noncomputable def missingTarget (n k : ℕ) (i : Fin k) : Finset (Fin n → Fin k) := by
  classical
  exact univ.filter fun f => ∀ x, f x ≠ i

/-- Math Workspace anchor: h-1eca87cec680d611 -/
theorem mem_missingTarget (n k : ℕ) (i : Fin k) (f : Fin n → Fin k) :
    f ∈ missingTarget n k i ↔ ∀ x, f x ≠ i := by
  simp [missingTarget]

/-- Math Workspace anchor: h-1eca87cec680d611 -/
theorem intersection_missing_card (n k : ℕ) (t : Finset (Fin k)) :
    (t.inf (missingTarget n k)).card = (k - t.card)^n := by
  classical
  have e : ↥(t.inf (missingTarget n k)) ≃ (Fin n → ↥tᶜ) := {
    toFun := fun f x => ⟨f.val x, mem_compl.mpr (by
      intro hx
      exact (mem_missingTarget n k _ f.val).mp (mem_inf.mp f.property _ hx) x rfl)⟩
    invFun := fun g => ⟨fun x => (g x).val, by
      apply mem_inf.mpr
      intro i hi
      apply (mem_missingTarget n k i _).mpr
      intro x hx
      exact (mem_compl.mp (g x).property) (hx.symm ▸ hi)⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => funext fun _ => Subtype.ext rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]

/-- Math Workspace anchor: h-1eca87cec680d611 -/
theorem surjectionCount_eq_good_card (n k : ℕ) :
    surjectionCount n k =
      ((univ : Finset (Fin k)).inf (fun i => (missingTarget n k i)ᶜ)).card := by
  classical
  unfold surjectionCount Surjections
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_inf, mem_compl, mem_missingTarget, not_forall,
    not_not, Function.Surjective, true_implies]

/-- Independent combinatorial proof: apply actual inclusion-exclusion to
the real no-preimage events, not the generating-series identity. 
Math Workspace anchor: h-1eca87cec680d611
-/
theorem surjectionCount_inclusion_exclusion (n k : ℕ) :
    (surjectionCount n k : ℤ) =
      ∑ j ∈ range (k+1), (-1 : ℤ)^j * (k.choose j : ℤ) * ((k-j : ℕ) : ℤ)^n := by
  classical
  rw [surjectionCount_eq_good_card, Finset.inclusion_exclusion_card_inf_compl]
  simp_rw [intersection_missing_card, Nat.cast_pow]
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_powersetCard (f := fun m => (-1 : ℤ)^m * ((k-m : ℕ) : ℤ)^n),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Math Workspace anchor: h-1eca87cec680d611 -/
theorem stirling_inclusion_exclusion_combinatorial (n k : ℕ) :
    ((k.factorial * partitionCount n k : ℕ) : ℤ) =
      ∑ j ∈ range (k+1), (-1 : ℤ)^j * (k.choose j : ℤ) * ((k-j : ℕ) : ℤ)^n := by
  rw [← surjectionCount_factorial_stirling]
  exact surjectionCount_inclusion_exclusion n k

/-- The independent formal EGF proof expands the genuine exp−1 power
by the binomial theorem, and uses the actual coefficients of exp^m. 
Math Workspace anchor: h-1eca87cec680d611
-/
theorem stirling_exponential_binomial (n k : ℕ) :
    ((k.factorial * partitionCount n k : ℕ) : ℤ) =
      ∑ j ∈ range (k+1), (-1 : ℤ)^j * (k.choose j : ℤ) * ((k-j : ℕ) : ℤ)^n := by
  let E := PowerSeries.exp ℚ
  have hb : (E - 1)^k = ∑ j ∈ range (k+1),
      PowerSeries.C ((-1 : ℚ)^j * (k.choose j : ℚ)) * E^(k-j) := by
    rw [show E - 1 = (-1 : PowerSeries ℚ) + E by ring, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have hp := congrArg (PowerSeries.coeff n) (partitionCount_egf k)
  rw [countEGF_coeff] at hp
  change (partitionCount n k : ℚ) / (n.factorial : ℚ) =
    PowerSeries.coeff n ((E - 1)^k * PowerSeries.C ((k.factorial : ℚ)⁻¹)) at hp
  rw [PowerSeries.coeff_mul_C, hb, map_sum] at hp
  simp only [PowerSeries.coeff_C_mul, E, PowerSeries.exp_pow_eq_rescale_exp,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply] at hp
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h : ((k.factorial * partitionCount n k : ℕ) : ℚ) =
      ∑ j ∈ range (k+1), (-1 : ℚ)^j * (k.choose j : ℚ) * ((k-j : ℕ) : ℚ)^n := by
    calc
      _ = (∑ j ∈ range (k+1), (-1 : ℚ)^j * (k.choose j : ℚ) *
            (((k-j : ℕ) : ℚ)^n * (1 / (n.factorial : ℚ)))) * (n.factorial : ℚ) := by
        rw [Nat.cast_mul]
        have heq := congrArg (fun x : ℚ => x * (n.factorial : ℚ) * (k.factorial : ℚ)) hp
        field_simp at heq ⊢
        linear_combination heq
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        field_simp
  exact_mod_cast h

/-- Math Workspace anchor: h-1eca87cec680d611 -/
theorem empty_surjection_unique : Nat.card (Surjections 0 0) = 1 := by
  let f : Surjections 0 0 := ⟨Fin.elim0, fun x => Fin.elim0 x⟩
  letI : Nonempty (Surjections 0 0) := ⟨f⟩
  letI : Subsingleton (Surjections 0 0) := ⟨fun a b => Subtype.ext (funext fun x => Fin.elim0 x)⟩
  exact Nat.card_unique

/-- Math Workspace anchor: h-1eca87cec680d611 -/
theorem stirling_empty_convention : partitionCount 0 0 = 1 ∧
    (∑ j ∈ range (0+1), (-1 : ℤ)^j * ((0 : ℕ).choose j : ℤ) *
      ((0-j : ℕ) : ℤ)^(0 : ℕ)) = 1 := by
  constructor
  · simp [partitionCount_zero_blocks]
  · norm_num

/-- Math Workspace anchor: h-1eca87cec680d611 -/
theorem stirling_five_three : partitionCount 5 3 = 25 := by
  have h := stirling_inclusion_exclusion_combinatorial 5 3
  have hs : (∑ j ∈ range (3+1), (-1 : ℤ)^j * ((3 : ℕ).choose j : ℤ) *
      ((3-j : ℕ) : ℤ)^5) = 150 := by decide
  rw [hs, Nat.cast_mul] at h
  rw [show Nat.factorial 3 = 6 by decide] at h
  norm_num at h
  omega


/-- A group of at least two distinct labels has a single unordered internal
shape; smaller label types have no such shape. 
Math Workspace anchor: h-bdfab35c20d25180
-/
def atLeastTwoLabelClass : LabelledClass where
  obj α := PLift (Nontrivial α)
  finite _ := Finite.of_subsingleton
  relabel e := {
    toFun := fun a => ⟨by
      obtain ⟨x,y,hxy⟩ := a.down.exists_pair_ne
      exact ⟨⟨e x,e y, fun h => hxy (e.injective h)⟩⟩⟩
    invFun := fun a => ⟨by
      obtain ⟨x,y,hxy⟩ := a.down.exists_pair_ne
      exact ⟨⟨e.symm x,e.symm y, fun h => hxy (e.symm.injective h)⟩⟩⟩
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  relabel_refl _ := Equiv.ext (fun _ => Subsingleton.elim _ _)
  relabel_trans _ _ := Equiv.ext (fun _ => Subsingleton.elim _ _)

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem atLeastTwoLabel_count (n : ℕ) :
    atLeastTwoLabelClass.count n = if 2 ≤ n then 1 else 0 := by
  by_cases hn : 2 ≤ n
  · letI : Nonempty (PLift (Nontrivial (Fin n))) :=
      ⟨⟨Fin.nontrivial_iff_two_le.mpr hn⟩⟩
    simp only [if_pos hn]
    change Nat.card (PLift (Nontrivial (Fin n))) = 1
    exact Nat.card_unique
  · letI : IsEmpty (PLift (Nontrivial (Fin n))) :=
      ⟨fun a => hn (Fin.nontrivial_iff_two_le.mp a.down)⟩
    simp only [if_neg hn]
    change Nat.card (PLift (Nontrivial (Fin n))) = 0
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem atLeastTwoLabel_egf :
    atLeastTwoLabelClass.egf =
      PowerSeries.exp ℚ - 1 - PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [LabelledClass.egf, countEGF_coeff, atLeastTwoLabel_count, map_sub, map_sub,
    PowerSeries.coeff_exp, PowerSeries.coeff_one, PowerSeries.coeff_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  rcases n with _ | n
  · norm_num
  rcases n with _ | n
  · norm_num
  · simp

noncomputable def colouredTwoGroupCount (n : ℕ) : ℕ :=
  labelledProductCount atLeastTwoLabelClass atLeastTwoLabelClass n

noncomputable def uncolouredTwoGroupCount (n : ℕ) : ℕ :=
  unorderedBlockCount atLeastTwoLabelClass 2 n

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem colouredTwoGroup_egf :
    countEGF colouredTwoGroupCount =
      (PowerSeries.exp ℚ - 1 - PowerSeries.X)^2 := by
  change countEGF (labelledProductCount atLeastTwoLabelClass atLeastTwoLabelClass) = _
  rw [orderedLabelledProduct_egf, atLeastTwoLabel_egf, pow_two]

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem uncolouredTwoGroup_egf :
    countEGF uncolouredTwoGroupCount =
      (PowerSeries.exp ℚ - 1 - PowerSeries.X)^2 * PowerSeries.C (1/2 : ℚ) := by
  change countEGF (unorderedBlockCount atLeastTwoLabelClass 2) = _
  rw [unorderedBlock_egf _ (by rw [atLeastTwoLabel_count]; decide),
    atLeastTwoLabel_egf]
  norm_num

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem colouredTwoGroup_eq_indexed :
    colouredTwoGroupCount = orderedBlockCount atLeastTwoLabelClass 2 := by
  have hp : countEGF colouredTwoGroupCount = countEGF (orderedBlockCount atLeastTwoLabelClass 2) := by
    rw [colouredTwoGroup_egf, orderedBlock_egf _ (by rw [atLeastTwoLabel_count]; decide),
      atLeastTwoLabel_egf]
  funext n
  have h := congrArg (PowerSeries.coeff n) hp
  rw [countEGF_coeff, countEGF_coeff] at h
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp at h
  exact_mod_cast h

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem colouredTwoGroup_twice (n : ℕ) :
    colouredTwoGroupCount n = 2 * uncolouredTwoGroupCount n := by
  rw [colouredTwoGroup_eq_indexed, ordered_unordered_count, uncolouredTwoGroupCount]
  norm_num

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem colouredTwoGroup_binomial_sum (n : ℕ) :
    colouredTwoGroupCount n = ∑ j ∈ Ico 2 (n-1), n.choose j := by
  rw [colouredTwoGroupCount, labelledProductCount_eq]
  simp_rw [atLeastTwoLabel_count]
  calc
    _ = ∑ j ∈ range (n+1), if 2 ≤ j ∧ 2 ≤ n-j then n.choose j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp_all
    _ = ∑ j ∈ (range (n+1)).filter (fun j => 2 ≤ j ∧ 2 ≤ n-j), n.choose j :=
      (Finset.sum_filter _ _).symm
    _ = _ := by
      congr 1
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      omega

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem twoGroup_small (n : ℕ) (hn : n < 4) :
    colouredTwoGroupCount n = 0 ∧ uncolouredTwoGroupCount n = 0 := by
  have h : colouredTwoGroupCount n = 0 := by
    rw [colouredTwoGroup_binomial_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [mem_Ico] at hj
    omega
  have ht := colouredTwoGroup_twice n
  exact ⟨h, by omega⟩

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem colouredTwoGroup_plus_excluded (n : ℕ) (hn : 4 ≤ n) :
    colouredTwoGroupCount n + 2 + 2*n = 2^n := by
  have hsum := Nat.sum_range_choose n
  have hn1 : n-1+1=n := by omega
  have hsplit : (∑ j ∈ range n, n.choose j) =
      (∑ j ∈ range (n-1), n.choose j) + n.choose (n-1) := by
    simpa only [hn1] using (Finset.sum_range_succ n.choose (n-1))
  have htotal : (∑ j ∈ range (n-1), n.choose j) + n + 1 = 2^n := by
    calc
      _ = (∑ j ∈ range (n-1), n.choose j) + n.choose (n-1) + n.choose n := by
        rw [Nat.choose_symm (n := n) (k := 1) (by omega), Nat.choose_one_right, Nat.choose_self]
      _ = ∑ j ∈ range (n+1), n.choose j := by rw [Finset.sum_range_succ, hsplit]
      _ = _ := hsum
  have h : (colouredTwoGroupCount n : ℤ) =
      ∑ j ∈ range (n-1), (n.choose j : ℤ) - ∑ j ∈ range 2, (n.choose j : ℤ) := by
    rw [colouredTwoGroup_binomial_sum, Nat.cast_sum, Finset.sum_Ico_eq_sub _ (by omega : 2 ≤ n-1)]
  simp only [← Nat.cast_sum] at h
  have htwo : (∑ j ∈ range 2, n.choose j) = 1+n := by
    norm_num [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right]
  rw [htwo] at h
  omega

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem colouredTwoGroup_exact (n : ℕ) (hn : 4 ≤ n) :
    colouredTwoGroupCount n = 2^n - 2 - 2*n := by
  have h := colouredTwoGroup_plus_excluded n hn
  omega

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem uncolouredTwoGroup_exact (n : ℕ) (hn : 4 ≤ n) :
    uncolouredTwoGroupCount n = 2^(n-1) - 1 - n := by
  have h := colouredTwoGroup_twice n
  have htotal := colouredTwoGroup_plus_excluded n hn
  have hp : 2^n = 2^(n-1) * 2 := by
    calc
      _ = 2^((n-1)+1) := by rw [show n-1+1=n by omega]
      _ = _ := pow_succ _ _
  omega

/-- Math Workspace anchor: h-bdfab35c20d25180 -/
theorem twoGroup_four : colouredTwoGroupCount 4 = 6 ∧ uncolouredTwoGroupCount 4 = 3 := by
  rw [colouredTwoGroup_exact _ (by decide), uncolouredTwoGroup_exact _ (by decide)]
  decide

end MathLibrary.AnalyticCombinatorics
