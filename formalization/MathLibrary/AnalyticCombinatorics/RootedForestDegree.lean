import MathLibrary.AnalyticCombinatorics.LabelledTreesRoot

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries SimpleGraph
open scoped Classical

/-- Actual forests on n labels, each of their k connected components rooted. 
Math Workspace anchor: h-331bc1b5f915a094
-/
noncomputable def rootedForestCount (n k : ℕ) : ℕ :=
  Nat.card (RootedForestWithK (Fin n) k)

/-- Math Workspace anchor: h-331bc1b5f915a094 -/
theorem rootedForestCount_eq_blocks (n k : ℕ) :
    rootedForestCount n k = unorderedBlockCount rootedTreeClass k n :=
  (Nat.card_congr (rootedForestWithK_equiv (U:=Fin n) k)).symm

/-- Math Workspace anchor: h-331bc1b5f915a094 -/
theorem rootedForestCount_formula (n k : ℕ) (hk : 0<k) (hkn : k≤n) :
    (rootedForestCount n k : ℚ) =
      (n.choose k : ℚ) * ((k:ℚ)/(n:ℚ)) * (n:ℚ)^(n-k) := by
  have hn : 0<n := hk.trans_le hkn
  have hPhi : (PowerSeries.exp ℚ).constantCoeff≠0 := by simp
  have h := lagrange_inversion_powers (PowerSeries.exp ℚ) rootedTreeEGF hPhi
    rootedTreeEGF_constant rootedTreeEGF_equation n k hn hk
  rw [if_pos hkn,PowerSeries.exp_pow_eq_rescale_exp,PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp,Algebra.algebraMap_self,RingHom.id_apply] at h
  have hf := congrArg (PowerSeries.coeff n) (rootedForestWithK_egf k)
  rw [countEGF_coeff,coeff_mul_C,h] at hf
  change (rootedForestCount n k:ℚ)/(n.factorial:ℚ)=_ at hf
  have hnq : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hkf : (k.factorial:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnf : (n.factorial:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmf : ((n-k).factorial:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : (n.choose k:ℚ)*(k.factorial:ℚ)*((n-k).factorial:ℚ)=(n.factorial:ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  calc
    _ = ((rootedForestCount n k:ℚ)/(n.factorial:ℚ))*(n.factorial:ℚ) := (div_mul_cancel₀ _ hnf).symm
    _ = _ := by rw [hf,←hc]; field_simp

/-- Math Workspace anchor: h-331bc1b5f915a094 -/
theorem rootedForestCount_integral (n k : ℕ) (hk : 0<k) (hkn : k≤n) :
    rootedForestCount n k = (n-1).choose (k-1)*n^(n-k) := by
  have hn : 0<n := hk.trans_le hkn
  have hc : (n:ℚ)*((n-1).choose (k-1):ℚ) = (n.choose k:ℚ)*(k:ℚ) := by
    exact_mod_cast (show n*(n-1).choose (k-1)=n.choose k*k by
      simpa only [show n-1+1=n by omega,show k-1+1=k by omega] using Nat.add_one_mul_choose_eq (n-1) (k-1))
  have hnq : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (rootedForestCount n k:ℚ)=((n-1).choose (k-1):ℚ)*(n:ℚ)^(n-k) := by
    rw [rootedForestCount_formula n k hk hkn]
    apply (mul_left_cancel₀ hnq)
    field_simp
    linear_combination -hc
  exact_mod_cast he

/-- Math Workspace anchor: h-331bc1b5f915a094 -/
theorem rootedForestCount_diagonal (n : ℕ) (hn : 0<n) :
    rootedForestCount n n=1 := by
  rw [rootedForestCount_integral n n hn le_rfl]
  simp

/-- Math Workspace anchor: h-331bc1b5f915a094 -/
theorem rootedForestCount_above (n k : ℕ) (h : n<k) :
    rootedForestCount n k=0 := by
  rw [rootedForestCount_eq_blocks]
  exact (block_counts_above_size rootedTreeClass h).2

/-- Math Workspace anchor: h-331bc1b5f915a094 -/
theorem rootedForestCount_zero_blocks (n : ℕ) :
    rootedForestCount n 0 = if n=0 then 1 else 0 := by
  rw [rootedForestCount_eq_blocks]
  have h := ordered_unordered_count rootedTreeClass 0 n
  simp only [Nat.factorial_zero,one_mul] at h
  rw [←h,orderedBlockCount,orderedDecorated_zero]
  by_cases hn : n=0
  · subst n; simp
  · simp [hn,←Finset.card_eq_zero]

/-- The ordered count is grouped by the size of the first actual label block. 
Math Workspace anchor: h-331bc1b5f915a094
-/
theorem rootedForest_two_count_by_size (n : ℕ) :
    2*rootedForestCount n 2 =
      ∑ s ∈ range (n+1), n.choose s*rootedTreeClass.count s*rootedTreeClass.count (n-s) := by
  rw [rootedForestCount_eq_blocks]
  have he : orderedBlockCount rootedTreeClass 2 n=2*unorderedBlockCount rootedTreeClass 2 n :=
    ordered_unordered_count rootedTreeClass 2 n
  rw [←he,orderedBlockCount,orderedDecorated_card_eq rootedTreeClass rootedTreeClass_zero]
  simp only [card_univ,Fintype.card_fin,blockConvolution]
  apply sum_congr rfl
  intro s hs
  have hOne (m : ℕ) : (∑ t ∈ range (m+1), m.choose t*rootedTreeClass.count t*
      (if m-t=0 then 1 else 0))=rootedTreeClass.count m := by
    rw [sum_eq_single m]
    · simp
    · intro b hb hbm
      have hlt : b<m := by have := mem_range.mp hb; omega
      simp [show m-b≠0 by omega]
    · simp
  rw [hOne]

/-- Independent finite-size enumeration: ordering each pair counts it twice.
The 1+3 case has two possible orientations; the 2+2 case has exactly two orders. 
Math Workspace anchor: h-331bc1b5f915a094
-/
theorem rootedForest_four_two_split :
    (4:ℕ).choose 1*rootedTreeClass.count 1*rootedTreeClass.count 3=36 ∧
    (4:ℕ).choose 2*rootedTreeClass.count 2*rootedTreeClass.count 2=24 ∧
    (4:ℕ).choose 3*rootedTreeClass.count 3*rootedTreeClass.count 1=36 := by
  rw [cayley_rooted 1 (by decide),cayley_rooted 2 (by decide),cayley_rooted 3 (by decide)]
  decide

/-- Math Workspace anchor: h-331bc1b5f915a094 -/
theorem rootedForest_four_two_unordered_contributions :
    ((4:ℕ).choose 1*rootedTreeClass.count 1*rootedTreeClass.count 3+
      (4:ℕ).choose 3*rootedTreeClass.count 3*rootedTreeClass.count 1)/2=36 ∧
    ((4:ℕ).choose 2*rootedTreeClass.count 2*rootedTreeClass.count 2)/2=12 := by
  rw [rootedForest_four_two_split.1,rootedForest_four_two_split.2.2,
    rootedForest_four_two_split.2.1]; decide

/-- Math Workspace anchor: h-331bc1b5f915a094 -/
theorem rootedForest_four_two_combinatorial : rootedForestCount 4 2=48 := by
  have h := rootedForest_two_count_by_size 4
  have hs := rootedForest_four_two_split
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.choose_zero_right,Nat.sub_zero,Nat.sub_self,Nat.zero_mul,Nat.mul_zero,
    rootedTreeClass_zero,zero_add,add_zero] at h
  norm_num at h hs
  rw [hs.1,hs.2.1,hs.2.2] at h
  omega

/-- Math Workspace anchor: h-331bc1b5f915a094 -/
theorem rootedForest_four_two_lagrange : rootedForestCount 4 2=48 := by
  rw [rootedForestCount_integral 4 2 (by decide) (by decide)]
  decide

/-- Actual root degree: the adjacent vertices distinct from the root; by
irreflexivity this is the full neighbour set. 
Math Workspace anchor: h-a933f0543117eeb6
-/
def RootDegreeTree (V : Type) [Finite V] (j : ℕ) :=
  {t : RootedLabelledTree V // (rootNeighbors t.1.val t.2).card=j}

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
noncomputable def rootDegreeTreeEquiv {V : Type} [Finite V] (j : ℕ) :
    RootDegreeTree V j ≃ (Σ r : V, RootedForestWithK (AwayFromRoot r) j) := by
  let e : RootDegreeTree V j ≃ Σ r : V, {G : LabelledTree V // (rootNeighbors G.val r).card=j} := {
    toFun t := ⟨t.val.2,⟨t.val.1,t.property⟩⟩
    invFun p := ⟨⟨p.2.val,p.1⟩,p.2.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  refine e.trans (Equiv.sigmaCongrRight fun r => ?_)
  refine Equiv.subtypeEquiv (labelledTree_rootForestEquiv r) (fun G => ?_)
  rw [rootedForest_components_card]
  rfl

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
theorem rootedForestWithK_label_invariant {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) :
    Nat.card (RootedForestWithK V k) = rootedForestCount (Fintype.card V) k := by
  rw [← Nat.card_congr (rootedForestWithK_equiv (U:=V) k),
    unorderedDecorated_card_label_invariant _ rootedTreeClass_zero,card_univ,rootedForestCount_eq_blocks]

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
noncomputable def rootDegreeCount (n j : ℕ) : ℕ := Nat.card (RootDegreeTree (Fin n) j)

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
theorem rootDegreeCount_succ (m j : ℕ) :
    rootDegreeCount (m+1) j=(m+1)*rootedForestCount m j := by
  classical
  letI (r : Fin (m+1)) : Fintype (AwayFromRoot r) :=
    inferInstanceAs (Fintype {x : Fin (m+1) // x≠r})
  letI (r : Fin (m+1)) : Finite (UnorderedDecorated rootedTreeClass (univ : Finset (AwayFromRoot r)) j) :=
    unorderedDecorated_finite _ _ _
  letI (r : Fin (m+1)) : Finite (RootedForestWithK (AwayFromRoot r) j) :=
    Finite.of_equiv _ (rootedForestWithK_equiv (U:=AwayFromRoot r) j)
  letI (r : Fin (m+1)) : Fintype (RootedForestWithK (AwayFromRoot r) j) :=
    Fintype.ofFinite _
  rw [rootDegreeCount,Nat.card_congr (rootDegreeTreeEquiv j),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [←Nat.card_eq_fintype_card,rootedForestWithK_label_invariant,
    show ∀ r : Fin (m+1), Fintype.card (AwayFromRoot r)=m from fun r =>
      (Fintype.card_congr (finSuccAboveEquiv r)).symm.trans (Fintype.card_fin m)]
  simp

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
theorem rootDegreeCount_formula (n j : ℕ) (hn : 2≤n) (hj : 0<j) (hjn : j≤n-1) :
    rootDegreeCount n j=n*(n-2).choose (j-1)*(n-1)^(n-1-j) := by
  have he : rootDegreeCount n j = n*rootedForestCount (n-1) j := by
    simpa only [show n-1+1=n by omega] using rootDegreeCount_succ (n-1) j
  rw [he,rootedForestCount_integral (n-1) j hj hjn,show n-1-1=n-2 by omega,mul_assoc]

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
theorem rootDegreeCount_invalid (n j : ℕ) (hn : 2≤n) (h : j=0 ∨ n-1<j) :
    rootDegreeCount n j=0 := by
  have he : rootDegreeCount n j = n*rootedForestCount (n-1) j := by
    simpa only [show n-1+1=n by omega] using rootDegreeCount_succ (n-1) j
  rw [he]
  rcases h with rfl|h
  · rw [rootedForestCount_zero_blocks,if_neg (by omega),mul_zero]
  · rw [rootedForestCount_above _ _ h,mul_zero]

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
theorem rootDegreeCount_positive_iff (n j : ℕ) (hn : 2≤n) :
    0<rootDegreeCount n j ↔ 1≤j ∧ j≤n-1 := by
  constructor
  · intro hp
    by_contra h
    have hz := rootDegreeCount_invalid n j hn (by omega)
    omega
  · rintro ⟨hj,hjn⟩
    rw [rootDegreeCount_formula n j hn (by omega) hjn]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega))) (pow_pos (by omega) _)

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
theorem rootDegreeCount_egf (j : ℕ) :
    countEGF (fun n => rootDegreeCount n j) =
      PowerSeries.X*(rootedTreeEGF^j*C ((j.factorial:ℚ)⁻¹)) := by
  rw [←rootedForestWithK_egf j]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have hz : rootDegreeCount 0 j=0 := by
      letI : IsEmpty (RootDegreeTree (Fin 0) j) := ⟨fun t => Fin.elim0 t.val.2⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
    rw [countEGF_coeff,hz,coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X]
    simp
  | succ m =>
    rw [countEGF_coeff,coeff_succ_X_mul,countEGF_coeff,rootDegreeCount_succ,Nat.cast_mul,Nat.factorial_succ,Nat.cast_mul]
    have hm : ((m+1:ℕ):ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    have hf : (m.factorial:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change ((m+1:ℕ):ℚ)*(rootedForestCount m j:ℚ)/(((m+1:ℕ):ℚ)*(m.factorial:ℚ))=_
    field_simp
    rfl

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
theorem rootDegreeFiveTwo_combinatorial : rootDegreeCount 5 2=240 := by
  rw [show (5:ℕ)=4+1 by decide,rootDegreeCount_succ,rootedForest_four_two_combinatorial]

/-- Math Workspace anchor: h-a933f0543117eeb6 -/
theorem rootDegreeFiveTwo_lagrange : rootDegreeCount 5 2=240 := by
  rw [rootDegreeCount_formula 5 2 (by decide) (by decide) (by decide)]
  decide

end MathLibrary.AnalyticCombinatorics
