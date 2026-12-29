import MathLibrary.AnalyticCombinatorics.ForestRemainderMoments
import Mathlib.Probability.Distributions.Uniform

namespace MathLibrary.AnalyticCombinatorics

open Finset Filter Asymptotics SimpleGraph
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

/-- Relabel the actual acyclic graph by a permutation, without changing any edges. Math Workspace anchor: h-471796c59826761b -/
def forestGraphRelabelForward {U V : Type} (e : U ≃ V) (A : UnrootedLabelledForest U) :
    UnrootedLabelledForest V :=
  ⟨A.val.comap e.symm,(SimpleGraph.Iso.comap e.symm A.val).isAcyclic_iff.mpr A.property⟩

/-- Math Workspace anchor: h-471796c59826761b -/
def forestGraphRelabel {U V : Type} (e : U ≃ V) :
    UnrootedLabelledForest U ≃ UnrootedLabelledForest V where
  toFun := forestGraphRelabelForward e
  invFun := forestGraphRelabelForward e.symm
  left_inv A := by
    apply Subtype.ext
    ext a b
    change A.val.Adj (e.symm (e a)) (e.symm (e b)) ↔ A.val.Adj a b
    simp
  right_inv A := by
    apply Subtype.ext
    ext a b
    change A.val.Adj (e (e.symm a)) (e (e.symm b)) ↔ A.val.Adj a b
    simp

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestRelabel_part (n : ℕ) (e : Equiv.Perm (Fin n)) (A : UnrootedLabelledForest (Fin n))
    (x : Fin n) :
    (forestPartition (forestGraphRelabel e A).val).part (e x) =
      ((forestPartition A.val).part x).map e.toEmbedding := by
  ext y
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [forestPartition_mem_part,Finset.mem_map_equiv,e.symm_apply_apply,forestPartition_mem_part]
  change (A.val.comap e.symm).Reachable (e x) (e y) ↔ A.val.Reachable x y
  let φ := SimpleGraph.Iso.comap e.symm A.val
  have he := @SimpleGraph.Iso.reachable_iff _ _ _ _ φ (e x) (e y)
  have hx : φ (e x)=x := by change e.symm (e x)=x; exact e.symm_apply_apply x
  have hy : φ (e y)=y := by change e.symm (e y)=y; exact e.symm_apply_apply y
  rw [hx,hy] at he
  exact he.symm

/-- Math Workspace anchor: h-471796c59826761b -/
def forestBlockEmbedding {U V : Type} (e : U ≃ V) :
    Finset U ↪ Finset V := (Finset.mapEmbedding e.toEmbedding).toEmbedding

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestRelabel_parts (n : ℕ) (e : Equiv.Perm (Fin n)) (A : UnrootedLabelledForest (Fin n)) :
    (forestPartition (forestGraphRelabel e A).val).parts =
      (forestPartition A.val).parts.map (forestBlockEmbedding e) := by
  classical
  ext B
  constructor
  · intro hB
    obtain ⟨y,hy⟩ := (forestPartition (forestGraphRelabel e A).val).nonempty_of_mem_parts hB
    obtain ⟨x,rfl⟩ := e.surjective y
    have hpart := (forestPartition (forestGraphRelabel e A).val).part_eq_of_mem hB hy
    refine Finset.mem_map.mpr ⟨(forestPartition A.val).part x,
      (forestPartition A.val).part_mem.mpr (mem_univ _),?_⟩
    exact (forestRelabel_part n e A x).symm.trans hpart
  · intro h
    obtain ⟨C,hC,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨x,hx⟩ := (forestPartition A.val).nonempty_of_mem_parts hC
    have hpart := (forestPartition A.val).part_eq_of_mem hC hx
    change C.map e.toEmbedding∈_
    rw [←hpart,←forestRelabel_part n e A x]
    exact (forestPartition (forestGraphRelabel e A).val).part_mem.mpr (mem_univ _)

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestRelabel_largestSize (n : ℕ) (e : Equiv.Perm (Fin n)) (A : UnrootedLabelledForest (Fin n)) :
    forestLargestSize n (forestGraphRelabel e A)=forestLargestSize n A := by
  rw [forestLargestSize,forestLargestSize,forestRelabel_parts,Finset.sup_map]
  congr 1
  funext B
  exact Finset.card_map _

/-- All actual largest component blocks; ties retain every such block. Math Workspace anchor: h-471796c59826761b -/
def forestLargestChoices (n : ℕ) (A : UnrootedLabelledForest (Fin n)) : Finset (Finset (Fin n)) :=
  (forestPartition A.val).parts.filter (fun B => B.card=forestLargestSize n A)

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestLargestChoices_nonempty (n : ℕ) (hn : 0<n) (A : UnrootedLabelledForest (Fin n)) :
    (forestLargestChoices n A).Nonempty := by
  let x : Fin n := ⟨0,hn⟩
  have hp : (forestPartition A.val).parts.Nonempty :=
    ⟨(forestPartition A.val).part x,(forestPartition A.val).part_mem.mpr (mem_univ _)⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_mem_eq_sup _ hp Finset.card
  exact ⟨B,mem_filter.mpr ⟨hB,hmax.symm⟩⟩

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestLargestChoices_relabel (n : ℕ) (e : Equiv.Perm (Fin n))
    (A : UnrootedLabelledForest (Fin n)) :
    forestLargestChoices n (forestGraphRelabel e A) =
      (forestLargestChoices n A).map (forestBlockEmbedding e) := by
  classical
  unfold forestLargestChoices
  rw [forestRelabel_parts,forestRelabel_largestSize]
  ext B
  constructor
  · intro h
    obtain ⟨hB,hcard⟩ := mem_filter.mp h
    obtain ⟨C,hC,rfl⟩ := mem_map.mp hB
    refine mem_map.mpr ⟨C,mem_filter.mpr ⟨hC,?_⟩,rfl⟩
    change (C.map e.toEmbedding).card=forestLargestSize n A at hcard
    simpa only [Finset.card_map] using hcard
  · intro h
    obtain ⟨C,hC,rfl⟩ := mem_map.mp h
    obtain ⟨hC,hcard⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨mem_map.mpr ⟨C,hC,rfl⟩,by
      change (C.map e.toEmbedding).card=forestLargestSize n A
      simpa only [Finset.card_map] using hcard⟩

/-- True conditional uniform PMF on tied largest trees. Math Workspace anchor: h-471796c59826761b -/
def forestLargestChoicePMF (n : ℕ) (hn : 0<n) (A : UnrootedLabelledForest (Fin n)) :
    PMF (Finset (Fin n)) :=
  PMF.uniformOfFinset (forestLargestChoices n A) (forestLargestChoices_nonempty n hn A)

/-- Conditional probability of avoiding a fixed label; each actual maximal block receives reciprocal cardinal mass. Math Workspace anchor: h-471796c59826761b -/
def forestLabelOutsideGiven (n : ℕ) (A : UnrootedLabelledForest (Fin n)) (x : Fin n) : ℝ :=
  ∑ B∈forestLargestChoices n A,if x∉B then ((forestLargestChoices n A).card:ℝ)⁻¹ else 0

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestLabelOutsideGiven_uniform (n : ℕ) (hn : 0<n) (A : UnrootedLabelledForest (Fin n))
    (x : Fin n) :
    forestLabelOutsideGiven n A x=∑ B : Finset (Fin n),
      if x∉B then (forestLargestChoicePMF n hn A B).toReal else 0 := by
  classical
  symm
  rw [←Finset.sum_subset (show forestLargestChoices n A ⊆ univ from subset_univ _)]
  · unfold forestLabelOutsideGiven
    apply Finset.sum_congr rfl
    intro B hB
    rw [forestLargestChoicePMF,PMF.uniformOfFinset_apply_of_mem _ hB,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  · intro B _ hB
    rw [forestLargestChoicePMF,PMF.uniformOfFinset_apply_of_notMem _ hB,ENNReal.toReal_zero]
    split <;> rfl

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestLabelOutsideGiven_relabel (n : ℕ) (e : Equiv.Perm (Fin n))
    (A : UnrootedLabelledForest (Fin n)) (x : Fin n) :
    forestLabelOutsideGiven n (forestGraphRelabel e A) (e x)=forestLabelOutsideGiven n A x := by
  classical
  rw [forestLabelOutsideGiven,forestLargestChoices_relabel,Finset.card_map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro B hB
  have h : e x∈forestBlockEmbedding e B ↔ x∈B := by
    change e x∈B.map e.toEmbedding ↔ x∈B
    rw [Finset.mem_map_equiv,e.symm_apply_apply]
  simp [h]

/-- Summing the actual conditional absence probabilities gives the number of remaining labels. Math Workspace anchor: h-471796c59826761b -/
theorem forestLabelOutsideGiven_sum (n : ℕ) (hn : 0<n) (A : UnrootedLabelledForest (Fin n)) :
    (∑ x : Fin n,forestLabelOutsideGiven n A x)=(forestRemainderSize n A:ℝ) := by
  classical
  let S := forestLargestChoices n A
  have hS : 0<(S.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (forestLargestChoices_nonempty n hn A)
  unfold forestLabelOutsideGiven
  rw [Finset.sum_comm]
  change (∑ B∈S,∑ x : Fin n,if x∉B then (S.card:ℝ)⁻¹ else 0)=_
  have he (B : Finset (Fin n)) (hB : B∈S) :
      (∑ x : Fin n,if x∉B then (S.card:ℝ)⁻¹ else 0)=
        (forestRemainderSize n A:ℝ)*(S.card:ℝ)⁻¹ := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hcomp : ((univ : Finset (Fin n)).filter (·∉B))=univ\B := by ext x; simp
    have hb : B.card=forestLargestSize n A := (Finset.mem_filter.mp hB).2
    rw [hcomp,←Finset.compl_eq_univ_sdiff,Finset.card_compl,Fintype.card_fin,hb]
    rfl
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
  field_simp

/-- Actual two-stage graph-uniform then tied-largest-uniform probability. Math Workspace anchor: h-471796c59826761b -/
def forestLabelOutsideProb (n : ℕ) (x : Fin n) : ℝ :=
  ∑ A : UnrootedLabelledForest (Fin n),
    (weightedForestGraphPMF n 1 (by norm_num) A).toReal*forestLabelOutsideGiven n A x

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestLabelOutsideProb_relabel (n : ℕ) (e : Equiv.Perm (Fin n)) (x : Fin n) :
    forestLabelOutsideProb n (e x)=forestLabelOutsideProb n x := by
  unfold forestLabelOutsideProb
  rw [←(forestGraphRelabel e).sum_comp (fun A : UnrootedLabelledForest (Fin n) =>
    (weightedForestGraphPMF n 1 (by norm_num) A).toReal*forestLabelOutsideGiven n A (e x))]
  apply Finset.sum_congr rfl
  intro A hA
  rw [forestLabelOutsideGiven_relabel,uniformForestGraphPMF_real,uniformForestGraphPMF_real]

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestLabelOutsideProb_same (n : ℕ) (x y : Fin n) :
    forestLabelOutsideProb n x=forestLabelOutsideProb n y := by
  simpa using (forestLabelOutsideProb_relabel n (Equiv.swap x y) x).symm

/-- Countably supported true graph PMF and its actual integer-valued remainder projection. Math Workspace anchor: h-471796c59826761b -/
def forestAllRemainderEventsEquiv (n : ℕ) :
    (Σ s : ↥(range (n+1)),LargestForestRemainderEvent n s.val) ≃ UnrootedLabelledForest (Fin n) where
  toFun X := X.2.val
  invFun A := ⟨⟨forestRemainderSize n A,mem_range.mpr (by unfold forestRemainderSize; omega)⟩,⟨A,rfl⟩⟩
  left_inv X := by
    rcases X with ⟨⟨s,hs⟩,⟨A,hA⟩⟩
    change forestRemainderSize n A=s at hA
    subst s
    rfl
  right_inv _ := rfl

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestRemainderMean_eq_graph_sum (n : ℕ) :
    forestRemainderMoment n 1 =
      ∑ A : UnrootedLabelledForest (Fin n), (weightedForestGraphPMF n 1 (by norm_num) A).toReal*
        (forestRemainderSize n A:ℝ) := by
  classical
  letI (s : ↥(range (n+1))) : Finite (LargestForestRemainderEvent n s.val) := by
    unfold LargestForestRemainderEvent; infer_instance
  letI (s : ↥(range (n+1))) : Fintype (LargestForestRemainderEvent n s.val) := Fintype.ofFinite _
  unfold forestRemainderMoment
  simp_rw [pow_one,uniformForestGraphPMF_real,forestRemainderPMF_real_count]
  rw [←(forestAllRemainderEventsEquiv n).sum_comp (fun A : UnrootedLabelledForest (Fin n) =>
    1/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ)*(forestRemainderSize n A:ℝ)),Fintype.sum_sigma]
  have he (s : ↥(range (n+1))) :
      (∑ A : LargestForestRemainderEvent n s.val,1/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ)*
        (forestRemainderSize n A.val:ℝ)) =
      (s.val:ℝ)*((Nat.card (LargestForestRemainderEvent n s.val):ℝ)/
        (Nat.card (UnrootedLabelledForest (Fin n)):ℝ)) := by
    simp_rw [show ∀ A : LargestForestRemainderEvent n s.val, forestRemainderSize n A.val=s.val from fun A => A.property]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
    ring
  change _=∑ s : ↥(range (n+1)),∑ A : LargestForestRemainderEvent n s.val,
    1/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ)*(forestRemainderSize n A.val:ℝ)
  simp_rw [he]
  exact (Finset.sum_attach (range (n+1)) (fun s : ℕ => (s:ℝ)*
    ((Nat.card (LargestForestRemainderEvent n s):ℝ)/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ)))).symm

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestLabelOutsideProb_sum (n : ℕ) (hn : 0<n) :
    (∑ x : Fin n,forestLabelOutsideProb n x)=forestRemainderMoment n 1 := by
  unfold forestLabelOutsideProb
  rw [Finset.sum_comm,forestRemainderMean_eq_graph_sum]
  apply Finset.sum_congr rfl
  intro A hA
  rw [←Finset.mul_sum,forestLabelOutsideGiven_sum n hn A]

/-- Math Workspace anchor: h-471796c59826761b -/
theorem forestLabelOutsideProb_exact (n : ℕ) (hn : 0<n) (x : Fin n) :
    forestLabelOutsideProb n x=forestRemainderMoment n 1/(n:ℝ) := by
  have h := forestLabelOutsideProb_sum n hn
  simp_rw [forestLabelOutsideProb_same n _ x] at h
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact (eq_div_iff (by exact_mod_cast hn.ne' : (n:ℝ)≠0)).mpr (by simpa [mul_comm] using h)

/-- Math Workspace anchor: h-471796c59826761b -/
def forestFirstLabelOutsideProb (n : ℕ) : ℝ :=
  if hn : 0<n then forestLabelOutsideProb n ⟨0,hn⟩ else 0

/-- The first actual label (zero in Fin n) is outside the uniformly selected largest tree with probability asymptotic to 1/n. Math Workspace anchor: h-471796c59826761b -/
theorem forestFirstLabelOutsideProb_equiv :
    forestFirstLabelOutsideProb ~[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  have hne : ∀ᶠ n : ℕ in atTop,1/(n:ℝ)≠0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact one_div_ne_zero (by exact_mod_cast hn.ne')
  apply (isEquivalent_iff_tendsto_one hne).mpr
  apply forestRemainderMean_limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change forestRemainderMoment n 1 = forestFirstLabelOutsideProb n/(1/(n:ℝ))
  rw [forestFirstLabelOutsideProb,dif_pos hn,forestLabelOutsideProb_exact n hn]
  have hnr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp

end
end MathLibrary.AnalyticCombinatorics
