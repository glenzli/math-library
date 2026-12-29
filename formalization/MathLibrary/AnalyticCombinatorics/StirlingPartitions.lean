import MathLibrary.AnalyticCombinatorics.LabelledComposition
import Mathlib.Combinatorics.Enumerative.Stirling

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators

/-- Exactly one shape on a genuine nonempty label set and none on an empty one. 
Math Workspace anchor: h-fae5af2fdc21c6e4
-/
def oneNonemptyBlockClass : LabelledClass where
  obj α := PLift (Nonempty α)
  finite _ := Finite.of_subsingleton
  relabel e := {
    toFun := fun a => ⟨a.down.map e⟩
    invFun := fun b => ⟨b.down.map e.symm⟩
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  relabel_refl _ := Equiv.ext (fun _ => Subsingleton.elim _ _)
  relabel_trans _ _ := Equiv.ext (fun _ => Subsingleton.elim _ _)

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem oneNonemptyBlock_count (n : ℕ) :
    oneNonemptyBlockClass.count n = if n = 0 then 0 else 1 := by
  by_cases hn : n = 0
  · subst n
    letI : IsEmpty (PLift (Nonempty (Fin 0))) := ⟨fun x =>
      False.elim (not_nonempty_iff.mpr Fin.isEmpty x.down)⟩
    change Nat.card (PLift (Nonempty (Fin 0))) = 0
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  · letI : Nonempty (PLift (Nonempty (Fin n))) :=
      ⟨⟨Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)⟩⟩
    simp only [if_neg hn]
    change Nat.card (PLift (Nonempty (Fin n))) = 1
    exact Nat.card_unique

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem oneNonemptyBlock_egf :
    oneNonemptyBlockClass.egf = PowerSeries.exp ℚ - 1 := by
  apply PowerSeries.ext
  intro n
  rw [LabelledClass.egf, countEGF_coeff, oneNonemptyBlock_count, map_sub,
    PowerSeries.coeff_exp, PowerSeries.coeff_one, Algebra.algebraMap_self, RingHom.id_apply]
  by_cases hn : n = 0
  · subst n
    norm_num
  · simp [hn]

/-- Removing the unique possible local decorations does not identify distinct
partitions. It is an actual bijection onto the unadorned finite partitions. 
Math Workspace anchor: h-fae5af2fdc21c6e4
-/
def undecoratedPartitionEquiv {α : Type} [DecidableEq α] (s : Finset α) (k : ℕ) :
    UnorderedDecorated oneNonemptyBlockClass s k ≃ PartitionsOfSize s k where
  toFun p := p.1
  invFun p := ⟨p, fun t => ⟨by
    obtain ⟨x,hx⟩ := p.val.nonempty_of_mem_parts t.property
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

/-- The count is the cardinality of the genuine type of unordered partitions,
not the recurrence defining Stirling numbers. -/
noncomputable def partitionCount (n k : ℕ) : ℕ :=
  Nat.card (PartitionsOfSize (univ : Finset (Fin n)) k)

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem partitionCount_eq_unordered (n k : ℕ) :
    partitionCount n k = unorderedBlockCount oneNonemptyBlockClass k n :=
  (Nat.card_congr (undecoratedPartitionEquiv _ _)).symm

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem partitionCount_label_invariant {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (k : ℕ) :
    Nat.card (PartitionsOfSize s k) = partitionCount s.card k := by
  rw [← Nat.card_congr (undecoratedPartitionEquiv s k), partitionCount_eq_unordered]
  exact unorderedDecorated_card_label_invariant _
    (by rw [oneNonemptyBlock_count]; rfl) s k

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem partitionCount_egf (k : ℕ) :
    countEGF (fun n => partitionCount n k) =
      (PowerSeries.exp ℚ - 1)^k * PowerSeries.C ((k.factorial : ℚ)⁻¹) := by
  have h : (fun n => partitionCount n k) = unorderedBlockCount oneNonemptyBlockClass k :=
    funext (fun n => partitionCount_eq_unordered n k)
  rw [h, unorderedBlock_egf _ (by rw [oneNonemptyBlock_count]; rfl),
    oneNonemptyBlock_egf]

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem partitionCount_zero_blocks (n : ℕ) :
    partitionCount n 0 = if n = 0 then 1 else 0 := by
  rw [partitionCount_eq_unordered]
  exact (block_counts_zero_blocks oneNonemptyBlockClass n).2

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem partitionCount_above_size {n k : ℕ} (h : n < k) :
    partitionCount n k = 0 := by
  rw [partitionCount_eq_unordered]
  exact (block_counts_above_size oneNonemptyBlockClass h).2

/-- Differentiate the proven exact EGF of the actual partition count. This
provides a second proof of the recurrence, using true formal series. 
Math Workspace anchor: h-fae5af2fdc21c6e4
-/
theorem partitionCount_derivative (k : ℕ) :
    PowerSeries.derivative ℚ (countEGF (fun n => partitionCount n (k+1))) =
      PowerSeries.C (k+1 : ℚ) * countEGF (fun n => partitionCount n (k+1)) +
        countEGF (fun n => partitionCount n k) := by
  rw [partitionCount_egf, partitionCount_egf, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_pow]
  simp only [smul_eq_mul, Nat.add_sub_cancel, map_sub,
    PowerSeries.derivative_exp, Derivation.map_one_eq_zero, sub_zero]
  rw [show (PowerSeries.exp ℚ) = (PowerSeries.exp ℚ - 1) + 1 by ring]
  -- Extract the exact scalar identity relating consecutive factorials.
  have hf : PowerSeries.C ((↑(k+1).factorial : ℚ)⁻¹) *
      PowerSeries.C (k+1 : ℚ) = PowerSeries.C ((k.factorial : ℚ)⁻¹) := by
    rw [← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  have hcast : (↑(k+1) : PowerSeries ℚ) = PowerSeries.C (k+1 : ℚ) := by simp
  rw [hcast, ← hf, pow_succ]
  ring

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem partitionCount_recurrence_succ (n k : ℕ) :
    partitionCount (n+1) (k+1) =
      (k+1) * partitionCount n (k+1) + partitionCount n k := by
  have h := congrArg (PowerSeries.coeff n) (partitionCount_derivative k)
  rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_C_mul,
    countEGF_coeff, countEGF_coeff, countEGF_coeff] at h
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one] at h
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn' : (n+1 : ℚ) ≠ 0 := by positivity
  field_simp at h
  exact_mod_cast h

/-- Identify the genuinely counted objects with the standard Mathlib Stirling
numbers, rather than introducing a parallel sequence of special numbers. 
Math Workspace anchor: h-fae5af2fdc21c6e4
-/
theorem partitionCount_eq_stirlingSecond (n k : ℕ) :
    partitionCount n k = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [partitionCount_zero_blocks]
    | succ k => rw [partitionCount_above_size (Nat.succ_pos k), Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    cases k with
    | zero => simp [partitionCount_zero_blocks]
    | succ k => rw [partitionCount_recurrence_succ, Nat.stirlingSecond_succ_succ, ih, ih]

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem mathlibStirlingSecond_egf (k : ℕ) :
    countEGF (fun n => Nat.stirlingSecond n k) =
      (PowerSeries.exp ℚ - 1)^k * PowerSeries.C ((k.factorial : ℚ)⁻¹) := by
  simp_rw [← partitionCount_eq_stirlingSecond]
  exact partitionCount_egf k

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem partitionCount_recurrence (n k : ℕ) (hk : 1 ≤ k) :
    partitionCount (n+1) k =
      k * partitionCount n k + partitionCount n (k-1) := by
  simp only [partitionCount_eq_stirlingSecond]
  exact Nat.stirlingSecond_succ_left n k (by omega)

/-- The convention for a negative block number in the source. -/
noncomputable def partitionCountInt (n : ℕ) (k : ℤ) : ℕ :=
  if k < 0 then 0 else partitionCount n k.toNat

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem partitionCount_negative (n : ℕ) (k : ℤ) (hk : k < 0) :
    partitionCountInt n k = 0 := by simp [partitionCountInt,hk]

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem partitionCountInt_nat (n k : ℕ) :
    partitionCountInt n (k : ℤ) = partitionCount n k := by
  simp [partitionCountInt]

/-- A singleton outer structure on any finite label set; unadorned sets
of blocks are counted once. 
Math Workspace anchor: h-fae5af2fdc21c6e4
-/
def unitLabelledClass : LabelledClass where
  obj _ := PUnit
  finite _ := inferInstance
  relabel _ := Equiv.refl PUnit
  relabel_refl _ := rfl
  relabel_trans _ _ := rfl

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem unitLabelled_count (n : ℕ) : unitLabelledClass.count n = 1 := by
  change Nat.card PUnit = 1
  exact Nat.card_unique

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem unitLabelled_egf : unitLabelledClass.egf = PowerSeries.exp ℚ := by
  apply PowerSeries.ext
  intro n
  simp [LabelledClass.egf, unitLabelled_count]

/-- The actual set of blocks with the unique local and outer decorations is
equivalent to the actual unordered partition, with no extra data. 
Math Workspace anchor: h-fae5af2fdc21c6e4
-/
def bellCompositionEquiv {α : Type} [DecidableEq α] (s : Finset α) :
    CompositeStructure oneNonemptyBlockClass unitLabelledClass s ≃ Finpartition s where
  toFun p := p.1
  invFun p := ⟨p, (fun t => ⟨by
    obtain ⟨x,hx⟩ := p.nonempty_of_mem_parts t.property
    exact ⟨⟨x,hx⟩⟩⟩), PUnit.unit⟩
  left_inv p := by
    cases p with
    | mk p d =>
      apply Sigma.ext rfl
      apply heq_of_eq
      letI (β : Type) : Subsingleton (oneNonemptyBlockClass.obj β) := by
        change Subsingleton (PLift (Nonempty β))
        infer_instance
      letI (β : Type) : Subsingleton (unitLabelledClass.obj β) := by
        change Subsingleton PUnit
        infer_instance
      apply Subsingleton.elim
  right_inv _ := rfl

noncomputable def bellPartitionCount (n : ℕ) : ℕ :=
  Nat.card (Finpartition (univ : Finset (Fin n)))

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem bellPartitionCount_composition (n : ℕ) :
    bellPartitionCount n = compositeCount oneNonemptyBlockClass unitLabelledClass n :=
  (Nat.card_congr (bellCompositionEquiv _)).symm

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem bellPartitionCount_sum (n : ℕ) :
    bellPartitionCount n = ∑ k ∈ range (n+1), partitionCount n k := by
  rw [bellPartitionCount_composition, compositeCount_eq]
  simp [unitLabelled_count, partitionCount_eq_unordered]

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem bellPartitionCount_sum_stirlingSecond (n : ℕ) :
    bellPartitionCount n = ∑ k ∈ range (n+1), Nat.stirlingSecond n k := by
  rw [bellPartitionCount_sum]
  simp_rw [partitionCount_eq_stirlingSecond]

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem bellPartitionCount_label_invariant {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) : Nat.card (Finpartition s) = bellPartitionCount s.card := by
  rw [← Nat.card_congr (bellCompositionEquiv s), bellPartitionCount_composition]
  exact compositeCount_label_invariant _ _
    (by rw [oneNonemptyBlock_count]; rfl) s

/-- Math Workspace anchor: h-fae5af2fdc21c6e4 -/
theorem bellPartitionCount_egf :
    countEGF bellPartitionCount =
      (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) := by
  have h : bellPartitionCount = compositeCount oneNonemptyBlockClass unitLabelledClass :=
    funext bellPartitionCount_composition
  rw [h, labelledComposition_egf _ _ (by rw [oneNonemptyBlock_count]; rfl),
    oneNonemptyBlock_egf, unitLabelled_egf]

end MathLibrary.AnalyticCombinatorics
