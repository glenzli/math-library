import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Pairwise

/-!
# Four attributes under two implications

The bits are the characteristic functions of actual subsets of `{a,b,c,d}`.
The finite lectic step tests attributes from right to left, closes the
prefix with the new attribute, and accepts only a preserved prefix.
-/

namespace MathLibrary.Combinatorics.AttributeClosure.Examples.FourAttributes

inductive Attribute where
  | a | b | c | d
  deriving DecidableEq

structure Mask where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

/-- The bits, read in the stated attribute order. -/
def attributes : List Attribute := [.a, .b, .c, .d]

def Mask.bit (x : Mask) : Attribute → Bool
  | .a => x.a
  | .b => x.b
  | .c => x.c
  | .d => x.d

/-- Interpret a mask as its actual subset of attributes. -/
def Mask.asFinset (x : Mask) : Finset Attribute :=
  ({.a, .b, .c, .d} : Finset Attribute).filter fun i => x.bit i = true

@[simp] theorem mem_asFinset (x : Mask) (i : Attribute) : i ∈ x.asFinset ↔ x.bit i = true := by
  rw [Mask.asFinset, Finset.mem_filter]
  have hi : i ∈ ({.a, .b, .c, .d} : Finset Attribute) := by cases i <;> decide
  exact ⟨And.right, fun h => ⟨hi, h⟩⟩

def Mask.ofFinset (S : Finset Attribute) : Mask :=
  ⟨decide (.a ∈ S), decide (.b ∈ S), decide (.c ∈ S), decide (.d ∈ S)⟩

@[simp] theorem asFinset_ofFinset (S : Finset Attribute) : (Mask.ofFinset S).asFinset = S := by
  ext i
  cases i <;> simp [Mask.ofFinset, Mask.bit]

@[simp] theorem ofFinset_asFinset (x : Mask) : Mask.ofFinset x.asFinset = x := by
  rcases x with ⟨a, b, c, d⟩
  simp [Mask.ofFinset, Mask.bit]

/-- Both rules `a ⇒ b` and `{b,c} ⇒ d` hold. -/
def Mask.closedBit (x : Mask) : Bool := (!x.a || x.b) && (!(x.b && x.c) || x.d)

def Closed (x : Mask) : Prop := x.closedBit = true

instance (x : Mask) : Decidable (Closed x) := inferInstanceAs (Decidable (x.closedBit = true))

theorem closed_iff_rules (x : Mask) :
    Closed x ↔ (x.a = true → x.b = true) ∧ (x.b = true ∧ x.c = true → x.d = true) := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem closed_iff_finset_rules (x : Mask) :
    Closed x ↔ (.a ∈ x.asFinset → .b ∈ x.asFinset) ∧
      (.b ∈ x.asFinset ∧ .c ∈ x.asFinset → .d ∈ x.asFinset) := by
  simpa only [mem_asFinset, Mask.bit] using closed_iff_rules x

/-- Fire `a ⇒ b`, then use the resulting `b` to test `{b,c} ⇒ d`. -/
def closure (x : Mask) : Mask :=
  let b := x.b || x.a
  ⟨x.a, b, x.c, x.d || (b && x.c)⟩

theorem closure_closed (x : Mask) : Closed (closure x) := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem closure_extensive (x : Mask) : x.asFinset ⊆ (closure x).asFinset := by
  intro i hi
  rw [mem_asFinset] at hi ⊢
  cases i
  · exact hi
  · exact Bool.or_eq_true_iff.mpr (Or.inl hi)
  · exact hi
  · exact Bool.or_eq_true_iff.mpr (Or.inl hi)

theorem closure_least {x y : Mask} (hxy : x.asFinset ⊆ y.asFinset) (hy : Closed y) :
    (closure x).asFinset ⊆ y.asFinset := by
  have keep (i : Attribute) (hi : x.bit i = true) : y.bit i = true :=
    (mem_asFinset y i).mp (hxy ((mem_asFinset x i).mpr hi))
  obtain ⟨hab, hbcd⟩ := (closed_iff_rules y).mp hy
  have keepB (h : (x.b || x.a) = true) : y.b = true := by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact keep .b h
    · exact hab (keep .a h)
  intro i hi
  rw [mem_asFinset] at hi ⊢
  cases i with
  | a => exact keep .a hi
  | b => exact keepB hi
  | c => exact keep .c hi
  | d =>
    rcases Bool.or_eq_true_iff.mp hi with hd | hnew
    · exact keep .d hd
    · obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp hnew
      exact hbcd ⟨keepB hb, keep .c hc⟩

/-- Equality of all bits strictly earlier than `i` in `a,b,c,d`. -/
def agreesBefore (x y : Mask) : Attribute → Bool
  | .a => true
  | .b => x.a == y.a
  | .c => (x.a == y.a) && (x.b == y.b)
  | .d => (x.a == y.a) && (x.b == y.b) && (x.c == y.c)

/-- At the first differing bit, the smaller mask has zero and the larger has one. -/
def lecticBit (x y : Mask) : Bool :=
  attributes.any fun i => agreesBefore x y i && !x.bit i && y.bit i

def LecticLT (x y : Mask) : Prop := lecticBit x y = true

instance : DecidableRel LecticLT := fun x y => inferInstanceAs (Decidable (lecticBit x y = true))

theorem lectic_iff_firstDifference (x y : Mask) :
    LecticLT x y ↔ ∃ i ∈ attributes, agreesBefore x y i = true ∧ x.bit i = false ∧ y.bit i = true := by
  simp only [LecticLT, lecticBit, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true_eq_eq_false, and_assoc]

/-- Keep the prefix and adjoin the trial bit. The suffix is discarded. -/
def trialSeed (x : Mask) : Attribute → Mask
  | .a => ⟨true, false, false, false⟩
  | .b => ⟨x.a, true, false, false⟩
  | .c => ⟨x.a, x.b, true, false⟩
  | .d => ⟨x.a, x.b, x.c, true⟩

def tryAttribute (x : Mask) (i : Attribute) : Option Mask :=
  if x.bit i then none
  else
    let y := closure (trialSeed x i)
    if agreesBefore x y i then some y else none

/-- The actual step, trying `d,c,b,a` and stopping at the first successful trial. -/
def nextClosure (x : Mask) : Option Mask := attributes.reverse.findSome? (tryAttribute x)

def emptyMask : Mask := ⟨false, false, false, false⟩

/-- The ten displayed masks, in the order used in the textbook example. -/
def exampleSets : List Mask :=
  [emptyMask, ⟨false, false, false, true⟩, ⟨false, false, true, false⟩, ⟨false, false, true, true⟩,
    ⟨false, true, false, false⟩, ⟨false, true, false, true⟩, ⟨false, true, true, true⟩,
    ⟨true, true, false, false⟩, ⟨true, true, false, true⟩, ⟨true, true, true, true⟩]

theorem exampleSets_length : exampleSets.length = 10 := rfl

theorem exampleSets_nodup : exampleSets.Nodup := by decide

theorem closed_iff_mem_exampleSets (x : Mask) : Closed x ↔ x ∈ exampleSets := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem closed_finsets_exact (S : Finset Attribute) :
    S ∈ exampleSets.map Mask.asFinset ↔
      (.a ∈ S → .b ∈ S) ∧ (.b ∈ S ∧ .c ∈ S → .d ∈ S) := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact (closed_iff_finset_rules x).mp ((closed_iff_mem_exampleSets x).mpr hx)
  · intro h
    let x := Mask.ofFinset S
    have hx : Closed x := (closed_iff_finset_rules x).mpr (by simpa [x] using h)
    exact List.mem_map.mpr ⟨x, (closed_iff_mem_exampleSets x).mp hx, asFinset_ofFinset S⟩

theorem exampleSets_lectic : exampleSets.Pairwise LecticLT := by decide

/-- The result of each actual step, including failure after the last closed set. -/
theorem exampleSets_steps :
    exampleSets.map nextClosure = exampleSets.tail.map some ++ [none] := by decide

def runFrom : ℕ → Option Mask → List Mask
  | 0, _ => []
  | _ + 1, none => []
  | k + 1, some x => x :: runFrom k (nextClosure x)

theorem exampleSets_enumerated : runFrom 11 (some (closure emptyMask)) = exampleSets := by decide

/-- The trial of the last attribute sends `ab` to `abd`. -/
theorem ab_try_last :
    tryAttribute ⟨true, true, false, false⟩ .d = some ⟨true, true, false, true⟩ := by decide

private def allMasks : List Mask :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].flatMap fun c => [false, true].map fun d => ⟨a, b, c, d⟩

private theorem allMasks_complete (x : Mask) : x ∈ allMasks := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private def checkNext (x : Mask) : Bool :=
  if x.closedBit then
    match nextClosure x with
    | some y => y.closedBit && lecticBit x y &&
        allMasks.all (fun z => !(z.closedBit && lecticBit x z && lecticBit z y))
    | none => allMasks.all (fun z => !(z.closedBit && lecticBit x z))
  else true

private theorem all_masks_checked : allMasks.all checkNext = true := by decide

/-- A returned mask is the immediate successor among all closed masks. -/
theorem nextClosure_is_immediate {x y : Mask} (hx : Closed x) (hxy : nextClosure x = some y) :
    Closed y ∧ LecticLT x y ∧ ∀ z, Closed z → LecticLT x z → ¬ LecticLT z y := by
  have checked := List.all_eq_true.mp all_masks_checked x (allMasks_complete x)
  have hxb : x.closedBit = true := hx
  simp only [checkNext, hxb, if_true, hxy, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨hy, hl, hlast⟩ := checked
  refine ⟨hy, hl, ?_⟩
  intro z hz hxz hzy
  have hgap := List.all_eq_true.mp hlast z (allMasks_complete z)
  have hzb : z.closedBit = true := hz
  have hxzb : lecticBit x z = true := hxz
  have hzyb : lecticBit z y = true := hzy
  simp [hzb, hxzb, hzyb] at hgap

/-- A closed mask with no successful trial has no larger closed mask. -/
theorem nextClosure_none_is_last {x : Mask} (hx : Closed x) (h : nextClosure x = none) :
    ∀ z, Closed z → ¬ LecticLT x z := by
  have checked := List.all_eq_true.mp all_masks_checked x (allMasks_complete x)
  have hxb : x.closedBit = true := hx
  simp only [checkNext, hxb, if_true, h] at checked
  intro z hz hxz
  have hlast := List.all_eq_true.mp checked z (allMasks_complete z)
  have hzb : z.closedBit = true := hz
  have hxzb : lecticBit x z = true := hxz
  simp [hzb, hxzb] at hlast

end MathLibrary.Combinatorics.AttributeClosure.Examples.FourAttributes
