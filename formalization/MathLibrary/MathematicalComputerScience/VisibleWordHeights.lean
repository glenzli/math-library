import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Ring.Int

/-! Height of a word over disjoint call, return, and internal alphabets. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

universe u v w

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (Letter). -/
inductive Letter (C : Type u) (R : Type v) (I : Type w) where
  | call (letter : C)
  | ret (letter : R)
  | internal (letter : I)
  deriving DecidableEq

variable {C : Type u} {R : Type v} {I : Type w}

def isCall : Letter C R I → Bool
  | .call _ => true
  | _ => false

def isReturn : Letter C R I → Bool
  | .ret _ => true
  | _ => false

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (balance). -/
def balance (word : List (Letter C R I)) : ℤ :=
  (word.countP isCall : ℤ) - (word.countP isReturn : ℤ)

def letterBalance : Letter C R I → ℤ
  | .call _ => 1
  | .ret _ => -1
  | .internal _ => 0

@[simp] theorem balance_nil : balance ([] : List (Letter C R I)) = 0 := rfl

theorem balance_cons (letter : Letter C R I) (word : List (Letter C R I)) :
    balance (letter :: word) = letterBalance letter + balance word := by
  cases letter <;> simp [balance,letterBalance,isCall,isReturn] <;> omega

theorem balance_append (left right : List (Letter C R I)) :
    balance (left ++ right) = balance left + balance right := by
  simp only [balance,List.countP_append,Nat.cast_add]
  omega

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (WellMatched). -/
def WellMatched (word : List (Letter C R I)) : Prop :=
  balance word = 0 ∧ ∀ prefixWord remainder, word = prefixWord ++ remainder → 0 ≤ balance prefixWord

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (heightStep). -/
def heightStep : ℕ → Letter C R I → Option ℕ
  | height, .call _ => some (height + 1)
  | 0, .ret _ => none
  | height+1, .ret _ => some height
  | height, .internal _ => some height

abbrev readHeight (start : ℕ) (word : List (Letter C R I)) : Option ℕ :=
  word.foldlM heightStep start

theorem read_height_append (start : ℕ) (left right : List (Letter C R I)) :
    readHeight start (left ++ right) = (readHeight start left >>= fun height => readHeight height right) :=
  List.foldlM_append

theorem height_step_iff (start finish : ℕ) (letter : Letter C R I) :
    heightStep start letter = some finish ↔ (start : ℤ) + letterBalance letter = finish := by
  cases letter with
  | call letter => simp [heightStep,letterBalance]; omega
  | ret letter =>
    cases start <;> simp [heightStep,letterBalance]
  | internal letter => simp [heightStep,letterBalance]

theorem height_scan_balance {word : List (Letter C R I)} {start finish : ℕ}
    (read : readHeight start word = some finish) : (start : ℤ) + balance word = finish := by
  induction word generalizing start with
  | nil =>
    change some start = some finish at read
    obtain rfl := Option.some.inj read
    simp
  | cons letter rest ih =>
    change (heightStep start letter >>= fun next => readHeight next rest) = some finish at read
    cases step : heightStep start letter with
    | none => simp [step] at read
    | some next =>
      have continues : readHeight next rest = some finish := by simpa [step] using read
      have first := (height_step_iff start next letter).mp step
      have further := ih continues
      rw [balance_cons]
      omega

private theorem height_scan_exists_of_prefixes {word : List (Letter C R I)} {start : ℕ}
    (safe : ∀ prefixWord remainder, word = prefixWord ++ remainder → 0 ≤ (start : ℤ) + balance prefixWord) :
    ∃ finish, readHeight start word = some finish := by
  induction word generalizing start with
  | nil => exact ⟨start,rfl⟩
  | cons letter rest ih =>
    have safeStep : 0 ≤ (start : ℤ) + letterBalance letter := by
      simpa only [balance_cons,balance_nil,add_zero] using safe [letter] rest rfl
    let next := ((start : ℤ) + letterBalance letter).toNat
    have eq : (start : ℤ) + letterBalance letter = next := (Int.toNat_of_nonneg safeStep).symm
    have step : heightStep start letter = some next := (height_step_iff start next letter).mpr eq
    have restSafe (prefixWord remainder : List (Letter C R I)) (split : rest = prefixWord ++ remainder) :
        0 ≤ (next : ℤ) + balance prefixWord := by
      have prefixSafe := safe (letter :: prefixWord) remainder (by rw [split]; rfl)
      rw [balance_cons] at prefixSafe
      omega
    obtain ⟨finish,continues⟩ := ih restSafe
    refine ⟨finish,?_⟩
    change (heightStep start letter >>= fun next => readHeight next rest) = some finish
    simpa [step] using continues

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (height_scan_iff). -/
theorem height_scan_iff {word : List (Letter C R I)} {start finish : ℕ} :
    readHeight start word = some finish ↔ (start : ℤ) + balance word = finish ∧
      ∀ prefixWord remainder, word = prefixWord ++ remainder → 0 ≤ (start : ℤ) + balance prefixWord := by
  constructor
  · intro reads
    refine ⟨height_scan_balance reads,?_⟩
    intro prefixWord remainder split
    rw [split] at reads
    change (prefixWord ++ remainder).foldlM heightStep start = _ at reads
    rw [List.foldlM_append] at reads
    change (readHeight start prefixWord >>= fun h => readHeight h remainder) = some finish at reads
    cases prefixReads : readHeight start prefixWord with
    | none => simp [prefixReads] at reads
    | some intermediate =>
      rw [height_scan_balance prefixReads]
      exact Int.natCast_nonneg intermediate
  · rintro ⟨ends,safe⟩
    obtain ⟨endHeight,reads⟩ := height_scan_exists_of_prefixes safe
    have sameHeight := height_scan_balance reads
    have same : endHeight = finish := by omega
    exact reads.trans (congrArg some same)

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (well_matched_iff_height). -/
theorem well_matched_iff_height {word : List (Letter C R I)} :
    WellMatched word ↔ readHeight 0 word = some 0 := by
  simp only [WellMatched,height_scan_iff,Nat.cast_zero,zero_add]

theorem height_scan_raise_start {word : List (Letter C R I)} {start finish : ℕ}
    (reads : readHeight start word = some finish) (base : ℕ) :
    readHeight (start+base) word = some (finish+base) := by
  obtain ⟨ends,safe⟩ := height_scan_iff.mp reads
  apply height_scan_iff.mpr
  constructor
  · push_cast
    omega
  · intro prefixWord remainder split
    have height := safe prefixWord remainder split
    simp only [Nat.cast_add]
    omega

theorem map_optional_run {S T A : Type*} (step : S → A → Option S) (target : T → A → Option T)
    (project : S → T)
    (commutes : ∀ state letter, (step state letter).map project = target (project state) letter)
    (start : S) (word : List A) :
    (word.foldlM step start).map project = word.foldlM target (project start) := by
  induction word generalizing start with
  | nil => rfl
  | cons letter rest ih =>
    change ((step start letter >>= fun next => rest.foldlM step next).map project) =
      (target (project start) letter >>= fun next => rest.foldlM target next)
    rw [← commutes]
    cases step start letter with
    | none => rfl
    | some next => exact ih next

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
