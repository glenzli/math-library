import MathLibrary.NetworkFlow.ResidualAdjacencyStorage

/-! # Stamped visits and a residual row scan -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow

/-- A predecessor is an actual residual label, so it disambiguates parallel arcs. -/
structure BFSCell (m : Nat) where
  stamp : Nat
  parent : Option (ResidualLabel m)
  level : Nat

/-- Every search advances the epoch. Old cells need no clearing. -/
structure BFSVisitTable (n m : Nat) where
  epoch : Nat
  cells : Vector (BFSCell m) n
  stamp_le_epoch : ∀ v, (cells.get v).stamp ≤ epoch

namespace BFSVisitTable

variable {n m : Nat}

def empty : BFSVisitTable n m where
  epoch := 0
  cells := Vector.replicate n ⟨0, none, 0⟩
  stamp_le_epoch := by simp [Vector.get]

def cell (table : BFSVisitTable n m) (v : Fin n) : BFSCell m :=
  table.cells.get v

abbrev Seen (table : BFSVisitTable n m) (v : Fin n) : Prop :=
  (table.cell v).stamp = table.epoch

private theorem get_write (cells : Vector (BFSCell m) n) (v w : Fin n) (value : BFSCell m) :
    (cells.set v.val value v.isLt).get w = if v = w then value else cells.get w := by
  by_cases e : v = w
  · subst w
    simp [Vector.get]
  · have h : v.val ≠ w.val := fun h => e (Fin.ext h)
    simp [Vector.get, e, h]

/-- Increment the epoch and write just the source cell. -/
def start (table : BFSVisitTable n m) (source : Fin n) : BFSVisitTable n m where
  epoch := table.epoch + 1
  cells := table.cells.set source.val ⟨table.epoch + 1, none, 0⟩ source.isLt
  stamp_le_epoch := by
    intro v
    rw [get_write]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (table.stamp_le_epoch v)

theorem start_cell (table : BFSVisitTable n m) (source v : Fin n) :
    (table.start source).cell v =
      if source = v then ⟨table.epoch + 1, none, 0⟩ else table.cell v := by
  simp [start, cell, get_write]

/-- Incrementing a valid epoch marks only the source, including when reusing a populated table.

Math Workspace anchor: h-2e230641f7fe387a -/
theorem start_seen (table : BFSVisitTable n m) (source v : Fin n) :
    (table.start source).Seen v ↔ v = source := by
  change ((table.start source).cell v).stamp = table.epoch + 1 ↔ _
  by_cases e : source = v
  · simp [start_cell, e]
  · have hv := table.stamp_le_epoch v
    have hn : (table.cell v).stamp ≠ table.epoch + 1 :=
      (Nat.lt_succ_of_le hv).ne
    simp [start_cell, e, Ne.symm e, hn]

def mark (table : BFSVisitTable n m) (v : Fin n) (parent : ResidualLabel m) (level : Nat) :
    BFSVisitTable n m where
  epoch := table.epoch
  cells := table.cells.set v.val ⟨table.epoch, some parent, level⟩ v.isLt
  stamp_le_epoch := by
    intro w
    rw [get_write]
    split
    · exact Nat.le_refl _
    · exact table.stamp_le_epoch w

theorem mark_cell (table : BFSVisitTable n m) (v w : Fin n) (a : ResidualLabel m) (d : Nat) :
    (table.mark v a d).cell w = if v = w then ⟨table.epoch, some a, d⟩ else table.cell w := by
  simp [mark, cell, get_write]

theorem mark_seen (table : BFSVisitTable n m) (v w : Fin n) (a : ResidualLabel m) (d : Nat) :
    (table.mark v a d).Seen w ↔ w = v ∨ table.Seen w := by
  change ((table.mark v a d).cell w).stamp = table.epoch ↔ _
  by_cases e : v = w
  · simp [mark_cell, e]
  · simp [mark_cell, e, Ne.symm e]

structure Scan (n m : Nat) where
  table : BFSVisitTable n m
  discovered : List (Fin n)
  work : Nat

/-- Visit each stored entry in order. A failed residual test costs at most four units
(list step and at most three array/comparison operations). An open arc also reads its
head and tests its visit cell. A discovery adds a cell write and a queue-cell allocation. -/
def scanRow (live : ResidualLabel m → Bool) (head : ResidualLabel m → Fin n) (depth : Nat) :
    List (ResidualLabel m) → BFSVisitTable n m → Scan n m
  | [], table => ⟨table, [], 0⟩
  | a :: rest, table =>
    if live a then
      let v := head a
      if table.Seen v then
        let next := scanRow live head depth rest table
        { next with work := next.work + 7 }
      else
        let next := scanRow live head depth rest (table.mark v a depth)
        { next with discovered := v :: next.discovered, work := next.work + 9 }
    else
      let next := scanRow live head depth rest table
      { next with work := next.work + 4 }

/-- Scanning a row costs at most nine units per stored entry in this operation model.

Math Workspace anchor: h-2e230641f7fe387a -/
theorem scanRow_work (live : ResidualLabel m → Bool) (head : ResidualLabel m → Fin n)
    (depth : Nat) (labels : List (ResidualLabel m)) (table : BFSVisitTable n m) :
    (scanRow live head depth labels table).work ≤ 9 * labels.length := by
  induction labels generalizing table with
  | nil => simp [scanRow]
  | cons a rest ih =>
    by_cases ha : live a = true
    · by_cases hv : table.Seen (head a)
      · simp only [scanRow, ha, if_true, if_pos hv, List.length_cons]
        have bound := ih table
        omega
      · simp only [scanRow, ha, if_true, if_neg hv, List.length_cons]
        have bound := ih (table.mark (head a) a depth)
        omega
    · simp only [scanRow, if_neg ha, List.length_cons]
      have bound := ih table
      omega

theorem scanRow_discovered_length (live : ResidualLabel m → Bool)
    (head : ResidualLabel m → Fin n) (depth : Nat) (labels : List (ResidualLabel m))
    (table : BFSVisitTable n m) :
    (scanRow live head depth labels table).discovered.length ≤ labels.length := by
  induction labels generalizing table with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    by_cases ha : live a = true
    · by_cases hv : table.Seen (head a)
      · simpa only [scanRow, ha, if_true, if_pos hv, List.length_cons] using
          Nat.le_succ_of_le (ih table)
      · simpa only [scanRow, ha, if_true, if_neg hv, List.length_cons] using
          Nat.succ_le_succ (ih (table.mark (head a) a depth))
    · simpa only [scanRow, if_neg ha, List.length_cons] using Nat.le_succ_of_le (ih table)

@[simp]
theorem scanRow_epoch (live : ResidualLabel m → Bool) (head : ResidualLabel m → Fin n)
    (depth : Nat) (labels : List (ResidualLabel m)) (table : BFSVisitTable n m) :
    (scanRow live head depth labels table).table.epoch = table.epoch := by
  induction labels generalizing table with
  | nil => rfl
  | cons a rest ih =>
    by_cases ha : live a = true
    · by_cases hv : table.Seen (head a)
      · simpa only [scanRow, ha, if_true, if_pos hv] using ih table
      · simpa only [scanRow, ha, if_true, if_neg hv, mark] using
          ih (table.mark (head a) a depth)
    · simpa only [scanRow, if_neg ha] using ih table

/-- A cell stamped before the scan retains its predecessor and distance. -/
theorem scanRow_preserves (live : ResidualLabel m → Bool) (head : ResidualLabel m → Fin n)
    (depth : Nat) (labels : List (ResidualLabel m)) (table : BFSVisitTable n m) (v : Fin n)
    (hv : table.Seen v) : (scanRow live head depth labels table).table.cell v = table.cell v := by
  induction labels generalizing table with
  | nil => rfl
  | cons a rest ih =>
    by_cases ha : live a = true
    · by_cases hh : table.Seen (head a)
      · simpa only [scanRow, ha, if_true, if_pos hh] using ih table hv
      · have hne : head a ≠ v := fun e => hh (e.symm ▸ hv)
        have hv' := (mark_seen table (head a) v a depth).2 (Or.inr hv)
        simpa only [scanRow, ha, if_true, if_neg hh, mark_cell, if_neg hne] using
          ih (table.mark (head a) a depth) hv'
    · simpa only [scanRow, if_neg ha] using ih table hv

/-- The list of discoveries contains precisely the previously unseen vertices with a live
incoming label in the row. Every such vertex occurs once, even with parallel arcs.

Math Workspace anchor: h-2e230641f7fe387a -/
theorem scanRow_discovered (live : ResidualLabel m → Bool) (head : ResidualLabel m → Fin n)
    (depth : Nat) (labels : List (ResidualLabel m)) (table : BFSVisitTable n m) :
    let out := scanRow live head depth labels table
    out.discovered.Nodup ∧
      (∀ v, v ∈ out.discovered ↔
        ¬ table.Seen v ∧ ∃ a ∈ labels, live a = true ∧ head a = v) ∧
      (∀ v, out.table.Seen v ↔ table.Seen v ∨ v ∈ out.discovered) := by
  induction labels generalizing table with
  | nil => simp [scanRow]
  | cons a rest ih =>
    by_cases ha : live a = true
    · by_cases hh : table.Seen (head a)
      · obtain ⟨nodup, mem, seen⟩ := ih table
        simp only [scanRow, ha, if_true, if_pos hh, List.mem_cons]
        refine ⟨nodup, ?_, seen⟩
        intro v
        rw [mem]
        constructor
        · rintro ⟨fresh, b, hb, hLive, hHead⟩
          exact ⟨fresh, b, Or.inr hb, hLive, hHead⟩
        · rintro ⟨fresh, b, rfl | hb, hLive, hHead⟩
          · exact (fresh (hHead ▸ hh)).elim
          · exact ⟨fresh, b, hb, hLive, hHead⟩
      · let updated := table.mark (head a) a depth
        obtain ⟨nodup, mem, seen⟩ := ih updated
        have marked (v : Fin n) : updated.Seen v ↔ v = head a ∨ table.Seen v :=
          mark_seen table (head a) v a depth
        simp only [scanRow, ha, if_true, if_neg hh]
        change (head a :: (scanRow live head depth rest updated).discovered).Nodup ∧ _
        refine ⟨List.nodup_cons.mpr ⟨fun h => (mem _ |>.mp h).1
          ((marked _).mpr (Or.inl rfl)), nodup⟩, ?_, ?_⟩
        · intro v
          change v ∈ head a :: (scanRow live head depth rest updated).discovered ↔ _
          rw [List.mem_cons, mem, marked]
          constructor
          · rintro (rfl | ⟨fresh, b, hb, hLive, hHead⟩)
            · exact ⟨hh, a, List.mem_cons_self, ha, rfl⟩
            · exact ⟨fun h => fresh (Or.inr h), b, List.mem_cons_of_mem _ hb, hLive, hHead⟩
          · rintro ⟨fresh, b, hb, hLive, hHead⟩
            by_cases h : v = head a
            · exact Or.inl h
            · refine Or.inr ⟨?_, b, ?_, hLive, hHead⟩
              · exact fun q => q.elim h fresh
              · rcases List.mem_cons.mp hb with rfl | hb
                · exact (h hHead.symm).elim
                · exact hb
        · intro v
          change (scanRow live head depth rest updated).table.Seen v ↔
            table.Seen v ∨ v ∈ head a :: (scanRow live head depth rest updated).discovered
          rw [seen, marked, List.mem_cons]
          tauto
    · obtain ⟨nodup, mem, seen⟩ := ih table
      simp only [scanRow, if_neg ha]
      refine ⟨nodup, ?_, seen⟩
      intro v
      rw [mem]
      constructor
      · rintro ⟨fresh, b, hb, hLive, hHead⟩
        exact ⟨fresh, b, List.mem_cons_of_mem _ hb, hLive, hHead⟩
      · rintro ⟨fresh, b, hb, hLive, hHead⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (ha hLive).elim
        · exact ⟨fresh, b, hb, hLive, hHead⟩

/-- Newly visited entries store an actual label and the requested new depth. -/
theorem scanRow_parent (live : ResidualLabel m → Bool) (head : ResidualLabel m → Fin n)
    (depth : Nat) (labels : List (ResidualLabel m)) (table : BFSVisitTable n m)
    (v : Fin n) (hv : v ∈ (scanRow live head depth labels table).discovered) :
    ∃ a ∈ labels, live a = true ∧ head a = v ∧
      (scanRow live head depth labels table).table.cell v = ⟨table.epoch, some a, depth⟩ := by
  induction labels generalizing table with
  | nil => simp [scanRow] at hv
  | cons a rest ih =>
    by_cases ha : live a = true
    · by_cases hh : table.Seen (head a)
      · simp only [scanRow, ha, if_true, if_pos hh] at hv ⊢
        obtain ⟨b, hb, hl, hd, hc⟩ := ih table hv
        exact ⟨b, List.mem_cons_of_mem _ hb, hl, hd, hc⟩
      · let updated := table.mark (head a) a depth
        simp only [scanRow, ha, if_true, if_neg hh] at hv ⊢
        change v ∈ head a :: (scanRow live head depth rest updated).discovered at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · have marked : updated.Seen (head a) :=
            (mark_seen table (head a) (head a) a depth).2 (Or.inl rfl)
          refine ⟨a, List.mem_cons_self, ha, rfl, ?_⟩
          exact (scanRow_preserves live head depth rest updated (head a) marked).trans
            (by simp [updated, mark_cell])
        · obtain ⟨b, hb, hl, hd, hc⟩ := ih updated hv
          exact ⟨b, List.mem_cons_of_mem _ hb, hl, hd, hc⟩
    · simp only [scanRow, if_neg ha] at hv ⊢
      obtain ⟨b, hb, hl, hd, hc⟩ := ih table hv
      exact ⟨b, List.mem_cons_of_mem _ hb, hl, hd, hc⟩

end BFSVisitTable
end MathLibrary.NetworkFlow
