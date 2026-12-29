import MathLibrary.MathematicalComputerScience.VisibleSaturationCorrectness

/-! Materialize each synchronous table and stop when its support is unchanged. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

variable {C R I Q G : Type*} [DecidableEq Q]

namespace SaturationSearch

variable (search : SaturationSearch C R I Q G)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (cacheWitnesses). -/
def cacheWitnesses (table : WitnessTable C R I Q G) : WitnessTable C R I Q G :=
  let entries := (search.states.product search.states).values.map (fun (p, q) => ((p, q), table p q))
  fun p q => (entries.findSome? (fun (pair, result) => if pair = (p, q) then some result else none)).join

/-- Math Workspace anchor: h-4c027a91b3d40e64 (cache_witnesses_eq). -/
theorem cache_witnesses_eq (table : WitnessTable C R I Q G) : search.cacheWitnesses table = table := by
  funext p q
  let pairs := search.states.product search.states
  let entries := pairs.values.map (fun (s, t) => ((s, t), table s t))
  let lookup := fun row : (Q × Q) × Option (SaturationRecipe C R I Q G) =>
    if row.1 = (p, q) then some row.2 else none
  change (entries.findSome? lookup).join = table p q
  cases found : entries.findSome? lookup with
  | none =>
    have row : ((p, q), table p q) ∈ entries := List.mem_map.mpr ⟨(p, q), pairs.complete _, rfl⟩
    have missed := (List.findSome?_eq_none_iff.mp found) _ row
    simp [lookup] at missed
  | some result =>
    obtain ⟨row, member, reads⟩ := chosen_rule_mem found
    obtain ⟨⟨s, t⟩, _, rfl⟩ := List.mem_map.mp member
    by_cases same : (s, t) = (p, q)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      simpa [lookup] using reads.symm
    · simp [lookup, same] at reads

end SaturationSearch

namespace VPA

variable (machine : VPA C R I Q G) (search : SaturationSearch C R I Q G)
variable [Fintype Q] [DecidableEq G]

private def tableSupport (table : WitnessTable C R I Q G) : Summary Q :=
  Finset.univ.filter (fun (p, q) => (table p q).isSome)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (storedRounds). -/
def storedRounds : ℕ → WitnessTable C R I Q G → WitnessTable C R I Q G
  | 0, table => table
  | fuel + 1, table =>
    let next := search.cacheWitnesses (machine.growWitnesses search table)
    if tableSupport table = tableSupport next then table else storedRounds fuel next

omit [Fintype Q] in
private theorem round_constant_after {n : ℕ}
    (fixed : machine.saturationRound search (n + 1) = machine.saturationRound search n) (extra : ℕ) :
    machine.saturationRound search (n + extra) = machine.saturationRound search n := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [Nat.add_succ, saturationRound, ih]
    exact fixed

/-- Math Workspace anchor: h-4c027a91b3d40e64 (stored_rounds_eq). -/
theorem stored_rounds_eq (fuel n : ℕ) :
    machine.storedRounds search fuel (machine.saturationRound search n) =
      machine.saturationRound search (n + fuel) := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rw [storedRounds, search.cache_witnesses_eq]
    change (if machine.roundPairs search n = machine.roundPairs search (n + 1) then
        machine.saturationRound search n
      else machine.storedRounds search fuel (machine.saturationRound search (n + 1))) = _
    split
    · rename_i noChange
      exact (machine.round_constant_after search (machine.table_fixed_of_pairs_fixed search noChange) _).symm
    · rw [ih, show n + 1 + fuel = n + (fuel + 1) by omega]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (stabilizedWitnesses). -/
def stabilizedWitnesses : WitnessTable C R I Q G :=
  machine.storedRounds search (Fintype.card Q ^ 2) (search.cacheWitnesses (machine.seedWitnesses search))

/-- Math Workspace anchor: h-4c027a91b3d40e64 (stabilized_witnesses_eq). -/
theorem stabilized_witnesses_eq :
    machine.stabilizedWitnesses search = machine.saturationRound search (Fintype.card Q ^ 2) := by
  rw [stabilizedWitnesses, search.cache_witnesses_eq]
  simpa only [Nat.zero_add] using machine.stored_rounds_eq search (Fintype.card Q ^ 2) 0

end VPA
end MathLibrary.MathematicalComputerScience.VisiblyPushdown
