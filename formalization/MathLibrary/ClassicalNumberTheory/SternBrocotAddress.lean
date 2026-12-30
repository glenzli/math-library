import MathLibrary.ClassicalNumberTheory.FareyFractions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory

/-- A finite address; false means left, true means right. -/
def sternBrocotInterval (x y : ℚ) : List Bool → ℚ × ℚ
  | [] => (x,y)
  | false :: w => sternBrocotInterval x (fareyMediant x y) w
  | true :: w => sternBrocotInterval (fareyMediant x y) y w

/-- The actual node inserted by the chosen address. -/
def sternBrocotNode (x y : ℚ) (w : List Bool) : ℚ :=
  fareyMediant (sternBrocotInterval x y w).1 (sternBrocotInterval x y w).2

/-- Exact integer coordinates of a reduced target in a unimodular interval. -/
def sternBrocotAlpha (y z : ℚ) : ℤ := y.num * z.den - z.num * y.den

def sternBrocotBeta (x z : ℚ) : ℤ := z.num * x.den - x.num * z.den

private theorem sb_det {x y : ℚ} (h : fareyDeterminant x y = 1) :
    fareyDeterminant x (fareyMediant x y) = 1 ∧
    fareyDeterminant (fareyMediant x y) y = 1 := by
  obtain ⟨hn,hd⟩ := fareyMediant_coordinates h
  simp only [fareyDeterminant,hn,hd,Nat.cast_add]
  unfold fareyDeterminant at h
  exact ⟨by linear_combination h,by linear_combination h⟩

/-- Formula (15.3), the exact decomposition and reducedness of coordinates,
with the left/right comparison and equality test.
Math Workspace anchor: h-169cac014fc0a8b2 -/
theorem stern_brocot_coordinates {x y z : ℚ} (h : fareyDeterminant x y = 1)
    (hx : x < z) (hy : z < y) :
    let α := sternBrocotAlpha y z
    let β := sternBrocotBeta x z
    0 < α ∧ 0 < β ∧
    z.num = α*x.num+β*y.num ∧
    (z.den : ℤ) = α*x.den+β*y.den ∧
    Nat.Coprime α.natAbs β.natAbs ∧
    ((fareyMediant x y).num * z.den - z.num * (fareyMediant x y).den = α-β) ∧
    (z < fareyMediant x y ↔ β < α) ∧
    (fareyMediant x y < z ↔ α < β) ∧
    (z = fareyMediant x y ↔ α = β) := by
  dsimp only
  let α := sternBrocotAlpha y z
  let β := sternBrocotBeta x z
  have ha : 0 < α := sub_pos.mpr ((Rat.lt_iff z y).mp hy)
  have hb : 0 < β := sub_pos.mpr ((Rat.lt_iff x z).mp hx)
  have hn : z.num = α*x.num+β*y.num := by
    dsimp [α,β,sternBrocotAlpha,sternBrocotBeta]
    unfold fareyDeterminant at h
    linear_combination -z.num*h
  have hd : (z.den : ℤ) = α*x.den+β*y.den := by
    dsimp [α,β,sternBrocotAlpha,sternBrocotBeta]
    unfold fareyDeterminant at h
    linear_combination -(z.den : ℤ)*h
  have hcop : Nat.Coprime α.natAbs β.natAbs := by
    have hA : (Int.gcd α β : ℤ) ∣ α := Int.gcd_dvd_left α β
    have hB : (Int.gcd α β : ℤ) ∣ β := Int.gcd_dvd_right α β
    have hnum : (Int.gcd α β : ℤ) ∣ z.num := by
      rw [hn]; exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_left hB _)
    have hden : (Int.gcd α β : ℤ) ∣ (z.den : ℤ) := by
      rw [hd]; exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_left hB _)
    have hg1 : Int.gcd α β ∣ z.num.natAbs := by
      have he := Int.natAbs_dvd_natAbs.mpr hnum
      simpa using he
    have hg2 : Int.gcd α β ∣ z.den := by
      exact_mod_cast hden
    have hg := Nat.dvd_gcd hg1 hg2
    rw [show Nat.gcd z.num.natAbs z.den = 1 from z.reduced] at hg
    exact Nat.dvd_one.mp hg
  obtain ⟨hmn,hmd⟩ := fareyMediant_coordinates h
  have hc : (fareyMediant x y).num*z.den-z.num*(fareyMediant x y).den = α-β := by
    rw [hmn,hmd,Nat.cast_add]
    dsimp [α,β,sternBrocotAlpha,sternBrocotBeta]; ring
  have hl : z < fareyMediant x y ↔ β < α := by
    rw [Rat.lt_iff]; omega
  have hr : fareyMediant x y < z ↔ α < β := by
    rw [Rat.lt_iff]; omega
  refine ⟨ha,hb,hn,hd,hcop,hc,hl,hr,?_⟩
  constructor
  · intro he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh|hh
    · have hc := hr.mpr hh
      rw [he] at hc
      exact (lt_irrefl _) hc
    · have hc := hl.mpr hh
      rw [he] at hc
      exact (lt_irrefl _) hc
  · intro he
    exact le_antisymm (le_of_not_gt (fun hh => (ne_of_lt (hr.mp hh)) he))
      (le_of_not_gt (fun hh => (ne_of_gt (hl.mp hh)) he))

/-- The two positive coprime coordinates at a hit are both one.
Math Workspace anchor: h-169cac014fc0a8b2 -/
theorem stern_brocot_hit_coordinates {x y z : ℚ} (h : fareyDeterminant x y = 1)
    (he : z = fareyMediant x y) :
    sternBrocotAlpha y z = 1 ∧ sternBrocotBeta x z = 1 := by
  obtain ⟨hn,hd⟩ := fareyMediant_coordinates h
  rw [he]
  simp only [sternBrocotAlpha,sternBrocotBeta,hn,hd,Nat.cast_add]
  unfold fareyDeterminant at h
  exact ⟨by linear_combination h,by linear_combination h⟩

/-- Changing the endpoint basis by a mediant gives the exact subtraction updates.
Math Workspace anchor: h-169cac014fc0a8b2 -/
theorem stern_brocot_coordinate_steps {x y z : ℚ} (h : fareyDeterminant x y = 1) :
    sternBrocotAlpha (fareyMediant x y) z = sternBrocotAlpha y z - sternBrocotBeta x z ∧
    sternBrocotBeta (fareyMediant x y) z = sternBrocotBeta x z - sternBrocotAlpha y z := by
  obtain ⟨hn,hd⟩ := fareyMediant_coordinates h
  simp only [sternBrocotAlpha,sternBrocotBeta,hn,hd,Nat.cast_add]
  constructor <;> ring

/-- All addresses insert a reduced fraction strictly inside their given
unimodular interval, itself having unit-determinant endpoints.
Math Workspace anchor: h-169cac014fc0a8b2 -/
theorem stern_brocot_node_inside (w : List Bool) (x y : ℚ)
    (h : fareyDeterminant x y = 1) :
    x < sternBrocotNode x y w ∧ sternBrocotNode x y w < y ∧
    fareyDeterminant (sternBrocotInterval x y w).1 (sternBrocotInterval x y w).2 = 1 := by
  induction w generalizing x y with
  | nil =>
    exact ⟨(fareyMediant_between h).1,(fareyMediant_between h).2,h⟩
  | cons b w ih =>
    cases b
    · obtain ⟨ha,hb,hc⟩ := ih x (fareyMediant x y) (sb_det h).1
      exact ⟨ha,hb.trans (fareyMediant_between h).2,hc⟩
    · obtain ⟨ha,hb,hc⟩ := ih (fareyMediant x y) y (sb_det h).2
      exact ⟨(fareyMediant_between h).1.trans ha,hb,hc⟩

private theorem sb_node_unique (w v : List Bool) (x y : ℚ)
    (h : fareyDeterminant x y = 1)
    (he : sternBrocotNode x y w = sternBrocotNode x y v) : w=v := by
  induction w generalizing v x y with
  | nil =>
    cases v with
    | nil => rfl
    | cons c v =>
      cases c
      · have hh := (stern_brocot_node_inside v x (fareyMediant x y) (sb_det h).1).2.1
        change fareyMediant x y = sternBrocotNode x (fareyMediant x y) v at he
        exact False.elim ((ne_of_gt hh) he)
      · have hh := (stern_brocot_node_inside v (fareyMediant x y) y (sb_det h).2).1
        change fareyMediant x y = sternBrocotNode (fareyMediant x y) y v at he
        exact False.elim ((ne_of_lt hh) he)
  | cons b w ih =>
    cases v with
    | nil =>
      cases b
      · have hh := (stern_brocot_node_inside w x (fareyMediant x y) (sb_det h).1).2.1
        exact False.elim ((ne_of_lt hh) he)
      · have hh := (stern_brocot_node_inside w (fareyMediant x y) y (sb_det h).2).1
        exact False.elim ((ne_of_gt hh) he)
    | cons c v =>
      cases b <;> cases c
      · exact congrArg (List.cons false) (ih v x (fareyMediant x y) (sb_det h).1 he)
      · have hl := (stern_brocot_node_inside w x (fareyMediant x y) (sb_det h).1).2.1
        have hr := (stern_brocot_node_inside v (fareyMediant x y) y (sb_det h).2).1
        exact False.elim ((ne_of_lt (hl.trans hr)) he)
      · have hl := (stern_brocot_node_inside v x (fareyMediant x y) (sb_det h).1).2.1
        have hr := (stern_brocot_node_inside w (fareyMediant x y) y (sb_det h).2).1
        exact False.elim ((ne_of_gt (hl.trans hr)) he)
      · exact congrArg (List.cons true) (ih v (fareyMediant x y) y (sb_det h).2 he)

private theorem sb_exists_by_measure (n : ℕ) (x y z : ℚ)
    (h : fareyDeterminant x y = 1) (hx : x < z) (hy : z < y)
    (hm : (sternBrocotAlpha y z + sternBrocotBeta x z).toNat = n) :
    ∃ w : List Bool, sternBrocotNode x y w = z := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨ha,hb,_,_,_,_,hl,hr,he⟩ := stern_brocot_coordinates h hx hy
    obtain ⟨hA,hB⟩ := stern_brocot_coordinate_steps (z := z) h
    rcases lt_trichotomy (sternBrocotAlpha y z) (sternBrocotBeta x z) with hh|hh|hh
    · have hsmall : (sternBrocotAlpha y z + sternBrocotBeta (fareyMediant x y) z).toNat < n := by
        rw [hB,←hm]; omega
      obtain ⟨w,hw⟩ := ih _ hsmall (fareyMediant x y) y (sb_det h).2 (hr.mpr hh) hy rfl
      exact ⟨true::w,hw⟩
    · exact ⟨[],(he.mpr hh).symm⟩
    · have hsmall : (sternBrocotAlpha (fareyMediant x y) z + sternBrocotBeta x z).toNat < n := by
        rw [hA,←hm]; omega
      obtain ⟨w,hw⟩ := ih _ hsmall x (fareyMediant x y) (sb_det h).1 hx (hl.mpr hh) rfl
      exact ⟨false::w,hw⟩

/-- General finite unique address in any unimodular interval.
Math Workspace anchor: h-169cac014fc0a8b2 -/
theorem stern_brocot_unique_address {x y z : ℚ} (h : fareyDeterminant x y = 1)
    (hx : x < z) (hy : z < y) :
    ∃! w : List Bool, sternBrocotNode x y w = z := by
  obtain ⟨w,hw⟩ := sb_exists_by_measure _ x y z h hx hy rfl
  exact ⟨w,hw,fun v hv => sb_node_unique v w x y h (hv.trans hw.symm)⟩

/-- Every reduced rational strictly in (0,1) appears at exactly one finite address.
Math Workspace anchor: h-169cac014fc0a8b2 -/
theorem stern_brocot_unit_interval {z : ℚ} (hx : 0 < z) (hy : z < 1) :
    ∃! w : List Bool, sternBrocotNode 0 1 w = z :=
  stern_brocot_unique_address (by decide +kernel) hx hy

/-- The exact worked trace, including all mediants, all coordinate pairs,
comparisons, final interval and insertion denominator.
Math Workspace anchor: h-db542dfc19ca6f3f -/
theorem stern_brocot_five_twelfths :
    let prefixes : List (List Bool) := [[],[false],[false,true],[false,true,true],[false,true,true,false]]
    prefixes.map (sternBrocotNode 0 1) = [1/2,1/3,2/5,3/7,5/12] ∧
    prefixes.map (fun w =>
      let xy := sternBrocotInterval 0 1 w
      (sternBrocotAlpha xy.2 (5/12),sternBrocotBeta xy.1 (5/12))) =
        [(7,5),(2,5),(2,3),(2,1),(1,1)] ∧
    sternBrocotInterval 0 1 [false,true,true,false] = ((2/5 : ℚ),3/7) ∧
    fareyDeterminant (2/5 : ℚ) (3/7 : ℚ) = 1 ∧
    (sternBrocotNode 0 1 [false,true,true,false]).den = 12 := by
  decide +kernel

/-- The computed address is the unique actual insertion.
Math Workspace anchor: h-db542dfc19ca6f3f -/
theorem stern_brocot_five_twelfths_unique (w : List Bool) :
    sternBrocotNode 0 1 w = (5/12 : ℚ) ↔ w = [false,true,true,false] := by
  constructor
  · intro h
    exact sb_node_unique w [false,true,true,false] 0 1 (by decide +kernel)
      (h.trans (by decide +kernel))
  · rintro rfl
    decide +kernel

end MathLibrary.ClassicalNumberTheory
