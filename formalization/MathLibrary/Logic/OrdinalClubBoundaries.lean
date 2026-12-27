import MathLibrary.Logic.ClubStationary
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace MathLibrary.Logic.OrdinalClubBoundaries

open Cardinal Ordinal Set Order
open MathLibrary.Logic.ClubStationary
universe u

/-- The source's initial ordinal at the actual finite aleph index 2n+e. -/
noncomputable def parityPoint (e n : ℕ) : Ordinal.{u} :=
  (Cardinal.aleph ((2*n+e : ℕ) : Ordinal.{u})).ord

noncomputable def parityClub (e : ℕ) : Set Ordinal.{u} := Set.range (parityPoint e)

private theorem parityPoint_mono (e : ℕ) : StrictMono (parityPoint.{u} e) := by
  intro m n hmn
  rw [parityPoint, parityPoint, Cardinal.ord_lt_ord, Cardinal.aleph_lt_aleph, Nat.cast_lt]
  omega

private theorem parityPoint_lt (e n : ℕ) :
    parityPoint.{u} e n < (Cardinal.aleph (ω : Ordinal.{u})).ord := by
  rw [parityPoint, Cardinal.ord_lt_ord, Cardinal.aleph_lt_aleph]
  exact Ordinal.natCast_lt_omega0 _

private theorem parityPoint_cofinal (e : ℕ) (β : Ordinal.{u})
    (hβ : β < (Cardinal.aleph (ω : Ordinal.{u})).ord) :
    ∃ n : ℕ, β < parityPoint e n := by
  rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0, Ordinal.iSup_ord] at hβ
  obtain ⟨a,ha⟩ := Ordinal.lt_iSup_iff.mp hβ
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp (show a.1 < ω from a.2)
  have h : β < (Cardinal.aleph (n : Ordinal.{u})).ord := by simpa [hn] using ha
  refine ⟨n,h.trans_le ?_⟩
  rw [parityPoint, Cardinal.ord_le_ord]
  apply Cardinal.isNormal_aleph.monotone
  exact Nat.cast_le.mpr (by omega)

private theorem parity_initial_finite (e : ℕ) {δ : Ordinal.{u}}
    (hδ : δ < (Cardinal.aleph (ω : Ordinal.{u})).ord) :
    (parityClub e ∩ Iio δ).Finite := by
  obtain ⟨N,hN⟩ := parityPoint_cofinal e δ hδ
  refine ((Set.finite_Iio N).image (parityPoint e)).subset ?_
  rintro a ⟨⟨n,rfl⟩,ha⟩
  have hn : n < N := by
    by_contra! hn
    exact (not_lt_of_ge ((parityPoint_mono e).monotone hn)) (ha.trans hN)
  exact ⟨n,hn,rfl⟩

theorem parity_isClub (e : ℕ) :
    Club (Cardinal.aleph (ω : Ordinal.{u})) (parityClub e) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨n,rfl⟩
    exact parityPoint_lt e n
  · intro δ hδ hlim hsup
    by_cases hne : (parityClub e ∩ Iio δ).Nonempty
    · have hm := hne.csSup_mem (parity_initial_finite e hδ)
      rw [hsup] at hm
      exact False.elim (lt_irrefl δ hm.2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne,csSup_empty] at hsup
      exact False.elim (hlim.bot_lt.ne hsup)
  · intro β hβ
    obtain ⟨n,hn⟩ := parityPoint_cofinal e β hβ
    exact ⟨parityPoint e n,⟨n,rfl⟩,hn⟩

theorem even_odd_disjoint : Disjoint (parityClub.{u} 0) (parityClub 1) := by
  apply Set.disjoint_left.mpr
  rintro a ⟨n,rfl⟩ ⟨m,h⟩
  have he : (2*m+1 : ℕ) = 2*n+0 := by
    apply Nat.cast_injective (R := Ordinal.{u})
    exact Cardinal.isNormal_aleph.strictMono.injective (Cardinal.ord_injective h)
  omega

/-- Actual source Exercise 19.4: both concrete subsets are closed unbounded
in the singular initial ordinal, but have empty intersection. Its
cofinality is ω and it fails regularity.
Math Workspace anchor: h-70f0d860d92be5a4 -/
theorem singular_disjoint_clubs :
    Club (Cardinal.aleph (ω : Ordinal.{u})) (parityClub 0) ∧
    Club (Cardinal.aleph (ω : Ordinal.{u})) (parityClub 1) ∧
    Disjoint (parityClub.{u} 0) (parityClub 1) ∧
    (Cardinal.aleph (ω : Ordinal.{u})).ord.cof = ℵ₀ ∧
    ¬ (Cardinal.aleph (ω : Ordinal.{u})).IsRegular := by
  have hcof : (Cardinal.aleph (ω : Ordinal.{u})).ord.cof = ℵ₀ := by
    rw [Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  refine ⟨parity_isClub 0,parity_isClub 1,even_odd_disjoint,hcof,?_⟩
  intro hr
  have hlt : ℵ₀ < Cardinal.aleph (ω : Ordinal.{u}) := by
    rw [← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]
    exact Ordinal.omega0_pos
  exact hlt.ne (hcof.symm.trans hr.cof_ord)

/-- Real tails of the initial ordinal: a∈C_i iff i+ω ≤ a < κ.ord. -/
def omegaTail (κ : Cardinal.{u}) (i : Ordinal.{u}) (_ : i < κ.ord) :
    Set Ordinal.{u} := {a | a < κ.ord ∧ i + ω ≤ a}

/-- The source Exercise 19.5, more generally for any initial ordinal.
The genuine diagonal intersection consists exactly of zero and nonzero
limit ordinals within that domain. -/
theorem omega_tail_diagonal (κ : Cardinal.{u}) :
    diagonal κ (omegaTail κ) = {a | a < κ.ord ∧ (a = 0 ∨ IsSuccLimit a)} := by
  ext a
  constructor
  · rintro ⟨ha,hC⟩
    refine ⟨ha,?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with h0 | hs | hl
    · exact Or.inl h0
    · obtain ⟨b,rfl⟩ := hs
      have hb : b < succ b := Order.lt_succ b
      have hbad := (hC b (hb.trans ha) hb).2
      have hlt : succ b < b + ω := by
        rw [succ_eq_add_one]
        exact (Ordinal.isNormal_add_right b).strictMono Ordinal.one_lt_omega0
      exact False.elim (not_le_of_gt hlt hbad)
    · exact Or.inr hl
  · rintro ⟨ha,h0|hl⟩
    · subst a
      exact ⟨ha,fun _ _ hi => False.elim (not_lt_of_ge bot_le hi)⟩
    · refine ⟨ha,fun i hi hia => ⟨ha,?_⟩⟩
      apply (Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).mpr
      intro d hd
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hd
      exact (hl.add_natCast_lt hia n).le

/-- Exact specialization to the first uncountable initial ordinal.
Math Workspace anchor: h-7ac3af9736b31530 -/
theorem omega_one_tail_diagonal :
    diagonal (Cardinal.aleph (1 : Ordinal.{u})) (omegaTail _) =
    {a : Ordinal.{u} | a < (ω₁ : Ordinal.{u}) ∧ (a = 0 ∨ IsSuccLimit a)} := by
  simpa only [Cardinal.ord_aleph] using omega_tail_diagonal (Cardinal.aleph (1 : Ordinal.{u}))

end MathLibrary.Logic.OrdinalClubBoundaries
