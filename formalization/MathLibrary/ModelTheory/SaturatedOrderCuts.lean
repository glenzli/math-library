import MathLibrary.ModelTheory.CountableSaturation
import MathLibrary.ModelTheory.PrincipalUltraproduct
import Mathlib.ModelTheory.Order

/-!
# Countable cuts in saturated orders

Finite lower and upper bounds reduce to their extreme bounds. Density and the
absence of endpoints handle the four cases, including an empty side.
-/

set_option autoImplicit false

open Filter FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u

private local instance {M : Type u} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

private def orderCutFormula {M : Type u} (boundary : M ⊕ M) : Language.order.BoundedFormula M 1 :=
  let x : Language.order.Term (M ⊕ Fin 1) := Term.var (Sum.inr 0)
  match boundary with
  | Sum.inl a => (x.le (Term.var (Sum.inl a))).not
  | Sum.inr b => ((Term.var (Sum.inl b)).le x).not

private theorem realize_orderCutFormula {M : Type u} [LinearOrder M] (boundary : M ⊕ M)
    (x : Fin 1 → M) :
    (orderCutFormula boundary).Realize id x ↔
      Sum.elim (fun a => a < x 0) (fun b => x 0 < b) boundary := by
  cases boundary with
  | inl a =>
    change ¬ x 0 ≤ a ↔ a < x 0
    exact not_le
  | inr b =>
    change ¬ b ≤ x 0 ↔ x 0 < b
    exact not_le

/-- Finite compatible bounds in a dense linear order without endpoints have a common interior point. -/
theorem exists_between_finsets {M : Type u} [LinearOrder M] [DenselyOrdered M]
    [NoBotOrder M] [NoTopOrder M] [Nonempty M] (lo hi : Finset M)
    (cross : ∀ a ∈ lo, ∀ b ∈ hi, a < b) :
    ∃ c : M, (∀ a ∈ lo, a < c) ∧ (∀ b ∈ hi, c < b) := by
  classical
  by_cases hasLower : lo.Nonempty
  · let a := lo.max' hasLower
    by_cases hasUpper : hi.Nonempty
    · let b := hi.min' hasUpper
      obtain ⟨c, ac, cb⟩ := exists_between (cross a (Finset.max'_mem _ _) b (Finset.min'_mem _ _))
      exact ⟨c, fun _ ha => lt_of_le_of_lt (Finset.le_max' _ _ ha) ac,
        fun _ hb => lt_of_lt_of_le cb (Finset.min'_le _ _ hb)⟩
    · obtain ⟨c, h⟩ := exists_not_le a
      have ac : a < c := lt_of_not_ge h
      exact ⟨c, fun _ ha => lt_of_le_of_lt (Finset.le_max' _ _ ha) ac,
        fun b hb => (hasUpper ⟨b,hb⟩).elim⟩
  · by_cases hasUpper : hi.Nonempty
    · let b := hi.min' hasUpper
      obtain ⟨c, h⟩ := exists_not_ge b
      have cb : c < b := lt_of_not_ge h
      exact ⟨c, fun a ha => (hasLower ⟨a,ha⟩).elim,
        fun _ hb => lt_of_lt_of_le cb (Finset.min'_le _ _ hb)⟩
    · exact ⟨Classical.choice ‹Nonempty M›, fun a ha => (hasLower ⟨a,ha⟩).elim,
        fun b hb => (hasUpper ⟨b,hb⟩).elim⟩

/-- Math Workspace anchor: h-27c3a81dd963d657 (A joint point for the two sides).
A countably saturated dense linear order without endpoints realizes every countable cut. -/
theorem realize_countable_order_cut {M : Type u} [LinearOrder M] [DenselyOrdered M]
    [NoBotOrder M] [NoTopOrder M] [Nonempty M] (sat : CountablySaturated Language.order M)
    {A B : Set M} (countA : A.Countable) (countB : B.Countable)
    (cross : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ c : M, (∀ a ∈ A, a < c) ∧ (∀ b ∈ B, c < b) := by
  classical
  let Boundary := A ⊕ B
  let side (x : Boundary) : M ⊕ M := Sum.map Subtype.val Subtype.val x
  let formula (x : Boundary) := orderCutFormula (side x)
  let p := Set.range formula
  letI : Countable A := countA
  letI : Countable B := countB
  have finite (Γ : Finset p) : ∃ c : Fin 1 → M, ∀ φ ∈ Γ, φ.val.Realize id c := by
    have bounds (φ : p) : ∃ x : Boundary, formula x = φ.val := φ.property
    choose selected equal using bounds
    let lower (x : Boundary) : Finset M := Sum.elim (fun a : A => {a.val}) (fun _ : B => ∅) x
    let upper (x : Boundary) : Finset M := Sum.elim (fun _ : A => ∅) (fun b : B => {b.val}) x
    let lo := Γ.biUnion (fun φ => lower (selected φ))
    let hi := Γ.biUnion (fun φ => upper (selected φ))
    have lo_subset (a : M) (ha : a ∈ lo) : a ∈ A := by
      obtain ⟨φ, _, inLower⟩ := Finset.mem_biUnion.mp ha
      cases h : selected φ with
      | inl value =>
        rw [h] at inLower
        obtain rfl := Finset.mem_singleton.mp inLower
        exact value.property
      | inr value => simp [h, lower] at inLower
    have hi_subset (b : M) (hb : b ∈ hi) : b ∈ B := by
      obtain ⟨φ, _, inUpper⟩ := Finset.mem_biUnion.mp hb
      cases h : selected φ with
      | inl value => simp [h, upper] at inUpper
      | inr value =>
        rw [h] at inUpper
        obtain rfl := Finset.mem_singleton.mp inUpper
        exact value.property
    obtain ⟨c, above, below⟩ := exists_between_finsets lo hi (fun a ha b hb =>
      cross a (lo_subset a ha) b (hi_subset b hb))
    refine ⟨fun _ => c, fun φ ht => ?_⟩
    rw [← equal φ]
    apply (realize_orderCutFormula (side (selected φ)) (fun _ => c)).mpr
    cases h : selected φ with
    | inl a =>
      change a.val < c
      apply above
      apply Finset.mem_biUnion.mpr
      exact ⟨φ,ht,by simp [h, lower]⟩
    | inr b =>
      change c < b.val
      apply below
      apply Finset.mem_biUnion.mpr
      exact ⟨φ,ht,by simp [h, upper]⟩
  obtain ⟨c, hc⟩ := sat 1 p (Set.countable_range _) finite
  exact ⟨c 0, fun a ha =>
    (realize_orderCutFormula (Sum.inl a) c).mp (hc _ ⟨Sum.inl ⟨a,ha⟩, rfl⟩),
    fun b hb => (realize_orderCutFormula (Sum.inr b) c).mp (hc _ ⟨Sum.inr ⟨b,hb⟩, rfl⟩)⟩

/-- Math Workspace anchor: h-27c3a81dd963d657 (No countable cofinal subset).
Every countable subset of a saturated dense order has a strict upper bound. -/
theorem countable_subset_not_cofinal_of_countablySaturated
    {M : Type u} [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (sat : CountablySaturated Language.order M) {A : Set M} (countA : A.Countable) :
    ¬ ∀ c : M, ∃ a ∈ A, c ≤ a := by
  obtain ⟨c, upper, _⟩ := realize_countable_order_cut sat countA
    (Set.countable_empty : (∅ : Set M).Countable) (by simp)
  rintro cofinal
  obtain ⟨a, ha, ca⟩ := cofinal c
  exact (not_le_of_gt (upper a ha)) ca

private abbrev NatPrincipalProduct (i₀ : ℕ) :=
  (↑(pure i₀ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ => ℕ)

private def aboveDiagonalNat (i₀ n : ℕ) : Language.order.BoundedFormula (NatPrincipalProduct i₀) 1 :=
  orderCutFormula (Sum.inl (↑(fun _ : ℕ => n) : NatPrincipalProduct i₀))

/-- Math Workspace anchor: h-9637b12af9ee71a6 (The unrealized type in a principal product).
In the principal product of natural orders, every finite prefix of the old
lower-bound requirements has a witness but the whole family has no witness. -/
theorem principal_nat_product_unbounded_type_not_realized (i₀ : ℕ) :
    (∀ k : ℕ, ∃ x : NatPrincipalProduct i₀, ∀ n < k,
      (aboveDiagonalNat i₀ n).Realize id (fun _ => x)) ∧
      ¬ ∃ x : NatPrincipalProduct i₀, ∀ n,
        (aboveDiagonalNat i₀ n).Realize id (fun _ => x) := by
  let e := principalUltraproductEquiv (fun _ : ℕ => ℕ) i₀ (L := Language.order)
  have means (n : ℕ) (x : NatPrincipalProduct i₀) :
      (aboveDiagonalNat i₀ n).Realize id (fun _ => x) ↔ n < e x := by
    let name : NatPrincipalProduct i₀ := (↑(fun _ : ℕ => n) : NatPrincipalProduct i₀)
    have value : e name = n :=
      principalUltraproductEquiv_apply (fun _ : ℕ => ℕ) i₀ (L := Language.order) (fun _ => n)
    have mapping := StrongHomClass.map_rel e (L := Language.order) (leSymb : Language.order.Relations 2) ![x,name]
    change (e x ≤ e name) ↔ Structure.RelMap (leSymb : Language.order.Relations 2) ![x,name] at mapping
    change (¬ Structure.RelMap (leSymb : Language.order.Relations 2) ![x,name]) ↔ _
    rw [← mapping, value]
    exact not_le
  constructor
  · intro k
    refine ⟨e.symm k, fun n less => (means n _).mpr ?_⟩
    simpa using less
  · rintro ⟨x, all⟩
    exact (lt_irrefl _) ((means (e x) x).mp (all (e x)))

/-- Math Workspace anchor: h-9637b12af9ee71a6 (Failure of saturation in a principal product).
The principal ultraproduct of natural orders is not countably saturated. -/
theorem principal_nat_orders_not_countablySaturated (i₀ : ℕ) :
    ¬ CountablySaturated Language.order (NatPrincipalProduct i₀) := by
  let e := principalUltraproductEquiv (fun _ : ℕ => ℕ) i₀ (L := Language.order)
  letI : Countable (NatPrincipalProduct i₀) := e.injective.countable
  letI : Infinite (NatPrincipalProduct i₀) := Infinite.of_injective e.symm e.symm.injective
  exact fun sat => uncountable_of_infinite_countablySaturated sat inferInstance

end MathLibrary.ModelTheory
