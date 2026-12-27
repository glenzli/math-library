import MathLibrary.ModelTheory.RealOrderInterpolation
import MathLibrary.ModelTheory.ElementaryExtensions
import Mathlib.ModelTheory.Order
import Mathlib.Data.Real.Archimedean

/-!
# Elementary suborders of the reals

A dense suborder without either endpoint realizes every finite cut occurring
in a witness test. An order automorphism moves the large witness to the chosen
small point and fixes the finite parameter set.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

private local instance realStructure : Language.order.Structure ℝ := orderStructure ℝ
private local instance realOrderedStructure : Language.order.OrderedStructure ℝ :=
  ⟨fun _ => Iff.rfl⟩

private local instance rationalStructure : Language.order.Structure ℚ := orderStructure ℚ
private local instance rationalOrderedStructure : Language.order.OrderedStructure ℚ :=
  ⟨fun _ => Iff.rfl⟩

/-- Every subset of the reals carries the induced substructure in the pure order language. -/
def realOrderSubstructure (S : Set ℝ) : Language.order.Substructure ℝ where
  carrier := S
  fun_mem {_} f _ _ := isEmptyElim f

private theorem exists_matching_finite_cut (S : Set ℝ) [Nonempty S] [NoMinOrder S]
    [NoMaxOrder S] [DenselyOrdered S] (P : Finset ℝ) (includes : (↑P : Set ℝ) ⊆ S) (b : ℝ) :
    ∃ c : S, ∀ p ∈ P, (p < b ↔ p < c.val) ∧ (b < p ↔ c.val < p) := by
  classical
  by_cases hb : b ∈ P
  · exact ⟨⟨b, includes hb⟩, fun p _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  let lower := P.filter (· < b)
  let upper := P.filter (b < ·)
  have cut : ∃ c : S, (∀ p ∈ lower, p < c.val) ∧ (∀ p ∈ upper, c.val < p) := by
    by_cases hasLow : lower.Nonempty
    · obtain ⟨lo, memLo, greatest⟩ := lower.exists_max_image id hasLow
      let low : S := ⟨lo, includes (Finset.mem_filter.mp memLo).1⟩
      by_cases hasHigh : upper.Nonempty
      · obtain ⟨hi, memHi, least⟩ := upper.exists_min_image id hasHigh
        let high : S := ⟨hi, includes (Finset.mem_filter.mp memHi).1⟩
        have proper : low < high :=
          (Finset.mem_filter.mp memLo).2.trans (Finset.mem_filter.mp memHi).2
        obtain ⟨c, after, before⟩ := exists_between proper
        exact ⟨c, fun p hp => (greatest p hp).trans_lt after,
          fun p hp => (show c.val < hi from before).trans_le (least p hp)⟩
      · obtain ⟨c, after⟩ := exists_gt low
        exact ⟨c, fun p hp => (greatest p hp).trans_lt after, fun p hp => (hasHigh ⟨p,hp⟩).elim⟩
    · by_cases hasHigh : upper.Nonempty
      · obtain ⟨hi, memHi, least⟩ := upper.exists_min_image id hasHigh
        let high : S := ⟨hi, includes (Finset.mem_filter.mp memHi).1⟩
        obtain ⟨c, before⟩ := exists_lt high
        exact ⟨c, fun p hp => (hasLow ⟨p,hp⟩).elim, fun p hp => (show c.val < hi from before).trans_le (least p hp)⟩
      · obtain ⟨c⟩ := ‹Nonempty S›
        exact ⟨c, fun p hp => (hasLow ⟨p,hp⟩).elim, fun p hp => (hasHigh ⟨p,hp⟩).elim⟩
  obtain ⟨c, above, below⟩ := cut
  refine ⟨c, ?_⟩
  intro p hp
  rcases lt_trichotomy p b with first | equal | last
  · have h := above p (Finset.mem_filter.mpr ⟨hp,first⟩)
    simp [first,h,not_lt_of_gt first,not_lt_of_gt h]
  · exact (hb (equal ▸ hp)).elim
  · have h := below p (Finset.mem_filter.mpr ⟨hp,last⟩)
    simp [last,h,not_lt_of_gt last,not_lt_of_gt h]

/-- Math Workspace anchor: h-312f67aa930adb0a (Dense suborder criterion).
A nonempty real suborder is elementary exactly when it is dense and has no endpoints. -/
theorem real_suborder_isElementary_iff (S : Set ℝ) [Nonempty S] :
    (realOrderSubstructure S).IsElementary ↔
      NoMinOrder S ∧ NoMaxOrder S ∧ DenselyOrdered S := by
  classical
  constructor
  · intro elementary
    let A : Language.order.ElementarySubstructure ℝ := ⟨realOrderSubstructure S,elementary⟩
    haveI : A ⊨ Language.order.dlo :=
      (A.subtype.theory_model_iff Language.order.dlo).mpr inferInstance
    letI : Language.order.OrderedStructure A :=
      inferInstanceAs (Language.order.OrderedStructure A.toSubstructure)
    letI : NoTopOrder A := Language.order.noTopOrder_of_dlo A
    letI : NoBotOrder A := Language.order.noBotOrder_of_dlo A
    exact ⟨NoBotOrder.to_noMinOrder A, NoTopOrder.to_noMaxOrder A,
      Language.order.denselyOrdered_of_dlo A⟩
  · rintro ⟨lower,upper,dense⟩
    letI : NoMinOrder S := lower
    letI : NoMaxOrder S := upper
    letI : DenselyOrdered S := dense
    apply (elementary_iff_witness (realOrderSubstructure S)).mpr
    intro n φ params b satisfies
    let values (i : Fin n) : ℝ := (params i).val
    let P := Finset.univ.image values
    have includes : (↑P : Set ℝ) ⊆ S := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact (params i).property
    obtain ⟨c, compares⟩ := exists_matching_finite_cut S P includes b
    obtain ⟨h, moves, fixes⟩ := exists_real_orderIso_fixing_finite_set P b c.val compares
    let iso : ℝ ≃[Language.order] ℝ := StrongHomClass.toEquiv h
    have fixed : iso ∘ values = values := by
      funext i
      exact fixes (values i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    have transferred := (StrongHomClass.realize_boundedFormula iso φ).mpr satisfies
    have fixedParams : iso ∘ (Subtype.val ∘ params) = Subtype.val ∘ params := fixed
    have free (v : Empty → ℝ) : iso ∘ v = @default (Empty → ℝ) Unique.instInhabited :=
      Subsingleton.elim _ _
    have moved : iso b = c.val := moves
    rw [free, Fin.comp_snoc, fixedParams, moved] at transferred
    exact ⟨⟨c.val,c.property⟩, transferred⟩

private def rationalReals : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))

private noncomputable def rationalReals_iso : ℚ ≃o rationalReals :=
  ⟨Equiv.ofInjective (fun q : ℚ => (q : ℝ)) (Rat.castOrderEmbedding (K := ℝ)).injective,
    fun {a b} => by
      change (a : ℝ) ≤ (b : ℝ) ↔ a ≤ b
      exact Rat.cast_le⟩

/-- Math Workspace anchor: h-ebf50a0e8899ea60 (Rational-real order embedding).
The usual inclusion of the rational order into the real order is elementary. -/
theorem rational_real_order_elementary :
    ∃ e : ℚ ↪ₑ[Language.order] ℝ, ∀ q : ℚ, e q = q := by
  let h := rationalReals_iso
  letI : Nonempty rationalReals := ⟨h 0⟩
  have noMin : NoMinOrder rationalReals := ⟨fun x => by
    obtain ⟨q,hq⟩ := exists_lt (h.symm x)
    exact ⟨h q, by simpa using h.strictMono hq⟩⟩
  have noMax : NoMaxOrder rationalReals := ⟨fun x => by
    obtain ⟨q,hq⟩ := exists_gt (h.symm x)
    exact ⟨h q, by simpa using h.strictMono hq⟩⟩
  have dense : DenselyOrdered rationalReals := ⟨fun x y less => by
    obtain ⟨q, above, below⟩ := exists_between (h.symm.strictMono less)
    exact ⟨h q, by simpa using h.strictMono above, by simpa using h.strictMono below⟩⟩
  let A : Language.order.ElementarySubstructure ℝ :=
    ⟨realOrderSubstructure rationalReals, (real_suborder_isElementary_iff _).mpr ⟨noMin,noMax,dense⟩⟩
  letI : Language.order.OrderedStructure A :=
    inferInstanceAs (Language.order.OrderedStructure A.toSubstructure)
  let orderIso : ℚ ≃o A := h
  let iso : ℚ ≃[Language.order] A := StrongHomClass.toEquiv orderIso
  let e : ℚ ↪ₑ[Language.order] ℝ :=
    { toFun := A.subtype ∘ iso
      map_formula' := fun _ φ xs =>
        (A.subtype.map_formula φ (iso ∘ xs)).trans (StrongHomClass.realize_formula iso φ) }
  exact ⟨e,fun _ => rfl⟩

/-- The rational points in the open interval from zero to one. -/
def rationalOpenUnitInterval : Set ℝ :=
  (fun q : ℚ => (q : ℝ)) '' Set.Ioo 0 1

/-- The rational points in the half-open interval with its lower endpoint included. -/
def rationalLeftClosedUnitInterval : Set ℝ :=
  (fun q : ℚ => (q : ℝ)) '' Set.Ico 0 1

theorem rational_open_unit_interval_isElementary :
    (realOrderSubstructure rationalOpenUnitInterval).IsElementary := by
  let S := rationalOpenUnitInterval
  haveI : Nonempty S := ⟨⟨_,⟨(1/2 : ℚ), ⟨by norm_num, by norm_num⟩,rfl⟩⟩⟩
  apply (real_suborder_isElementary_iff S).mpr
  refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · rintro ⟨_,⟨p,hp,rfl⟩⟩
    have p₀ := hp.1
    have p₁ := hp.2
    refine ⟨⟨_,⟨p/2,⟨by linarith,by linarith⟩,rfl⟩⟩,?_⟩
    change (↑(p/2) : ℝ) < (p : ℝ)
    exact Rat.cast_lt.mpr (by linarith)
  · rintro ⟨_,⟨p,hp,rfl⟩⟩
    have p₀ := hp.1
    have p₁ := hp.2
    refine ⟨⟨_,⟨(p+1)/2,⟨by linarith,by linarith⟩,rfl⟩⟩,?_⟩
    change (p : ℝ) < (↑((p+1)/2) : ℝ)
    exact Rat.cast_lt.mpr (by linarith)
  · rintro ⟨_,⟨p,hp,rfl⟩⟩ ⟨_,⟨q,hq,rfl⟩⟩ less
    change (p : ℝ) < (q : ℝ) at less
    have pq := Rat.cast_lt.mp less
    have p₀ := hp.1
    have q₁ := hq.2
    refine ⟨⟨_,⟨(p+q)/2,⟨by linarith,by linarith⟩,rfl⟩⟩,?_,?_⟩
    · change (p : ℝ) < (↑((p+q)/2) : ℝ)
      exact Rat.cast_lt.mpr (by linarith)
    · change (↑((p+q)/2) : ℝ) < (q : ℝ)
      exact Rat.cast_lt.mpr (by linarith)

theorem rational_left_closed_unit_interval_not_elementary :
    ¬ (realOrderSubstructure rationalLeftClosedUnitInterval).IsElementary := by
  let S := rationalLeftClosedUnitInterval
  let zero : S := ⟨0,⟨(0 : ℚ), by simp, by simp⟩⟩
  letI : Nonempty S := ⟨zero⟩
  intro elementary
  obtain ⟨noMin, _, _⟩ := (real_suborder_isElementary_iff S).mp elementary
  obtain ⟨⟨_,⟨p,hp,rfl⟩⟩, less⟩ := noMin.exists_lt zero
  change (p : ℝ) < 0 at less
  exact (not_lt_of_ge (Rat.cast_nonneg.mpr hp.1)) less

/-- Math Workspace anchor: h-d5f9b9315b5bbc72 (Parameter-free witnesses).
Any realized parameter-free unary formula of the real order is realized at zero. -/
theorem parameterfree_real_order_witness_at_zero (φ : Language.order.Formula Unit)
    (existsWitness : ∃ b : ℝ, φ.Realize (fun _ => b)) :
    φ.Realize (fun _ => (0 : ℝ)) := by
  obtain ⟨b, witness⟩ := existsWitness
  obtain ⟨h, moves, _⟩ := exists_real_orderIso_fixing_finite_set ∅ b 0 (by simp)
  let iso : ℝ ≃[Language.order] ℝ := StrongHomClass.toEquiv h
  have f : iso ∘ (fun _ : Unit => b) = (fun _ => (0 : ℝ)) := funext fun _ => moves
  have mapped := (StrongHomClass.realize_formula iso φ).mpr witness
  rwa [f] at mapped

private def hasGreaterElement : Language.order.Formula (Fin 1) :=
  ((Term.var (Sum.inl 0)).lt (Term.var (Sum.inr 0))).ex

private theorem realize_hasGreaterElement {V : Type*} [Preorder V] [Language.order.Structure V]
    [Language.order.OrderedStructure V] (values : Fin 1 → V) :
    hasGreaterElement.Realize values ↔ ∃ b : V, values 0 < b := by
  simp [hasGreaterElement, Formula.Realize, BoundedFormula.realize_ex, Fin.snoc_zero]

theorem singleton_zero_real_order_not_elementary :
    ¬ (realOrderSubstructure ({0} : Set ℝ)).IsElementary := by
  intro elementary
  let A : Language.order.ElementarySubstructure ℝ := ⟨_,elementary⟩
  letI : Language.order.OrderedStructure A :=
    inferInstanceAs (Language.order.OrderedStructure A.toSubstructure)
  let zero : A := ⟨0,by change (0 : ℝ) ∈ ({0} : Set ℝ); simp⟩
  let v : Fin 1 → A := fun _ => zero
  have realWitness : hasGreaterElement.Realize (A.subtype ∘ v) :=
    (realize_hasGreaterElement _).mpr ⟨1, by change (0 : ℝ) < 1; exact zero_lt_one⟩
  obtain ⟨b,hb⟩ := (realize_hasGreaterElement v).mp
    ((A.subtype.map_formula hasGreaterElement v).mp realWitness)
  have equal : (b : ℝ) = 0 := Set.mem_singleton_iff.mp b.property
  change (0 : ℝ) < b.val at hb
  rw [equal] at hb
  exact lt_irrefl _ hb

private local instance finThreeStructure : Language.order.Structure (Fin 3) := orderStructure (Fin 3)
private local instance finThreeOrderedStructure : Language.order.OrderedStructure (Fin 3) :=
  ⟨fun _ => Iff.rfl⟩

/-- The two endpoints of the three-element linear order, with the induced order. -/
def finThreeEndpoints : Language.order.Substructure (Fin 3) where
  carrier := {x | x = 0 ∨ x = 2}
  fun_mem {_} f _ _ := isEmptyElim f

private def hasPointBetween : Language.order.Formula (Fin 2) :=
  let u : Language.order.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inl 0)
  let v : Language.order.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inl 1)
  let x : Language.order.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inr 0)
  ((u.lt x) ⊓ (x.lt v)).ex

private theorem realize_hasPointBetween {V : Type*} [Preorder V] [Language.order.Structure V]
    [Language.order.OrderedStructure V] (values : Fin 2 → V) :
    hasPointBetween.Realize values ↔ ∃ b : V, values 0 < b ∧ b < values 1 := by
  simp [hasPointBetween, Formula.Realize, BoundedFormula.realize_ex, Fin.snoc_zero]

/-- Math Workspace anchor: h-d4c1ff6b95751f15 (The missing middle point).
The middle point is a witness that the endpoint substructure fails to contain. -/
theorem endpoints_of_three_point_order_not_elementary : ¬ finThreeEndpoints.IsElementary := by
  intro elementary
  let A : Language.order.ElementarySubstructure (Fin 3) := ⟨finThreeEndpoints,elementary⟩
  letI : Language.order.OrderedStructure A :=
    inferInstanceAs (Language.order.OrderedStructure A.toSubstructure)
  let v : Fin 2 → A := ![⟨0,Or.inl rfl⟩,⟨2,Or.inr rfl⟩]
  have larger : hasPointBetween.Realize (A.subtype ∘ v) :=
    (realize_hasPointBetween _).mpr ⟨1,by change (0 : Fin 3) < 1; decide,
      by change (1 : Fin 3) < 2; decide⟩
  obtain ⟨b,lower,upper⟩ := (realize_hasPointBetween v).mp
    ((A.subtype.map_formula hasPointBetween v).mp larger)
  change (0 : Fin 3) < b.val at lower
  change b.val < (2 : Fin 3) at upper
  rcases b.property with atZero | atTwo
  · exact (lt_irrefl (0 : Fin 3)) (atZero ▸ lower)
  · exact (lt_irrefl (2 : Fin 3)) (atTwo ▸ upper)

end MathLibrary.ModelTheory
