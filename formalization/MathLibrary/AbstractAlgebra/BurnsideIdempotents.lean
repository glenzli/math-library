import MathLibrary.AbstractAlgebra.BurnsideMarkCriterion
import MathLibrary.AbstractAlgebra.PerfectResidual
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Integral idempotents of the Burnside ring

The ring is realized in integral subgroup marks. Ring multiplication on
actual actions is induced by their Cartesian product. The perfect residual
then gives the exact equivalence relation on subgroup marks of idempotents.
-/

open scoped BigOperators Pointwise
open MathLibrary.AbstractAlgebra.BurnsideMarkCriterion
open MathLibrary.AbstractAlgebra.NormalizerCosetMarks
open MathLibrary.AbstractAlgebra.PerfectResidual

namespace MathLibrary.AbstractAlgebra.BurnsideIdempotents

variable {G : Type*} [Group G] [Finite G]

local instance finiteSubgroup : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

noncomputable local instance : Fintype (SubgroupClass G) := Fintype.ofFinite _

omit [Finite G] in
/-- Fixed points of a Cartesian product are pairs of fixed points. -/
theorem action_mark_prod (H : Subgroup G) (X Y : Type*) [MulAction G X] [MulAction G Y] :
    actionMark H (X × Y) = actionMark H X * actionMark H Y := by
  rw [actionMark, actionMark, actionMark, ← Nat.card_prod]
  apply Nat.card_congr
  exact
    { toFun := fun ⟨x, hx⟩ =>
        (⟨x.1, fun h => congrArg Prod.fst (hx h)⟩,
         ⟨x.2, fun h => congrArg Prod.snd (hx h)⟩)
      invFun := fun x =>
        ⟨(x.1, x.2), fun h => Prod.ext (x.1.property h) (x.2.property h)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }

private theorem averages_orbit_mark_mul (c d : VirtualGSet G) :
    SatisfiesAverages (orbitMarks c * orbitMarks d) := by
  intro H
  unfold normalizerSum
  simp_rw [Function.comp_apply, Pi.mul_apply, orbitMarks, mark_entry_of,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro i _
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro j _
  have he (K : Subgroup G) :
      (c i * (cosetMark K i.out : ℤ)) * (d j * (cosetMark K j.out : ℤ)) =
        (c i * d j) * (actionMark K ((G ⧸ i.out) × (G ⧸ j.out)) : ℤ) := by
    rw [action_mark_prod, Nat.cast_mul]
    unfold cosetMark
    ac_rfl
  simp_rw [he, ← Finset.mul_sum]
  exact dvd_mul_of_dvd_right (normalizer_sum_action_mark
    (X := (G ⧸ i.out) × (G ⧸ j.out)) H) (c i * d j)

/-- The integral Burnside ring as the subring of integral mark vectors. -/
def integralMarks : Subring (SubgroupClass G → ℤ) where
  carrier := {u | SatisfiesAverages u}
  zero_mem' := by intro H; simp [normalizerSum]
  one_mem' := by
    intro H
    letI := Fintype.ofFinite (NormalizerQuotient H)
    simp [normalizerSum]
  add_mem' := by
    intro a b ha hb H
    simpa only [normalizerSum, Function.comp_apply, Pi.add_apply,
      Finset.sum_add_distrib] using dvd_add (ha H) (hb H)
  neg_mem' := by
    intro a ha H
    simpa only [normalizerSum, Function.comp_apply, Pi.neg_apply, Finset.sum_neg_distrib]
      using dvd_neg.mpr (ha H)
  mul_mem' := by
    intro a b ha hb
    obtain ⟨c, rfl, _⟩ := (integral_mark_criterion a).mpr ha
    obtain ⟨d, rfl, _⟩ := (integral_mark_criterion b).mpr hb
    exact averages_orbit_mark_mul c d

abbrev BurnsideRing (G : Type*) [Group G] [Finite G] :=
  ↥(integralMarks (G := G))

noncomputable def ofOrbitCoefficients (c : VirtualGSet G) : BurnsideRing G :=
  ⟨orbitMarks c, orbit_marks_satisfy_averages c⟩

theorem of_orbit_coefficients_bijective : Function.Bijective (ofOrbitCoefficients (G := G)) :=
  ⟨fun _ _ h => orbit_marks_injective (congrArg Subtype.val h), fun u => by
    obtain ⟨c, hc, _⟩ := (integral_mark_criterion u.val).mpr u.property
    exact ⟨c, Subtype.ext hc⟩⟩

noncomputable def orbitCoordinates : BurnsideRing G ≃+ VirtualGSet G :=
  let toMarks : VirtualGSet G →+ BurnsideRing G :=
    { toFun := ofOrbitCoefficients
      map_zero' := Subtype.ext (funext fun _ => by simp [ofOrbitCoefficients, orbitMarks])
      map_add' := fun a b => Subtype.ext (orbit_marks_add a b) }
  (AddEquiv.ofBijective toMarks of_orbit_coefficients_bijective).symm

def mark (e : BurnsideRing G) (H : Subgroup G) : ℤ := e.val (classOf H)

theorem ext_marks {e f : BurnsideRing G} (he : ∀ H : Subgroup G, mark e H = mark f H) :
    e = f := by
  apply Subtype.ext
  funext i
  simpa only [mark, class_of_out] using he i.out

noncomputable def ofAction (X : Type*) [MulAction G X] [Finite X] : BurnsideRing G :=
  ⟨fun i => actionMark i.out X, fun H => by
    have he (K : Subgroup G) : actionMark (classOf K).out X = actionMark K X := by
      obtain ⟨g, hg⟩ := exists_conj_of_class_eq (class_of_out (classOf K))
      rw [← hg, action_mark_conj]
    simpa only [normalizerSum, Function.comp_apply, he] using normalizer_sum_action_mark (X := X) H⟩

theorem of_action_cosets (K : Subgroup G) :
    ofAction (G := G) (G ⧸ K) = ofOrbitCoefficients (singleCoeff (classOf K) 1) := by
  apply ext_marks
  intro H
  change (actionMark (classOf H).out (G ⧸ K) : ℤ) =
    orbitMarks (singleCoeff (classOf K) 1) (classOf H)
  rw [orbit_marks_single, mark_entry_of_subgroups, one_mul]
  change (cosetMark (classOf H).out K : ℤ) = cosetMark H K
  obtain ⟨g, hg⟩ := exists_conj_of_class_eq (class_of_out (classOf H))
  rw [← hg, cosetMark, action_mark_conj]
  rfl

/-- The multiplication in integral marks agrees with the product of finite actions. -/
theorem of_action_prod (X Y : Type*) [MulAction G X] [Finite X] [MulAction G Y] [Finite Y] :
    ofAction (G := G) (X × Y) = ofAction X * ofAction Y := by
  apply Subtype.ext
  funext i
  change (actionMark i.out (X × Y) : ℤ) = (actionMark i.out X : ℤ) * (actionMark i.out Y : ℤ)
  rw [action_mark_prod, Nat.cast_mul]

omit [Finite G] in
private theorem action_mark_prime_dvd {H K : Subgroup G} (hHK : H ≤ K)
    [(H.subgroupOf K).Normal] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (K ⧸ H.subgroupOf K) = p)
    (X : Type*) [MulAction G X] [Finite X] :
    (p : ℤ) ∣ (actionMark K X : ℤ) - actionMark H X := by
  let N := H.subgroupOf K
  let Y := MulAction.fixedPoints N X
  let Q := K ⧸ N
  let eH : Y ≃ (MulAction.fixedPoints H X : Set X) :=
    Equiv.setCongr (Set.ext fun _ =>
      ⟨fun h g => h ⟨⟨g.val, hHK g.property⟩, g.property⟩,
        fun h n => h ⟨n.val.val, n.property⟩⟩)
  let eK : MulAction.fixedPoints Q Y ≃ (MulAction.fixedPoints K X : Set X) :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ =>
        ⟨x, fun k => congrArg Subtype.val (hx (k : Q))⟩
      invFun := fun ⟨x, hx⟩ =>
        let y : Y := ⟨x, fun n => hx n.val⟩
        ⟨y, fun q => by
          obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
          exact Subtype.ext (hx k)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  letI : Fact p.Prime := ⟨hp⟩
  have hQ : IsPGroup p Q := IsPGroup.of_card (n := 1) (by simpa using hcard)
  have hd := (hQ.card_modEq_card_fixedPoints Y).dvd
  rwa [Nat.card_congr eH, Nat.card_congr eK] at hd

/-- The prime-index mark congruence applies to the full integral Burnside ring. -/
theorem mark_prime_dvd (e : BurnsideRing G) {H K : Subgroup G} (hHK : H ≤ K)
    [(H.subgroupOf K).Normal] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (K ⧸ H.subgroupOf K) = p) :
    (p : ℤ) ∣ mark e K - mark e H := by
  obtain ⟨c, rfl⟩ := of_orbit_coefficients_bijective.surjective e
  change (p : ℤ) ∣ orbitMarks c (classOf K) - orbitMarks c (classOf H)
  simp only [orbitMarks, ← Finset.sum_sub_distrib, mark_entry_of]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (action_mark_prime_dvd hHK hp hcard (G ⧸ i.out)) (c i)

theorem mark_zero_or_one (e : BurnsideRing G) (he : IsIdempotentElem e) (H : Subgroup G) :
    mark e H = 0 ∨ mark e H = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.mp
    (show IsIdempotentElem (mark e H) from congrArg (fun x : BurnsideRing G => mark x H) he)

private theorem mark_prime_eq (e : BurnsideRing G) (he : IsIdempotentElem e)
    {H K : Subgroup G} (hHK : H ≤ K) [(H.subgroupOf K).Normal]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card (K ⧸ H.subgroupOf K) = p) :
    mark e H = mark e K := by
  have hb (L : Subgroup G) : 0 ≤ mark e L ∧ mark e L < (p : ℤ) := by
    have hp' : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
    rcases mark_zero_or_one e he L with h | h <;> rw [h] <;> omega
  have hm : mark e H ≡ mark e K [ZMOD (p : ℤ)] :=
    Int.modEq_of_dvd (mark_prime_dvd e hHK hp hcard)
  exact ((Int.emod_eq_of_lt (hb H).1 (hb H).2).symm.trans hm).trans
    (Int.emod_eq_of_lt (hb K).1 (hb K).2)

private theorem prime_card_quotient_of_coatom {A : Type*} [CommGroup A]
    {N : Subgroup A} (hN : IsCoatom N) : (Nat.card (A ⧸ N)).Prime := by
  letI : Nontrivial (A ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN.1
  apply CommGroup.is_simple_iff_prime_card.mp
  refine ⟨fun J _ => ?_⟩
  let q := QuotientGroup.mk' N
  have hi := Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
  rcases eq_or_lt_of_le (QuotientGroup.le_comap_mk' N J) with h | h
  · exact Or.inl (hi (by rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']; exact h.symm))
  · exact Or.inr (hi (by rw [Subgroup.comap_top]; exact hN.2 _ h))

private theorem exists_normal_prime_quotient (K : Subgroup G)
    (hn : commutator K ≠ ⊤) :
    ∃ H : Subgroup G, H < K ∧ ∃ _h : (H.subgroupOf K).Normal,
      (Nat.card (K ⧸ H.subgroupOf K)).Prime := by
  let A := Abelianization K
  let u : K →* A := Abelianization.of
  have hu : Function.Surjective u := QuotientGroup.mk_surjective
  letI : Finite A := Finite.of_surjective u hu
  letI : Nontrivial A := QuotientGroup.nontrivial_iff.mpr hn
  obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (α := Subgroup A)
  let f : K →* A ⧸ N := (QuotientGroup.mk' N).comp u
  have hf := (QuotientGroup.mk'_surjective N).comp hu
  let H := f.ker.map K.subtype
  have hker : H.subgroupOf K = f.ker :=
    Subgroup.comap_map_eq_self_of_injective K.subtype_injective f.ker
  letI hnormal : (H.subgroupOf K).Normal := hker.symm ▸ MonoidHom.normal_ker f
  let equ := (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)
  have hp : (Nat.card (K ⧸ H.subgroupOf K)).Prime := by
    rw [Nat.card_congr equ.toEquiv]
    exact prime_card_quotient_of_coatom hN
  letI : Nontrivial (A ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN.1
  have hnontrivial : Nontrivial (K ⧸ f.ker) :=
    (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv.nontrivial
  have hproper : f.ker < ⊤ := lt_top_iff_ne_top.mpr
    (QuotientGroup.nontrivial_iff.mp hnontrivial)
  refine ⟨H, ?_, hnormal, hp⟩
  have hlt := (Subgroup.map_subtype_lt_map_subtype (G' := K)).mpr hproper
  rwa [← MonoidHom.range_eq_map, Subgroup.range_subtype] at hlt

omit [Finite G] in
private theorem ambient_residual_eq_of_perfect (H : Subgroup G) [Group.IsPerfect H] :
    ambientResidual H = H := by
  rw [ambientResidual, residual_eq_top_of_perfect, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

/-- Every integral idempotent has the same mark at a subgroup and its perfect residual. -/
theorem mark_ambient_residual (e : BurnsideRing G) (he : IsIdempotentElem e) (H : Subgroup G) :
    mark e H = mark e (ambientResidual H) := by
  suffices h : ∀ n : ℕ, ∀ K : Subgroup G, Nat.card K = n →
      mark e K = mark e (ambientResidual K) from h _ H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K hn
    by_cases hcomm : commutator K = ⊤
    · letI : Group.IsPerfect K := ⟨hcomm⟩
      rw [ambient_residual_eq_of_perfect]
    · obtain ⟨L, hLK, hnormal, hprime⟩ := exists_normal_prime_quotient K hcomm
      letI := hnormal
      letI : Fact (Nat.card (K ⧸ L.subgroupOf K)).Prime := ⟨hprime⟩
      letI : IsCyclic (K ⧸ L.subgroupOf K) := isCyclic_of_prime_card rfl
      letI : IsSolvable (K ⧸ L.subgroupOf K) := isSolvable_of_comm Std.Commutative.comm
      have hlt : Nat.card L < Nat.card K := Set.card_strictMono hLK
      calc
        mark e K = mark e L := (mark_prime_eq e he hLK.le hprime rfl).symm
        _ = mark e (ambientResidual L) := ih _ (hn ▸ hlt) L rfl
        _ = mark e (ambientResidual K) := congrArg (mark e)
          (ambient_residual_eq_of_solvable_quotient hLK.le)

omit [Finite G] in
private theorem ambient_residual_equivariant (g : ConjAct G) (H : Subgroup G) :
    ambientResidual (g • H : Subgroup G) = g • ambientResidual H := by
  let e := Subgroup.equivSMul g H
  have hm : (residual H).map e.toMonoidHom = residual (g • H : Subgroup G) := by
    refine le_antisymm (map_residual_le e.toMonoidHom) ?_
    intro y hy
    have hy' : e.symm y ∈ residual H := map_residual_le e.symm.toMonoidHom ⟨y, hy, rfl⟩
    exact ⟨e.symm y, hy', e.apply_symm_apply y⟩
  let f := MulDistribMulAction.toMonoidEnd _ G g
  change (residual (g • H : Subgroup G)).map (g • H : Subgroup G).subtype =
    ((residual H).map H.subtype).map f
  have hcomp : (g • H : Subgroup G).subtype.comp e.toMonoidHom = f.comp H.subtype := by
    ext x
    rfl
  rw [← hm, Subgroup.map_map, Subgroup.map_map, hcomp]

private theorem ambient_residual_lifted (H : Subgroup G) (a : NormalizerQuotient H) :
    ambientResidual (liftedCyclic H a) = ambientResidual H := by
  let K := liftedCyclic H a
  have hHK : H ≤ K := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    change H ≤ liftedCyclic H (g : NormalizerQuotient H)
    rw [lifted_cyclic_mk]
    exact le_sup_left
  have hKN : K ≤ normalizer H := Subgroup.map_subtype_le _
  letI : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKN
  let q : K →* NormalizerQuotient H :=
    (QuotientGroup.mk' (insideNormalizer H)).comp (Subgroup.inclusion hKN)
  have hker : H.subgroupOf K = q.ker := by
    ext k
    exact (QuotientGroup.eq_one_iff (N := insideNormalizer H) (Subgroup.inclusion hKN k)).symm
  have hrange : q.range ≤ Subgroup.zpowers a := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨z, hz, hzk⟩ := k.property
    have heq : Subgroup.inclusion hKN k = z := Subtype.ext hzk.symm
    change QuotientGroup.mk' (insideNormalizer H) (Subgroup.inclusion hKN k) ∈ _
    rw [heq]
    exact hz
  letI : IsCyclic q.range := Subgroup.isCyclic_of_le hrange
  letI : IsSolvable q.range := isSolvable_of_comm Std.Commutative.comm
  let equ := (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivRange q)
  letI : IsSolvable (K ⧸ H.subgroupOf K) :=
    solvable_of_solvable_injective (f := equ.toMonoidHom) equ.injective
  exact (ambient_residual_eq_of_solvable_quotient hHK).symm

/-- Conjugacy classes represented by perfect subgroups of the ambient group. -/
abbrev PerfectClass (G : Type*) [Group G] :=
  { i : SubgroupClass G // ∃ H : Subgroup G, Group.IsPerfect H ∧ classOf H = i }

/-- The conjugacy class of the perfect residual. -/
def residualClass (H : Subgroup G) : PerfectClass G :=
  ⟨classOf (ambientResidual H), ambientResidual H, Group.IsPerfect.map H.subtype, rfl⟩

private theorem residual_class_conj (H : Subgroup G) (g : ConjAct G) :
    residualClass (g • H : Subgroup G) = residualClass H := by
  apply Subtype.ext
  change classOf (ambientResidual (g • H : Subgroup G)) = classOf (ambientResidual H)
  rw [ambient_residual_equivariant, class_of_conj]

open scoped Classical

private noncomputable def indicator (s : Set (PerfectClass G)) (H : Subgroup G) : ℤ :=
  if residualClass H ∈ s then 1 else 0

private theorem indicator_class_out (s : Set (PerfectClass G)) (H : Subgroup G) :
    indicator s (classOf H).out = indicator s H := by
  obtain ⟨g, hg⟩ := exists_conj_of_class_eq (class_of_out (classOf H))
  rw [← hg, indicator, indicator, residual_class_conj]

/-- The integral mark vector with ones at the specified perfect residual classes. -/
noncomputable def ofPerfectClasses (s : Set (PerfectClass G)) : BurnsideRing G := by
  refine ⟨fun i => indicator s i.out, fun H => ?_⟩
  letI := Fintype.ofFinite (NormalizerQuotient H)
  have hi (a : NormalizerQuotient H) : indicator s (liftedCyclic H a) = indicator s H := by
    have h := congrArg classOf (ambient_residual_lifted H a)
    have hc : residualClass (liftedCyclic H a) = residualClass H := Subtype.ext h
    rw [indicator, indicator, hc]
  change (Nat.card (NormalizerQuotient H) : ℤ) ∣
    ∑ a : NormalizerQuotient H, indicator s (classOf (liftedCyclic H a)).out
  simp_rw [indicator_class_out, hi]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact dvd_mul_right _ _

/-- Math Workspace anchor: h-5a9365165a38e9d8. The full marking formula through the perfect residual. -/
theorem mark_of_perfect_classes (s : Set (PerfectClass G)) (H : Subgroup G) :
    mark (ofPerfectClasses s) H = if residualClass H ∈ s then 1 else 0 :=
  indicator_class_out s H

theorem of_perfect_classes_idempotent (s : Set (PerfectClass G)) :
    IsIdempotentElem (ofPerfectClasses s) := by
  apply ext_marks
  intro H
  change mark (ofPerfectClasses s) H * mark (ofPerfectClasses s) H = mark (ofPerfectClasses s) H
  simp only [mark_of_perfect_classes]
  split_ifs <;> simp

/-- Math Workspace anchor: h-5a9365165a38e9d8

Integral idempotents are in bijection with all subsets of the perfect subgroup classes. -/
noncomputable def idempotentEquiv :
    Set (PerfectClass G) ≃ { e : BurnsideRing G // IsIdempotentElem e } where
  toFun s := ⟨ofPerfectClasses s, of_perfect_classes_idempotent s⟩
  invFun e := {i | e.val.val i.val = 1}
  left_inv := by
    intro s
    ext i
    obtain ⟨H, hH, hi⟩ := i.property
    letI := hH
    have hc : residualClass H = i := Subtype.ext
      (show classOf (ambientResidual H) = i.val by rwa [ambient_residual_eq_of_perfect])
    change (ofPerfectClasses s).val i.val = 1 ↔ i ∈ s
    rw [← hi]
    change mark (ofPerfectClasses s) H = 1 ↔ i ∈ s
    rw [mark_of_perfect_classes, hc]
    by_cases h : i ∈ s <;> simp [h]
  right_inv := by
    intro e
    apply Subtype.ext
    apply ext_marks
    intro H
    rw [mark_of_perfect_classes]
    have hm := mark_ambient_residual e.val e.property H
    rcases mark_zero_or_one e.val e.property H with h | h
    · have hn : residualClass H ∉ {i : PerfectClass G | e.val.val i.val = 1} := by
        intro hi
        have hi' : mark e.val (ambientResidual H) = 1 := hi
        exact Int.zero_ne_one (h.symm.trans (hm.trans hi'))
      rw [if_neg hn, h]
    · have hp : residualClass H ∈ {i : PerfectClass G | e.val.val i.val = 1} :=
        hm.symm.trans h
      rw [if_pos hp, h]

theorem of_perfect_classes_injective : Function.Injective (ofPerfectClasses (G := G)) :=
  fun _ _ h => idempotentEquiv.injective (Subtype.ext h)

@[simp]
theorem of_perfect_classes_empty : ofPerfectClasses (∅ : Set (PerfectClass G)) = 0 :=
  ext_marks (fun H => by
    change mark (ofPerfectClasses ∅) H = 0
    simp [mark_of_perfect_classes])

@[simp]
theorem of_perfect_classes_univ : ofPerfectClasses (Set.univ : Set (PerfectClass G)) = 1 :=
  ext_marks (fun H => by
    change mark (ofPerfectClasses Set.univ) H = 1
    simp [mark_of_perfect_classes])

theorem of_perfect_classes_mul (s t : Set (PerfectClass G)) :
    ofPerfectClasses s * ofPerfectClasses t = ofPerfectClasses (s ∩ t) := by
  apply ext_marks
  intro H
  change mark (ofPerfectClasses s) H * mark (ofPerfectClasses t) H =
    mark (ofPerfectClasses (s ∩ t)) H
  by_cases hs : residualClass H ∈ s <;> by_cases ht : residualClass H ∈ t <;>
    simp [mark_of_perfect_classes, hs, ht]

/-- Math Workspace anchor: h-5a9365165a38e9d8. Orthogonality corresponds to disjoint subsets. -/
theorem of_perfect_classes_orthogonal_iff (s t : Set (PerfectClass G)) :
    ofPerfectClasses s * ofPerfectClasses t = 0 ↔ Disjoint s t := by
  rw [of_perfect_classes_mul, ← of_perfect_classes_empty, of_perfect_classes_injective.eq_iff,
    Set.disjoint_iff_inter_eq_empty]

/-- Math Workspace anchor: h-5a9365165a38e9d8. Disjoint unions correspond to sums of idempotents. -/
theorem of_perfect_classes_add_of_disjoint (s t : Set (PerfectClass G)) (hd : Disjoint s t) :
    ofPerfectClasses s + ofPerfectClasses t = ofPerfectClasses (s ∪ t) := by
  apply ext_marks
  intro H
  change mark (ofPerfectClasses s) H + mark (ofPerfectClasses t) H =
    mark (ofPerfectClasses (s ∪ t)) H
  by_cases hs : residualClass H ∈ s
  · have ht : residualClass H ∉ t := Set.disjoint_left.mp hd hs
    simp [mark_of_perfect_classes, hs, ht]
  · simp [mark_of_perfect_classes, hs]

/-- A nonzero idempotent without a splitting into nonzero orthogonal idempotents. -/
def Primitive (e : BurnsideRing G) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ¬ ∃ a b : BurnsideRing G, IsIdempotentElem a ∧ IsIdempotentElem b ∧
      a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 ∧ a + b = e

private theorem of_perfect_classes_ne_zero (s : Set (PerfectClass G)) :
    ofPerfectClasses s ≠ 0 ↔ s.Nonempty := by
  rw [← of_perfect_classes_empty, of_perfect_classes_injective.ne_iff, Set.nonempty_iff_ne_empty]

private theorem primitive_of_perfect_classes_iff (s : Set (PerfectClass G)) :
    Primitive (ofPerfectClasses s) ↔ ∃ i : PerfectClass G, s = {i} := by
  constructor
  · rintro ⟨_, hn, hp⟩
    obtain ⟨i, hi⟩ := (of_perfect_classes_ne_zero s).mp hn
    refine ⟨i, Set.eq_singleton_iff_unique_mem.mpr ⟨hi, ?_⟩⟩
    intro j hj
    by_contra hji
    apply hp
    let a : Set (PerfectClass G) := {i}
    let b := s \ a
    have hd : Disjoint a b := Set.disjoint_sdiff_right
    have hu : a ∪ b = s := Set.union_diff_cancel (Set.singleton_subset_iff.mpr hi)
    exact ⟨ofPerfectClasses a, ofPerfectClasses b, of_perfect_classes_idempotent _,
      of_perfect_classes_idempotent _, (of_perfect_classes_ne_zero _).mpr ⟨i, rfl⟩,
      (of_perfect_classes_ne_zero _).mpr ⟨j, hj, hji⟩,
      (of_perfect_classes_orthogonal_iff _ _).mpr hd,
      (of_perfect_classes_add_of_disjoint _ _ hd).trans (congrArg ofPerfectClasses hu)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨of_perfect_classes_idempotent _, (of_perfect_classes_ne_zero _).mpr ⟨i, rfl⟩, ?_⟩
    rintro ⟨a, b, ha, hb, hna, hnb, hmul, hadd⟩
    obtain ⟨s, hsa⟩ := idempotentEquiv.surjective ⟨a, ha⟩
    obtain ⟨t, htb⟩ := idempotentEquiv.surjective ⟨b, hb⟩
    have hs : ofPerfectClasses s = a := congrArg Subtype.val hsa
    have ht : ofPerfectClasses t = b := congrArg Subtype.val htb
    rw [← hs] at hna
    rw [← ht] at hnb
    rw [← hs, ← ht] at hmul hadd
    have hd := (of_perfect_classes_orthogonal_iff s t).mp hmul
    have hu : s ∪ t = {i} := of_perfect_classes_injective
      ((of_perfect_classes_add_of_disjoint _ _ hd).symm.trans hadd)
    obtain ⟨j, hj⟩ := (of_perfect_classes_ne_zero s).mp hna
    obtain ⟨k, hk⟩ := (of_perfect_classes_ne_zero t).mp hnb
    have hji : j ∈ s ∪ t := Or.inl hj
    have hki : k ∈ s ∪ t := Or.inr hk
    rw [hu, Set.mem_singleton_iff] at hji hki
    have his : i ∈ s := hji ▸ hj
    have hit : i ∈ t := hki ▸ hk
    exact Set.disjoint_left.mp hd his hit

/-- Math Workspace anchor: h-5a9365165a38e9d8

Primitive integral idempotents are indexed exactly by single perfect subgroup classes. -/
theorem primitive_iff_unique_class (e : BurnsideRing G) :
    Primitive e ↔ ∃! i : PerfectClass G, e = ofPerfectClasses {i} := by
  constructor
  · intro he
    obtain ⟨s, hse⟩ := idempotentEquiv.surjective ⟨e, he.1⟩
    have hs : ofPerfectClasses s = e := congrArg Subtype.val hse
    obtain ⟨i, rfl⟩ := (primitive_of_perfect_classes_iff s).mp (hs.symm ▸ he)
    refine ⟨i, hs.symm, fun j hj => ?_⟩
    exact Set.singleton_eq_singleton_iff.mp (of_perfect_classes_injective (hj.symm.trans hs.symm))
  · rintro ⟨i, rfl, _⟩
    exact (primitive_of_perfect_classes_iff _).mpr ⟨i, rfl⟩

/-- Math Workspace anchor: h-5a9365165a38e9d8

A finite solvable group has exactly the zero and unit integral idempotents. -/
theorem idempotent_iff_zero_or_one_of_solvable [IsSolvable G] (e : BurnsideRing G) :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  constructor
  · intro he
    have hm (H : Subgroup G) : mark e H = mark e ⊥ := by
      rw [mark_ambient_residual e he H, ambientResidual, residual_eq_bot_of_solvable, Subgroup.map_bot]
    rcases mark_zero_or_one e he ⊥ with h | h
    · exact Or.inl (ext_marks fun H => (hm H).trans h)
    · exact Or.inr (ext_marks fun H => (hm H).trans h)
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

theorem burnside_zero_ne_one : (0 : BurnsideRing G) ≠ 1 := fun h =>
  Int.zero_ne_one (congrArg (fun e : BurnsideRing G => mark e (⊥ : Subgroup G)) h)

end MathLibrary.AbstractAlgebra.BurnsideIdempotents
