import MathLibrary.Logic.ConstructibleExamples
import MathLibrary.Logic.ReflectionExamples
import MathLibrary.Logic.RankExamples
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite

namespace MathLibrary.Logic.ConstructibleEvenOrdinals
open ZFSet Ordinal Order Cardinal
open MathLibrary.Logic.FiniteLevyReflection
open MathLibrary.Logic.ConstructibleHierarchy
open MathLibrary.Logic.ConstructibleInitialStages (Def DefCode definedSubset)
open MathLibrary.Logic.ConstructibleExamples (code_mem_Def)
open MathLibrary.Logic.ReflectionExamples (allF impF iffF transitiveAt ordinalAt)
universe u

private def orF {n : ℕ} (p q : Formula n) : Formula n :=
  .neg (.conj (.neg p) (.neg q))

private theorem rel_all (M : ZFSet.{u}) {n : ℕ} (p : Formula (n+1))
    (s : Fin n → ZFSet.{u}) : Relative M (allF p) s ↔ ∀ z ∈ M, Relative M p (Fin.cons z s) := by
  change (¬ ∃ z, z ∈ M ∧ ¬ Relative M p (Fin.cons z s)) ↔ _
  push Not
  rfl

private theorem rel_imp (M : ZFSet.{u}) {n : ℕ} (p q : Formula n)
    (s : Fin n → ZFSet.{u}) : Relative M (impF p q) s ↔ (Relative M p s → Relative M q s) := by
  change (¬ (Relative M p s ∧ ¬ Relative M q s)) ↔ _
  tauto

private theorem rel_iff (M : ZFSet.{u}) {n : ℕ} (p q : Formula n)
    (s : Fin n → ZFSet.{u}) : Relative M (iffF p q) s ↔ (Relative M p s ↔ Relative M q s) := by
  change (Relative M (impF p q) s ∧ Relative M (impF q p) s) ↔ _
  rw [rel_imp,rel_imp]
  tauto

private theorem rel_or (M : ZFSet.{u}) {n : ℕ} (p q : Formula n)
    (s : Fin n → ZFSet.{u}) : Relative M (orF p q) s ↔ (Relative M p s ∨ Relative M q s) := by
  change (¬ (¬ Relative M p s ∧ ¬ Relative M q s)) ↔ _
  tauto

private theorem rel_transitive (M : ZFSet.{u}) (hm : M.IsTransitive)
    {n : ℕ} (i : Fin n) (s : Fin n → ZFSet.{u}) (hs : s i ∈ M) :
    Relative M (transitiveAt i) s ↔ (s i).IsTransitive := by
  simp only [transitiveAt, rel_all, rel_imp, Realize, Fin.cons_zero, Fin.cons_succ]
  change (∀ y ∈ M, y ∈ s i → ∀ z ∈ M, z ∈ y → z ∈ s i) ↔ _
  constructor
  · intro h y hy z hz
    exact h y (hm.mem_trans hy hs) hy z (hm.mem_trans hz (hm.mem_trans hy hs)) hz
  · intro h y _ hy z _ hz
    exact h.mem_trans hz hy

private theorem rel_ordinal (M : ZFSet.{u}) (hm : M.IsTransitive)
    (x : ZFSet.{u}) (hx : x ∈ M) :
    Relative M (ordinalAt (0 : Fin 1)) (Fin.cons x Fin.elim0) ↔ x.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  change (Relative M (transitiveAt 0) (Fin.cons x Fin.elim0) ∧
    Relative M (allF (impF (.member 0 1) (transitiveAt 0))) (Fin.cons x Fin.elim0)) ↔ _
  rw [rel_transitive M hm 0 _ (by simpa using hx), rel_all]
  simp only [Fin.cons_zero]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    have hyM := hm.mem_trans hy hx
    exact (rel_transitive M hm 0 _ (by simpa using hyM)).mp
      ((rel_imp M _ _ _).mp (h y hyM) (by simpa [Realize] using hy))
  · intro h y hyM
    apply (rel_imp M _ _ _).mpr
    intro hy
    exact (rel_transitive M hm 0 _ (by simpa using hyM)).mpr (h y (by simpa [Realize] using hy))

/-- The literal first-order formula: variables are P,z at the root; every
element of P is a pair of distinct members of z, and each member of z
belongs to exactly one member of P. -/
def partitionFormula : Formula 2 :=
  .conj
    (allF (impF (.member 0 1)
      (.ex (.conj (.member 0 3)
        (.ex (.conj (.member 0 4)
          (.conj (.neg (.equal 0 1))
            (allF (iffF (.member 0 3) (orF (.equal 0 2) (.equal 0 1)))))))))))
    (allF (impF (.member 0 2)
      (.ex (.conj (.member 0 2)
        (.conj (.member 1 0)
          (allF (impF (.conj (.member 0 3) (.member 2 0)) (.equal 0 1))))))))

/-- Semantic property exactly matching the source's two-element partition. -/
def PairPartition (z P : ZFSet.{u}) : Prop :=
  (∀ a ∈ P, ∃ r ∈ z, ∃ s ∈ z, r ≠ s ∧ a = {r,s}) ∧
  ∀ r ∈ z, ∃! a, a ∈ P ∧ r ∈ a

theorem partition_formula_exact (M z P : ZFSet.{u}) (hm : M.IsTransitive)
    (hz : z ∈ M) (hp : P ∈ M) :
    Relative M partitionFormula (Fin.cons P (Fin.cons z Fin.elim0)) ↔ PairPartition z P := by
  unfold partitionFormula PairPartition
  simp only [rel_all,rel_imp,rel_iff,rel_or,Realize, Fin.cons_zero]
  change ((∀ a ∈ M, a ∈ P → ∃ r, r ∈ M ∧ r ∈ z ∧
      ∃ s, s ∈ M ∧ s ∈ z ∧ (s ≠ r) ∧
        ∀ w ∈ M, (w ∈ a ↔ w = r ∨ w = s)) ∧
    (∀ r ∈ M, r ∈ z → ∃ a, a ∈ M ∧ a ∈ P ∧ r ∈ a ∧
      ∀ b ∈ M, b ∈ P ∧ r ∈ b → b = a)) ↔ _
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro a ha
      have haM := hm.mem_trans ha hp
      obtain ⟨r,hrM,hr,s,hsM,hs,hn,he⟩ := h1 a haM ha
      refine ⟨r,hr,s,hs,Ne.symm hn,?_⟩
      ext w
      rw [ZFSet.mem_pair]
      constructor
      · intro hw
        exact (he w (hm.mem_trans hw haM)).mp hw
      · intro hw
        exact (he w (hw.elim (fun h => h.symm ▸ hrM) (fun h => h.symm ▸ hsM))).mpr hw
    · intro r hr
      obtain ⟨a,_,ha,hra,hu⟩ := h2 r (hm.mem_trans hr hz) hr
      exact ⟨a,⟨ha,hra⟩,fun b hb => hu b (hm.mem_trans hb.1 hp) hb⟩
  · rintro ⟨h1,h2⟩
    constructor
    · intro a _ ha
      obtain ⟨r,hr,s,hs,hn,rfl⟩ := h1 a ha
      exact ⟨r,hm.mem_trans hr hz,hr,s,hm.mem_trans hs hz,hs,Ne.symm hn,
        fun w _ => ZFSet.mem_pair⟩
    · intro r _ hr
      obtain ⟨a,ha,hu⟩ := h2 r hr
      exact ⟨a,hm.mem_trans ha.1 hp,ha.1,ha.2,fun b _ hb => hu b hb⟩

/-- Actual ordinal-plus-partition predicate in the primitive syntax. -/
def evenFormula : Formula 1 := .conj (ordinalAt 0) (.ex partitionFormula)

noncomputable def omegaLayer : ZFSet.{u} := constructible (ω : Ordinal.{u})

private theorem omega_is_v : omegaLayer.{u} = vonNeumann (ω : Ordinal.{u}) :=
  constructible_omega_agrees.trans
    MathLibrary.Logic.ConstructibleInitialStages.first_strict_difference.2.1

private theorem omega_transitive : omegaLayer.{u}.IsTransitive :=
  constructible_layer_properties.1 ω

noncomputable def natOrd (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

private theorem natOrd_inj : Function.Injective (natOrd.{u}) := by
  intro m n h
  exact_mod_cast Ordinal.toZFSet_injective h

private theorem mem_natOrd_iff (x : ZFSet.{u}) (n : ℕ) :
    x ∈ natOrd n ↔ ∃ m : ℕ, m < n ∧ x = natOrd m := by
  rw [natOrd,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨m,by exact_mod_cast ha,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨(m : Ordinal),by exact_mod_cast hm,rfl⟩

private theorem natOrd_mem_omega (n : ℕ) : natOrd.{u} n ∈ omegaLayer := by
  rw [omega_is_v,ZFSet.mem_vonNeumann,natOrd,Ordinal.rank_toZFSet]
  exact Ordinal.natCast_lt_omega0 n

private theorem ordinals_in_omega (x : ZFSet.{u}) (hx : x ∈ omegaLayer) :
    x.IsOrdinal ↔ ∃ n : ℕ, x = natOrd n := by
  constructor
  · intro h
    have hmem := (constructible_layer_properties.2.2.2 ω x).mp ⟨hx,h⟩
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmem
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
    exact ⟨n,rfl⟩
  · rintro ⟨n,rfl⟩
    exact ZFSet.isOrdinal_toZFSet _

private noncomputable def block (i : ℕ) : ZFSet.{u} := {natOrd (2*i),natOrd (2*i+1)}
private noncomputable def partition (k : ℕ) : ZFSet.{u} :=
  ZFSet.range (fun i : Fin k => block i.val)

private theorem block_rank_le (k : ℕ) (i : Fin k) :
    (block.{u} i.val).rank ≤ (2*k : ℕ) := by
  simp only [block,ZFSet.rank_pair,natOrd,Ordinal.rank_toZFSet,max_le_iff,Order.succ_le_iff]
  constructor
  · exact_mod_cast (show 2*i.val < 2*k by omega)
  · exact_mod_cast (show 2*i.val+1 < 2*k by omega)

private theorem partition_mem_omega (k : ℕ) : partition.{u} k ∈ omegaLayer := by
  rw [omega_is_v,ZFSet.mem_vonNeumann,partition,ZFSet.rank_range]
  apply lt_of_le_of_lt (Ordinal.iSup_le (fun i => ?_)) (Ordinal.natCast_lt_omega0 (2*k+1))
  rw [Nat.cast_succ,←Order.succ_eq_add_one]
  exact Order.succ_le_succ (block_rank_le k i)

private theorem block_membership (m i : ℕ) : natOrd.{u} m ∈ block i ↔ (m = 2*i ∨ m = 2*i+1) := by
  rw [block,ZFSet.mem_pair]
  exact or_congr (natOrd_inj.eq_iff) (natOrd_inj.eq_iff)

private theorem explicit_partition (k : ℕ) : PairPartition (natOrd.{u} (2*k)) (partition k) := by
  constructor
  · intro a ha
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
    refine ⟨natOrd (2*i.val), (mem_natOrd_iff _ _).mpr ⟨_,by omega,rfl⟩,
      natOrd (2*i.val+1),(mem_natOrd_iff _ _).mpr ⟨_,by omega,rfl⟩, ?_, rfl⟩
    intro h
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (natOrd_inj h)
  · intro r hr
    obtain ⟨m,hm,rfl⟩ := (mem_natOrd_iff r _).mp hr
    let i : Fin k := ⟨m/2,by omega⟩
    refine ⟨block i.val,⟨ZFSet.mem_range.mpr ⟨i,rfl⟩,(block_membership m i.val).mpr ?_⟩,?_⟩
    · change m = 2*(m/2) ∨ m = 2*(m/2)+1
      omega
    · intro a ha
      obtain ⟨j,hj⟩ := ZFSet.mem_range.mp ha.1
      have hjm := (block_membership m j.val).mp (hj.symm ▸ ha.2)
      have hji : j.val = i.val := by
        change j.val = m/2
        omega
      rw [←hj,hji]

private theorem card_natOrd (n : ℕ) [Fintype (natOrd.{u} n)] :
    Fintype.card (natOrd.{u} n) = n := by
  let e : Fin n → natOrd.{u} n := fun i => ⟨natOrd i.val,(mem_natOrd_iff _ _).mpr ⟨i.val,i.2,rfl⟩⟩
  have he : Function.Bijective e := by
    refine ⟨?_,?_⟩
    · intro i j h
      exact Fin.ext (natOrd_inj (congrArg Subtype.val h))
    · intro x
      obtain ⟨m,hm,hx⟩ := (mem_natOrd_iff x.val n).mp x.2
      exact ⟨⟨m,hm⟩,Subtype.ext hx.symm⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective e he)).symm

private theorem card_pair (r s : ZFSet.{u}) (hne : r ≠ s) :
    Nat.card ({r,s} : ZFSet.{u}) = 2 := by
  let e : Fin 2 → ({r,s} : ZFSet.{u}) :=
    fun i => if i.val = 0 then ⟨r,ZFSet.mem_pair.mpr (Or.inl rfl)⟩ else ⟨s,ZFSet.mem_pair.mpr (Or.inr rfl)⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp [e] at h ⊢
      · exact hne h
      · exact hne h.symm
    · intro x
      rcases ZFSet.mem_pair.mp x.2 with hr|hs
      · exact ⟨0, Subtype.ext (by simpa [e] using hr.symm)⟩
      · exact ⟨1, Subtype.ext (by simpa [e] using hs.symm)⟩
  simpa using (Nat.card_congr (Equiv.ofBijective e he)).symm

private theorem finite_pair_partition_even (n : ℕ) (P : ZFSet.{u})
    (hp : P ∈ omegaLayer) (h : PairPartition (natOrd.{u} n) P) : Even n := by
  classical
  have hP' : P ∈ vonNeumann (ω : Ordinal.{u}) := omega_is_v ▸ hp
  have hz' : natOrd.{u} n ∈ vonNeumann (ω : Ordinal.{u}) := omega_is_v ▸ natOrd_mem_omega n
  letI : Fintype P := @Fintype.ofFinite _ (MathLibrary.Logic.RankExamples.hf_member_finite ⟨P,hP'⟩)
  letI : Fintype (natOrd.{u} n) := @Fintype.ofFinite _ (MathLibrary.Logic.RankExamples.hf_member_finite ⟨_,hz'⟩)
  have hsub (a : P) : a.val ⊆ natOrd.{u} n := by
    obtain ⟨r,hr,s,hs,_,he⟩ := h.1 a.val a.2
    intro x hx
    rw [he,ZFSet.mem_pair] at hx
    exact hx.elim (fun e => e.symm ▸ hr) (fun e => e.symm ▸ hs)
  letI (a : P) : Fintype a.val :=
    @Fintype.ofFinite _ (MathLibrary.Logic.RankExamples.hf_member_finite
      ⟨a.val,(ZFSet.isTransitive_vonNeumann _).mem_trans a.2 hP'⟩)
  let map : (Σ a : P, a.val) → natOrd.{u} n :=
    fun a => ⟨a.2.val,hsub a.1 a.2.2⟩
  have hb : Function.Bijective map := by
    constructor
    · rintro ⟨a,r⟩ ⟨b,s⟩ he
      have hrs : r.val = s.val := congrArg Subtype.val he
      obtain ⟨c,_,hu⟩ := h.2 r.val (hsub a r.2)
      have hab : a = b := Subtype.ext ((hu a.val ⟨a.2,r.2⟩).trans
        (hu b.val ⟨b.2,hrs.symm ▸ s.2⟩).symm)
      subst b
      have he' : r = s := Subtype.ext hrs
      subst s
      rfl
    · intro r
      obtain ⟨a,ha,_⟩ := h.2 r.val r.2
      exact ⟨⟨⟨a,ha.1⟩,⟨r.val,ha.2⟩⟩,rfl⟩
  have hcard (a : P) : Fintype.card a.val = 2 := by
    obtain ⟨r,_,s,_,hne,he⟩ := h.1 a.val a.2
    rw [← Nat.card_eq_fintype_card,he]
    exact card_pair r s hne
  have he := Fintype.card_congr (Equiv.ofBijective map hb)
  rw [Fintype.card_sigma,card_natOrd] at he
  simp only [hcard,Finset.sum_const,Finset.card_univ] at he
  change Fintype.card P * 2 = n at he
  exact ⟨Fintype.card P,by omega⟩

/-- The actual subset of the finite ordinals consisting of the even ones. -/
noncomputable def evenOrdinals : ZFSet.{u} :=
  ZFSet.range (fun n : ℕ => natOrd (2*n))

private theorem even_ordinal_formula_iff (x : ZFSet.{u}) (hx : x ∈ omegaLayer) :
    Relative omegaLayer evenFormula (Fin.cons x Fin.elim0) ↔ x ∈ evenOrdinals := by
  change (Relative omegaLayer (ordinalAt 0) (Fin.cons x Fin.elim0) ∧
    ∃ P ∈ omegaLayer, Relative omegaLayer partitionFormula (Fin.cons P (Fin.cons x Fin.elim0))) ↔ _
  rw [rel_ordinal _ omega_transitive x hx,ordinals_in_omega x hx,evenOrdinals,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨n,rfl⟩,P,hP,hf⟩
    have h := finite_pair_partition_even n P hP
      ((partition_formula_exact _ _ _ omega_transitive hx hP).mp hf)
    obtain ⟨k,hk⟩ := h
    exact ⟨k,congrArg natOrd (by omega)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨⟨2*k,rfl⟩,partition k,partition_mem_omega k,
      (partition_formula_exact _ _ _ omega_transitive hx (partition_mem_omega k)).mpr
        (explicit_partition k)⟩

private theorem even_subset_of_omega : evenOrdinals.{u} ⊆ omegaLayer := by
  intro x hx
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
  exact natOrd_mem_omega _

private theorem even_not_in_omega : evenOrdinals.{u} ∉ omegaLayer := by
  rw [omega_is_v,ZFSet.mem_vonNeumann]
  intro h
  obtain ⟨m,hm⟩ := Ordinal.lt_omega0.mp h
  have hmem : natOrd.{u} (2*m) ∈ evenOrdinals := ZFSet.mem_range.mpr ⟨m,rfl⟩
  have hlt := ZFSet.rank_lt_of_mem hmem
  rw [natOrd,Ordinal.rank_toZFSet,hm] at hlt
  have hn : 2*m < m := by exact_mod_cast hlt
  omega

private theorem defined_member (M x : ZFSet.{u}) (f : Formula 1) :
    x ∈ definedSubset M (⟨0,f,Fin.elim0⟩ : DefCode M) ↔
      x ∈ M ∧ Relative M f (Fin.cons x Fin.elim0) := by
  rw [definedSubset,ZFSet.mem_sep]
  change (x ∈ M ∧ Relative M f (Fin.cons x (fun i => (Fin.elim0 i : M).val))) ↔ _
  have h : (fun i : Fin 0 => (Fin.elim0 i : M).val) = (Fin.elim0 : Fin 0 → ZFSet.{u}) := by
    funext i
    exact Fin.elim0 i
  rw [h]

/-- Math Workspace anchor: h-3876a9c7ff71b199
Actual parameter-free first-order code defining the even finite ordinals
over L_omega, with membership in the successor but not in L_omega itself. -/
theorem even_ordinals_constructible :
    definedSubset omegaLayer.{u} (⟨0,evenFormula,Fin.elim0⟩ : DefCode omegaLayer.{u}) = evenOrdinals ∧
    evenOrdinals.{u} ∈ constructible (succ (ω : Ordinal.{u})) ∧
    evenOrdinals.{u} ∉ constructible (ω : Ordinal.{u}) := by
  have he : definedSubset omegaLayer.{u} (⟨0,evenFormula,Fin.elim0⟩ : DefCode omegaLayer.{u}) = evenOrdinals := by
    apply ZFSet.ext
    intro x
    apply (defined_member omegaLayer x evenFormula).trans
    constructor
    · rintro ⟨hx,hf⟩
      exact (even_ordinal_formula_iff x hx).mp hf
    · intro hx
      have hM := even_subset_of_omega hx
      exact ⟨hM,(even_ordinal_formula_iff x hM).mpr hx⟩
  have hd : evenOrdinals.{u} ∈ Def omegaLayer :=
    (congrArg (fun z => z ∈ Def omegaLayer) he).mp
      (code_mem_Def omegaLayer (⟨0,evenFormula,Fin.elim0⟩ : DefCode omegaLayer))
  have hs : evenOrdinals.{u} ∈ constructible (succ (ω : Ordinal.{u})) := by
    have hc := constructible_succ (ω : Ordinal.{u})
    exact hc.symm ▸ hd
  exact And.intro he (And.intro hs even_not_in_omega)

end MathLibrary.Logic.ConstructibleEvenOrdinals
