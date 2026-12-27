import MathLibrary.UniversalAlgebra.NearUnanimitySubproducts
import MathLibrary.UniversalAlgebra.PolynomialCongruence
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MathLibrary.UniversalAlgebra

open FirstOrder

universe u v z

variable {L : Language.{u,v}} {A : Type z} [L.Structure A]

/-- Math Workspace anchor: h-5a5717608783d8a5 JonssonIdentities. -/
def JonssonIdentities {N : ℕ} (t : Fin (N+1) → L.Term (Fin 3)) : Prop :=
  (∀ x y z : A, (t 0).realize ![x,y,z] = x) ∧
  (∀ x y z : A, (t (Fin.last N)).realize ![x,y,z] = z) ∧
  (∀ (i : Fin (N+1)) (x y : A), (t i).realize ![x,y,x] = x) ∧
  (∀ i : Fin N, i.val % 2 = 0 → ∀ x z : A,
    (t i.castSucc).realize ![x,x,z] = (t i.succ).realize ![x,x,z]) ∧
  (∀ i : Fin N, i.val % 2 = 1 → ∀ x z : A,
    (t i.castSucc).realize ![x,z,z] = (t i.succ).realize ![x,z,z])

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonssonVariable. -/
def jonssonVariable {k : ℕ} (l : Fin (2*k+2+1)) (i : Fin (k+1)) : Fin 3 :=
  if i.val + l.val/2 < k+1 then
    if l.val % 2 = 1 ∧ i.val + l.val/2 = k then 1 else 0
  else 2

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonssonFromNearUnanimity. -/
def jonssonFromNearUnanimity {k : ℕ} (p : L.Term (Fin (k+1))) (l : Fin (2*k+2+1)) :
    L.Term (Fin 3) :=
  p.relabel (jonssonVariable l)

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonsson_from_near_unanimity_realize. -/
theorem jonsson_from_near_unanimity_realize {k : ℕ} (p : L.Term (Fin (k+1)))
    (l : Fin (2*k+2+1)) (v : Fin 3 → A) :
    (jonssonFromNearUnanimity p l).realize v =
      p.realize (fun i => v (jonssonVariable l i)) :=
  Language.Term.realize_relabel

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonsson_from_near_unanimity_first. -/
theorem jonsson_from_near_unanimity_first {k : ℕ} (p : L.Term (Fin (k+1)))
    (hp : IsNearUnanimity (fun v : Fin (k+1) → A => p.realize v)) (x y z : A) :
    (jonssonFromNearUnanimity p 0).realize ![x,y,z] = x := by
  rw [jonsson_from_near_unanimity_realize]
  have hrow : (fun i : Fin (k+1) => ![x,y,z] (jonssonVariable 0 i)) = fun _ => x := by
    funext i
    have hi := i.isLt
    simp [jonssonVariable,hi]
  rw [hrow]
  exact near_unanimity_constant hp x

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonsson_from_near_unanimity_last. -/
theorem jonsson_from_near_unanimity_last {k : ℕ} (p : L.Term (Fin (k+1)))
    (hp : IsNearUnanimity (fun v : Fin (k+1) → A => p.realize v)) (x y z : A) :
    (jonssonFromNearUnanimity p (Fin.last (2*k+2))).realize ![x,y,z] = z := by
  rw [jonsson_from_near_unanimity_realize]
  have hrow : (fun i : Fin (k+1) => ![x,y,z] (jonssonVariable (Fin.last (2*k+2)) i)) = fun _ => z := by
    funext i
    have hi : ¬ i.val + (k+1) ≤ k := by omega
    simp [jonssonVariable,hi]
  rw [hrow]
  exact near_unanimity_constant hp z

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonsson_from_near_unanimity_middle. -/
theorem jonsson_from_near_unanimity_middle {k : ℕ} (p : L.Term (Fin (k+1)))
    (hp : IsNearUnanimity (fun v : Fin (k+1) → A => p.realize v))
    (l : Fin (2*k+2+1)) (x y : A) :
    (jonssonFromNearUnanimity p l).realize ![x,y,x] = x := by
  rw [jonsson_from_near_unanimity_realize]
  by_cases hodd : l.val % 2 = 1
  · have hl := l.isLt
    let j : Fin (k+1) := ⟨k-l.val/2, by omega⟩
    apply near_unanimity_almost_equal hp x _ j
    intro i hi
    have hv : i.val + l.val/2 ≠ k := by
      intro he
      apply hi
      apply Fin.ext
      dsimp [j]
      omega
    simp [jonssonVariable, hodd, hv]
    split <;> rfl
  · have hrow : (fun i : Fin (k+1) => ![x,y,x] (jonssonVariable l i)) = fun _ => x := by
      funext i
      simp [jonssonVariable,hodd]
      split <;> rfl
    rw [hrow]
    exact near_unanimity_constant hp x

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonsson_from_near_unanimity_even. -/
theorem jonsson_from_near_unanimity_even {k : ℕ} (p : L.Term (Fin (k+1)))
    (l : Fin (2*k+2)) (he : l.val % 2 = 0) (x z : A) :
    (jonssonFromNearUnanimity p l.castSucc).realize ![x,x,z] =
      (jonssonFromNearUnanimity p l.succ).realize ![x,x,z] := by
  rw [jonsson_from_near_unanimity_realize,jonsson_from_near_unanimity_realize]
  congr 1
  funext i
  have hdiv : (l.val+1)/2 = l.val/2 := by omega
  have hodd : (l.val+1)%2 = 1 := by omega
  have hn : l.val % 2 ≠ 1 := by omega
  simp only [jonssonVariable, Fin.val_castSucc, Fin.val_succ,hdiv,hn,hodd,false_and,true_and,if_false]
  split
  · split <;> rfl
  · rfl

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonsson_from_near_unanimity_odd. -/
theorem jonsson_from_near_unanimity_odd {k : ℕ} (p : L.Term (Fin (k+1)))
    (l : Fin (2*k+2)) (ho : l.val % 2 = 1) (x z : A) :
    (jonssonFromNearUnanimity p l.castSucc).realize ![x,z,z] =
      (jonssonFromNearUnanimity p l.succ).realize ![x,z,z] := by
  rw [jonsson_from_near_unanimity_realize,jonsson_from_near_unanimity_realize]
  congr 1
  funext i
  have hdiv : (l.val+1)/2 = l.val/2+1 := by omega
  have hn : (l.val+1)%2 ≠ 1 := by omega
  simp only [jonssonVariable, Fin.val_castSucc, Fin.val_succ,hdiv,ho,hn,false_and,true_and,if_false]
  split <;> split <;> try split
  all_goals first | rfl | (exfalso; omega)

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonsson_from_near_unanimity_identities. -/
theorem jonsson_from_near_unanimity_identities {k : ℕ} (p : L.Term (Fin (k+1)))
    (hp : IsNearUnanimity (fun v : Fin (k+1) → A => p.realize v)) :
    JonssonIdentities (A := A) (jonssonFromNearUnanimity p) :=
  ⟨jonsson_from_near_unanimity_first p hp,jonsson_from_near_unanimity_last p hp,
    jonsson_from_near_unanimity_middle p hp,
    jonsson_from_near_unanimity_even p,jonsson_from_near_unanimity_odd p⟩

/-- Math Workspace anchor: h-5a5717608783d8a5 interpretedFinitaryOperations. -/
def interpretedFinitaryOperations (L : Language.{u,v}) (A : Type z) [L.Structure A] :
    FinitaryOperations A :=
  fun n => Set.range (fun f : L.Functions n => Language.Structure.funMap f)

/-- Math Workspace anchor: h-5a5717608783d8a5 IsLanguageCongruence. -/
def IsLanguageCongruence (L : Language.{u,v}) {A : Type z} [L.Structure A]
    (r : Setoid A) : Prop :=
  IsAlgebraCongruence (interpretedFinitaryOperations L A) r.r

/-- Math Workspace anchor: h-5a5717608783d8a5 language_congruence_compatible_term. -/
theorem language_congruence_compatible_term {I : Type*} {r : Setoid A}
    (hr : IsLanguageCongruence L r) (t : L.Term I) (x y : I → A)
    (h : ∀ i, r (x i) (y i)) : r (t.realize x) (t.realize y) := by
  induction t with
  | var i => exact h i
  | @func n f ts ih =>
    exact hr.compatible n _ ⟨f,rfl⟩ _ _ ih

/-- Math Workspace anchor: h-5a5717608783d8a5 language_congruence_inf. -/
theorem language_congruence_inf {r s : Setoid A}
    (hr : IsLanguageCongruence L r) (hs : IsLanguageCongruence L s) :
    IsLanguageCongruence L (r ⊓ s) := by
  refine ⟨(r ⊓ s).iseqv, ?_⟩
  intro n f hf x y h
  exact ⟨hr.compatible n f hf x y (fun i => (h i).1),
    hs.compatible n f hf x y (fun i => (h i).2)⟩

/-- Math Workspace anchor: h-5a5717608783d8a5 language_congruence_sup. -/
theorem language_congruence_sup {r s : Setoid A}
    (hr : IsLanguageCongruence L r) (hs : IsLanguageCongruence L s) :
    IsLanguageCongruence L (r ⊔ s) := by
  apply (algebra_congruence_iff_preserves_polynomials (r ⊔ s).iseqv).2
  intro p hp x y h
  have hpr := algebra_congruence_preserves_polynomials hr p hp
  have hps := algebra_congruence_preserves_polynomials hs p hp
  change (r ⊔ s) x y at h
  change (r ⊔ s) (p x) (p y)
  rw [Setoid.sup_eq_eqvGen] at h ⊢
  change Relation.EqvGen (fun a b => r a b ∨ s a b) x y at h
  change Relation.EqvGen (fun a b => r a b ∨ s a b) (p x) (p y)
  induction h with
  | rel x y h => exact .rel _ _ (h.elim (fun h => Or.inl (hpr _ _ h)) (fun h => Or.inr (hps _ _ h)))
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Math Workspace anchor: h-5a5717608783d8a5 jonsson_distributive_congruences. -/
theorem jonsson_distributive_congruences {N : ℕ} (t : Fin (N+1) → L.Term (Fin 3))
    (ht : JonssonIdentities (A := A) t)
    (α β γ : Setoid A)
    (hα : IsLanguageCongruence L α) (hβ : IsLanguageCongruence L β)
    (hγ : IsLanguageCongruence L γ) :
    α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ (α ⊓ γ) := by
  apply le_antisymm
  · intro a c h
    have ha : α a c := h.1
    have hbc : (β ⊔ γ) a c := h.2
    let ρ := (α ⊓ β) ⊔ (α ⊓ γ)
    let f (i : Fin (N+1)) (b : A) := (t i).realize ![a,b,c]
    have hstay (i : Fin (N+1)) (b : A) : α (f i b) a := by
      have hh : α (f i b) ((t i).realize ![a,b,a]) :=
        language_congruence_compatible_term hα (t i) ![a,b,c] ![a,b,a] (by
          intro j
          fin_cases j
          · exact α.refl' _
          · exact α.refl' _
          · exact α.symm' ha)
      rwa [ht.2.2.1 i a b] at hh
    have hrel (i : Fin (N+1)) (x y : A) (hxy : β x y ∨ γ x y) :
        ρ (f i x) (f i y) := by
      have hax : α (f i x) (f i y) :=
        α.trans' (hstay i x) (α.symm' (hstay i y))
      rcases hxy with hb | hg
      · have hbr : β (f i x) (f i y) :=
          language_congruence_compatible_term hβ (t i) ![a,x,c] ![a,y,c] (by
            intro j; fin_cases j
            · exact β.refl' _
            · exact hb
            · exact β.refl' _)
        exact (show α ⊓ β ≤ ρ from le_sup_left) ⟨hax,hbr⟩
      · have hgr : γ (f i x) (f i y) :=
          language_congruence_compatible_term hγ (t i) ![a,x,c] ![a,y,c] (by
            intro j; fin_cases j
            · exact γ.refl' _
            · exact hg
            · exact γ.refl' _)
        exact (show α ⊓ γ ≤ ρ from le_sup_right) ⟨hax,hgr⟩
    have hpath (i : Fin (N+1)) : ρ (f i a) (f i c) := by
      rw [Setoid.sup_eq_eqvGen] at hbc
      change Relation.EqvGen (fun x y => β x y ∨ γ x y) a c at hbc
      have hmap : ∀ x y, Relation.EqvGen (fun x y => β x y ∨ γ x y) x y →
          ρ (f i x) (f i y) := by
        intro x y h
        induction h with
        | rel x y h => exact hrel i _ _ h
        | refl x => exact ρ.refl' _
        | symm x y _ ih => exact ρ.symm' ih
        | trans x y z _ _ ih ih' => exact ρ.trans' ih ih'
      exact hmap a c hbc
    have hzero : f 0 a = a := ht.1 a a c
    have hlast : f (Fin.last N) a = c := ht.2.1 a a c
    have hchain : ∀ n (hn : n ≤ N), ρ a (f ⟨n, by omega⟩ a) := by
      intro n
      induction n with
      | zero =>
        intro hn
        change ρ a (f 0 a)
        rw [hzero]
      | succ n ih =>
        intro hn
        let i : Fin N := ⟨n,by omega⟩
        have hleft : ρ a (f i.castSucc a) := ih (by omega)
        change ρ a (f i.succ a)
        by_cases he : n % 2 = 0
        · have hstep : f i.castSucc a = f i.succ a := ht.2.2.2.1 i he a c
          rwa [← hstep]
        · have ho : n % 2 = 1 := by omega
          have hstep : f i.castSucc c = f i.succ c := ht.2.2.2.2 i ho a c
          have hright := ρ.trans' hleft (hpath i.castSucc)
          rw [hstep] at hright
          exact ρ.trans' hright (ρ.symm' (hpath i.succ))
    have hresult : ρ a (f (Fin.last N) a) := hchain N le_rfl
    rw [hlast] at hresult
    exact hresult
  · exact sup_le (inf_le_inf_left α le_sup_left) (inf_le_inf_left α le_sup_right)

/-- Math Workspace anchor: h-2ca3bc49a2153120 near_unanimity_congruence_distributive. -/
theorem near_unanimity_congruence_distributive {k : ℕ} (p : L.Term (Fin (k+1)))
    (hp : IsNearUnanimity (fun v : Fin (k+1) → A => p.realize v))
    (α β γ : Setoid A)
    (hα : IsLanguageCongruence L α) (hβ : IsLanguageCongruence L β)
    (hγ : IsLanguageCongruence L γ) :
    α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ (α ⊓ γ) :=
  jonsson_distributive_congruences _ (jonsson_from_near_unanimity_identities p hp) α β γ hα hβ hγ

/-- Math Workspace anchor: h-5a5717608783d8a5 LanguageCongruences. -/
abbrev LanguageCongruences (L : Language.{u,v}) (A : Type z) [L.Structure A] :=
  {r : Setoid A // IsLanguageCongruence L r}

/-- Math Workspace anchor: h-5a5717608783d8a5 language_congruence_lattice. -/
@[reducible] def language_congruence_lattice (L : Language.{u,v}) (A : Type z)
    [L.Structure A] : Lattice (LanguageCongruences L A) :=
  Subtype.lattice (fun ⦃x y⦄ hx hy => language_congruence_sup (L := L) (r := x) (s := y) hx hy)
    (fun ⦃x y⦄ hx hy => language_congruence_inf (L := L) (r := x) (s := y) hx hy)

/-- Math Workspace anchor: h-5a5717608783d8a5 jonsson_congruence_distrib_lattice. -/
@[reducible] def jonsson_congruence_distrib_lattice {N : ℕ} (t : Fin (N+1) → L.Term (Fin 3))
    (ht : JonssonIdentities (A := A) t) : DistribLattice (LanguageCongruences L A) := by
  letI := language_congruence_lattice L A
  apply DistribLattice.ofInfSupLe
  intro α β γ
  change α.val ⊓ (β.val ⊔ γ.val) ≤ (α.val ⊓ β.val) ⊔ (α.val ⊓ γ.val)
  rw [jonsson_distributive_congruences t ht α.val β.val γ.val α.property β.property γ.property]

/-- Math Workspace anchor: h-2ca3bc49a2153120 near_unanimity_congruence_distrib_lattice. -/
@[reducible] def near_unanimity_congruence_distrib_lattice {k : ℕ} (p : L.Term (Fin (k+1)))
    (hp : IsNearUnanimity (fun v : Fin (k+1) → A => p.realize v)) :
    DistribLattice (LanguageCongruences L A) :=
  jonsson_congruence_distrib_lattice _ (jonsson_from_near_unanimity_identities p hp)

/-- Math Workspace anchor: h-5a5717608783d8a5 jonsson_theory_congruence_distributive. -/
theorem jonsson_theory_congruence_distributive {L : Language.{u,v}} (T : L.Theory)
    {N : ℕ} (t : Fin (N+1) → L.Term (Fin 3))
    (ht : ∀ (M : Type z) [L.Structure M] [M ⊨ T], JonssonIdentities (A := M) t) :
    ∀ (M : Type z) [L.Structure M] [M ⊨ T], Nonempty (DistribLattice (LanguageCongruences L M)) :=
  fun M _ _ => ⟨jonsson_congruence_distrib_lattice t (ht M)⟩

/-- Math Workspace anchor: h-2ca3bc49a2153120 jonsson_uniform_theory. -/
theorem jonsson_uniform_theory {L : Language.{u,v}} (T : L.Theory) {k : ℕ} (p : L.Term (Fin (k+1)))
    (hp : ∀ (M : Type z) [L.Structure M] [M ⊨ T],
      IsNearUnanimity (fun v : Fin (k+1) → M => p.realize v)) :
    ∃ t : Fin (2*k+2+1) → L.Term (Fin 3),
      ∀ (M : Type z) [L.Structure M] [M ⊨ T], JonssonIdentities (A := M) t :=
  ⟨jonssonFromNearUnanimity p, fun M _ _ => jonsson_from_near_unanimity_identities p (hp M)⟩

/-- Math Workspace anchor: h-2ca3bc49a2153120 near_unanimity_theory_congruence_distributive. -/
theorem near_unanimity_theory_congruence_distributive {L : Language.{u,v}} (T : L.Theory)
    {k : ℕ} (p : L.Term (Fin (k+1)))
    (hp : ∀ (M : Type z) [L.Structure M] [M ⊨ T],
      IsNearUnanimity (fun v : Fin (k+1) → M => p.realize v)) :
    ∀ (M : Type z) [L.Structure M] [M ⊨ T], Nonempty (DistribLattice (LanguageCongruences L M)) :=
  jonsson_theory_congruence_distributive T (jonssonFromNearUnanimity p)
    (fun M _ _ => jonsson_from_near_unanimity_identities p (hp M))

end MathLibrary.UniversalAlgebra
