import MathLibrary.Logic.CohenCategory
import MathLibrary.Logic.CohenProduct
import Mathlib.Data.Finset.Range

namespace MathLibrary.Logic.CohenExamples

open Set
open MathLibrary.Logic.CohenReal
open MathLibrary.Logic.CohenCategory (Cylinder cohen_sequences_dense_gdelta)
open MathLibrary.Logic.CohenProduct

/-- Complete a genuine finite condition with zeroes exactly outside its domain. -/
def zeroFill (p : Condition) : ℕ → Bool :=
  fun n => if hn : n ∈ p.dom then p.value ⟨n,hn⟩ else false

theorem zeroFill_fragment (p : Condition) : Fragment p (zeroFill p) := by
  intro n b hb
  obtain ⟨hn,he⟩ := hb
  simpa [zeroFill,hn] using he

private def restrict (s : Finset ℕ) (c : ℕ → Bool) : Condition :=
  ⟨s,fun i => c i.1⟩

private theorem restrict_stronger {p : Condition} {s : Finset ℕ} {c : ℕ → Bool}
    (hdom : p.dom ⊆ s) (hfrag : Fragment p c) : Stronger (restrict s c) p :=
  fun n b h => ⟨hdom h.choose,hfrag n b h⟩

/-- The real dense suborder of conditions with exactly an initial interval domain. -/
def Initial := {p : Condition // ∃ n, p.dom = Finset.range n}

def InitialStronger (q p : Initial) : Prop := Stronger q.1 p.1

def InitialDense (D : Set Initial) : Prop :=
  ∀ p, ∃ q ∈ D, InitialStronger q p

structure IsInitialFilter (H : Set Initial) : Prop where
  nonempty : H.Nonempty
  weakClosed : ∀ ⦃p q⦄, q ∈ H → InitialStronger q p → p ∈ H
  directed : ∀ ⦃p q⦄, p ∈ H → q ∈ H → ∃ r ∈ H, InitialStronger r p ∧ InitialStronger r q

def InitialGeneric (𝒬 : Set (Set Initial)) (H : Set Initial) : Prop :=
  IsInitialFilter H ∧ ∀ D ∈ 𝒬, InitialDense D → ∃ p ∈ H, p ∈ D

theorem initial_dense : ∀ p : Condition, ∃ q : Initial, Stronger q.1 p := by
  intro p
  obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range p.dom
  refine ⟨⟨restrict (Finset.range n) (zeroFill p),n,rfl⟩,?_⟩
  exact restrict_stronger hn (zeroFill_fragment p)

/-- Correct pullback requirement consists of initial conditions stronger than
some member of D, not merely D∩Q. -/
def initialRequirement (D : Set Condition) : Set Initial :=
  {q | ∃ p ∈ D, Stronger q.1 p}

theorem initial_requirement_dense (D : Set Condition) (hD : CohenReal.Dense D) :
    InitialDense (initialRequirement D) := by
  intro p
  obtain ⟨q,hq,hqp⟩ := hD p.1
  obtain ⟨r,hrq⟩ := initial_dense q
  exact ⟨r,⟨q,hq,hrq⟩,fun n b h => hrq n b (hqp n b h)⟩

/-- Weak closure of an actual initial suborder filter in the full order. -/
def recover (H : Set Initial) : Set Condition :=
  {p | ∃ q ∈ H, Stronger q.1 p}

theorem initial_generic_recover
    (𝒟 : Set (Set Condition)) (𝒬 : Set (Set Initial)) (H : Set Initial)
    (hclosure : ∀ D ∈ 𝒟, CohenReal.Dense D → initialRequirement D ∈ 𝒬)
    (hH : InitialGeneric 𝒬 H) : Generic 𝒟 (recover H) := by
  constructor
  · constructor
    · obtain ⟨p,hp⟩ := hH.1.nonempty
      exact ⟨p.1,p,hp,fun _ _ h => h⟩
    · intro p q hq hqp
      obtain ⟨r,hr,hrq⟩ := hq
      exact ⟨r,hr,fun n b h => hrq n b (hqp n b h)⟩
    · intro p q hp hq
      obtain ⟨s,hs,hsp⟩ := hp
      obtain ⟨t,ht,htq⟩ := hq
      obtain ⟨r,hr,hrs,hrt⟩ := hH.1.directed hs ht
      exact ⟨r.1,⟨r,hr,fun _ _ h => h⟩,fun n b h => hrs n b (hsp n b h),
        fun n b h => hrt n b (htq n b h)⟩
  · intro D hD hdense
    obtain ⟨r,hr,p,hp,hrp⟩ :=
      hH.2 (initialRequirement D) (hclosure D hD hdense) (initial_requirement_dense D hdense)
    exact ⟨p,⟨r,hr,hrp⟩,hp⟩

/-- Math Workspace anchor: h-c3c65ed6d759f37b -/
theorem initial_suborder_example :
    (∀ p : Condition, ∃ q : Initial, Stronger q.1 p) ∧
    (∀ D, CohenReal.Dense D → InitialDense (initialRequirement D)) ∧
    (∀ (𝒟 : Set (Set Condition)) (𝒬 : Set (Set Initial)) (H : Set Initial),
      (∀ D ∈ 𝒟, CohenReal.Dense D → initialRequirement D ∈ 𝒬) →
        InitialGeneric 𝒬 H → Generic 𝒟 (recover H) ∧
          (∀ q : Initial, q.1 ∈ recover H ↔ q ∈ H)) := by
  refine ⟨initial_dense,initial_requirement_dense,?_⟩
  intro 𝒟 𝒬 H hclosure hH
  refine ⟨initial_generic_recover 𝒟 𝒬 H hclosure hH,?_⟩
  intro q
  constructor
  · rintro ⟨r,hr,hrq⟩
    exact hH.1.weakClosed hr hrq
  · exact fun hq => ⟨q,hq,fun _ _ h => h⟩

/-- D_N from the source: a complete occurrence of the actual finite string. -/
def blockRequirement {ℓ : ℕ} (s : Fin ℓ → Bool) (N : ℕ) : Set Condition :=
  {p | ∃ m ≥ N, ∀ j : Fin ℓ, Holds p (m+j.1) (s j)}

theorem block_requirement_dense {ℓ : ℕ} (s : Fin ℓ → Bool) (N : ℕ) :
    CohenReal.Dense (blockRequirement s N) := by
  intro p
  obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range p.dom
  let m := max n N
  let c (i : ℕ) : Bool :=
    if h : i ∈ p.dom then p.value ⟨i,h⟩ else
      if h : i-m < ℓ then s ⟨i-m,h⟩ else false
  let q : Condition := restrict (Finset.range (m+ℓ)) c
  have hp : ∀ i ∈ p.dom, i < n := fun i hi => Finset.mem_range.mp (hn hi)
  refine ⟨q,⟨m,le_max_right _ _,?_⟩,?_⟩
  · intro j
    have hj : m+j.1 < m+ℓ := Nat.add_lt_add_left j.2 m
    have hf : m+j.1 ∉ p.dom := by
      intro h
      exact (not_lt_of_ge ((le_max_left n N).trans (Nat.le_add_right m j.1))) (hp _ h)
    refine ⟨Finset.mem_range.mpr hj,?_⟩
    simp [q,restrict,c,hf]
  · apply restrict_stronger
    · intro i hi
      exact Finset.mem_range.mpr ((hp i hi).trans_le ((le_max_left n N).trans (Nat.le_add_right m ℓ)))
    · intro i b hb
      obtain ⟨h,he⟩ := hb
      simpa [c,h] using he

/-- Math Workspace anchor: h-3d19eb3d9a3605d5 -/
theorem block_occurrence_example {ℓ : ℕ} (_hℓ : 0 < ℓ) (s : Fin ℓ → Bool)
    (𝒟 : Set (Set Condition)) (hclosure : ∀ N, blockRequirement s N ∈ 𝒟) :
    (∀ N, CohenReal.Dense (blockRequirement s N)) ∧
    (∀ c, Meets 𝒟 c → ∀ N, ∃ m ≥ N, ∀ j : Fin ℓ, c (m+j.1) = s j) := by
  refine ⟨block_requirement_dense s,?_⟩
  intro c hc N
  obtain ⟨p,⟨m,hm,hp⟩,hfrag⟩ :=
    hc (blockRequirement s N) (hclosure N) (block_requirement_dense s N)
  exact ⟨m,hm,fun j => hfrag _ _ (hp j)⟩

/-- Actual finite actualPrefix of a complete sequence, in the initial suborder. -/
def actualPrefix (c : ℕ → Bool) (n : ℕ) : Initial :=
  ⟨restrict (Finset.range n) c,n,rfl⟩

def IsBranch (T : Set Initial) (c : ℕ → Bool) : Prop :=
  ∀ n, actualPrefix c n ∈ T

private theorem initial_fragment_prefix {q : Initial} {c : ℕ → Bool}
    (hq : Fragment q.1 c) : ∃ n, q = actualPrefix c n := by
  obtain ⟨⟨dom,val⟩,hqinit⟩ := q
  obtain ⟨n,hn⟩ := hqinit
  change dom = Finset.range n at hn
  subst dom
  refine ⟨n,?_⟩
  apply Subtype.ext
  change Condition.mk (Finset.range n) val = Condition.mk (Finset.range n) (fun i => c i.1)
  congr
  funext i
  exact (hq i.1 (val i) ⟨i.2,rfl⟩).symm

/-- Finite conditions containing a genuine initial string outside the tree. -/
def outsideTreeRequirement (T : Set Initial) : Set Condition :=
  {p | ∃ q : Initial, q ∉ T ∧ Stronger p q.1}

theorem outside_tree_dense (T : Set Initial)
    (hext : ∀ q : Initial, ∃ r : Initial, r ∉ T ∧ InitialStronger r q) :
    CohenReal.Dense (outsideTreeRequirement T) := by
  intro p
  obtain ⟨q,hqp⟩ := initial_dense p
  obtain ⟨r,hr,hrq⟩ := hext q
  exact ⟨r.1,⟨r,hr,fun _ _ h => h⟩,fun n b h => hrq n b (hqp n b h)⟩

/-- Math Workspace anchor: h-b8444734c231a800 -/
theorem tree_avoidance_example (T : Set Initial)
    (hext : ∀ q : Initial, ∃ r : Initial, r ∉ T ∧ InitialStronger r q)
    (𝒟 : Set (Set Condition)) (hclosure : outsideTreeRequirement T ∈ 𝒟) :
    CohenReal.Dense (outsideTreeRequirement T) ∧
    ∀ c, Meets 𝒟 c → ¬ IsBranch T c := by
  refine ⟨outside_tree_dense T hext,?_⟩
  intro c hc hb
  obtain ⟨p,⟨q,hq,hpq⟩,hfrag⟩ :=
    hc _ hclosure (outside_tree_dense T hext)
  obtain ⟨n,hn⟩ := initial_fragment_prefix (fun i b h => hfrag i b (hpq i b h))
  rw [hn] at hq
  exact hq (hb n)

/-- The actual projections of a product-filter subset. -/
def projectLeft (G : Set (Condition × Condition)) : Set Condition :=
  {p | ∃ q : Condition, (p,q) ∈ G}

def projectRight (G : Set (Condition × Condition)) : Set Condition :=
  {q | ∃ p : Condition, (p,q) ∈ G}

def leftRequirement (D : Set Condition) : Set (Condition × Condition) :=
  {p | p.1 ∈ D}

def rightRequirement (D : Set Condition) : Set (Condition × Condition) :=
  {p | p.2 ∈ D}

theorem product_left_generic (𝒟 : Set (Set Condition))
    (𝒟₂ : Set (Set (Condition × Condition))) (G : Set (Condition × Condition))
    (hclosure : ∀ D ∈ 𝒟, CohenReal.Dense D → leftRequirement D ∈ 𝒟₂)
    (hG : ProductGeneric 𝒟₂ G) : Generic 𝒟 (projectLeft G) := by
  constructor
  · constructor
    · obtain ⟨⟨p,q⟩,hpq⟩ := hG.1.nonempty
      exact ⟨p,q,hpq⟩
    · intro p q hq hqp
      obtain ⟨s,hs⟩ := hq
      exact ⟨s,hG.1.weakClosed hs ⟨hqp,fun _ _ h => h⟩⟩
    · intro p q hp hq
      obtain ⟨r,hr⟩ := hp
      obtain ⟨s,hs⟩ := hq
      obtain ⟨t,ht,htp,htq⟩ := hG.1.directed hr hs
      exact ⟨t.1,⟨t.2,ht⟩,htp.1,htq.1⟩
  · intro D hD hd
    have hl : ProductDense (leftRequirement D) := by
      intro p
      obtain ⟨q,hq,hqp⟩ := hd p.1
      exact ⟨(q,p.2),hq,hqp,fun _ _ h => h⟩
    obtain ⟨p,hp,hpD⟩ := hG.2 _ (hclosure D hD hd) hl
    exact ⟨p.1,⟨p.2,hp⟩,hpD⟩

theorem product_right_generic (𝒟 : Set (Set Condition))
    (𝒟₂ : Set (Set (Condition × Condition))) (G : Set (Condition × Condition))
    (hclosure : ∀ D ∈ 𝒟, CohenReal.Dense D → rightRequirement D ∈ 𝒟₂)
    (hG : ProductGeneric 𝒟₂ G) : Generic 𝒟 (projectRight G) := by
  constructor
  · constructor
    · obtain ⟨⟨p,q⟩,hpq⟩ := hG.1.nonempty
      exact ⟨q,p,hpq⟩
    · intro p q hq hqp
      obtain ⟨s,hs⟩ := hq
      exact ⟨s,hG.1.weakClosed hs ⟨fun _ _ h => h,hqp⟩⟩
    · intro p q hp hq
      obtain ⟨r,hr⟩ := hp
      obtain ⟨s,hs⟩ := hq
      obtain ⟨t,ht,htp,htq⟩ := hG.1.directed hr hs
      exact ⟨t.2,⟨t.1,ht⟩,htp.2,htq.2⟩
  · intro D hD hd
    have hl : ProductDense (rightRequirement D) := by
      intro p
      obtain ⟨q,hq,hqp⟩ := hd p.2
      exact ⟨(p.1,q),hq,(fun _ _ h => h),hqp⟩
    obtain ⟨p,hp,hpD⟩ := hG.2 _ (hclosure D hD hd) hl
    exact ⟨p.2,⟨p.1,hp⟩,hpD⟩

private theorem pair_projection_eq (c : ℕ → Bool) :
    projectLeft (PairFragments c c) = Fragments c ∧
    projectRight (PairFragments c c) = Fragments c := by
  let p : Condition := restrict ∅ c
  have hp : Fragment p c := fun _ _ h => h.choose_spec
  constructor
  · ext a
    constructor
    · rintro ⟨b,ha,_⟩
      exact ha
    · intro ha
      exact ⟨p,ha,hp⟩
  · ext a
    constructor
    · rintro ⟨b,_,ha⟩
      exact ha
    · intro ha
      exact ⟨p,hp,ha⟩

/-- Exercise 21.4, precise external old-family requirements. Actual product
projections are generic and duplicated individual generic sequences are
not joint generic. The already proved differing-coordinate requirement
provides the repeated-pair obstruction.
Math Workspace anchor: h-eb1d80c5d82f6e92 -/
theorem product_projection_example (𝒟 : Set (Set Condition))
    (𝒟₂ : Set (Set (Condition × Condition)))
    (hcoord : ∀ n, Coordinate n ∈ 𝒟)
    (hclosure : ∀ D ∈ 𝒟, CohenReal.Dense D →
      leftRequirement D ∈ 𝒟₂ ∧ rightRequirement D ∈ 𝒟₂)
    (hdifferent : Different ∈ 𝒟₂) :
    (∀ G, ProductGeneric 𝒟₂ G → Generic 𝒟 (projectLeft G) ∧ Generic 𝒟 (projectRight G)) ∧
    (∀ c, Meets 𝒟 c → Generic 𝒟 (projectLeft (PairFragments c c)) ∧
      Generic 𝒟 (projectRight (PairFragments c c)) ∧
      ¬ ProductGeneric 𝒟₂ (PairFragments c c)) := by
  refine ⟨fun G hG => ⟨product_left_generic 𝒟 𝒟₂ G
    (fun D hD hd => (hclosure D hD hd).1) hG,
    product_right_generic 𝒟 𝒟₂ G (fun D hD hd => (hclosure D hD hd).2) hG⟩,?_⟩
  intro c hc
  have hg := (cohen_real_correspondence 𝒟 ∅ hcoord (by simp)).2 c hc
  rw [(pair_projection_eq c).1,(pair_projection_eq c).2]
  exact ⟨hg,hg,cohen_even_odd_product.2.2.2.2 𝒟₂ hdifferent c⟩

private theorem meets_not_old (𝒟 : Set (Set Condition)) (O : Set (ℕ → Bool))
    (hdiag : ∀ x ∈ O, Diagonal x ∈ 𝒟) (c : ℕ → Bool)
    (hc : Meets 𝒟 c) : c ∉ O := by
  intro h
  obtain ⟨p,⟨n,hn⟩,hp⟩ := hc (Diagonal c) (hdiag c h) (diagonal_dense c)
  have he := hp n (!c n) hn
  cases hbit : c n <;> simp [hbit] at he

/-- Exercise 21.5. Old-model closure is represented explicitly by the old
sequence family containing every zero-fill completion and the actual
diagonal requirement of every old sequence. No model existence asserted.
Math Workspace anchor: h-eef68db75e3fbf75 -/
theorem cohen_nonopen_example (𝒟 : Set (Set Condition)) (O : Set (ℕ → Bool))
    (hcount : 𝒟.Countable) (hcoord : ∀ n, Coordinate n ∈ 𝒟)
    (hcomplete : ∀ p, zeroFill p ∈ O)
    (hdiag : ∀ x ∈ O, Diagonal x ∈ 𝒟) :
    _root_.Dense {c | Meets 𝒟 c} ∧ IsGδ {c | Meets 𝒟 c} ∧
    (∀ p : Condition, ∃ c, Fragment p c ∧ Meets 𝒟 c ∧
      Generic 𝒟 (Fragments c) ∧ c ∉ O) ∧
    (∀ p : Condition, ∃ c ∈ O, Fragment p c ∧ ¬ Meets 𝒟 c) ∧
    ¬ IsOpen {c | Meets 𝒟 c} := by
  obtain ⟨hd,hg,hex,hCorr⟩ := cohen_sequences_dense_gdelta 𝒟 hcount
  refine ⟨hd,hg,?_,?_,?_⟩
  · intro p
    obtain ⟨c,hfrag,hc⟩ := hex p
    exact ⟨c,hfrag,hc,(cohen_real_correspondence 𝒟 O hcoord hdiag).2 c hc,
      meets_not_old 𝒟 O hdiag c hc⟩
  · intro p
    exact ⟨zeroFill p,hcomplete p,zeroFill_fragment p,
      fun hc => meets_not_old 𝒟 O hdiag _ hc (hcomplete p)⟩
  · intro hOpen
    obtain ⟨c,_,hc⟩ := hex (restrict ∅ fun _ => false)
    obtain ⟨s,V,hV,hsub⟩ := isOpen_pi_iff.mp hOpen c hc
    let p := restrict s c
    let d := zeroFill p
    have hf : Fragment p d := zeroFill_fragment p
    have hdM : Meets 𝒟 d := hsub (Set.mem_pi.mpr (fun n hn => by
      have he : d n = c n := hf n (c n) ⟨hn,rfl⟩
      exact he.symm ▸ (hV n hn).2))
    exact meets_not_old 𝒟 O hdiag d hdM (hcomplete p)

end MathLibrary.Logic.CohenExamples
