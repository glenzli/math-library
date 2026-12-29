import MathLibrary.AnalyticCombinatorics.UnicyclicFour
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph Equiv
open scoped Classical
noncomputable section

/-- Math Workspace anchor: h-c93c7b9323065877 -/
abbrev CircleIndex (n : ℕ) := Fin (n+3)

/-- A translation of indices gives a rotation; x↦a−x reverses their order
and then chooses the new starting index. Math Workspace anchor: h-c93c7b9323065877 -/
def circleDihedralReindex (n : ℕ) : CircleIndex n⊕CircleIndex n → Equiv.Perm (CircleIndex n)
  | Sum.inl a => {
    toFun := fun i => a+i
    invFun := fun i => i-a
    left_inv := by intro i; change (a+i)-a=i; abel
    right_inv := by intro i; change a+(i-a)=i; abel }
  | Sum.inr a => {
    toFun := fun i => a-i
    invFun := fun i => a-i
    left_inv := by intro i; change a-(a-i)=i; abel
    right_inv := by intro i; change a-(a-i)=i; abel }

/-- The two-step position is not the original position on circles with at
least three distinct indices. Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleIndex_two_step_ne (n : ℕ) (i : CircleIndex n) : i+1+1≠i := by
  intro he
  have htwo : (2:CircleIndex n)=0 := by
    calc
      _ = (i+1+1)-i := by abel
      _ = 0 := by rw [he,sub_self]
  have hv := congrArg Fin.val htwo
  change 2%(n+3)=0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleDihedralReindex_injective (n : ℕ) :
    Function.Injective (circleDihedralReindex n) := by
  intro a b h
  have h0 := congrArg (fun p : Equiv.Perm (CircleIndex n) => p 0) h
  have h1 := congrArg (fun p : Equiv.Perm (CircleIndex n) => p 1) h
  rcases a with a|a <;> rcases b with b|b
  · change a+0=b+0 at h0
    simp only [add_zero] at h0
    exact congrArg Sum.inl h0
  · change a+0=b-0 at h0
    simp only [add_zero,sub_zero] at h0
    subst b
    change a+1=a-1 at h1
    have he : a+1+1=a := by rw [h1]; abel
    exact (circleIndex_two_step_ne n a he).elim
  · change a-0=b+0 at h0
    simp only [sub_zero,add_zero] at h0
    subst b
    change a-1=a+1 at h1
    have he : a+1+1=a := by rw [←h1]; abel
    exact (circleIndex_two_step_ne n a he).elim
  · change a-0=b-0 at h0
    simp only [sub_zero] at h0
    exact congrArg Sum.inr h0

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleDihedralReindex_adj (n : ℕ) (r : CircleIndex n⊕CircleIndex n)
    (i j : CircleIndex n) :
    (cycleGraph (n+3)).Adj (circleDihedralReindex n r i) (circleDihedralReindex n r j) ↔
      (cycleGraph (n+3)).Adj i j := by
  rcases r with a|a
  · change (cycleGraph (n+3)).Adj (a+i) (a+j) ↔ _
    rw [cycleGraph_adj,cycleGraph_adj]
    rw [show a+i-(a+j)=i-j by abel,show a+j-(a+i)=j-i by abel]
  · change (cycleGraph (n+3)).Adj (a-i) (a-j) ↔ _
    rw [cycleGraph_adj,cycleGraph_adj]
    rw [show a-i-(a-j)=j-i by abel,show a-j-(a-i)=i-j by abel,or_comm]

/-- An adjacency-preserving permutation of the circle can advance only to
the next or the preceding cyclic index. Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleAutomorphism_step (n : ℕ) (p : Equiv.Perm (CircleIndex n))
    (h : ∀ i j, (cycleGraph (n+3)).Adj (p i) (p j) ↔ (cycleGraph (n+3)).Adj i j)
    (i : CircleIndex n) : p (i+1)=p i+1 ∨ p (i+1)=p i-1 := by
  have ha : (cycleGraph (n+3)).Adj i (i+1) := cycleGraph_adj.mpr (Or.inr (by abel))
  rcases cycleGraph_adj.mp ((h i (i+1)).mpr ha) with he|he
  · right
    calc
      _ = p i-(p i-p (i+1)) := by abel
      _ = _ := by rw [he]
  · left
    calc
      _ = p i+(p (i+1)-p i) := by abel
      _ = _ := by rw [he]

/-- If a permutation changed direction along the cycle, the second
successor would map back to the first label, contradicting injectivity. Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleAutomorphism_positive_step (n : ℕ) (p : Equiv.Perm (CircleIndex n))
    (h : ∀ i j, (cycleGraph (n+3)).Adj (p i) (p j) ↔ (cycleGraph (n+3)).Adj i j)
    (i : CircleIndex n) (hi : p (i+1)=p i+1) :
    p (i+1+1)=p (i+1)+1 := by
  rcases circleAutomorphism_step n p h (i+1) with hp|hm
  · exact hp
  · have he : p (i+1+1)=p i := by rw [hm,hi]; abel
    exact (circleIndex_two_step_ne n i (p.injective he)).elim

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleAutomorphism_negative_step (n : ℕ) (p : Equiv.Perm (CircleIndex n))
    (h : ∀ i j, (cycleGraph (n+3)).Adj (p i) (p j) ↔ (cycleGraph (n+3)).Adj i j)
    (i : CircleIndex n) (hi : p (i+1)=p i-1) :
    p (i+1+1)=p (i+1)-1 := by
  rcases circleAutomorphism_step n p h (i+1) with hp|hm
  · have he : p (i+1+1)=p i := by rw [hp,hi]; abel
    exact (circleIndex_two_step_ne n i (p.injective he)).elim
  · exact hm

open Fin.NatCast in
/-- Every actual automorphism of the cycle is precisely a rotation or a
reflection, not just an element of a set with the same cardinality. Math Workspace anchor: h-c93c7b9323065877 -/
theorem cycleAutomorphism_is_dihedral (n : ℕ) (p : Equiv.Perm (CircleIndex n))
    (h : ∀ i j, (cycleGraph (n+3)).Adj (p i) (p j) ↔ (cycleGraph (n+3)).Adj i j) :
    ∃ r : CircleIndex n⊕CircleIndex n, p=circleDihedralReindex n r := by
  rcases circleAutomorphism_step n p h 0 with hp|hm
  · have hpos (m : ℕ) : p (m:CircleIndex n)=p 0+(m:CircleIndex n) ∧
        p ((m:CircleIndex n)+1)=p (m:CircleIndex n)+1 := by
      induction m with
      | zero => exact ⟨by simp,hp⟩
      | succ m ih =>
        constructor
        · rw [Nat.cast_succ,ih.2,ih.1,add_assoc]
        · rw [Nat.cast_succ]
          exact circleAutomorphism_positive_step n p h (m:CircleIndex n) ih.2
    refine ⟨Sum.inl (p 0),?_⟩
    apply Equiv.ext
    intro i
    change p i=p 0+i
    have he := (hpos i.val).1
    rw [Fin.natCast_eq_mk i.isLt] at he
    exact he
  · have hneg (m : ℕ) : p (m:CircleIndex n)=p 0-(m:CircleIndex n) ∧
        p ((m:CircleIndex n)+1)=p (m:CircleIndex n)-1 := by
      induction m with
      | zero => exact ⟨by simp,hm⟩
      | succ m ih =>
        constructor
        · rw [Nat.cast_succ,ih.2,ih.1]
          abel
        · rw [Nat.cast_succ]
          exact circleAutomorphism_negative_step n p h (m:CircleIndex n) ih.2
    refine ⟨Sum.inr (p 0),?_⟩
    apply Equiv.ext
    intro i
    change p i=p 0-i
    have he := (hneg i.val).1
    rw [Fin.natCast_eq_mk i.isLt] at he
    exact he

/-- A permutation genuinely relabels the ordinary undirected cycle graph. Math Workspace anchor: h-c93c7b9323065877 -/
def circleOrderGraph (n : ℕ) (p : Equiv.Perm (CircleIndex n)) : SimpleGraph (CircleIndex n) :=
  (cycleGraph (n+3)).map p.toEmbedding

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleOrderGraph_adj (n : ℕ) (p : Equiv.Perm (CircleIndex n)) (a b : CircleIndex n) :
    (circleOrderGraph n p).Adj a b ↔ (cycleGraph (n+3)).Adj (p.symm a) (p.symm b) := by
  simpa [circleOrderGraph] using
    (map_adj_apply (G:=cycleGraph (n+3)) (f:=p.toEmbedding) (a:=p.symm a) (b:=p.symm b))

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleOrderGraph_degree (n : ℕ) (p : Equiv.Perm (CircleIndex n)) (a : CircleIndex n) :
    Nat.card ((circleOrderGraph n p).neighborSet a)=2 := by
  classical
  let E := SimpleGraph.Iso.map p (cycleGraph (n+3))
  have h := Nat.card_congr (E.mapNeighborSet (p.symm a))
  change Nat.card ((cycleGraph (n+3)).neighborSet (p.symm a)) =
    Nat.card ((circleOrderGraph n p).neighborSet (p (p.symm a))) at h
  rw [p.apply_symm_apply] at h
  rw [←h,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,cycleGraph_degree_three_le]

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleGraph_edge_card (n : ℕ) :
    Nat.card (cycleGraph (n+3)).edgeSet=n+3 := by
  classical
  have h := (cycleGraph (n+3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le,sum_const,card_univ,nsmul_eq_mul,
    edgeFinset_card,←Nat.card_eq_fintype_card,Nat.card_fin] at h
  change (n+3)*2=2*Nat.card (cycleGraph (n+3)).edgeSet at h
  omega

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleOrderGraph_cycleEdges_eq (n : ℕ) (p : Equiv.Perm (CircleIndex n)) :
    cycleEdgesGraph (circleOrderGraph n p)=circleOrderGraph n p := by
  have hcyc : (circleOrderGraph n p).IsCycles := by
    intro a _
    exact circleOrderGraph_degree n p a
  ext a b
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    intro hb
    exact (isBridge_iff.mp hb).2 (hcyc.reachable_deleteEdges h)

/-- Math Workspace anchor: h-c93c7b9323065877 -/
def circleOrderUnicyclic (n : ℕ) (p : Equiv.Perm (CircleIndex n)) :
    UnicyclicGraphLength (CircleIndex n) (n+3) := by
  let E := SimpleGraph.Iso.map p (cycleGraph (n+3))
  have he : Nat.card (circleOrderGraph n p).edgeSet=n+3 := by
    change Nat.card ((cycleGraph (n+3)).map p.toEmbedding).edgeSet=n+3
    exact (Nat.card_congr E.mapEdgeSet).symm.trans (circleGraph_edge_card n)
  have hc : (circleOrderGraph n p).Connected := E.connected_iff.mp (cycleGraph_connected (n:=n+2))
  refine ⟨⟨circleOrderGraph n p,hc,he.trans (Nat.card_fin _).symm⟩,?_⟩
  rw [cycleLength,circleOrderGraph_cycleEdges_eq,he]

/-- Equal relabelled graphs are exactly the actual dihedral equivalence
relation on the orders: all rotations and all reversals, and no others. Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleOrderGraph_eq_iff (n : ℕ) (p q : Equiv.Perm (CircleIndex n)) :
    circleOrderGraph n p=circleOrderGraph n q ↔
      ∃ r : CircleIndex n⊕CircleIndex n, q=(circleDihedralReindex n r).trans p := by
  constructor
  · intro he
    let f := q.trans p.symm
    have hf (i j : CircleIndex n) :
        (cycleGraph (n+3)).Adj (f i) (f j) ↔ (cycleGraph (n+3)).Adj i j := by
      change (cycleGraph (n+3)).Adj (p.symm (q i)) (p.symm (q j)) ↔ _
      rw [←circleOrderGraph_adj n p (q i) (q j),he,circleOrderGraph_adj,q.symm_apply_apply,q.symm_apply_apply]
    obtain ⟨r,hr⟩ := cycleAutomorphism_is_dihedral n f hf
    refine ⟨r,?_⟩
    apply Equiv.ext
    intro i
    have h := congrArg (fun e : Equiv.Perm (CircleIndex n) => p (e i)) hr
    simpa [f,Equiv.trans_apply] using h
  · rintro ⟨r,rfl⟩
    ext a b
    rw [circleOrderGraph_adj,circleOrderGraph_adj]
    let e := circleDihedralReindex n r
    have he := circleDihedralReindex_adj n r (e.symm (p.symm a)) (e.symm (p.symm b))
    simpa [e,Equiv.trans_apply] using he

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleOrderUnicyclic_eq_iff (n : ℕ) (p q : Equiv.Perm (CircleIndex n)) :
    circleOrderUnicyclic n p=circleOrderUnicyclic n q ↔
      ∃ r : CircleIndex n⊕CircleIndex n, q=(circleDihedralReindex n r).trans p := by
  rw [←circleOrderGraph_eq_iff]
  constructor
  · exact congrArg (fun G : UnicyclicGraphLength (CircleIndex n) (n+3) => G.val.val)
  · intro h
    exact Subtype.ext (Subtype.ext h)

/-- Quotient of actual permutations; the preceding theorem identifies
the kernel relation exactly with rotation/reflection, in both directions. Math Workspace anchor: h-c93c7b9323065877 -/
def circleOrderRelation (n : ℕ) : Setoid (Equiv.Perm (CircleIndex n)) :=
  Setoid.ker (circleOrderUnicyclic n)

/-- Math Workspace anchor: h-c93c7b9323065877 -/
def CircleOrderClasses (n : ℕ) := Quotient (circleOrderRelation n)

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleOrderClass_eq_iff (n : ℕ) (p q : Equiv.Perm (CircleIndex n)) :
    ((Quotient.mk (circleOrderRelation n) p : CircleOrderClasses n)=
       Quotient.mk (circleOrderRelation n) q) ↔
      ∃ r : CircleIndex n⊕CircleIndex n, q=(circleDihedralReindex n r).trans p := by
  constructor
  · intro h
    exact (circleOrderUnicyclic_eq_iff n p q).mp (Quotient.exact h)
  · intro h
    exact Quotient.sound ((circleOrderUnicyclic_eq_iff n p q).mpr h)

/-- Exactly two choices of direction for each of the actual n+3 starting
positions, as a bijection onto the entire equivalence-class fiber. Math Workspace anchor: h-c93c7b9323065877 -/
def circleOrderFiberEquiv (n : ℕ) (p : Equiv.Perm (CircleIndex n)) :
    (CircleIndex n⊕CircleIndex n) ≃
      {q : Equiv.Perm (CircleIndex n) //
        (Quotient.mk (circleOrderRelation n) q : CircleOrderClasses n)=
          Quotient.mk (circleOrderRelation n) p} :=
  Equiv.ofBijective (fun r => ⟨(circleDihedralReindex n r).trans p,
    ((circleOrderClass_eq_iff n p _).mpr ⟨r,rfl⟩).symm⟩) (by
      constructor
      · intro a b h
        apply circleDihedralReindex_injective n
        apply Equiv.ext
        intro i
        have he := congrArg (fun q => q.val i) h
        exact p.injective he
      · intro q
        obtain ⟨r,hr⟩ := (circleOrderClass_eq_iff n p q.val).mp q.property.symm
        exact ⟨r,Subtype.ext hr.symm⟩)

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleOrderFiber_card (n : ℕ) (c : CircleOrderClasses n) :
    Nat.card {q : Equiv.Perm (CircleIndex n) // Quotient.mk (circleOrderRelation n) q=c}=
      2*(n+3) := by
  induction c using Quotient.inductionOn with
  | _ p =>
    rw [←Nat.card_congr (circleOrderFiberEquiv n p),Nat.card_sum,Nat.card_fin]
    omega

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleOrderClasses_count (n : ℕ) :
    2*(n+3)*Nat.card (CircleOrderClasses n)=(n+3).factorial := by
  classical
  letI : Fintype (CircleOrderClasses n) := by unfold CircleOrderClasses; infer_instance
  have he : Nat.card (Equiv.Perm (CircleIndex n))=
      Nat.card (Σ c : CircleOrderClasses n,
        {q : Equiv.Perm (CircleIndex n) // Quotient.mk (circleOrderRelation n) q=c}) :=
    (Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (circleOrderRelation n)))).symm
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin,
    Nat.card_eq_fintype_card,Fintype.card_sigma] at he
  simp only [←Nat.card_eq_fintype_card,circleOrderFiber_card,sum_const,card_univ,nsmul_eq_mul] at he
  simpa only [mul_comm] using he.symm

/-- Actual quotient-to-graph map, not merely a numerical equality. Math Workspace anchor: h-c93c7b9323065877 -/
def circleOrderClassGraph (n : ℕ) :
    CircleOrderClasses n→UnicyclicGraphLength (CircleIndex n) (n+3) :=
  Setoid.kerLift (circleOrderUnicyclic n)

/-- Math Workspace anchor: h-c93c7b9323065877 -/
def circleOrderClasses_equiv_graphs (n : ℕ) :
    CircleOrderClasses n ≃ UnicyclicGraphLength (CircleIndex n) (n+3) := by
  classical
  letI : Fintype (CircleOrderClasses n) := by unfold CircleOrderClasses; infer_instance
  letI : Fintype (UnicyclicGraph (CircleIndex n)) := unicyclicGraphFintype _
  letI : Fintype (UnicyclicGraphLength (CircleIndex n) (n+3)) := unicyclicLengthFintype _ _
  apply Equiv.ofBijective (circleOrderClassGraph n)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨Setoid.kerLift_injective _,?_⟩
  have he := circleOrderClasses_count n
  have hf := unicyclicFull_count_direct (n+3) (by omega)
  change 2*(n+3)*Nat.card (UnicyclicGraphLength (CircleIndex n) (n+3))=_ at hf
  have he' := Nat.eq_of_mul_eq_mul_left (by omega : 0<2*(n+3)) (he.trans hf.symm)
  simpa only [Nat.card_eq_fintype_card] using he'

/-- The two exact formulas in the original exercise. Math Workspace anchor: h-c93c7b9323065877 -/
theorem unicyclicFull_factorial_formula (n : ℕ) (hn : 3≤n) :
    (unicyclicCount n n:ℚ)=(n.factorial:ℚ)/(2*(n:ℚ)) ∧
      (unicyclicCount n n:ℚ)=((n-1).factorial:ℚ)/2 := by
  have h := unicyclicCount_formula n n hn le_rfl
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one] at h
  refine ⟨h,?_⟩
  rw [h,show n.factorial=n*(n-1).factorial by
    simpa only [show n-1+1=n by omega] using Nat.factorial_succ (n-1),
    Nat.cast_mul]
  have hq : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  field_simp

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem unicyclic_weight_three (n : ℕ) :
    unicyclicWeight n 3=(1-1/(n:ℚ))*(1-2/(n:ℚ)) := by
  simp [unicyclicWeight,Finset.prod_range_succ]

/-- Math Workspace anchor: h-c93c7b9323065877 -/
theorem circleOrderClasses_factorial_count (n : ℕ) :
    (Nat.card (CircleOrderClasses n):ℚ)=((n+2).factorial:ℚ)/2 := by
  rw [Nat.card_congr (circleOrderClasses_equiv_graphs n)]
  exact (unicyclicFull_factorial_formula (n+3) (by omega)).2

end
end MathLibrary.AnalyticCombinatorics
