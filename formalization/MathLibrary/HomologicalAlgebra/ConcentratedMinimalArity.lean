import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! # Concentration in degree −1

Actual multilinear Taylor maps of degree 1 resp. degree 0 over a field.
For the degree-concentrated case the signed square projection in every
arity reduces to associativity, and coordinate intertwiners are ordinary
multiplication-preserving linear maps. No unitality is imposed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace MathLibrary.HomologicalAlgebra.ConcentratedMinimalArity
open scoped BigOperators
noncomputable section
universe u v w
variable (k : Type u) [Field k]
variable (W : Type v) [AddCommGroup W] [Module k W]
variable (U : Type w) [AddCommGroup U] [Module k U]

abbrev Arity (n : ℕ) := MultilinearMap k (fun _ : Fin n => W) U

/-- Genuine homogeneous subspaces of the vector space concentrated in
degree −1: the entire space in that degree, zero in all other degrees. -/
def concentrated (d : ℤ) : Submodule k U := if d = -1 then ⊤ else ⊥

def HasDegree (n : ℕ) (d : ℤ) (f : Arity k W U n) : Prop :=
  ∀ a, f a ∈ concentrated k U (d - n)

theorem degree_outside_zero (n : ℕ) (d : ℤ) (f : Arity k W U n)
    (hf : HasDegree k W U n d f) (h : d-(n:ℤ) ≠ -1) : f = 0 := by
  apply MultilinearMap.ext
  intro a
  have ha := hf a
  change f a ∈ (if d-(n:ℤ) = -1 then (⊤ : Submodule k U) else ⊥) at ha
  rw [if_neg h,Submodule.mem_bot] at ha
  exact ha

theorem degree_one_arity (n : ℕ) (f : Arity k W U n)
    (hf : HasDegree k W U n 1 f) (hn : n ≠ 2) : f=0 :=
  degree_outside_zero k W U n 1 f hf (by omega)

theorem degree_zero_arity (n : ℕ) (f : Arity k W U n)
    (hf : HasDegree k W U n 0 f) (hn : n ≠ 1) : f=0 :=
  degree_outside_zero k W U n 0 f hf (by omega)

theorem binary_degree_one (f : Arity k W U 2) : HasDegree k W U 2 1 f := by
  intro a
  simp [concentrated]

theorem unary_degree_zero (f : Arity k W U 1) : HasDegree k W U 1 0 f := by
  intro a
  simp [concentrated]

abbrev Taylor1 := ∀ n : ℕ, Arity k W W n
abbrev Taylor0 := ∀ n : ℕ, Arity k W U n

theorem only_binary (b : Taylor1 k W) (hb : ∀ n, HasDegree k W W n 1 (b n))
    (n : ℕ) (hn : n ≠ 2) : b n = 0 := degree_one_arity k W W n (b n) (hb n) hn

theorem only_linear (F : Taylor0 k W U) (hF : ∀ n, HasDegree k W U n 0 (F n))
    (n : ℕ) (hn : n ≠ 1) : F n = 0 := degree_zero_arity k W U n (F n) (hF n) hn

/-- The actual unary and binary multilinear maps identify with linear
and bilinear maps, using the standard currying equivalences. -/
def unaryOf : Arity k W U 1 ≃ₗ[k] (W →ₗ[k] U) :=
  (MultilinearMap.ofSubsingletonₗ k k W U (0 : Fin 1)).symm

theorem unaryOf_apply (f : Arity k W U 1) (a : W) :
    unaryOf k W U f a = f ![a] := by
  change f (fun _ : Fin 1 => a) = f ![a]
  congr 1
  funext i
  fin_cases i
  rfl

def mulOf (b : Arity k W W 2) : W →ₗ[k] W →ₗ[k] W :=
  (unaryOf k W W).toLinearMap.comp b.curryLeft

def binaryOf (m : W →ₗ[k] W →ₗ[k] W) : Arity k W W 2 :=
  ((unaryOf k W W).symm.toLinearMap.comp m).uncurryLeft

theorem mulOf_apply (b : Arity k W W 2) (a c : W) :
    mulOf k W b a c = b ![a,c] := by
  change b (Fin.cons a (fun _ : Fin 1 => c)) = b ![a,c]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem binaryOf_apply (m : W →ₗ[k] W →ₗ[k] W) (a : Fin 2 → W) :
    binaryOf k W m a = m (a 0) (a 1) := rfl

theorem mulOf_binaryOf (m : W →ₗ[k] W →ₗ[k] W) :
    mulOf k W (binaryOf k W m) = m := by
  ext a c
  rfl

theorem binaryOf_mulOf (b : Arity k W W 2) :
    binaryOf k W (mulOf k W b) = b := by
  ext a
  rw [binaryOf_apply,mulOf_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The two possible nested binary insertions on a triple. The sign
when crossing the first input is (−1)¹ because its degree is −1. -/
def projectedSquare3 (b : Arity k W W 2) (a c d : W) : W :=
  b ![b ![a,c],d] - b ![a,b ![c,d]]

/-- The exact signed square projection is the usual associator of
the actual bilinear multiplication. -/
theorem square3_assoc_iff (b : Arity k W W 2) :
    (∀ a c d, projectedSquare3 k W b a c d = 0) ↔
    (∀ a c d, mulOf k W b (mulOf k W b a c) d =
      mulOf k W b a (mulOf k W b c d)) := by
  simp only [projectedSquare3,mulOf_apply,sub_eq_zero]

/-- An actual insertion of one Taylor component in another: the
tuple coordinates are the literal contiguous input block and outside
entries of the original word. The sign depends on the number of
crossed degree −1 inputs. Only words of the indicated length are relevant. -/
def insertTerm (b : Taylor1 k W) (p q : ℕ) (i : Fin p) (l : List W) : W :=
  (-1:k)^i.val • b p (fun j =>
    if j.val < i.val then (l[j.val]?).getD 0 else
    if j = i then b q (fun t => (l[i.val+t.val]?).getD 0)
    else (l[j.val+q-1]?).getD 0)

theorem insertTerm_zero_left (b : Taylor1 k W) (p q : ℕ) (i : Fin p) (l : List W)
    (h : b p = 0) : insertTerm k W b p q i l = 0 := by
  simp [insertTerm,h]

theorem insertTerm_zero_right (b : Taylor1 k W) (p q : ℕ) (i : Fin p) (l : List W)
    (h : b q = 0) : insertTerm k W b p q i l = 0 := by
  unfold insertTerm
  rw [MultilinearMap.map_coord_zero (b p) i (by simp [h]),smul_zero]

/-- The complete length-one projection of the signed square, aggregating
all possible pairs of non-unary Taylor arities across the given word. -/
def squareProjection (b : Taylor1 k W) (l : List W) : W :=
  ∑ p ∈ Finset.range (l.length+1), ∑ q ∈ Finset.range (l.length+1),
    if 2≤p ∧ 2≤q ∧ p+q=l.length+1 then ∑ i : Fin p, insertTerm k W b p q i l else 0

/-- Every possible projected-square term except the two binary
insertions vanishes by the exact arity constraints. -/
theorem square_projection_reduce (b : Taylor1 k W)
    (hb : ∀ n, HasDegree k W W n 1 (b n)) (l : List W) :
    squareProjection k W b l = if l.length=3 then ∑ i : Fin 2, insertTerm k W b 2 2 i l else 0 := by
  classical
  unfold squareProjection
  by_cases hl : l.length=3
  · rw [if_pos hl]
    rw [Finset.sum_eq_single 2]
    · rw [Finset.sum_eq_single 2]
      · simp [hl]
      · intro q _ hq
        rw [if_neg (show ¬(2≤2 ∧ 2≤q ∧ 2+q=l.length+1) by omega)]
      · simp [hl]
    · intro p _ hp
      apply Finset.sum_eq_zero
      intro q _
      split
      · apply Finset.sum_eq_zero
        intro i _
        exact insertTerm_zero_left k W b p q i l (only_binary k W b hb p hp)
      · rfl
    · simp [hl]
  · rw [if_neg hl]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro q _
    split
    · rename_i hcond
      obtain ⟨_,_,hs⟩ := hcond
      by_cases hp : p=2
      · have hq : q ≠ 2 := by omega
        apply Finset.sum_eq_zero
        intro i _
        exact insertTerm_zero_right k W b p q i l (only_binary k W b hb q hq)
      · apply Finset.sum_eq_zero
        intro i _
        exact insertTerm_zero_left k W b p q i l (only_binary k W b hb p hp)
    · rfl

/-- At the sole possible arity, the two signed insertions are precisely
the associator computed on the actual triple. -/
theorem insertion_triple (b : Taylor1 k W) (a c d : W) :
    (∑ i : Fin 2, insertTerm k W b 2 2 i [a,c,d]) =
      projectedSquare3 k W (b 2) a c d := by
  rw [Fin.sum_univ_two]
  have h0 : insertTerm k W b 2 2 0 [a,c,d] = b 2 ![b 2 ![a,c],d] := by
    unfold insertTerm
    simp only [Fin.val_zero,pow_zero,one_smul]
    congr 1
    funext j
    fin_cases j <;> simp <;> congr 1 <;> funext t <;> fin_cases t <;> rfl
  have h1 : insertTerm k W b 2 2 1 [a,c,d] = -(b 2 ![a,b 2 ![c,d]]) := by
    unfold insertTerm
    simp only [Fin.val_one,pow_one,neg_one_smul]
    congr 2
    funext j
    fin_cases j <;> simp <;> congr 1 <;> funext t <;> fin_cases t <;> rfl
  rw [h0,h1,projectedSquare3,sub_eq_add_neg]

theorem all_square_projections_iff_assoc (b : Taylor1 k W)
    (hb : ∀ n, HasDegree k W W n 1 (b n)) :
    (∀ l, squareProjection k W b l = 0) ↔
    (∀ a c d, mulOf k W (b 2) (mulOf k W (b 2) a c) d =
      mulOf k W (b 2) a (mulOf k W (b 2) c d)) := by
  rw [← square3_assoc_iff]
  constructor
  · intro h a c d
    have ht := h [a,c,d]
    rw [square_projection_reduce k W b hb] at ht
    change (if (3:ℕ)=3 then ∑ i : Fin 2, insertTerm k W b 2 2 i [a,c,d] else 0) = 0 at ht
    rw [if_pos rfl,insertion_triple] at ht
    exact ht
  · intro h l
    rw [square_projection_reduce k W b hb]
    split
    · rename_i hlen
      rcases l with _ | ⟨a,l⟩
      · simp at hlen
      rcases l with _ | ⟨c,l⟩
      · simp at hlen
      rcases l with _ | ⟨d,l⟩
      · simp at hlen
      have hn : l = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons] at hlen
        omega)
      subst l
      rw [insertion_triple]
      exact h a c d
    · rfl

/-- The only coordinate relation which can survive is the arity-two
projection of FB=B'F. Its actual multilinear form is precisely
multiplicativity of the surviving unary linear map. -/
theorem binary_coordinate_iff (b : Arity k W W 2) (b' : Arity k U U 2)
    (f : Arity k W U 1) :
    (∀ a c : W, f ![b ![a,c]] = b' ![f ![a],f ![c]]) ↔
    (∀ a c : W, unaryOf k W U f (mulOf k W b a c) =
      mulOf k U b' (unaryOf k W U f a) (unaryOf k W U f c)) := by
  simp only [unaryOf_apply,mulOf_apply]

/-- Reconstruct the entire Taylor family from an actual bilinear map:
all other components vanish, as required by degree. -/
def binaryFamily (m : W →ₗ[k] W →ₗ[k] W) : Taylor1 k W :=
  fun n => if h : n = 2 then h.symm ▸ binaryOf k W m else 0

theorem binaryFamily_two (m : W →ₗ[k] W →ₗ[k] W) :
    binaryFamily k W m 2 = binaryOf k W m := by simp [binaryFamily]

theorem binaryFamily_degree (m : W →ₗ[k] W →ₗ[k] W) (n : ℕ) :
    HasDegree k W W n 1 (binaryFamily k W m n) := by
  by_cases h : n = 2
  · subst n
    exact binary_degree_one k W W _
  · rw [binaryFamily,dif_neg h]
    intro a
    exact Submodule.zero_mem _

theorem binaryFamily_reconstruct (b : Taylor1 k W)
    (hb : ∀ n, HasDegree k W W n 1 (b n)) :
    binaryFamily k W (mulOf k W (b 2)) = b := by
  funext n
  by_cases h : n = 2
  · subst n
    rw [binaryFamily_two,binaryOf_mulOf]
  · rw [binaryFamily,dif_neg h,only_binary k W b hb n h]

theorem associative_family (m : W →ₗ[k] W →ₗ[k] W)
    (hm : ∀ a c d, m (m a c) d = m a (m c d)) :
    ∀ l, squareProjection k W (binaryFamily k W m) l = 0 := by
  apply (all_square_projections_iff_assoc k W (binaryFamily k W m)
    (binaryFamily_degree k W m)).2
  rw [binaryFamily_two,mulOf_binaryOf]
  exact hm

/-- Reconstruct degree-zero Taylor coordinates from the sole surviving
actual linear map. -/
def linearFamily (f : W →ₗ[k] U) : Taylor0 k W U :=
  fun n => if h : n = 1 then h.symm ▸ (unaryOf k W U).symm f else 0

theorem linearFamily_one (f : W →ₗ[k] U) :
    linearFamily k W U f 1 = (unaryOf k W U).symm f := by simp [linearFamily]

theorem linearFamily_degree (f : W →ₗ[k] U) (n : ℕ) :
    HasDegree k W U n 0 (linearFamily k W U f n) := by
  by_cases h : n = 1
  · subst n
    exact unary_degree_zero k W U _
  · rw [linearFamily,dif_neg h]
    intro a
    exact Submodule.zero_mem _

theorem linearFamily_reconstruct (F : Taylor0 k W U)
    (hF : ∀ n, HasDegree k W U n 0 (F n)) :
    linearFamily k W U (unaryOf k W U (F 1)) = F := by
  funext n
  by_cases h : n = 1
  · subst n
    rw [linearFamily_one,LinearEquiv.symm_apply_apply]
  · rw [linearFamily,dif_neg h,only_linear k W U F hF n h]

/-- Once all nonlinear coordinate components have vanished, the
projection of FB on a word is F₁ after the sole Taylor output;
the projection of B'F applies the component of arity n after F₁
on each of the n inputs. These are the actual reduced formulas. -/
def leftCoordinateProjection (b : Taylor1 k W) (F : Taylor0 k W U)
    (n : ℕ) (a : Fin n → W) : U :=
  unaryOf k W U (F 1) (b n a)

def rightCoordinateProjection (b' : Taylor1 k U) (F : Taylor0 k W U)
    (n : ℕ) (a : Fin n → W) : U :=
  b' n (fun i => unaryOf k W U (F 1) (a i))

/-- All arities of the reduced intertwining equation, not just the
binary instance, are equivalent to preserving the multiplication. -/
theorem all_coordinate_projections_iff (b : Taylor1 k W) (b' : Taylor1 k U)
    (F : Taylor0 k W U) (hb : ∀ n, HasDegree k W W n 1 (b n))
    (hb' : ∀ n, HasDegree k U U n 1 (b' n)) :
    (∀ n a, leftCoordinateProjection k W U b F n a =
      rightCoordinateProjection k W U b' F n a) ↔
    (∀ a c : W, unaryOf k W U (F 1) (mulOf k W (b 2) a c) =
      mulOf k U (b' 2) (unaryOf k W U (F 1) a) (unaryOf k W U (F 1) c)) := by
  constructor
  · intro h a c
    have he := h 2 ![a,c]
    change unaryOf k W U (F 1) (b 2 ![a,c]) =
      b' 2 (fun i => unaryOf k W U (F 1) (![(a : W),c] i)) at he
    rw [mulOf_apply,mulOf_apply]
    convert he using 2
    funext i
    fin_cases i <;> rfl
  · intro h n a
    by_cases hn : n = 2
    · subst n
      have htuple : a = ![a 0,a 1] := by
        funext i
        fin_cases i <;> rfl
      have he := h (a 0) (a 1)
      rw [mulOf_apply,mulOf_apply] at he
      rw [leftCoordinateProjection,rightCoordinateProjection]
      conv_lhs => rw [htuple]
      convert he using 2
      funext i
      fin_cases i <;> rfl
    · rw [leftCoordinateProjection,rightCoordinateProjection,
        only_binary k W b hb n hn,only_binary k U b' hb' n hn]
      simp

/-- A genuinely invertible linear coordinate change preserving the
bilinear products has multiplicative inverse; no unit is required. -/
theorem inverse_linear_multiplicative (m : W →ₗ[k] W →ₗ[k] W)
    (m' : U →ₗ[k] U →ₗ[k] U) (f : W ≃ₗ[k] U)
    (hf : ∀ a c, f (m a c) = m' (f a) (f c)) (a c : U) :
    f.symm (m' a c) = m (f.symm a) (f.symm c) := by
  apply f.injective
  rw [f.apply_symm_apply,hf,f.apply_symm_apply,f.apply_symm_apply]

end
end MathLibrary.HomologicalAlgebra.ConcentratedMinimalArity
