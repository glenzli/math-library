import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Tactic

/-! # The leading arity of a conjugated minimal structure in genuine tensor words -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped DirectSum TensorProduct BigOperators
namespace MathLibrary.HomologicalAlgebra.LeadingArityInvariance
noncomputable section
universe u v w
variable (k : Type u) [Field k]
variable {W : Type v} {V : Type w}
variable [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]

abbrev Pos := {n : ℕ // 0<n}
abbrev one : Pos := ⟨1,by decide⟩
abbrev Pow (W : Type v) [AddCommGroup W] [Module k W] (n : ℕ) :=
  PiTensorProduct k (fun _ : Fin n => W)
abbrev TC (W : Type v) [AddCommGroup W] [Module k W] :=
  ⨁ n : Pos, Pow k W n.val
abbrev Ops (W : Type v) (V : Type w) [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V] :=
  (n : ℕ) → MultilinearMap k (fun _ : Fin n => W) V

def incl (n : Pos) : Pow k W n.val →ₗ[k] TC k W :=
  DirectSum.lof k Pos (fun n => Pow k W n.val) n

def word (n : Pos) (x : Fin n.val → W) : TC k W :=
  incl k n (PiTensorProduct.tprod k x)

def oneIso : Pow k W 1 ≃ₗ[k] W :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

def wordOne (x : W) : TC k W := word k one (fun _ => x)

def projectOne : TC k W →ₗ[k] W :=
  (oneIso k).toLinearMap.comp (DirectSum.component k Pos (fun n => Pow k W n.val) one)

theorem project_wordOne (x : W) : projectOne k (wordOne k x)=x := by
  simp [projectOne,wordOne,word,incl,oneIso]
  exact PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) _

theorem wordOne_inj : Function.Injective (wordOne k : W → TC k W) := by
  intro x y h
  simpa [project_wordOne] using congrArg (projectOne k) h

theorem project_word_long (n : Pos) (h : n.val≠1) (x : Fin n.val → W) :
    projectOne k (word k n x)=0 := by
  have h' : n≠one := fun e => h (congrArg Subtype.val e)
  unfold projectOne word incl
  rw [LinearMap.comp_apply,DirectSum.component.of, dif_neg h',map_zero]

/-- Actual length-one component, identified canonically with the generating module. -/
def first (f : Ops k W V) : W →ₗ[k] V :=
  (PiTensorProduct.lift (f 1)).comp (oneIso k).symm.toLinearMap

@[simp] theorem first_apply (f : Ops k W V) (x : W) :
    first k f x=f 1 (fun _ => x) := by
  simp [first,oneIso,PiTensorProduct.subsingletonEquiv_symm_apply']

def cPos (n : Pos) (c : Composition n.val) : Pos :=
  ⟨c.length,c.length_pos_of_pos n.property⟩

/-- Actual tensor product of maps on the consecutive blocks of a composition. -/
def blockMap {n : Pos} (c : Composition n.val)
    (f : (i : Fin c.length) → MultilinearMap k (fun _ : Fin (c.blocksFun i) => W) V) :
    Pow k W n.val →ₗ[k] Pow k V c.length :=
  PiTensorProduct.lift (((PiTensorProduct.tprod k).compMultilinearMap f).domDomCongr c.blocksFinEquiv)

theorem blockMap_tprod {n : Pos} (c : Composition n.val)
    (f : (i : Fin c.length) → MultilinearMap k (fun _ : Fin (c.blocksFun i) => W) V)
    (x : Fin n.val → W) :
    blockMap k c f (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (fun i => f i (fun j => x (c.embedding i j))) := by
  rw [blockMap,PiTensorProduct.lift.tprod]
  rfl

def term {n : Pos} (c : Composition n.val)
    (f : (i : Fin c.length) → MultilinearMap k (fun _ : Fin (c.blocksFun i) => W) V) :
    Pow k W n.val →ₗ[k] TC k V :=
  (incl k (cPos n c)).comp (blockMap k c f)

theorem term_tprod {n : Pos} (c : Composition n.val)
    (f : (i : Fin c.length) → MultilinearMap k (fun _ : Fin (c.blocksFun i) => W) V)
    (x : Fin n.val → W) :
    term k c f (PiTensorProduct.tprod k x) =
      word k (cPos n c) (fun i => f i (fun j => x (c.embedding i j))) := by
  unfold term word
  rw [LinearMap.comp_apply]
  exact congrArg (incl k (cPos n c)) (blockMap_tprod k c f x)

theorem word_zero_factor (n : Pos) (v : Fin n.val → W) (i : Fin n.val) (h : v i=0) :
    word k n v=0 := by
  rw [word,MultilinearMap.map_coord_zero _ i h,map_zero]

/-- The actual ordered-composition extension of all coordinate maps. -/
def F (f : Ops k W V) : TC k W →ₗ[k] TC k V :=
  DirectSum.toModule k Pos (TC k V) (fun n =>
    ∑ c : Composition n.val, term k c (fun i => f (c.blocksFun i)))

theorem F_word (f : Ops k W V) (n : Pos) (x : Fin n.val → W) :
    F k f (word k n x) =
      ∑ c : Composition n.val, word k (cPos n c)
        (fun i => f (c.blocksFun i) (fun j => x (c.embedding i j))) := by
  simp [F,word,incl,DirectSum.toModule_lof,LinearMap.sum_apply,term_tprod]

/-- The length-preserving composition is exactly the all-singleton composition. -/
theorem other_shorter {n : Pos} (c : Composition n.val)
    (h : c≠Composition.ones n.val) : c.length<n.val :=
  lt_of_le_of_ne c.length_le (fun e => h (Composition.eq_ones_iff_length.mpr e))

theorem word_congr {n m : Pos} (e : n=m) (x : Fin n.val → W) (y : Fin m.val → W)
    (h : ∀ i, x i=y (Fin.cast (congrArg Subtype.val e) i)) : word k n x=word k m y := by
  subst m
  have h' : x=y := by funext i; exact h i
  rw [h']

theorem unary_eq (f : Ops k W V) {m : ℕ} (hm : m=1) (x : Fin m → W) (y : W)
    (h : ∀ i, x i=y) : f m x=first k f y := by
  subst m
  rw [first_apply]
  congr 1
  funext i
  exact h i

theorem ones_term (f : Ops k W V) (n : Pos) (x : Fin n.val → W) :
    word k (cPos n (Composition.ones n.val))
        (fun i => f ((Composition.ones n.val).blocksFun i)
          (fun j => x ((Composition.ones n.val).embedding i j))) =
      word k n (fun i => first k f (x i)) := by
  have e : cPos n (Composition.ones n.val)=n := by
    apply Subtype.ext; exact Composition.ones_length _
  apply word_congr k e
  intro i
  apply unary_eq k f (Composition.ones_blocksFun _ _)
  intro j
  congr 1
  apply Fin.ext
  have hj : j.val=0 := Nat.lt_one_iff.mp (by simpa using j.isLt)
  have hi : i.val≤n.val := by simpa [cPos] using i.isLt.le
  simp [Composition.coe_embedding,Composition.ones_sizeUpTo,hj,min_eq_left hi]

/-- F acts on a genuine word of length one as its linear term. -/
theorem F_wordOne (f : Ops k W V) (x : W) :
    F k f (wordOne k x)=wordOne k (first k f x) := by
  rw [wordOne,F_word,Finset.sum_eq_single (Composition.ones 1)]
  · simpa [wordOne] using ones_term k f one (fun _ => x)
  · intro c hc hne
    have h := other_shorter (n := one) c hne
    have hp : 0<c.length := (cPos one c).property
    change c.length<1 at h
    omega
  · simp


/-- A singleton block can be acted upon by the identity or by the grading parity map;
a nonsingleton unmarked block contributes no insertion term. -/
def pad (m : ℕ) (l : W →ₗ[k] W) : MultilinearMap k (fun _ : Fin m => W) W :=
  if hm : m=1 then by
    subst m
    exact MultilinearMap.ofSubsingleton k W W (0 : Fin 1) l
  else 0

theorem pad_long (m : ℕ) (h : m≠1) (l : W →ₗ[k] W) : pad k m l=0 := by
  simp [pad,h]

@[simp] theorem pad_one (l : W →ₗ[k] W) (v : Fin 1 → W) :
    pad k 1 l v=l (v 0) := by simp [pad]

/-- Exactly one marked block is the operation. Every earlier singleton receives the
parity operator τ, giving the Koszul sign when the vectors are homogeneous. -/
def insertOps {n : Pos} (τ : W →ₗ[k] W) (b : Ops k W W)
    (c : Composition n.val) (i j : Fin c.length) :
    MultilinearMap k (fun _ : Fin (c.blocksFun j) => W) W :=
  if j=i then b (c.blocksFun j)
  else pad k (c.blocksFun j) (if j < i then τ else LinearMap.id)

@[simp] theorem insertOps_marked {n : Pos} (τ : W →ₗ[k] W) (b : Ops k W W)
    (c : Composition n.val) (i : Fin c.length) :
    insertOps k τ b c i i=b (c.blocksFun i) := by simp [insertOps]

/-- With any homogeneous parity operator, these are literally the source's
signed singleton inputs. This result does not need a particular grading implementation. -/
theorem pad_single (m : ℕ) (hm : m=1) (l : W →ₗ[k] W) (x : Fin m → W) (j : Fin m) :
    pad k m l x=l (x j) := by
  subst m
  have h : j=0 := Subsingleton.elim _ _
  rw [h,pad_one]

theorem unmarked_long_zero {n : Pos} (τ : W →ₗ[k] W) (b : Ops k W W)
    (c : Composition n.val) (i j : Fin c.length) (h : j≠i)
    (hm : c.blocksFun j≠1) :
    insertOps k τ b c i j=0 := by
  simp [insertOps,h,pad_long,hm]

theorem unmarked_singleton {n : Pos} (τ : W →ₗ[k] W) (b : Ops k W W)
    (c : Composition n.val) (i j : Fin c.length) (h : j≠i)
    (hm : c.blocksFun j=1) (x : Fin (c.blocksFun j) → W) (a : Fin (c.blocksFun j)) :
    insertOps k τ b c i j x = if j < i then τ (x a) else x a := by
  rw [insertOps,if_neg h,pad_single k _ hm _ _ a]
  split_ifs <;> rfl

/-- A non-singleton unmarked block contributes the genuinely zero tensor, not
an extra term in the coderivation expansion. -/
theorem insertion_unmarked_long_vanishes {n : Pos} (τ : W →ₗ[k] W) (b : Ops k W W)
    (c : Composition n.val) (i j : Fin c.length) (h : j≠i)
    (hm : c.blocksFun j≠1) (x : Fin n.val → W) :
    word k (cPos n c)
      (fun a => insertOps k τ b c i a (fun z => x (c.embedding a z)))=0 := by
  apply word_zero_factor k _ _ j
  rw [unmarked_long_zero k τ b c i j h hm]
  rfl

/-- The actual signed insertion extension: all ordered partitions and one marked
block. Unmarked nonsingletons vanish by definition of pad, leaving exactly all insertion locations. -/
def B (τ : W →ₗ[k] W) (b : Ops k W W) : TC k W →ₗ[k] TC k W :=
  DirectSum.toModule k Pos (TC k W) (fun n =>
    ∑ c : Composition n.val, ∑ i : Fin c.length, term k c (insertOps k τ b c i))

theorem B_word (τ : W →ₗ[k] W) (b : Ops k W W) (n : Pos) (x : Fin n.val → W) :
    B k τ b (word k n x) =
      ∑ c : Composition n.val, ∑ i : Fin c.length,
        word k (cPos n c)
          (fun j => insertOps k τ b c i j (fun a => x (c.embedding j a))) := by
  simp [B,word,incl,DirectSum.toModule_lof,LinearMap.sum_apply,term_tprod]

theorem marked_zero {n : Pos} (τ : W →ₗ[k] W) (b : Ops k W W)
    (c : Composition n.val) (i : Fin c.length) (x : Fin n.val → W)
    (h : b (c.blocksFun i)=0) :
    word k (cPos n c)
      (fun j => insertOps k τ b c i j (fun a => x (c.embedding j a)))=0 := by
  apply word_zero_factor k _ _ i
  simp [h]

theorem B_low (τ : W →ₗ[k] W) (b : Ops k W W) (r : Pos)
    (h : ∀ m : ℕ, 0<m → m<r.val → b m=0)
    (n : Pos) (hn : n.val<r.val) (x : Fin n.val → W) :
    B k τ b (word k n x)=0 := by
  rw [B_word]
  apply Finset.sum_eq_zero
  intro c hc
  apply Finset.sum_eq_zero
  intro i hi
  apply marked_zero k
  exact h _ (c.one_le_blocksFun i) (lt_of_le_of_lt (c.blocksFun_le i) hn)

theorem nonsingle_block_lt {n : Pos} (c : Composition n.val)
    (h : c≠Composition.single n.val n.property) (i : Fin c.length) : c.blocksFun i<n.val := by
  have hl : c.length≠1 := fun e => h ((Composition.eq_single_iff_length n.property).mpr e)
  have hp := c.length_pos_of_pos n.property
  have hlen : 1<c.length := by omega
  let j : Fin c.length := if i.val=0 then ⟨1,hlen⟩ else ⟨0,hp⟩
  have hij : i≠j := by
    intro e
    have ee := congrArg Fin.val e
    by_cases hi : i.val=0 <;> simp [j,hi] at ee
  have hh : c.blocksFun i+c.blocksFun j≤n.val := by
    calc
      _ = ∑ t ∈ ({i,j} : Finset (Fin c.length)), c.blocksFun t := by simp [hij]
      _ ≤ ∑ t : Fin c.length, c.blocksFun t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = n.val := c.sum_blocksFun
  have hj := c.one_le_blocksFun j
  omega

theorem single_word (τ : W →ₗ[k] W) (b : Ops k W W) (n : Pos) (x : Fin n.val → W)
    (i : Fin (Composition.single n.val n.property).length) :
    word k (cPos n (Composition.single n.val n.property))
      (fun j => insertOps k τ b (Composition.single n.val n.property) i j
         (fun a => x ((Composition.single n.val n.property).embedding j a)))=
      wordOne k (b n.val x) := by
  have e : cPos n (Composition.single n.val n.property)=one := by
    apply Subtype.ext; exact Composition.single_length n.property
  unfold wordOne
  apply word_congr k e
  intro j
  have hji : j=i := by
    apply Fin.ext
    have hj : j.val<1 := by simp [cPos]
    have hi : i.val<1 := by simp
    omega
  subst j
  rw [insertOps_marked]
  have hh : (Composition.single n.val n.property).blocksFun i=n.val :=
    Composition.single_blocksFun n.property i
  have he (a : Fin ((Composition.single n.val n.property).blocksFun i)) :
      (Composition.single n.val n.property).embedding i a = Fin.cast hh a := by
    apply Fin.ext
    have hi' : i.val<1 := by simp
    have hi : i.val=0 := by omega
    simp [Composition.coe_embedding]
  -- A dependent block of the same length is the entire input word.
  let m := (Composition.single n.val n.property).blocksFun i
  have hgen (m : ℕ) (hm : m=n.val) (v : Fin m → W)
      (hv : ∀ a, v a=x (Fin.cast hm a)) : b m v=b n.val x := by
    subst m
    congr 1
    funext a; exact hv a
  apply hgen _ hh
  intro a
  congr 1
  exact he a

theorem B_top (τ : W →ₗ[k] W) (b : Ops k W W) (r : Pos)
    (h : ∀ m : ℕ, 0<m → m<r.val → b m=0) (x : Fin r.val → W) :
    B k τ b (word k r x)=wordOne k (b r.val x) := by
  rw [B_word,Finset.sum_eq_single (Composition.single r.val r.property)]
  · simp_rw [single_word]
    simp
  · intro c hc hne
    apply Finset.sum_eq_zero
    intro i hi
    apply marked_zero k
    exact h _ (c.one_le_blocksFun i) (nonsingle_block_lt c hne i)
  · simp

theorem project_B_word (τ : W →ₗ[k] W) (b : Ops k W W) (n : Pos) (x : Fin n.val → W) :
    projectOne k (B k τ b (word k n x))=b n.val x := by
  rw [B_word,map_sum,Finset.sum_eq_single (Composition.single n.val n.property)]
  · rw [map_sum]
    simp_rw [single_word,project_wordOne]
    simp
  · intro c hc hne
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    apply project_word_long k
    exact fun h => hne ((Composition.eq_single_iff_length n.property).mpr h)
  · simp

/-- A genuine non-linear block expansion, followed by a structure whose smaller
arities vanish, vanishes on every word shorter than r. -/
theorem B_F_low (τ : W →ₗ[k] W) (b : Ops k W W) (f : Ops k V W) (r : Pos)
    (h : ∀ m : ℕ, 0<m → m<r.val → b m=0)
    (n : Pos) (hn : n.val<r.val) (x : Fin n.val → V) :
    B k τ b (F k f (word k n x))=0 := by
  rw [F_word,map_sum]
  apply Finset.sum_eq_zero
  intro c hc
  apply B_low k τ b r h
  exact lt_of_le_of_lt c.length_le hn

/-- Only the all-singleton term of the genuine coordinate change can contribute
at the leading arity. In particular no restriction on any nonlinear coordinate is used. -/
theorem B_F_top (τ : W →ₗ[k] W) (b : Ops k W W) (f : Ops k V W) (r : Pos)
    (h : ∀ m : ℕ, 0<m → m<r.val → b m=0) (x : Fin r.val → V) :
    B k τ b (F k f (word k r x))=wordOne k (b r.val (fun i => first k f (x i))) := by
  rw [F_word,map_sum,Finset.sum_eq_single (Composition.ones r.val)]
  · rw [ones_term,B_top k τ b r h]
  · intro c hc hne
    apply B_low k τ b r h
    exact other_shorter c hne
  · simp

/-- The inverse condition on the actual word-linear maps forces their
one-input maps to be true mutual inverses. -/
theorem first_inverse_left (f : Ops k W V) (g : Ops k V W)
    (h : (F k g).comp (F k f)=LinearMap.id) (x : W) :
    first k g (first k f x)=x := by
  have hh := LinearMap.congr_fun h (wordOne k x)
  rw [LinearMap.comp_apply,F_wordOne,F_wordOne,LinearMap.id_apply] at hh
  exact wordOne_inj k hh

theorem first_inverse_right (f : Ops k W V) (g : Ops k V W)
    (h : (F k f).comp (F k g)=LinearMap.id) (x : V) :
    first k f (first k g x)=x := first_inverse_left k g f h x

def firstEquiv (f : Ops k W V) (g : Ops k V W)
    (hl : (F k g).comp (F k f)=LinearMap.id)
    (hr : (F k f).comp (F k g)=LinearMap.id) : W ≃ₗ[k] V where
  __ := first k f
  invFun := first k g
  left_inv := first_inverse_left k f g hl
  right_inv := first_inverse_right k f g hr

/-- The assertion FB=B'F and genuine inverse expansion imply the actual
conjugation relation on the full direct sum. -/
theorem conjugacy (τ : W →ₗ[k] W) (σ : V →ₗ[k] V)
    (b : Ops k W W) (b' : Ops k V V) (f : Ops k W V) (g : Ops k V W)
    (hr : (F k f).comp (F k g)=LinearMap.id)
    (hm : (F k f).comp (B k τ b)=(B k σ b').comp (F k f)) :
    B k σ b'=(F k f).comp ((B k τ b).comp (F k g)) := by
  calc
    _ = (B k σ b').comp ((F k f).comp (F k g)) := by rw [hr,LinearMap.comp_id]
    _ = ((B k σ b').comp (F k f)).comp (F k g) := rfl
    _ = _ := by rw [← hm]; rfl

theorem conjugate_low (τ : W →ₗ[k] W) (σ : V →ₗ[k] V)
    (b : Ops k W W) (b' : Ops k V V) (f : Ops k W V) (g : Ops k V W) (r : Pos)
    (h : ∀ m : ℕ, 0<m → m<r.val → b m=0)
    (hc : B k σ b'=(F k f).comp ((B k τ b).comp (F k g)))
    (n : Pos) (hn : n.val<r.val) : b' n.val=0 := by
  apply MultilinearMap.ext
  intro x
  have hh := LinearMap.congr_fun hc (word k n x)
  simp only [LinearMap.comp_apply] at hh
  rw [B_F_low k τ b g r h n hn,map_zero] at hh
  have e := congrArg (projectOne k) hh
  rw [project_B_word,map_zero] at e
  exact e

theorem conjugate_top (τ : W →ₗ[k] W) (σ : V →ₗ[k] V)
    (b : Ops k W W) (b' : Ops k V V) (f : Ops k W V) (g : Ops k V W) (r : Pos)
    (h : ∀ m : ℕ, 0<m → m<r.val → b m=0)
    (hc : B k σ b'=(F k f).comp ((B k τ b).comp (F k g)))
    (x : Fin r.val → V) :
    b' r.val x=first k f (b r.val (fun i => first k g (x i))) := by
  have hh := LinearMap.congr_fun hc (word k r x)
  simp only [LinearMap.comp_apply] at hh
  rw [B_F_top k τ b g r h,F_wordOne] at hh
  have e := congrArg (projectOne k) hh
  rw [project_B_word,project_wordOne] at e
  exact e

/-- Full conclusion of the exact source exercise. It is stronger in that square-zero
and the parity grading laws are unnecessary: the proof uses only the actual signed block
extensions, the morphism identity, and the actual inverse coordinate extension. -/
theorem leading_invariance (τ : W →ₗ[k] W) (σ : V →ₗ[k] V)
    (b : Ops k W W) (b' : Ops k V V) (f : Ops k W V) (g : Ops k V W) (r : Pos)
    (h : ∀ m : ℕ, 0<m → m<r.val → b m=0) (hn : b r.val≠0)
    (hl : (F k g).comp (F k f)=LinearMap.id)
    (hr : (F k f).comp (F k g)=LinearMap.id)
    (hm : (F k f).comp (B k τ b)=(B k σ b').comp (F k f)) :
    (∀ m : ℕ, 0<m → m<r.val → b' m=0) ∧
    (b' r.val=(first k f).compMultilinearMap
      ((b r.val).compLinearMap (fun _ => first k g))) ∧ b' r.val≠0 := by
  have hc := conjugacy k τ σ b b' f g hr hm
  have htop := conjugate_top k τ σ b b' f g r h hc
  refine ⟨fun m hp hm => conjugate_low k τ σ b b' f g r h hc ⟨m,hp⟩ hm,?_,?_⟩
  · exact MultilinearMap.ext htop
  · intro hz
    apply hn
    apply MultilinearMap.ext
    intro x
    have e := htop (fun i => first k f (x i))
    rw [hz] at e
    simp only [MultilinearMap.zero_apply,first_inverse_left k f g hl] at e
    have e' := congrArg (first k g) e
    rw [map_zero,first_inverse_left k f g hl] at e'
    exact e'.symm

/-- The equivalent formula explicitly using the genuine linear equivalence and
its inverse, recovering the source's F₁ bᵣ (F₁⁻¹)^⊗ʳ. -/
theorem leading_transport (τ : W →ₗ[k] W) (σ : V →ₗ[k] V)
    (b : Ops k W W) (b' : Ops k V V) (f : Ops k W V) (g : Ops k V W) (r : Pos)
    (h : ∀ m : ℕ, 0<m → m<r.val → b m=0)
    (hl : (F k g).comp (F k f)=LinearMap.id)
    (hr : (F k f).comp (F k g)=LinearMap.id)
    (hm : (F k f).comp (B k τ b)=(B k σ b').comp (F k f)) :
    PiTensorProduct.lift (b' r.val) =
    (firstEquiv k f g hl hr).toLinearMap.comp
      ((PiTensorProduct.lift (b r.val)).comp
        (PiTensorProduct.map (fun _ => (firstEquiv k f g hl hr).symm.toLinearMap))) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply,PiTensorProduct.lift.tprod,
    LinearMap.comp_apply,PiTensorProduct.map_tprod]
  exact conjugate_top k τ σ b b' f g r h (conjugacy k τ σ b b' f g hr hm) x

end
end MathLibrary.HomologicalAlgebra.LeadingArityInvariance
