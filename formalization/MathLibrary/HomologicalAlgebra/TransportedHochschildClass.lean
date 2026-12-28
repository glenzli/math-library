import MathLibrary.HomologicalAlgebra.LeadingArityInvariance
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-! # Low arity of a genuine minimal morphism and transportation of Hochschild classes -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
open scoped BigOperators TensorProduct DirectSum
namespace MathLibrary.HomologicalAlgebra.TransportedHochschildClass
open MathLibrary.HomologicalAlgebra.LeadingArityInvariance
noncomputable section
universe u v w
variable (k : Type u) [Field k]
variable {W : Type v} {V : Type w} [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]

abbrev two : Pos := ⟨2,by decide⟩
abbrev three : Pos := ⟨3,by decide⟩
abbrev four : Pos := ⟨4,by decide⟩
abbrev ML (W : Type v) (V : Type w) [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V] (n : ℕ) :=
  MultilinearMap k (fun _ : Fin n => W) V

abbrev c11 : Composition 2 := ⟨[1,1],by simp,by decide⟩
abbrev c2 : Composition 2 := ⟨[2],by simp,by decide⟩
abbrev c111 : Composition 3 := ⟨[1,1,1],by simp,by decide⟩
abbrev c21 : Composition 3 := ⟨[2,1],by simp,by decide⟩
abbrev c12 : Composition 3 := ⟨[1,2],by simp,by decide⟩
abbrev c3 : Composition 3 := ⟨[3],by simp,by decide⟩
abbrev c1111 : Composition 4 := ⟨[1,1,1,1],by simp,by decide⟩
abbrev c211 : Composition 4 := ⟨[2,1,1],by simp,by decide⟩
abbrev c121 : Composition 4 := ⟨[1,2,1],by simp,by decide⟩
abbrev c112 : Composition 4 := ⟨[1,1,2],by simp,by decide⟩
abbrev c22 : Composition 4 := ⟨[2,2],by simp,by decide⟩
abbrev c31 : Composition 4 := ⟨[3,1],by simp,by decide⟩
abbrev c13 : Composition 4 := ⟨[1,3],by simp,by decide⟩
abbrev c4 : Composition 4 := ⟨[4],by simp,by decide⟩

theorem univ2 : (Finset.univ : Finset (Composition 2))={c11,c2} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [Finset.card_insert_of_notMem,composition_card,Composition.ext_iff]

theorem univ3 : (Finset.univ : Finset (Composition 3))={c111,c21,c12,c3} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [Finset.card_insert_of_notMem,composition_card,Composition.ext_iff]

theorem univ4 : (Finset.univ : Finset (Composition 4))={c1111,c211,c121,c112,c22,c31,c13,c4} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [Finset.card_insert_of_notMem,composition_card,Composition.ext_iff]

/-- True one-factor word, and the ordered words of lengths two through four. -/
def w2 (a b : W) : TC k W := word k two ![a,b]
def w3 (a b c : W) : TC k W := word k three ![a,b,c]
def w4 (a b c d : W) : TC k W := word k four ![a,b,c,d]

abbrev eval2 (f : ML k W V 2) (a b : W) : V := f ![a,b]
abbrev eval3 (f : ML k W V 3) (a b c : W) : V := f ![a,b,c]
abbrev eval4 (f : ML k W V 4) (a b c d : W) : V := f ![a,b,c,d]

/-- Evaluate the actual projected composition on length two. -/
theorem F_w2 (f : Ops k W V) (a b : W) :
    F k f (w2 k a b) = w2 k (first k f a) (first k f b) + wordOne k (eval2 k (f 2) a b) := by
  rw [w2,F_word,univ2]
  rw [Finset.sum_insert (by simp [Composition.ext_iff]),Finset.sum_singleton]
  congr 1
  · refine (ones_term k f two ![a,b]).trans ?_
    unfold w2
    congr 1
    funext i
    fin_cases i <;> rfl
  · apply word_congr k (n:=cPos two c2) (m:=one) rfl
    intro i
    change Fin 1 at i
    have h : i=0 := Subsingleton.elim _ _
    subst i
    congr 1
    funext j
    fin_cases j <;> rfl

theorem F_w3 (f : Ops k W V) (a b c : W) :
    F k f (w3 k a b c) =
      w3 k (first k f a) (first k f b) (first k f c) +
      w2 k (eval2 k (f 2) a b) (first k f c) +
      w2 k (first k f a) (eval2 k (f 2) b c) +
      wordOne k (eval3 k (f 3) a b c) := by
  rw [w3,F_word,univ3]
  rw [Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),Finset.sum_singleton]
  have h111 := ones_term k f three ![a,b,c]
  have h21 : word k (cPos three c21)
      (fun i => f (c21.blocksFun i) (fun j => (![a,b,c] : Fin 3 → W) (c21.embedding i j)))=
      w2 k (eval2 k (f 2) a b) (first k f c) := by
    apply word_congr k (n:=cPos three c21) (m:=two) rfl
    intro i
    fin_cases i
    · congr 1
      funext j
      fin_cases j <;> rfl
    · rw [first_apply]
      congr 1
      funext j
      fin_cases j
      rfl
  have h12 : word k (cPos three c12)
      (fun i => f (c12.blocksFun i) (fun j => (![a,b,c] : Fin 3 → W) (c12.embedding i j)))=
      w2 k (first k f a) (eval2 k (f 2) b c) := by
    apply word_congr k (n:=cPos three c12) (m:=two) rfl
    intro i
    fin_cases i
    · rw [first_apply]
      congr 1
      funext j
      fin_cases j
      rfl
    · congr 1
      funext j
      fin_cases j <;> rfl
  have h3 : word k (cPos three c3)
      (fun i => f (c3.blocksFun i) (fun j => (![a,b,c] : Fin 3 → W) (c3.embedding i j)))=
      wordOne k (eval3 k (f 3) a b c) := by
    apply word_congr k (n:=cPos three c3) (m:=one) rfl
    intro i
    change Fin 1 at i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    congr 1
    funext j
    fin_cases j <;> rfl
  change word k (cPos three c111) _+ (word k (cPos three c21) _+
    (word k (cPos three c12) _+word k (cPos three c3) _))=_
  rw [h21,h12,h3]
  conv_lhs =>
    arg 1
    exact h111
  rw [show (word k three (fun i => first k f (![a,b,c] i))) =
      w3 k (first k f a) (first k f b) (first k f c) from by
        unfold w3
        congr 1
        funext i
        fin_cases i <;> rfl]
  abel


/-- The actual projection of any block map to length one is its specified component. -/
theorem project_F_word (f : Ops k W V) (n : Pos) (x : Fin n.val → W) :
    projectOne k (F k f (word k n x))=f n.val x := by
  rw [F_word,map_sum,Finset.sum_eq_single (Composition.single n.val n.property)]
  · have eq : cPos n (Composition.single n.val n.property)=LeadingArityInvariance.one := by
      apply Subtype.ext; exact Composition.single_length n.property
    have hw : word k (cPos n (Composition.single n.val n.property))
        (fun i => f ((Composition.single n.val n.property).blocksFun i)
          (fun j => x ((Composition.single n.val n.property).embedding i j)))=wordOne k (f n.val x) := by
      unfold wordOne
      apply word_congr k eq
      intro i
      have hh : (Composition.single n.val n.property).blocksFun i=n.val :=
        Composition.single_blocksFun _ _
      have hh' : ∀ j : Fin ((Composition.single n.val n.property).blocksFun i),
          (Composition.single n.val n.property).embedding i j=Fin.cast hh j := by
        intro j
        apply Fin.ext
        have hi : i.val=0 := by
          have hi' : i.val<1 := by simp
          omega
        simp [Composition.coe_embedding]
      have hgen (m : ℕ) (hm : m=n.val) (v : Fin m → W)
          (hv : ∀ a, v a=x (Fin.cast hm a)) : f m v=f n.val x := by
        subst m; congr 1; funext a; exact hv a
      apply hgen _ hh
      intro j
      rw [hh' j]
    rw [hw,project_wordOne]
  · intro c hc hne
    apply project_word_long k
    exact fun h => hne ((Composition.eq_single_iff_length n.property).mpr h)
  · simp

/-- Actual length-one projection of two successive block/insertion maps. -/
def insertProjection (τ : W →ₗ[k] W) (g : Ops k W V) (b : Ops k W W)
    (n : Pos) (x : Fin n.val → W) : V :=
  ∑ c : Composition n.val, ∑ i : Fin c.length,
    g c.length (fun j => insertOps k τ b c i j (fun a => x (c.embedding j a)))

theorem FB_projection (τ : W →ₗ[k] W) (g : Ops k W V) (b : Ops k W W)
    (n : Pos) (x : Fin n.val → W) :
    projectOne k (F k g (B k τ b (word k n x)))=insertProjection k τ g b n x := by
  simp [insertProjection,B_word,map_sum,project_F_word,cPos]

theorem BB_projection (τ σ : W →ₗ[k] W) (g b : Ops k W W)
    (n : Pos) (x : Fin n.val → W) :
    projectOne k (B k σ g (B k τ b (word k n x)))=insertProjection k τ g b n x := by
  rw [B_word]
  simp only [map_sum,project_B_word,insertProjection,cPos]

def markedTerm {n : Pos} (τ : W →ₗ[k] W) (g : Ops k W V) (b : Ops k W W)
    (c : Composition n.val) (i : Fin c.length) (x : Fin n.val → W) : V :=
  g c.length (fun j => insertOps k τ b c i j (fun a => x (c.embedding j a)))

theorem markedTerm_zero_marked {n : Pos} (τ : W →ₗ[k] W) (g : Ops k W V) (b : Ops k W W)
    (c : Composition n.val) (i : Fin c.length) (x : Fin n.val → W) (h : b (c.blocksFun i)=0) :
    markedTerm k τ g b c i x=0 := by
  unfold markedTerm
  apply MultilinearMap.map_coord_zero _ i
  simp [h]

theorem markedTerm_zero_unmarked {n : Pos} (τ : W →ₗ[k] W) (g : Ops k W V) (b : Ops k W W)
    (c : Composition n.val) (i j : Fin c.length) (x : Fin n.val → W)
    (h : j≠i) (hm : c.blocksFun j≠1) : markedTerm k τ g b c i x=0 := by
  unfold markedTerm
  apply MultilinearMap.map_coord_zero _ j
  rw [unmarked_long_zero k τ b c i j h hm]
  rfl

theorem markedTerm_single (τ : W →ₗ[k] W) (g : Ops k W V) (b : Ops k W W) (n : Pos)
    (i : Fin (Composition.single n.val n.property).length) (x : Fin n.val → W) :
    markedTerm k τ g b (Composition.single n.val n.property) i x=first k g (b n.val x) := by
  have eq := congrArg (fun v => projectOne k (F k g v)) (single_word k τ b n x i)
  dsimp only at eq
  rw [F_wordOne,project_wordOne,project_F_word] at eq
  exact eq

theorem insertProjection_two (τ : W →ₗ[k] W) (g : Ops k W V) (b : Ops k W W)
    (h : b 1=0) (a c : W) :
    insertProjection k τ g b two ![a,c]=first k g (eval2 k (b 2) a c) := by
  rw [← FB_projection]
  have hl : ∀ m : ℕ, 0<m → m<two.val → b m=0 := by
    intro m hp hm
    change m<2 at hm
    have e : m=1 := by omega
    rw [e,h]
  rw [B_top k τ b two hl,F_wordOne,project_wordOne]

theorem insertProjection_three (τ : W →ₗ[k] W) (g : Ops k W V) (b : Ops k W W)
    (h : b 1=0) (a c d : W) :
    insertProjection k τ g b three ![a,c,d] =
      first k g (eval3 k (b 3) a c d) +
      eval2 k (g 2) (eval2 k (b 2) a c) d +
      eval2 k (g 2) (τ a) (eval2 k (b 2) c d) := by
  change (∑ c0 : Composition 3, ∑ i : Fin c0.length, markedTerm k τ g b (n:=three) c0 i ![a,c,d])=_
  rw [univ3,Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),Finset.sum_singleton]
  have h111 : (∑ i : Fin c111.length, markedTerm k τ g b (n:=three) c111 i ![a,c,d])=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply markedTerm_zero_marked k
    fin_cases i <;> exact h
  have h21 : (∑ i : Fin c21.length, markedTerm k τ g b (n:=three) c21 i ![a,c,d])=
      eval2 k (g 2) (eval2 k (b 2) a c) d := by
    change (∑ i : Fin 2, markedTerm k τ g b (n:=three) c21 i ![a,c,d])=_
    have zz1 : markedTerm k τ g b (n:=three) c21 (1 : Fin 2) ![a,c,d]=0 :=
      markedTerm_zero_marked k τ g b (n:=three) c21 (1 : Fin 2) ![a,c,d] h
    rw [Fin.sum_univ_two,zz1]
    simp only [add_zero]
    unfold markedTerm
    congr 1
    funext i
    fin_cases i
    · change insertOps k τ b (n:=three) c21 (0:Fin 2) (0:Fin 2)
          (fun j => (![a,c,d] : Fin 3 → W) (c21.embedding (0:Fin 2) j)) = eval2 k (b 2) a c
      rw [insertOps_marked]
      congr 1
      funext j
      fin_cases j <;> rfl
    · exact pad_one k LinearMap.id _
  have h12 : (∑ i : Fin c12.length, markedTerm k τ g b (n:=three) c12 i ![a,c,d])=
      eval2 k (g 2) (τ a) (eval2 k (b 2) c d) := by
    change (∑ i : Fin 2, markedTerm k τ g b (n:=three) c12 i ![a,c,d])=_
    have zz0 : markedTerm k τ g b (n:=three) c12 (0 : Fin 2) ![a,c,d]=0 :=
      markedTerm_zero_marked k τ g b (n:=three) c12 (0 : Fin 2) ![a,c,d] h
    rw [Fin.sum_univ_two,zz0]
    simp only [zero_add]
    unfold markedTerm
    congr 1
    funext i
    fin_cases i
    · exact pad_one k τ _
    · change insertOps k τ b (n:=three) c12 (1:Fin 2) (1:Fin 2)
          (fun j => (![a,c,d] : Fin 3 → W) (c12.embedding (1:Fin 2) j)) = eval2 k (b 2) c d
      rw [insertOps_marked]
      congr 1
      funext j
      fin_cases j <;> rfl
  have h3 : (∑ i : Fin c3.length, markedTerm k τ g b (n:=three) c3 i ![a,c,d])=
      first k g (eval3 k (b 3) a c d) := by
    change (∑ i : Fin 1, markedTerm k τ g b (n:=three) c3 i ![a,c,d])=_
    rw [Fin.sum_univ_one]
    exact markedTerm_single k τ g b three (0 : Fin 1) _
  rw [h111,h21,h12,h3]
  abel

/-- The genuine arity-four projection of two insertions, on minimal cochains.
The eight positive compositions of four are enumerated explicitly. -/
theorem insertProjection_four (τ : W →ₗ[k] W) (g : Ops k W V) (b : Ops k W W)
    (hg : g 1=0) (h : b 1=0) (a c d z : W) :
    insertProjection k τ g b four ![a,c,d,z] =
      eval2 k (g 2) (eval3 k (b 3) a c d) z +
      eval2 k (g 2) (τ a) (eval3 k (b 3) c d z) +
      eval3 k (g 3) (eval2 k (b 2) a c) d z +
      eval3 k (g 3) (τ a) (eval2 k (b 2) c d) z +
      eval3 k (g 3) (τ a) (τ c) (eval2 k (b 2) d z) := by
  change (∑ c0 : Composition 4, ∑ i : Fin c0.length, markedTerm k τ g b (n:=four) c0 i ![a,c,d,z])=_
  rw [univ4,Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),
      Finset.sum_insert (by simp [Composition.ext_iff]),Finset.sum_singleton]
  have h1111 : (∑ i : Fin c1111.length, markedTerm k τ g b (n:=four) c1111 i ![a,c,d,z])=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply markedTerm_zero_marked k
    fin_cases i <;> exact h
  have h211 : (∑ i : Fin c211.length, markedTerm k τ g b (n:=four) c211 i ![a,c,d,z])=
      eval3 k (g 3) (eval2 k (b 2) a c) d z := by
    change (∑ i : Fin 3, markedTerm k τ g b (n:=four) c211 i ![a,c,d,z])=_
    have zz1 : markedTerm k τ g b (n:=four) c211 (1 : Fin 3) ![a,c,d,z]=0 :=
      markedTerm_zero_marked k τ g b (n:=four) c211 (1 : Fin 3) ![a,c,d,z] h
    have zz2 : markedTerm k τ g b (n:=four) c211 (2 : Fin 3) ![a,c,d,z]=0 :=
      markedTerm_zero_marked k τ g b (n:=four) c211 (2 : Fin 3) ![a,c,d,z] h
    rw [Fin.sum_univ_three,zz1,zz2]
    simp only [add_zero]
    unfold markedTerm
    congr 1
    funext i; fin_cases i
    · change insertOps k τ b (n:=four) c211 (0:Fin 3) (0:Fin 3)
          (fun j => (![a,c,d,z] : Fin 4 → W) (c211.embedding (0:Fin 3) j)) = eval2 k (b 2) a c
      rw [insertOps_marked]
      congr 1
      funext j
      fin_cases j <;> rfl
    · exact pad_one k LinearMap.id _
    · exact pad_one k LinearMap.id _
  have h121 : (∑ i : Fin c121.length, markedTerm k τ g b (n:=four) c121 i ![a,c,d,z])=
      eval3 k (g 3) (τ a) (eval2 k (b 2) c d) z := by
    change (∑ i : Fin 3, markedTerm k τ g b (n:=four) c121 i ![a,c,d,z])=_
    have zz0 : markedTerm k τ g b (n:=four) c121 (0 : Fin 3) ![a,c,d,z]=0 :=
      markedTerm_zero_marked k τ g b (n:=four) c121 (0 : Fin 3) ![a,c,d,z] h
    have zz2 : markedTerm k τ g b (n:=four) c121 (2 : Fin 3) ![a,c,d,z]=0 :=
      markedTerm_zero_marked k τ g b (n:=four) c121 (2 : Fin 3) ![a,c,d,z] h
    rw [Fin.sum_univ_three,zz0,zz2]
    simp only [add_zero,zero_add]
    unfold markedTerm
    congr 1
    funext i; fin_cases i
    · exact pad_one k τ _
    · change insertOps k τ b (n:=four) c121 (1:Fin 3) (1:Fin 3)
          (fun j => (![a,c,d,z] : Fin 4 → W) (c121.embedding (1:Fin 3) j)) = eval2 k (b 2) c d
      rw [insertOps_marked]
      congr 1
      funext j
      fin_cases j <;> rfl
    · exact pad_one k LinearMap.id _
  have h112 : (∑ i : Fin c112.length, markedTerm k τ g b (n:=four) c112 i ![a,c,d,z])=
      eval3 k (g 3) (τ a) (τ c) (eval2 k (b 2) d z) := by
    change (∑ i : Fin 3, markedTerm k τ g b (n:=four) c112 i ![a,c,d,z])=_
    have zz0 : markedTerm k τ g b (n:=four) c112 (0 : Fin 3) ![a,c,d,z]=0 :=
      markedTerm_zero_marked k τ g b (n:=four) c112 (0 : Fin 3) ![a,c,d,z] h
    have zz1 : markedTerm k τ g b (n:=four) c112 (1 : Fin 3) ![a,c,d,z]=0 :=
      markedTerm_zero_marked k τ g b (n:=four) c112 (1 : Fin 3) ![a,c,d,z] h
    rw [Fin.sum_univ_three,zz0,zz1]
    simp only [zero_add]
    unfold markedTerm
    congr 1
    funext i; fin_cases i
    · exact pad_one k τ _
    · exact pad_one k τ _
    · change insertOps k τ b (n:=four) c112 (2:Fin 3) (2:Fin 3)
          (fun j => (![a,c,d,z] : Fin 4 → W) (c112.embedding (2:Fin 3) j)) = eval2 k (b 2) d z
      rw [insertOps_marked]
      congr 1
      funext j
      fin_cases j <;> rfl
  have h22 : (∑ i : Fin c22.length, markedTerm k τ g b (n:=four) c22 i ![a,c,d,z])=0 := by
    change (∑ i : Fin 2, markedTerm k τ g b (n:=four) c22 i ![a,c,d,z])=_
    have z0 : markedTerm k τ g b (n:=four) c22 (0 : Fin 2) ![a,c,d,z]=0 :=
      markedTerm_zero_unmarked k τ g b (n:=four) c22 (0 : Fin 2) (1 : Fin 2) _ (by decide) (by decide)
    have z1 : markedTerm k τ g b (n:=four) c22 (1 : Fin 2) ![a,c,d,z]=0 :=
      markedTerm_zero_unmarked k τ g b (n:=four) c22 (1 : Fin 2) (0 : Fin 2) _ (by decide) (by decide)
    rw [Fin.sum_univ_two,z0,z1,zero_add]
  have h31 : (∑ i : Fin c31.length, markedTerm k τ g b (n:=four) c31 i ![a,c,d,z])=
      eval2 k (g 2) (eval3 k (b 3) a c d) z := by
    change (∑ i : Fin 2, markedTerm k τ g b (n:=four) c31 i ![a,c,d,z])=_
    have zz1 : markedTerm k τ g b (n:=four) c31 (1 : Fin 2) ![a,c,d,z]=0 :=
      markedTerm_zero_marked k τ g b (n:=four) c31 (1 : Fin 2) ![a,c,d,z] h
    rw [Fin.sum_univ_two,zz1]
    simp only [add_zero]
    unfold markedTerm
    congr 1
    funext i; fin_cases i
    · change insertOps k τ b (n:=four) c31 (0:Fin 2) (0:Fin 2)
          (fun j => (![a,c,d,z] : Fin 4 → W) (c31.embedding (0:Fin 2) j)) = eval3 k (b 3) a c d
      rw [insertOps_marked]
      congr 1
      funext j
      fin_cases j <;> rfl
    · exact pad_one k LinearMap.id _
  have h13 : (∑ i : Fin c13.length, markedTerm k τ g b (n:=four) c13 i ![a,c,d,z])=
      eval2 k (g 2) (τ a) (eval3 k (b 3) c d z) := by
    change (∑ i : Fin 2, markedTerm k τ g b (n:=four) c13 i ![a,c,d,z])=_
    have zz0 : markedTerm k τ g b (n:=four) c13 (0 : Fin 2) ![a,c,d,z]=0 :=
      markedTerm_zero_marked k τ g b (n:=four) c13 (0 : Fin 2) ![a,c,d,z] h
    rw [Fin.sum_univ_two,zz0]
    simp only [zero_add]
    unfold markedTerm
    congr 1
    funext i; fin_cases i
    · exact pad_one k τ _
    · change insertOps k τ b (n:=four) c13 (1:Fin 2) (1:Fin 2)
          (fun j => (![a,c,d,z] : Fin 4 → W) (c13.embedding (1:Fin 2) j)) = eval3 k (b 3) c d z
      rw [insertOps_marked]
      congr 1
      funext j
      fin_cases j <;> rfl
  have h4 : (∑ i : Fin c4.length, markedTerm k τ g b (n:=four) c4 i ![a,c,d,z])=0 := by
    change (∑ i : Fin 1, markedTerm k τ g b (n:=four) c4 i ![a,c,d,z])=_
    rw [Fin.sum_univ_one]
    exact (markedTerm_single k τ g b four (0 : Fin 1) _).trans (by simp [hg])
  rw [h1111,h211,h121,h112,h22,h31,h13,h4]
  abel

/-- Genuine arity-two and arity-three equations obtained from FB=B'F, without
assuming linear coordinate equals the identity. -/
theorem binary_compare (τ : W →ₗ[k] W) (σ : V →ₗ[k] V) (f : Ops k W V)
    (b : Ops k W W) (b' : Ops k V V) (h : b 1=0) (h' : b' 1=0)
    (hm : (F k f).comp (B k τ b)=(B k σ b').comp (F k f)) (a c : W) :
    first k f (eval2 k (b 2) a c)=eval2 k (b' 2) (first k f a) (first k f c) := by
  have eq := congrArg (projectOne k) (LinearMap.congr_fun hm (w2 k a c))
  simp only [LinearMap.comp_apply] at eq
  have hh : projectOne k (F k f (B k τ b (w2 k a c))) =
      first k f (eval2 k (b 2) a c) := (FB_projection k τ f b two ![a,c]).trans
        (insertProjection_two k τ f b h a c)
  rw [hh,F_w2,map_add,map_add] at eq
  unfold w2 at eq
  rw [project_B_word] at eq
  have hw : projectOne k (B k σ b' (wordOne k (eval2 k (f 2) a c)))=0 := by
    unfold wordOne
    rw [project_B_word,h']
    rfl
  rw [hw,add_zero] at eq
  exact eq

theorem ternary_compare (τ : W →ₗ[k] W) (σ : V →ₗ[k] V) (f : Ops k W V)
    (b : Ops k W W) (b' : Ops k V V) (h : b 1=0) (h' : b' 1=0)
    (hm : (F k f).comp (B k τ b)=(B k σ b').comp (F k f)) (a c d : W) :
    first k f (eval3 k (b 3) a c d) +
      eval2 k (f 2) (eval2 k (b 2) a c) d +
      eval2 k (f 2) (τ a) (eval2 k (b 2) c d) =
    eval3 k (b' 3) (first k f a) (first k f c) (first k f d) +
      eval2 k (b' 2) (eval2 k (f 2) a c) (first k f d) +
      eval2 k (b' 2) (first k f a) (eval2 k (f 2) c d) := by
  have eq := congrArg (projectOne k) (LinearMap.congr_fun hm (w3 k a c d))
  simp only [LinearMap.comp_apply] at eq
  have hh : projectOne k (F k f (B k τ b (w3 k a c d))) = _ :=
    (FB_projection k τ f b three ![a,c,d]).trans (insertProjection_three k τ f b h a c d)
  rw [hh,F_w3] at eq
  simp only [map_add,w2,w3,wordOne,project_B_word,h',MultilinearMap.zero_apply,add_zero] at eq
  exact eq

/-- Project the genuine B² on length three and on length four. -/
theorem assoc_from_square (τ : W →ₗ[k] W) (b : Ops k W W) (h : b 1=0)
    (hs : (B k τ b).comp (B k τ b)=0) (a c d : W) :
    eval2 k (b 2) (eval2 k (b 2) a c) d +
      eval2 k (b 2) (τ a) (eval2 k (b 2) c d)=0 := by
  have eq := congrArg (projectOne k) (LinearMap.congr_fun hs (w3 k a c d))
  simp only [LinearMap.comp_apply,LinearMap.zero_apply,map_zero,w3] at eq
  rw [BB_projection,insertProjection_three k τ b b h] at eq
  simp [first_apply,h] at eq
  exact eq

theorem closed_from_square (τ : W →ₗ[k] W) (b : Ops k W W) (h : b 1=0)
    (hs : (B k τ b).comp (B k τ b)=0) (a c d z : W) :
    eval2 k (b 2) (eval3 k (b 3) a c d) z +
      eval2 k (b 2) (τ a) (eval3 k (b 3) c d z) +
      eval3 k (b 3) (eval2 k (b 2) a c) d z +
      eval3 k (b 3) (τ a) (eval2 k (b 2) c d) z +
      eval3 k (b 3) (τ a) (τ c) (eval2 k (b 2) d z)=0 := by
  have eq := congrArg (projectOne k) (LinearMap.congr_fun hs (w4 k a c d z))
  simp only [LinearMap.comp_apply,LinearMap.zero_apply,map_zero,w4] at eq
  rw [BB_projection,insertProjection_four k τ b b h h] at eq
  exact eq

/-- Pure arity families and projection from the actual nonempty tensor direct sum. -/
def only (n : ℕ) (f : ML k W V n) : Ops k W V :=
  fun m => if h : m=n then h.symm ▸ f else 0

@[simp] theorem only_self (n : ℕ) (f : ML k W V n) : only k n f n=f := by simp [only]
theorem only_other (m n : ℕ) (f : ML k W V n) (h : m≠n) : only k n f m=0 := by simp [only,h]

def proj (n : Pos) (L : TC k W →ₗ[k] TC k V) : ML k W V n.val :=
  ((projectOne k).comp (L.comp (incl k n))).compMultilinearMap (PiTensorProduct.tprod k)

theorem proj_apply (n : Pos) (L : TC k W →ₗ[k] TC k V) (x : Fin n.val → W) :
    proj k n L x=projectOne k (L (word k n x)) := rfl

def D2raw (τ : W →ₗ[k] W) (m h : ML k W W 2) : ML k W W 3 :=
  proj k three ((B k τ (only k 2 m)).comp (B k LinearMap.id (only k 2 h)) -
    (B k LinearMap.id (only k 2 h)).comp (B k τ (only k 2 m)))

def D3raw (τ : W →ₗ[k] W) (m : ML k W W 2) (c : ML k W W 3) : ML k W W 4 :=
  proj k four ((B k τ (only k 2 m)).comp (B k τ (only k 3 c)) +
    (B k τ (only k 3 c)).comp (B k τ (only k 2 m)))

theorem D2_eval (τ : W →ₗ[k] W) (m h : ML k W W 2) (a b c : W) :
    eval3 k (D2raw k τ m h) a b c =
      eval2 k m (eval2 k h a b) c + eval2 k m a (eval2 k h b c) -
      eval2 k h (eval2 k m a b) c - eval2 k h (τ a) (eval2 k m b c) := by
  change proj k three _ ![a,b,c]=_
  rw [proj_apply,LinearMap.sub_apply,map_sub]
  simp only [LinearMap.comp_apply,BB_projection]
  rw [insertProjection_three k _ _ _ (only_other k 1 2 h (by decide)),
      insertProjection_three k _ _ _ (only_other k 1 2 m (by decide))]
  simp only [only_self,only_other k 1 2 m (by decide),only_other k 1 2 h (by decide),first_apply,
    MultilinearMap.zero_apply,zero_add,LinearMap.id_apply]
  abel

theorem D3_eval (τ : W →ₗ[k] W) (m : ML k W W 2) (h : ML k W W 3) (a b c d : W) :
    eval4 k (D3raw k τ m h) a b c d =
      eval2 k m (eval3 k h a b c) d + eval2 k m (τ a) (eval3 k h b c d) +
      eval3 k h (eval2 k m a b) c d + eval3 k h (τ a) (eval2 k m b c) d +
      eval3 k h (τ a) (τ b) (eval2 k m c d) := by
  change proj k four _ ![a,b,c,d]=_
  rw [proj_apply,LinearMap.add_apply,map_add]
  simp only [LinearMap.comp_apply,BB_projection]
  rw [insertProjection_four k _ _ _ (only_other k 1 2 m (by decide)) (only_other k 1 3 h (by decide)),
      insertProjection_four k _ _ _ (only_other k 1 3 h (by decide)) (only_other k 1 2 m (by decide))]
  simp [only_self,only_other k 3 2 m (by decide),only_other k 2 3 h (by decide),add_assoc]

theorem eta2 (x : Fin 2 → W) : ![x 0,x 1]=x := by funext i; fin_cases i <;> rfl
theorem eta3 (x : Fin 3 → W) : ![x 0,x 1,x 2]=x := by funext i; fin_cases i <;> rfl
theorem eta4 (x : Fin 4 → W) : ![x 0,x 1,x 2,x 3]=x := by funext i; fin_cases i <;> rfl

-- Coordinate linearity on the actual tuple cochains (all signs retain linearity).
@[simp] theorem upd20 (a b c : W) : Function.update ![a,b] (0 : Fin 2) c=![c,b] := by
  funext i; fin_cases i <;> simp
@[simp] theorem upd21 (a b c : W) : Function.update ![a,b] (1 : Fin 2) c=![a,c] := by
  funext i; fin_cases i <;> simp
@[simp] theorem upd30 (a b c d : W) : Function.update ![a,b,c] (0 : Fin 3) d=![d,b,c] := by
  funext i; fin_cases i <;> simp
@[simp] theorem upd31 (a b c d : W) : Function.update ![a,b,c] (1 : Fin 3) d=![a,d,c] := by
  funext i; fin_cases i <;> simp
@[simp] theorem upd32 (a b c d : W) : Function.update ![a,b,c] (2 : Fin 3) d=![a,b,d] := by
  funext i; fin_cases i <;> simp

@[simp] theorem e2_add0 (f : ML k W V 2) (a a' b : W) :
    eval2 k f (a+a') b=eval2 k f a b+eval2 k f a' b := by
  simpa using f.map_update_add ![a,b] (0 : Fin 2) a a'
@[simp] theorem e2_add1 (f : ML k W V 2) (a b b' : W) :
    eval2 k f a (b+b')=eval2 k f a b+eval2 k f a b' := by
  simpa using f.map_update_add ![a,b] (1 : Fin 2) b b'
@[simp] theorem e2_sub0 (f : ML k W V 2) (a a' b : W) :
    eval2 k f (a-a') b=eval2 k f a b-eval2 k f a' b := by
  simpa using f.map_update_sub ![a,b] (0 : Fin 2) a a'
@[simp] theorem e2_sub1 (f : ML k W V 2) (a b b' : W) :
    eval2 k f a (b-b')=eval2 k f a b-eval2 k f a b' := by
  simpa using f.map_update_sub ![a,b] (1 : Fin 2) b b'
@[simp] theorem e2_smul0 (f : ML k W V 2) (r : k) (a b : W) :
    eval2 k f (r • a) b=r • eval2 k f a b := by
  simpa using f.map_update_smul ![a,b] (0 : Fin 2) r a
@[simp] theorem e2_smul1 (f : ML k W V 2) (r : k) (a b : W) :
    eval2 k f a (r • b)=r • eval2 k f a b := by
  simpa using f.map_update_smul ![a,b] (1 : Fin 2) r b
@[simp] theorem e2_neg0 (f : ML k W V 2) (a b : W) :
    eval2 k f (-a) b= -eval2 k f a b := by
  simpa only [neg_one_smul] using e2_smul0 k f (-1) a b
@[simp] theorem e2_neg1 (f : ML k W V 2) (a b : W) :
    eval2 k f a (-b)= -eval2 k f a b := by
  simpa only [neg_one_smul] using e2_smul1 k f (-1) a b
@[simp] theorem e3_add0 (f : ML k W V 3) (a a' b c : W) :
    eval3 k f (a+a') b c=eval3 k f a b c+eval3 k f a' b c := by
  simpa using f.map_update_add ![a,b,c] (0 : Fin 3) a a'
@[simp] theorem e3_add1 (f : ML k W V 3) (a b b' c : W) :
    eval3 k f a (b+b') c=eval3 k f a b c+eval3 k f a b' c := by
  simpa using f.map_update_add ![a,b,c] (1 : Fin 3) b b'
@[simp] theorem e3_add2 (f : ML k W V 3) (a b c c' : W) :
    eval3 k f a b (c+c')=eval3 k f a b c+eval3 k f a b c' := by
  simpa using f.map_update_add ![a,b,c] (2 : Fin 3) c c'
@[simp] theorem e3_smul0 (f : ML k W V 3) (r : k) (a b c : W) :
    eval3 k f (r • a) b c=r • eval3 k f a b c := by
  simpa using f.map_update_smul ![a,b,c] (0 : Fin 3) r a
@[simp] theorem e3_smul1 (f : ML k W V 3) (r : k) (a b c : W) :
    eval3 k f a (r • b) c=r • eval3 k f a b c := by
  simpa using f.map_update_smul ![a,b,c] (1 : Fin 3) r b
@[simp] theorem e3_smul2 (f : ML k W V 3) (r : k) (a b c : W) :
    eval3 k f a b (r • c)=r • eval3 k f a b c := by
  simpa using f.map_update_smul ![a,b,c] (2 : Fin 3) r c

def D2lin (τ : W →ₗ[k] W) (m : ML k W W 2) : ML k W W 2 →ₗ[k] ML k W W 3 where
  toFun := D2raw k τ m
  map_add' h h' := by
    apply MultilinearMap.ext; intro x
    rw [← eta3 x]
    simp only [MultilinearMap.add_apply,D2_eval,e2_add0,e2_add1]
    abel
  map_smul' r h := by
    apply MultilinearMap.ext; intro x
    rw [← eta3 x]
    simp only [MultilinearMap.smul_apply,D2_eval,e2_smul0,e2_smul1,smul_add,smul_sub,RingHom.id_apply]

def D3lin (τ : W →ₗ[k] W) (m : ML k W W 2) : ML k W W 3 →ₗ[k] ML k W W 4 where
  toFun := D3raw k τ m
  map_add' h h' := by
    apply MultilinearMap.ext; intro x
    rw [← eta4 x]
    simp only [MultilinearMap.add_apply,D3_eval,e2_add0,e2_add1]
    abel
  map_smul' r h := by
    apply MultilinearMap.ext; intro x
    rw [← eta4 x]
    simp only [MultilinearMap.smul_apply,D3_eval,e2_smul0,e2_smul1,smul_add,RingHom.id_apply]

/-- Two successive Hochschild coboundaries: direct signed algebra.
The parity relations here are needed only on the first two inputs. -/
theorem D2_D3_at (τ : W →ₗ[k] W) (m h : ML k W W 2)
    (assoc : ∀ a b c, eval2 k m (eval2 k m a b) c +
      eval2 k m (τ a) (eval2 k m b c)=0)
    (a b c d : W)
    (pm : τ (eval2 k m a b)= -eval2 k m (τ a) (τ b))
    (ph : τ (eval2 k h a b)=eval2 k h (τ a) (τ b)) :
    eval4 k (D3raw k τ m (D2raw k τ m h)) a b c d=0 := by
  simp only [D3_eval,D2_eval,e2_add0,e2_add1,e2_sub0,e2_sub1,pm,e2_neg0]
  have e1 := eq_neg_of_add_eq_zero_right (assoc (eval2 k h a b) c d)
  rw [ph] at e1
  have e2 := eq_neg_of_add_eq_zero_right (assoc a (eval2 k h b c) d)
  have e3 := eq_neg_of_add_eq_zero_right (assoc a b (eval2 k h c d))
  have e4 := eq_neg_of_add_eq_zero_right (assoc a b c)
  have e5 := eq_neg_of_add_eq_zero_right (assoc b c d)
  rw [e1,e2,e3,e4,e5]
  simp only [e2_neg0,e2_neg1]
  abel

/-- Graded cochains on an arbitrary grading by actual homogeneous subspaces. -/
def gradedC (G : ℤ → Submodule k W) (n : ℕ) (r : ℤ) : Submodule k (ML k W W n) where
  carrier := {f | ∀ (d : Fin n → ℤ) (x : Fin n → W),
    (∀ i, x i∈G (d i)) → f x∈G ((∑ i,d i)+r)}
  zero_mem' := by intro d x h; exact (G _).zero_mem
  add_mem' := by intro f g hf hg d x hx; exact (G _).add_mem (hf d x hx) (hg d x hx)
  smul_mem' := by intro c f hf d x hx; exact (G _).smul_mem c (hf d x hx)

theorem graded2 {G : ℤ → Submodule k W} {f : ML k W W 2} {r : ℤ}
    (h : f∈gradedC k G 2 r) {a b : W} {i j : ℤ} (ha : a∈G i) (hb : b∈G j) :
    eval2 k f a b∈G (i+j+r) := by
  have hh := h ![i,j] ![a,b] (by intro t; fin_cases t <;> assumption)
  simpa [Fin.sum_univ_two] using hh

theorem graded3 {G : ℤ → Submodule k W} {f : ML k W W 3} {r : ℤ}
    (h : f∈gradedC k G 3 r) {a b c : W} {i j l : ℤ}
    (ha : a∈G i) (hb : b∈G j) (hc : c∈G l) :
    eval3 k f a b c∈G (i+j+l+r) := by
  have hh := h ![i,j,l] ![a,b,c] (by intro t; fin_cases t <;> assumption)
  simpa [Fin.sum_univ_three] using hh

/-- The actual parity map is the usual degree-sign on every homogeneous vector. -/
def Parity (G : ℤ → Submodule k W) (τ : W →ₗ[k] W) : Prop :=
  ∀ (i : ℤ) (a : W), a∈G i → τ a=(-1:k)^i • a

theorem parity_mem {G : ℤ → Submodule k W} {τ : W →ₗ[k] W}
    (ht : Parity k G τ) {i : ℤ} {a : W} (ha : a∈G i) : τ a∈G i := by
  rw [ht i a ha]
  exact (G i).smul_mem _ ha

theorem parity_binary {G : ℤ → Submodule k W} {τ : W →ₗ[k] W} (ht : Parity k G τ)
    {f : ML k W W 2} {r : ℤ} (hf : f∈gradedC k G 2 r)
    {a b : W} {i j : ℤ} (ha : a∈G i) (hb : b∈G j) :
    τ (eval2 k f a b)=(-1:k)^r • eval2 k f (τ a) (τ b) := by
  rw [ht _ _ (graded2 k hf ha hb),ht i a ha,ht j b hb,e2_smul0,e2_smul1]
  simp only [smul_smul]
  have hn : (-1:k)≠0 := neg_ne_zero.mpr one_ne_zero
  rw [zpow_add₀ hn,zpow_add₀ hn]
  congr 1
  ring

theorem D2_graded {G : ℤ → Submodule k W} {τ : W →ₗ[k] W} (ht : Parity k G τ)
    {m h : ML k W W 2} (hm : m∈gradedC k G 2 1) (hh : h∈gradedC k G 2 0) :
    D2raw k τ m h∈gradedC k G 3 1 := by
  intro d x hx
  rw [← eta3 x]
  change eval3 k (D2raw k τ m h) (x 0) (x 1) (x 2) ∈ G ((∑ i,d i)+1)
  rw [D2_eval,Fin.sum_univ_three]
  have h1 := graded2 k hm (graded2 k hh (hx 0) (hx 1)) (hx 2)
  have h2 := graded2 k hm (hx 0) (graded2 k hh (hx 1) (hx 2))
  have h3 := graded2 k hh (graded2 k hm (hx 0) (hx 1)) (hx 2)
  have h4 := graded2 k hh (parity_mem k ht (hx 0)) (graded2 k hm (hx 1) (hx 2))
  have e1 : d 0+d 1+0+d 2+1=d 0+d 1+d 2+1 := by ring
  have e2 : d 0+(d 1+d 2+0)+1=d 0+d 1+d 2+1 := by ring
  have e3 : d 0+d 1+1+d 2+0=d 0+d 1+d 2+1 := by ring
  have e4 : d 0+(d 1+d 2+1)+0=d 0+d 1+d 2+1 := by ring
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  exact (G _).sub_mem ((G _).sub_mem ((G _).add_mem h1 h2) h3) h4

theorem D3_graded {G : ℤ → Submodule k W} {τ : W →ₗ[k] W} (ht : Parity k G τ)
    {m : ML k W W 2} {h : ML k W W 3} (hm : m∈gradedC k G 2 1) (hh : h∈gradedC k G 3 1) :
    D3raw k τ m h∈gradedC k G 4 2 := by
  intro d x hx
  rw [← eta4 x]
  change eval4 k (D3raw k τ m h) (x 0) (x 1) (x 2) (x 3) ∈ G ((∑ i,d i)+2)
  rw [D3_eval]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  have t := parity_mem k ht (hx 0)
  have u := parity_mem k ht (hx 1)
  have h1 := graded2 k hm (graded3 k hh (hx 0) (hx 1) (hx 2)) (hx 3)
  have h2 := graded2 k hm t (graded3 k hh (hx 1) (hx 2) (hx 3))
  have h3 := graded3 k hh (graded2 k hm (hx 0) (hx 1)) (hx 2) (hx 3)
  have h4 := graded3 k hh t (graded2 k hm (hx 1) (hx 2)) (hx 3)
  have h5 := graded3 k hh t u (graded2 k hm (hx 2) (hx 3))
  have e1 : d 0+d 1+d 2+1+d 3+1=d 0+(d 1+(d 2+d 3))+2 := by ring
  have e2 : d 0+(d 1+d 2+d 3+1)+1=d 0+(d 1+(d 2+d 3))+2 := by ring
  have e3 : d 0+d 1+1+d 2+d 3+1=d 0+(d 1+(d 2+d 3))+2 := by ring
  have e4 : d 0+(d 1+d 2+1)+d 3+1=d 0+(d 1+(d 2+d 3))+2 := by ring
  have e5 : d 0+d 1+(d 2+d 3+1)+1=d 0+(d 1+(d 2+d 3))+2 := by ring
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5
  exact (G _).add_mem ((G _).add_mem ((G _).add_mem ((G _).add_mem h1 h2) h3) h4) h5

variable {I : Type*}
theorem D2_D3_zero {G : ℤ → Submodule k W} {τ : W →ₗ[k] W} (ht : Parity k G τ)
    (β : Module.Basis I k W) (deg : I → ℤ) (hb : ∀ i, β i∈G (deg i))
    {m h : ML k W W 2} (hm : m∈gradedC k G 2 1) (hh : h∈gradedC k G 2 0)
    (assoc : ∀ a b c, eval2 k m (eval2 k m a b) c +
      eval2 k m (τ a) (eval2 k m b c)=0) :
    D3raw k τ m (D2raw k τ m h)=0 := by
  apply Module.Basis.ext_multilinear (fun _=>β)
  intro p
  rw [← eta4 (fun i=>β (p i))]
  change eval4 k (D3raw k τ m (D2raw k τ m h))
    (β (p 0)) (β (p 1)) (β (p 2)) (β (p 3))=0
  apply D2_D3_at k τ m h assoc
  · have eq := parity_binary k ht hm (hb (p 0)) (hb (p 1))
    simpa using eq
  · have eq := parity_binary k ht hh (hb (p 0)) (hb (p 1))
    simpa using eq

/-- The actual graded cycle space: degree-one ternary cochains whose true
insertion coboundary is zero. This is the usual kernel inside the graded subspace. -/
def cycles (G : ℤ → Submodule k W) (τ : W →ₗ[k] W) (m : ML k W W 2) :
    Submodule k (ML k W W 3) :=
  gradedC k G 3 1 ⊓ LinearMap.ker (D3lin k τ m)

/-- The usual graded coboundary with values genuinely in the kernel. -/
def intoCycles (G : ℤ → Submodule k W) (τ : W →ₗ[k] W) (m : ML k W W 2)
    (ht : Parity k G τ) (β : Module.Basis I k W) (deg : I → ℤ) (hb : ∀ i, β i∈G (deg i))
    (hm : m∈gradedC k G 2 1)
    (assoc : ∀ a b c, eval2 k m (eval2 k m a b) c + eval2 k m (τ a) (eval2 k m b c)=0) :
    gradedC k G 2 0 →ₗ[k] cycles k G τ m where
  toFun h := ⟨D2raw k τ m h.val,
    ⟨D2_graded k ht hm h.property,D2_D3_zero k ht β deg hb hm h.property assoc⟩⟩
  map_add' h h' := Subtype.ext ((D2lin k τ m).map_add h.val h'.val)
  map_smul' r h := Subtype.ext ((D2lin k τ m).map_smul r h.val)

def boundaries (G : ℤ → Submodule k W) (τ : W →ₗ[k] W) (m : ML k W W 2)
    (ht : Parity k G τ) (β : Module.Basis I k W) (deg : I → ℤ) (hb : ∀ i, β i∈G (deg i))
    (hm : m∈gradedC k G 2 1)
    (assoc : ∀ a b c, eval2 k m (eval2 k m a b) c + eval2 k m (τ a) (eval2 k m b c)=0) :
    Submodule k (cycles k G τ m) :=
  LinearMap.range (intoCycles k G τ m ht β deg hb hm assoc)

/-- The actual source Hochschild classes in the specified degree, explicitly
implemented as the kernel/image quotient of actual multilinear maps. -/
def Hochschild (G : ℤ → Submodule k W) (τ : W →ₗ[k] W) (m : ML k W W 2)
    (ht : Parity k G τ) (β : Module.Basis I k W) (deg : I → ℤ) (hb : ∀ i, β i∈G (deg i))
    (hm : m∈gradedC k G 2 1)
    (assoc : ∀ a b c, eval2 k m (eval2 k m a b) c + eval2 k m (τ a) (eval2 k m b c)=0) :=
  @HasQuotient.Quotient (↥(cycles k G τ m)) (Submodule k ↥(cycles k G τ m))
    (@Submodule.hasQuotient k (cycles k G τ m) _ _ _) (boundaries k G τ m ht β deg hb hm assoc)

/-- Genuine quotient equality from a true signed Hochschild boundary. -/
theorem same_class (G : ℤ → Submodule k W) (τ : W →ₗ[k] W) (m : ML k W W 2)
    (ht : Parity k G τ) (β : Module.Basis I k W) (deg : I → ℤ) (hb : ∀ i, β i∈G (deg i))
    (hm : m∈gradedC k G 2 1)
    (assoc : ∀ a b c, eval2 k m (eval2 k m a b) c + eval2 k m (τ a) (eval2 k m b c)=0)
    (c c' : cycles k G τ m) (h : gradedC k G 2 0)
    (e : c'.val-c.val= -D2raw k τ m h.val) :
    (Submodule.Quotient.mk c' : Hochschild k G τ m ht β deg hb hm assoc)=
    Submodule.Quotient.mk c := by
  apply (Submodule.Quotient.eq _).mpr
  change c'-c∈LinearMap.range (intoCycles k G τ m ht β deg hb hm assoc)
  refine ⟨-h,?_⟩
  apply Subtype.ext
  change D2raw k τ m (-h.val)=c'.val-c.val
  rw [e]
  exact (D2lin k τ m).map_neg _

/-- Minimality means the linear differential is zero: the actual cycles are top,
and the boundaries bottom. Linear cohomology is therefore the genuine quotient by zero. -/
abbrev MinimalH (W : Type v) [AddCommGroup W] [Module k W] := W ⧸ (⊥ : Submodule k W)
def minimalHEquiv : MinimalH k W ≃ₗ[k] W :=
  (⊥ : Submodule k W).quotEquivOfEqBot rfl

theorem minimal_linear_cycles : LinearMap.ker (0 : W →ₗ[k] W)=⊤ := LinearMap.ker_zero
theorem minimal_linear_boundaries : LinearMap.range (0 : W →ₗ[k] W)=⊥ := LinearMap.range_zero

def onMinimalH (f : Ops k W V) : MinimalH k W →ₗ[k] MinimalH k V :=
  (minimalHEquiv k).symm.toLinearMap.comp ((first k f).comp (minimalHEquiv k).toLinearMap)

theorem first_bijective_of_cohomology (f : Ops k W V)
    (h : Function.Bijective (onMinimalH k f)) : Function.Bijective (first k f) := by
  constructor
  · intro a c heq
    have hh : onMinimalH k f ((minimalHEquiv k).symm a) =
        onMinimalH k f ((minimalHEquiv k).symm c) := by
      simp [onMinimalH,heq]
    exact (minimalHEquiv k).symm.injective (h.1 hh)
  · intro a
    obtain ⟨c,hc⟩ := h.2 ((minimalHEquiv k).symm a)
    refine ⟨minimalHEquiv k c,?_⟩
    exact (minimalHEquiv k).symm.injective (by simpa [onMinimalH] using hc)

def linearIdentification (f : Ops k W V) (h : Function.Bijective (onMinimalH k f)) : W ≃ₗ[k] V :=
  LinearEquiv.ofBijective (first k f) (first_bijective_of_cohomology k f h)

@[simp] theorem linearIdentification_apply (f : Ops k W V) (h : Function.Bijective (onMinimalH k f)) (a : W) :
    linearIdentification k f h a=first k f a := rfl

/-- Transport output and all inputs by the true linear isomorphism, rather than
presuming that it is the identity. -/
def pull (e : W ≃ₗ[k] V) {n : ℕ} (f : ML k V V n) : ML k W W n :=
  e.symm.toLinearMap.compMultilinearMap (f.compLinearMap fun _ => e.toLinearMap)

def pullF2 (e : W ≃ₗ[k] V) (f : ML k W V 2) : ML k W W 2 :=
  e.symm.toLinearMap.compMultilinearMap f

theorem pull_eval (e : W ≃ₗ[k] V) {n : ℕ} (f : ML k V V n) (x : Fin n → W) :
    pull k e f x=e.symm (f (fun i => e (x i))) := rfl

@[simp] theorem pull_eval2 (e : W ≃ₗ[k] V) (f : ML k V V 2) (a b : W) :
    eval2 k (pull k e f) a b=e.symm (eval2 k f (e a) (e b)) := by
  change pull k e f ![a,b]=_
  rw [pull_eval]
  congr 1
  congr 1
  funext i; fin_cases i <;> rfl

@[simp] theorem pull_eval3 (e : W ≃ₗ[k] V) (f : ML k V V 3) (a b c : W) :
    eval3 k (pull k e f) a b c=e.symm (eval3 k f (e a) (e b) (e c)) := by
  change pull k e f ![a,b,c]=_
  rw [pull_eval]
  congr 1
  congr 1
  funext i; fin_cases i <;> rfl

@[simp] theorem pull_eval4 (e : W ≃ₗ[k] V) (f : ML k V V 4) (a b c d : W) :
    eval4 k (pull k e f) a b c d=e.symm (eval4 k f (e a) (e b) (e c) (e d)) := by
  change pull k e f ![a,b,c,d]=_
  rw [pull_eval]
  congr 1
  congr 1
  funext i; fin_cases i <;> rfl

@[simp] theorem pull_zero (e : W ≃ₗ[k] V) (n : ℕ) : pull k e (0 : ML k V V n)=0 := by
  ext x
  simp only [pull_eval,MultilinearMap.zero_apply,map_zero]

/-- Actual cochain transport is a linear equivalence on multilinear maps. -/
def pullEquiv (e : W ≃ₗ[k] V) (n : ℕ) : ML k V V n ≃ₗ[k] ML k W W n where
  toFun := pull k e
  invFun := pull k e.symm
  left_inv f := by ext x; simp [pull_eval]
  right_inv f := by ext x; simp [pull_eval]
  map_add' f g := by ext x; simp [pull_eval,map_add]
  map_smul' r f := by ext x; simp [pull_eval,map_smul]

/-- The transported map has precisely the same homogeneous degree. -/
theorem pull_graded (G : ℤ → Submodule k W) (G' : ℤ → Submodule k V)
    (e : W ≃ₗ[k] V)
    (ef : ∀ i a, a∈G i → e a∈G' i) (eg : ∀ i a, a∈G' i → e.symm a∈G i)
    {n : ℕ} {r : ℤ} {f : ML k V V n} (hf : f∈gradedC k G' n r) :
    pull k e f∈gradedC k G n r := by
  intro d x hx
  rw [pull_eval]
  exact eg _ _ (hf d _ (fun i=>ef _ _ (hx i)))

/-- The linear identification transports both actual graded cochain spaces. -/
def pullGradedEquiv (G : ℤ → Submodule k W) (G' : ℤ → Submodule k V)
    (e : W ≃ₗ[k] V)
    (ef : ∀ i a, a∈G i → e a∈G' i) (eg : ∀ i a, a∈G' i → e.symm a∈G i)
    (n : ℕ) (r : ℤ) : gradedC k G' n r ≃ₗ[k] gradedC k G n r where
  toFun f := ⟨pull k e f.val,pull_graded k G G' e ef eg f.property⟩
  invFun f := ⟨pull k e.symm f.val,pull_graded k G' G e.symm eg ef f.property⟩
  left_inv f := Subtype.ext ((pullEquiv k e n).left_inv f.val)
  right_inv f := Subtype.ext ((pullEquiv k e n).right_inv f.val)
  map_add' f g := Subtype.ext ((pullEquiv k e n).map_add f.val g.val)
  map_smul' r f := Subtype.ext ((pullEquiv k e n).map_smul r f.val)

/-- Homogeneous linear transport commutes with the true parity maps. -/
theorem parity_transport (G : ℤ → Submodule k W) (G' : ℤ → Submodule k V)
    (τ : W →ₗ[k] W) (σ : V →ₗ[k] V) (e : W ≃ₗ[k] V)
    (ht : Parity k G τ) (ht' : Parity k G' σ)
    (ef : ∀ i a, a∈G i → e a∈G' i)
    (β : Module.Basis I k W) (deg : I → ℤ) (hb : ∀ i, β i∈G (deg i)) :
    ∀ a, σ (e a)=e (τ a) := by
  have hh : σ.comp e.toLinearMap=e.toLinearMap.comp τ := by
    apply β.ext
    intro i
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [ht' _ _ (ef _ _ (hb i)),ht _ _ (hb i),map_smul]
  exact fun a => LinearMap.congr_fun hh a

/-- Actual signed insertion coboundaries commute with this degree-zero
coordinate transport, on both arities needed for the kernel/image quotient. -/
theorem D2_pull (τ : W →ₗ[k] W) (σ : V →ₗ[k] V) (e : W ≃ₗ[k] V)
    (hp : ∀ a, σ (e a)=e (τ a)) (m h : ML k V V 2) :
    pull k e (D2raw k σ m h)=D2raw k τ (pull k e m) (pull k e h) := by
  apply MultilinearMap.ext
  intro x
  rw [← eta3 x]
  change eval3 k (pull k e (D2raw k σ m h)) (x 0) (x 1) (x 2) =
      eval3 k (D2raw k τ (pull k e m) (pull k e h)) (x 0) (x 1) (x 2)
  simp only [pull_eval3,D2_eval,pull_eval2,LinearEquiv.apply_symm_apply,hp,map_add,map_sub]

theorem D3_pull (τ : W →ₗ[k] W) (σ : V →ₗ[k] V) (e : W ≃ₗ[k] V)
    (hp : ∀ a, σ (e a)=e (τ a)) (m : ML k V V 2) (h : ML k V V 3) :
    pull k e (D3raw k σ m h)=D3raw k τ (pull k e m) (pull k e h) := by
  apply MultilinearMap.ext
  intro x
  rw [← eta4 x]
  change eval4 k (pull k e (D3raw k σ m h)) (x 0) (x 1) (x 2) (x 3) =
      eval4 k (D3raw k τ (pull k e m) (pull k e h)) (x 0) (x 1) (x 2) (x 3)
  simp only [pull_eval4,D3_eval,pull_eval2,pull_eval3,LinearEquiv.apply_symm_apply,hp,map_add]

/-- In arity two the transported multiplication really equals the original,
as genuine multilinear maps and therefore on genuine tensor powers. -/
theorem binary_transport (τ : W →ₗ[k] W) (σ : V →ₗ[k] V) (f : Ops k W V)
    (b : Ops k W W) (b' : Ops k V V) (h : b 1=0) (h' : b' 1=0)
    (hm : (F k f).comp (B k τ b)=(B k σ b').comp (F k f))
    (e : W ≃ₗ[k] V) (he : e.toLinearMap=first k f) :
    pull k e (b' 2)=b 2 := by
  apply MultilinearMap.ext
  intro x
  rw [← eta2 x]
  change eval2 k (pull k e (b' 2)) (x 0) (x 1)=eval2 k (b 2) (x 0) (x 1)
  rw [pull_eval2]
  have hh := binary_compare k τ σ f b b' h h' hm (x 0) (x 1)
  rw [← he] at hh
  exact (congrArg e.symm hh).symm.trans (e.symm_apply_apply _)

/-- Comparing genuine arity-three projections after the binary identification
gives precisely minus the actual Hochschild boundary of the transported F₂. -/
theorem ternary_transport (τ : W →ₗ[k] W) (σ : V →ₗ[k] V) (f : Ops k W V)
    (b : Ops k W W) (b' : Ops k V V) (h : b 1=0) (h' : b' 1=0)
    (hm : (F k f).comp (B k τ b)=(B k σ b').comp (F k f))
    (e : W ≃ₗ[k] V) (he : e.toLinearMap=first k f) :
    pull k e (b' 3)-b 3= -D2raw k τ (b 2) (pullF2 k e (f 2)) := by
  apply MultilinearMap.ext
  intro x
  rw [← eta3 x]
  change eval3 k (pull k e (b' 3)-b 3) (x 0) (x 1) (x 2)=_
  simp only [MultilinearMap.sub_apply,MultilinearMap.neg_apply,pull_eval3,D2_eval]
  have hb := binary_transport k τ σ f b b' h h' hm e he
  have hh := ternary_compare k τ σ f b b' h h' hm (x 0) (x 1) (x 2)
  rw [← he] at hh
  have hh' := congrArg e.symm hh
  simp only [map_add,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at hh'
  have eq1 (u v : W) : eval2 k (b 2) u v=e.symm (eval2 k (b' 2) (e u) (e v)) := by
    rw [← hb,pull_eval2]
  have hh1 : eval2 k (b 2) (eval2 k (pullF2 k e (f 2)) (x 0) (x 1)) (x 2)=
      e.symm (eval2 k (b' 2) (eval2 k (f 2) (x 0) (x 1)) (e (x 2))) := by
    rw [eq1]
    change e.symm (eval2 k (b' 2) (e (e.symm (eval2 k (f 2) (x 0) (x 1)))) (e (x 2)))=_
    rw [LinearEquiv.apply_symm_apply]
  have hh2 : eval2 k (b 2) (x 0) (eval2 k (pullF2 k e (f 2)) (x 1) (x 2))=
      e.symm (eval2 k (b' 2) (e (x 0)) (eval2 k (f 2) (x 1) (x 2))) := by
    rw [eq1]
    change e.symm (eval2 k (b' 2) (e (x 0)) (e (e.symm (eval2 k (f 2) (x 1) (x 2)))))=_
    rw [LinearEquiv.apply_symm_apply]
  rw [hh1,hh2]
  change e.symm (eval3 k (b' 3) (e (x 0)) (e (x 1)) (e (x 2))) -
      eval3 k (b 3) (x 0) (x 1) (x 2)=_
  -- The remaining two terms are exactly the output transport of F₂.
  change _= -(e.symm (eval2 k (b' 2) (eval2 k (f 2) (x 0) (x 1)) (e (x 2))) +
      e.symm (eval2 k (b' 2) (e (x 0)) (eval2 k (f 2) (x 1) (x 2))) -
      e.symm (eval2 k (f 2) (eval2 k (b 2) (x 0) (x 1)) (x 2)) -
      e.symm (eval2 k (f 2) (τ (x 0)) (eval2 k (b 2) (x 1) (x 2))))
  calc
    _ = (e.symm (eval3 k (b' 3) (e (x 0)) (e (x 1)) (e (x 2))) +
          e.symm (eval2 k (b' 2) (eval2 k (f 2) (x 0) (x 1)) (e (x 2))) +
          e.symm (eval2 k (b' 2) (e (x 0)) (eval2 k (f 2) (x 1) (x 2)))) -
        (eval3 k (b 3) (x 0) (x 1) (x 2) +
          e.symm (eval2 k (b' 2) (eval2 k (f 2) (x 0) (x 1)) (e (x 2))) +
          e.symm (eval2 k (b' 2) (e (x 0)) (eval2 k (f 2) (x 1) (x 2)))) := by abel
    _ = _ := by rw [← hh']; abel

/-- The degree-zero ternary comparison uses a genuinely transported F₂
of degree zero. -/
def GradedBetween (G : ℤ → Submodule k W) (G' : ℤ → Submodule k V)
    {n : ℕ} (r : ℤ) (f : ML k W V n) : Prop :=
  ∀ (d : Fin n → ℤ) (x : Fin n → W), (∀ i, x i∈G (d i)) → f x∈G' ((∑ i,d i)+r)

theorem pullF2_graded (G : ℤ → Submodule k W) (G' : ℤ → Submodule k V)
    (e : W ≃ₗ[k] V) (eg : ∀ i a, a∈G' i → e.symm a∈G i)
    (f : ML k W V 2) (hf : GradedBetween k G G' 0 f) :
    pullF2 k e f∈gradedC k G 2 0 := by
  intro d x hx
  exact eg _ _ (hf d x hx)

/-- The source's closed ternary term is genuinely in the actual graded
kernel, by the arity-four projection of the true B² equation. -/
theorem b3_closed (τ : W →ₗ[k] W) (b : Ops k W W) (hb : b 1=0)
    (hs : (B k τ b).comp (B k τ b)=0) : D3raw k τ (b 2) (b 3)=0 := by
  apply MultilinearMap.ext
  intro x
  rw [← eta4 x]
  change eval4 k (D3raw k τ (b 2) (b 3)) (x 0) (x 1) (x 2) (x 3)=0
  rw [D3_eval]
  exact closed_from_square k τ b hb hs _ _ _ _

/-- The transported ternary term is also an actual closed graded cochain
after the binary identification. -/
theorem transported_b3_closed (τ : W →ₗ[k] W) (σ : V →ₗ[k] V)
    (m : ML k W W 2) (b' : Ops k V V) (hb' : b' 1=0)
    (hs' : (B k σ b').comp (B k σ b')=0)
    (e : W ≃ₗ[k] V) (hp : ∀ a, σ (e a)=e (τ a))
    (hm : pull k e (b' 2)=m) :
    D3raw k τ m (pull k e (b' 3))=0 := by
  rw [← hm,← D3_pull k τ σ e hp,b3_closed k σ b' hb' hs',pull_zero]

/-- The two mathematical conclusions of the exact exercise: binary equality
after a true cohomological linear identification and equality of the genuine
kernel/image Hochschild classes of the ternary operations. -/
theorem class_compare (G : ℤ → Submodule k W) (G' : ℤ → Submodule k V)
    (τ : W →ₗ[k] W) (σ : V →ₗ[k] V) (ht : Parity k G τ) (ht' : Parity k G' σ)
    (β : Module.Basis I k W) (deg : I → ℤ) (hβ : ∀ i, β i∈G (deg i))
    (f : Ops k W V) (b : Ops k W W) (b' : Ops k V V)
    (hb : b 1=0) (hb' : b' 1=0)
    (hs : (B k τ b).comp (B k τ b)=0) (hs' : (B k σ b').comp (B k σ b')=0)
    (hm : (F k f).comp (B k τ b)=(B k σ b').comp (F k f))
    (hf : Function.Bijective (onMinimalH k f))
    (ef : ∀ i a, a∈G i → linearIdentification k f hf a∈G' i)
    (eg : ∀ i a, a∈G' i → (linearIdentification k f hf).symm a∈G i)
    (hm2 : b 2∈gradedC k G 2 1) (hm3 : b 3∈gradedC k G 3 1)
    (hm2' : b' 2∈gradedC k G' 2 1) (hm3' : b' 3∈gradedC k G' 3 1)
    (hf2 : GradedBetween k G G' 0 (f 2)) :
    let e := linearIdentification k f hf
    let assoc := assoc_from_square k τ b hb hs
    pull k e (b' 2)=b 2 ∧
      ∃ c c' : cycles k G τ (b 2), c.val=b 3 ∧ c'.val=pull k e (b' 3) ∧
        (Submodule.Quotient.mk c' : Hochschild k G τ (b 2) ht β deg hβ hm2 assoc)=
          Submodule.Quotient.mk c := by
  dsimp only []
  let e := linearIdentification k f hf
  have he : e.toLinearMap=first k f := rfl
  have hp := parity_transport k G G' τ σ e ht ht' ef β deg hβ
  have hbin := binary_transport k τ σ f b b' hb hb' hm e he
  have hter := ternary_transport k τ σ f b b' hb hb' hm e he
  have hcl := b3_closed k τ b hb hs
  have hcl' := transported_b3_closed k τ σ (b 2) b' hb' hs' e hp hbin
  let c : cycles k G τ (b 2) := ⟨b 3,⟨hm3,hcl⟩⟩
  let c' : cycles k G τ (b 2) := ⟨pull k e (b' 3),⟨pull_graded k G G' e ef eg hm3',hcl'⟩⟩
  let h2 : gradedC k G 2 0 := ⟨pullF2 k e (f 2),pullF2_graded k G G' e eg (f 2) hf2⟩
  exact ⟨hbin,c,c',rfl,rfl,same_class k G τ (b 2) ht β deg hβ hm2
    (assoc_from_square k τ b hb hs) c c' h2 hter⟩


section QuotientTransport
variable (G : ℤ → Submodule k W) (G' : ℤ → Submodule k V)
variable (τ : W →ₗ[k] W) (σ : V →ₗ[k] V) (e : W ≃ₗ[k] V)
variable (ef : ∀ i a, a∈G i → e a∈G' i) (eg : ∀ i a, a∈G' i → e.symm a∈G i)
variable (hp : ∀ a, σ (e a)=e (τ a))
variable (m : ML k W W 2) (m' : ML k V V 2) (hbin : pull k e m'=m)

/-- The genuine linear equivalence of the actual graded ternary cocycles. -/
def pullCycles : cycles k G' σ m' ≃ₗ[k] cycles k G τ m where
  toFun c := ⟨pull k e c.val,⟨pull_graded k G G' e ef eg c.property.1,by
    change D3raw k τ m (pull k e c.val)=0
    rw [← hbin,← D3_pull k τ σ e hp]
    rw [show D3raw k σ m' c.val=0 from c.property.2,pull_zero]⟩⟩
  invFun c := ⟨pull k e.symm c.val,⟨pull_graded k G' G e.symm eg ef c.property.1,by
    have hinv : pull k e.symm m=m' := hbin ▸ (pullEquiv k e 2).left_inv m'
    have hp' (a : V) : τ (e.symm a)=e.symm (σ a) := by
      have h := congrArg e.symm (hp (e.symm a))
      simpa using h.symm
    change D3raw k σ m' (pull k e.symm c.val)=0
    rw [← hinv,← D3_pull k σ τ e.symm hp']
    rw [show D3raw k τ m c.val=0 from c.property.2,pull_zero]⟩⟩
  left_inv c := Subtype.ext ((pullEquiv k e 3).left_inv c.val)
  right_inv c := Subtype.ext ((pullEquiv k e 3).right_inv c.val)
  map_add' c d := Subtype.ext ((pullEquiv k e 3).map_add c.val d.val)
  map_smul' r c := Subtype.ext ((pullEquiv k e 3).map_smul r c.val)

variable (ht : Parity k G τ) (ht' : Parity k G' σ)
variable (β : Module.Basis I k W) (deg : I → ℤ) (hb : ∀ i, β i∈G (deg i))
variable {J : Type*} (β' : Module.Basis J k V) (deg' : J → ℤ) (hb' : ∀ i, β' i∈G' (deg' i))
variable (hm : m∈gradedC k G 2 1) (hm' : m'∈gradedC k G' 2 1)
variable (assoc : ∀ a b c, eval2 k m (eval2 k m a b) c + eval2 k m (τ a) (eval2 k m b c)=0)
variable (assoc' : ∀ a b c, eval2 k m' (eval2 k m' a b) c + eval2 k m' (σ a) (eval2 k m' b c)=0)

theorem pull_intoCycles (h : gradedC k G' 2 0) :
    pullCycles k G G' τ σ e ef eg hp m m' hbin
      (intoCycles k G' σ m' ht' β' deg' hb' hm' assoc' h)=
    intoCycles k G τ m ht β deg hb hm assoc (pullGradedEquiv k G G' e ef eg 2 0 h) := by
  apply Subtype.ext
  change pull k e (D2raw k σ m' h.val)= D2raw k τ m (pull k e h.val)
  rw [D2_pull k τ σ e hp,hbin]

/-- Actual image equality under the cochain transport. Thus the transported
cohomology is not a merely abstractly isomorphic quotient. -/
theorem pull_boundaries :
    Submodule.map (pullCycles k G G' τ σ e ef eg hp m m' hbin).toLinearMap
      (boundaries k G' σ m' ht' β' deg' hb' hm' assoc')=
      boundaries k G τ m ht β deg hb hm assoc := by
  ext c
  constructor
  · intro h
    obtain ⟨c',hc',rfl⟩ := Submodule.mem_map.mp h
    obtain ⟨w,hw⟩ := hc'
    exact ⟨pullGradedEquiv k G G' e ef eg 2 0 w,
      (pull_intoCycles k G G' τ σ e ef eg hp m m' hbin ht ht' β deg hb β' deg' hb' hm hm' assoc assoc' w).symm.trans
      (congrArg (pullCycles k G G' τ σ e ef eg hp m m' hbin) hw)⟩
  · intro h
    obtain ⟨h,rfl⟩ := h
    let h' := (pullGradedEquiv k G G' e ef eg 2 0).symm h
    refine Submodule.mem_map.mpr ⟨intoCycles k G' σ m' ht' β' deg' hb' hm' assoc' h',
      ⟨h',rfl⟩,?_⟩
    change pullCycles k G G' τ σ e ef eg hp m m' hbin
      (intoCycles k G' σ m' ht' β' deg' hb' hm' assoc' h')=
      intoCycles k G τ m ht β deg hb hm assoc h
    rw [show pullCycles k G G' τ σ e ef eg hp m m' hbin
          (intoCycles k G' σ m' ht' β' deg' hb' hm' assoc' h') =
        intoCycles k G τ m ht β deg hb hm assoc
          (pullGradedEquiv k G G' e ef eg 2 0 h')
      from pull_intoCycles k G G' τ σ e ef eg hp m m' hbin ht ht' β deg hb β' deg' hb' hm hm' assoc assoc' h']
    rw [show pullGradedEquiv k G G' e ef eg 2 0 h'=h from
      (pullGradedEquiv k G G' e ef eg 2 0).apply_symm_apply h]

/-- The actual induced equivalence of the genuine kernel/image Hochschild quotients. -/
def pullHochschild :=
  @Submodule.Quotient.equiv k (cycles k G' σ m') _ _ _ (cycles k G τ m) _ _
    (boundaries k G' σ m' ht' β' deg' hb' hm' assoc')
    (boundaries k G τ m ht β deg hb hm assoc)
    (pullCycles k G G' τ σ e ef eg hp m m' hbin)
    (pull_boundaries k G G' τ σ e ef eg hp m m' hbin ht ht' β deg hb β' deg' hb' hm hm' assoc assoc')

end QuotientTransport

end
end MathLibrary.HomologicalAlgebra.TransportedHochschildClass
