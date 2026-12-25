import Mathlib.Data.Matrix.Reflection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.FinCases

/-!
# Jordan chains of nilpotent linear maps

A chain is ordered from its nonzero bottom to its top. Its index bound is
written as a successor, so a chain is always nonempty.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra.NilpotentJordanChains

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- 「Jordan 链与链基」. The chain has length d+1. -/
structure JordanChain (N : Module.End F V) (d : ℕ) where
  vec : Fin (d + 1) → V
  bottom_ne_zero : vec 0 ≠ 0
  bottom_maps_to_zero : N (vec 0) = 0
  step : ∀ i : Fin d, N (vec i.succ) = vec i.castSucc

namespace JordanChain

variable {N : Module.End F V} {d : ℕ}

private theorem apply_vec (C : JordanChain N d) (i : Fin (d + 1)) :
    N (C.vec i) =
      if i.val = 0 then 0 else C.vec ⟨i.val - 1, by omega⟩ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using C.bottom_maps_to_zero
  · simpa using C.step j

/-- An iterate kills a coordinate below the required number of steps and otherwise
moves that coordinate this many positions towards the bottom. -/
theorem pow_apply_vec (C : JordanChain N d) (k : ℕ) (i : Fin (d + 1)) :
    (N ^ k) (C.vec i) =
      if k ≤ i.val then C.vec ⟨i.val - k, by omega⟩ else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    by_cases hki : k < i.val
    · rw [if_pos hki.le, C.apply_vec]
      have hs : k + 1 ≤ i.val := hki
      have hstep : i.val - k ≠ 0 := by omega
      rw [if_neg hstep, if_pos hs]
      congr 2
    · have hsucc : ¬ k + 1 ≤ i.val := by omega
      rw [if_neg hsucc]
      by_cases h : k ≤ i.val
      · rw [if_pos h, C.apply_vec, if_pos (show i.val - k = 0 by omega)]
      · rw [if_neg h, map_zero]

theorem pow_top_eq_bottom (C : JordanChain N d) :
    (N ^ d) (C.vec (Fin.last d)) = C.vec 0 := by
  simp [C.pow_apply_vec]

theorem pow_length_annihilates (C : JordanChain N d) (i : Fin (d + 1)) :
    (N ^ (d + 1)) (C.vec i) = 0 := by
  rw [C.pow_apply_vec, if_neg (not_le_of_gt i.isLt)]

/-- Construct the chain from its top. -/
def of_top (top : V) (hzero : (N ^ (d + 1)) top = 0) (hbottom : (N ^ d) top ≠ 0) :
    JordanChain N d where
  vec i := (N ^ (d - i.val)) top
  bottom_ne_zero := by simpa using hbottom
  bottom_maps_to_zero := by simpa [pow_succ', Module.End.mul_apply] using hzero
  step i := by
    change N ((N ^ (d - (i.val + 1))) top) = (N ^ (d - i.val)) top
    have hstep : d - i.val = d - (i.val + 1) + 1 := by omega
    rw [hstep, pow_succ', Module.End.mul_apply]

end JordanChain

/-- The combined vectors of finitely many chains with independent bottoms are
independent. Test a nonzero coefficient at the greatest occupied position. -/
theorem chains_linearIndependent {N : Module.End F V} {ι : Type*} [Fintype ι]
    (last : ι → ℕ) (C : ∀ a, JordanChain N (last a))
    (hbottom : LinearIndependent F (fun a => (C a).vec 0)) :
    LinearIndependent F (fun i : Σ a, Fin (last a + 1) => (C i.1).vec i.2) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  by_contra hi
  let occupied := (Finset.univ.filter fun j => g j ≠ 0).image
    (fun j : Σ a, Fin (last a + 1) => j.2.val)
  have hoccupied : occupied.Nonempty := ⟨i.2.val, Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩⟩
  let k := occupied.max' hoccupied
  have hk : k ∈ occupied := Finset.max'_mem _ _
  obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hk
  have hjn : g j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hz (a : ι) (b : Fin (last a + 1)) (hb : k < b.val) : g ⟨a, b⟩ = 0 := by
    by_contra hne
    exact (not_le_of_gt hb) (Finset.le_max' occupied _
      (Finset.mem_image.mpr ⟨⟨a, b⟩, by simp [hne], rfl⟩))
  let coeff (a : ι) : F := if h : k < last a + 1 then g ⟨a, ⟨k, h⟩⟩ else 0
  have hstep (a : ι) :
      (∑ b : Fin (last a + 1), g ⟨a, b⟩ • (N ^ k) ((C a).vec b)) =
        coeff a • (C a).vec 0 := by
    by_cases ha : k < last a + 1
    · let b : Fin (last a + 1) := ⟨k, ha⟩
      rw [Finset.sum_eq_single b]
      · have hb : (N ^ k) ((C a).vec b) = (C a).vec 0 := by
          simp [JordanChain.pow_apply_vec, b]
        rw [hb]
        rw [show coeff a = g ⟨a, b⟩ by exact dif_pos ha]
      · intro c _ hcb
        have hc : c.val ≠ k := fun h => hcb (Fin.ext h)
        rcases lt_or_gt_of_ne hc with hlt | hgt
        · rw [JordanChain.pow_apply_vec, if_neg (not_le_of_gt hlt), smul_zero]
        · rw [hz a c hgt, zero_smul]
      · simp
    · rw [show coeff a = 0 by exact dif_neg ha, zero_smul]
      apply Finset.sum_eq_zero
      intro b _
      have hb : b.val < k := by omega
      rw [JordanChain.pow_apply_vec, if_neg (not_le_of_gt hb), smul_zero]
  have hsum := congrArg (fun x => (N ^ k) x) hg
  simp only [map_sum, map_smul, map_zero] at hsum
  have hbottom_sum : ∑ a, coeff a • (C a).vec 0 = 0 := by
    simp_rw [← hstep]
    rw [← Fintype.sum_sigma' (fun a b => g ⟨a, b⟩ • (N ^ k) ((C a).vec b))]
    exact hsum
  have hj0 := (Fintype.linearIndependent_iff.mp hbottom coeff hbottom_sum) j.1
  have hjlt : k < last j.1 + 1 := hjk ▸ j.2.isLt
  have heq : (⟨j.1, ⟨k, hjlt⟩⟩ : Σ a, Fin (last a + 1)) = j := by
    cases j with
    | mk a i => exact congrArg (Sigma.mk a) (Fin.ext hjk.symm)
  exact hjn (by simpa only [coeff, dif_pos hjlt, heq] using hj0)

theorem JordanChain.linearIndependent {N : Module.End F V} {d : ℕ} (C : JordanChain N d) :
    LinearIndependent F C.vec := by
  let last : Unit → ℕ := fun _ => d
  let chains : ∀ a, JordanChain N (last a) := fun _ => C
  have hbottom : LinearIndependent F (fun a => (chains a).vec 0) :=
    linearIndependent_unique_iff.mpr C.bottom_ne_zero
  have h := chains_linearIndependent last chains hbottom
  exact h.comp (fun i => ⟨(), i⟩) (fun i j hij =>
    Fin.ext (congrArg (fun p : Σ a, Fin (last a + 1) => p.2.val) hij))

/-- The stage j is the textbook space D_{j+1}, so stage zero is the kernel of N. -/
def chain_bottom_space (N : Module.End F V) (j : ℕ) : Submodule F V :=
  N.ker ⊓ (N ^ j).range

@[simp]
theorem chain_bottom_space_zero (N : Module.End F V) :
    chain_bottom_space N 0 = N.ker := by
  have hr : (1 : Module.End F V).range = ⊤ := by
    exact LinearMap.range_id
  rw [chain_bottom_space, pow_zero, hr, inf_top_eq]

/-- 「可作链底的向量」. A nonzero bottom supports a chain of length j+1 precisely
when it belongs to the kernel and to the range of the jth power. -/
theorem exists_chain_iff_mem_bottom_space (N : Module.End F V) (j : ℕ) (b : V)
    (hb : b ≠ 0) :
    (∃ C : JordanChain N j, C.vec 0 = b) ↔ b ∈ chain_bottom_space N j := by
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C.bottom_maps_to_zero, ⟨C.vec (Fin.last j), C.pow_top_eq_bottom⟩⟩
  · rintro ⟨hbN, top, htop⟩
    have hzero : (N ^ (j + 1)) top = 0 := by
      rw [pow_succ', Module.End.mul_apply, htop]
      exact hbN
    exact ⟨JordanChain.of_top top hzero (htop ▸ hb), by simpa [JordanChain.of_top] using htop⟩

theorem bottom_space_antitone (N : Module.End F V) :
    Antitone (chain_bottom_space N) := by
  intro j k hjk b hb
  obtain ⟨hbN, top, htop⟩ := hb
  refine ⟨hbN, (N ^ (k - j)) top, ?_⟩
  rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hjk]
  exact htop

theorem bottom_space_finrank_add [FiniteDimensional F V] (N : Module.End F V) (j : ℕ) :
    finrank F (chain_bottom_space N j) + finrank F (N ^ j).ker =
      finrank F (N ^ (j + 1)).ker := by
  let K := (N ^ (j + 1)).ker
  let f := (N ^ j).domRestrict K
  have hr : LinearMap.range f = chain_bottom_space N j := by
    ext b
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have hzero : N ((N ^ j) x) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ']
        exact hx
      exact ⟨hzero, ⟨x, rfl⟩⟩
    · rintro ⟨hb, x, rfl⟩
      have hx : x ∈ K := by
        change (N ^ (j + 1)) x = 0
        rw [pow_succ', Module.End.mul_apply]
        exact hb
      exact ⟨⟨x, hx⟩, rfl⟩
  have hker : f.ker.map K.subtype = (N ^ j).ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxK : x ∈ K := by
        change (N ^ (j + 1)) x = 0
        rw [pow_succ', Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
      exact ⟨⟨x, hxK⟩, hx, rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hr] at h
  rw [← hker, Submodule.finrank_map_subtype_eq]
  exact h

theorem bottom_space_finrank [FiniteDimensional F V] (N : Module.End F V) (j : ℕ) :
    finrank F (chain_bottom_space N j) =
      finrank F (N ^ (j + 1)).ker - finrank F (N ^ j).ker := by
  have h := bottom_space_finrank_add N j
  omega

/-- The span of a chain in its ambient space. -/
def JordanChain.space {N : Module.End F V} {d : ℕ} (C : JordanChain N d) : Submodule F V :=
  Submodule.span F (Set.range C.vec)

theorem JordanChain.invariant {N : Module.End F V} {d : ℕ} (C : JordanChain N d) :
    ∀ x ∈ C.space, N x ∈ C.space := by
  change C.space ≤ C.space.comap N
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change N (C.vec i) ∈ C.space
  rw [C.apply_vec]
  split
  · exact C.space.zero_mem
  · exact Submodule.subset_span (Set.mem_range_self _)

/-- The superdiagonal Jordan block with d+1 rows. -/
def jordan_block (F : Type*) [Zero F] [One F] (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  fun i j => if i.val + 1 = j.val then 1 else 0

/-- 「单条链的矩阵」. The given chain, in bottom-to-top order, represents the
restriction by the superdiagonal Jordan block. -/
theorem JordanChain.toMatrix_restrict {N : Module.End F V} {d : ℕ} (C : JordanChain N d) :
    LinearMap.toMatrix (Basis.span C.linearIndependent) (Basis.span C.linearIndependent)
        (N.restrict C.invariant) = jordan_block F d := by
  classical
  let b : Basis (Fin (d + 1)) F C.space := Basis.span C.linearIndependent
  let R : Module.End F C.space := N.restrict C.invariant
  have hb (i : Fin (d + 1)) : (b i : V) = C.vec i :=
    Basis.coe_span_apply C.linearIndependent i
  change LinearMap.toMatrix b b R = jordan_block F d
  ext i j
  rw [LinearMap.toMatrix_apply]
  refine Fin.cases ?_ (fun k => ?_) j
  · have h : R (b 0) = 0 := by
      apply Subtype.ext
      change N (b 0 : V) = 0
      rw [hb, C.bottom_maps_to_zero]
    rw [h, map_zero, Finsupp.zero_apply]
    simp [jordan_block]
  · have h : R (b k.succ) = b k.castSucc := by
      apply Subtype.ext
      change N (b k.succ : V) = (b k.castSucc : V)
      rw [hb, hb, C.step]
    rw [h, Basis.repr_self_apply, jordan_block]
    congr 1
    exact propext (Fin.ext_iff.trans (by simp [eq_comm]))

/-- A family of chains whose concatenated vectors give a basis. -/
structure ChainBasis {ι : Type*} (N : Module.End F V) (last : ι → ℕ) where
  chains : ∀ a, JordanChain N (last a)
  independent : LinearIndependent F (fun i : Σ a, Fin (last a + 1) => (chains i.1).vec i.2)
  spans : Submodule.span F (Set.range (fun i : Σ a, Fin (last a + 1) =>
    (chains i.1).vec i.2)) = ⊤

namespace ChainBasis

variable {N : Module.End F V} {ι : Type*} {last : ι → ℕ}

/-- The ordered chain coordinates, indexed by chain and position in it. -/
noncomputable def basis (B : ChainBasis N last) : Basis (Σ a, Fin (last a + 1)) F V :=
  Basis.mk B.independent B.spans.ge

@[simp]
theorem basis_apply (B : ChainBasis N last) (i : Σ a, Fin (last a + 1)) :
    B.basis i = (B.chains i.1).vec i.2 := by
  simp [basis]

theorem iSup_space_eq_top (B : ChainBasis N last) : (⨆ a, (B.chains a).space) = ⊤ := by
  rw [← B.spans]
  apply le_antisymm
  · refine iSup_le fun a => Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a, i⟩, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, i⟩, rfl⟩
    exact le_iSup (fun a => (B.chains a).space) a (Submodule.subset_span (Set.mem_range_self i))

theorem toMatrix [Fintype ι] [DecidableEq ι] (B : ChainBasis N last)
    (i j : Σ a, Fin (last a + 1)) :
    LinearMap.toMatrix B.basis B.basis N i j =
      if i.1 = j.1 ∧ i.2.val + 1 = j.2.val then 1 else 0 := by
  classical
  rcases j with ⟨a, j⟩
  rw [LinearMap.toMatrix_apply, basis_apply]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [(B.chains a).bottom_maps_to_zero]
  · rw [(B.chains a).step, ← basis_apply B ⟨a, k.castSucc⟩, Basis.repr_self_apply]
    by_cases h : i.1 = a
    · obtain ⟨b, ib⟩ := i
      change b = a at h
      subst b
      have hiff : (⟨a, k.castSucc⟩ : Σ b, Fin (last b + 1)) = ⟨a, ib⟩ ↔
          ib.val + 1 = k.succ.val := by
        simp [Fin.ext_iff, eq_comm]
      simp [hiff]
    · have hne : (⟨a, k.castSucc⟩ : Σ b, Fin (last b + 1)) ≠ i :=
        fun h' => h (congrArg Sigma.fst h').symm
      simp [h, hne]

end ChainBasis

private theorem exists_relative_complement (A B : Submodule F V) (hBA : B ≤ A) :
    ∃ C : Submodule F V, C ⊔ B = A ∧ Disjoint C B := by
  obtain ⟨C, hC⟩ := (B.comap A.subtype).exists_isCompl
  have hB : (B.comap A.subtype).map A.subtype = B := by
    rw [Submodule.map_comap_subtype, inf_of_le_right hBA]
  refine ⟨C.map A.subtype, ?_, ?_⟩
  · rw [← hB, ← Submodule.map_sup, hC.symm.sup_eq_top, Submodule.map_subtype_top]
  · rw [← hB]
    exact Submodule.disjoint_map A.subtype_injective hC.symm.disjoint

private theorem complements_bases_independent [FiniteDimensional F V]
    (D : ℕ → Submodule F V) (hD : Antitone D) (A : ℕ → Submodule F V)
    (hA : ∀ j, A j ⊔ D (j + 1) = D j ∧ Disjoint (A j) (D (j + 1))) (r : ℕ)
    (b : ∀ j : Fin r, Basis (Fin (finrank F (A j.val))) F (A j.val)) :
    LinearIndependent F (fun q : Σ j : Fin r, Fin (finrank F (A j.val)) => (b q.1 q.2 : V)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hsum q => ?_
  by_contra hq
  let used := Finset.univ.filter fun j : Fin r => ∃ i, c ⟨j, i⟩ ≠ 0
  have hused : used.Nonempty := ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, hq⟩⟩
  let j := used.min' hused
  have hj : j ∈ used := Finset.min'_mem _ _
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
  let sums (k : Fin r) : V := ∑ i : Fin (finrank F (A k.val)), c ⟨k, i⟩ • (b k i : V)
  change ∑ x, c x • (b x.1 x.2 : V) = 0 at hsum
  have hr : ∑ k, sums k = 0 := by
    simp only [sums, ← Fintype.sum_sigma' (fun k i => c ⟨k, i⟩ • (b k i : V))]
    exact hsum
  have hmem (k : Fin r) : sums k ∈ A k.val :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b k i).property
  have hother : ∑ k ∈ Finset.univ.erase j, sums k ∈ D (j.val + 1) := by
    apply Submodule.sum_mem
    intro k hk
    have hne := (Finset.mem_erase.mp hk).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : k ∉ used := fun hm => (not_le_of_gt hlt) (Finset.min'_le _ _ hm)
      have hz (i : Fin (finrank F (A k.val))) : c ⟨k, i⟩ = 0 := by
        by_contra hi'
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi'⟩)
      simp [sums, hz]
    · have hle : A k.val ≤ D k.val := (hA k.val).1 ▸ le_sup_left
      exact hD (show j.val + 1 ≤ k.val from hgt) (hle (hmem k))
  have hadd : (∑ k ∈ Finset.univ.erase j, sums k) + sums j = 0 := by
    rwa [Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hzero : sums j = 0 := by
    have hDj : sums j ∈ D (j.val + 1) :=
      (eq_neg_of_add_eq_zero_right hadd).symm ▸ (D (j.val + 1)).neg_mem hother
    exact Submodule.disjoint_def.mp (hA j.val).2 _ (hmem j) hDj
  have hz : ∑ i : Fin (finrank F (A j.val)), c ⟨j, i⟩ • b j i = 0 := by
    apply (A j.val).subtype_injective
    simpa [sums] using hzero
  exact hi (Fintype.linearIndependent_iff.mp (b j).linearIndependent _ hz i)

private theorem weighted_bottom_count (a d k : ℕ → ℕ)
    (ha : ∀ j, a j + d (j + 1) = d j) (hk : ∀ j, d j + k j = k (j + 1)) (r : ℕ) :
    (∑ j ∈ Finset.range r, (j + 1) * a j) + r * d r + k 0 = k r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hweighted : (r + 1) * a r + (r + 1) * d (r + 1) = r * d r + d r := by
      rw [← Nat.mul_add, ha r, Nat.add_mul, one_mul]
    have hstep := hk r
    omega

private noncomputable def chain_basis_from_bottoms [FiniteDimensional F V]
    (N : Module.End F V) (r : ℕ) (hr : N ^ r = 0) (A : ℕ → Submodule F V)
    (hA : ∀ j, A j ⊔ chain_bottom_space N (j + 1) = chain_bottom_space N j ∧
      Disjoint (A j) (chain_bottom_space N (j + 1)))
    (b : ∀ j : Fin r, Basis (Fin (finrank F (A j.val))) F (A j.val))
    (C : ∀ q : Σ j : Fin r, Fin (finrank F (A j.val)), JordanChain N q.1.val)
    (hC : ∀ q, (C q).vec 0 = (b q.1 q.2 : V)) : ChainBasis (ι := Σ j : Fin r, Fin (finrank F (A j.val))) N (fun q => q.1.val) := by
  classical
  let D := chain_bottom_space N
  let a (j : ℕ) := finrank F (A j)
  have hb := complements_bases_independent D (bottom_space_antitone N) A hA r b
  have hCind := chains_linearIndependent (fun q : Σ j : Fin r, Fin (a j.val) => q.1.val) C
    (show LinearIndependent F (fun q => (C q).vec 0) by simpa only [hC] using hb)
  have hcard :
      Fintype.card (Σ q : Σ j : Fin r, Fin (a j.val), Fin (q.1.val + 1)) = finrank F V := by
    have ha (j : ℕ) : a j + finrank F (D (j + 1)) = finrank F (D j) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (A j) (D (j + 1))
      rw [(hA j).1, (hA j).2.eq_bot, finrank_bot, add_zero] at h
      exact h.symm
    have hcount := weighted_bottom_count a (fun j => finrank F (D j))
      (fun j => finrank F (N ^ j).ker) ha (bottom_space_finrank_add N) r
    have hDr : D r = ⊥ := by simp [D, chain_bottom_space, hr]
    have hKr : (N ^ r).ker = ⊤ := by rw [hr, LinearMap.ker_zero]
    have hK0 : (N ^ 0).ker = ⊥ := by exact LinearMap.ker_id
    rw [hDr, finrank_bot, mul_zero, add_zero, hK0, finrank_bot, add_zero,
      hKr, finrank_top] at hcount
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fintype.sum_sigma' (fun (j : Fin r) (_ : Fin (a j.val)) => j.val + 1)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simpa only [Nat.mul_comm] using
      (Fin.sum_univ_eq_sum_range (fun j => (j + 1) * a j) r).trans hcount
  exact ⟨C, hCind, hCind.span_eq_top_of_card_eq_finrank' hcard⟩

/-- 「幂零映射的链分解」. Choose bases of successive complements of the bottom
spaces to construct a chain basis. A zero exponent yields the empty family. -/
theorem exists_chain_basis_of_power_zero [FiniteDimensional F V] (N : Module.End F V)
    (r : ℕ) (hr : N ^ r = 0) : ∃ (a : Fin r → ℕ),
      Nonempty (ChainBasis (ι := Σ j : Fin r, Fin (a j)) N (fun i => i.1.val)) := by
  classical
  let D := chain_bottom_space N
  have hD := bottom_space_antitone N
  choose A hA using fun j : ℕ => exists_relative_complement (D j) (D (j + 1)) (hD (Nat.le_succ j))
  let b (j : Fin r) := Module.finBasis F (A j.val)
  have hb := complements_bases_independent D hD A hA r b
  have hchain (q : Σ j : Fin r, Fin (finrank F (A j.val))) :
      ∃ C : JordanChain N q.1.val, C.vec 0 = (b q.1 q.2 : V) := by
    apply (exists_chain_iff_mem_bottom_space N _ _ (hb.ne_zero q)).2
    have hle : A q.1.val ≤ D q.1.val := (hA q.1.val).1 ▸ le_sup_left
    exact hle (b q.1 q.2).property
  choose C hC using hchain
  exact ⟨fun j => finrank F (A j.val), ⟨chain_basis_from_bottoms N r hr A hA b C hC⟩⟩

namespace ChainBasis

variable {N : Module.End F V} {ι : Type*} {last : ι → ℕ}

theorem space_eq_span_fiber (B : ChainBasis N last) (a : ι) :
    (B.chains a).space = Submodule.span F (B.basis '' {p | p.1 = a}) := by
  unfold JordanChain.space
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨a, i⟩, rfl, B.basis_apply ⟨a, i⟩⟩
  · rintro ⟨⟨b, i⟩, hb, rfl⟩
    change b = a at hb
    subst b
    exact ⟨i, (B.basis_apply ⟨a, i⟩).symm⟩

/-- The chain spans form an internal direct sum in the ambient space. -/
theorem iSupIndep_space (B : ChainBasis N last) : iSupIndep (fun a => (B.chains a).space) := by
  intro a
  change Disjoint (B.chains a).space (⨆ b, ⨆ (_ : b ≠ a), (B.chains b).space)
  rw [B.space_eq_span_fiber]
  refine Disjoint.mono_right (?_ : _ ≤ Submodule.span F (B.basis '' {p | p.1 ≠ a})) ?_
  · refine iSup₂_le fun b hb => ?_
    rw [B.space_eq_span_fiber]
    exact Submodule.span_mono (Set.image_mono (by
      intro p hp
      change p.1 = b at hp
      exact fun hpa => hb (hp.symm.trans hpa)))
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    have hx' := B.basis.mem_span_image.mp hx
    have hy' := B.basis.mem_span_image.mp hy
    apply B.basis.repr.injective
    ext p
    simp only [map_zero, Finsupp.zero_apply]
    by_contra hp
    have hm : p ∈ (B.basis.repr x).support := Finsupp.mem_support_iff.mpr hp
    exact hy' hm (hx' hm)

private theorem sigma_eq_iff {p q : Σ a, Fin (last a + 1)} :
    p = q ↔ p.1 = q.1 ∧ p.2.val = q.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · obtain ⟨a, i⟩ := p
    obtain ⟨b, j⟩ := q
    rintro ⟨h, hij⟩
    change a = b at h
    subst b
    exact congrArg (Sigma.mk a) (Fin.ext hij)

/-- A coordinate of a power of N comes from the coordinate that many positions
higher in the same chain, if the higher position exists. -/
theorem repr_pow (B : ChainBasis N last) (j : ℕ) (x : V) (q : Σ a, Fin (last a + 1)) :
    B.basis.repr ((N ^ j) x) q = if h : q.2.val + j < last q.1 + 1 then
      B.basis.repr x ⟨q.1, ⟨q.2.val + j, h⟩⟩ else 0 := by
  classical
  let f := (B.basis.coord q).comp (N ^ j)
  let g : V →ₗ[F] F := if h : q.2.val + j < last q.1 + 1 then
    B.basis.coord ⟨q.1, ⟨q.2.val + j, h⟩⟩ else 0
  suffices h : f = g by
    have hx : f x = g x := DFunLike.congr_fun h x
    by_cases hq : q.2.val + j < last q.1 + 1
    · rw [dif_pos hq]
      rw [show g = B.basis.coord ⟨q.1, ⟨q.2.val + j, hq⟩⟩ from dif_pos hq] at hx
      exact hx
    · rw [dif_neg hq]
      rw [show g = 0 from dif_neg hq] at hx
      exact hx
  apply B.basis.ext
  intro p
  change B.basis.repr ((N ^ j) (B.basis p)) q = g (B.basis p)
  by_cases hp : j ≤ p.2.val
  · have hL : (N ^ j) (B.basis p) = B.basis ⟨p.1, ⟨p.2.val - j, by omega⟩⟩ := by
      simp only [basis_apply, JordanChain.pow_apply_vec, if_pos hp]
    rw [hL, Basis.repr_self_apply]
    by_cases hq : q.2.val + j < last q.1 + 1
    · rw [show g = B.basis.coord ⟨q.1, ⟨q.2.val + j, hq⟩⟩ from dif_pos hq,
        Basis.coord_apply, Basis.repr_self_apply]
      simp only [sigma_eq_iff]
      congr 1
      apply propext
      change (p.1 = q.1 ∧ p.2.val - j = q.2.val) ↔
        (p.1 = q.1 ∧ p.2.val = q.2.val + j)
      exact and_congr_right (fun _ => by omega)
    · rw [show g = 0 from dif_neg hq, LinearMap.zero_apply, if_neg]
      intro h'
      obtain ⟨h, hpos⟩ := sigma_eq_iff.mp h'
      have hsize : p.2.val < last q.1 + 1 :=
        (congrArg (fun a => last a + 1) h) ▸ p.2.isLt
      change p.2.val - j = q.2.val at hpos
      omega
  · have hL : (N ^ j) (B.basis p) = 0 := by
      simp only [basis_apply, JordanChain.pow_apply_vec, if_neg hp]
    rw [hL, map_zero, Finsupp.zero_apply]
    by_cases hq : q.2.val + j < last q.1 + 1
    · rw [show g = B.basis.coord ⟨q.1, ⟨q.2.val + j, hq⟩⟩ from dif_pos hq,
        Basis.coord_apply, Basis.repr_self_apply, if_neg]
      intro h'
      obtain ⟨_, hpos⟩ := sigma_eq_iff.mp h'
      change p.2.val = q.2.val + j at hpos
      omega
    · rw [show g = 0 from dif_neg hq, LinearMap.zero_apply]

theorem ker_pow_eq_span (B : ChainBasis N last) (j : ℕ) :
    (N ^ j).ker = Submodule.span F (B.basis '' {p | p.2.val < j}) := by
  ext x
  rw [LinearMap.mem_ker, B.basis.mem_span_image]
  constructor
  · intro hx p hp
    by_contra h
    change ¬ p.2.val < j at h
    let q : Σ a, Fin (last a + 1) := ⟨p.1, ⟨p.2.val - j, by omega⟩⟩
    have hq : q.2.val + j < last q.1 + 1 := by
      change p.2.val - j + j < last p.1 + 1
      omega
    have heq : (⟨q.1, ⟨q.2.val + j, hq⟩⟩ : Σ a, Fin (last a + 1)) = p := by
      refine sigma_eq_iff.mpr ⟨rfl, ?_⟩
      change p.2.val - j + j = p.2.val
      omega
    have hz := B.repr_pow j x q
    rw [hx, map_zero, Finsupp.zero_apply, dif_pos hq, heq] at hz
    exact Finsupp.mem_support_iff.mp (show p ∈ (B.basis.repr x).support from hp) hz.symm
  · intro h
    apply B.basis.repr.injective
    ext q
    rw [map_zero, Finsupp.zero_apply, B.repr_pow]
    split
    · rename_i hq
      by_contra hp
      have hmem := Finsupp.mem_support_iff.mpr hp
      have hlt := h hmem
      change q.2.val + j < j at hlt
      omega
    · rfl

theorem range_pow_eq_span (B : ChainBasis N last) (j : ℕ) :
    (N ^ j).range = Submodule.span F (B.basis '' {p | p.2.val + j < last p.1 + 1}) := by
  rw [← Submodule.map_top, ← B.basis.span_eq, Submodule.map_span]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [B.basis_apply, JordanChain.pow_apply_vec]
    split
    · rename_i hp
      let q : Σ a, Fin (last a + 1) := ⟨p.1, ⟨p.2.val - j, by omega⟩⟩
      apply Submodule.subset_span
      refine ⟨q, ?_, B.basis_apply q⟩
      change p.2.val - j + j < last p.1 + 1
      omega
    · exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, hq, rfl⟩
    change q.2.val + j < last q.1 + 1 at hq
    let p : Σ a, Fin (last a + 1) := ⟨q.1, ⟨q.2.val + j, hq⟩⟩
    apply Submodule.subset_span
    refine ⟨B.basis p, Set.mem_range_self p, ?_⟩
    rw [B.basis_apply p, JordanChain.pow_apply_vec, if_pos (show j ≤ p.2.val by dsimp [p]; omega),
      B.basis_apply q]
    congr 1
    apply Fin.ext
    exact Nat.add_sub_cancel _ _

theorem bottom_space_eq_span (B : ChainBasis N last) (j : ℕ) :
    chain_bottom_space N j =
      Submodule.span F (B.basis '' {p | p.2.val = 0 ∧ j < last p.1 + 1}) := by
  ext x
  have hker := B.ker_pow_eq_span 1
  rw [pow_one] at hker
  rw [chain_bottom_space, hker,
    B.range_pow_eq_span, Submodule.mem_inf, B.basis.mem_span_image,
    B.basis.mem_span_image, B.basis.mem_span_image]
  constructor
  · rintro ⟨h₁, h₂⟩ p hp
    have hzero := h₁ hp
    have hsize := h₂ hp
    change p.2.val < 1 at hzero
    change p.2.val + j < last p.1 + 1 at hsize
    exact ⟨by omega, by omega⟩
  · intro h
    constructor
    · intro p hp
      have hz := (h hp).1
      change p.2.val < 1
      omega
    · intro p hp
      obtain ⟨hz, hsize⟩ := h hp
      change p.2.val + j < last p.1 + 1
      omega

theorem finrank_ker_pow [Fintype ι] (B : ChainBasis N last) (j : ℕ) :
    finrank F (N ^ j).ker = ∑ a, min j (last a + 1) := by
  rw [B.ker_pow_eq_span]
  let e : {p : Σ a, Fin (last a + 1) // p.2.val < j} ≃ Σ a, Fin (min j (last a + 1)) :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2.val, lt_min p.2 p.1.2.isLt⟩⟩
      invFun := fun q => ⟨⟨q.1, ⟨q.2.val, lt_of_lt_of_le q.2.isLt (min_le_right _ _)⟩⟩,
        lt_of_lt_of_le q.2.isLt (min_le_left _ _)⟩
      left_inv := fun p => by cases p; rfl
      right_inv := fun q => by cases q; rfl }
  have himage :
      B.basis '' {p | p.2.val < j} =
        Set.range (fun p : {p : Σ a, Fin (last a + 1) // p.2.val < j} => B.basis p.val) := by
    ext x
    exact ⟨fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩, fun ⟨p, h⟩ => ⟨p.val, p.property, h⟩⟩
  have hli : LinearIndependent F
      (fun p : {p : Σ a, Fin (last a + 1) // p.2.val < j} => B.basis p.val) :=
    B.basis.linearIndependent.comp _ Subtype.val_injective
  rw [himage, finrank_span_eq_card hli,
    Fintype.card_congr e, Fintype.card_sigma]
  simp

/-- 「核维数决定块长」. The number of chains at least j+1 long is the
dimension gain between the jth and (j+1)st kernels. -/
theorem count_longer_chains [Fintype ι] (B : ChainBasis N last) (j : ℕ) :
    Fintype.card {a : ι // j < last a + 1} =
      finrank F (N ^ (j + 1)).ker - finrank F (N ^ j).ker := by
  have : FiniteDimensional F V := B.basis.finiteDimensional_of_finite
  rw [← bottom_space_finrank, B.bottom_space_eq_span]
  let e (a : {a : ι // j < last a + 1}) : Σ a, Fin (last a + 1) := ⟨a.val, 0⟩
  have hi : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Sigma.fst h)
  have himage : B.basis '' {p | p.2.val = 0 ∧ j < last p.1 + 1} =
      Set.range (B.basis ∘ e) := by
    ext x
    constructor
    · rintro ⟨⟨a, i⟩, ⟨hi, ha⟩, rfl⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      change B.basis ⟨a, 0⟩ = B.basis ⟨a, i⟩
      exact congrArg B.basis (sigma_eq_iff.mpr ⟨rfl, hi.symm⟩)
    · rintro ⟨a, rfl⟩
      exact ⟨e a, ⟨rfl, a.property⟩, rfl⟩
  rw [himage, finrank_span_eq_card (B.basis.linearIndependent.comp _ hi)]

theorem count_exact_chains [Fintype ι] (B : ChainBasis N last) (j : ℕ) :
    Fintype.card {a : ι // last a = j} =
      (finrank F (N ^ (j + 1)).ker - finrank F (N ^ j).ker) -
        (finrank F (N ^ (j + 2)).ker - finrank F (N ^ (j + 1)).ker) := by
  rw [← B.count_longer_chains (j + 1), ← B.count_longer_chains j]
  let e : {a : ι // j < last a + 1} ≃
      {a : ι // last a = j} ⊕ {a : ι // j + 1 < last a + 1} :=
    { toFun := fun a => if h : last a.val = j then Sum.inl ⟨a.val, h⟩
        else Sum.inr ⟨a.val, by have := a.property; omega⟩
      invFun := Sum.elim (fun a => ⟨a.val, by have := a.property; omega⟩)
        (fun a => ⟨a.val, by have := a.property; omega⟩)
      left_inv := fun a => by
        by_cases h : last a.val = j <;> simp [h]
      right_inv := fun a => by
        cases a with
        | inl a => simp [a.property]
        | inr a =>
          have hne : last a.val ≠ j := by have := a.property; omega
          simp [hne] }
  have h := Fintype.card_congr e
  rw [Fintype.card_sum] at h
  omega

end ChainBasis

private theorem exists_relative_complement_containing (A B : Submodule F V) (hBA : B ≤ A)
    {v : V} (hvA : v ∈ A) (hvB : v ∉ B) :
    ∃ C : Submodule F V, C ⊔ B = A ∧ Disjoint C B ∧ v ∈ C := by
  let L := Submodule.span F {v}
  have hLA : L ≤ A := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvA)
  have hLB : Disjoint L B := (Submodule.disjoint_span_singleton_of_notMem hvB).symm
  obtain ⟨K, hsup, hdis⟩ := exists_relative_complement A (L ⊔ B) (sup_le hLA hBA)
  refine ⟨K ⊔ L, by rw [sup_assoc, hsup], ?_,
    (show L ≤ K ⊔ L from le_sup_right) (Submodule.mem_span_singleton_self v)⟩
  apply Submodule.disjoint_def.mpr
  intro x hx hxB
  obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hx
  have hk' : k ∈ L ⊔ B := by
    have hadd : k + l ∈ L ⊔ B := (show B ≤ L ⊔ B from le_sup_right) hxB
    have hl' : l ∈ L ⊔ B := (show L ≤ L ⊔ B from le_sup_left) hl
    simpa using (L ⊔ B).sub_mem hadd hl'
  have hk0 := Submodule.disjoint_def.mp hdis k hk hk'
  subst k
  rw [zero_add] at hxB ⊢
  exact Submodule.disjoint_def.mp hLB l hl hxB

private theorem exists_finBasis_containing [FiniteDimensional F V] {v : V} (hv : v ≠ 0) :
    ∃ (B : Basis (Fin (finrank F V)) F V) (i : Fin (finrank F V)), B i = v := by
  classical
  have hlin : LinearIndepOn F id ({v} : Set V) := (linearIndepOn_singleton_iff F).mpr hv
  let E := Basis.extend hlin
  letI := FiniteDimensional.fintypeBasisIndex E
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis E).symm
  let i : hlin.extend (Set.subset_univ _) :=
    ⟨v, hlin.subset_extend _ (Set.mem_singleton _)⟩
  exact ⟨E.reindex e, e i, by
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Basis.extend_apply_self hlin i⟩

/-- A specified chain occurs unchanged as one whole chain in a finite chain basis. -/
def JordanChain.OccursAsWholeChain {N : Module.End F V} {d : ℕ} (C : JordanChain N d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (last : ι → ℕ) (B : ChainBasis N last) (a : ι),
    last a = d ∧ HEq (B.chains a) C

theorem ChainBasis.bottom_not_mem_range_pow_length {N : Module.End F V} {ι : Type*}
    {last : ι → ℕ} (B : ChainBasis N last) (a : ι) :
    (B.chains a).vec 0 ∉ (N ^ (last a + 1)).range := by
  rw [B.range_pow_eq_span, ← B.basis_apply ⟨a, 0⟩, B.basis.self_mem_span_image]
  simp

/-- ch11-ex05. A given chain survives intact in a chain basis exactly when its
bottom is outside the image of the power indexed by its length. -/
theorem JordanChain.occurs_iff [FiniteDimensional F V] {N : Module.End F V}
    (hN : IsNilpotent N) {d : ℕ} (C : JordanChain N d) :
    C.OccursAsWholeChain ↔ C.vec 0 ∉ (N ^ (d + 1)).range := by
  classical
  constructor
  · rintro ⟨ι, _, last, B, a, ha, hC⟩
    subst d
    rw [← eq_of_heq hC]
    exact B.bottom_not_mem_range_pow_length a
  · intro hC
    obtain ⟨r, hr⟩ := hN
    have hd : d < r := by
      by_contra h
      have hz := C.pow_top_eq_bottom
      rw [pow_eq_zero_of_le (by omega : r ≤ d) hr, LinearMap.zero_apply] at hz
      exact C.bottom_ne_zero hz.symm
    let D := chain_bottom_space N
    have hD := bottom_space_antitone N
    have hmem : C.vec 0 ∈ D d :=
      (exists_chain_iff_mem_bottom_space N _ _ C.bottom_ne_zero).mp ⟨C, rfl⟩
    have hnot : C.vec 0 ∉ D (d + 1) := fun h => hC h.2
    have hex (j : ℕ) : ∃ A : Submodule F V,
        A ⊔ D (j + 1) = D j ∧ Disjoint A (D (j + 1)) ∧ (j = d → C.vec 0 ∈ A) := by
      by_cases hj : j = d
      · subst j
        obtain ⟨A, hs, hdis, hm⟩ := exists_relative_complement_containing
          (D d) (D (d + 1)) (hD (Nat.le_succ d)) hmem hnot
        exact ⟨A, hs, hdis, fun _ => hm⟩
      · obtain ⟨A, hs, hdis⟩ := exists_relative_complement (D j) (D (j + 1)) (hD (Nat.le_succ j))
        exact ⟨A, hs, hdis, fun h => (hj h).elim⟩
    choose A hA using hex
    let j₀ : Fin r := ⟨d, hd⟩
    have hb (j : Fin r) : ∃ B : Basis (Fin (finrank F (A j.val))) F (A j.val),
        j.val = d → ∃ i, (B i : V) = C.vec 0 := by
      by_cases hj : j.val = d
      · let v : A j.val := ⟨C.vec 0, (hA j.val).2.2 hj⟩
        have hv : v ≠ 0 := fun h => C.bottom_ne_zero (congrArg Subtype.val h)
        obtain ⟨B, i, hi⟩ := exists_finBasis_containing (F := F) hv
        exact ⟨B, fun _ => ⟨i, congrArg Subtype.val hi⟩⟩
      · exact ⟨Module.finBasis F (A j.val), fun h => (hj h).elim⟩
    choose b hb using hb
    obtain ⟨i₀, hi₀⟩ := hb j₀ rfl
    let I := Σ j : Fin r, Fin (finrank F (A j.val))
    let q₀ : I := ⟨j₀, i₀⟩
    have hA' (j : ℕ) : A j ⊔ D (j + 1) = D j ∧ Disjoint (A j) (D (j + 1)) :=
      ⟨(hA j).1, (hA j).2.1⟩
    have hLI := complements_bases_independent D hD A hA' r b
    have hchain (q : I) : ∃ J : JordanChain N q.1.val,
        J.vec 0 = (b q.1 q.2 : V) ∧ (q = q₀ → HEq J C) := by
      by_cases hq : q = q₀
      · subst q
        exact ⟨C, hi₀.symm, fun _ => HEq.rfl⟩
      · have hbottom : (b q.1 q.2 : V) ∈ D q.1.val := by
          have hle : A q.1.val ≤ D q.1.val := (hA q.1.val).1 ▸ le_sup_left
          exact hle (b q.1 q.2).property
        obtain ⟨J, hJ⟩ := (exists_chain_iff_mem_bottom_space N _ _ (hLI.ne_zero q)).mpr hbottom
        exact ⟨J, hJ, fun h => (hq h).elim⟩
    choose J hJ using hchain
    exact ⟨I, inferInstance, fun q => q.1.val,
      chain_basis_from_bottoms N r hr A hA' b J (fun q => (hJ q).1), q₀, rfl, (hJ q₀).2 rfl⟩

theorem JordanChain.longest_chain_occurs [FiniteDimensional F V] {N : Module.End F V}
    (hN : IsNilpotent N) {d : ℕ} (C : JordanChain N d) (hd : d + 1 = nilpotencyClass N) :
    C.OccursAsWholeChain := by
  apply (C.occurs_iff hN).mpr
  have hz : N ^ (d + 1) = 0 := (congrArg (fun j : ℕ => N ^ j) hd).trans (pow_nilpotencyClass hN)
  rw [hz, LinearMap.range_zero, Submodule.mem_bot]
  exact C.bottom_ne_zero


namespace ChainBasis

variable {N : Module.End F V} {ι : Type*} {last : ι → ℕ}

theorem pow_eq_zero_of_length_le (B : ChainBasis N last) {r : ℕ}
    (h : ∀ a, last a + 1 ≤ r) : N ^ r = 0 := by
  apply B.basis.ext
  intro p
  rw [LinearMap.zero_apply, B.basis_apply, JordanChain.pow_apply_vec]
  exact if_neg (not_le_of_gt (lt_of_lt_of_le p.2.isLt (h p.1)))

theorem bottom_space_eq_span_bottoms (B : ChainBasis N last) (j : ℕ) :
    chain_bottom_space N j =
      Submodule.span F (Set.range
        (fun a : {a : ι // j < last a + 1} => (B.chains a.val).vec 0)) := by
  rw [B.bottom_space_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨a, p⟩, ⟨hp, ha⟩, rfl⟩
    have heq : p = 0 := Fin.ext hp
    subst p
    exact ⟨⟨a, ha⟩, (B.basis_apply ⟨a, 0⟩).symm⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨⟨a, 0⟩, ⟨rfl, ha⟩, B.basis_apply ⟨a, 0⟩⟩

end ChainBasis

/-- The block-diagonal shift on a coordinate space indexed by chain and position. -/
noncomputable def coordinate_shift (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (last : ι → ℕ) : Module.End F ((Σ a, Fin (last a + 1)) → F) := by
  classical
  exact Matrix.mulVecLin
    (fun i j : Σ a, Fin (last a + 1) => if i.1 = j.1 ∧ i.2.val + 1 = j.2.val then 1 else 0)

private theorem coordinate_shift_single (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (last : ι → ℕ) (a : ι) (j : Fin (last a + 1)) :
    coordinate_shift F last (Pi.single ⟨a, j⟩ 1) =
      if h : j.val = 0 then 0 else Pi.single ⟨a, ⟨j.val - 1, by omega⟩⟩ 1 := by
  classical
  rw [coordinate_shift, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  ext ⟨b, i⟩
  simp only [Matrix.col_apply]
  by_cases h : j.val = 0
  · simp [h]
  · rw [dif_neg h, Pi.single_apply]
    by_cases hb : b = a
    · subst b
      have heq : (⟨a, i⟩ : Σ a, Fin (last a + 1)) = ⟨a, ⟨j.val - 1, by omega⟩⟩ ↔
          i.val + 1 = j.val := by
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.ext_iff]
        omega
      simp [heq]
    · have hne : (⟨b, i⟩ : Σ a, Fin (last a + 1)) ≠ ⟨a, ⟨j.val - 1, by omega⟩⟩ :=
        fun h => hb (congrArg Sigma.fst h)
      simp [hb, hne]

/-- The standard coordinates of a block-diagonal shift give its chain basis. -/
noncomputable def coordinate_chain_basis (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (last : ι → ℕ) : ChainBasis (coordinate_shift F last) last := by
  classical
  let C (a : ι) : JordanChain (coordinate_shift F last) (last a) := {
    vec := fun i => Pi.single ⟨a, i⟩ 1
    bottom_ne_zero := by
      intro h
      have heq := congrFun h (⟨a, 0⟩ : Σ a, Fin (last a + 1))
      simp at heq
    bottom_maps_to_zero := by rw [coordinate_shift_single, dif_pos (by rfl)]
    step := fun i => by
      rw [coordinate_shift_single, dif_neg (show i.succ.val ≠ 0 from Nat.succ_ne_zero _)]
      congr 2 }
  let B := Pi.basisFun F (Σ a, Fin (last a + 1))
  have hB : (fun p : Σ a, Fin (last a + 1) => (C p.1).vec p.2) = B := by
    funext p
    exact (Pi.basisFun_apply _ _ _).symm
  exact ⟨C, by rw [hB]; exact B.linearIndependent, by rw [hB]; exact B.span_eq⟩

/-- Any specified family of positive block lengths whose sum is n occurs on Fⁿ. -/
theorem exists_with_chain_lengths (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (last : ι → ℕ) (n : ℕ) (hn : (∑ a, (last a + 1)) = n) :
    ∃ N : Module.End F (Fin n → F), Nonempty (ChainBasis N last) := by
  classical
  let I := Σ a, Fin (last a + 1)
  have hcard : Fintype.card I = n := by
    simpa [I, Fintype.card_sigma] using hn
  let e : (I → F) ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.funCongrLeft F F (Fintype.equivFinOfCardEq hcard).symm
  let N := coordinate_shift F last
  let B := coordinate_chain_basis F last
  let C (a : ι) : JordanChain (e.conj N) (last a) := {
    vec := fun i => e ((B.chains a).vec i)
    bottom_ne_zero := fun h => (B.chains a).bottom_ne_zero (e.injective (h.trans e.map_zero.symm))
    bottom_maps_to_zero := by
      have h : N ((B.chains a).vec 0) = 0 := (B.chains a).bottom_maps_to_zero
      simp [LinearEquiv.conj_apply_apply, h]
    step := fun i => by
      have h : N ((B.chains a).vec i.succ) = (B.chains a).vec i.castSucc := (B.chains a).step i
      simp [LinearEquiv.conj_apply_apply, h] }
  have hB : (fun p : I => (C p.1).vec p.2) = B.basis.map e := by
    funext p
    rw [Basis.map_apply, B.basis_apply]
  exact ⟨e.conj N, ⟨⟨C, by rw [hB]; exact (B.basis.map e).linearIndependent,
    by rw [hB]; exact (B.basis.map e).span_eq⟩⟩⟩

/-- ch11-ex01. The rank of a square-zero map sets the number of length-two
blocks, while the remaining dimensions give the length-one blocks. -/
theorem square_zero_block_counts [FiniteDimensional F V] {N : Module.End F V}
    (hN : N ^ 2 = 0) {ι : Type*} [Fintype ι] {last : ι → ℕ} (B : ChainBasis N last) :
    let n := finrank F V
    let s := finrank F N.range
    s ≤ n / 2 ∧ Fintype.card {a : ι // last a = 0} = n - 2 * s ∧
      Fintype.card {a : ι // last a = 1} = s ∧ ∀ a, last a + 1 ≤ 2 := by
  dsimp only
  have hr := LinearMap.finrank_range_add_finrank_ker N
  have hi : N.range ≤ N.ker := by
    rintro _ ⟨x, rfl⟩
    change N (N x) = 0
    rw [← Module.End.mul_apply, ← pow_two, hN, LinearMap.zero_apply]
  have hs := Submodule.finrank_mono hi
  have hk0 : finrank F (N ^ 0).ker = 0 := by
    rw [show (N ^ 0).ker = ⊥ from LinearMap.ker_id, finrank_bot]
  have hk2 (j : ℕ) (hj : 2 ≤ j) : finrank F (N ^ j).ker = finrank F V := by
    rw [pow_eq_zero_of_le hj hN, LinearMap.ker_zero, finrank_top]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [B.count_exact_chains 0, pow_one, hk0, hk2 2 (by decide)]
    omega
  · rw [B.count_exact_chains 1, pow_one, hk2 2 (by decide), hk2 3 (by decide)]
    omega
  · intro a
    by_contra h
    let i : Fin (last a + 1) := ⟨2, by omega⟩
    have hz := (B.chains a).pow_apply_vec 2 i
    have hi : 2 ≤ i.val := le_rfl
    rw [hN, LinearMap.zero_apply, if_pos hi] at hz
    exact (B.chains a).bottom_ne_zero hz.symm

theorem exists_square_zero_rank (F : Type*) [Field F] (n s : ℕ) (hs : s ≤ n / 2) :
    ∃ N : Module.End F (Fin n → F), N ^ 2 = 0 ∧ finrank F N.range = s := by
  let last : Fin s ⊕ Fin (n - 2 * s) → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hsum : (∑ a, (last a + 1)) = n := by
    simp [last, Fintype.sum_sum_type]
    omega
  obtain ⟨N, ⟨B⟩⟩ := exists_with_chain_lengths F last n hsum
  refine ⟨N, B.pow_eq_zero_of_length_le (by intro a; cases a <;> simp [last]), ?_⟩
  have hk := B.finrank_ker_pow 1
  rw [pow_one] at hk
  simp [last] at hk
  have hr := LinearMap.finrank_range_add_finrank_ker N
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  omega

private theorem truncated_weighted_count (a d k : ℕ → ℕ) (r q : ℕ)
    (ha : ∀ j < r, a j + d (j + 1) = d j) (hk : ∀ j < r, d j + k j = k (j + 1)) :
    (∑ j ∈ Finset.range r, min q (j + 1) * a j) + min q r * d r + k 0 = k (min q r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec := ih (fun j hj => ha j (by omega)) (fun j hj => hk j (by omega))
    rw [Finset.sum_range_succ]
    by_cases hq : q ≤ r
    · have hqr : min q r = q := min_eq_left hq
      have hqsucc : min q (r + 1) = q := min_eq_left (by omega)
      rw [hqr] at hrec
      rw [show min q (r + 1) = q from hqsucc]
      have hmul : q * a r + q * d (r + 1) = q * d r := by
        rw [← Nat.mul_add, ha r (by omega)]
      omega
    · have hqr : min q r = r := min_eq_right (by omega)
      have hqsucc : min q (r + 1) = r + 1 := min_eq_right (by omega)
      rw [hqr] at hrec
      rw [show min q (r + 1) = r + 1 from hqsucc]
      have hmul : (r + 1) * a r + (r + 1) * d (r + 1) = r * d r + d r := by
        rw [← Nat.mul_add, ha r (by omega), Nat.add_mul, one_mul]
      have hstep := hk r (by omega)
      omega

/-- ch11-ex03. The adjacent kernel-dimension gains must decrease, and this
condition suffices over every field. Only the values through r+1 are used. -/
theorem kernel_flags_are_realizable (F : Type*) [Field F] (r n : ℕ) (k : ℕ → ℕ)
    (h0 : k 0 = 0) (hr : k r = n) (hr₁ : k (r + 1) = n)
    (hmono : ∀ j ≤ r, k j ≤ k (j + 1)) :
    (∃ N : Module.End F (Fin n → F), N ^ r = 0 ∧
        ∀ j ≤ r + 1, finrank F (N ^ j).ker = k j) ↔
      ∀ j < r, k (j + 2) - k (j + 1) ≤ k (j + 1) - k j := by
  constructor
  · rintro ⟨N, _, h⟩ j hj
    rw [← h j (by omega), ← h (j + 1) (by omega), ← h (j + 2) (by omega)]
    rw [← bottom_space_finrank N (j + 1), ← bottom_space_finrank N j]
    exact Submodule.finrank_mono (bottom_space_antitone N (Nat.le_succ j))
  · intro hd
    classical
    let d (j : ℕ) := k (j + 1) - k j
    let a (j : ℕ) := d j - d (j + 1)
    have ha (j : ℕ) (hj : j < r) : a j + d (j + 1) = d j :=
      Nat.sub_add_cancel (hd j hj)
    have hk (j : ℕ) (hj : j < r) : d j + k j = k (j + 1) :=
      Nat.sub_add_cancel (hmono j hj.le)
    have hdr : d r = 0 := by simp [d, hr, hr₁]
    let last (p : Σ j : Fin r, Fin (a j.val)) := p.1.val
    have hsum (q : ℕ) :
        (∑ p, min q (last p + 1)) = k (min q r) := by
      have h := truncated_weighted_count a d k r q ha hk
      rw [hdr, Nat.mul_zero, add_zero, h0, add_zero] at h
      rw [Fintype.sum_sigma' (fun (j : Fin r) (_ : Fin (a j.val)) => min q (j.val + 1))]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hfin := (Fin.sum_univ_eq_sum_range (fun j => min q (j + 1) * a j) r).trans h
      refine (Finset.sum_congr rfl ?_).trans hfin
      intro j _
      exact Nat.mul_comm _ _
    have hn : ∑ p, (last p + 1) = n := by
      have hmin (p : Σ j : Fin r, Fin (a j.val)) : min r (last p + 1) = last p + 1 :=
        min_eq_right p.1.isLt
      simpa only [hmin, min_self, hr] using hsum r
    obtain ⟨N, ⟨B⟩⟩ := exists_with_chain_lengths F last n hn
    refine ⟨N, B.pow_eq_zero_of_length_le (fun a => a.1.isLt), ?_⟩
    intro j hj
    rw [B.finrank_ker_pow, hsum]
    by_cases hj' : j ≤ r
    · rw [min_eq_left hj']
    · have heq : j = r + 1 := by omega
      rw [heq, min_eq_right (Nat.le_succ r), hr, hr₁]

def good_flag (j : ℕ) : ℕ :=
  if h : j < 6 then (![0, 4, 7, 8, 9, 9] : Fin 6 → ℕ) ⟨j, h⟩ else 9

def bad_flag (j : ℕ) : ℕ :=
  if h : j < 6 then (![0, 3, 6, 7, 9, 9] : Fin 6 → ℕ) ⟨j, h⟩ else 9

def good_flag_last : Fin 4 → ℕ := ![3, 1, 1, 0]

theorem good_flag_realized (F : Type*) [Field F] :
    ∃ N : Module.End F (Fin 9 → F), N ^ 4 = 0 ∧
      Nonempty (ChainBasis N good_flag_last) ∧ ∀ j ≤ 5, finrank F (N ^ j).ker = good_flag j := by
  obtain ⟨N, ⟨B⟩⟩ := exists_with_chain_lengths F good_flag_last 9 (by decide)
  refine ⟨N, B.pow_eq_zero_of_length_le (by intro a; fin_cases a <;> decide), ⟨B⟩, ?_⟩
  intro j hj
  rw [B.finrank_ker_pow]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem bad_flag_not_realized (F : Type*) [Field F] :
    ¬ ∃ N : Module.End F (Fin 9 → F), N ^ 4 = 0 ∧
      ∀ j ≤ 5, finrank F (N ^ j).ker = bad_flag j := by
  rintro ⟨N, _, hk⟩
  have h := Submodule.finrank_mono (bottom_space_antitone N (show 2 ≤ 3 by decide))
  rw [bottom_space_finrank N 3, bottom_space_finrank N 2,
    hk 4 (by decide), hk 3 (by decide), hk 2 (by decide)] at h
  exact (by decide : ¬ (bad_flag 4 - bad_flag 3 ≤ bad_flag 3 - bad_flag 2)) h

namespace JordanChain

variable {N : Module.End F V} {d : ℕ}

/-- ch11-ex04. The original positions 1, 3, 5, ... give the first chain for N². -/
def square_odd_positions (C : JordanChain N d) : JordanChain (N ^ 2) (d / 2) where
  vec i := C.vec ⟨2 * i.val, by have := i.isLt; omega⟩
  bottom_ne_zero := C.bottom_ne_zero
  bottom_maps_to_zero := by
    simp [C.pow_apply_vec]
  step i := by
    change (N ^ 2) (C.vec ⟨2 * (i.val + 1), _⟩) = C.vec ⟨2 * i.val, _⟩
    rw [C.pow_apply_vec, if_pos (show 2 ≤ 2 * (i.val + 1) by omega)]
    congr 2

/-- ch11-ex04. If there is a second position, positions 2, 4, 6, ... give
the other chain for N². -/
def square_even_positions (C : JordanChain N d) (hd : 0 < d) :
    JordanChain (N ^ 2) ((d - 1) / 2) where
  vec i := C.vec ⟨2 * i.val + 1, by have := i.isLt; omega⟩
  bottom_ne_zero := C.linearIndependent.ne_zero ⟨1, by omega⟩
  bottom_maps_to_zero := by
    simp [C.pow_apply_vec]
  step i := by
    change (N ^ 2) (C.vec ⟨2 * (i.val + 1) + 1, _⟩) = C.vec ⟨2 * i.val + 1, _⟩
    rw [C.pow_apply_vec, if_pos (show 2 ≤ 2 * (i.val + 1) + 1 by omega)]
    congr 2

theorem square_positions_cover (C : JordanChain N d) (i : Fin (d + 1)) :
    (∃ j, (C.square_odd_positions).vec j = C.vec i) ∨
      ∃ (hd : 0 < d) (j : Fin ((d - 1) / 2 + 1)), (C.square_even_positions hd).vec j = C.vec i := by
  have hi := i.isLt
  by_cases h : i.val % 2 = 0
  · left
    refine ⟨⟨i.val / 2, by omega⟩, ?_⟩
    apply congrArg C.vec
    apply Fin.ext
    change 2 * (i.val / 2) = i.val
    omega
  · have hd : 0 < d := by omega
    right
    refine ⟨hd, ⟨i.val / 2, by omega⟩, ?_⟩
    apply congrArg C.vec
    apply Fin.ext
    change 2 * (i.val / 2) + 1 = i.val
    omega

theorem square_lengths (d : ℕ) :
    d / 2 + 1 = (d + 2) / 2 ∧ (if d = 0 then 0 else (d - 1) / 2 + 1) = (d + 1) / 2 := by
  split <;> omega

end JordanChain

/-- Parity splitting produces an odd-position chain from each old chain and
an even-position chain from each old chain with at least two vectors. -/
def squared_last {ι : Type*} (last : ι → ℕ) : ι ⊕ {a : ι // 0 < last a} → ℕ
  | Sum.inl a => last a / 2
  | Sum.inr a => (last a.val - 1) / 2

/-- Reindex the old basis by the parity positions to obtain the full chain basis
of the square of the map. -/
noncomputable def ChainBasis.square {N : Module.End F V} {ι : Type*} {last : ι → ℕ}
    (B : ChainBasis N last) : ChainBasis (N ^ 2) (squared_last last) := by
  let J := ι ⊕ {a : ι // 0 < last a}
  let C (a : J) : JordanChain (N ^ 2) (squared_last last a) :=
    match a with
    | Sum.inl a => (B.chains a).square_odd_positions
    | Sum.inr a => (B.chains a.val).square_even_positions a.property
  let p : (Σ a : J, Fin (squared_last last a + 1)) → Σ a, Fin (last a + 1)
    | ⟨Sum.inl a, i⟩ => ⟨a, ⟨2 * i.val, by
        have := i.isLt
        change i.val < last a / 2 + 1 at this
        omega⟩⟩
    | ⟨Sum.inr a, i⟩ => ⟨a.val, ⟨2 * i.val + 1, by
        have := i.isLt
        change i.val < (last a.val - 1) / 2 + 1 at this
        have := a.property
        omega⟩⟩
  have hp : Function.Injective p := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    have he := congrArg Sigma.fst h
    have hv := congrArg (fun q : Σ a, Fin (last a + 1) => q.2.val) h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change a = b at he
        subst b
        change 2 * i.val = 2 * j.val at hv
        exact congrArg (Sigma.mk (Sum.inl a)) (Fin.ext (by omega))
      | inr b =>
        change 2 * i.val = 2 * j.val + 1 at hv
        omega
    | inr a =>
      cases b with
      | inl b =>
        change 2 * i.val + 1 = 2 * j.val at hv
        omega
      | inr b =>
        change a.val = b.val at he
        have hab : a = b := Subtype.ext he
        subst b
        change 2 * i.val + 1 = 2 * j.val + 1 at hv
        exact congrArg (Sigma.mk (Sum.inr a)) (Fin.ext (by omega))
  have hs : Function.Surjective p := by
    rintro ⟨a, i⟩
    have hi := i.isLt
    by_cases h : i.val % 2 = 0
    · refine ⟨⟨Sum.inl a, ⟨i.val / 2, by
        change i.val / 2 < last a / 2 + 1
        omega⟩⟩, ?_⟩
      apply congrArg (Sigma.mk a)
      apply Fin.ext
      change 2 * (i.val / 2) = i.val
      omega
    · have ha : 0 < last a := by omega
      refine ⟨⟨Sum.inr ⟨a, ha⟩, ⟨i.val / 2, by
        change i.val / 2 < (last a - 1) / 2 + 1
        omega⟩⟩, ?_⟩
      apply congrArg (Sigma.mk a)
      apply Fin.ext
      change 2 * (i.val / 2) + 1 = i.val
      omega
  have hC : (fun q : Σ a : J, Fin (squared_last last a + 1) => (C q.1).vec q.2) =
      (fun q : Σ a, Fin (last a + 1) => (B.chains q.1).vec q.2) ∘ p := by
    funext ⟨a, i⟩
    cases a <;> rfl
  refine ⟨C, ?_, ?_⟩
  · rw [hC]
    exact B.independent.comp p hp
  · rw [hC, Set.range_comp, hs.range_eq, Set.image_univ]
    exact B.spans

def squared_example_first_last (i : Bool) : ℕ := if i then 1 else 3

def squared_example_second_last (_ : Bool) : ℕ := 2

private theorem square_rank_two (N : Module.End F (Fin 6 → F)) {last : Bool → ℕ}
    (B : ChainBasis N last) (h : (∑ a, min 2 (last a + 1)) = 4) :
    finrank F (N ^ 2).range = 2 := by
  have hr := LinearMap.finrank_range_add_finrank_ker (N ^ 2)
  rw [B.finrank_ker_pow, h, finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  omega

/-- ch11-ex04. The blocks (4,2) and (3,3) give squares of rank two and index two.
Consequently both squares have blocks (2,2,1,1). -/
theorem squared_examples (F : Type*) [Field F] :
    ∃ A B : Module.End F (Fin 6 → F),
      Nonempty (ChainBasis A squared_example_first_last) ∧
      Nonempty (ChainBasis B squared_example_second_last) ∧
      A ^ 4 = 0 ∧ B ^ 4 = 0 ∧
      finrank F (A ^ 2).range = 2 ∧ finrank F (B ^ 2).range = 2 := by
  obtain ⟨A, ⟨BA⟩⟩ := exists_with_chain_lengths F squared_example_first_last 6 (by decide)
  obtain ⟨B, ⟨BB⟩⟩ := exists_with_chain_lengths F squared_example_second_last 6 (by decide)
  exact ⟨A, B, ⟨BA⟩, ⟨BB⟩, BA.pow_eq_zero_of_length_le (by intro a; cases a <;> decide),
    BB.pow_eq_zero_of_length_le (by intro a; cases a <;> decide), square_rank_two A BA (by decide),
    square_rank_two B BB (by decide)⟩

theorem squared_examples_square_lengths {N : Module.End F (Fin 6 → F)}
    (hpow : N ^ 4 = 0) (hrank : finrank F (N ^ 2).range = 2)
    {ι : Type*} [Fintype ι] {last : ι → ℕ} (B : ChainBasis (N ^ 2) last) :
    N ^ 2 ≠ 0 ∧ Fintype.card {a : ι // last a = 0} = 2 ∧
      Fintype.card {a : ι // last a = 1} = 2 ∧ ∀ a, last a + 1 ≤ 2 := by
  have hn : (N ^ 2) ^ 2 = 0 := by rwa [← pow_mul]
  have hfin : finrank F (Fin 6 → F) = 6 := by simp
  have h := square_zero_block_counts hn B
  dsimp only at h
  rw [hrank, hfin] at h
  refine ⟨?_, h.2⟩
  intro hz
  rw [hz, LinearMap.range_zero, finrank_bot] at hrank
  omega

noncomputable def ChainBasis.of_independent_bottoms [FiniteDimensional F V] {N : Module.End F V}
    {ι : Type*} [Fintype ι] (last : ι → ℕ) (C : ∀ a, JordanChain N (last a))
    (hb : LinearIndependent F (fun a => (C a).vec 0)) (hcard : (∑ a, (last a + 1)) = finrank F V) :
    ChainBasis N last := by
  have li := chains_linearIndependent last C hb
  have hc : Fintype.card (Σ a, Fin (last a + 1)) = finrank F V := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hcard
  exact ⟨C, li, li.span_eq_top_of_card_eq_finrank' hc⟩

section Examples

variable (F : Type*) [Field F]

/-- 「非零的二阶幂零映射」. -/
def plane_map : Module.End F (Fin 2 → F) :=
  LinearMap.pi ![LinearMap.proj 1, 0]

@[simp]
theorem plane_map_apply (x : Fin 2 → F) : plane_map F x = ![x 1, 0] := by
  funext i
  fin_cases i <;> rfl

/-- A chain in the plane may use any first coordinate for its top. -/
def plane_chain (t : F) : JordanChain (plane_map F) 1 where
  vec := ![![1, 0], ![t, 1]]
  bottom_ne_zero h := by
    have he := congrFun h (0 : Fin 2)
    exact one_ne_zero he
  bottom_maps_to_zero := by
    rw [plane_map_apply]
    funext i
    fin_cases i <;> rfl
  step i := by
    fin_cases i
    rw [plane_map_apply]
    rfl

noncomputable def plane_basis (t : F) :
    ChainBasis (ι := Unit) (plane_map F) (fun _ => 1) :=
  ChainBasis.of_independent_bottoms (fun _ => 1) (fun _ => plane_chain F t)
    (linearIndependent_unique_iff.mpr (plane_chain F t).bottom_ne_zero) (by simp)

theorem plane_map_is_nonzero : plane_map F ≠ 0 := by
  intro h
  have he := LinearMap.congr_fun h (![0, 1] : Fin 2 → F)
  rw [plane_map_apply, LinearMap.zero_apply] at he
  exact one_ne_zero (congrFun he (0 : Fin 2))

theorem plane_map_sq_zero : (plane_map F) ^ 2 = 0 := (plane_basis F 0).pow_eq_zero_of_length_le (by simp)

theorem plane_chain_tops_differ :
    (plane_chain F 0).vec 1 ≠ (plane_chain F 1).vec 1 := by
  intro h
  exact zero_ne_one (congrFun h (0 : Fin 2))

/-- 「一条合法的链未必能单独留下」. The line through the first basis vector
is invariant for the shift but no complement to it is invariant. -/
theorem plane_line_invariant_no_invariant_complement :
    let W := Submodule.span F ({![1, 0]} : Set (Fin 2 → F))
    (∀ w ∈ W, plane_map F w ∈ W) ∧
    ¬ ∃ U : Submodule F (Fin 2 → F), IsCompl W U ∧ ∀ u ∈ U, plane_map F u ∈ U := by
  dsimp only
  let W := Submodule.span F ({![1, 0]} : Set (Fin 2 → F))
  have hW : W ≤ (plane_map F).ker := by
    apply Submodule.span_le.mpr
    rintro w hw
    rw [Set.mem_singleton_iff] at hw
    exact hw.symm ▸ (plane_chain F 0).bottom_maps_to_zero
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [LinearMap.mem_ker.mp (hW hw)]
    exact W.zero_mem
  · rintro ⟨U, hU, hNu⟩
    have htop : W ⊔ U = ⊤ := hU.sup_eq_top
    have he₂ : (![(0 : F), 1] : Fin 2 → F) ∈ W ⊔ U := by simp [htop]
    obtain ⟨w, hw, u, hu, hsum⟩ := Submodule.mem_sup.mp he₂
    have hNu' : plane_map F u = ![1, 0] := by
      have h := congrArg (plane_map F) hsum
      simpa only [map_add, LinearMap.mem_ker.mp (hW hw), zero_add, plane_map_apply] using h
    have he : (![(1 : F), 0] : Fin 2 → F) = 0 :=
      Submodule.disjoint_def.mp hU.disjoint _
        (Submodule.subset_span (Set.mem_singleton _)) (hNu' ▸ hNu u hu)
    exact one_ne_zero (congrFun he (0 : Fin 2))

/-- 「两种块长」. The matrix is specified by its coordinate action. -/
def five_map : Module.End F (Fin 5 → F) :=
  let p (i : Fin 5) : (Fin 5 → F) →ₗ[F] F := LinearMap.proj i
  LinearMap.pi ![p 2, p 2 + p 3, p 4, -p 4, 0]

@[simp]
theorem five_map_apply (x : Fin 5 → F) :
    five_map F x = ![x 2, x 2 + x 3, x 4, -x 4, 0] := by
  funext i
  fin_cases i <;> rfl

def five_last : Bool → ℕ
  | false => 2
  | true => 1

def five_long_chain : JordanChain (five_map F) 2 where
  vec := ![![1, 0, 0, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 0, 0, 1]]
  bottom_ne_zero h := by exact one_ne_zero (congrFun h (0 : Fin 5))
  bottom_maps_to_zero := by
    rw [five_map_apply]
    funext i
    fin_cases i <;> simp
  step i := by
    fin_cases i <;> rw [five_map_apply] <;> simp

def five_short_chain (alternate : Bool) : JordanChain (five_map F) 1 where
  vec := if alternate then ![![1, 1, 0, 0, 0], ![0, 0, 1, 0, 0]]
    else ![![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0]]
  bottom_ne_zero := by
    cases alternate <;> intro h <;> exact one_ne_zero (congrFun h (1 : Fin 5))
  bottom_maps_to_zero := by
    cases alternate <;> rw [five_map_apply] <;> funext i <;> fin_cases i <;> simp
  step i := by
    fin_cases i
    cases alternate <;> rw [five_map_apply] <;> simp

def five_chains (alternate : Bool) : (a : Bool) → JordanChain (five_map F) (five_last a)
  | false => five_long_chain F
  | true => five_short_chain F alternate

noncomputable def five_basis (alternate : Bool) :
    ChainBasis (five_map F) five_last := by
  apply ChainBasis.of_independent_bottoms five_last (five_chains F alternate)
  · refine Fintype.linearIndependent_iff.mpr (fun g hg a => ?_)
    have h₀ := congrFun hg (0 : Fin 5)
    have h₁ := congrFun hg (1 : Fin 5)
    cases alternate <;>
      simp [five_chains, five_long_chain, five_short_chain] at h₀ h₁
    · cases a <;> assumption
    · cases a
      · simpa [h₁] using h₀
      · exact h₁
  · rw [finrank_fintype_fun_eq_card]
    decide

/-- The five-dimensional example has kernel dimensions (0, 2, 4, 5, 5, ...). -/
theorem five_ker_finrank (j : ℕ) :
    finrank F ((five_map F) ^ j).ker = min j 3 + min j 2 := by
  rw [(five_basis F false).finrank_ker_pow, Fintype.sum_bool]
  exact Nat.add_comm _ _

theorem five_map_cube_zero : (five_map F) ^ 3 = 0 :=
  (five_basis F false).pow_eq_zero_of_length_le (by intro a; cases a <;> decide)

/-- The exercise specifies this action in the standard basis of F⁶. -/
def six_map : Module.End F (Fin 6 → F) :=
  let p (i : Fin 6) : (Fin 6 → F) →ₗ[F] F := LinearMap.proj i
  LinearMap.pi ![p 3, p 3 + p 4 + p 5, p 4, p 5, 0, 0]

@[simp]
theorem six_map_apply (x : Fin 6 → F) :
    six_map F x = ![x 3, x 3 + x 4 + x 5, x 4, x 5, 0, 0] := by
  funext i
  fin_cases i <;> rfl

def six_last : Fin 3 → ℕ := ![2, 1, 0]

def six_long_chain : JordanChain (six_map F) 2 where
  vec := ![![1, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1]]
  bottom_ne_zero h := by exact one_ne_zero (congrFun h (0 : Fin 6))
  bottom_maps_to_zero := by
    rw [six_map_apply]
    funext i
    fin_cases i <;> simp
  step i := by
    fin_cases i
    all_goals rw [six_map_apply]
    all_goals simp

def six_middle_chain : JordanChain (six_map F) 1 where
  vec := ![![0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0]]
  bottom_ne_zero h := by exact one_ne_zero (congrFun h (1 : Fin 6))
  bottom_maps_to_zero := by
    rw [six_map_apply]
    funext i
    fin_cases i <;> simp
  step i := by
    fin_cases i
    rw [six_map_apply]
    simp

def six_single_chain : JordanChain (six_map F) 0 where
  vec := ![![0, 1, 0, 0, 0, 0]]
  bottom_ne_zero h := by exact one_ne_zero (congrFun h (1 : Fin 6))
  bottom_maps_to_zero := by
    rw [six_map_apply]
    funext i
    fin_cases i <;> simp
  step i := Fin.elim0 i

def six_chains : (a : Fin 3) → JordanChain (six_map F) (six_last a) :=
  Fin.cases (six_long_chain F)
    (Fin.cases (six_middle_chain F) (Fin.cases (six_single_chain F) (fun k => Fin.elim0 k)))

@[simp] theorem six_chains_zero : six_chains F 0 = six_long_chain F := rfl
@[simp] theorem six_chains_one : six_chains F 1 = six_middle_chain F := rfl
@[simp] theorem six_chains_two : six_chains F 2 = six_single_chain F := rfl

/-- ch11-ex02. The specified chain topped by e₆ and the chain consisting of e₂
are members of the same chain basis. -/
noncomputable def six_basis : ChainBasis (six_map F) six_last := by
  apply ChainBasis.of_independent_bottoms six_last (six_chains F)
  · refine Fintype.linearIndependent_iff.mpr (fun g hg a => ?_)
    have h₀ := congrFun hg (0 : Fin 6)
    have h₁ := congrFun hg (1 : Fin 6)
    have h₂ := congrFun hg (2 : Fin 6)
    simp [Fin.sum_univ_three, six_long_chain, six_middle_chain, six_single_chain] at h₀ h₁ h₂
    fin_cases a
    · exact h₀
    · exact h₂
    · simpa [h₀, h₂] using h₁
  · rw [finrank_fintype_fun_eq_card]
    decide

end Examples

section BottomExamples

variable (F : Type*) [Field F]

/-- The three relevant stages of the descending bottom-space sequence in Example 11.9. -/
theorem five_bottom_spaces :
    chain_bottom_space (five_map F) 0 =
        Submodule.span F ({![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]} : Set (Fin 5 → F)) ∧
      chain_bottom_space (five_map F) 1 =
        Submodule.span F ({![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]} : Set (Fin 5 → F)) ∧
      chain_bottom_space (five_map F) 2 =
        Submodule.span F ({![1, 0, 0, 0, 0]} : Set (Fin 5 → F)) := by
  have h (j : ℕ) : chain_bottom_space (five_map F) j = Submodule.span F
      (Set.range fun a : {a : Bool // j < five_last a + 1} => (five_chains F false a.val).vec 0) :=
    (five_basis F false).bottom_space_eq_span_bottoms j
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [h]
  all_goals congr 1
  all_goals ext x
  all_goals simp [Set.mem_range, Subtype.exists, Bool.exists_bool, five_last, five_chains,
    five_long_chain, five_short_chain, eq_comm, or_comm]

theorem five_map_squared_apply (x : Fin 5 → F) :
    (five_map F ^ 2) x = ![x 4, 0, 0, 0, 0] := by
  rw [pow_two, Module.End.mul_apply, five_map_apply, five_map_apply]
  simp

theorem five_bad_bottoms :
    ![(1 : F), 1, 0, 0, 0] ∉ chain_bottom_space (five_map F) 2 ∧
    ![(0 : F), 1, 0, 0, 0] ∉ chain_bottom_space (five_map F) 2 := by
  rw [(five_bottom_spaces F).2.2]
  constructor
  all_goals intro h
  all_goals obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  all_goals have h₁ := congrFun hc (1 : Fin 5)
  all_goals simp at h₁

theorem five_short_chain_spaces_differ :
    (five_short_chain F false).space ≠ (five_short_chain F true).space := by
  intro h
  have hc : ![(0 : F), 0, 1, 0, 0] ∈ (five_short_chain F true).space :=
    Submodule.subset_span ⟨1, rfl⟩
  rw [← h] at hc
  have hvanish : (five_short_chain F false).space ≤
      (LinearMap.proj (R := F) (φ := fun _ : Fin 5 => F) 2).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> rfl
  exact one_ne_zero (hvanish hc)

/-- ch11-ex02. The ordered bottom spaces D₁, D₂, D₃ and D₄. -/
theorem six_bottom_spaces :
    chain_bottom_space (six_map F) 0 =
        Submodule.span F ({![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]} :
          Set (Fin 6 → F)) ∧
      chain_bottom_space (six_map F) 1 =
        Submodule.span F ({![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0]} : Set (Fin 6 → F)) ∧
      chain_bottom_space (six_map F) 2 =
        Submodule.span F ({![1, 1, 0, 0, 0, 0]} : Set (Fin 6 → F)) ∧
      chain_bottom_space (six_map F) 3 = ⊥ := by
  have h (j : ℕ) : chain_bottom_space (six_map F) j = Submodule.span F
      (Set.range fun a : {a : Fin 3 // j < six_last a + 1} => (six_chains F a.val).vec 0) :=
    (six_basis F).bottom_space_eq_span_bottoms j
  have hD₁ : chain_bottom_space (six_map F) 0 =
      Submodule.span F ({![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0]} :
        Set (Fin 6 → F)) := by
    rw [h]
    congr 1
    ext x
    simp [Set.mem_range, Subtype.exists, Fin.exists_fin_succ, six_last,
      six_long_chain, six_middle_chain, six_single_chain, eq_comm, or_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD₁]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      have h₁ : (![(1 : F), 0, 0, 0, 0, 0] : Fin 6 → F) ∈
          Submodule.span F ({![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]} :
            Set (Fin 6 → F)) := Submodule.subset_span (by simp)
      have h₂ : (![(0 : F), 1, 0, 0, 0, 0] : Fin 6 → F) ∈
          Submodule.span F ({![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]} :
            Set (Fin 6 → F)) := Submodule.subset_span (by simp)
      have h₃ : (![(0 : F), 0, 1, 0, 0, 0] : Fin 6 → F) ∈
          Submodule.span F ({![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]} :
            Set (Fin 6 → F)) := Submodule.subset_span (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · simpa [Matrix.cons_add] using Submodule.add_mem _ h₁ h₂
      · simpa [Matrix.cons_add] using Submodule.add_mem _ h₂ h₃
      · exact h₂
    · apply Submodule.span_le.mpr
      intro x hx
      have h₁ : (![(1 : F), 1, 0, 0, 0, 0] : Fin 6 → F) ∈
          Submodule.span F ({![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0]} :
            Set (Fin 6 → F)) := Submodule.subset_span (by simp)
      have h₂ : (![(0 : F), 1, 1, 0, 0, 0] : Fin 6 → F) ∈
          Submodule.span F ({![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0]} :
            Set (Fin 6 → F)) := Submodule.subset_span (by simp)
      have h₃ : (![(0 : F), 1, 0, 0, 0, 0] : Fin 6 → F) ∈
          Submodule.span F ({![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0]} :
            Set (Fin 6 → F)) := Submodule.subset_span (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · have h : ![(1 : F), 0, 0, 0, 0, 0] =
            ![1, 1, 0, 0, 0, 0] - ![0, 1, 0, 0, 0, 0] := by
          ext i
          fin_cases i <;> simp
        rw [h]
        exact Submodule.sub_mem _ h₁ h₃
      · exact h₃
      · have h : ![(0 : F), 0, 1, 0, 0, 0] =
            ![0, 1, 1, 0, 0, 0] - ![0, 1, 0, 0, 0, 0] := by
          ext i
          fin_cases i <;> simp
        rw [h]
        exact Submodule.sub_mem _ h₂ h₃
  · rw [h]
    congr 1
    ext x
    simp [Set.mem_range, Subtype.exists, Fin.exists_fin_succ, six_last,
      six_long_chain, six_middle_chain, eq_comm]
  · rw [h]
    congr 1
    ext x
    simp [Set.mem_range, Subtype.exists, Fin.exists_fin_succ, six_last,
      six_long_chain, eq_comm]
  · rw [h, ← Submodule.span_empty]
    congr 1
    ext x
    simp [Set.mem_range, Subtype.exists, Fin.exists_fin_succ, six_last]

end BottomExamples

/-- The 2 × 2 block of Example 11.4 in its bottom-first order. -/
theorem jordan_block_two (F : Type*) [Field F] :
    jordan_block F 1 = !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordan_block]

/-- The first standard basis vector is a one-vector chain for the plane shift. -/
def plane_single_chain (F : Type*) [Field F] : JordanChain (plane_map F) 0 where
  vec := ![![1, 0]]
  bottom_ne_zero h := one_ne_zero (congrFun h (0 : Fin 2))
  bottom_maps_to_zero := (plane_chain F 0).bottom_maps_to_zero
  step i := Fin.elim0 i

theorem plane_single_chain_does_not_occur (F : Type*) [Field F] :
    ¬ (plane_single_chain F).OccursAsWholeChain := by
  have hN : IsNilpotent (plane_map F) := ⟨2, plane_map_sq_zero F⟩
  rw [(plane_single_chain F).occurs_iff hN]
  intro h
  apply h
  rw [show (plane_map F) ^ ((0 : ℕ) + 1) = plane_map F from pow_one _]
  refine ⟨![0, 1], ?_⟩
  rw [plane_map_apply]
  rfl

theorem five_mem_ker_square_iff (F : Type*) [Field F] (x : Fin 5 → F) :
    x ∈ (five_map F ^ 2).ker ↔ x 4 = 0 := by
  rw [LinearMap.mem_ker, five_map_squared_apply]
  constructor
  · intro h
    exact congrFun h (0 : Fin 5)
  · intro h
    rw [h]
    ext i
    fin_cases i <;> rfl

end MathLibrary.LinearAlgebra.NilpotentJordanChains
