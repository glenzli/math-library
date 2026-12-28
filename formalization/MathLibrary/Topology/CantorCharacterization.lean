import MathLibrary.Topology.ExactClopenSplitting
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Compactness.Compact

/-!
# Cantor-space characterization by genuine homeomorphism

We use a different coding from the textbook's uniform finite binary
blocks. Enumerate a countable clopen basis and at level n split every
nonempty node into two nonempty clopens respecting the n-th basis cut.
If the cut does not split that node, use the binary split from 161.2.
Thus addresses separate actual points, every binary branch has a point
by compactness, and the preimages of standard cylinders are actual
clopen nodes. Compact-to-Hausdorff then supplies the continuous inverse.
-/

open Set Filter Topology TopologicalSpace
open scoped Function
open MathLibrary.Topology.ExactClopenSplitting

namespace MathLibrary.Topology.CantorCharacterization

theorem cantor_clopen_basis :
    IsTopologicalBasis {U : Set (ℕ → Bool) | IsClopen U} := by
  apply (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).of_isOpen_of_subset
    (fun _ hU => hU.isOpen)
  rintro U ⟨x,n,rfl⟩
  refine ⟨?_,PiNat.isOpen_cylinder (fun _ => Bool) x n⟩
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi (fun _ _ => isClosed_singleton)

theorem cantor_no_isolated (x : ℕ → Bool) : ¬ IsOpen ({x} : Set (ℕ → Bool)) := by
  intro h
  obtain ⟨U,⟨z,n,rfl⟩,hx,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
      (mem_singleton x) h
  let y : ℕ → Bool := Function.update x n (!x n)
  have hy : y ∈ PiNat.cylinder z n := by
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    change Function.update x n (!x n) i = z i
    rw [Function.update_of_ne (Nat.ne_of_lt hi)]
    exact PiNat.mem_cylinder_iff.mp hx i hi
  have he : y = x := hsub hy
  have hn := congrFun he n
  change Function.update x n (!x n) n = x n at hn
  rw [Function.update_self] at hn
  cases hxn : x n <;> simp [hxn] at hn

section Construction

variable {X : Type*} [MetricSpace X] [Nonempty X]
  (hZ : IsTopologicalBasis {U : Set X | IsClopen U})
  (hNo : ∀ x : X, ¬ IsOpen ({x} : Set X))

include hZ in
private theorem exists_basis_sequence [CompactSpace X] :
    ∃ B : ℕ → Set X, (∀ n, IsClopen (B n)) ∧ IsTopologicalBasis (range B) := by
  obtain ⟨S,hSsub,hSc,hSB⟩ := hZ.exists_countable
  have hSn : S.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨U,hU,_,_⟩ := hSB.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨U,hU⟩
  obtain ⟨f,hf⟩ := hSc.exists_surjective hSn
  let B : ℕ → Set X := fun n => (f n).val
  have he : range B = S := by
    apply le_antisymm
    · rintro U ⟨n,rfl⟩
      exact (f n).property
    · intro U hU
      obtain ⟨n,hn⟩ := hf ⟨U,hU⟩
      exact ⟨n,congrArg Subtype.val hn⟩
  exact ⟨B,fun n => hSsub (f n).property,he.symm ▸ hSB⟩

omit [Nonempty X] in
include hZ hNo in
private theorem exists_split_respecting {U B : Set X} (hU : IsClopen U) (hUn : U.Nonempty)
    (hB : IsClopen B) :
    ∃ V : Set X, V ⊆ U ∧ V.Nonempty ∧ IsClopen V ∧
      (U \ V).Nonempty ∧ IsClopen (U \ V) ∧
      (V ⊆ B ∨ V ⊆ Bᶜ) ∧ (U \ V ⊆ B ∨ U \ V ⊆ Bᶜ) := by
  classical
  by_cases h : (U ∩ B).Nonempty ∧ (U \ B).Nonempty
  · refine ⟨U ∩ B,inter_subset_left,h.1,hU.inter hB,?_,hU.diff (hU.inter hB),
      Or.inl inter_subset_right,Or.inr ?_⟩
    · obtain ⟨x,hx,hxn⟩ := h.2
      exact ⟨x,hx,fun hh => hxn hh.2⟩
    · rintro x ⟨hx,hxn⟩ hxB
      exact hxn ⟨hx,hxB⟩
  · obtain ⟨V,hVs,hVn,hVc,hWn,hWc⟩ := exists_clopen_split hZ hNo hU hUn
    have hside : U ⊆ B ∨ U ⊆ Bᶜ := by
      by_cases h' : (U ∩ B).Nonempty
      · left
        intro x hx
        by_contra hn
        exact h ⟨h',⟨x,hx,hn⟩⟩
      · right
        intro x hx hxB
        exact h' ⟨x,hx,hxB⟩
    rcases hside with hUB | hUB
    · exact ⟨V,hVs,hVn,hVc,hWn,hWc,Or.inl (hVs.trans hUB),Or.inl (diff_subset.trans hUB)⟩
    · exact ⟨V,hVs,hVn,hVc,hWn,hWc,Or.inr (hVs.trans hUB),Or.inr (diff_subset.trans hUB)⟩

private abbrev Node (X : Type*) [TopologicalSpace X] := {U : Set X // U.Nonempty ∧ IsClopen U}

variable (B : ℕ → Set X) (hB : ∀ n, IsClopen (B n))

private noncomputable def cut (U : Node X) (n : ℕ) : Set X :=
  Classical.choose (exists_split_respecting hZ hNo U.property.2 U.property.1 (hB n))

omit [Nonempty X] in
private theorem cut_spec (U : Node X) (n : ℕ) :
    cut hZ hNo B hB U n ⊆ U.val ∧ (cut hZ hNo B hB U n).Nonempty ∧
      IsClopen (cut hZ hNo B hB U n) ∧
      (U.val \ cut hZ hNo B hB U n).Nonempty ∧ IsClopen (U.val \ cut hZ hNo B hB U n) ∧
      (cut hZ hNo B hB U n ⊆ B n ∨ cut hZ hNo B hB U n ⊆ (B n)ᶜ) ∧
      (U.val \ cut hZ hNo B hB U n ⊆ B n ∨ U.val \ cut hZ hNo B hB U n ⊆ (B n)ᶜ) :=
  Classical.choose_spec (exists_split_respecting hZ hNo U.property.2 U.property.1 (hB n))

private noncomputable def child (U : Node X) (n : ℕ) : Bool → Node X
  | true => ⟨cut hZ hNo B hB U n,(cut_spec hZ hNo B hB U n).2.1,(cut_spec hZ hNo B hB U n).2.2.1⟩
  | false => ⟨U.val \ cut hZ hNo B hB U n,
      (cut_spec hZ hNo B hB U n).2.2.2.1,(cut_spec hZ hNo B hB U n).2.2.2.2.1⟩

private noncomputable def treeNode : List Bool → Node X
  | [] => ⟨univ,univ_nonempty,isClopen_univ⟩
  | b :: s => child hZ hNo B hB (treeNode s) s.length b

private noncomputable def scheme (s : List Bool) : Set X := (treeNode hZ hNo B hB s).val

private theorem scheme_clopen (s : List Bool) : IsClopen (scheme hZ hNo B hB s) :=
  (treeNode hZ hNo B hB s).property.2

private theorem scheme_nonempty (s : List Bool) : (scheme hZ hNo B hB s).Nonempty :=
  (treeNode hZ hNo B hB s).property.1

private theorem scheme_subset (s : List Bool) (b : Bool) :
    scheme hZ hNo B hB (b::s) ⊆ scheme hZ hNo B hB s := by
  cases b
  · exact diff_subset
  · exact (cut_spec hZ hNo B hB (treeNode hZ hNo B hB s) s.length).1

private theorem scheme_disjoint (s : List Bool) : Pairwise (fun a b =>
    Disjoint (scheme hZ hNo B hB (a::s)) (scheme hZ hNo B hB (b::s))) := by
  intro a b hab
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  · exact Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
  · exact (hab rfl).elim

private theorem scheme_union (s : List Bool) :
    (⋃ b, scheme hZ hNo B hB (b::s)) = scheme hZ hNo B hB s := by
  apply le_antisymm (iUnion_subset (fun b => scheme_subset hZ hNo B hB s b))
  intro x hx
  by_cases hV : x ∈ cut hZ hNo B hB (treeNode hZ hNo B hB s) s.length
  · exact mem_iUnion.mpr ⟨true,hV⟩
  · exact mem_iUnion.mpr ⟨false,⟨hx,hV⟩⟩

private theorem scheme_side (s : List Bool) (b : Bool) :
    scheme hZ hNo B hB (b::s) ⊆ B s.length ∨ scheme hZ hNo B hB (b::s) ⊆ (B s.length)ᶜ := by
  cases b
  · exact (cut_spec hZ hNo B hB (treeNode hZ hNo B hB s) s.length).2.2.2.2.2.2
  · exact (cut_spec hZ hNo B hB (treeNode hZ hNo B hB s) s.length).2.2.2.2.2.1

private theorem point_has_child (x : X) (s : List Bool) (hx : x ∈ scheme hZ hNo B hB s) :
    ∃ b, x ∈ scheme hZ hNo B hB (b :: s) := by
  rw [← scheme_union hZ hNo B hB s] at hx
  exact mem_iUnion.mp hx

private noncomputable def pointDigit (x : X) (s : {s : List Bool // x ∈ scheme hZ hNo B hB s}) : Bool :=
  Classical.choose (point_has_child hZ hNo B hB x s.val s.property)

private theorem pointDigit_mem (x : X) (s : {s : List Bool // x ∈ scheme hZ hNo B hB s}) :
    x ∈ scheme hZ hNo B hB (pointDigit hZ hNo B hB x s :: s.val) :=
  Classical.choose_spec (point_has_child hZ hNo B hB x s.val s.property)

private noncomputable def pointState (x : X) : ℕ → {s : List Bool // x ∈ scheme hZ hNo B hB s}
  | 0 => ⟨[],mem_univ x⟩
  | n+1 => ⟨pointDigit hZ hNo B hB x (pointState x n) :: (pointState x n).val,
      pointDigit_mem hZ hNo B hB x (pointState x n)⟩

private noncomputable def address (x : X) (n : ℕ) : Bool :=
  pointDigit hZ hNo B hB x (pointState hZ hNo B hB x n)

private theorem address_res (x : X) (n : ℕ) :
    PiNat.res (address hZ hNo B hB x) n = (pointState hZ hNo B hB x n).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PiNat.res_succ, ih]
    rfl

private theorem address_mem (x : X) (n : ℕ) :
    x ∈ scheme hZ hNo B hB (PiNat.res (address hZ hNo B hB x) n) := by
  rw [address_res]
  exact (pointState hZ hNo B hB x n).property

private theorem res_eq_of_common_mem (ω τ : ℕ → Bool) (n : ℕ) (x : X)
    (hω : x ∈ scheme hZ hNo B hB (PiNat.res ω n))
    (hτ : x ∈ scheme hZ hNo B hB (PiNat.res τ n)) :
    PiNat.res ω n = PiNat.res τ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PiNat.res_succ] at hω hτ ⊢
    have he := ih (scheme_subset hZ hNo B hB _ _ hω)
      (scheme_subset hZ hNo B hB _ _ hτ)
    have hd : ω n = τ n := by
      by_contra hn
      rw [← he] at hτ
      exact Set.disjoint_left.mp (scheme_disjoint hZ hNo B hB _ hn) hω hτ
    rw [he,hd]
    rfl

private theorem address_preimage_cylinder (ω : ℕ → Bool) (n : ℕ) :
    address hZ hNo B hB ⁻¹' PiNat.cylinder ω n = scheme hZ hNo B hB (PiNat.res ω n) := by
  rw [PiNat.cylinder_eq_res]
  ext x
  change PiNat.res (address hZ hNo B hB x) n = PiNat.res ω n ↔ _
  constructor
  · intro he
    rw [← he]
    exact address_mem hZ hNo B hB x n
  · intro hx
    exact res_eq_of_common_mem hZ hNo B hB _ _ _ _ (address_mem hZ hNo B hB x n) hx

private theorem address_continuous : Continuous (address hZ hNo B hB) := by
  apply (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).continuous_iff.mpr
  rintro _ ⟨ω,n,rfl⟩
  rw [address_preimage_cylinder]
  exact (scheme_clopen hZ hNo B hB _).isOpen

private theorem address_injective (hBB : IsTopologicalBasis (range B)) :
    Function.Injective (address hZ hNo B hB) := by
  intro x y hxy
  by_contra hn
  obtain ⟨U,⟨n,rfl⟩,hx,hsub⟩ :=
    hBB.exists_subset_of_mem_open (show x ∈ ({y} : Set X)ᶜ from by simpa using hn)
      isClosed_singleton.isOpen_compl
  have hy : y ∉ B n := fun hy => (hsub hy) (mem_singleton y)
  have hxnode := address_mem hZ hNo B hB x (n+1)
  have hynode := address_mem hZ hNo B hB y (n+1)
  rw [← hxy] at hynode
  rw [PiNat.res_succ] at hxnode hynode
  have hside := scheme_side hZ hNo B hB (PiNat.res (address hZ hNo B hB x) n) (address hZ hNo B hB x n)
  rw [PiNat.res_length] at hside
  rcases hside with hpos | hneg
  · exact hy (hpos hynode)
  · exact (hneg hxnode) hx

variable [CompactSpace X]

private theorem address_surjective : Function.Surjective (address hZ hNo B hB) := by
  intro ω
  let K : ℕ → Set X := fun n => scheme hZ hNo B hB (PiNat.res ω n)
  have hdec (n : ℕ) : K (n+1) ⊆ K n := by
    change scheme hZ hNo B hB (PiNat.res ω (n+1)) ⊆ _
    rw [PiNat.res_succ]
    exact scheme_subset hZ hNo B hB _ _
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hdec
    (fun n => scheme_nonempty hZ hNo B hB _) ((scheme_clopen hZ hNo B hB _).isClosed.isCompact)
    (fun n => (scheme_clopen hZ hNo B hB _).isClosed)
  refine ⟨x,?_⟩
  ext n
  have he := res_eq_of_common_mem hZ hNo B hB (address hZ hNo B hB x) ω (n+1) x
    (address_mem hZ hNo B hB x (n+1)) (mem_iInter.mp hx (n+1))
  exact PiNat.res_eq_res.mp he (Nat.lt_succ_self _)

/-- Math Workspace anchor: h-47dbeb0de355cbce actual homeomorphism from the original compact metric space
to the standard topological product of binary digits. -/
noncomputable def homeomorphOfBasis : X ≃ₜ (ℕ → Bool) := by
  classical
  let B := Classical.choose (exists_basis_sequence hZ)
  have hB := (Classical.choose_spec (exists_basis_sequence hZ)).1
  have hBB := (Classical.choose_spec (exists_basis_sequence hZ)).2
  let f := address hZ hNo B hB
  exact (Equiv.ofBijective f ⟨address_injective hZ hNo B hB hBB,
    address_surjective hZ hNo B hB⟩).toHomeomorphOfContinuousClosed
    (address_continuous hZ hNo B hB) (address_continuous hZ hNo B hB).isClosedMap

end Construction

variable {X : Type*} [MetricSpace X] [Nonempty X]

/-- Math Workspace anchor: h-47dbeb0de355cbce precise iff in the given metric topology. -/
theorem cantor_characterization :
    Nonempty (X ≃ₜ (ℕ → Bool)) ↔
      CompactSpace X ∧ IsTopologicalBasis {U : Set X | IsClopen U} ∧
        ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm.compactSpace, ?_, ?_⟩
    · apply (cantor_clopen_basis.isInducing e.isInducing).of_isOpen_of_subset (fun _ hU => hU.isOpen)
      rintro _ ⟨U,hU,rfl⟩
      exact hU.preimage e.continuous
    · intro x hx
      have ho := e.isOpenMap _ hx
      rw [Set.image_singleton] at ho
      exact cantor_no_isolated (e x) ho
  · rintro ⟨hc,hZ,hNo⟩
    letI : CompactSpace X := hc
    exact ⟨homeomorphOfBasis hZ hNo⟩

end MathLibrary.Topology.CantorCharacterization
