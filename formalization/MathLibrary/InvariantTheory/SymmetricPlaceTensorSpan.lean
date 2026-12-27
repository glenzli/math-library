import MathLibrary.InvariantTheory.FiniteBicommutant
import MathLibrary.InvariantTheory.TensorPowerCommutants
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Perm

open scoped BigOperators TensorProduct

namespace MathLibrary.InvariantTheory

variable {ι K M N : Type*} [Fintype ι] [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private theorem alternatingSupersetSum [DecidableEq ι] (R : Finset ι) :
    (∑ s : Finset ι, if R ⊆ s then (-1 : K) ^ sᶜ.card else 0) =
      if R = Finset.univ then 1 else 0 := by
  let complement : Finset ι ≃ Finset ι :=
    ⟨compl, compl, compl_compl, compl_compl⟩
  calc
    (∑ s : Finset ι, if R ⊆ s then (-1 : K) ^ sᶜ.card else 0) =
        ∑ s : Finset ι, if s ⊆ Rᶜ then (-1 : K) ^ s.card else 0 := by
          apply Fintype.sum_equiv complement
          intro s
          change (if R ⊆ s then (-1 : K) ^ sᶜ.card else 0) =
            (if sᶜ ⊆ Rᶜ then (-1 : K) ^ sᶜ.card else 0)
          simp
    _ = ∑ s ∈ Rᶜ.powerset, (-1 : K) ^ s.card := by
          rw [← Finset.sum_filter]
          congr 1
          ext s
          simp [Finset.mem_powerset]
    _ = ∏ i ∈ Rᶜ, ((-1 : K) + 1) := by
          rw [Finset.prod_add]
          simp [Finset.prod_const]
    _ = if R = Finset.univ then 1 else 0 := by
          rw [Finset.prod_const, neg_add_cancel]
          by_cases h : R = Finset.univ
          · simp [h]
          · have hcard : Rᶜ.card ≠ 0 := by simpa using h
            simp [h, zero_pow hcard]

private theorem multilinearFiniteSumExpand [DecidableEq ι]
    (F : MultilinearMap K (fun _ : ι => M) N) (u : ι → M) (s : Finset ι) :
    F (fun _ => ∑ i ∈ s, u i) =
      ∑ f : ι → ι, if Finset.univ.image f ⊆ s then F (fun i => u (f i)) else 0 := by
  have hsum : (∑ i ∈ s, u i) = ∑ i : ι, if i ∈ s then u i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  simp only [hsum]
  rw [F.map_sum (fun _ i => if i ∈ s then u i else 0)]
  apply Fintype.sum_congr
  intro f
  simp only [Finset.image_subset_iff, Finset.mem_univ, true_implies]
  by_cases hf : ∀ i, f i ∈ s
  · simp [hf]
  · obtain ⟨i, hi⟩ := not_forall.mp hf
    rw [if_neg hf]
    exact F.map_coord_zero i (if_neg hi)

private theorem multilinearPolarization [DecidableEq ι]
    (F : MultilinearMap K (fun _ : ι => M) N) (u : ι → M) :
    (∑ σ : Equiv.Perm ι, F (fun i => u (σ i))) =
      ∑ s : Finset ι, (-1 : K) ^ sᶜ.card • F (fun _ => ∑ i ∈ s, u i) := by
  classical
  symm
  calc
    (∑ s : Finset ι, (-1 : K) ^ sᶜ.card • F (fun _ => ∑ i ∈ s, u i)) =
        ∑ f : ι → ι, (∑ s : Finset ι, if Finset.univ.image f ⊆ s
          then (-1 : K) ^ sᶜ.card else 0) • F (fun i => u (f i)) := by
      simp only [multilinearFiniteSumExpand, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Fintype.sum_congr
      intro f
      rw [Finset.sum_smul]
      simp only [smul_ite, ite_smul, smul_zero, zero_smul]
    _ = ∑ f : ι → ι, if Function.Surjective f then F (fun i => u (f i)) else 0 := by
      apply Fintype.sum_congr
      intro f
      rw [alternatingSupersetSum]
      have h : Finset.univ.image f = Finset.univ ↔ Function.Surjective f := by
        rw [← Finset.univ_subset_iff]
        simp [Finset.subset_iff, Function.Surjective]
      simp [h, ite_smul]
    _ = ∑ σ : Equiv.Perm ι, F (fun i => u (σ i)) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun σ _ => (σ : ι → ι)) ?_ ?_ ?_ ?_
      · intro σ _
        simp [σ.surjective]
      · intro σ _ τ _ h
        exact Equiv.ext (congrFun h)
      · intro f hf
        have hsurj : Function.Surjective f := (Finset.mem_filter.mp hf).2
        let σ := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
        exact ⟨σ, Finset.mem_univ _, rfl⟩
      · intros
        rfl

/-- Math Workspace anchor: h-54fdd17b93e47f42

In characteristic zero, the tensors fixed by every permutation of the tensor positions
are exactly the linear span of the diagonal pure tensors. -/
theorem perm_fixed_iff_mem_span_diagonal_tensors [CharZero K]
    (x : ⨂[K] _ : ι, M) :
    (∀ σ : Equiv.Perm ι, PiTensorProduct.reindex K (fun _ : ι => M) σ x = x) ↔
      x ∈ Submodule.span K (Set.range fun v : M => PiTensorProduct.tprod K (fun _ : ι => v)) := by
  classical
  let S : Submodule K (⨂[K] _ : ι, M) :=
    Submodule.span K (Set.range fun v : M => PiTensorProduct.tprod K (fun _ : ι => v))
  let sym : Module.End K (⨂[K] _ : ι, M) :=
    ∑ σ : Equiv.Perm ι, (PiTensorProduct.reindex K (fun _ : ι => M) σ).toLinearMap
  change (∀ σ : Equiv.Perm ι, PiTensorProduct.reindex K (fun _ : ι => M) σ x = x) ↔ x ∈ S
  constructor
  · intro hx
    have hspan : (⊤ : Submodule K (⨂[K] _ : ι, M)) ≤ S.comap sym := by
      rw [← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      change sym (PiTensorProduct.tprod K u) ∈ S
      have hsym : sym (PiTensorProduct.tprod K u) =
          ∑ σ : Equiv.Perm ι, PiTensorProduct.tprod K (fun i => u (σ i)) := by
        simp only [sym, LinearMap.sum_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
        apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm ι))
        intro σ
        rfl
      rw [hsym, multilinearPolarization]
      exact Submodule.sum_mem S fun s _ =>
        S.smul_mem _ (Submodule.subset_span (Set.mem_range_self (∑ i ∈ s, u i)))
    have hmem : sym x ∈ S := hspan (Submodule.mem_top (R := K) (x := x))
    have hscale : sym x = (Fintype.card (Equiv.Perm ι) : K) • x := by
      simp [sym, LinearMap.sum_apply, hx, Nat.cast_smul_eq_nsmul]
    rw [hscale] at hmem
    have hne : (Fintype.card (Equiv.Perm ι) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos (α := Equiv.Perm ι)).ne'
    simpa [smul_smul, inv_mul_cancel₀ hne] using
      S.smul_mem (Fintype.card (Equiv.Perm ι) : K)⁻¹ hmem
  · intro hx σ
    let L : Module.End K (⨂[K] _ : ι, M) :=
      (PiTensorProduct.reindex K (fun _ : ι => M) σ).toLinearMap - LinearMap.id
    have hle : S ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, rfl⟩
      simp [L]
    simpa [L, sub_eq_zero] using hle hx

/-- Math Workspace anchor: h-54fdd17b93e47f42

For a finite-dimensional vector space, the canonical tensor of endomorphisms
identifies the tensor of the endomorphism spaces with the endomorphisms of the tensor space. -/
theorem pi_tensor_end_map_bijective [FiniteDimensional K M] :
    Function.Bijective (PiTensorProduct.piTensorHomMap :
      (⨂[K] _ : ι, Module.End K M) →ₗ[K] Module.End K (⨂[K] _ : ι, M)) := by
  classical
  let b := Module.finBasis K M
  let bt := Basis.piTensorProduct (fun _ : ι => b)
  let be := Basis.piTensorProduct (fun _ : ι => b.end)
  let pairIndex := Equiv.arrowProdEquivProdArrow ι
    (fun _ => Fin (Module.finrank K M)) (fun _ => Fin (Module.finrank K M))
  have hmap : (PiTensorProduct.piTensorHomMap :
      (⨂[K] _ : ι, Module.End K M) →ₗ[K] Module.End K (⨂[K] _ : ι, M)) =
        (be.equiv bt.end pairIndex).toLinearMap := by
    apply be.ext
    intro f
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    change PiTensorProduct.piTensorHomMap
      (Basis.piTensorProduct (fun _ : ι => b.end) f) =
      bt.end ((fun i => (f i).1), fun i => (f i).2)
    rw [Basis.piTensorProduct_apply]
    apply bt.ext
    intro u
    rw [Module.Basis.end_apply_apply]
    change PiTensorProduct.piTensorHomMap (PiTensorProduct.tprod K (fun i => b.end (f i)))
      (Basis.piTensorProduct (fun _ : ι => b) u) =
      if (fun i => (f i).2) = u then bt (fun i => (f i).1) else 0
    rw [Basis.piTensorProduct_apply, PiTensorProduct.piTensorHomMap_tprod_tprod]
    by_cases hu : (fun i => (f i).2) = u
    · rw [if_pos hu]
      have h i : b.end (f i) (b (u i)) = b (f i).1 := by
        exact (Module.Basis.end_apply_apply b (f i) (u i)).trans (if_pos (congrFun hu i))
      simp only [h, bt, Basis.piTensorProduct_apply]
    · rw [if_neg hu]
      obtain ⟨i, hi⟩ := not_forall.mp (mt funext hu)
      exact (PiTensorProduct.tprod K).map_coord_zero i
        ((Module.Basis.end_apply_apply b (f i) (u i)).trans (if_neg hi))
  rw [hmap]
  exact (be.equiv bt.end pairIndex).bijective

omit [Fintype ι] in
/-- Math Workspace anchor: h-54fdd17b93e47f42

Reindexing a tensor of endomorphisms induces conjugation by the same place permutation. -/
theorem pi_tensor_end_map_reindex (σ : Equiv.Perm ι) (x : ⨂[K] _ : ι, Module.End K M) :
    PiTensorProduct.piTensorHomMap (PiTensorProduct.reindex K (fun _ : ι => Module.End K M) σ x) =
      (PiTensorProduct.reindex K (fun _ : ι => M) σ).conj (PiTensorProduct.piTensorHomMap x) := by
  let Φ : (⨂[K] _ : ι, Module.End K M) →ₗ[K] Module.End K (⨂[K] _ : ι, M) :=
    PiTensorProduct.piTensorHomMap
  let P := PiTensorProduct.reindex K (fun _ : ι => M) σ
  have hmap : Φ.comp (PiTensorProduct.reindex K (fun _ : ι => Module.End K M) σ).toLinearMap =
      P.conj.toLinearMap.comp Φ := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.reindex_tprod, Φ, PiTensorProduct.piTensorHomMap_tprod_eq_map]
    apply LinearMap.ext
    intro v
    rw [LinearEquiv.conj_apply_apply]
    have h := PiTensorProduct.map_reindex f σ (P.symm v)
    change PiTensorProduct.map (fun i => f (σ.symm i)) (P (P.symm v)) =
      P (PiTensorProduct.map f (P.symm v)) at h
    simpa only [LinearEquiv.apply_symm_apply] using h
  exact DFunLike.congr_fun hmap x

/-- Math Workspace anchor: h-54fdd17b93e47f42

The centralizer of the place permutations is the linear span of the operators
obtained by applying the same endomorphism to every tensor factor. -/
theorem place_permutation_centralizer_eq_span_tensor_powers [CharZero K] [FiniteDimensional K M] :
    (Set.range fun σ : Equiv.Perm ι =>
      (PiTensorProduct.reindex K (fun _ : ι => M) σ).toLinearMap).centralizer =
      (Submodule.span K (Set.range fun A : Module.End K M =>
        PiTensorProduct.map (fun _ : ι => A)) : Set (Module.End K (⨂[K] _ : ι, M))) := by
  let Φ : (⨂[K] _ : ι, Module.End K M) →ₗ[K] Module.End K (⨂[K] _ : ι, M) :=
    PiTensorProduct.piTensorHomMap
  let S := Submodule.span K (Set.range fun A : Module.End K M =>
    PiTensorProduct.tprod K (fun _ : ι => A))
  let T := Submodule.span K (Set.range fun A : Module.End K M =>
    PiTensorProduct.map (fun _ : ι => A))
  have hΦ : Function.Bijective Φ := pi_tensor_end_map_bijective
  have hspan : S.map Φ = T := by
    dsimp only [S, T]
    rw [Submodule.map_span, ← Set.range_comp]
    simp [Function.comp_def, Φ, PiTensorProduct.piTensorHomMap_tprod_eq_map]
  ext A
  obtain ⟨x, rfl⟩ := hΦ.2 A
  change (Φ x ∈ (Set.range fun σ : Equiv.Perm ι =>
    (PiTensorProduct.reindex K (fun _ : ι => M) σ).toLinearMap).centralizer) ↔ Φ x ∈ T
  rw [← hspan, Submodule.mem_map]
  have hspan_mem : (∃ y ∈ S, Φ y = Φ x) ↔ x ∈ S := by
    constructor
    · rintro ⟨y, hy, h⟩
      exact hΦ.1 h ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hspan_mem, ← perm_fixed_iff_mem_span_diagonal_tensors]
  simp only [Set.mem_centralizer_iff, Set.forall_mem_range]
  apply forall_congr'
  intro σ
  let P := PiTensorProduct.reindex K (fun _ : ι => M) σ
  have htransport :
      Φ (PiTensorProduct.reindex K (fun _ : ι => Module.End K M) σ x) = P.conj (Φ x) :=
    pi_tensor_end_map_reindex σ x
  rw [← hΦ.1.eq_iff, htransport]
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h (P.symm v)
    change P (Φ x (P.symm v)) = Φ x (P (P.symm v)) at hv
    simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.conj_apply_apply] using hv
  · intro h
    apply LinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h (P v)
    change P (Φ x (P.symm (P v))) = Φ x (P v) at hv
    change P (Φ x v) = Φ x (P v)
    simpa only [LinearEquiv.symm_apply_apply] using hv

private theorem centralizer_span {A : Type*} [Semiring A] [Algebra K A] (S : Set A) :
    (Submodule.span K S : Set A).centralizer = S.centralizer := by
  apply Set.Subset.antisymm (Set.centralizer_subset Submodule.subset_span)
  intro a ha
  have hle : Submodule.span K S ≤ (Subalgebra.centralizer K {a}).toSubmodule := by
    apply Submodule.span_le.mpr
    intro x hx
    change x ∈ Subalgebra.centralizer K {a}
    rw [Subalgebra.mem_centralizer_iff]
    simpa using (ha x hx).symm
  intro x hx
  have hx' : x ∈ Subalgebra.centralizer K {a} := hle hx
  change ∀ g ∈ ({a} : Set A), g * x = x * g at hx'
  exact (hx' a (Set.mem_singleton a)).symm

private theorem centralizer_image {A B : Type*} [Semiring A] [Semiring B]
    [Algebra K A] [Algebra K B] (F : A ≃ₐ[K] B) (S : Set A) :
    F '' S.centralizer = (F '' S).centralizer := by
  ext b
  obtain ⟨a, rfl⟩ := F.surjective b
  have himage : F a ∈ F '' S.centralizer ↔ a ∈ S.centralizer := by
    simp [Set.mem_image, F.injective.eq_iff]
  rw [himage]
  simp only [Set.mem_centralizer_iff, Set.forall_mem_image, ← map_mul, F.injective.eq_iff]

set_option maxRecDepth 1024 in
/-- Math Workspace anchor: h-54fdd17b93e47f42

The complex linear span of the place permutations equals its double centralizer. -/
theorem place_permutation_span_bicommutant [Module ℂ M] [FiniteDimensional ℂ M] :
    (Submodule.span ℂ (Set.range fun σ : Equiv.Perm ι =>
      (PiTensorProduct.reindex ℂ (fun _ : ι => M) σ).toLinearMap) :
      Set (Module.End ℂ (⨂[ℂ] _ : ι, M))).centralizer.centralizer =
    (Submodule.span ℂ (Set.range fun σ : Equiv.Perm ι =>
      (PiTensorProduct.reindex ℂ (fun _ : ι => M) σ).toLinearMap) :
      Set (Module.End ℂ (⨂[ℂ] _ : ι, M))) := by
  classical
  let J := Fin (Module.finrank ℂ M)
  let E := EuclideanSpace ℂ (ι → J)
  let b := Module.finBasis ℂ M
  let bt := Basis.piTensorProduct (fun _ : ι => b)
  let be := EuclideanSpace.basisFun (ι → J) ℂ
  let e : (⨂[ℂ] _ : ι, M) ≃ₗ[ℂ] E := bt.equiv be.toBasis (Equiv.refl _)
  let P (σ : Equiv.Perm ι) := (PiTensorProduct.reindex ℂ (fun _ : ι => M) σ).toLinearMap
  let F := e.conjAlgEquiv ℂ
  let Q (σ : Equiv.Perm ι) : E ≃ₗᵢ[ℂ] E :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrLeft' (fun _ : ι => J) σ)
  -- In the standard orthonormal coordinates, each place permutation is an isometry.
  have hQ (σ : Equiv.Perm ι) : F (P σ) = (Q σ).toLinearMap := by
    apply be.toBasis.ext
    intro w
    have he (p : ι → J) : e (bt p) = be p := by simp [e]
    have hP : P σ (bt w) = bt (fun i => w (σ.symm i)) := by
      simp [P, bt]
    have hw : e.symm (be w) = bt w := e.symm_apply_eq.mpr (he w).symm
    have hq : Q σ (be w) = be (fun i => w (σ.symm i)) := by
      dsimp only [Q, be]
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
      change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.piCongrLeft' (fun _ : ι => J) σ) (PiLp.single 2 w 1) =
        PiLp.single 2 (fun i => w (σ.symm i)) 1
      rw [LinearIsometryEquiv.piLpCongrLeft_single]
      rfl
    calc
      (F (P σ)) (be.toBasis w) = e (P σ (e.symm (be w))) := rfl
      _ = Q σ (be w) := by rw [hw, hP, he, hq]
      _ = (Q σ).toLinearMap (be.toBasis w) := rfl
  have hstar (σ : Equiv.Perm ι) : star (F (P σ)) = F (P σ.symm) := by
    rw [hQ, LinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, hQ]
    have hq : (Q σ).symm = Q σ.symm := by
      dsimp only [Q]
      rw [LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.piCongrLeft'_symm]
    exact congrArg (fun q : E ≃ₗᵢ[ℂ] E => q.toLinearMap) hq
  have hmul (σ τ : Equiv.Perm ι) : F (P σ) * F (P τ) = F (P (τ.trans σ)) := by
    rw [← map_mul]
    apply congrArg F
    apply LinearMap.ext
    intro x
    exact PiTensorProduct.reindex_reindex τ σ x
  have hone : F (P (Equiv.refl ι)) = 1 := by
    dsimp only [P]
    rw [PiTensorProduct.reindex_refl]
    exact map_one F
  let S := Set.range (F ∘ P)
  let W := Submodule.span ℂ S
  have hmem (σ : Equiv.Perm ι) : F (P σ) ∈ W :=
    Submodule.subset_span (Set.mem_range_self σ)
  have hWW : W * W ≤ W := by
    change Submodule.span ℂ S * Submodule.span ℂ S ≤ W
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨σ, rfl⟩, _, ⟨τ, rfl⟩, rfl⟩
    change F (P σ) * F (P τ) ∈ W
    rw [hmul]
    exact hmem _
  let A : StarSubalgebra ℂ (Module.End ℂ E) :=
    { carrier := W
      zero_mem' := W.zero_mem
      add_mem' := W.add_mem
      mul_mem' := fun hx hy => hWW (Submodule.mul_mem_mul hx hy)
      one_mem' := hone ▸ hmem (Equiv.refl ι)
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact W.smul_mem r (hone ▸ hmem (Equiv.refl ι))
      star_mem' := by
        intro x hx
        change star x ∈ W
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨σ, rfl⟩ := hx
          change star (F (P σ)) ∈ W
          rw [hstar]
          exact hmem _
        | zero =>
          rw [star_zero]
          exact W.zero_mem
        | add x y _ _ ihx ihy =>
          rw [star_add]
          exact W.add_mem ihx ihy
        | smul r x _ ih =>
          rw [star_smul]
          exact W.smul_mem (star r) ih }
  let B : Set (Module.End ℂ (⨂[ℂ] _ : ι, M)) := Submodule.span ℂ (Set.range P)
  have hB : F '' B = (A : Set (Module.End ℂ E)) := by
    change F '' (Submodule.span ℂ (Set.range P) : Set _) = (W : Set _)
    change ((Submodule.span ℂ (Set.range P)).map F.toLinearMap : Set _) = (W : Set (Module.End ℂ E))
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  change B.centralizer.centralizer = B
  apply F.injective.image_injective
  change F '' B.centralizer.centralizer = F '' B
  rw [centralizer_image, centralizer_image, hB, finite_dimensional_star_bicommutant]

/-- Math Workspace anchor: h-54fdd17b93e47f42

The endomorphisms commuting with every invertible diagonal tensor action are
exactly the complex linear combinations of the place permutations. -/
theorem invertible_tensor_powers_centralizer_eq_span_place_permutations [Module ℂ M]
    [FiniteDimensional ℂ M] (d : ℕ) :
    (Set.range fun g : (Module.End ℂ M)ˣ =>
      PiTensorProduct.map (fun _ : Fin d => (g : Module.End ℂ M))).centralizer =
    (Submodule.span ℂ (Set.range fun σ : Equiv.Perm (Fin d) =>
      (PiTensorProduct.reindex ℂ (fun _ : Fin d => M) σ).toLinearMap) :
      Set (Module.End ℂ (⨂[ℂ] _ : Fin d, M))) := by
  let B : Set (Module.End ℂ (⨂[ℂ] _ : Fin d, M)) :=
    Submodule.span ℂ (Set.range fun σ : Equiv.Perm (Fin d) =>
      (PiTensorProduct.reindex ℂ (fun _ : Fin d => M) σ).toLinearMap)
  let G := Set.range fun g : (Module.End ℂ M)ˣ =>
    PiTensorProduct.map (fun _ : Fin d => (g : Module.End ℂ M))
  have hBG : B.centralizer = (Submodule.span ℂ G : Set _) := by
    calc
      B.centralizer = (Set.range fun σ : Equiv.Perm (Fin d) =>
          (PiTensorProduct.reindex ℂ (fun _ : Fin d => M) σ).toLinearMap).centralizer :=
        centralizer_span (K := ℂ) _
      _ = (Submodule.span ℂ (Set.range fun A : Module.End ℂ M =>
          PiTensorProduct.map (fun _ : Fin d => A)) : Set _) :=
        place_permutation_centralizer_eq_span_tensor_powers
      _ = (Submodule.span ℂ G : Set _) :=
        by rw [span_tensor_power_operators_eq_span_units d]
  change G.centralizer = B
  calc
    G.centralizer = (Submodule.span ℂ G : Set _).centralizer :=
      (centralizer_span (K := ℂ) G).symm
    _ = B.centralizer.centralizer := by rw [hBG]
    _ = B := place_permutation_span_bicommutant

end MathLibrary.InvariantTheory
