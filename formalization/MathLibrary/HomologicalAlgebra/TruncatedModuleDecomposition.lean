import MathLibrary.HomologicalAlgebra.TruncatedKernelBlocks

/-!
# Classification of all finite truncated-polynomial modules

The PID decomposition itself is Mathlib's standard result. Here it is
transported through the genuine quotient-ring action, and the actual
nilpotent kernels determine all positive block multiplicities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open scoped BigOperators DirectSum
open MathLibrary.HomologicalAlgebra
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod
open MathLibrary.HomologicalAlgebra.TruncatedPowerRepresentatives
open MathLibrary.HomologicalAlgebra.TruncatedKernelBlocks

namespace MathLibrary.HomologicalAlgebra.TruncatedModuleDecomposition

noncomputable section
universe u
variable (k : Type u) [Field k] (m : ℕ)
local notation "P" => Polynomial k
local notation "R" => TruncatedPolynomialPeriodic.Trunc k m
local notation "X" => (Polynomial.X : P)

section V
variable (V : Type u) [AddCommGroup V] [Module (TruncatedPolynomialPeriodic.Trunc k m) V] [Module k V]
  [IsScalarTower k (TruncatedPolynomialPeriodic.Trunc k m) V] [Module.Finite (TruncatedPolynomialPeriodic.Trunc k m) V]

/-- Finite generation over R implies finite dimension over k, with no
additional finite-dimensionality premise. -/
theorem finite_over_field (m' : ℕ) (W : Type u) [AddCommGroup W]
    [Module (TruncatedPolynomialPeriodic.Trunc k m') W] [Module k W]
    [IsScalarTower k (TruncatedPolynomialPeriodic.Trunc k m') W]
    [Module.Finite (TruncatedPolynomialPeriodic.Trunc k m') W] : Module.Finite k W := by
  letI : Module.Finite k (TruncatedPolynomialPeriodic.Trunc k m') :=
    (show ((Polynomial.X : Polynomial k)^m').Monic from Polynomial.monic_X_pow m').finite_adjoinRoot
  exact Module.Finite.trans (TruncatedPolynomialPeriodic.Trunc k m') W

end V

/-- The published block quotient equivalence respects the actual R action
coming from the polynomial quotient, not merely the ground-field action. -/
theorem block_poly_smul_general (a : ℕ) (ha : a≤m) (p : P) (v : PBlock k a) :
    blockPolynomialEquiv k m a ha (p•v)=red k m p•blockPolynomialEquiv k m a ha v := by
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective v
  change blockPolynomialEquiv k m a ha (Ideal.Quotient.mk (polynomialPowerIdeal k a) (p*q))=
    red k m p • blockPolynomialEquiv k m a ha (Ideal.Quotient.mk (polynomialPowerIdeal k a) q)
  rw [blockPolynomialEquiv_mk,blockPolynomialEquiv_mk]
  change blockRed k m a (red k m (p*q)) = blockRed k m a (red k m p)*blockRed k m a (red k m q)
  rw [map_mul,map_mul]

local instance blockRModule (a : ℕ) : Module (TruncatedPolynomialPeriodic.Trunc k m) (Block k m a) :=
  Submodule.Quotient.module (blockIdeal k m a)

section Transport
variable (V : Type u) [AddCommGroup V] [Module (TruncatedPolynomialPeriodic.Trunc k m) V]
  [Module k V] [IsScalarTower k (TruncatedPolynomialPeriodic.Trunc k m) V]
  [Module.Finite (TruncatedPolynomialPeriodic.Trunc k m) V]

/-- Keeping exactly the nonzero primary factors and transporting them to
the genuine R quotient blocks gives an actual finite R direct sum. -/
theorem positive_decomposition :
    ∃ (d : ℕ) (l : Fin d → ℕ), (∀ i,0<l i ∧ l i≤m) ∧
      Nonempty (V ≃ₗ[R] ((i : Fin d) → Block k m (l i))) := by
  classical
  letI : Module P V := Module.compHom V (red k m)
  letI : IsScalarTower P R V := IsScalarTower.of_algebraMap_smul (show ∀ (p : P) (v : V),
    algebraMap P R p • v = p • v from fun _ _ => rfl)
  letI : IsScalarTower k P V := IsScalarTower.of_algebraMap_smul (by
    intro r v
    change red k m (Polynomial.C r) • v = r • v
    exact IsScalarTower.algebraMap_smul R r v)
  letI := finite_over_field k m V
  letI : Module.Finite P V := Module.Finite.of_restrictScalars_finite k P V
  have hz (v : V) : (X^m) • v = 0 := by
    change red k m (X^m) • v=0
    rw [map_pow]
    change (x k m)^m • v=0
    rw [x_pow_m]
    exact zero_smul R v
  have ht : Module.IsTorsion' V (Submonoid.powers X) := fun v => ⟨⟨X^m,⟨m,rfl⟩⟩,hz v⟩
  obtain ⟨d,l,⟨e₀⟩⟩ := Module.torsion_by_prime_power_decomposition Polynomial.irreducible_X ht
  let e : V ≃ₗ[P] ((i : Fin d) → PBlock k (l i)) :=
    e₀.trans (DirectSum.linearEquivFunOnFintype P (Fin d) fun i => PBlock k (l i))
  have hle (i : Fin d) : l i≤m := by
    let v := e.symm (fun _ => 1)
    have hv := congrArg (fun w => e w i) (hz v)
    change e ((X^m) • v) i=e 0 i at hv
    rw [e.map_smul,e.map_zero] at hv
    change (X^m) • e v i=0 at hv
    have he : e v i=1 := by
      change e (e.symm _) i=1
      simp
    rw [he] at hv
    change Ideal.Quotient.mk (polynomialPowerIdeal k (l i)) (X^m) * 1=0 at hv
    rw [mul_one,Ideal.Quotient.eq_zero_iff_mem,polynomialPowerIdeal,Ideal.mem_span_singleton] at hv
    exact (pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.irreducible_X.not_isUnit).mp hv
  let D := {i : Fin d // 0<l i}
  let f := Fintype.equivFin D
  let g : V →ₗ[R] ((i : D) → Block k m (l i.val)) :=
    { toFun := fun v i => blockPolynomialEquiv k m (l i.val) (hle i.val) (e v i.val)
      map_add' := by
        intro v w
        funext i
        change blockPolynomialEquiv k m _ _ (e (v+w) i.val) =
          blockPolynomialEquiv k m _ _ (e v i.val)+blockPolynomialEquiv k m _ _ (e w i.val)
        rw [map_add]
        exact map_add _ _ _
      map_smul' := by
        intro r v
        obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
        funext i
        change blockPolynomialEquiv k m _ _ (e (p•v) i.val) =
          red k m p • blockPolynomialEquiv k m _ _ (e v i.val)
        rw [e.map_smul]
        exact block_poly_smul_general k m _ _ p _ }
  have hbij : Function.Bijective g := by
    constructor
    · intro v w h
      apply e.injective
      funext i
      by_cases hi : 0<l i
      · exact (blockPolynomialEquiv k m _ (hle i)).injective (congrFun h ⟨i,hi⟩)
      · have h0 : l i=0 := by omega
        have hz' (z : PBlock k (l i)) : z=0 := by
          let e0 := pblockCongr k h0
          apply e0.injective
          rw [map_zero]
          exact pblock_zero k _
        rw [hz' (e v i),hz' (e w i)]
    · intro z
      let v : (i : Fin d) → PBlock k (l i) := fun i =>
        if hi : 0<l i then (blockPolynomialEquiv k m _ (hle i)).symm (z ⟨i,hi⟩)
        else 0
      refine ⟨e.symm v,?_⟩
      funext i
      change blockPolynomialEquiv k m _ _ (e (e.symm v) i.val)=z i
      rw [e.apply_symm_apply]
      simp [v,i.property]
      rfl
  let E : V ≃ₗ[R] ((i : D) → Block k m (l i.val)) := LinearEquiv.ofBijective g hbij
  let lens : Fin (Fintype.card D) → ℕ := fun i => l (f.symm i).val
  let E₂ : ((i : D) → Block k m (l i.val)) ≃ₗ[R] ((i : Fin (Fintype.card D)) → Block k m (lens i)) :=
    LinearEquiv.piCongrLeft' R (fun i : D => Block k m (l i.val)) f
  exact ⟨Fintype.card D,lens,fun i => ⟨(f.symm i).property,hle (f.symm i).val⟩,
    ⟨E.trans E₂⟩⟩

end Transport

section GroundKernels

local instance blockKernelGroundModule (j a : ℕ) : Module k (LinearMap.ker (blockMul k m j a)) :=
  Submodule.module' (LinearMap.ker (blockMul k m j a))

/-- Actual kernel equivalence for multiplication on the cyclic quotient.
Both the polynomial action and the truncated-ring action are literal. -/
def blockKernelEquiv (j a : ℕ) (ha : a≤m) :
    LinearMap.ker (polynomialCyclicMul k j a).hom ≃ₗ[k]
      LinearMap.ker (blockMul k m j a) := by
  let E := (blockPolynomialEquiv k m a ha).toLinearEquiv
  have hcompat (v : PBlock k a) :
      E ((polynomialCyclicMul k j a).hom v) = blockMul k m j a (E v) := by
    change blockPolynomialEquiv k m a ha ((X^j)•v)=(x k m)^j•blockPolynomialEquiv k m a ha v
    rw [block_poly_smul_general, map_pow]
    rfl
  exact
    { toFun := fun v => ⟨E v.val, by
        rw [LinearMap.mem_ker,← hcompat]
        have hv := congrArg E v.property
        simpa using hv⟩
      invFun := fun v => ⟨E.symm v.val,by
        rw [LinearMap.mem_ker]
        apply E.injective
        rw [hcompat,E.apply_symm_apply,map_zero]
        exact v.property⟩
      left_inv := fun v => Subtype.ext (E.symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext (E.apply_symm_apply v.val)
      map_add' := fun v w => Subtype.ext (E.map_add v.val w.val)
      map_smul' := fun c v => Subtype.ext (E.map_smul c v.val) }

theorem blockKernel_finrank (j a : ℕ) (ha : a≤m) :
    Module.finrank k (LinearMap.ker (blockMul k m j a)) = min j a :=
  (blockKernelEquiv k m j a ha).finrank_eq.symm.trans (cyclic_kernel_finrank k j a)

section KernelCounts
variable (V : Type u) [AddCommGroup V] [Module (TruncatedPolynomialPeriodic.Trunc k m) V]
  [Module k V] [IsScalarTower k (TruncatedPolynomialPeriodic.Trunc k m) V]

def powerAct (j : ℕ) : V →ₗ[R] V := (x k m)^j • LinearMap.id

def dker (j : ℕ) : ℕ := Module.finrank k (LinearMap.ker (powerAct k m V j))

/-- Kernel transport along an arbitrary actual R-linear direct sum
decomposition, rather than only the selected decomposition. -/
def kernelPiEquiv {d : ℕ} {l : Fin d → ℕ}
    (e : V ≃ₗ[R] ((i : Fin d) → Block k m (l i))) (j : ℕ) :
    LinearMap.ker (powerAct k m V j) ≃ₗ[k]
      ((i : Fin d) → LinearMap.ker (blockMul k m j (l i))) where
  toFun v i := ⟨e v.val i,by
    have h := v.property
    rw [LinearMap.mem_ker] at h ⊢
    change (x k m)^j • e v.val i = 0
    have he := congrArg (fun w => e w i) h
    change e ((x k m)^j • v.val) i = e 0 i at he
    rw [e.map_smul,e.map_zero] at he
    exact he⟩
  invFun f := ⟨e.symm (fun i=> (f i).val),by
    rw [LinearMap.mem_ker]
    apply e.injective
    change e ((x k m)^j • e.symm (fun i=> (f i).val))=e 0
    rw [map_smul,map_zero,e.apply_symm_apply]
    funext i
    exact (f i).property⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv f := by
    funext i
    apply Subtype.ext
    exact congrFun (e.apply_symm_apply (fun i => (f i).val)) i
  map_add' v w := by
    funext i
    apply Subtype.ext
    exact congrFun (e.map_add v.val w.val) i
  map_smul' c v := by
    funext i
    apply Subtype.ext
    change e (c • v.val) i = c • e v.val i
    rw [← IsScalarTower.algebraMap_smul R c v.val, e.map_smul]
    exact IsScalarTower.algebraMap_smul R c (e v.val i)

/-- Every block has actual kernel dimension min(j,length), so the direct
sum has exactly the sum of these dimensions. -/
theorem kernel_dim_sum {d : ℕ} {l : Fin d → ℕ}
    (e : V ≃ₗ[R] ((i : Fin d) → Block k m (l i))) (hle : ∀ i,l i≤m) (j : ℕ) :
    dker k m V j=∑ i,min j (l i) := by
  letI (i : Fin d) : Module.Finite k (LinearMap.ker (blockMul k m j (l i))) := by
    letI : Module.Finite k (PBlock k (min j (l i))) :=
      (show (X^(min j (l i))).Monic from Polynomial.monic_X_pow _).finite_adjoinRoot
    letI : Module.Finite k (LinearMap.ker (polynomialCyclicMul k j (l i)).hom) :=
      Module.Finite.equiv ((polynomialCyclicKernelEquiv k j (l i)).restrictScalars k)
    exact Module.Finite.equiv (blockKernelEquiv k m j (l i) (hle i))
  unfold dker
  rw [(kernelPiEquiv k m V e j).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl (fun i _ => blockKernel_finrank k m j (l i) (hle i))

/-- The textbook's second finite difference gives the actual block
multiplicity for every positive length, in every true decomposition. -/
theorem multiplicity {d : ℕ} {l : Fin d → ℕ}
    (e : V ≃ₗ[R] ((i : Fin d) → Block k m (l i))) (hle : ∀ i,l i≤m)
    (a : ℕ) (ha : 0<a) :
    countEq l a = 2*dker k m V a - dker k m V (a-1) - dker k m V (a+1) := by
  have h₁ := min_sum_step l (a-1)
  rw [show a-1+1=a by omega] at h₁
  have h₂ := min_sum_step l a
  have h₃ := ge_split l a
  rw [kernel_dim_sum k m V e hle a,
    kernel_dim_sum k m V e hle (a-1),kernel_dim_sum k m V e hle (a+1)]
  omega

/-- The endpoint convention is a theorem about the actual kernels, not
an artificial extension of the sequence. -/
theorem endpoint_dimensions {d : ℕ} {l : Fin d → ℕ}
    (e : V ≃ₗ[R] ((i : Fin d) → Block k m (l i))) (hle : ∀ i,l i≤m) :
    dker k m V 0 = 0 ∧ dker k m V (m+1) = dker k m V m := by
  constructor
  · rw [kernel_dim_sum k m V e hle]; simp
  · rw [kernel_dim_sum k m V e hle,kernel_dim_sum k m V e hle]
    apply Finset.sum_congr rfl
    intro i _
    rw [min_eq_right ((hle i).trans (by omega)),min_eq_right (hle i)]

/-- Hence all nonzero block multiplicities agree across any two genuine
R-linear decompositions. -/
theorem multiplicity_unique {d e' : ℕ} {l : Fin d → ℕ} {l' : Fin e' → ℕ}
    (e : V ≃ₗ[R] ((i : Fin d) → Block k m (l i)))
    (e₂ : V ≃ₗ[R] ((i : Fin e') → Block k m (l' i)))
    (hle : ∀ i,l i≤m) (hle₂ : ∀ i,l' i≤m) (a : ℕ) (ha : 0<a) :
    countEq l a = countEq l' a := by
  rw [multiplicity k m V e hle a ha,multiplicity k m V e₂ hle₂ a ha]

end KernelCounts

end GroundKernels

/-- Every R submodule of the cyclic quotient is an actual ideal of that
quotient ring, since the R→M_a quotient map is surjective. -/
def submoduleIdeal (a : ℕ) (N : Submodule R (Block k m a)) : Ideal (Block k m a) where
  carrier := N
  add_mem' := N.add_mem
  zero_mem' := N.zero_mem
  smul_mem' := by
    intro b z hz
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact N.smul_mem r hz

/-- Every submodule pulls back to a polynomial ideal generated by a power
of X, obtained from the PID generator and prime-power divisibility. -/
theorem submodule_power_preimage (a : ℕ) (ha : a≤m)
    (N : Submodule R (Block k m a)) :
    ∃ (j : ℕ), j≤a ∧ Ideal.comap (blockProjAlg k m a) (submoduleIdeal k m a N) =
      polynomialPowerIdeal k j := by
  let I := Ideal.comap (blockProjAlg k m a) (submoduleIdeal k m a N)
  let q := Submodule.IsPrincipal.generator I
  have hgen : Ideal.span {q} = I := Ideal.span_singleton_generator I
  have hmem : X^a ∈ I := by
    change blockProjAlg k m a (X^a) ∈ submoduleIdeal k m a N
    have H : blockProjAlg k m a (X^a) = 0 := (block_proj_zero k m a ha (X^a)).mpr dvd_rfl
    rw [H]
    exact Ideal.zero_mem _
  have hdvd : q ∣ X^a := by
    rw [← hgen,Ideal.mem_span_singleton] at hmem
    exact hmem
  obtain ⟨j,hj,hassoc⟩ := (dvd_prime_pow Polynomial.irreducible_X.prime a).mp hdvd
  refine ⟨j,hj,?_⟩
  change I = _
  rw [← hgen,polynomialPowerIdeal]
  exact le_antisymm
    (Ideal.span_singleton_le_span_singleton.mpr hassoc.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr hassoc.dvd)

/-- The actual submodule lattice of every cyclic block is linearly ordered. -/
theorem submodules_comparable (a : ℕ) (ha : a≤m)
    (N M : Submodule R (Block k m a)) : N≤M ∨ M≤N := by
  obtain ⟨i,hi,hN⟩ := submodule_power_preimage k m a ha N
  obtain ⟨j,hj,hM⟩ := submodule_power_preimage k m a ha M
  have hsurj : Function.Surjective (blockProjAlg k m a) := block_proj_surj k m a
  rcases le_total i j with h | h
  · right
    have H : polynomialPowerIdeal k j ≤ polynomialPowerIdeal k i :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X h)
    rw [← hM,← hN,Ideal.comap_le_comap_iff_of_surjective _ hsurj] at H
    exact H
  · left
    have H : polynomialPowerIdeal k i ≤ polynomialPowerIdeal k j :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X h)
    rw [← hN,← hM,Ideal.comap_le_comap_iff_of_surjective _ hsurj] at H
    exact H

/-- The positive-length block is genuinely nonzero, since its generator
cannot vanish modulo a positive power of X. -/
theorem block_generator_ne_zero (a : ℕ) (ha : 0<a) (hle : a≤m) :
    gen k m a ≠ 0 := by
  intro H
  have H' : blockProj k m a 1 = 0 := by
    change gen k m a = 0
    exact H
  have hd := (block_proj_zero k m a hle (1:P)).mp H'
  have hx : X ∣ (1:P) := (dvd_pow_self X (by omega : a≠0)).trans hd
  exact Polynomial.irreducible_X.not_isUnit (isUnit_iff_dvd_one.mpr hx)

/-- A nonzero cyclic block cannot be decomposed as two nonzero direct
summands: any actual complementary submodules have one zero member. -/
theorem block_indecomposable (a : ℕ) (ha : a≤m)
    {N M : Submodule R (Block k m a)} (h : IsCompl N M) :
    N=⊥ ∨ M=⊥ := by
  rcases submodules_comparable k m a ha N M with h₁ | h₂
  · left
    simpa [inf_eq_left.mpr h₁] using h.inf_eq_bot
  · right
    simpa [inf_eq_right.mpr h₂] using h.inf_eq_bot

/-- For every positive proper block, a hypothetical projective section
would be both congruent to 1 modulo X^a and divisible by X^(m-a). -/
theorem proper_block_not_projective_general (a : ℕ) (ha : 0<a) (hm : a<m) :
    ¬Module.Projective R (Block k m a) := by
  intro hp
  letI := hp
  obtain ⟨s,hs⟩ := Module.projective_lifting_property
    (q k m a) (LinearMap.id : Block k m a →ₗ[R] Block k m a)
    ((blockIdeal k m a : Submodule R R).mkQ_surjective)
  have hgen : q k m a (s (gen k m a)) = gen k m a := by
    exact LinearMap.congr_fun hs (gen k m a)
  have hz : (x k m)^a • s (gen k m a)=0 := by
    rw [← map_smul,gen_annihilated,map_zero]
  obtain ⟨p,hp'⟩ := Ideal.Quotient.mk_surjective (s (gen k m a))
  have hp'' : red k m p = s (gen k m a) := hp'
  rw [← hp''] at hz hgen
  have hd : X^(m-a) ∣ p := by
    change regularMul k m a (red k m p)=0 at hz
    exact (regularMul_kernel_red k m a p).mp hz
  have hdiff : X^a ∣ p-1 := by
    apply (block_proj_zero k m a (by omega) (p-1)).mp
    change blockProjAlg k m a (p-1)=0
    rw [map_sub]
    change q k m a (red k m p)-q k m a (red k m 1)=0
    rw [map_one,hgen,sub_self]
  have hxp : X ∣ p := (show X∣X^(m-a) from dvd_pow_self _ (by omega)).trans hd
  have hxs : X ∣ p-1 := (dvd_pow_self _ (by omega : a≠0)).trans hdiff
  have hone := dvd_sub hxp hxs
  have hone' : X ∣ (1:P) := by simpa using hone
  exact Polynomial.irreducible_X.not_isUnit (isUnit_iff_dvd_one.mpr hone')

section Projectivity
variable (V : Type u) [AddCommGroup V] [Module (TruncatedPolynomialPeriodic.Trunc k m) V]

/-- For any genuine positive-length block decomposition, projectivity is
equivalent to every block being full length. The empty family is included. -/
theorem projective_iff_full_blocks {d : ℕ} {l : Fin d → ℕ}
    (e : V ≃ₗ[R] ((i : Fin d) → Block k m (l i))) (hl : ∀ i,0<l i ∧ l i≤m) :
    Module.Projective R V ↔ ∀ i,l i=m := by
  classical
  constructor
  · intro hp i
    letI := hp
    letI : Module.Projective R ((i : Fin d) → Block k m (l i)) := Module.Projective.of_equiv e
    let incl : Block k m (l i) →ₗ[R] ((j : Fin d) → Block k m (l j)) := LinearMap.single R (fun j : Fin d => Block k m (l j)) i
    let proj : ((j : Fin d) → Block k m (l j)) →ₗ[R] Block k m (l i) := LinearMap.proj i
    have hsplit : proj.comp incl = LinearMap.id := by
      apply LinearMap.ext
      intro y
      change (Pi.single i y : (j : Fin d) → Block k m (l j)) i = y
      exact Pi.single_eq_same (M := fun j : Fin d => Block k m (l j)) i y
    have hproj : Module.Projective R (Block k m (l i)) :=
      @Module.Projective.of_split R _ (Block k m (l i)) _ _
        ((j : Fin d) → Block k m (l j)) _ _ inferInstance incl proj hsplit
    by_contra hne
    exact proper_block_not_projective_general k m (l i) (hl i).1 (by have := (hl i).2; omega) hproj
  · intro h
    let e' : ((i : Fin d) → Block k m (l i)) ≃ₗ[R] ((i : Fin d) → R) :=
      LinearEquiv.piCongrRight (fun i => by
        rw [h i]
        exact (MathLibrary.HomologicalAlgebra.TruncatedFiniteSumExtTor.fullBlockIso k m).toLinearEquiv)
    letI : Module.Free R ((i : Fin d) → R) := Module.Free.of_basis (Pi.basisFun R (Fin d))
    letI : Module.Projective R ((i : Fin d) → R) := inferInstance
    exact Module.Projective.of_equiv (e.trans e').symm

end Projectivity

/-- Main classification result with the finite R-module hypothesis:
positive actual blocks exist, their multiplicities are recovered from
actual kernels, and the module is projective exactly when all are full. -/
theorem finite_module_classification (V : Type u) [AddCommGroup V]
    [Module (TruncatedPolynomialPeriodic.Trunc k m) V] [Module k V]
    [IsScalarTower k (TruncatedPolynomialPeriodic.Trunc k m) V]
    [Module.Finite (TruncatedPolynomialPeriodic.Trunc k m) V] :
    ∃ (d : ℕ) (l : Fin d → ℕ) (_e : V ≃ₗ[R] ((i : Fin d) → Block k m (l i))),
      (∀ i,0<l i ∧ l i≤m) ∧
      (∀ a, 0<a →
        countEq l a = 2*dker k m V a - dker k m V (a-1) - dker k m V (a+1)) ∧
      dker k m V 0 = 0 ∧ dker k m V (m+1)=dker k m V m ∧
      (Module.Projective R V ↔ ∀ i,l i=m) := by
  obtain ⟨d,l,hl,⟨e⟩⟩ := positive_decomposition k m V
  have hle i := (hl i).2
  obtain ⟨h0,hm⟩ := endpoint_dimensions k m V e hle
  exact ⟨d,l,e,hl,fun a ha => multiplicity k m V e hle a ha,h0,hm,
    projective_iff_full_blocks k m V e hl⟩

end
end MathLibrary.HomologicalAlgebra.TruncatedModuleDecomposition
