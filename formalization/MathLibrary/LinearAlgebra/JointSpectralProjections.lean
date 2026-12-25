import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Joint spectral projections

Finite commuting families have joint projections given by the polynomial
interpolation projections on each of their actual spectral spaces.
-/

namespace MathLibrary.LinearAlgebra.JointSpectralProjections

open Module Module.End Polynomial Set
open scoped BigOperators Function

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem pow_apply_of_eigenvector (T : Module.End K V) {x : V} {a : K}
    (hx : T x = a • x) (n : ℕ) : (T^n) x = a^n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ T,Module.End.mul_apply,hx,map_smul,ih,smul_smul,pow_succ a,mul_comm a]

private theorem aeval_apply_of_eigenvector (T : Module.End K V) {x : V} {a : K}
    (hx : T x = a • x) (p : K[X]) : aeval T p x = p.eval a • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,LinearMap.add_apply,Polynomial.eval_add,add_smul,hp,hq]
  | monomial n b =>
    rw [Polynomial.aeval_monomial,Module.End.mul_apply,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
      Module.End.one_apply,pow_apply_of_eigenvector T hx,smul_smul,Polynomial.eval_monomial]

/-- The normalized Lagrange polynomial of the listed eigenvalues
applied to the actual operator. -/
noncomputable def spectral_projector (T : Module.End K V) (Λ : Finset K) (a : K) :
    Module.End K V := by
  classical
  exact Polynomial.aeval T (Lagrange.basis Λ id a)

theorem spectral_projector_apply_same (T : Module.End K V) (Λ : Finset K) {a : K}
    (ha : a ∈ Λ) {x : V} (hx : x ∈ eigenspace T a) : spectral_projector T Λ a x = x := by
  classical
  have e := Module.End.mem_eigenspace_iff.mp hx
  change aeval T (Lagrange.basis Λ id a) x = x
  rw [aeval_apply_of_eigenvector T e]
  have hp : (Lagrange.basis Λ id a).eval a = 1 := Lagrange.eval_basis_self (fun _ _ _ _ h => h) ha
  rw [hp,one_smul]

theorem spectral_projector_apply_other (T : Module.End K V) (Λ : Finset K) {a b : K}
    (hab : a ≠ b) (hb : b ∈ Λ) {x : V} (hx : x ∈ eigenspace T b) :
    spectral_projector T Λ a x = 0 := by
  classical
  have e := Module.End.mem_eigenspace_iff.mp hx
  change aeval T (Lagrange.basis Λ id a) x = 0
  rw [aeval_apply_of_eigenvector T e]
  have hp : (Lagrange.basis Λ id a).eval b = 0 := Lagrange.eval_basis_of_ne (v := id) hab hb
  rw [hp,zero_smul]

/-- If the listed eigenspaces span the space, the range of the polynomial
projector is the actual eigenspace. -/
theorem spectral_projector_range (T : Module.End K V) (Λ : Finset K) {a : K} (ha : a ∈ Λ)
    (hspan : ⨆ b ∈ Λ, eigenspace T b = ⊤) :
    LinearMap.range (spectral_projector T Λ a) = eigenspace T a := by
  refine le_antisymm ?_ ?_
  · rw [← Submodule.map_top, ← hspan, Submodule.map_iSup]
    apply iSup_le
    intro b
    rw [Submodule.map_iSup]
    apply iSup_le
    intro hb
    rintro _ ⟨x,hx,rfl⟩
    by_cases hab : a = b
    · subst b
      rwa [spectral_projector_apply_same T Λ ha hx]
    · rw [spectral_projector_apply_other T Λ hab hb hx]
      exact (eigenspace T a).zero_mem
  · intro x hx
    exact ⟨x,spectral_projector_apply_same T Λ ha hx⟩

/-- Any polynomial in an operator commutes with every operator commuting with it. -/
theorem commute_aeval_of_commute {S T : Module.End K V} (h : Commute S T) (p : K[X]) :
    Commute S (aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n b =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right b S).mul_right (h.pow_right n)

theorem spectral_projectors_commute (S T : Module.End K V) (h : Commute S T) (Γ Λ : Finset K) (a b : K) :
    Commute (spectral_projector S Γ a) (spectral_projector T Λ b) := by
  classical
  change Commute (aeval S (Lagrange.basis Γ id a)) (aeval T (Lagrange.basis Λ id b))
  exact (commute_aeval_of_commute (commute_aeval_of_commute h _).symm _).symm

private theorem end_eq_of_eq_on_eigenspaces (T : Module.End K V) (Λ : Finset K)
    (hspan : ⨆ a ∈ Λ, eigenspace T a = ⊤) (S R : Module.End K V)
    (h : ∀ a ∈ Λ, ∀ x ∈ eigenspace T a, S x = R x) : S = R := by
  have hk : (⨆ a ∈ Λ, eigenspace T a) ≤ LinearMap.ker (S-R) := by
    refine iSup_le fun b => iSup_le fun hb x hx => ?_
    change S x-R x=0
    exact sub_eq_zero.mpr (h b hb x hx)
  ext x
  have hx : x ∈ (⨆ a ∈ Λ, eigenspace T a) := by rw [hspan]; exact Submodule.mem_top
  have hz : x ∈ LinearMap.ker (S-R) := hk hx
  change S x-R x=0 at hz
  exact sub_eq_zero.mp hz

/-- Taken over the actual spectral list, the single-operator projectors sum
to the identity on the entire space. -/
theorem sum_spectral_projectors (T : Module.End K V) (Λ : Finset K)
    (hspan : ⨆ a ∈ Λ, eigenspace T a = ⊤) :
    (∑ a ∈ Λ, spectral_projector T Λ a) = 1 := by
  classical
  apply end_eq_of_eq_on_eigenspaces T Λ hspan
  intro b hb x hx
  rw [LinearMap.sum_apply,Finset.sum_eq_single b]
  · exact spectral_projector_apply_same T Λ hb hx
  · intro a _ hab
    exact spectral_projector_apply_other T Λ hab hb hx
  · exact fun h => (h hb).elim

theorem spectral_projector_idempotent (T : Module.End K V) (Λ : Finset K) {a : K} (ha : a ∈ Λ)
    (hspan : ⨆ b ∈ Λ, eigenspace T b = ⊤) :
    spectral_projector T Λ a * spectral_projector T Λ a = spectral_projector T Λ a := by
  ext x
  change spectral_projector T Λ a (spectral_projector T Λ a x) = spectral_projector T Λ a x
  apply spectral_projector_apply_same T Λ ha
  rw [← spectral_projector_range T Λ ha hspan]
  exact ⟨x,rfl⟩

theorem spectral_projector_mul_eq_zero (T : Module.End K V) (Λ : Finset K) {a b : K}
    (hb : b ∈ Λ) (hab : a ≠ b) (hspan : ⨆ c ∈ Λ, eigenspace T c = ⊤) :
    spectral_projector T Λ a * spectral_projector T Λ b = 0 := by
  ext x
  change spectral_projector T Λ a (spectral_projector T Λ b x) = 0
  apply spectral_projector_apply_other T Λ hab hb
  rw [← spectral_projector_range T Λ hb hspan]
  exact ⟨x,rfl⟩

variable {ι : Type*}

/-- The subspace of vectors satisfying the actual eigenvector equations for
all coordinates of the given tuple of eigenvalues. -/
def joint_eigenspace (T : ι → Module.End K V) (χ : ι → K) : Submodule K V :=
  ⨅ i, eigenspace (T i) (χ i)

/-- The product of the interpolation projectors of the individual operators.
The unordered product uses their pairwise commutation. -/
noncomputable def joint_projector [Fintype ι] (T : ι → Module.End K V) (Λ : ι → Finset K)
    (hcomm : Pairwise fun i j => Commute (T i) (T j)) (χ : ι → K) : Module.End K V :=
  Finset.univ.noncommProd (fun i => spectral_projector (T i) (Λ i) (χ i))
    (fun i _ j _ hij => spectral_projectors_commute (T i) (T j) (hcomm hij) (Λ i) (Λ j) (χ i) (χ j))

theorem joint_projector_apply_same [Fintype ι] (T : ι → Module.End K V) (Λ : ι → Finset K)
    (hcomm : Pairwise fun i j => Commute (T i) (T j)) {χ : ι → K} (hχ : ∀ i, χ i ∈ Λ i)
    {x : V} (hx : x ∈ joint_eigenspace T χ) :
    joint_projector T Λ hcomm χ x = x := by
  unfold joint_projector
  refine Finset.noncommProd_induction _ _ _ (fun P : Module.End K V => P x = x) ?_ rfl ?_
  · intro A B hA hB
    change A (B x) = x
    rw [hB,hA]
  · intro i _
    exact spectral_projector_apply_same (T i) (Λ i) (hχ i) ((Submodule.mem_iInf _).mp hx i)

theorem joint_projector_apply_other [Fintype ι] (T : ι → Module.End K V) (Λ : ι → Finset K)
    (hcomm : Pairwise fun i j => Commute (T i) (T j)) {χ ψ : ι → K}
    (hneq : χ ≠ ψ) (hψ : ∀ i, ψ i ∈ Λ i) {x : V} (hx : x ∈ joint_eigenspace T ψ) :
    joint_projector T Λ hcomm χ x = 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hneq
  unfold joint_projector
  rw [← Finset.noncommProd_erase_mul _ (Finset.mem_univ i),Module.End.mul_apply,
    spectral_projector_apply_other (T i) (Λ i) hi (hψ i) ((Submodule.mem_iInf _).mp hx i),map_zero]

/-- The image of the actual product is precisely the intersection of the
participating eigenspaces. -/
theorem joint_projector_range [Fintype ι] (T : ι → Module.End K V) (Λ : ι → Finset K)
    (hcomm : Pairwise fun i j => Commute (T i) (T j)) {χ : ι → K} (hχ : ∀ i, χ i ∈ Λ i)
    (hspan : ∀ i, ⨆ a ∈ Λ i, eigenspace (T i) a = ⊤) :
    LinearMap.range (joint_projector T Λ hcomm χ) = joint_eigenspace T χ := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    apply (Submodule.mem_iInf _).mpr
    intro i
    rw [← spectral_projector_range (T i) (Λ i) (hχ i) (hspan i)]
    let f := fun j => spectral_projector (T j) (Λ j) (χ j)
    have hF : ((Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute f) := by
      intro j _ k _ hjk
      exact spectral_projectors_commute (T j) (T k) (hcomm hjk) (Λ j) (Λ k) (χ j) (χ k)
    have he := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i) f hF
    let R := (Finset.univ.erase i).noncommProd f (fun _ hj _ hk hne => hF (Finset.mem_of_mem_erase hj)
      (Finset.mem_of_mem_erase hk) hne)
    refine ⟨R x,?_⟩
    change f i (R x) = joint_projector T Λ hcomm χ x
    exact LinearMap.congr_fun he x
  · intro x hx
    exact ⟨x,joint_projector_apply_same T Λ hcomm hχ hx⟩

/-- The joint projectors are idempotent, and products of projectors with
distinct labels vanish. -/
theorem joint_projectors_idempotent_and_mul_zero [Fintype ι] (T : ι → Module.End K V) (Λ : ι → Finset K)
    (hcomm : Pairwise fun i j => Commute (T i) (T j)) {χ ψ : ι → K}
    (hχ : ∀ i, χ i ∈ Λ i) (hψ : ∀ i, ψ i ∈ Λ i)
    (hspan : ∀ i, ⨆ a ∈ Λ i, eigenspace (T i) a = ⊤) :
    joint_projector T Λ hcomm χ * joint_projector T Λ hcomm χ = joint_projector T Λ hcomm χ ∧
      (χ ≠ ψ → joint_projector T Λ hcomm χ * joint_projector T Λ hcomm ψ = 0) := by
  constructor
  · ext x
    apply joint_projector_apply_same T Λ hcomm hχ
    rw [← joint_projector_range T Λ hcomm hχ hspan]
    exact ⟨x,rfl⟩
  · intro hneq
    ext x
    apply joint_projector_apply_other T Λ hcomm hneq hψ
    rw [← joint_projector_range T Λ hcomm hψ hspan]
    exact ⟨x,rfl⟩

/-- A spectral label chooses one listed eigenvalue for each member of a tuple. -/
abbrev SpectralLabel (Λ : ι → Finset K) := ∀ i, {a : K // a ∈ Λ i}

private def partial_joint_space (T : ι → Module.End K V) (s : Finset ι) (χ : ι → K) :
    Submodule K V :=
  ⨅ i ∈ s, eigenspace (T i) (χ i)

private theorem partial_joint_spaces_span (T : ι → Module.End K V) (Λ : ι → Finset K)
    (hcomm : Pairwise fun i j => Commute (T i) (T j))
    (hspan : ∀ i, ⨆ a ∈ Λ i, eigenspace (T i) a = ⊤) (s : Finset ι) :
    (⨆ χ : {f : ι → K // ∀ i ∈ s, f i ∈ Λ i}, partial_joint_space T s χ.val) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let q : {f : ι → K // ∀ i ∈ (∅ : Finset ι), f i ∈ Λ i} :=
      ⟨fun _ => 0,by simp⟩
    have hq : partial_joint_space T ∅ q.val = ⊤ := by simp [partial_joint_space]
    exact eq_top_iff.mpr (hq.ge.trans (le_iSup
      (fun χ : {f : ι → K // ∀ i ∈ (∅ : Finset ι), f i ∈ Λ i} => partial_joint_space T ∅ χ.val) q))
  | insert j s hj ih =>
    apply eq_top_iff.mpr
    rw [← ih]
    apply iSup_le
    intro χ x hx
    have hsum : (∑ a ∈ Λ j, (spectral_projector (T j) (Λ j) a) x) = x := by
      simpa only [LinearMap.sum_apply,Module.End.one_apply] using
        LinearMap.congr_fun (sum_spectral_projectors (T j) (Λ j) (hspan j)) x
    rw [← hsum]
    apply Submodule.sum_mem
    intro a ha
    let ψ : {f : ι → K // ∀ i ∈ insert j s, f i ∈ Λ i} :=
      ⟨Function.update χ.val j a,by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simpa only [Function.update_self] using ha
        · have hij : i ≠ j := fun h => hj (h ▸ hiS)
          simpa only [Function.update_of_ne hij] using χ.prop i hiS⟩
    refine (le_iSup (fun f : {f : ι → K // ∀ i ∈ insert j s, f i ∈ Λ i} =>
      partial_joint_space T (insert j s) f.val) ψ) ?_
    change _ ∈ ⨅ i ∈ insert j s, eigenspace (T i) (ψ.val i)
    apply (Submodule.mem_iInf _).mpr
    intro i
    apply (Submodule.mem_iInf _).mpr
    intro hi
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · change spectral_projector (T i) (Λ i) a x ∈ eigenspace (T i) (Function.update χ.val i a i)
      rw [Function.update_self,← spectral_projector_range (T i) (Λ i) ha (hspan i)]
      exact ⟨x,rfl⟩
    · have hij : i ≠ j := fun h => hj (h ▸ hiS)
      have hxi := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx i) hiS
      let P := spectral_projector (T j) (Λ j) a
      have hP : Commute (T i) P := commute_aeval_of_commute (hcomm hij) _
      have e := LinearMap.congr_fun hP.eq x
      change T i (P x) = P (T i x) at e
      change P x ∈ eigenspace (T i) (Function.update χ.val j a i)
      rw [Function.update_of_ne hij,Module.End.mem_eigenspace_iff,e,
        Module.End.mem_eigenspace_iff.mp hxi,map_smul]

/-- The finite set of participating spectral labels gives a spanning family
of actual joint eigenspaces. Some labels can have zero space. -/
theorem joint_spaces_span [Fintype ι] (T : ι → Module.End K V) (Λ : ι → Finset K)
    (hcomm : Pairwise fun i j => Commute (T i) (T j))
    (hspan : ∀ i, ⨆ a ∈ Λ i, eigenspace (T i) a = ⊤) :
    (⨆ χ : SpectralLabel Λ, joint_eigenspace T (fun i => (χ i).val)) = ⊤ := by
  classical
  apply eq_top_iff.mpr
  rw [← partial_joint_spaces_span T Λ hcomm hspan Finset.univ]
  apply iSup_le
  intro χ
  let ψ : SpectralLabel Λ := fun i => ⟨χ.val i,χ.prop i (Finset.mem_univ i)⟩
  simpa [joint_eigenspace,partial_joint_space,ψ] using
    (le_iSup (fun z : SpectralLabel Λ => joint_eigenspace T (fun i => (z i).val)) ψ)

/-- The sum of the genuine joint interpolation projectors is the identity. -/
theorem sum_joint_projectors [Fintype ι] [DecidableEq ι] (T : ι → Module.End K V) (Λ : ι → Finset K)
    (hcomm : Pairwise fun i j => Commute (T i) (T j))
    (hspan : ∀ i, ⨆ a ∈ Λ i, eigenspace (T i) a = ⊤) :
    (∑ χ : SpectralLabel Λ, joint_projector T Λ hcomm (fun i => (χ i).val)) = 1 := by
  classical
  let L := (∑ χ : SpectralLabel Λ, joint_projector T Λ hcomm (fun i => (χ i).val))
  have hk : (⨆ χ : SpectralLabel Λ, joint_eigenspace T (fun i => (χ i).val)) ≤ LinearMap.ker (L-1) := by
    refine iSup_le (fun ψ x hx => ?_)
    change L x-x=0
    apply sub_eq_zero.mpr
    unfold L
    rw [LinearMap.sum_apply,Finset.sum_eq_single ψ]
    · exact joint_projector_apply_same T Λ hcomm (fun i => (ψ i).prop) hx
    · intro χ _ hneq
      have h : (fun i => (χ i).val) ≠ fun i => (ψ i).val := by
        intro he
        apply hneq
        funext i
        exact Subtype.ext (congrFun he i)
      exact joint_projector_apply_other T Λ hcomm h (fun i => (ψ i).prop) hx
    · exact fun h => (h (Finset.mem_univ ψ)).elim
  rw [joint_spaces_span T Λ hcomm hspan] at hk
  ext x
  have h := hk (Submodule.mem_top : x ∈ (⊤ : Submodule K V))
  change L x-x=0 at h
  exact sub_eq_zero.mp h

section FiniteDimensional
variable [FiniteDimensional K V]

private noncomputable def eigenvalue_list (T : Module.End K V) : Finset K := by
  classical
  exact T.charpoly.roots.toFinset

private theorem mem_eigenvalue_list_iff (T : Module.End K V) (a : K) :
    a ∈ eigenvalue_list T ↔ T.HasEigenvalue a := by
  classical
  rw [eigenvalue_list,Multiset.mem_toFinset,Polynomial.mem_roots T.charpoly_monic.ne_zero,
    Module.End.hasEigenvalue_iff_isRoot_charpoly]

private theorem eigenvalue_list_spans (T : Module.End K V) (h : ⨆ a, eigenspace T a = ⊤) :
    (⨆ a ∈ eigenvalue_list T, eigenspace T a) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← h]
  apply iSup_le
  intro a
  by_cases ha : a ∈ eigenvalue_list T
  · exact (le_iSup_of_le a (le_iSup_of_le ha le_rfl))
  · have he : eigenspace T a = ⊥ := by
      by_contra hne
      exact ha ((mem_eigenvalue_list_iff T a).mpr hne)
    rw [he]
    exact bot_le

private theorem isFinitelySemisimple_of_eigenspaces_span (T : Module.End K V)
    (h : ⨆ a, eigenspace T a = ⊤) : T.IsFinitelySemisimple := by
  classical
  let Λ := eigenvalue_list T
  let p : K[X] := ∏ a ∈ Λ, (X-C a)
  have hp : p.Separable :=
    (Polynomial.separable_prod_X_sub_C_iff' (f := id)).mpr (fun _ _ _ _ e => e)
  apply Module.End.isFinitelySemisimple_iff_isSemisimple.mpr
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  apply end_eq_of_eq_on_eigenspaces T Λ (eigenvalue_list_spans T h)
  intro a ha x hx
  have ep : p.eval a = 0 := by
    dsimp [p]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ha (by simp)
  rw [aeval_apply_of_eigenvector T (Module.End.mem_eigenspace_iff.mp hx) p, ep,
    zero_smul,LinearMap.zero_apply]

/-- For a commuting family with split eigenspace decomposition, the joint
eigenspaces form an internal direct sum even for an infinite index type. -/
theorem commuting_joint_eigenspaces_internal [DecidableEq (ι → K)] (T : ι → Module.End K V)
    (hcomm : Pairwise fun i j => Commute (T i) (T j))
    (hdiag : ∀ i, ⨆ a, eigenspace (T i) a = ⊤) :
    DirectSum.IsInternal (joint_eigenspace T) := by
  classical
  have he (i : ι) (a : K) : maxGenEigenspace (T i) a = eigenspace (T i) a :=
    (isFinitelySemisimple_of_eigenspaces_span (T i) (hdiag i)).maxGenEigenspace_eq_eigenspace a
  have hMaps (i j : ι) (a : K) :
      MapsTo (T i) ((T j).maxGenEigenspace a) ((T j).maxGenEigenspace a) := by
    apply Module.End.mapsTo_maxGenEigenspace_of_comm
    rcases eq_or_ne i j with rfl | hne
    · exact Commute.refl _
    · exact hcomm hne.symm
  have hGen (i : ι) : ⨆ a, maxGenEigenspace (T i) a = ⊤ := by
    simpa only [he] using hdiag i
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T hMaps
    simpa only [joint_eigenspace,he] using hind
  · have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute T hcomm hGen
    simpa only [joint_eigenspace,he] using htop

omit [FiniteDimensional K V] in
/-- A basis consisting of eigenvectors supplies precisely the spanning
hypothesis for the operator's ordinary eigenspaces. -/
theorem eigenspaces_span_of_eigenbasis {α : Type*} (T : Module.End K V)
    (b : Basis α K V) (a : α → K) (h : ∀ i, T (b i) = a i • b i) :
    (⨆ a', eigenspace T a') = ⊤ := by
  apply eq_top_iff.mpr
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (le_iSup (eigenspace T) (a i)) (Module.End.mem_eigenspace_iff.mpr (h i))

/-- Commutation is equivalent to the existence of a joint eigenbasis when
each operator's ordinary eigenspaces span the given finite-dimensional space. -/
theorem commuting_iff_joint_eigenbasis (T : ι → Module.End K V)
    (hdiag : ∀ i, ⨆ a, eigenspace (T i) a = ⊤) :
    (Pairwise fun i j => Commute (T i) (T j)) ↔
      ∃ b : Basis (Σ χ : ι → K, Fin (finrank K (joint_eigenspace T χ))) K V,
        ∀ k i, T i (b k) = k.1 i • b k := by
  classical
  constructor
  · intro hcomm
    let H := commuting_joint_eigenspaces_internal T hcomm hdiag
    let B := fun χ => Module.finBasis K (joint_eigenspace T χ)
    refine ⟨H.collectedBasis B,fun k i => ?_⟩
    have hmem := H.collectedBasis_mem B k
    exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hmem i)
  · rintro ⟨b,hb⟩ i j _
    apply b.ext
    intro k
    change T i (T j (b k)) = T j (T i (b k))
    rw [hb k j,hb k i,map_smul,map_smul,hb k i,hb k j,smul_smul,smul_smul,mul_comm]

/-- The polynomial joint projectors resolve the direct sum indexed by the
finite products of the individual eigenvalue lists. -/
theorem finite_joint_eigenspaces_internal [Fintype ι]
    (T : ι → Module.End K V) (Λ : ι → Finset K) [DecidableEq (SpectralLabel Λ)]
    (hcomm : Pairwise fun i j => Commute (T i) (T j))
    (hspan : ∀ i, ⨆ a ∈ Λ i, eigenspace (T i) a = ⊤) :
    DirectSum.IsInternal (fun χ : SpectralLabel Λ => joint_eigenspace T (fun i => (χ i).val)) := by
  classical
  have hdiag (i : ι) : ⨆ a, eigenspace (T i) a = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hspan i]
    exact iSup_le fun a => iSup_le fun _ => le_iSup _ a
  have hi := (commuting_joint_eigenspaces_internal T hcomm hdiag).submodule_iSupIndep
  have hinj : Function.Injective (fun χ : SpectralLabel Λ => fun i => (χ i).val) := by
    intro χ ψ he
    funext i
    exact Subtype.ext (congrFun he i)
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (hi.comp hinj)
    (joint_spaces_span T Λ hcomm hspan)

end FiniteDimensional

end MathLibrary.LinearAlgebra.JointSpectralProjections
