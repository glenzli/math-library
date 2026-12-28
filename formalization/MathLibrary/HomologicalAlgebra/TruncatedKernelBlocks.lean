import MathLibrary.HomologicalAlgebra.TruncatedPowerRepresentatives
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.Projective

/-! # Recovering nilpotent block lengths from the true kernel dimensions

Use the actual PID primary decomposition over k[X], and transport it
to the genuine truncated quotient k[X]/(X^5). -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open scoped DirectSum BigOperators
open MathLibrary.HomologicalAlgebra
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod
open MathLibrary.HomologicalAlgebra.TruncatedPowerRepresentatives
namespace MathLibrary.HomologicalAlgebra.TruncatedKernelBlocks

noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "R" => Trunc k 5
local notation "X" => (Polynomial.X : P)
abbrev PBlock (n : ℕ) := P ⧸ polynomialPowerIdeal k n

section V
variable (V : Type u) [AddCommGroup V] [Module (Trunc k 5) V] [Module k V]
  [IsScalarTower k (Trunc k 5) V] [Module.Finite k V]

local instance polyModule : Module P V := Module.compHom V (red k 5)

local instance polyTower : IsScalarTower P R V :=
  IsScalarTower.of_algebraMap_smul (show ∀ (p : Polynomial k) (v : V),
    algebraMap (Polynomial k) (Trunc k 5) p • v = p • v from fun _ _ => rfl)

local instance basePolyTower : IsScalarTower k P V :=
  IsScalarTower.of_algebraMap_smul (by
    intro r v
    change red k 5 (Polynomial.C r) • v = r • v
    exact IsScalarTower.algebraMap_smul R r v)

omit [Module k V] [IsScalarTower k (Trunc k 5) V] [Module.Finite k V] in
theorem polynomial_smul (p : P) (v : V) : p•v=red k 5 p•v := rfl

omit [Module k V] [IsScalarTower k (Trunc k 5) V] [Module.Finite k V] in
theorem x5_annihilates (v : V) : (X^5) • v = 0 := by
  change red k 5 (X^5) • v=0
  rw [map_pow]
  change (x k 5)^5 • v=0
  rw [x_pow_m]
  exact zero_smul (Trunc k 5) v

/-- Reuse Mathlib's general PID primary-decomposition theorem. -/
theorem primary_decomposition :
    ∃ d : ℕ, ∃ l : Fin d → ℕ, Nonempty (V ≃ₗ[P] ((i : Fin d) → PBlock k (l i))) := by
  letI : Module.Finite P V := Module.Finite.of_restrictScalars_finite k P V
  have ht : Module.IsTorsion' V (Submonoid.powers X) := fun v =>
    ⟨⟨X^5,⟨5,rfl⟩⟩,x5_annihilates k V v⟩
  obtain ⟨d,l,⟨e⟩⟩ := Module.torsion_by_prime_power_decomposition
    Polynomial.irreducible_X ht
  exact ⟨d,l,⟨e.trans (DirectSum.linearEquivFunOnFintype P (Fin d) fun i => PBlock k (l i))⟩⟩

omit [Module k V] [IsScalarTower k (Trunc k 5) V] [Module.Finite k V] in
theorem length_le_five {d : ℕ} {l : Fin d → ℕ}
    (e : V ≃ₗ[P] ((i : Fin d) → PBlock k (l i))) (i : Fin d) : l i≤5 := by
  let v := e.symm (fun _ => 1)
  have hv := congrArg (fun w => e w i) (x5_annihilates k V v)
  change e ((X^5) • v) i=e 0 i at hv
  rw [e.map_smul,e.map_zero] at hv
  change (X^5) • e v i=0 at hv
  have he : e v i=1 := by
    change e (e.symm _) i=1
    simp
  rw [he] at hv
  change Ideal.Quotient.mk (polynomialPowerIdeal k (l i)) (X^5) * 1=0 at hv
  rw [mul_one,Ideal.Quotient.eq_zero_iff_mem,polynomialPowerIdeal,Ideal.mem_span_singleton] at hv
  exact (pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.irreducible_X.not_isUnit).mp hv

/-- The power action on the actual truncated module, not a separate model. -/
def powerAct (j : ℕ) : V →ₗ[R] V :=
  (x k 5)^j • LinearMap.id

def dker (j : ℕ) : ℕ := Module.finrank k (LinearMap.ker (powerAct k V j))

omit [Module k V] [IsScalarTower k (Trunc k 5) V] [Module.Finite k V] in
theorem powerAct_eq (j : ℕ) (v : V) :
    powerAct k V j v = (X^j) • v := by
  change (x k 5)^j • v=red k 5 (X^j) • v
  rw [map_pow]
  rfl

/-- The actual kernel on a finite product is the product of the actual
kernels in the primary summands. -/
def kernelPiEquiv {d : ℕ} {l : Fin d → ℕ}
    (e : V ≃ₗ[P] ((i : Fin d) → PBlock k (l i))) (j : ℕ) :
    LinearMap.ker (powerAct k V j) ≃ₗ[k]
      ((i : Fin d) → LinearMap.ker (polynomialCyclicMul k j (l i)).hom) where
  toFun v i := ⟨e v.val i,by
    have h := v.property
    rw [LinearMap.mem_ker,powerAct_eq] at h
    have he := congrArg (fun w => e w i) h
    change e ((X^j) • v.val) i=e 0 i at he
    rw [map_smul,map_zero] at he
    exact he⟩
  invFun f := ⟨e.symm (fun i=> (f i).val),by
    rw [LinearMap.mem_ker,powerAct_eq]
    apply e.injective
    rw [map_smul,map_zero,e.apply_symm_apply]
    funext i
    exact (f i).property⟩
  left_inv v := by
    apply Subtype.ext
    exact e.symm_apply_apply v.val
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
    exact congrFun ((e.restrictScalars k).map_smul c v.val) i

theorem cyclic_kernel_finrank (j a : ℕ) :
    Module.finrank k (LinearMap.ker (polynomialCyclicMul k j a).hom) = min j a := by
  rw [← ((polynomialCyclicKernelEquiv k j a).restrictScalars k).finrank_eq]
  change Module.finrank k (P ⧸ Ideal.span {X^(min j a)}) = _
  rw [finrank_quotient_span_eq_natDegree,Polynomial.natDegree_X_pow]

omit [Module.Finite k V] in
theorem kernel_dim_eq_sum_min {d : ℕ} {l : Fin d → ℕ}
    (e : V ≃ₗ[P] ((i : Fin d) → PBlock k (l i))) (j : ℕ) :
    dker k V j=∑ i, min j (l i) := by
  letI (i : Fin d) : Module.Finite k (LinearMap.ker (polynomialCyclicMul k j (l i)).hom) := by
    letI : Module.Finite k (PBlock k (min j (l i))) :=
      (show (X^(min j (l i))).Monic from Polynomial.monic_X_pow _).finite_adjoinRoot
    exact Module.Finite.equiv ((polynomialCyclicKernelEquiv k j (l i)).restrictScalars k)
  unfold dker
  rw [(kernelPiEquiv k V e j).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl (fun i _ => cyclic_kernel_finrank k j (l i))

end V

section Counts
variable {d : ℕ} (l : Fin d → ℕ)

def countGE (j : ℕ) : ℕ := (Finset.univ.filter fun i => j≤l i).card
def countEq (j : ℕ) : ℕ := (Finset.univ.filter fun i => l i=j).card

theorem min_sum_step (j : ℕ) :
    (∑ i, min (j+1) (l i)) = (∑ i, min j (l i))+countGE l (j+1) := by
  classical
  have h (i : Fin d) : min (j+1) (l i) =
      min j (l i)+(if j+1≤l i then 1 else 0) := by
    split_ifs <;> omega
  simp only [h,Finset.sum_add_distrib]
  rw [countGE,← Finset.sum_filter]
  simp

theorem ge_split (j : ℕ) :
    countGE l j=countEq l j+countGE l (j+1) := by
  classical
  have h : (Finset.univ.filter fun i => j≤l i) =
    (Finset.univ.filter fun i => l i=j) ∪ (Finset.univ.filter fun i => j+1≤l i) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.univ.filter fun i => l i=j)
      (Finset.univ.filter fun i => j+1≤l i) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
    omega
  unfold countGE countEq
  rw [h,Finset.card_union_of_disjoint hd]

theorem recovered_counts
    (_h0 : ∑ i, min 0 (l i)=0) (h1 : ∑ i, min 1 (l i)=4)
    (h2 : ∑ i, min 2 (l i)=7) (h3 : ∑ i, min 3 (l i)=9)
    (h4 : ∑ i, min 4 (l i)=10) (h5 : ∑ i, min 5 (l i)=10)
    (hle : ∀ i, l i≤5) :
    countEq l 1=1 ∧ countEq l 2=1 ∧ countEq l 3=1 ∧ countEq l 4=1 ∧ countEq l 5=0 := by
  have g1 := min_sum_step l 0
  have g2 := min_sum_step l 1
  have g3 := min_sum_step l 2
  have g4 := min_sum_step l 3
  have g5 := min_sum_step l 4
  have g6 : countGE l 6=0 := by
    unfold countGE
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    have := hle i
    omega
  have c1 := ge_split l 1
  have c2 := ge_split l 2
  have c3 := ge_split l 3
  have c4 := ge_split l 4
  have c5 := ge_split l 5
  norm_num at g1 g2 g3 g4 g5 c1 c2 c3 c4 c5
  omega

def expectedLength (j : Fin 4) := j.val+1

theorem exact_fiber (h : countEq l 1=1 ∧ countEq l 2=1 ∧ countEq l 3=1 ∧
    countEq l 4=1 ∧ countEq l 5=0) (j : Fin 4) :
    countEq l (expectedLength j)=1 := by
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

theorem finite_fiber_exists_unique (j : ℕ) (h : countEq l j=1) :
    ∃! i : Fin d, l i=j := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i,?_,?_⟩
  · have hs : i∈(Finset.univ.filter fun i=>l i=j) := by rw [hi]; simp
    exact (Finset.mem_filter.mp hs).2
  · intro x hx
    have hs : x∈(Finset.univ.filter fun i=>l i=j) := by simp [hx]
    rwa [hi,Finset.mem_singleton] at hs

theorem choose_positive_indices
    (hcounts : countEq l 1=1 ∧ countEq l 2=1 ∧ countEq l 3=1 ∧ countEq l 4=1 ∧ countEq l 5=0)
    (hle : ∀ i, l i≤5) :
    ∃ select : Fin 4 → Fin d, (∀ j, l (select j)=expectedLength j) ∧
      Function.Injective select ∧ (∀ i, 0<l i → ∃ j, select j=i) := by
  classical
  have h (j : Fin 4) := finite_fiber_exists_unique l (expectedLength j) (exact_fiber l hcounts j)
  choose select hselect huniq using h
  refine ⟨select,hselect,?_,?_⟩
  · intro i j he
    apply Fin.ext
    have ee := congrArg l he
    rw [hselect i,hselect j] at ee
    unfold expectedLength at ee
    omega
  · intro i hi
    have h5 : l i≠5 := by
      intro hi5
      have hm : i∈(Finset.univ.filter fun j => l j=5) := by simp [hi5]
      have hz := Finset.card_eq_zero.mp hcounts.2.2.2.2
      rw [hz] at hm
      exact Finset.notMem_empty i hm
    let j : Fin 4 := ⟨l i-1, by have := hle i; omega⟩
    have hj : expectedLength j=l i := by change l i-1+1=l i; omega
    exact ⟨j,(huniq j i hj.symm).symm⟩

end Counts

/-- The zero-exponent polynomial block has only the zero element. -/
theorem pblock_zero (v : PBlock k 0) : v=0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [Ideal.Quotient.eq_zero_iff_mem,polynomialPowerIdeal,Ideal.mem_span_singleton,pow_zero]
  exact one_dvd _

def pblockCongr {a b : ℕ} (h : a=b) : PBlock k a ≃ₗ[P] PBlock k b := by
  subst b
  exact LinearEquiv.refl P _

theorem block_poly_smul (a : ℕ) (ha : a≤5) (p : P) (v : PBlock k a) :
    blockPolynomialEquiv k 5 a ha (p•v)=red k 5 p•blockPolynomialEquiv k 5 a ha v := by
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective v
  change blockPolynomialEquiv k 5 a ha (Ideal.Quotient.mk (polynomialPowerIdeal k a) (p*q))=
    red k 5 p • blockPolynomialEquiv k 5 a ha (Ideal.Quotient.mk (polynomialPowerIdeal k a) q)
  rw [blockPolynomialEquiv_mk,blockPolynomialEquiv_mk]
  change blockRed k 5 a (red k 5 (p*q)) = blockRed k 5 a (red k 5 p)*blockRed k 5 a (red k 5 q)
  rw [map_mul,map_mul]

abbrev Desired := (j : Fin 4) → Block k 5 (expectedLength j)

local instance properBlockModule (n : ℕ) : Module (Trunc k 5) (Block k 5 n) :=
  Submodule.Quotient.module (blockIdeal k 5 n)

local instance desiredRModule : Module (Trunc k 5) (Desired k) :=
  @Pi.module (Fin 4) (fun j => Block k 5 (expectedLength j)) (Trunc k 5) _ _
    (fun j => properBlockModule k (expectedLength j))

section Reconstruction
variable (V : Type u) [AddCommGroup V] [Module (Trunc k 5) V] [Module k V]
  [IsScalarTower k (Trunc k 5) V] [Module.Finite k V]
attribute [local instance] polyModule polyTower basePolyTower

def selectedBlock {d : ℕ} {l : Fin d → ℕ} (select : Fin 4 → Fin d)
    (hs : ∀ j, l (select j)=expectedLength j) (j : Fin 4) :
    PBlock k (l (select j)) ≃ₗ[k] Block k 5 (expectedLength j) :=
  ((pblockCongr k (hs j)).restrictScalars k).trans
    (blockPolynomialEquiv k 5 (expectedLength j) (by unfold expectedLength; omega)).toLinearEquiv

theorem selectedBlock_smul {d : ℕ} {l : Fin d → ℕ} (select : Fin 4 → Fin d)
    (hs : ∀ j, l (select j)=expectedLength j) (j : Fin 4)
    (p : P) (v : PBlock k (l (select j))) :
    selectedBlock k select hs j (p•v) = red k 5 p • selectedBlock k select hs j v := by
  change blockPolynomialEquiv k 5 (expectedLength j) (by unfold expectedLength; omega) (pblockCongr k (hs j) (p•v)) = _
  rw [map_smul,block_poly_smul]
  rfl

/-- The four positive primary factors give an R-linear map to the exact
four textbook blocks. Zero-length factors do not contribute. -/
def recoveredMap {d : ℕ} {l : Fin d → ℕ} (E : V ≃ₗ[P] ((i : Fin d) → PBlock k (l i)))
    (select : Fin 4 → Fin d) (hs : ∀ j, l (select j)=expectedLength j) :
    V →ₗ[R] Desired k where
  toFun v j := selectedBlock k select hs j (E v (select j))
  map_add' v w := by
    funext j
    change selectedBlock k select hs j (E (v+w) (select j)) =
      selectedBlock k select hs j (E v (select j))+selectedBlock k select hs j (E w (select j))
    rw [map_add]
    exact map_add _ _ _
  map_smul' r v := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply]
    change selectedBlock k select hs j (E (p•v) (select j)) =
      red k 5 p • selectedBlock k select hs j (E v (select j))
    rw [E.map_smul]
    exact selectedBlock_smul k select hs j p _

omit [Module k V] [IsScalarTower k (Trunc k 5) V] [Module.Finite k V] in
theorem recoveredMap_bijective {d : ℕ} {l : Fin d → ℕ}
    (E : V ≃ₗ[P] ((i : Fin d) → PBlock k (l i)))
    (select : Fin 4 → Fin d) (hs : ∀ j, l (select j)=expectedLength j)
    (hinj : Function.Injective select) (hcover : ∀ i, 0<l i → ∃ j, select j=i) :
    Function.Bijective (recoveredMap k V E select hs) := by
  classical
  constructor
  · intro v w h
    apply E.injective
    funext i
    by_cases hi : 0<l i
    · obtain ⟨j,rfl⟩ := hcover i hi
      exact (selectedBlock k select hs j).injective (congrFun h j)
    · have hl : l i=0 := by omega
      have hs0 (z : PBlock k (l i)) : z=0 := by
        let e0 := pblockCongr k hl
        apply e0.injective
        rw [map_zero]
        exact pblock_zero k _
      rw [hs0 (E v i),hs0 (E w i)]
  · intro z
    let f : (i : Fin d) → PBlock k (l i) := fun i =>
      if hi : ∃ j,select j=i then
        (pblockCongr k (congrArg l hi.choose_spec)) ((selectedBlock k select hs hi.choose).symm (z hi.choose))
      else 0
    refine ⟨E.symm f,?_⟩
    funext j
    change selectedBlock k select hs j (E (E.symm f) (select j))=z j
    rw [E.apply_symm_apply]
    have hj : ∃ x, select x=select j := ⟨j,rfl⟩
    dsimp only [f]
    rw [dif_pos hj]
    have hchoose : hj.choose=j := hinj hj.choose_spec
    have helper (j' : Fin 4) (h : j'=j) (he : select j'=select j) :
        selectedBlock k select hs j ((pblockCongr k (congrArg l he))
          ((selectedBlock k select hs j').symm (z j'))) = z j := by
      subst j'
      exact (selectedBlock k select hs j).apply_symm_apply _
    exact helper hj.choose hchoose hj.choose_spec

/-- The requested arbitrary R-module with these actual dimensions is
R-linearly isomorphic to exactly M₁⊕M₂⊕M₃⊕M₄ (a finite product). -/
theorem exercise_block_equiv
    (h0 : dker k V 0=0) (h1 : dker k V 1=4) (h2 : dker k V 2=7)
    (h3 : dker k V 3=9) (h4 : dker k V 4=10) (h5 : dker k V 5=10) :
    Nonempty (V ≃ₗ[R] Desired k) := by
  classical
  obtain ⟨d,l,⟨E⟩⟩ := primary_decomposition k V
  have he0 := kernel_dim_eq_sum_min k V E 0
  have he1 := kernel_dim_eq_sum_min k V E 1
  have he2 := kernel_dim_eq_sum_min k V E 2
  have he3 := kernel_dim_eq_sum_min k V E 3
  have he4 := kernel_dim_eq_sum_min k V E 4
  have he5 := kernel_dim_eq_sum_min k V E 5
  have hle := length_le_five k V E
  have hc := recovered_counts l (he0.symm.trans h0) (he1.symm.trans h1)
    (he2.symm.trans h2) (he3.symm.trans h3) (he4.symm.trans h4) (he5.symm.trans h5) hle
  obtain ⟨select,hs,hinj,hcover⟩ := choose_positive_indices l hc hle
  exact ⟨LinearEquiv.ofBijective (recoveredMap k V E select hs)
    (recoveredMap_bijective k V E select hs hinj hcover)⟩

end Reconstruction

/-- Each proper nonzero cyclic block is genuinely nonprojective:
a projective section would simultaneously be 1 mod X^a and annihilated
by X^a in the true truncated ring, which is impossible. -/
theorem proper_block_not_projective (a : ℕ) (ha : 0<a) (h5 : a<5) :
    ¬Module.Projective R (Block k 5 a) := by
  intro hp
  letI := hp
  obtain ⟨s,hs⟩ := Module.projective_lifting_property
    (q k 5 a) (LinearMap.id : Block k 5 a →ₗ[R] Block k 5 a)
    ((blockIdeal k 5 a : Submodule R R).mkQ_surjective)
  have hgen : q k 5 a (s (gen k 5 a)) = gen k 5 a := by
    exact LinearMap.congr_fun hs (gen k 5 a)
  have hz : (x k 5)^a • s (gen k 5 a)=0 := by
    rw [← map_smul,gen_annihilated,map_zero]
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (s (gen k 5 a))
  have hp' : red k 5 p = s (gen k 5 a) := hp
  rw [← hp'] at hz hgen
  have hd : X^(5-a) ∣ p := by
    change regularMul k 5 a (red k 5 p)=0 at hz
    exact (regularMul_kernel_red k 5 a p).mp hz
  have hdiff : X^a ∣ p-1 := by
    apply (block_proj_zero k 5 a (by omega) (p-1)).mp
    change blockProjAlg k 5 a (p-1)=0
    rw [map_sub]
    change q k 5 a (red k 5 p)-q k 5 a (red k 5 1)=0
    rw [map_one,hgen,sub_self]
  have hxp : X ∣ p := (show X∣X^(5-a) from dvd_pow_self _ (by omega)).trans hd
  have hxs : X ∣ p-1 := (dvd_pow_self _ (by omega : a≠0)).trans hdiff
  have hone := dvd_sub hxp hxs
  have hone' : X ∣ (1:P) := by simpa using hone
  exact Polynomial.irreducible_X.not_isUnit (isUnit_iff_dvd_one.mpr hone')

theorem desired_finrank : (∑ j : Fin 4, Module.finrank k (Block k 5 (expectedLength j)))=10 := by
  have h (j : Fin 4) : Module.finrank k (Block k 5 (expectedLength j))=expectedLength j :=
    block_finrank k 5 _ (by unfold expectedLength; omega)
  simp_rw [h]
  norm_num [Fin.sum_univ_four,expectedLength]

theorem desired_not_projective : ¬Module.Projective R (Desired k) := by
  intro hp
  letI := hp
  let incl : Block k 5 (expectedLength 0) →ₗ[R] Desired k :=
    LinearMap.single (Trunc k 5) (fun j : Fin 4 => Block k 5 (expectedLength j)) 0
  let proj : Desired k →ₗ[R] Block k 5 (expectedLength 0) := LinearMap.proj 0
  have hsplit : proj.comp incl = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (Pi.single (0:Fin 4) x : Desired k) 0 = x
    simp
  have h : Module.Projective R (Block k 5 (expectedLength 0)) :=
    @Module.Projective.of_split (Trunc k 5) _ (Block k 5 (expectedLength 0)) _ _
      (Desired k) _ _ hp incl proj hsplit
  exact proper_block_not_projective k 1 (by decide) (by decide) h

section Exercise
variable (V : Type u) [AddCommGroup V] [Module (Trunc k 5) V] [Module k V]
  [IsScalarTower k (Trunc k 5) V] [Module.Finite k V]

/-- Full requested conclusion on an arbitrary module with the actual
kernel dimensions 0,4,7,9,10,10: one block of each length 1–4, none of
length 5, total dimension ten, and genuine module nonprojectivity. -/
theorem exercise_complete
    (h0 : dker k V 0=0) (h1 : dker k V 1=4) (h2 : dker k V 2=7)
    (h3 : dker k V 3=9) (h4 : dker k V 4=10) (h5 : dker k V 5=10) :
    Nonempty (V ≃ₗ[R] Desired k) ∧ Module.finrank k V=10 ∧ ¬Module.Projective R V := by
  obtain ⟨E⟩ := exercise_block_equiv k V h0 h1 h2 h3 h4 h5
  refine ⟨⟨E⟩,?_,?_⟩
  · have hz : powerAct k V 5=0 := by
      ext v
      change (x k 5)^5 • v=0
      rw [x_pow_m]
      exact zero_smul (Trunc k 5) v
    have ht : LinearMap.ker (powerAct k V 5)=⊤ := by rw [hz,LinearMap.ker_zero]
    unfold dker at h5
    rw [ht] at h5
    exact ((Submodule.topEquiv : (⊤ : Submodule (Trunc k 5) V) ≃ₗ[Trunc k 5] V).restrictScalars k).finrank_eq.symm.trans h5
  · intro hp
    letI := hp
    exact desired_not_projective k (Module.Projective.of_equiv E)

end Exercise

section FiniteOverTrunc
variable (V : Type u) [AddCommGroup V] [Module (Trunc k 5) V] [Module k V]
  [IsScalarTower k (Trunc k 5) V] [Module.Finite (Trunc k 5) V]

/-- The textbook's finite generation hypothesis over the actual
truncated ring suffices, since that ring is finite over k by monicity
of X⁵. This introduces no additional finite-dimensionality assumption. -/
theorem exercise_complete_finite_R
    (h0 : dker k V 0=0) (h1 : dker k V 1=4) (h2 : dker k V 2=7)
    (h3 : dker k V 3=9) (h4 : dker k V 4=10) (h5 : dker k V 5=10) :
    Nonempty (V ≃ₗ[R] Desired k) ∧ Module.finrank k V=10 ∧ ¬Module.Projective R V := by
  letI : Module.Finite k (Trunc k 5) :=
    (show (X^5).Monic from Polynomial.monic_X_pow 5).finite_adjoinRoot
  letI : Module.Finite k V := Module.Finite.trans (Trunc k 5) V
  exact exercise_complete k V h0 h1 h2 h3 h4 h5

end FiniteOverTrunc

end
end MathLibrary.HomologicalAlgebra.TruncatedKernelBlocks
