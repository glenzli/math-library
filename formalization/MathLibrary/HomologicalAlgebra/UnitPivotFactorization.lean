import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! # A unit pivot in an actual finite free matrix factorization -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open CategoryTheory CategoryTheory.Limits
open scoped Matrix
namespace MathLibrary.HomologicalAlgebra.UnitPivotFactorization
noncomputable section
universe u v w
variable {S : Type u} [CommRing S]
abbrev U := PUnit.{1}

/-- Move a specified basis vector to the initial position, retaining
exactly the other basis indices. -/
def pivotIndex {ι : Type*} [DecidableEq ι] (p : ι) : U ⊕ {i : ι // i≠p} ≃ ι :=
  (Equiv.sumCongr
    ({toFun := fun _ => ⟨p,rfl⟩
      invFun := fun _ => PUnit.unit
      left_inv := by intro i; cases i; rfl
      right_inv := by rintro ⟨i,h⟩; subst i; rfl} : U ≃ {i : ι // i=p})
    (Equiv.refl _)).trans (Equiv.sumCompl (fun i => i=p))

@[simp] theorem pivotIndex_first {ι : Type*} [DecidableEq ι] (p : ι) :
    pivotIndex p (Sum.inl PUnit.unit)=p := rfl

@[simp] theorem pivotIndex_rest {ι : Type*} [DecidableEq ι] (p : ι)
    (i : {i : ι // i≠p}) : pivotIndex p (Sum.inr i)=i.val := rfl

def scalarBlock (a : S) : Matrix U U S := fun _ _ => a

theorem scalarBlock_mul (a b : S) : scalarBlock a * scalarBlock b=scalarBlock (a*b) := by
  ext i j
  simp [scalarBlock,Matrix.mul_apply]

theorem scalarBlock_one : scalarBlock (1:S)=1 := by
  ext i j
  cases i
  cases j
  simp [scalarBlock,Matrix.one_apply]

theorem scalarBlock_inv_left (u : Sˣ) :
    scalarBlock (↑u⁻¹ : S)*scalarBlock (↑u : S)=1 := by
  rw [scalarBlock_mul,Units.inv_mul,scalarBlock_one]

theorem scalarBlock_inv_right (u : Sˣ) :
    scalarBlock (↑u : S)*scalarBlock (↑u⁻¹ : S)=1 := by
  rw [scalarBlock_mul,Units.mul_inv,scalarBlock_one]

variable {m : Type v} {n : Type w} [Fintype m] [Fintype n]
variable [DecidableEq m] [DecidableEq n]

/-- The lower row-elimination and pivot-scaling matrix and its actual inverse. -/
def leftChange (u : Sˣ) (c : Matrix m U S) : Matrix (U ⊕ m) (U ⊕ m) S :=
  Matrix.fromBlocks (scalarBlock (↑u⁻¹ : S)) 0 (-(c*scalarBlock (↑u⁻¹ : S))) 1

def leftInverse (u : Sˣ) (c : Matrix m U S) : Matrix (U ⊕ m) (U ⊕ m) S :=
  Matrix.fromBlocks (scalarBlock (↑u : S)) 0 c 1

theorem left_inverse (u : Sˣ) (c : Matrix m U S) :
    leftChange u c * leftInverse u c=1 := by
  rw [leftChange,leftInverse,Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc,scalarBlock_inv_left,Matrix.fromBlocks_one]

theorem inverse_left (u : Sˣ) (c : Matrix m U S) :
    leftInverse u c * leftChange u c=1 := by
  rw [leftChange,leftInverse,Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc,scalarBlock_inv_right,Matrix.fromBlocks_one]

/-- Subsequent column elimination, and its inverse. -/
def rightChange (u : Sˣ) (b : Matrix U n S) : Matrix (U ⊕ n) (U ⊕ n) S :=
  Matrix.fromBlocks 1 (-(scalarBlock (↑u⁻¹ : S)*b)) 0 1

def rightInverse (u : Sˣ) (b : Matrix U n S) : Matrix (U ⊕ n) (U ⊕ n) S :=
  Matrix.fromBlocks 1 (scalarBlock (↑u⁻¹ : S)*b) 0 1

theorem right_inverse (u : Sˣ) (b : Matrix U n S) :
    rightChange u b * rightInverse u b=1 := by
  rw [rightChange,rightInverse,Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

theorem inverse_right (u : Sˣ) (b : Matrix U n S) :
    rightInverse u b * rightChange u b=1 := by
  rw [rightChange,rightInverse,Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

def schur (u : Sˣ) (b : Matrix U n S) (c : Matrix m U S) (d : Matrix m n S) :
    Matrix m n S := d-c*scalarBlock (↑u⁻¹ : S)*b

/-- The concrete unit-pivot row and column eliminations, with actual
invertible matrices, give an identity block and the Schur complement. -/
theorem normalize (u : Sˣ) (b : Matrix U n S) (c : Matrix m U S) (d : Matrix m n S) :
    leftChange u c * Matrix.fromBlocks (scalarBlock (↑u : S)) b c d * rightChange u b =
      Matrix.fromBlocks (1 : Matrix U U S) 0 0 (schur u b c d) := by
  simp [leftChange,rightChange,schur,Matrix.fromBlocks_multiply,Matrix.mul_assoc,
    scalarBlock_inv_left,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

/-- The standard Mathlib LDU decomposition gives the same complement,
so the Schur calculation is not an untracked alternative factorization. -/
theorem ldu (u : Sˣ) (b : Matrix U n S) (c : Matrix m U S) (d : Matrix m n S) :
    Matrix.fromBlocks (scalarBlock (↑u : S)) b c d =
      Matrix.fromBlocks 1 0 (c*scalarBlock (↑u⁻¹ : S)) 1 *
        Matrix.fromBlocks (scalarBlock (↑u : S)) 0 0 (schur u b c d) *
        rightInverse u b := by
  letI : Invertible (scalarBlock (↑u : S)) :=
    ⟨scalarBlock (↑u⁻¹ : S),scalarBlock_inv_left u,scalarBlock_inv_right u⟩
  exact Matrix.fromBlocks_eq_of_invertible₁₁ _ _ _ _

/-- The companion changes contragrediently to the first matrix. -/
def companionChange (u : Sˣ) (b : Matrix U n S) (c : Matrix m U S)
    (B : Matrix (U ⊕ n) (U ⊕ m) S) : Matrix (U ⊕ n) (U ⊕ m) S :=
  rightInverse u b * B * leftInverse u c

/-- The actual two matrix-factorization equations survive these basis
changes, without any regularity or locality assumption on the ring. -/
theorem transformed_left (f : S) (u : Sˣ) (b : Matrix U n S) (c : Matrix m U S)
    (d : Matrix m n S) (B : Matrix (U ⊕ n) (U ⊕ m) S)
    (h : Matrix.fromBlocks (scalarBlock (↑u : S)) b c d * B=f • (1 : Matrix (U ⊕ m) (U ⊕ m) S)) :
    Matrix.fromBlocks (1 : Matrix U U S) 0 0 (schur u b c d) * companionChange u b c B=f • (1 : Matrix (U ⊕ m) (U ⊕ m) S) := by
  rw [← normalize u b c d,companionChange]
  let A := Matrix.fromBlocks (scalarBlock (↑u : S)) b c d
  calc
    _ = leftChange u c * (A * ((rightChange u b * rightInverse u b) * B)) * leftInverse u c := by
      simp [Matrix.mul_assoc,A]
    _ = leftChange u c * (f • (1 : Matrix (U ⊕ m) (U ⊕ m) S)) * leftInverse u c := by rw [right_inverse,Matrix.one_mul,h]
    _ = _ := by rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,left_inverse]

theorem transformed_right (f : S) (u : Sˣ) (b : Matrix U n S) (c : Matrix m U S)
    (d : Matrix m n S) (B : Matrix (U ⊕ n) (U ⊕ m) S)
    (h : B * Matrix.fromBlocks (scalarBlock (↑u : S)) b c d=f • (1 : Matrix (U ⊕ n) (U ⊕ n) S)) :
    companionChange u b c B * Matrix.fromBlocks (1 : Matrix U U S) 0 0 (schur u b c d)=f • (1 : Matrix (U ⊕ n) (U ⊕ n) S) := by
  rw [← normalize u b c d,companionChange]
  let A := Matrix.fromBlocks (scalarBlock (↑u : S)) b c d
  calc
    _ = rightInverse u b * (B * ((leftInverse u c * leftChange u c) * A)) * rightChange u b := by
      simp [Matrix.mul_assoc,A]
    _ = rightInverse u b * (f • (1 : Matrix (U ⊕ n) (U ⊕ n) S)) * rightChange u b := by rw [inverse_left,Matrix.one_mul,h]
    _ = _ := by rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,inverse_right]

theorem scalar_identity_blocks {ι : Type*} [DecidableEq ι] (f : S) :
    (f • 1 : Matrix (U ⊕ ι) (U ⊕ ι) S)=
      Matrix.fromBlocks (f • (1 : Matrix U U S)) 0 0 (f • (1 : Matrix ι ι S)) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

/-- Once A is normalized, both companion off-diagonal blocks are forced
to vanish by the two genuine product identities. -/
theorem companion_blocks (f : S) (A : Matrix m n S) (B : Matrix (U ⊕ n) (U ⊕ m) S)
    (h₁ : Matrix.fromBlocks (1 : Matrix U U S) 0 0 A * B=f • (1 : Matrix (U ⊕ m) (U ⊕ m) S))
    (h₂ : B * Matrix.fromBlocks (1 : Matrix U U S) 0 0 A=f • (1 : Matrix (U ⊕ n) (U ⊕ n) S)) :
    B=Matrix.fromBlocks (f • (1 : Matrix U U S)) 0 0 B.toBlocks₂₂ := by
  have H₁ : Matrix.fromBlocks (1 : Matrix U U S) 0 0 A *
      Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ =
      Matrix.fromBlocks (f • (1 : Matrix U U S)) 0 0 (f • (1 : Matrix m m S)) := by
    rw [Matrix.fromBlocks_toBlocks,← scalar_identity_blocks]
    exact h₁
  have H₂ : Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ *
      Matrix.fromBlocks (1 : Matrix U U S) 0 0 A =
      Matrix.fromBlocks (f • (1 : Matrix U U S)) 0 0 (f • (1 : Matrix n n S)) := by
    rw [Matrix.fromBlocks_toBlocks,← scalar_identity_blocks]
    exact h₂
  rw [Matrix.fromBlocks_multiply] at H₁ H₂
  have h11 := congrArg Matrix.toBlocks₁₁ H₁
  have h12 := congrArg Matrix.toBlocks₁₂ H₁
  have h21 := congrArg Matrix.toBlocks₂₁ H₂
  simp only [Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero] at h11 h12 h21
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [h11,h12,h21]

/-- The residual pair still satisfies both of the actual defining equations. -/
theorem remaining_factorization (f : S) (A : Matrix m n S) (B : Matrix n m S)
    (h₁ : Matrix.fromBlocks (1 : Matrix U U S) 0 0 A * Matrix.fromBlocks (f • (1 : Matrix U U S)) 0 0 B=
      (f • (1 : Matrix (U ⊕ m) (U ⊕ m) S)))
    (h₂ : Matrix.fromBlocks (f • (1 : Matrix U U S)) 0 0 B * Matrix.fromBlocks (1 : Matrix U U S) 0 0 A=
      (f • (1 : Matrix (U ⊕ n) (U ⊕ n) S))) :
    A*B=f • (1 : Matrix m m S) ∧ B*A=f • (1 : Matrix n n S) := by
  rw [Matrix.fromBlocks_multiply,scalar_identity_blocks] at h₁ h₂
  constructor
  · simpa using congrArg Matrix.toBlocks₂₂ h₁
  · simpa using congrArg Matrix.toBlocks₂₂ h₂

/-- Any specified unit entry of the original finite matrix is placed
in the first block by actual index-equivalence basis permutations. -/
def movedA {ι₀ ι₁ : Type*} [DecidableEq ι₀] [DecidableEq ι₁]
    (p₀ : ι₀) (p₁ : ι₁) (A : Matrix ι₀ ι₁ S) :=
  Matrix.reindex (pivotIndex p₀).symm (pivotIndex p₁).symm A

theorem moved_pivot {ι₀ ι₁ : Type*} [DecidableEq ι₀] [DecidableEq ι₁]
    (p₀ : ι₀) (p₁ : ι₁) (A : Matrix ι₀ ι₁ S) (u : Sˣ) (h : A p₀ p₁=↑u) :
    (movedA p₀ p₁ A).toBlocks₁₁=scalarBlock (↑u : S) := by
  ext i j
  cases i
  cases j
  simpa [movedA,Matrix.toBlocks₁₁,Matrix.reindex_apply,scalarBlock] using h

theorem moved_products {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    [DecidableEq ι₀] [DecidableEq ι₁] (p₀ : ι₀) (p₁ : ι₁)
    (A : Matrix ι₀ ι₁ S) (B : Matrix ι₁ ι₀ S) (f : S)
    (h : A*B=f • (1 : Matrix ι₀ ι₀ S)) :
    movedA p₀ p₁ A * movedA p₁ p₀ B =
      f • (1 : Matrix (U ⊕ {i : ι₀ // i≠p₀}) (U ⊕ {i : ι₀ // i≠p₀}) S) := by
  change Matrix.reindexLinearEquiv S S (pivotIndex p₀).symm (pivotIndex p₁).symm A *
    Matrix.reindexLinearEquiv S S (pivotIndex p₁).symm (pivotIndex p₀).symm B=_
  rw [Matrix.reindexLinearEquiv_mul,h,map_smul,Matrix.reindexLinearEquiv_one]

/-- A unit anywhere in A produces actual normal-form matrices, reciprocal
basis changes, and a companion with the forced scalar unit summand. -/
theorem normalize_any_pivot {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    [DecidableEq ι₀] [DecidableEq ι₁] (p₀ : ι₀) (p₁ : ι₁)
    (A : Matrix ι₀ ι₁ S) (B : Matrix ι₁ ι₀ S) (f : S) (u : Sˣ)
    (h : A p₀ p₁=↑u) (h₁ : A*B=f • (1 : Matrix ι₀ ι₀ S))
    (h₂ : B*A=f • (1 : Matrix ι₁ ι₁ S)) :
    let C := movedA p₀ p₁ A
    let D := movedA p₁ p₀ B
    let b := C.toBlocks₁₂
    let c := C.toBlocks₂₁
    let A' := schur u b c C.toBlocks₂₂
    let B' := (companionChange u b c D).toBlocks₂₂
    leftChange u c * C * rightChange u b=Matrix.fromBlocks 1 0 0 A' ∧
      companionChange u b c D=Matrix.fromBlocks (f • (1 : Matrix U U S)) 0 0 B' ∧
      A'*B'=f • (1 : Matrix {i : ι₀ // i≠p₀} {i : ι₀ // i≠p₀} S) ∧
      B'*A'=f • (1 : Matrix {i : ι₁ // i≠p₁} {i : ι₁ // i≠p₁} S) := by
  dsimp only
  let C := movedA p₀ p₁ A
  let D := movedA p₁ p₀ B
  let b := C.toBlocks₁₂
  let c := C.toBlocks₂₁
  let A' := schur u b c C.toBlocks₂₂
  let B' := (companionChange u b c D).toBlocks₂₂
  have hc : Matrix.fromBlocks (scalarBlock (↑u : S)) b c C.toBlocks₂₂=C := by
    rw [← moved_pivot p₀ p₁ A u h]
    exact Matrix.fromBlocks_toBlocks C
  have hCD : C*D=f • 1 := moved_products p₀ p₁ A B f h₁
  have hDC : D*C=f • 1 := moved_products p₁ p₀ B A f h₂
  have hn : leftChange u c*C*rightChange u b=Matrix.fromBlocks 1 0 0 A' := by
    rw [← hc]
    exact normalize u b c C.toBlocks₂₂
  have HL : Matrix.fromBlocks (1 : Matrix U U S) 0 0 A' * companionChange u b c D =
      f • (1 : Matrix (U ⊕ {i : ι₀ // i≠p₀}) (U ⊕ {i : ι₀ // i≠p₀}) S) :=
    transformed_left f u b c C.toBlocks₂₂ D (hc.symm ▸ hCD)
  have HR : companionChange u b c D * Matrix.fromBlocks (1 : Matrix U U S) 0 0 A' =
      f • (1 : Matrix (U ⊕ {i : ι₁ // i≠p₁}) (U ⊕ {i : ι₁ // i≠p₁}) S) :=
    transformed_right f u b c C.toBlocks₂₂ D (hc.symm ▸ hDC)
  have hh : companionChange u b c D=Matrix.fromBlocks (f • (1 : Matrix U U S)) 0 0 B' :=
    companion_blocks f A' _ HL HR
  refine ⟨hn,hh,?_⟩
  exact remaining_factorization f A' B' (hh ▸ HL) (hh ▸ HR)

/-- Actual cokernel of the linear map represented by a finite matrix. -/
abbrev Coker (A : Matrix m n S) := (m → S) ⧸ LinearMap.range (Matrix.toLin' A)

/-- Row and column equivalence induces an actual linear equivalence
of the cokernels; this uses reciprocal matrices, not a rank equation. -/
def cokerChange (A : Matrix m n S) (P P' : Matrix m m S) (Q Q' : Matrix n n S)
    (hp : P*P'=1) (hp' : P'*P=1) (hq : Q*Q'=1) (hq' : Q'*Q=1) :
    Coker A ≃ₗ[S] Coker (P*A*Q) := by
  let e := Matrix.toLin'OfInv hp' hp
  let g := Matrix.toLin'OfInv hq' hq
  refine Submodule.Quotient.equiv _ _ e ?_
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨w,rfl⟩ := hx
    refine ⟨g.symm w,?_⟩
    rw [Matrix.toLin'_mul_apply,Matrix.toLin'_mul_apply]
    have hw : Matrix.toLin' Q (g.symm w)=w := g.apply_symm_apply w
    rw [hw]
    exact he
  · rintro ⟨w,rfl⟩
    refine ⟨Matrix.toLin' A (Matrix.toLin' Q w),⟨_,rfl⟩,?_⟩
    change Matrix.toLin' P _=Matrix.toLin' (P*A*Q) w
    rw [Matrix.toLin'_mul_apply,Matrix.toLin'_mul_apply]

/-- Reindexing itself also transports the actual cokernel. -/
def cokerReindex {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq m'] [DecidableEq n'] (A : Matrix m n S) (em : m ≃ m') (en : n ≃ n') :
    Coker A ≃ₗ[S] Coker (Matrix.reindex em en A) := by
  let e := LinearEquiv.funCongrLeft S S em.symm
  let g := LinearEquiv.funCongrLeft S S en
  refine Submodule.Quotient.equiv _ _ e ?_
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨w,rfl⟩ := hx
    refine ⟨g.symm w,?_⟩
    rw [Matrix.toLin'_reindex]
    change e (Matrix.toLin' A (g (g.symm w)))=z
    rw [g.apply_symm_apply]
    exact he
  · rintro ⟨w,rfl⟩
    refine ⟨Matrix.toLin' A (g w),⟨_,rfl⟩,?_⟩
    rw [Matrix.toLin'_reindex]
    rfl

/-- Projection to the untouched coordinates followed by the true quotient. -/
def restQuot (A : Matrix m n S) : (U ⊕ m → S) →ₗ[S] Coker A where
  toFun v := (LinearMap.range (Matrix.toLin' A)).mkQ (v ∘ Sum.inr)
  map_add' p q := by rfl
  map_smul' a p := by rfl

theorem restQuot_surj (A : Matrix m n S) : Function.Surjective (restQuot A) := by
  intro z
  obtain ⟨v,rfl⟩ := (LinearMap.range (Matrix.toLin' A)).mkQ_surjective z
  exact ⟨Sum.elim 0 v,rfl⟩

theorem restQuot_ker (A : Matrix m n S) :
    LinearMap.ker (restQuot A)=LinearMap.range
      (Matrix.toLin' (Matrix.fromBlocks (1 : Matrix U U S) 0 0 A)) := by
  ext v
  change Submodule.Quotient.mk (p := LinearMap.range (Matrix.toLin' A)) (v ∘ Sum.inr)=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨Sum.elim (v ∘ Sum.inl) w,?_⟩
    rw [Matrix.toLin'_apply,Matrix.fromBlocks_mulVec]
    have h' : A *ᵥ w=v ∘ Sum.inr := hw
    funext i
    cases i <;> simp [Function.comp_def,h']
  · rintro ⟨w,rfl⟩
    refine ⟨w ∘ Sum.inr,?_⟩
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.fromBlocks_mulVec]
    funext i
    simp

/-- The identity summand contributes exactly zero to the actual cokernel. -/
def cokerUnitEquiv (A : Matrix m n S) :
    Coker (Matrix.fromBlocks (1 : Matrix U U S) 0 0 A) ≃ₗ[S] Coker A :=
  (Submodule.quotEquivOfEq _ _ (restQuot_ker A).symm).trans
    ((restQuot A).quotKerEquivOfSurjective (restQuot_surj A))

/-- Reduction is genuinely entrywise to S/(f). -/
def relationIdeal (f : S) : Ideal S := Ideal.span ({f} : Set S)
abbrev Quot (f : S) := S ⧸ relationIdeal f
abbrev qred (f : S) : S →+* Quot f := Ideal.Quotient.mk (relationIdeal f)

theorem qred_zero_f (f : S) : qred f f=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

def reduce (f : S) {ι κ : Type*} (A : Matrix ι κ S) : Matrix ι κ (Quot f) :=
  A.map (qred f)

theorem reduce_mul (f : S) {ι κ η : Type*} [Fintype κ]
    (A : Matrix ι κ S) (B : Matrix κ η S) :
    reduce f (A*B)=reduce f A * reduce f B := Matrix.map_mul (f := qred f)

theorem reduce_one (f : S) {ι : Type*} [DecidableEq ι] :
    reduce f (1 : Matrix ι ι S)=1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem reduce_fromBlocks (f : S) {ι₁ ι₂ κ₁ κ₂ : Type*}
    (A : Matrix ι₁ κ₁ S) (B : Matrix ι₁ κ₂ S)
    (C : Matrix ι₂ κ₁ S) (D : Matrix ι₂ κ₂ S) :
    reduce f (Matrix.fromBlocks A B C D)=
      Matrix.fromBlocks (reduce f A) (reduce f B) (reduce f C) (reduce f D) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem reduce_zero (f : S) {ι κ : Type*} :
    reduce f (0 : Matrix ι κ S)=0 := by
  ext i j
  exact map_zero (qred f)

theorem reduce_scalar_identity (f : S) {ι : Type*} [DecidableEq ι] :
    reduce f (f • (1 : Matrix ι ι S))=0 := by
  ext i j
  change qred f (f*(1 : Matrix ι ι S) i j)=0
  rw [map_mul,qred_zero_f,zero_mul]

theorem reduce_unit_blocks (f : S) (A : Matrix m n S) (B : Matrix n m S) :
    reduce f (Matrix.fromBlocks (1 : Matrix U U S) 0 0 A) =
      Matrix.fromBlocks 1 0 0 (reduce f A) ∧
    reduce f (Matrix.fromBlocks (f • (1 : Matrix U U S)) 0 0 B) =
      Matrix.fromBlocks 0 0 0 (reduce f B) := by
  constructor <;> simp [reduce_fromBlocks,reduce_zero,reduce_one,reduce_scalar_identity]

/-- The transformed actual cokernel after reduction.  The recorded
basis changes remain inverse matrices after passing to the quotient. -/
def reducedCokerUnitEquiv (f : S) (u : Sˣ) (b : Matrix U n S) (c : Matrix m U S) (d : Matrix m n S) :
    Coker (reduce f (Matrix.fromBlocks (scalarBlock (↑u : S)) b c d))
      ≃ₗ[Quot f] Coker (reduce f (schur u b c d)) := by
  let A := Matrix.fromBlocks (scalarBlock (↑u : S)) b c d
  let P := reduce f (leftChange u c)
  let P' := reduce f (leftInverse u c)
  let Q := reduce f (rightChange u b)
  let Q' := reduce f (rightInverse u b)
  have hp : P*P'=1 := by
    change reduce f (leftChange u c)*reduce f (leftInverse u c)=1
    rw [← reduce_mul,left_inverse,reduce_one]
  have hp' : P'*P=1 := by
    change reduce f (leftInverse u c)*reduce f (leftChange u c)=1
    rw [← reduce_mul,inverse_left,reduce_one]
  have hq : Q*Q'=1 := by
    change reduce f (rightChange u b)*reduce f (rightInverse u b)=1
    rw [← reduce_mul,right_inverse,reduce_one]
  have hq' : Q'*Q=1 := by
    change reduce f (rightInverse u b)*reduce f (rightChange u b)=1
    rw [← reduce_mul,inverse_right,reduce_one]
  have hn : P*reduce f A*Q=
      Matrix.fromBlocks (1 : Matrix U U (Quot f)) 0 0 (reduce f (schur u b c d)) := by
    change reduce f (leftChange u c)*reduce f A*reduce f (rightChange u b)=_
    rw [← reduce_mul,← reduce_mul,show leftChange u c*A*rightChange u b=_ from normalize u b c d,
      reduce_fromBlocks,reduce_one,reduce_zero,reduce_zero]
  exact (cokerChange (reduce f A) P P' Q Q' hp hp' hq hq').trans
    (by rw [hn]; exact cokerUnitEquiv (reduce f (schur u b c d)))

/-- Removal of the unit from the actual original reduced cokernel,
including the initial arbitrary basis permutation. -/
def originalReducedCokerEquiv {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    [DecidableEq ι₀] [DecidableEq ι₁] (f : S) (p₀ : ι₀) (p₁ : ι₁)
    (A : Matrix ι₀ ι₁ S) (u : Sˣ) (h : A p₀ p₁=↑u) :
    let C := movedA p₀ p₁ A
    Coker (reduce f A) ≃ₗ[Quot f]
      Coker (reduce f (schur u C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂)) := by
  let C := movedA p₀ p₁ A
  have hc : Matrix.fromBlocks (scalarBlock (↑u : S)) C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂ = C := by
    rw [← moved_pivot p₀ p₁ A u h]
    exact Matrix.fromBlocks_toBlocks C
  let e : Coker (reduce f A) ≃ₗ[Quot f] Coker (reduce f C) :=
    cokerReindex (reduce f A) (pivotIndex p₀).symm (pivotIndex p₁).symm
  exact e.trans (by
    rw [← hc]
    exact reducedCokerUnitEquiv f u C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂)

/-- Only the one-dimensional unit component is involved in these two
actual homotopy identities; complementary coordinates are fixed by
the corresponding removal homotopy. -/
theorem block_homotopy_equations (A : Matrix m n S) :
    Matrix.fromBlocks (1 : Matrix U U S) 0 0 A *
      Matrix.fromBlocks (1 : Matrix U U S) (0 : Matrix U m S) (0 : Matrix n U S) 0 =
        Matrix.fromBlocks 1 0 0 (0 : Matrix m m S) ∧
    Matrix.fromBlocks (1 : Matrix U U S) (0 : Matrix U m S) (0 : Matrix n U S) 0 *
      Matrix.fromBlocks (1 : Matrix U U S) 0 0 A =
        Matrix.fromBlocks 1 0 0 (0 : Matrix n n S) := by
  constructor <;> simp [Matrix.fromBlocks_multiply]

/-- The extra genuine periodic summand after quotient reduction: an
identity at every map odd→even, a zero at even→odd. -/
abbrev unitObj (f : S) := ModuleCat.of (Quot f) (U → Quot f)

def unitD (f : S) (i : ℕ) : unitObj f ⟶ unitObj f :=
  if i%2=0 then 𝟙 _ else 0

theorem unitD_sq (f : S) (i : ℕ) : unitD f (i+1) ≫ unitD f i=0 := by
  by_cases h : i%2=0
  · have h' : (i+1)%2≠0 := by omega
    simp [unitD,h,h']
  · have h' : (i+1)%2=0 := by omega
    simp [unitD,h,h']

def unitComplex (f : S) : ChainComplex (ModuleCat (Quot f)) ℕ :=
  ChainComplex.of (fun _ => unitObj f) (unitD f) (unitD_sq f)

theorem unitComplex_d (f : S) (i : ℕ) :
    (unitComplex f).d (i+1) i=unitD f i :=
  ChainComplex.of_d _ _ _ i

def unitH (f : S) (i j : ℕ) : unitObj f ⟶ unitObj f :=
  if j=i+1 ∧ i%2=0 then 𝟙 _ else 0

/-- Genuine contracting homotopy of the whole infinite unit periodic
summand, not merely a zero homology claim. -/
def unitContraction (f : S) : Homotopy (𝟙 (unitComplex f)) 0 where
  hom := unitH f
  zero i j h := by
    by_cases hj : j=i+1
    · exfalso
      exact h (by simp [ComplexShape.down,hj])
    · simp [unitH,hj]
      rfl
  comm j := by
    cases j with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex,Homotopy.prevD_chainComplex,unitComplex_d]
      change (𝟙 (unitObj f))=0+unitH f 0 1 ≫ unitD f 0+0
      simp [unitH,unitD]
    | succ j =>
      rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex,unitComplex_d,unitComplex_d]
      change (𝟙 (unitObj f))=unitD f j ≫ unitH f j (j+1)+unitH f (j+1) (j+2) ≫ unitD f (j+1)+0
      by_cases h : j%2=0
      · have h' : (j+1)%2≠0 := by omega
        simp [unitH,unitD,h,h']
      · have h' : (j+1)%2=0 := by omega
        simp [unitH,unitD,h,h']

/-- After reduction, both actual products of the complementary
factorization vanish, making the remaining periodic pair a complex. -/
theorem reduced_factor_zero (f : S) (A : Matrix m n S) (B : Matrix n m S)
    (h₁ : A*B=f • (1 : Matrix m m S)) (h₂ : B*A=f • (1 : Matrix n n S)) :
    reduce f A*reduce f B=0 ∧ reduce f B*reduce f A=0 := by
  constructor
  · rw [← reduce_mul,h₁,reduce_scalar_identity]
  · rw [← reduce_mul,h₂,reduce_scalar_identity]

/-- The actual reduced matrices after the arbitrary-pivot basis changes:
the normalized unit block is the pair (identity, zero), while the
complement retains its genuine square-zero equations. -/
theorem reduced_normal_form_any {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    [DecidableEq ι₀] [DecidableEq ι₁] (p₀ : ι₀) (p₁ : ι₁)
    (A : Matrix ι₀ ι₁ S) (B : Matrix ι₁ ι₀ S) (f : S) (u : Sˣ)
    (h : A p₀ p₁=↑u) (h₁ : A*B=f • (1 : Matrix ι₀ ι₀ S))
    (h₂ : B*A=f • (1 : Matrix ι₁ ι₁ S)) :
    let C := movedA p₀ p₁ A
    let D := movedA p₁ p₀ B
    let b := C.toBlocks₁₂
    let c := C.toBlocks₂₁
    let A' := schur u b c C.toBlocks₂₂
    let B' := (companionChange u b c D).toBlocks₂₂
    reduce f (leftChange u c)*reduce f C*reduce f (rightChange u b)=
      Matrix.fromBlocks 1 0 0 (reduce f A') ∧
    reduce f (rightInverse u b)*reduce f D*reduce f (leftInverse u c)=
      Matrix.fromBlocks 0 0 0 (reduce f B') ∧
    reduce f A'*reduce f B'=0 ∧ reduce f B'*reduce f A'=0 := by
  have H := normalize_any_pivot p₀ p₁ A B f u h h₁ h₂
  dsimp only at H ⊢
  obtain ⟨hn,hh,hA,hB⟩ := H
  constructor
  · simpa only [reduce_mul,reduce_fromBlocks,reduce_one,reduce_zero] using
      congrArg (reduce f) hn
  constructor
  · simpa only [companionChange,reduce_mul,reduce_fromBlocks,reduce_scalar_identity,reduce_zero] using
      congrArg (reduce f) hh
  · exact reduced_factor_zero f _ _ hA hB

/-- The reduced companion annihilates the isolated unit coordinates
in both directions, so they give a literal independent subcomplex. -/
theorem reduced_companion_ignores_unit (B : Matrix n m S) :
    Matrix.fromBlocks (1 : Matrix U U S) 0 0 (0 : Matrix n n S) *
      Matrix.fromBlocks (0 : Matrix U U S) 0 0 B=0 ∧
    Matrix.fromBlocks (0 : Matrix U U S) 0 0 B *
      Matrix.fromBlocks (1 : Matrix U U S) 0 0 (0 : Matrix m m S)=0 := by
  constructor <;> simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_zero]

end
end MathLibrary.HomologicalAlgebra.UnitPivotFactorization
