import MathLibrary.HomologicalAlgebra.CENaturality
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Lie.Solvable

/-! Exact low-degree Chevalley–Eilenberg resolution and first derived
tensor with the trivial right enveloping module. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct Matrix
open UniversalEnvelopingAlgebra
namespace MathLibrary.HomologicalAlgebra.CEFirstTor
noncomputable section
universe u
variable (k L : Type u) [Field k] [LieRing L] [LieAlgebra k L]

abbrev A := UniversalEnvelopingAlgebra k L
abbrev eps := CETripleAugmentation.eps k L
abbrev W (n : ℕ) := ⋀[k]^n L
abbrev P₁ := A k L ⊗[k] L
abbrev P₂ := A k L ⊗[k] W k L 2
abbrev wedge := CETripleAugmentation.wedge k L

/-- Extension from a k-vector space to its genuine free left enveloping module. -/
def freeLift {V M : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] [Module (A k L) M] [IsScalarTower k (A k L) M]
    (f : V →ₗ[k] M) : A k L ⊗[k] V →ₗ[A k L] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => a • f
      map_add' := fun a b => add_smul a b f
      map_smul' := fun a b => mul_smul a b f }

theorem freeLift_tmul {V M : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] [Module (A k L) M] [IsScalarTower k (A k L) M]
    (f : V →ₗ[k] M) (a : A k L) (v : V) :
    freeLift k L f (a ⊗ₜ[k] v) = a • f v := rfl

def d₁ : P₁ k L →ₗ[A k L] A k L := freeLift k L (ι k).toLinearMap

theorem d₁_tmul (a : A k L) (x : L) : d₁ k L (a ⊗ₜ[k] x) = a * ι k x := rfl

def unit₂ : W k L 2 →ₗ[k] P₁ k L :=
  (TensorProduct.map LinearMap.id (exteriorPower.oneEquiv k L).toLinearMap).comp
    (CENaturality.unitD k L 1)

def d₂ : P₂ k L →ₗ[A k L] P₁ k L := freeLift k L (unit₂ k L)

theorem unit₂_wedge (x y : L) :
    unit₂ k L (wedge k L x y) =
      ι k x ⊗ₜ[k] y - ι k y ⊗ₜ[k] x - (1:A k L) ⊗ₜ[k] ⁅x,y⁆ := by
  change (TensorProduct.map LinearMap.id (exteriorPower.oneEquiv k L).toLinearMap)
    (CENaturality.unitD k L 1 (exteriorPower.ιMulti k 2 ![x,y])) = _
  rw [CENaturality.unitD_wedge]
  change (TensorProduct.map LinearMap.id (exteriorPower.oneEquiv k L).toLinearMap) (CENaturality.unitMul k L 1 ![x,y] + CENaturality.unitBracket k L 0 ![x,y]) = _
  rw [CENaturality.unitMul_formula,CENaturality.unitBracket_formula,
    map_add,map_sum,map_sum,Fin.sum_univ_two]
  have hcard : Fintype.card (CENaturality.Pair 0) = 1 := by decide
  let p : CENaturality.Pair 0 := ⟨(0,0),by decide⟩
  have h : Finset.univ (α := CENaturality.Pair 0) = {p} := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hcard]
  rw [h,Finset.sum_singleton]
  simp [CENaturality.pairFirst,CENaturality.pairSecond,p,exteriorPower.oneEquiv_ιMulti,TensorProduct.map_tmul]
  abel

theorem d₂_wedge (a : A k L) (x y : L) :
    d₂ k L (a ⊗ₜ[k] wedge k L x y) =
      (a * ι k x) ⊗ₜ[k] y - (a * ι k y) ⊗ₜ[k] x - a ⊗ₜ[k] ⁅x,y⁆ := by
  rw [d₂,freeLift_tmul,unit₂_wedge]
  simp [smul_sub,TensorProduct.smul_tmul',smul_eq_mul]

theorem d₁_d₂ : (d₁ k L).comp (d₂ k L)=0 := by
  suffices H : ((d₁ k L).comp (d₂ k L)).restrictScalars k=0 by
    apply LinearMap.ext
    intro t
    exact DFunLike.congr_fun H t
  apply TensorProduct.ext'
  intro a w
  let f : W k L 2 →ₗ[k] A k L :=
    (((d₁ k L).comp (d₂ k L)).restrictScalars k).comp (TensorProduct.mk k _ _ a)
  have hf : f=0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    have hv : v= ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [hv]
    change d₁ k L (d₂ k L (a ⊗ₜ[k] wedge k L (v 0) (v 1))) = 0
    rw [d₂_wedge,map_sub,map_sub,d₁_tmul,d₁_tmul,d₁_tmul,LieHom.map_lie,
      LieRing.of_associative_ring_bracket,mul_sub,← mul_assoc,← mul_assoc]
    abel
  exact DFunLike.congr_fun hf w

/-- Induction on the generating vector space and algebra scalars of the
actual UEA, via surjectivity of the defining tensor-algebra quotient. -/
theorem u_induction {C : A k L → Prop}
    (hc : ∀ r:k,C (algebraMap k (A k L) r))
    (hg : ∀ x:L,C (ι k x))
    (hm : ∀ a b,C a → C b → C (a*b))
    (hAdd : ∀ a b,C a → C b → C (a+b)) (a : A k L) : C a := by
  obtain ⟨v,rfl⟩ := RingQuot.mkAlgHom_surjective k (UniversalEnvelopingAlgebra.Rel k L) a
  induction v using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact hc r
  | ι x => exact hg x
  | mul a b ha hb => rw [map_mul]; exact hm _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hAdd _ _ ha hb

abbrev Rel := LinearMap.range (d₂ k L)
abbrev Q := P₁ k L ⧸ Rel k L

abbrev q := (Rel k L).mkQ

def gen : L →ₗ[k] Q k L :=
  ((q k L).restrictScalars k).comp (TensorProduct.mk k _ _ 1)

theorem gen_relation (x y : L) :
    (ι k x) • gen k L y - (ι k y) • gen k L x = gen k L ⁅x,y⁆ := by
  have h : d₂ k L ((1:A k L) ⊗ₜ[k] wedge k L x y) ∈ Rel k L :=
    LinearMap.mem_range_self _ _
  have h0 := (Submodule.Quotient.mk_eq_zero (Rel k L)).2 h
  change q k L (d₂ k L (1 ⊗ₜ[k] wedge k L x y)) = 0 at h0
  rw [d₂_wedge,one_mul,one_mul,map_sub,map_sub,sub_eq_zero] at h0
  change (ι k x) • q k L (1 ⊗ₜ[k] y) - (ι k y) • q k L (1 ⊗ₜ[k] x) =
    q k L (1 ⊗ₜ[k] ⁅x,y⁆)
  rw [← map_smul,← map_smul,TensorProduct.smul_tmul',TensorProduct.smul_tmul',
    smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  exact h0

/-- Descend the CE first boundary along its actual second boundary. -/
def qBoundary : Q k L →ₗ[A k L] A k L :=
  (Rel k L).liftQ (d₁ k L) (by
    rintro z ⟨t,rfl⟩
    change d₁ k L (d₂ k L t)=0
    exact DFunLike.congr_fun (d₁_d₂ k L) t)

theorem qBoundary_gen (x : L) : qBoundary k L (gen k L x)=ι k x := by
  change d₁ k L ((1:A k L) ⊗ₜ[k] x)=_
  simp [d₁_tmul]

/-- The affine Lie action on Q ⊕ k. Its commutator relation is
exactly the CE second-boundary relation, not a PBW assumption. -/
def opGen (x : L) : Module.End k (Q k L × k) where
  toFun p := ((ι k x) • p.1 + p.2 • gen k L x, 0)
  map_add' p r := by
    apply Prod.ext
    · change (ι k x) • (p.1+r.1) + (p.2+r.2) • gen k L x =
        ((ι k x) • p.1 + p.2 • gen k L x) + ((ι k x) • r.1 + r.2 • gen k L x)
      rw [smul_add,add_smul]; abel
    · exact (zero_add (0:k)).symm
  map_smul' c p := by
    apply Prod.ext
    · change (ι k x) • (c • p.1) + (c • p.2) • gen k L x =
        c • ((ι k x) • p.1 + p.2 • gen k L x)
      rw [smul_comm (ι k x) c,smul_add,smul_assoc]
    · exact (smul_zero c).symm

theorem opGen_apply (x : L) (p : Q k L × k) :
    opGen k L x p = ((ι k x) • p.1 + p.2 • gen k L x, 0) := rfl

def opLie : L →ₗ⁅k⁆ Module.End k (Q k L × k) where
  toFun := opGen k L
  map_add' x y := by
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change (ι k (x+y)) • p.1 + p.2 • gen k L (x+y) =
        ((ι k x) • p.1 + p.2 • gen k L x) + ((ι k y) • p.1 + p.2 • gen k L y)
      rw [map_add,map_add,add_smul,smul_add]; abel
    · exact (zero_add (0:k)).symm
  map_smul' c x := by
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change (ι k (c • x)) • p.1 + p.2 • gen k L (c • x) =
        c • ((ι k x) • p.1 + p.2 • gen k L x)
      rw [map_smul,map_smul,smul_assoc,smul_add,smul_comm p.2 c]
    · exact (smul_zero c).symm
  map_lie' {x y} := by
    apply LinearMap.ext
    intro p
    change opGen k L ⁅x,y⁆ p = (opGen k L x * opGen k L y - opGen k L y * opGen k L x) p
    rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply]
    simp only [opGen_apply,zero_smul,add_zero]
    apply Prod.ext
    · change (ι k ⁅x,y⁆) • p.1 + p.2 • gen k L ⁅x,y⁆ =
        (ι k x) • ((ι k y) • p.1 + p.2 • gen k L y) -
          (ι k y) • ((ι k x) • p.1 + p.2 • gen k L x)
      rw [LieHom.map_lie,LieRing.of_associative_ring_bracket,sub_smul,mul_smul,mul_smul,
        smul_add,smul_add,smul_comm (ι k x) p.2,smul_comm (ι k y) p.2]
      have h:=congrArg (fun m:Q k L => p.2 • m) (gen_relation k L x y)
      simp only [smul_sub] at h
      rw [← h]
      abel
    · exact (sub_zero (0:k)).symm

def action : A k L →ₐ[k] Module.End k (Q k L × k) :=
  UniversalEnvelopingAlgebra.lift k (opLie k L)

theorem action_ι (x:L) : action k L (ι k x)=opGen k L x :=
  UniversalEnvelopingAlgebra.lift_ι_apply k (opLie k L) x

theorem action_zero_second (a : A k L) (m : Q k L) :
    action k L a (m,0)=(a • m,0) := by
  induction a using u_induction k L generalizing m with
  | hc r =>
      rw [AlgHom.commutes]
      change (r • m, r * 0) = _
      simp [algebraMap_smul]
  | hg x => rw [action_ι,opGen_apply,zero_smul,add_zero]
  | hm a b ha hb => rw [map_mul,Module.End.mul_apply,hb,ha,mul_smul]
  | hAdd a b ha hb => rw [map_add,LinearMap.add_apply,ha,hb,add_smul]; apply Prod.ext; rfl; exact zero_add _

theorem action_second (a : A k L) (p : Q k L × k) :
    (action k L a p).2=eps k L a * p.2 := by
  induction a using u_induction k L generalizing p with
  | hc r =>
      rw [AlgHom.commutes,AlgHom.commutes]
      rfl
  | hg x => rw [action_ι,opGen_apply,CETripleAugmentation.eps_ι,zero_mul]
  | hm a b ha hb => rw [map_mul,Module.End.mul_apply,ha,hb,map_mul,mul_assoc]
  | hAdd a b ha hb => rw [map_add,LinearMap.add_apply,Prod.snd_add,ha,hb,map_add,add_mul]

def D : A k L →ₗ[k] Q k L where
  toFun a := (action k L a (0,1)).1
  map_add' a b := by rw [map_add,LinearMap.add_apply,Prod.fst_add]
  map_smul' r a := by rw [map_smul,LinearMap.smul_apply]; rfl

theorem D_apply (a:A k L) : D k L a=(action k L a (0,1)).1 := rfl

theorem D_ι (x:L) : D k L (ι k x)=gen k L x := by
  rw [D_apply,action_ι,opGen_apply]; change (ι k x) • (0:Q k L) + (1:k) • gen k L x = _; simp only [smul_zero,one_smul,zero_add]

theorem D_scalar (r:k) : D k L (algebraMap k (A k L) r)=0 := by
  rw [D_apply,AlgHom.commutes]; change r • (0:Q k L)=0; simp

theorem D_mul (a b : A k L) :
    D k L (a*b)=a • D k L b + eps k L b • D k L a := by
  rw [D_apply,map_mul,Module.End.mul_apply]
  have hb : action k L b (0,1) = (D k L b,0) + eps k L b • ((0,1):Q k L × k) := by
    ext <;> simp [D_apply,action_second]
  rw [hb,map_add,map_smul,action_zero_second]
  rfl

theorem D_d₁ (t : P₁ k L) : D k L (d₁ k L t)=q k L t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      rw [d₁_tmul,D_mul,D_ι,CETripleAugmentation.eps_ι,zero_smul,add_zero]
      change a • q k L (1 ⊗ₜ[k] x)=q k L (a ⊗ₜ[k] x)
      rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  | add a b ha hb => simp [map_add,ha,hb]

theorem exact₁ :
    LinearMap.range (d₂ k L)=LinearMap.ker (d₁ k L) := by
  apply le_antisymm
  · rintro z ⟨t,rfl⟩
    exact DFunLike.congr_fun (d₁_d₂ k L) t
  · intro t ht
    have h := D_d₁ k L t
    rw [LinearMap.mem_ker.mp ht,map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero (Rel k L)).1 h.symm

/-- d₁ surjects precisely onto the augmentation kernel, using only
the universal enveloping algebra multiplication identities. -/
theorem qBoundary_D (a : A k L) :
    qBoundary k L (D k L a)=a-algebraMap k (A k L) (eps k L a) := by
  induction a using u_induction k L with
  | hc r => simp [D_scalar,AlgHom.commutes]
  | hg x => rw [D_ι,qBoundary_gen,CETripleAugmentation.eps_ι,map_zero,sub_zero]
  | hm a b ha hb =>
      rw [D_mul,map_add,← algebraMap_smul (A k L) (eps k L b) (D k L a),
        map_smul,map_smul,ha,hb,map_mul,map_mul,smul_eq_mul,smul_eq_mul]
      rw [mul_sub,mul_sub,(Algebra.commutes (R:=k) (eps k L b) a),
        (Algebra.commutes (R:=k) (eps k L b) (algebraMap k (A k L) (eps k L a)))]
      abel
  | hAdd a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]; abel

theorem eps_d₁ (t : P₁ k L) : eps k L (d₁ k L t)=0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [d₁_tmul,map_mul,CETripleAugmentation.eps_ι,mul_zero]
  | add a b ha hb => simp [map_add,ha,hb]

theorem exact₀ (a : A k L) (h:eps k L a=0) : ∃ t : P₁ k L,d₁ k L t=a := by
  obtain ⟨t,ht⟩ := Submodule.mkQ_surjective (Rel k L) (D k L a)
  refine ⟨t,?_⟩
  have H:=qBoundary_D k L a
  rw [h,map_zero,sub_zero,← ht] at H
  exact H

section BalancedFunctor

/-- The canonical scalar restriction from an actual left UEA-module. -/
abbrev underlying (M : ModuleCat.{u} (A k L)) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars (algebraMap k (A k L))).obj M

/-- This is precisely the balancing subspace for k⊗_A M, after
identifying k⊗_k M with M. The right action of A on k is ε. -/
def B (M : ModuleCat.{u} (A k L)) :
    Submodule k (underlying k L M) :=
  Submodule.span k {t | ∃ (a:A k L) (m:underlying k L M),
    t = a • m - eps k L a • m}

def balancedObj (M : ModuleCat.{u} (A k L)) : ModuleCat.{u} k :=
  ModuleCat.of k ((underlying k L M) ⧸ B k L M)

abbrev underlyingMap {M N : ModuleCat.{u} (A k L)} (f : M ⟶ N) :
    underlying k L M ⟶ underlying k L N :=
  (ModuleCat.restrictScalars (algebraMap k (A k L))).map f

theorem balance_map {M N : ModuleCat.{u} (A k L)} (f : M ⟶ N) :
    B k L M ≤ Submodule.comap (underlyingMap k L f).hom (B k L N) := by
  apply Submodule.span_le.mpr
  rintro t ⟨a,m,rfl⟩
  apply Submodule.subset_span
  refine ⟨a,(underlyingMap k L f) m,?_⟩
  let m' : M := m
  have h : f.hom (a • m' - (algebraMap k (A k L) (eps k L a)) • m') =
      a • f.hom m' - (algebraMap k (A k L) (eps k L a)) • f.hom m' := by
    rw [map_sub,map_smul,map_smul]
  exact h
  
def balancedMap {M N : ModuleCat.{u} (A k L)} (f : M ⟶ N) :
    balancedObj k L M ⟶ balancedObj k L N :=
  ModuleCat.ofHom ((B k L M).mapQ (B k L N) (underlyingMap k L f).hom (balance_map k L f))

theorem balancedMap_mk {M N : ModuleCat.{u} (A k L)} (f:M⟶N)
    (m:underlying k L M) :
    balancedMap k L f (Submodule.Quotient.mk m) =
      (Submodule.Quotient.mk ((underlyingMap k L f) m) : balancedObj k L N) := rfl

/-- An actual additive functor computing the balanced tensor product
with the trivial right module, for the possibly noncommutative UEA. -/
def tensorTriv : ModuleCat.{u} (A k L) ⥤ ModuleCat.{u} k where
  obj := balancedObj k L
  map := balancedMap k L
  map_id M := by
    ext x
    obtain ⟨m,rfl⟩ := Submodule.mkQ_surjective (B k L M) x
    rfl
  map_comp {M N P} f g := by
    ext x
    obtain ⟨m,rfl⟩ := Submodule.mkQ_surjective (B k L M) x
    rfl

instance tensorTriv_additive : (tensorTriv k L).Additive where
  map_add {M N} f g := by
    ext x
    obtain ⟨m,rfl⟩ := Submodule.mkQ_surjective (B k L M) x
    change (B k L N).mkQ ((underlyingMap k L f) m + (underlyingMap k L g) m) =
      (B k L N).mkQ ((underlyingMap k L f) m) + (B k L N).mkQ ((underlyingMap k L g) m)
    exact map_add _ _ _

/-- Its universal property: every k-linear map from the restricted
left module, respecting the actual balancing equation, factors
uniquely through the balanced object. -/
def balancedLift (M:ModuleCat.{u} (A k L)) {V:Type u}
    [AddCommGroup V] [Module k V] (f:underlying k L M →ₗ[k] V)
    (h:∀ (a:A k L) (m:underlying k L M),f (a • m)=eps k L a • f m) :
    balancedObj k L M →ₗ[k] V :=
  (B k L M).liftQ f (by
    apply Submodule.span_le.mpr
    rintro t ⟨a,m,rfl⟩
    change f (a • m - eps k L a • m)=0
    rw [map_sub,h,map_smul,sub_self])

theorem balancedLift_mk (M:ModuleCat.{u} (A k L)) {V:Type u}
    [AddCommGroup V] [Module k V] (f:underlying k L M →ₗ[k] V)
    (h:∀ (a:A k L) (m:underlying k L M),f (a • m)=eps k L a • f m)
    (m:underlying k L M) :
    balancedLift k L M f h (Submodule.Quotient.mk m)=f m := rfl

theorem balancedLift_unique (M:ModuleCat.{u} (A k L)) {V:Type u}
    [AddCommGroup V] [Module k V]
    (f g : balancedObj k L M →ₗ[k] V)
    (h : ∀ (m:underlying k L M), f (Submodule.Quotient.mk m)=g (Submodule.Quotient.mk m)) :
    f=g := by
  ext x
  obtain ⟨m,rfl⟩ := Submodule.mkQ_surjective (B k L M) x
  exact h m

section FreeEvaluation

variable (V : Type u) [AddCommGroup V] [Module k V]
abbrev FreeObj : ModuleCat.{u} (A k L) := ModuleCat.of (A k L) (A k L ⊗[k] V)

def evalRaw' : A k L ⊗[k] V →ₗ[k] V :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a v => eps k L a • v)
    (fun a b v => by dsimp only; rw [map_add,add_smul])
    (fun r a v => by dsimp only; rw [map_smul,smul_assoc])
    (fun a x y => smul_add _ _ _)
    (fun a r v => smul_comm _ _ _))

theorem evalRaw'_tmul (a:A k L) (v:V) :
    evalRaw' k L V (a ⊗ₜ[k] v)=eps k L a • v := rfl

def evalRaw : underlying k L (FreeObj k L V) →ₗ[k] V where
  toFun := evalRaw' k L V
  map_add' := (evalRaw' k L V).map_add
  map_smul' r t := by
    let t' : A k L ⊗[k] V := t
    change evalRaw' k L V ((algebraMap k (A k L) r) • t')=r • evalRaw' k L V t'
    rw [algebraMap_smul,map_smul]

theorem eval_balance' (a:A k L) (t:A k L ⊗[k] V) :
    evalRaw' k L V (a • t)=eps k L a • evalRaw' k L V t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => rw [TensorProduct.smul_tmul',smul_eq_mul,evalRaw'_tmul,evalRaw'_tmul,map_mul,mul_smul]
  | add t r ht hr => rw [smul_add,map_add,map_add,ht,hr,smul_add]

theorem eval_balance (a:A k L) (t:underlying k L (FreeObj k L V)) :
    evalRaw k L V (a • t)=eps k L a • evalRaw k L V t :=
  eval_balance' k L V a t

def evalFree : balancedObj k L (FreeObj k L V) →ₗ[k] V :=
  balancedLift k L (FreeObj k L V) (evalRaw k L V) (eval_balance k L V)

theorem evalFree_mk (a : A k L) (v:V) :
    evalFree k L V (Submodule.Quotient.mk (a ⊗ₜ[k] v))=eps k L a • v := rfl

def freeSection : V →ₗ[k] balancedObj k L (FreeObj k L V) where
  toFun v := Submodule.Quotient.mk ((1:A k L) ⊗ₜ[k] v)
  map_add' x y := by
    change (B k L (FreeObj k L V)).mkQ (1 ⊗ₜ[k] (x+y)) = _
    rw [TensorProduct.tmul_add]
    exact (B k L (FreeObj k L V)).mkQ.map_add (1 ⊗ₜ[k] x) (1 ⊗ₜ[k] y)
  map_smul' c v := by
    change (B k L (FreeObj k L V)).mkQ (1 ⊗ₜ[k] (c • v)) =
      c • (B k L (FreeObj k L V)).mkQ (1 ⊗ₜ[k] v)
    rw [← (B k L (FreeObj k L V)).mkQ.map_smul]
    apply congrArg (B k L (FreeObj k L V)).mkQ
    have h : ((1:A k L) ⊗ₜ[k] (c • v)) =
        (algebraMap k (A k L) c) • ((1:A k L) ⊗ₜ[k] v) := by
      rw [algebraMap_smul,TensorProduct.tmul_smul]
    exact h

theorem eval_section (v:V) :
    evalFree k L V (freeSection k L V v)=v := by
  change evalFree k L V (Submodule.Quotient.mk (1 ⊗ₜ[k] v))=v
  rw [evalFree_mk,map_one,one_smul]

theorem section_eval (t:balancedObj k L (FreeObj k L V)) :
    freeSection k L V (evalFree k L V t)=t := by
  obtain ⟨m,rfl⟩ := Submodule.mkQ_surjective (B k L (FreeObj k L V)) t
  change freeSection k L V (evalRaw' k L V m)=_
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul a v =>
      rw [evalRaw'_tmul,map_smul]
      change eps k L a • (B k L (FreeObj k L V)).mkQ (1 ⊗ₜ[k] v)=
        (B k L (FreeObj k L V)).mkQ (a ⊗ₜ[k] v)
      symm
      rw [← (B k L (FreeObj k L V)).mkQ.map_smul,← sub_eq_zero,
        ← (B k L (FreeObj k L V)).mkQ.map_sub]
      apply (Submodule.Quotient.mk_eq_zero _).2
      apply Submodule.subset_span
      refine ⟨a,1 ⊗ₜ[k] v,?_⟩
      have h : a • ((1:A k L) ⊗ₜ[k] v) = a ⊗ₜ[k] v := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      let v0 : underlying k L (FreeObj k L V) := (1:A k L) ⊗ₜ[k] v
      exact congrArg (fun x:underlying k L (FreeObj k L V) => x-eps k L a • v0) h.symm
  | add x y hx hy =>
      change freeSection k L V (evalRaw' k L V (x+y)) =
        (B k L (FreeObj k L V)).mkQ (x+y)
      rw [map_add,map_add,hx,hy]
      exact ((B k L (FreeObj k L V)).mkQ.map_add (show underlying k L (FreeObj k L V) from x)
        (show underlying k L (FreeObj k L V) from y)).symm

def evalEquiv : balancedObj k L (FreeObj k L V) ≃ₗ[k] V :=
  LinearEquiv.ofLinear (evalFree k L V) (freeSection k L V)
    (LinearMap.ext (eval_section k L V)) (LinearMap.ext (section_eval k L V))

end FreeEvaluation

end BalancedFunctor

section Resolution
open CategoryTheory.Projective

abbrev P₀Obj := ModuleCat.of (A k L) (A k L)
abbrev P₁Obj := ModuleCat.of (A k L) (P₁ k L)
abbrev P₂Obj := ModuleCat.of (A k L) (P₂ k L)
def trivObj : ModuleCat.{u} (A k L) := by
  letI : Module (A k L) k := Module.compHom k (eps k L).toRingHom
  exact ModuleCat.of (A k L) k

def aug : P₀Obj k L ⟶ trivObj k L := by
  letI : Module (A k L) k := Module.compHom k (eps k L).toRingHom
  let f : A k L →ₗ[A k L] k :=
    { toFun := eps k L
      map_add' := (eps k L).map_add
      map_smul' a b := (eps k L).map_mul a b }
  exact ModuleCat.ofHom f

theorem aug_apply (a : A k L) : aug k L a=eps k L a := rfl

def D₁ : P₁Obj k L ⟶ P₀Obj k L := ModuleCat.ofHom (d₁ k L)
def D₂ : P₂Obj k L ⟶ P₁Obj k L := ModuleCat.ofHom (d₂ k L)

theorem D₂_D₁ : D₂ k L ≫ D₁ k L=0 := by
  apply ModuleCat.hom_ext
  exact d₁_d₂ k L

theorem D₁_aug : D₁ k L ≫ aug k L=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change eps k L (d₁ k L t)=0
  exact eps_d₁ k L t

theorem D₂_D₁_exact : (ShortComplex.mk (D₂ k L) (D₁ k L) (D₂_D₁ k L)).Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (exact₁ k L)

theorem D₁_aug_exact : (ShortComplex.mk (D₁ k L) (aug k L) (D₁_aug k L)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro a ha
  exact exact₀ k L a ha

instance aug_epi : Epi (aug k L) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro r
  refine ⟨algebraMap k (A k L) (show k from r),?_⟩
  exact (eps k L).commutes r

instance P₀_projective : Projective (P₀Obj k L) :=
  ModuleCat.projective_of_free (Module.Basis.singleton (ι := Unit) (A k L))

instance P₁_projective : Projective (P₁Obj k L) :=
  ModuleCat.projective_of_free ((Module.Free.chooseBasis k L).baseChange (A k L))

instance P₂_projective : Projective (P₂Obj k L) :=
  ModuleCat.projective_of_free ((Module.Free.chooseBasis k (W k L 2)).baseChange (A k L))

/-- The three actual CE free modules are completed by honest projective
covers of successive kernels. Only the first homology is needed here. -/
def extendTail (S : ShortComplex (ModuleCat.{u} (A k L))) :
    Σ' (X : ModuleCat.{u} (A k L)) (f : X ⟶ S.X₁), f ≫ S.f=0 :=
  ⟨Projective.syzygies S.f, Projective.d S.f, by simp⟩

def lowComplex : ChainComplex (ModuleCat.{u} (A k L)) ℕ :=
  ChainComplex.mk (P₀Obj k L) (P₁Obj k L) (P₂Obj k L)
    (D₁ k L) (D₂ k L) (D₂_D₁ k L) (extendTail k L)

theorem low_d₁ : (lowComplex k L).d 1 0=D₁ k L := by simp [lowComplex]
theorem low_d₂ : (lowComplex k L).d 2 1=D₂ k L := by simp [lowComplex]

instance low_projective (n:ℕ) : Projective ((lowComplex k L).X n) := by
  rcases n with _ | _ | _ | n
  · exact P₀_projective k L
  · exact P₁_projective k L
  · exact P₂_projective k L
  · refine Projective.of_iso (ChainComplex.mkXIso (P₀Obj k L) (P₁Obj k L) (P₂Obj k L)
      (D₁ k L) (D₂ k L) (D₂_D₁ k L) (extendTail k L) n).symm ?_
    change Projective (Projective.syzygies _)
    infer_instance

theorem low_exact_succ (n:ℕ) : (lowComplex k L).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  cases n with
  | zero =>
      change (ShortComplex.mk _ _ _).Exact
      simpa only [low_d₁,low_d₂] using D₂_D₁_exact k L
  | succ n =>
      let C := lowComplex k L
      let e := ChainComplex.mkXIso (P₀Obj k L) (P₁Obj k L) (P₂Obj k L)
        (D₁ k L) (D₂ k L) (D₂_D₁ k L) (extendTail k L) n
      have hd := ChainComplex.mk_d (P₀Obj k L) (P₁Obj k L) (P₂Obj k L)
        (D₁ k L) (D₂ k L) (D₂_D₁ k L) (extendTail k L) n
      change (C.sc' (n+3) (n+2) (n+1)).Exact
      let S := ShortComplex.mk (Projective.d (C.d (n+2) (n+1))) (C.d (n+2) (n+1)) (by simp)
      refine (ShortComplex.exact_iff_of_iso (?_ : C.sc' _ _ _ ≅ S)).mpr (exact_d_f S.g)
      refine ShortComplex.isoMk (S₁:=C.sc' (n+3) (n+2) (n+1)) (S₂:=S)
        e (Iso.refl _) (Iso.refl _) ?_ ?_
      · change e.hom ≫ Projective.d (C.d (n+2) (n+1)) =
          C.d (n+3) (n+2) ≫ 𝟙 _
        rw [Category.comp_id]
        exact hd.symm
      · change 𝟙 _ ≫ C.d (n+2) (n+1) = C.d (n+2) (n+1) ≫ 𝟙 _
        simp

/-- Actual projective resolution of the trivial UEA module, with the
CE degrees zero, one, two fixed, no assumption of the desired Tor. -/
def resolution : ProjectiveResolution (trivObj k L) where
  complex := lowComplex k L
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨aug k L,by rw [low_d₁]; exact D₁_aug k L⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · dsimp
          refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
            ⟨D₁_aug_exact k L,aug_epi k L⟩
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [lowComplex]) (by exact Category.id_comp _)
        all_goals rfl
    | succ n =>
        rw [quasiIsoAt_iff_exactAt']
        · exact low_exact_succ k L n
        · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-- Genuine first Tor, computed as the first left derived of the
actual right-trivial balanced tensor functor. -/
abbrev TorOne := ((tensorTriv k L).leftDerived 1).obj (trivObj k L)

def TorOneIso :
    TorOne k L ≅ (((tensorTriv k L).mapHomologicalComplex _).obj
      (resolution k L).complex).homology 1 :=
  (resolution k L).isoLeftDerivedObj (tensorTriv k L) 1

/-- Augmentation is precisely the coordinate of tensoring the degree
zero free module by the trivial coefficient module. -/
def evalZeroRaw : underlying k L (P₀Obj k L) →ₗ[k] k where
  toFun := eps k L
  map_add' := (eps k L).map_add
  map_smul' c a := by
    let a' : A k L := a
    change eps k L (algebraMap k (A k L) c * a')=c * eps k L a'
    rw [map_mul,AlgHom.commutes]
    rfl

def evalZero : balancedObj k L (P₀Obj k L) →ₗ[k] k :=
  balancedLift k L _ (evalZeroRaw k L) (fun a b => (eps k L).map_mul a b)

theorem evalZero_mk (a : A k L) :
    evalZero k L (Submodule.Quotient.mk a)=eps k L a := rfl

def sectionZero : k →ₗ[k] balancedObj k L (P₀Obj k L) :=
  LinearMap.toSpanSingleton k _ (Submodule.Quotient.mk (1:A k L))

theorem sectionZero_apply (c:k) : sectionZero k L c =
    c • (Submodule.Quotient.mk (1:A k L) : balancedObj k L (P₀Obj k L)) := rfl

theorem evalZero_section (r:k) : evalZero k L (sectionZero k L r)=r := by
  let z : balancedObj k L (P₀Obj k L) := Submodule.Quotient.mk (1:A k L)
  change evalZero k L (r • z) = r
  rw [(evalZero k L).map_smul]
  change r * eps k L 1 = r
  rw [map_one,mul_one]

theorem sectionZero_eval (x:balancedObj k L (P₀Obj k L)) :
    sectionZero k L (evalZero k L x)=x := by
  obtain ⟨a,rfl⟩:=Submodule.mkQ_surjective (B k L (P₀Obj k L)) x
  change eps k L a • (B k L (P₀Obj k L)).mkQ (1:A k L)=(B k L (P₀Obj k L)).mkQ a
  symm
  rw [← (B k L (P₀Obj k L)).mkQ.map_smul,← sub_eq_zero,← (B k L (P₀Obj k L)).mkQ.map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).2
  apply Submodule.subset_span
  let a' : A k L := a
  let oneA : underlying k L (P₀Obj k L) := (1:A k L)
  refine ⟨a',oneA,?_⟩
  have h : a' • (1:A k L)=a' := mul_one _
  exact congrArg (fun x:underlying k L (P₀Obj k L) => x-eps k L a' • oneA) h.symm

def evalZeroEquiv : balancedObj k L (P₀Obj k L) ≃ₗ[k] k :=
  LinearEquiv.ofLinear (evalZero k L) (sectionZero k L)
    (LinearMap.ext (evalZero_section k L)) (LinearMap.ext (sectionZero_eval k L))

/-- The outgoing first differential vanishes after genuine balancing. -/
theorem mapped_D₁_zero : (tensorTriv k L).map (D₁ k L)=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply (evalZeroEquiv k L).injective
  obtain ⟨m,rfl⟩ := Submodule.mkQ_surjective (B k L (P₁Obj k L)) t
  change eps k L (d₁ k L m) = evalZeroEquiv k L 0
  rw [eps_d₁,map_zero]

abbrev red₂ := CETripleAugmentation.reducedD2 k L

/-- The boundary in exterior coordinates is exactly minus the Lie
bracket; use the genuine balanced map on the entire free module. -/
theorem mapped_D₂_wedge (x y:L) :
    evalFree k L L
      ((tensorTriv k L).map (D₂ k L)
        (freeSection k L (W k L 2) (wedge k L x y))) = -⁅x,y⁆ := by
  change evalRaw' k L L (d₂ k L ((1:A k L) ⊗ₜ[k] wedge k L x y))=_
  rw [d₂_wedge,one_mul,one_mul,map_sub,map_sub,evalRaw'_tmul,evalRaw'_tmul,evalRaw'_tmul,
    CETripleAugmentation.eps_ι,CETripleAugmentation.eps_ι,map_one]
  simp

theorem mapped_D₂_coordinates :
    (evalFree k L L).comp (((tensorTriv k L).map (D₂ k L)).hom.comp
      (freeSection k L (W k L 2))) = red₂ k L := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hv:v= ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  exact (mapped_D₂_wedge k L (v 0) (v 1)).trans
    (CETripleAugmentation.reducedD2_wedge k L _ _).symm

theorem mapped_D₂_comm :
    (tensorTriv k L).map (D₂ k L) ≫ (evalEquiv k L L).toModuleIso.hom =
      (evalEquiv k L (W k L 2)).toModuleIso.hom ≫ ModuleCat.ofHom (red₂ k L) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change evalFree k L L ((tensorTriv k L).map (D₂ k L) t) =
    red₂ k L (evalFree k L (W k L 2) t)
  have h:=DFunLike.congr_fun (mapped_D₂_coordinates k L) (evalFree k L (W k L 2) t)
  change evalFree k L L ((tensorTriv k L).map (D₂ k L)
    (freeSection k L (W k L 2) (evalFree k L (W k L 2) t))) = _ at h
  rw [section_eval] at h
  exact h

def derivedIdeal : Submodule k L := (LieAlgebra.derivedSeries k L 1).toSubmodule

theorem derivedIdeal_span :
    derivedIdeal k L = Submodule.span k {z:L | ∃ x y:L,z=⁅x,y⁆} := by
  rw [derivedIdeal,LieAlgebra.derivedSeries_def,LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero,LieSubmodule.lieIdeal_oper_eq_linear_span']
  congr 1
  ext z
  simp [eq_comm]

theorem bracket_range : LinearMap.range (red₂ k L)=derivedIdeal k L := by
  rw [derivedIdeal_span]
  apply le_antisymm
  · rw [← Submodule.map_top,← exteriorPower.ιMulti_span k 2 L,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,⟨v,rfl⟩,rfl⟩
    have hv : v= ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv]
    change red₂ k L (wedge k L (v 0) (v 1)) ∈ _
    rw [CETripleAugmentation.reducedD2_wedge]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨v 0,v 1,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro z ⟨x,y,rfl⟩
    exact ⟨-wedge k L x y,by rw [map_neg,CETripleAugmentation.reducedD2_wedge,neg_neg]⟩

abbrev reducedShort : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom (red₂ k L)) (0 : ModuleCat.of k L ⟶ ModuleCat.of k k) (by simp)

abbrev tensored := ((tensorTriv k L).mapHomologicalComplex (ComplexShape.down ℕ)).obj
  (resolution k L).complex

def shortIso : (tensored k L).sc' 2 1 0 ≅ reducedShort k L := by
  refine ShortComplex.isoMk (S₁:=(tensored k L).sc' 2 1 0) (S₂:=reducedShort k L)
      (evalEquiv k L (W k L 2)).toModuleIso
      (evalEquiv k L L).toModuleIso (evalZeroEquiv k L).toModuleIso ?_ ?_
  · change _ = ((tensorTriv k L).map ((lowComplex k L).d 2 1)) ≫ _
    rw [low_d₂]
    exact (mapped_D₂_comm k L).symm
  · change _ = ((tensorTriv k L).map ((lowComplex k L).d 1 0)) ≫ _
    rw [low_d₁]
    change (evalEquiv k L L).toModuleIso.hom ≫ (0 : ModuleCat.of k L ⟶ ModuleCat.of k k) =
      (tensorTriv k L).map (D₁ k L) ≫ (evalZeroEquiv k L).toModuleIso.hom
    have h := congrArg (fun f => f ≫ (evalZeroEquiv k L).toModuleIso.hom)
      (mapped_D₁_zero k L)
    calc
      _ = 0 := comp_zero
      _ = (0 : balancedObj k L (P₁Obj k L) ⟶ balancedObj k L (P₀Obj k L)) ≫
          (evalZeroEquiv k L).toModuleIso.hom := zero_comp.symm
      _ = _ := h.symm

abbrev LieAbelianization := L ⧸ derivedIdeal k L

def reducedHomology : (reducedShort k L).homology ≅ ModuleCat.of k (LieAbelianization k L) :=
  (ShortComplex.HomologyData.ofHasCokernel (reducedShort k L) rfl).left.homologyIso ≪≫
    ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (red₂ k L)) ≪≫
    (Submodule.quotEquivOfEq _ _ (bracket_range k L)).toModuleIso

/-- Full first Tor of the actual noncommutative UEA, identified with
the vector space underlying the actual Lie abelianization. -/
def firstTorIso : TorOne k L ≅ ModuleCat.of k (LieAbelianization k L) :=
  TorOneIso k L ≪≫ (tensored k L).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (shortIso k L) ≪≫ reducedHomology k L

end Resolution

end
end MathLibrary.HomologicalAlgebra.CEFirstTor
