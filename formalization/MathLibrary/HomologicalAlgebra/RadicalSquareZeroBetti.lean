import MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic

/-! # The true radical-square-zero bivariate local algebra and its Betti numbers -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators
namespace MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti

noncomputable section
universe u
variable (k : Type u) [Field k]
abbrev V := Fin 2 → k
abbrev S := TrivSqZeroExt k (V k)
abbrev P := MvPolynomial (Fin 2) k
def maxIdeal : Ideal (P k) := Ideal.span (Set.range (MvPolynomial.X : Fin 2 → P k))
def relIdeal : Ideal (P k) := (maxIdeal k)^2
abbrev R := P k ⧸ relIdeal k
abbrev red : P k →ₐ[k] R k := Ideal.Quotient.mkₐ k (relIdeal k)
abbrev x (i : Fin 2) : R k := red k (MvPolynomial.X i)
abbrev e (i : Fin 2) : V k := (Pi.basisFun k (Fin 2)) i
abbrev eps (i : Fin 2) : S k := TrivSqZeroExt.inr (e k i)

theorem relIdeal_span :
    relIdeal k = Ideal.span (Set.range (fun ij : Fin 2 × Fin 2 =>
      (MvPolynomial.X ij.1 : P k) * MvPolynomial.X ij.2)) := by
  rw [relIdeal,pow_two,maxIdeal,Ideal.span_mul_span]
  congr 1
  ext p
  constructor
  · rintro ⟨a,⟨i,rfl⟩,b,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩

theorem xx_zero (i j : Fin 2) : x k i * x k j=0 := by
  change red k (MvPolynomial.X i) * red k (MvPolynomial.X j)=0
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [relIdeal_span]
  exact Ideal.subset_span ⟨(i,j),rfl⟩

def evalSq : P k →ₐ[k] S k := MvPolynomial.aeval (eps k)

theorem eval_kills_rel (p : P k) (hp : p ∈ relIdeal k) : evalSq k p=0 := by
  have h : relIdeal k ≤ RingHom.ker (evalSq k).toRingHom := by
    rw [relIdeal_span,Ideal.span_le]
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change evalSq k (MvPolynomial.X i * MvPolynomial.X j)=0
    simp [evalSq,TrivSqZeroExt.inr_mul_inr]
  exact h hp

def toSq : R k →ₐ[k] S k :=
  Ideal.Quotient.liftₐ (relIdeal k) (evalSq k) (eval_kills_rel k)

theorem toSq_red (p : P k) : toSq k (red k p)=evalSq k p :=
  Ideal.Quotient.lift_mk _ _ _

theorem toSq_x (i : Fin 2) : toSq k (x k i)=eps k i := by
  rw [toSq_red]
  exact MvPolynomial.aeval_X _ _

/-- Send an arbitrary radical vector to its corresponding linear polynomial
class in the actual quotient. -/
def radicalLinear : V k →ₗ[k] R k :=
  (Pi.basisFun k (Fin 2)).constr k (x k)

theorem radicalLinear_apply (v : V k) :
    radicalLinear k v = v 0 • x k 0+v 1 • x k 1 := by
  rw [radicalLinear,Module.Basis.constr_apply_fintype,Fin.sum_univ_two]
  simp [Pi.basisFun_equivFun]

theorem radicalLinear_mul_zero (v w : V k) :
    radicalLinear k v * radicalLinear k w=0 := by
  rw [radicalLinear_apply,radicalLinear_apply]
  simp [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,xx_zero]

def fromSq : S k →ₐ[k] R k :=
  TrivSqZeroExt.liftEquivOfComm ⟨radicalLinear k,radicalLinear_mul_zero k⟩

theorem fromSq_inr (v : V k) : fromSq k (TrivSqZeroExt.inr v)=radicalLinear k v := by
  rw [fromSq,TrivSqZeroExt.liftEquivOfComm_apply,TrivSqZeroExt.lift_apply_inr]

theorem fromSq_eps (i : Fin 2) : fromSq k (eps k i)=x k i := by
  rw [fromSq_inr,radicalLinear,Module.Basis.constr_basis]

theorem from_to : (fromSq k).comp (toSq k) = AlgHom.id k (R k) := by
  apply AlgHom.ext
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  have he : (fromSq k).comp (evalSq k)=red k := by
    ext i
    simp [evalSq,fromSq_eps]
    rfl
  change fromSq k (toSq k (red k p))=red k p
  rw [toSq_red]
  exact AlgHom.congr_fun he p

theorem to_from : (toSq k).comp (fromSq k) = AlgHom.id k (S k) := by
  apply TrivSqZeroExt.algHom_ext
  intro v
  change toSq k (fromSq k (TrivSqZeroExt.inr v))=TrivSqZeroExt.inr v
  rw [fromSq_inr,radicalLinear_apply,map_add,map_smul,map_smul,toSq_x,toSq_x]
  apply TrivSqZeroExt.ext
  · simp
  · funext i
    fin_cases i <;> simp [Pi.basisFun_apply]

/-- Genuine algebra equivalence between the actual polynomial quotient
and the three-dimensional trivial square-zero algebra. -/
def coords : R k ≃ₐ[k] S k :=
  AlgEquiv.ofAlgHom (toSq k) (fromSq k) (to_from k) (from_to k)

local instance ringNontrivial : Nontrivial (R k) := (coords k).symm.injective.nontrivial

abbrev residueHom : R k →ₐ[k] k := (TrivSqZeroExt.fstHom k k (V k)).comp (toSq k)
abbrev res (r : R k) : k := residueHom k r
abbrev vec (r : R k) : V k := (coords k r).snd

def scalar (c : k) : R k := (coords k).symm (TrivSqZeroExt.inl c)
def radical (v : V k) : R k := (coords k).symm (TrivSqZeroExt.inr v)

theorem res_scalar (c : k) : res k (scalar k c)=c := by
  change ((coords k) ((coords k).symm (TrivSqZeroExt.inl c))).fst=c
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem radical_x (i : Fin 2) : radical k (e k i)=x k i := by
  apply (coords k).injective
  rw [radical,AlgEquiv.apply_symm_apply]
  exact (toSq_x k i).symm

theorem radical_coords (v : V k) : coords k (radical k v)=TrivSqZeroExt.inr v :=
  (coords k).apply_symm_apply _

theorem radical_mul (i : Fin 2) (r : R k) :
    coords k (x k i * r)=TrivSqZeroExt.inr (res k r • e k i) := by
  rw [map_mul]
  change toSq k (x k i) * toSq k r = _
  rw [toSq_x]
  apply TrivSqZeroExt.ext <;> simp
  rfl

theorem res_x (i : Fin 2) : res k (x k i)=0 := by
  change (toSq k (x k i)).fst=0
  rw [toSq_x]
  rfl

theorem res_radical (v : V k) : res k (radical k v)=0 := by
  change (coords k (radical k v)).fst=0
  rw [radical_coords]
  rfl

theorem radical_reconstruct (r : R k) (h : res k r=0) : radical k (vec k r)=r := by
  apply (coords k).injective
  rw [radical_coords]
  apply TrivSqZeroExt.ext
  · exact h.symm
  · rfl

/-- Binary words, as a genuine finite indexing type in each degree. -/
def Word : ℕ → Type
  | 0 => PUnit
  | n+1 => Fin 2 × Word n

instance wordFintype : (n : ℕ) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => letI := wordFintype n; inferInstanceAs (Fintype (Fin 2 × Word n))

instance wordDecidableEq : (n : ℕ) → DecidableEq (Word n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n+1 => letI := wordDecidableEq n; inferInstanceAs (DecidableEq (Fin 2 × Word n))

theorem word_card (n : ℕ) : Fintype.card (Word n)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Fin 2 × Word n)=2^(n+1)
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ,Nat.mul_comm]

abbrev Free (n : ℕ) := Word n → R k

/-- The map of actual free modules strips the first letter, multiplying
by the corresponding radical generator. -/
def d (n : ℕ) : Free k (n+1) →ₗ[R k] Free k n where
  toFun f i := x k 0 * f (0,i)+x k 1 * f (1,i)
  map_add' f g := by
    funext i
    change x k 0*(f (0,i)+g (0,i))+x k 1*(f (1,i)+g (1,i)) =
      x k 0*f (0,i)+x k 1*f (1,i)+(x k 0*g (0,i)+x k 1*g (1,i))
    rw [mul_add,mul_add]
    abel
  map_smul' r f := by
    funext i
    change x k 0*(r*f (0,i))+x k 1*(r*f (1,i)) =
      r*(x k 0*f (0,i)+x k 1*f (1,i))
    rw [mul_add,mul_left_comm (x k 0) r,mul_left_comm (x k 1) r]

theorem d_res_zero (n : ℕ) (f : Free k (n+1)) (i : Word n) :
    res k (d k n f i)=0 := by
  change residueHom k (x k 0*f (0,i)+x k 1*f (1,i))=0
  rw [map_add,map_mul,map_mul]
  change res k (x k 0)*res k (f (0,i))+res k (x k 1)*res k (f (1,i))=0
  rw [res_x,res_x,zero_mul,zero_mul,add_zero]

theorem d_vec (n : ℕ) (f : Free k (n+1)) (i : Word n) (j : Fin 2) :
    vec k (d k n f i) j=res k (f (j,i)) := by
  change ((coords k) (x k 0*f (0,i)+x k 1*f (1,i))).snd j = _
  rw [map_add,radical_mul,radical_mul]
  fin_cases j <;> simp [TrivSqZeroExt.snd_add,Pi.basisFun_apply]

theorem d_kernel_iff (n : ℕ) (f : Free k (n+1)) :
    d k n f=0 ↔ ∀ i, res k (f i)=0 := by
  constructor
  · intro h i
    obtain ⟨j,i⟩ := i
    rw [← d_vec k n f i j,h]
    simp [vec]
  · intro h
    funext i
    apply (coords k).injective
    change coords k (d k n f i)=coords k (0:R k)
    rw [map_zero]
    apply TrivSqZeroExt.ext
    · exact d_res_zero k n f i
    · funext j
      change vec k (d k n f i) j=0
      rw [d_vec]
      exact h (j,i)

theorem d_image_iff (n : ℕ) (f : Free k n) :
    (∃ g : Free k (n+1), d k n g=f) ↔ ∀ i, res k (f i)=0 := by
  constructor
  · rintro ⟨g,rfl⟩ i
    exact d_res_zero k n g i
  · intro h
    let g : Free k (n+1) := fun i => scalar k (vec k (f i.2) i.1)
    refine ⟨g,?_⟩
    funext i
    apply (coords k).injective
    apply TrivSqZeroExt.ext
    · exact (d_res_zero k n g i).trans (h i).symm
    · funext j
      change vec k (d k n g i) j=vec k (f i) j
      rw [d_vec]
      exact res_scalar k _

theorem free_exact (n : ℕ) : Function.Exact (d k (n+1)) (d k n) := by
  intro f
  change d k n f=0 ↔ ∃ g, d k (n+1) g=f
  rw [d_kernel_iff,d_image_iff]
  
theorem dd_zero (n : ℕ) : (d k n).comp (d k (n+1))=0 := by
  apply LinearMap.ext
  intro f
  change d k n (d k (n+1) f)=0
  exact (free_exact k n _).2 ⟨f,rfl⟩

local instance residueAction : Module (R k) k :=
  Module.compHom k (residueHom k).toRingHom

local instance residueTower : IsScalarTower k (R k) k :=
  IsScalarTower.of_algebraMap_smul (show ∀ (r : k) (c : k),
    algebraMap k (R k) r • c = r • c from by
    intro r c
    change residueHom k (algebraMap k (R k) r)*c=r*c
    rw [AlgHom.commutes]
    rfl)

abbrev residueObj := ModuleCat.of (R k) k
abbrev freeObj (n : ℕ) := ModuleCat.of (R k) (Free k n)

def reduction : Free k 0 →ₗ[R k] k where
  toFun f := res k (f PUnit.unit)
  map_add' f g := map_add (residueHom k) (f PUnit.unit) (g PUnit.unit)
  map_smul' r f := map_mul (residueHom k) r (f PUnit.unit)

theorem reduction_surj : Function.Surjective (reduction k) := by
  intro c
  exact ⟨fun _ => scalar k c,res_scalar k c⟩

theorem augmentation_exact : Function.Exact (d k 0) (reduction k) := by
  intro f
  change res k (f PUnit.unit)=0 ↔ ∃ g, d k 0 g=f
  rw [d_image_iff]
  constructor
  · intro h i
    cases i
    exact h
  · intro h
    exact h PUnit.unit

def dhom (n : ℕ) : freeObj k (n+1) ⟶ freeObj k n := ModuleCat.ofHom (d k n)

def augmentation : freeObj k 0 ⟶ residueObj k := ModuleCat.ofHom (reduction k)

theorem augmentation_zero : dhom k 0 ≫ augmentation k=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact (augmentation_exact k _).2 ⟨f,rfl⟩

/-- Genuine infinite resolution with every term a finite free module. -/
def complex : ChainComplex (ModuleCat (R k)) ℕ :=
  ChainComplex.of (freeObj k) (dhom k) (by
    intro n
    apply ModuleCat.hom_ext
    exact dd_zero k n)

theorem complex_d (n : ℕ) : (complex k).d (n+1) n=dhom k n :=
  ChainComplex.of_d _ _ _ n

theorem free_projective (n : ℕ) : Projective (freeObj k n) := by
  letI : Module.Free (R k) (Free k n) := Module.Free.of_basis (Pi.basisFun (R k) (Word n))
  infer_instance

noncomputable def resolution : ProjectiveResolution (residueObj k) := by
  let K := complex k
  let f := dhom k 0
  let g := augmentation k
  let S := ShortComplex.mk f g (augmentation_zero k)
  have hex : S.Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact augmentation_exact k
  have hep : Epi g := by
    rw [ModuleCat.epi_iff_surjective]
    exact reduction_surj k
  have hw : K.d 1 0 ≫ g=0 := by
    rw [complex_d]
    exact augmentation_zero k
  let π := (ChainComplex.toSingle₀Equiv K (residueObj k)).symm ⟨g,hw⟩
  have hπ : π.f 0=g := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  refine {complex:=K,projective:=free_projective k,π:=π,quasiIso:=⟨?_⟩}
  intro i
  cases i with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
    · dsimp
      refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hex,hep⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by change (𝟙 S.X₁) ≫ S.f=K.d 1 0 ≫ 𝟙 S.X₂
            rw [complex_d,Category.id_comp]
            exact (Category.comp_id f).symm)
        (by change (𝟙 S.X₂) ≫ S.g=π.f 0 ≫ 𝟙 S.X₃
            rw [hπ,Category.id_comp]
            exact (Category.comp_id g).symm)
    all_goals rfl
  | succ i =>
    refine (quasiIsoAt_iff_exactAt' π (i+1) (ChainComplex.exactAt_succ_single_obj _ i)).2 ?_
    rw [HomologicalComplex.exactAt_iff' K (i+2) (i+1) i (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    let T := K.sc' (i+2) (i+1) i
    have hf : T.f=dhom k (i+1) := complex_d k (i+1)
    have hg : T.g=dhom k i := complex_d k i
    change Function.Exact (ConcreteCategory.hom T.f) (ConcreteCategory.hom T.g)
    rw [hf,hg]
    exact free_exact k i

/-- An R-linear morphism into the actual residue module kills every
tuple with values in the radical. -/
theorem hom_kills_radical (n : ℕ) (f : freeObj k n ⟶ residueObj k)
    (v : Free k n) (hv : ∀ i, res k (v i)=0) : f.hom v=0 := by
  classical
  let B := Pi.basisFun (R k) (Word n)
  have he : (∑ i, v i • B i)=v := by
    have h := B.sum_repr v
    simpa [B,Pi.basisFun_repr] using h
  rw [← he,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul]
  change res k (v i)*f.hom (B i)=0
  rw [hv,zero_mul]

theorem linearYoneda_d_zero (n : ℕ) :
    ((resolution k).complex.linearYonedaObj (R k) (residueObj k)).d n (n+1)=0 := by
  rw [ChainComplex.linearYonedaObj_d]
  rw [show (resolution k).complex.d (n+1) n=dhom k n from complex_d k n]
  change ModuleCat.ofHom (Linear.leftComp (R k) (residueObj k) (dhom k n))=0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change f.hom (d k n v)=0
  exact hom_kills_radical k n f _ (d_res_zero k n v)

/-- Minimality: the actual differentials become zero under the residue
coefficient Hom functor, in every degree. -/
theorem resolution_rank (n : ℕ) :
    Module.finrank (R k) (Free k n)=2^n := by
  rw [Module.finrank_pi,word_card]

/-- Evaluation on the actual free basis identifies the degree-n Hom
object with a tuple of residue coefficient values. -/
def homEval (n : ℕ) : (freeObj k n ⟶ residueObj k) ≃ₗ[R k] (Word n → k) :=
  ModuleCat.homLinearEquiv.trans ((Pi.basisFun (R k) (Word n)).constr (R k)).symm

abbrev extObj (n : ℕ) :=
  (((Ext (R k) (ModuleCat (R k)) n).obj (Opposite.op (residueObj k))).obj (residueObj k))

/-- Genuine derived Ext of the residue module, computed using the
explicit actual projective resolution and zero Hom differential. -/
def extEquiv (n : ℕ) : extObj k n ≃ₗ[R k] (Word n → k) := by
  let P := resolution k
  let C := P.complex.linearYonedaObj (R k) (residueObj k)
  have hout : C.d n (n+1)=0 := linearYoneda_d_zero k n
  let ecyc := C.iCyclesIso n (n+1) (by simp) hout
  let e : C.cycles n ≅ C.homology n := by
    cases n with
    | zero => exact C.isoHomologyπ₀
    | succ m => exact C.isoHomologyπ m (m+1) (by simp) (linearYoneda_d_zero k m)
  let ed : extObj k n ≅ C.homology n :=
    @ProjectiveResolution.isoExt (R k) _ (ModuleCat (R k)) _ _ _ _ _ P n (residueObj k)
  exact (ed ≪≫ e.symm ≪≫ ecyc).toLinearEquiv.trans (homEval k n)

abbrev scalarFunctor : ModuleCat (R k) ⥤ ModuleCat k :=
  ModuleCat.restrictScalars (algebraMap k (R k))

def dimK (X : ModuleCat (R k)) : ℕ :=
  Module.finrank k ((scalarFunctor k).obj X)

def residueTupleRestriction (n : ℕ) :
    (scalarFunctor k).obj (ModuleCat.of (R k) (Word n → k)) ≃ₗ[k] (Word n → k) :=
  { Equiv.refl _ with
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro a f
      funext i
      change residueHom k (algebraMap k (R k) a)*f i=a*f i
      rw [AlgHom.commutes]
      rfl }

/-- These are dimensions of the actual derived Ext modules, not a
merely stipulated rank recurrence. -/
theorem actual_betti (n : ℕ) : dimK k (extObj k n)=2^n := by
  unfold dimK
  let e := ((scalarFunctor k).mapIso (extEquiv k n).toModuleIso).toLinearEquiv
  rw [e.finrank_eq,(residueTupleRestriction k n).finrank_eq,Module.finrank_pi,word_card]

/-- In the complete-intersection coefficient formula, first two ranks
would force e=2, c=3; the coefficient in degree 3 is choose(e,3)+e*c. -/
theorem wrong_complete_intersection_fit (a c : ℕ) (h1 : a=2)
    (h2 : Nat.choose a 2+c=4) :
    c=3 ∧ Nat.choose a 3+a*c=6 ∧ 2^3-(Nat.choose a 3+a*c)=2 := by
  subst a
  norm_num at h2 ⊢
  omega

theorem actual_degree_three : dimK k (extObj k 3)=8 := actual_betti k 3

/-- The actual residue kernel is the ideal generated by the two coordinate classes. -/
def radicalIdeal : Ideal (R k) := RingHom.ker (residueHom k).toRingHom

theorem radical_eq_linear (v : V k) : radical k v=radicalLinear k v :=
  fromSq_inr k v

theorem radicalIdeal_span : radicalIdeal k=Ideal.span (Set.range (x k)) := by
  apply le_antisymm
  · intro r hr
    change res k r=0 at hr
    rw [← radical_reconstruct k r hr,radical_eq_linear,radicalLinear_apply]
    have hx0 : x k 0 ∈ Ideal.span (Set.range (x k)) :=
      Ideal.subset_span (Set.mem_range_self (0:Fin 2))
    have hx1 : x k 1 ∈ Ideal.span (Set.range (x k)) :=
      Ideal.subset_span (Set.mem_range_self (1:Fin 2))
    apply Ideal.add_mem
    · exact ((Ideal.span (Set.range (x k)) : Submodule (R k) (R k)).restrictScalars k).smul_mem _ hx0
    · exact ((Ideal.span (Set.range (x k)) : Submodule (R k) (R k)).restrictScalars k).smul_mem _ hx1
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact res_x k i

theorem radicalIdeal_sq : radicalIdeal k ^ 2=⊥ := by
  rw [pow_two,eq_bot_iff,Ideal.mul_le]
  intro a ha b hb
  change res k a=0 at ha
  change res k b=0 at hb
  rw [Ideal.mem_bot,← radical_reconstruct k a ha,← radical_reconstruct k b hb]
  apply (coords k).injective
  rw [map_mul,radical_coords,radical_coords,TrivSqZeroExt.inr_mul_inr,map_zero]

theorem radicalIdeal_maximal : (radicalIdeal k).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (residueHom k).toRingHom
    (fun c => ⟨scalar k c,res_scalar k c⟩)

theorem radical_unique_maximal (I : Ideal (R k)) (h : I.IsMaximal) :
    I=radicalIdeal k := by
  symm
  apply (radicalIdeal_maximal k).eq_of_le h.ne_top
  intro r hr
  have hsq : r^2=0 := by
    have hm : r*r ∈ radicalIdeal k * radicalIdeal k := Ideal.mul_mem_mul hr hr
    have hpow := radicalIdeal_sq k
    rw [pow_two] at hpow
    rw [hpow,Ideal.mem_bot] at hm
    rw [pow_two]
    exact hm
  apply h.isPrime.mem_of_pow_mem 2
  rw [hsq]
  exact Ideal.zero_mem _

theorem res_radical_tuple (n : ℕ) (f : Free k (n+1)) (i : Word n) :
    d k n f i∈radicalIdeal k := d_res_zero k n f i

/-- Pointwise actual coefficient reduction, whose kernel is the radical
part of the free module, hence the next relation module. -/
def reduceTuple (n : ℕ) : Free k n →ₗ[R k] (Word n → k) where
  toFun f i := res k (f i)
  map_add' f g := by funext i; exact map_add (residueHom k) (f i) (g i)
  map_smul' r f := by funext i; exact map_mul (residueHom k) r (f i)

theorem ker_d_eq_radical (n : ℕ) :
    LinearMap.ker (d k n)=LinearMap.ker (reduceTuple k (n+1)) := by
  ext f
  rw [LinearMap.mem_ker,d_kernel_iff,LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    exact congrFun h i

theorem ker_augmentation_eq_radical :
    LinearMap.ker (reduction k)=LinearMap.ker (reduceTuple k 0) := by
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    cases i
    exact h
  · intro h
    exact congrFun h PUnit.unit

theorem radical_scalar_mult (r : R k) (v : V k) :
    vec k (r*radical k v)=res k r • v := by
  change ((coords k) (r*radical k v)).snd=_
  rw [map_mul,radical_coords]
  simp
  rfl

/-- The radical part of rank 2ⁿ splits into exactly two residual
coordinates per basis word, by the actual polynomial-quotient coordinates. -/
def relationModuleEquiv (n : ℕ) :
    LinearMap.ker (reduceTuple k n) ≃ₗ[R k] (Word (n+1) → k) where
  toFun z i := vec k (z.val i.2) i.1
  invFun f := ⟨fun i => radical k (fun j => f (j,i)), by
    rw [LinearMap.mem_ker]
    funext i
    exact res_radical k _⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    exact radical_reconstruct k (z.val i) (congrFun z.property i)
  right_inv f := by
    funext i
    obtain ⟨j,i⟩ := i
    change (coords k (radical k (fun j => f (j,i)))).snd j=f (j,i)
    rw [radical_coords]
    rfl
  map_add' z w := by
    funext i
    obtain ⟨j,i⟩ := i
    change (coords k (z.val i+w.val i)).snd j =
      (coords k (z.val i)).snd j+(coords k (w.val i)).snd j
    rw [map_add,TrivSqZeroExt.snd_add]
    rfl
  map_smul' r z := by
    funext i
    obtain ⟨j,i⟩ := i
    have h : res k (z.val i)=0 := congrFun z.property i
    change vec k (r*z.val i) j=res k r*vec k (z.val i) j
    conv_lhs => rw [← radical_reconstruct k (z.val i) h,radical_scalar_mult]
    rfl

/-- Hence no parameters satisfying the complete-intersection Betti
formula in degrees 1 and 2 can satisfy its degree-three consequence. -/
theorem incompatible_complete_intersection_coefficients (a c : ℕ)
    (h1 : a=dimK k (extObj k 1))
    (h2 : Nat.choose a 2+c=dimK k (extObj k 2)) :
    Nat.choose a 3+a*c≠dimK k (extObj k 3) := by
  rw [actual_betti k 1] at h1
  rw [actual_betti k 2] at h2
  have h := wrong_complete_intersection_fit a c h1 h2
  rw [h.2.1,actual_degree_three]
  decide

end
end MathLibrary.HomologicalAlgebra.RadicalSquareZeroBetti
