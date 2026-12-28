import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic

/-! # Actual chain-coordinate change for the two Tate resolutions of a node -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory CategoryTheory.Limits
namespace MathLibrary.HomologicalAlgebra.TateCoordinateChainIso
noncomputable section
universe u
variable (k : Type u) [Field k]
abbrev Q := MvPowerSeries (Fin 2) k
abbrev X := (MvPowerSeries.X (R := k) (0 : Fin 2))
abbrev Y := (MvPowerSeries.X (R := k) (1 : Fin 2))
def I : Ideal (Q k) := Ideal.span ({X k * Y k} : Set (Q k))
abbrev R := Q k ⧸ I k
abbrev red : Q k →+* R k := Ideal.Quotient.mk (I k)
abbrev x : R k := red k (X k)
abbrev y : R k := red k (Y k)

theorem xy_zero : x k*y k=0 := by
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

abbrev Pair := R k × R k

/-- Degree 1 to 0: the Koszul differential. -/
def row : Pair k →ₗ[R k] R k where
  toFun p := x k*p.1+y k*p.2
  map_add' p q := by simp [mul_add]; ring
  map_smul' a p := by simp; ring

/-- Even degree ≥2, ordered γ^[r], (ξ_x ξ_y)γ^[r-1]. False selects z=yξ_x;
true selects z'=xξ_y. -/
def evenD (alt : Bool) : Pair k →ₗ[R k] Pair k where
  toFun p := if alt then (-y k*p.2, x k*(p.1+p.2))
             else (y k*(p.1-p.2),x k*p.2)
  map_add' p q := by
    cases alt <;> apply Prod.ext <;> simp [mul_add,mul_sub] <;> ring
  map_smul' a p := by
    cases alt <;> apply Prod.ext <;> simp [mul_add,mul_sub] <;> ring

/-- Odd degree ≥3, ordered ξ_x γ^[r], ξ_y γ^[r]. -/
def oddD (alt : Bool) : Pair k →ₗ[R k] Pair k where
  toFun p := if alt then (x k*p.1+y k*p.2,-x k*p.1)
             else (x k*p.1+y k*p.2,y k*p.2)
  map_add' p q := by
    cases alt <;> apply Prod.ext <;> simp [mul_add] <;> ring
  map_smul' a p := by
    cases alt <;> apply Prod.ext <;> simp [mul_add] <;> ring

/-- Identity plus the strictly lower divided-power term a=ξ_x ξ_y. -/
def evenPhi : Pair k ≃ₗ[R k] Pair k where
  toFun p := (p.1,p.2+p.1)
  invFun p := (p.1,p.2-p.1)
  left_inv p := by apply Prod.ext <;> simp
  right_inv p := by apply Prod.ext <;> simp
  map_add' p q := by apply Prod.ext <;> simp <;> abel
  map_smul' a p := by apply Prod.ext <;> simp [mul_add]

theorem row_even_zero (alt : Bool) (p : Pair k) :
    row k (evenD k alt p)=0 := by
  cases alt <;> change _ = 0 <;> simp [row,evenD] <;>
  calc
    _ = (x k*y k) * p.1 := by ring
    _ = 0 := by rw [xy_zero,zero_mul]

theorem even_odd_zero (alt : Bool) (p : Pair k) :
    evenD k alt (oddD k alt p)=0 := by
  have h := xy_zero k
  cases alt <;> apply Prod.ext
  all_goals simp [evenD,oddD]
  all_goals first | (linear_combination p.1*h; done) | (linear_combination p.2*h; done)

theorem odd_even_zero (alt : Bool) (p : Pair k) :
    oddD k alt (evenD k alt p)=0 := by
  have h := xy_zero k
  cases alt <;> apply Prod.ext
  all_goals simp [evenD,oddD]
  all_goals first | (linear_combination p.1*h; done) | (linear_combination p.2*h; done)

theorem even_phi_comm (p : Pair k) :
    evenD k false (evenPhi k p) = evenD k true p := by
  apply Prod.ext <;> simp [evenPhi,evenD] <;> ring

theorem odd_phi_comm (p : Pair k) :
    oddD k false p = evenPhi k (oddD k true p) := by
  apply Prod.ext <;> simp [evenPhi,oddD] <;> ring

/-- The full divided-power basis: rank 1 in degree zero, rank 2 in all
positive degrees (all generators modeled by their actual pair coordinates). -/
def obj : ℕ → ModuleCat (R k)
  | 0 => ModuleCat.of (R k) (R k)
  | _+1 => ModuleCat.of (R k) (Pair k)
def dhom (alt : Bool) : (n : ℕ) → obj k (n+1) ⟶ obj k n
  | 0 => ModuleCat.ofHom (row k)
  | n+1 => if n%2=0 then ModuleCat.ofHom (evenD k alt) else ModuleCat.ofHom (oddD k alt)

theorem parity_toggle (n : ℕ) : (n+1)%2=0 ↔ ¬ n%2=0 := by omega

theorem dhom_sq (alt : Bool) (n : ℕ) : dhom k alt (n+1) ≫ dhom k alt n=0 := by
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    exact row_even_zero k alt p
  | succ n =>
    by_cases h : n%2=0
    · have h' : (n+1)%2≠0 := by omega
      simp only [dhom,h,h',if_pos,if_neg]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      exact even_odd_zero k alt p
    · have h' : (n+1)%2=0 := by omega
      simp only [dhom,h,h',if_pos,if_neg]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      exact odd_even_zero k alt p

def complex (alt : Bool) : ChainComplex (ModuleCat (R k)) ℕ :=
  ChainComplex.of (obj k) (dhom k alt) (dhom_sq k alt)

def phiComp : (n : ℕ) → obj k n ⟶ obj k n
  | 0 => 𝟙 _
  | n+1 => if n%2=0 then 𝟙 _ else (evenPhi k).toModuleIso.hom

def psiComp : (n : ℕ) → obj k n ⟶ obj k n
  | 0 => 𝟙 _
  | n+1 => if n%2=0 then 𝟙 _ else (evenPhi k).toModuleIso.inv

theorem phi_psi (n : ℕ) : phiComp k n ≫ psiComp k n=𝟙 _ := by
  cases n with
  | zero => simp [phiComp,psiComp]
  | succ n =>
    by_cases h : n%2=0
    · simp [phiComp,psiComp,h]
    · simp only [phiComp,psiComp,h,if_false]
      exact (evenPhi k).toModuleIso.hom_inv_id

theorem psi_phi (n : ℕ) : psiComp k n ≫ phiComp k n=𝟙 _ := by
  cases n with
  | zero => simp [phiComp,psiComp]
  | succ n =>
    by_cases h : n%2=0
    · simp [phiComp,psiComp,h]
    · simp only [phiComp,psiComp,h,if_false]
      exact (evenPhi k).toModuleIso.inv_hom_id

theorem phiComm (n : ℕ) :
    phiComp k (n+1) ≫ dhom k false n=dhom k true n ≫ phiComp k n := by
  cases n with
  | zero => simp [phiComp,dhom]
  | succ n =>
    by_cases h : n%2=0
    · have h' : (n+1)%2≠0 := by omega
      simp [phiComp,dhom,h,h']
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      exact even_phi_comm k p
    · have h' : (n+1)%2=0 := by omega
      simp [phiComp,dhom,h,h']
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      exact odd_phi_comm k p

theorem psiComm (n : ℕ) :
    psiComp k (n+1) ≫ dhom k true n=dhom k false n ≫ psiComp k n := by
  calc
    _ = psiComp k (n+1) ≫ (dhom k true n ≫ phiComp k n) ≫ psiComp k n := by
      simp [Category.assoc,phi_psi]
    _ = _ := by
      rw [← phiComm k]
      simp [← Category.assoc,psi_phi]

def phi : complex k true ⟶ complex k false :=
  ChainComplex.ofHom _ _ _ _ _ _ (phiComp k) (phiComm k)

def psi : complex k false ⟶ complex k true :=
  ChainComplex.ofHom _ _ _ _ _ _ (psiComp k) (psiComm k)

/-- Actual isomorphism of the full complexes, not just their ranks. -/
def coordinateIso : complex k true ≅ complex k false where
  hom := phi k
  inv := psi k
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact phi_psi k n
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact psi_phi k n

theorem fixes_zero : (coordinateIso k).hom.f 0 = 𝟙 (obj k 0) := rfl
theorem fixes_koszul_one : (coordinateIso k).hom.f 1 = 𝟙 (obj k 1) := rfl
theorem even_coordinate_formula (n : ℕ) (h : n%2≠0) (p : Pair k) :
    ((coordinateIso k).hom.f (n+1)).hom p = (p.1,p.2+p.1) := by
  change (phiComp k (n+1)).hom p=_
  simp only [phiComp,h,if_false]
  rfl

theorem odd_coordinate_formula (n : ℕ) (h : n%2=0) (p : Pair k) :
    ((coordinateIso k).hom.f (n+1)).hom p = p := by
  change (phiComp k (n+1)).hom p=_
  simp only [phiComp,h,if_true]
  rfl

/-- Each formal variable is genuinely nonzero in the unreduced power-series ring. -/
theorem variable_ne_zero (i : Fin 2) :
    (MvPowerSeries.X (R := k) i : Q k) ≠ 0 := by
  intro h
  have hh := congrArg (MvPowerSeries.coeff (Finsupp.single i 1) : Q k →ₗ[k] k) h
  simp [MvPowerSeries.coeff_X] at hh

/-- Exact annihilator of each coordinate in the node algebra, by cancellation
in the actual formal-power-series domain. -/
theorem ann_x (p : R k) : x k*p=0 ↔ ∃ q : R k, p=y k*q := by
  constructor
  · intro h
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective p
    change red k (X k) * red k P =0 at h
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,I,Ideal.mem_span_singleton] at h
    obtain ⟨T,hT⟩ := h
    have hP : P=Y k*T := mul_left_cancel₀ (variable_ne_zero k 0) (by rw [hT]; ring)
    exact ⟨red k T,by rw [hP,map_mul]⟩
  · rintro ⟨q,rfl⟩
    rw [← mul_assoc,xy_zero,zero_mul]

theorem ann_y (p : R k) : y k*p=0 ↔ ∃ q : R k, p=x k*q := by
  constructor
  · intro h
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective p
    change red k (Y k) * red k P=0 at h
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,I,Ideal.mem_span_singleton] at h
    obtain ⟨T,hT⟩ := h
    have hP : P=X k*T := mul_left_cancel₀ (variable_ne_zero k 1) (by rw [hT]; ring)
    exact ⟨red k T,by rw [hP,map_mul]⟩
  · rintro ⟨q,rfl⟩
    rw [← mul_assoc,mul_comm (y k) (x k),xy_zero,zero_mul]

/-- Multiplication by the other formal variable cannot hide a nonzero
coefficient on the zero slice of the first. -/
theorem X_dvd_of_X_dvd_Y_mul (P : Q k) (h : X k ∣ Y k*P) : X k ∣ P := by
  rw [MvPowerSeries.X_dvd_iff] at h ⊢
  intro m hm
  have H : ((Finsupp.single (1 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ)+m) 0=0 := by simp [hm]
  have hh := h _ H
  change MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1+m) (MvPowerSeries.X (R := k) (1 : Fin 2)*P)=0 at hh
  rw [MvPowerSeries.X_def,MvPowerSeries.coeff_add_monomial_mul,one_mul] at hh
  exact hh

theorem row_kernel (p : Pair k) :
    row k p=0 ↔ ∃ a b : R k, p=(y k*a,x k*b) := by
  constructor
  · intro h
    obtain ⟨p₀,p₁⟩ := p
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective p₀
    obtain ⟨Q',rfl⟩ := Ideal.Quotient.mk_surjective p₁
    change x k*(red k P)+y k*(red k Q')=0 at h
    have H : red k (X k*P+Y k*Q')=0 := by
      rw [map_add,map_mul,map_mul]
      exact h
    rw [Ideal.Quotient.eq_zero_iff_mem,I,Ideal.mem_span_singleton] at H
    obtain ⟨T,hT⟩ := H
    have hdiv : X k ∣ Y k*Q' := ⟨Y k*T-P,by linear_combination hT⟩
    obtain ⟨B,hB⟩ := X_dvd_of_X_dvd_Y_mul k Q' hdiv
    have hq : red k Q' = x k*red k B := by rw [hB,map_mul]
    rw [hq,← mul_assoc,mul_comm (y k) (x k),xy_zero,zero_mul,add_zero] at h
    obtain ⟨a,ha⟩ := (ann_x k _).1 h
    exact ⟨a,red k B,by simp only [ha,hq]⟩
  · rintro ⟨a,b,rfl⟩
    change x k*(y k*a)+y k*(x k*b)=0
    rw [← mul_assoc,← mul_assoc,mul_comm (y k) (x k),xy_zero,zero_mul,zero_mul,add_zero]

theorem row_even_exact : Function.Exact (evenD k false) (row k) := by
  intro p
  rw [row_kernel]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨(a+b,b),by apply Prod.ext <;> simp [evenD]⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q.1-q.2,q.2,rfl⟩

theorem even_odd_exact : Function.Exact (oddD k false) (evenD k false) := by
  intro p
  constructor
  · intro h
    have h₁ : y k*(p.1-p.2)=0 := congrArg Prod.fst h
    have h₂ : x k*p.2=0 := congrArg Prod.snd h
    obtain ⟨a,ha⟩ := (ann_y k _).1 h₁
    obtain ⟨b,hb⟩ := (ann_x k _).1 h₂
    use (a,b)
    apply Prod.ext
    · change x k*a+y k*b=p.1
      rw [← ha,← hb]
      ring
    · exact hb.symm
  · rintro ⟨q,rfl⟩
    exact even_odd_zero k false q

theorem odd_even_exact : Function.Exact (evenD k false) (oddD k false) := by
  intro p
  constructor
  · intro h
    have h₁ : x k*p.1+y k*p.2=0 := congrArg Prod.fst h
    have h₂ : y k*p.2=0 := congrArg Prod.snd h
    rw [h₂,add_zero] at h₁
    obtain ⟨a,ha⟩ := (ann_x k _).1 h₁
    obtain ⟨b,hb⟩ := (ann_y k _).1 h₂
    use (a+b,b)
    apply Prod.ext
    · change y k*(a+b-b)=p.1
      rw [add_sub_cancel_right]
      exact ha.symm
    · exact hb.symm
  · rintro ⟨q,rfl⟩
    exact odd_even_zero k false q

/-- The residue is exactly the power-series constant coefficient. -/
def residue : R k →+* k :=
  Ideal.Quotient.lift (I k) MvPowerSeries.constantCoeff (by
    intro P h
    rw [I,Ideal.mem_span_singleton] at h
    obtain ⟨T,rfl⟩ := h
    simp)

theorem residue_red (P : Q k) : residue k (red k P)=MvPowerSeries.constantCoeff P := rfl
theorem residue_x : residue k (x k)=0 := MvPowerSeries.constantCoeff_X _
theorem residue_y : residue k (y k)=0 := MvPowerSeries.constantCoeff_X _

theorem constant_zero_split (P : Q k) (h : MvPowerSeries.constantCoeff P=0) :
    ∃ A B : Q k, P=X k*A+Y k*B := by
  let P0 : Q k := fun m => if m 0=0 then MvPowerSeries.coeff m P else 0
  have hA : X k ∣ P-P0 := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    simp only [map_sub,MvPowerSeries.coeff_apply]
    change P m - (if m 0=0 then P m else 0)=0
    simp [hm]
  have hB : Y k ∣ P0 := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    change (if m 0=0 then MvPowerSeries.coeff m P else 0)=0
    by_cases h₀ : m 0=0
    · have hz : m=0 := by
        ext i
        fin_cases i
        · exact h₀
        · exact hm
      rw [if_pos h₀,hz,MvPowerSeries.coeff_zero_eq_constantCoeff_apply,h]
    · simp [h₀]
  obtain ⟨A,hA⟩ := hA
  obtain ⟨B,hB⟩ := hB
  exact ⟨A,B,by rw [← hA,← hB]; ring⟩

theorem residue_kernel (p : R k) :
    residue k p=0 ↔ ∃ a b : R k, p=x k*a+y k*b := by
  constructor
  · intro h
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨A,B,hP⟩ := constant_zero_split k P h
    exact ⟨red k A,red k B,by rw [hP,map_add,map_mul,map_mul]⟩
  · rintro ⟨a,b,rfl⟩
    simp [residue_x,residue_y]

theorem residue_surj : Function.Surjective (residue k) :=
  fun c => ⟨red k (MvPowerSeries.C c),by rw [residue_red,MvPowerSeries.constantCoeff_C]⟩

/-- Exact degree-zero augmentation and the degreewise chain-coordinate change. -/
local instance residueAction : Module (R k) k := Module.compHom k (residue k)
def augmentationLinear : R k →ₗ[R k] k where
  toFun := residue k
  map_add' := map_add _
  map_smul' := fun a b => map_mul (residue k) a b

def augmentation : obj k 0 ⟶ ModuleCat.of (R k) k := ModuleCat.ofHom (augmentationLinear k)

theorem augmentation_exact : Function.Exact (row k) (augmentationLinear k) := by
  intro p
  change residue k p=0 ↔ ∃ q : Pair k, row k q=p
  rw [residue_kernel]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨(a,b),rfl⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨a,b,rfl⟩

theorem augmentation_compatible :
    (coordinateIso k).hom.f 0 ≫ augmentation k = augmentation k := by
  rw [fixes_zero]
  change (𝟙 (obj k 0)) ≫ augmentation k = augmentation k
  exact Category.id_comp _

/-- Degreewise exactness in every positive degree of the first actual
Tate complex, including the transition to the Koszul row. -/
theorem exact_dhom_false (n : ℕ) :
    Function.Exact (ConcreteCategory.hom (dhom k false (n+1)))
      (ConcreteCategory.hom (dhom k false n)) := by
  cases n with
  | zero => exact row_even_exact k
  | succ n =>
    by_cases h : n%2=0
    · have h' : (n+1)%2≠0 := by omega
      simp only [dhom,h,h',if_pos,if_false]
      exact even_odd_exact k
    · have h' : (n+1)%2=0 := by omega
      simp only [dhom,h,h',if_pos,if_false]
      exact odd_even_exact k

/-- All terms are the genuine free modules of the displayed basis. -/
theorem obj_projective (n : ℕ) : Projective (obj k n) := by
  cases n with
  | zero => change Projective (ModuleCat.of (R k) (R k)); infer_instance
  | succ n =>
    change Projective (ModuleCat.of (R k) (Pair k))
    exact ModuleCat.projective_of_free ((Module.Basis.singleton (PUnit.{1}) (R k)).prod (Module.Basis.singleton (PUnit.{1}) (R k)))

theorem augmentation_zero : dhom k false 0 ≫ augmentation k=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  exact (augmentation_exact k _).2 ⟨p,rfl⟩

/-- Actual projective resolution of the residue field using z=yξ_x. -/
def resolutionFalse : ProjectiveResolution (ModuleCat.of (R k) k) := by
  let K := complex k false
  let f := dhom k false 0
  let g := augmentation k
  let S := ShortComplex.mk f g (augmentation_zero k)
  have hex : S.Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact augmentation_exact k
  have hep : Epi g := by
    rw [ModuleCat.epi_iff_surjective]
    exact residue_surj k
  have hw : K.d 1 0 ≫ g=0 := by
    rw [show K.d 1 0=f from ChainComplex.of_d _ _ _ 0]
    exact augmentation_zero k
  let π := (ChainComplex.toSingle₀Equiv K (ModuleCat.of (R k) k)).symm ⟨g,hw⟩
  have hπ : π.f 0=g := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  refine {complex:=K,projective:=obj_projective k,π:=π,quasiIso:=⟨?_⟩}
  intro i
  cases i with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
    · dsimp
      refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hex,hep⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by change (𝟙 S.X₁) ≫ S.f=K.d 1 0 ≫ 𝟙 S.X₂
            rw [show K.d 1 0=f from ChainComplex.of_d _ _ _ 0,Category.id_comp]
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
    have hf : T.f=dhom k false (i+1) := ChainComplex.of_d (obj k) (dhom k false) (dhom_sq k false) (i+1)
    have hg : T.g=dhom k false i := ChainComplex.of_d (obj k) (dhom k false) (dhom_sq k false) i
    change Function.Exact (ConcreteCategory.hom T.f) (ConcreteCategory.hom T.g)
    rw [hf,hg]
    exact exact_dhom_false k i

/-- The alternate genuine projective resolution and its augmentation are
transported by the explicitly proven coordinate chain isomorphism. -/
def resolutionTrue : ProjectiveResolution (ModuleCat.of (R k) k) where
  complex := complex k true
  projective := obj_projective k
  π := (coordinateIso k).hom ≫ (resolutionFalse k).π
  quasiIso := by
    have h₁ : QuasiIso (coordinateIso k).hom := quasiIso_of_isIso _
    have h₂ : QuasiIso (resolutionFalse k).π := (resolutionFalse k).quasiIso
    exact quasiIso_comp (coordinateIso k).hom (resolutionFalse k).π (hφ := h₁) (hφ' := h₂)

theorem resolution_augmentation_comm :
    (coordinateIso k).hom ≫ (resolutionFalse k).π = (resolutionTrue k).π := rfl

end
end MathLibrary.HomologicalAlgebra.TateCoordinateChainIso
