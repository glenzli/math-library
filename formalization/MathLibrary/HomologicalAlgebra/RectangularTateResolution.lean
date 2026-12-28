import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-! # The actual rectangular complete-intersection Tate resolution -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject
open scoped BigOperators TensorProduct
namespace MathLibrary.HomologicalAlgebra.RectangularTateResolution
noncomputable section
universe u
variable (k : Type u) [Field k]
abbrev Q := MvPowerSeries (Fin 2) k
abbrev X := MvPowerSeries.X (R := k) (0 : Fin 2)
abbrev Y := MvPowerSeries.X (R := k) (1 : Fin 2)
def I : Ideal (Q k) := Ideal.span ({(X k)^2,(Y k)^3} : Set (Q k))
abbrev R := Q k ⧸ I k
abbrev red : Q k →+* R k := Ideal.Quotient.mk (I k)
abbrev x : R k := red k (X k)
abbrev y : R k := red k (Y k)

def exp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a+Finsupp.single 1 b
@[simp] theorem exp_zero (a b : ℕ) : exp a b 0=a := by simp [exp]
@[simp] theorem exp_one (a b : ℕ) : exp a b 1=b := by simp [exp]
theorem exp_repr (m : Fin 2 →₀ ℕ) : exp (m 0) (m 1)=m := by
  ext i
  fin_cases i <;> simp
theorem exp_le (a b c d : ℕ) : exp a b ≤ exp c d ↔ a≤c ∧ b≤d := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h,h'⟩ i
    fin_cases i <;> simpa
theorem exp_x (a : ℕ) : exp a 0=Finsupp.single 0 a := by simp [exp]
theorem exp_y (b : ℕ) : exp 0 b=Finsupp.single 1 b := by simp [exp]
theorem exp_sub (a b c d : ℕ) : exp a b-exp c d=exp (a-c) (b-d) := by
  ext i
  fin_cases i <;> simp [Finsupp.tsub_apply]

/-- The actual ideal (X²,Y³) is exactly the vanishing of the six low coefficients. -/
theorem mem_ideal_iff (f : Q k) :
    f ∈ I k ↔ ∀ a b : ℕ, a<2 → b<3 → MvPowerSeries.coeff (exp a b) f=0 := by
  constructor
  · intro h a b ha hb
    rw [I,Ideal.mem_span_pair] at h
    obtain ⟨p,q,rfl⟩ := h
    have hp := (MvPowerSeries.X_pow_dvd_iff (s := (0 : Fin 2)) (n := 2) (φ := p*(X k)^2)).mp
      (dvd_mul_left _ _) (exp a b) (by simp; omega)
    have hq := (MvPowerSeries.X_pow_dvd_iff (s := (1 : Fin 2)) (n := 3) (φ := q*(Y k)^3)).mp
      (dvd_mul_left _ _) (exp a b) (by simp; omega)
    rw [map_add,hp,hq,add_zero]
  · intro h
    let p : Q k := fun m => if 2 ≤ m 0 then MvPowerSeries.coeff m f else 0
    have hp : (X k)^2 ∣ p := by
      rw [MvPowerSeries.X_pow_dvd_iff]
      intro m hm
      change (if 2 ≤ m 0 then _ else _) = 0
      simp [not_le.mpr hm]
    have hq : (Y k)^3 ∣ f-p := by
      rw [MvPowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub]
      change MvPowerSeries.coeff m f - (if 2 ≤ m 0 then _ else _) = 0
      by_cases hx : 2 ≤ m 0
      · simp [hx]
      · have hz := h (m 0) (m 1) (by omega) hm
        rw [exp_repr] at hz
        simp [hx,hz]
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    rw [I,Ideal.mem_span_pair]
    refine ⟨p',q',?_⟩
    calc
      _ = p+(f-p) := by rw [hq',hp']; ring
      _ = f := by abel

theorem x_sq : (x k)^2=0 := by
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)
theorem y_cube : (y k)^3=0 := by
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

abbrev Ix := Fin 2
abbrev Iy := Fin 3
abbrev Coeffs := Ix → Iy → k
def raw (f : Q k) : Coeffs k := fun a b => MvPowerSeries.coeff (exp a b) f
theorem raw_eq_iff (f g : Q k) : raw k f=raw k g ↔ f-g∈I k := by
  rw [mem_ideal_iff]
  constructor
  · intro h a b ha hb
    rw [map_sub,sub_eq_zero]
    exact congrFun (congrFun h ⟨a,ha⟩) ⟨b,hb⟩
  · intro h
    funext a b
    exact sub_eq_zero.mp (by simpa only [map_sub] using h a b a.isLt b.isLt)

/-- Representatives of the actual power-series quotient, not an asserted coefficient model. -/
def rep (p : R k) : Q k := Classical.choose (Ideal.Quotient.mk_surjective p)
theorem rep_red (p : R k) : red k (rep k p)=p := Classical.choose_spec (Ideal.Quotient.mk_surjective p)
def coeffs (p : R k) : Coeffs k := raw k (rep k p)
@[simp] theorem coeffs_red (f : Q k) : coeffs k (red k f)=raw k f := by
  apply (raw_eq_iff k _ _).mpr
  exact Ideal.Quotient.eq.mp (rep_red k _)
theorem coeffs_injective : Function.Injective (coeffs k) := by
  intro p q h
  have e := (raw_eq_iff k _ _).mp h
  have e' := Ideal.Quotient.eq.mpr e
  rw [rep_red,rep_red] at e'
  exact e'
def fill (c : Coeffs k) : Q k := fun m =>
  if ha : m 0<2 then if hb : m 1<3 then c ⟨m 0,ha⟩ ⟨m 1,hb⟩ else 0 else 0
theorem raw_fill (c : Coeffs k) : raw k (fill k c)=c := by
  funext a b
  change (if ha : exp a b 0<2 then if hb : exp a b 1<3 then _ else 0 else 0) = _
  simp [a.isLt,b.isLt]
def ofCoeffs (c : Coeffs k) : R k := red k (fill k c)
@[simp] theorem coeffs_ofCoeffs (c : Coeffs k) : coeffs k (ofCoeffs k c)=c := by
  simp [ofCoeffs,raw_fill]
@[simp] theorem ofCoeffs_coeffs (p : R k) : ofCoeffs k (coeffs k p)=p :=
  coeffs_injective k (by simp)

@[simp] theorem coeffs_zero : coeffs k 0=0 := by
  rw [← map_zero (red k),coeffs_red]
  funext a b; simp [raw]
@[simp] theorem coeffs_add (p q : R k) : coeffs k (p+q)=coeffs k p+coeffs k q := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective q
  change coeffs k (red k f+red k g)=_
  rw [← map_add,coeffs_red,coeffs_red,coeffs_red]
  rfl
@[simp] theorem coeffs_neg (p : R k) : coeffs k (-p)= -coeffs k p := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective p
  change coeffs k (-red k f)=_
  rw [← map_neg,coeffs_red,coeffs_red]
  rfl
@[simp] theorem coeffs_sub (p q : R k) : coeffs k (p-q)=coeffs k p-coeffs k q := by simp [sub_eq_add_neg]

/-- Multiplication by actual coordinate powers is coefficient shifting. -/
theorem coeffs_x_pow (n : ℕ) (p : R k) (a : Ix) (b : Iy) :
    coeffs k ((x k)^n*p) a b =
      if h : n≤(a:ℕ) then coeffs k p ⟨(a:ℕ)-n,by omega⟩ b else 0 := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective p
  change coeffs k ((red k (X k))^n*red k f) a b=_
  rw [← map_pow,← map_mul,coeffs_red,coeffs_red]
  unfold raw; rw [MvPowerSeries.X_pow_eq,MvPowerSeries.coeff_monomial_mul,← exp_x]
  simp only [exp_le]
  simp only [Nat.zero_le,and_true,one_mul]
  split_ifs <;> simp [exp_sub]
theorem coeffs_y_pow (n : ℕ) (p : R k) (a : Ix) (b : Iy) :
    coeffs k ((y k)^n*p) a b =
      if h : n≤(b:ℕ) then coeffs k p a ⟨(b:ℕ)-n,by omega⟩ else 0 := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective p
  change coeffs k ((red k (Y k))^n*red k f) a b=_
  rw [← map_pow,← map_mul,coeffs_red,coeffs_red]
  unfold raw; rw [MvPowerSeries.X_pow_eq,MvPowerSeries.coeff_monomial_mul,← exp_y]
  simp only [exp_le]
  simp only [Nat.zero_le,true_and,one_mul]
  split_ifs <;> simp [exp_sub]

theorem coeffs_x_mul (p : R k) (a : Ix) (b : Iy) :
    coeffs k (x k*p) a b =
      if h : 1≤(a:ℕ) then coeffs k p ⟨(a:ℕ)-1,by omega⟩ b else 0 := by
  simpa only [pow_one] using coeffs_x_pow k 1 p a b
theorem coeffs_y_mul (p : R k) (a : Ix) (b : Iy) :
    coeffs k (y k*p) a b =
      if h : 1≤(b:ℕ) then coeffs k p a ⟨(b:ℕ)-1,by omega⟩ else 0 := by
  simpa only [pow_one] using coeffs_y_pow k 1 p a b

def hx (p : R k) : R k := ofCoeffs k (fun a b => if a=0 then coeffs k p 1 b else 0)
def px (p : R k) : R k := ofCoeffs k (fun a b => if a=0 then coeffs k p 0 b else 0)

theorem hx_x_contract (p : R k) : x k*hx k p + hx k (x k*p)=p := by
  apply coeffs_injective k
  funext a b
  fin_cases a <;> simp [hx,coeffs_x_mul]
theorem x_hx_proj (p : R k) : x k*hx k p + px k p=p := by
  apply coeffs_injective k
  funext a b
  fin_cases a <;> simp [hx,px,coeffs_x_mul]
theorem px_x (p : R k) : px k (x k*p)=0 := by
  apply coeffs_injective k
  funext a b
  fin_cases a <;> simp [px,coeffs_x_mul]
theorem hx_add (p q : R k) : hx k (p+q)=hx k p+hx k q := by
  apply coeffs_injective k
  funext a b
  fin_cases a <;> simp [hx]
theorem hx_neg (p : R k) : hx k (-p)= -hx k p := by
  apply coeffs_injective k
  funext a b
  fin_cases a <;> simp [hx]
theorem px_add (p q : R k) : px k (p+q)=px k p+px k q := by
  apply coeffs_injective k
  funext a b
  fin_cases a <;> simp [px]
theorem px_zero : px k 0=0 := by
  apply coeffs_injective k
  funext a b
  fin_cases a <;> simp [px]
theorem hx_comm (n : ℕ) (p : R k) : hx k ((y k)^n*p)=(y k)^n*hx k p := by
  apply coeffs_injective k
  funext a b
  fin_cases a <;> simp [hx,coeffs_y_pow]
theorem px_comm (n : ℕ) (p : R k) : px k ((y k)^n*p)=(y k)^n*px k p := by
  apply coeffs_injective k
  funext a b
  fin_cases a <;> simp [px,coeffs_y_pow]

def vPow (n : ℕ) : ℕ := if n%2=0 then 2 else 1
def V (n : ℕ) : R k := (y k)^(vPow n)
theorem vPow_add (n : ℕ) : vPow (n+1)+vPow n=3 := by
  by_cases h : n%2=0
  · have h' : (n+1)%2≠0 := by omega
    simp [vPow,h,h']
  · have h' : (n+1)%2=0 := by omega
    simp [vPow,h,h']
theorem V_mul (n : ℕ) : V k (n+1)*V k n=0 := by
  unfold V
  rw [← pow_add, vPow_add,y_cube]

/-- A preimage of a vertical cycle in the x-independent column. -/
theorem vertical_exact (n : ℕ) (p : R k) (h : V k n*p=0) :
    ∃ q, V k (n+1)*q=p := by
  by_cases hn : n%2=0
  · have hn' : (n+1)%2≠0 := by omega
    simp [V,vPow,hn,hn'] at h ⊢
    have h0 (a : Ix) : coeffs k p a 0=0 := by
      have hh := congrFun (congrFun (congrArg (coeffs k) h) a) (2 : Iy)
      simpa [coeffs_y_pow] using hh
    refine ⟨ofCoeffs k (fun a b => if h : (b:ℕ)<2 then coeffs k p a ⟨(b:ℕ)+1,by omega⟩ else 0),?_⟩
    apply coeffs_injective k; funext a b
    fin_cases b <;> simp [coeffs_y_mul,h0]
  · have hn' : (n+1)%2=0 := by omega
    simp [V,vPow,hn,hn'] at h ⊢
    have h0 (a : Ix) : coeffs k p a 0=0 := by
      have hh := congrFun (congrFun (congrArg (coeffs k) h) a) (1 : Iy)
      simpa [coeffs_y_mul] using hh
    have h1 (a : Ix) : coeffs k p a 1=0 := by
      have hh := congrFun (congrFun (congrArg (coeffs k) h) a) (2 : Iy)
      simpa [coeffs_y_mul] using hh
    refine ⟨ofCoeffs k (fun a b => if b=0 then coeffs k p a 2 else 0),?_⟩
    apply coeffs_injective k; funext a b
    fin_cases b <;> simp [coeffs_y_pow,h0,h1]

def sgn (i : ℕ) : R k := if i%2=0 then 1 else -1
@[simp] theorem sgn_zero : sgn k 0=1 := by simp [sgn]
theorem sgn_succ (i : ℕ) : sgn k (i+1) = -sgn k i := by
  by_cases h : i%2=0
  · have h' : (i+1)%2≠0 := by omega
    simp [sgn,h,h']
  · have h' : (i+1)%2=0 := by omega
    simp [sgn,h,h']

theorem hx_signed (i n : ℕ) (p : R k) :
    hx k (sgn k i*(V k n*p))=sgn k i*(V k n*hx k p) := by
  by_cases h : i%2=0
  · simp [sgn,h,V,hx_comm]
  · rw [sgn,if_neg h]
    have e (z : R k) : (-1 : R k)*z = -z := by ring
    rw [e,e,hx_neg,V,hx_comm]

abbrev Free (n : ℕ) := Fin (n+1) → R k
/-- Tensor-product ordering: index i means horizontal x-branch degree i. -/
def D (n : ℕ) : Free k (n+1) →ₗ[R k] Free k n where
  toFun p i := x k*p i.succ+sgn k i*(V k (n+1-(i:ℕ))*p i.castSucc)
  map_add' p q := by funext i; simp [mul_add]; ring
  map_smul' a p := by funext i; simp; ring

theorem D_apply (n : ℕ) (p : Free k (n+1)) (i : Fin (n+1)) :
    D k n p i=x k*p i.succ+sgn k i*(V k (n+1-(i:ℕ))*p i.castSucc) := rfl

theorem D_sq (n : ℕ) (p : Free k (n+2)) : D k n (D k (n+1) p)=0 := by
  funext i
  simp only [D_apply,Fin.val_succ,Fin.val_castSucc,Pi.zero_apply]
  have h1 : n+1+1-((i:ℕ)+1) = n+1-(i:ℕ) := by omega
  have h2 : n+1+1-(i:ℕ) = (n+1-(i:ℕ))+1 := by have := i.isLt; omega
  rw [h1,h2,sgn_succ]
  have e : i.succ.castSucc=i.castSucc.succ := by rfl
  rw [e]
  have xx := x_sq k
  have yy := V_mul k (n+1-(i:ℕ))
  calc
    _ = (x k)^2 * p i.succ.succ + (sgn k i)^2 * (V k (n+1-(i:ℕ))*V k ((n+1-(i:ℕ))+1))*p i.castSucc.castSucc := by ring
    _ = 0 := by rw [mul_comm (V k (n+1-(i:ℕ))) _, yy,xx]; ring

/-- Every positive degree cycle has an explicit preimage. First contract the x-columns;
then solve the remaining y-column using its exact alternating power maps. -/
theorem D_exact (n : ℕ) (p : Free k (n+1)) (h : D k n p=0) :
    ∃ q : Free k (n+2), D k (n+1) q=p := by
  have h0 : x k*p 1+ V k (n+1)*p 0=0 := by
    have hh := congrFun h 0
    simpa [D_apply] using hh
  have hp : V k (n+1)*px k (p 0)=0 := by
    have hh := congrArg (px k) h0
    rw [px_add,px_x,px_zero,zero_add,V,px_comm] at hh
    exact hh
  obtain ⟨a,ha⟩ := vertical_exact k (n+1) _ hp
  let q : Free k (n+2) := Fin.cons a (fun i => hx k (p i))
  refine ⟨q,?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [D_apply,q,ha, x_hx_proj]
  · have hh := congrFun h j
    simp only [D_apply,Pi.zero_apply] at hh
    have hhh := congrArg (hx k) hh
    have hzero : hx k 0=0 := by
      apply coeffs_injective k
      funext a b
      fin_cases a <;> simp [hx]
    rw [hx_add,hx_signed,hzero] at hhh
    simp only [D_apply,q,Fin.cons_succ]
    have e : j.succ.castSucc=j.castSucc.succ := rfl
    rw [e,Fin.cons_succ,Fin.val_succ,sgn_succ]
    have h1 : n+1+1-((j:ℕ)+1)=n+1-(j:ℕ) := by omega
    rw [h1]
    have hc := hx_x_contract k (p j.succ)
    calc
      _ = x k*hx k (p j.succ)+hx k (x k*p j.succ) := by linear_combination -hhh
      _ = _ := hc

/-- The actual residue homomorphism at the origin. -/
def res : R k →+* k := Ideal.Quotient.lift (I k) MvPowerSeries.constantCoeff (by
  intro f hf
  have h := (mem_ideal_iff k f).mp hf 0 0 (by decide) (by decide)
  simpa [exp,MvPowerSeries.coeff_zero_eq_constantCoeff] using h)

@[simp] theorem res_red (f : Q k) : res k (red k f)=MvPowerSeries.constantCoeff f := rfl
theorem res_coeff (p : R k) : res k p=coeffs k p 0 0 := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective p
  change res k (red k f)=coeffs k (red k f) 0 0
  rw [res_red,coeffs_red]
  simp [raw,exp,MvPowerSeries.coeff_zero_eq_constantCoeff]
@[simp] theorem res_x : res k (x k)=0 := by simp [res_red]
@[simp] theorem res_y : res k (y k)=0 := by simp [res_red]
@[simp] theorem res_V (n : ℕ) : res k (V k n)=0 := by
  by_cases h : n%2=0 <;> simp [V,vPow,h]

theorem res_scalar (c : k) : res k (algebraMap k (R k) c)=c := by
  change res k (red k (algebraMap k (Q k) c))=c
  rw [res_red,← MvPowerSeries.c_eq_algebraMap]
  simp

theorem origin_ker (p : R k) (h : res k p=0) :
    ∃ a b : R k, p=x k*a+y k*b := by
  let b := ofCoeffs k (fun i j =>
    if h : (j:ℕ)<2 then coeffs k (px k p) i ⟨(j:ℕ)+1,by omega⟩ else 0)
  have h0 (i : Ix) : coeffs k (px k p) i 0=0 := by
    rw [res_coeff] at h
    fin_cases i <;> simp [px,h]
  have hb : y k*b=px k p := by
    apply coeffs_injective k; funext i j
    fin_cases j <;> simp [b,coeffs_y_mul,h0]
  exact ⟨hx k p,b,by rw [hb,x_hx_proj]⟩

/-- The actual origin ideal is maximal and consists precisely of the coordinate ideal. -/
def originIdeal : Ideal (R k) := RingHom.ker (res k)
theorem originIdeal_span : originIdeal k=Ideal.span ({x k,y k} : Set (R k)) := by
  ext p
  change res k p=0 ↔ _
  rw [Ideal.mem_span_pair]
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := origin_ker k p h
    exact ⟨a,b,by rw [e]; ring⟩
  · rintro ⟨a,b,rfl⟩
    simp
theorem originIdeal_maximal : (originIdeal k).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (res k) (fun c => ⟨algebraMap k (R k) c,res_scalar k c⟩)
theorem originIdeal_unique (m : Ideal (R k)) (h : m.IsMaximal) : m=originIdeal k := by
  symm; apply (originIdeal_maximal k).eq_of_le h.ne_top
  rw [originIdeal_span,Ideal.span_le]
  have hx : x k∈m := h.isPrime.mem_of_pow_mem 2 (by rw [x_sq]; exact m.zero_mem)
  have hy : y k∈m := h.isPrime.mem_of_pow_mem 3 (by rw [y_cube]; exact m.zero_mem)
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl <;> assumption

local instance residueAction : Module (R k) k := Module.compHom k (res k)
local instance residueTower : IsScalarTower k (R k) k :=
  IsScalarTower.of_algebraMap_smul (show ∀ (r : k) (c : k), algebraMap k (R k) r • c = r • c from by
    intro r c
    change res k (algebraMap k (R k) r)*c=r*c
    rw [res_scalar])
abbrev residueObj := ModuleCat.of (R k) k
abbrev freeObj (n : ℕ) := ModuleCat.of (R k) (Free k n)

def reduction : Free k 0 →ₗ[R k] k where
  toFun f := res k (f 0)
  map_add' f g := map_add (res k) (f 0) (g 0)
  map_smul' r f := map_mul (res k) r (f 0)

theorem reduction_surj : Function.Surjective (reduction k) :=
  fun c => ⟨fun _ => algebraMap k (R k) c,res_scalar k c⟩

theorem D_res_zero (n : ℕ) (f : Free k (n+1)) (i : Fin (n+1)) :
    res k (D k n f i)=0 := by simp [D_apply]

theorem augmentation_exact : Function.Exact (D k 0) (reduction k) := by
  intro f
  change res k (f 0)=0 ↔ ∃ g, D k 0 g=f
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := origin_ker k (f 0) h
    refine ⟨Fin.cons b (fun _ => a),?_⟩
    funext i; fin_cases i
    simpa [D_apply,V,vPow] using e.symm
  · rintro ⟨g,rfl⟩
    exact D_res_zero k 0 g 0

theorem free_exact (n : ℕ) : Function.Exact (D k (n+1)) (D k n) := by
  intro f
  constructor
  · exact D_exact k n f
  · rintro ⟨g,rfl⟩; exact D_sq k n g

def dhom (n : ℕ) : freeObj k (n+1) ⟶ freeObj k n := ModuleCat.ofHom (D k n)
def augmentation : freeObj k 0 ⟶ residueObj k := ModuleCat.ofHom (reduction k)

theorem augmentation_zero : dhom k 0 ≫ augmentation k=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact (augmentation_exact k _).2 ⟨f,rfl⟩

def complex : ChainComplex (ModuleCat (R k)) ℕ :=
  ChainComplex.of (freeObj k) (dhom k) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact D_sq k n)

theorem complex_d (n : ℕ) : (complex k).d (n+1) n=dhom k n :=
  ChainComplex.of_d _ _ _ n

theorem free_projective (n : ℕ) : Projective (freeObj k n) :=
  ModuleCat.projective_of_free (Pi.basisFun (R k) (Fin (n+1)))

/-- Actual minimally augmented resolution over the actual power-series quotient. -/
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

/-- Evaluation on a true rank-(n+1) divided-power basis. -/
def basis (n : ℕ) := Pi.basisFun (R k) (Fin (n+1))

theorem hom_kills_origin (n : ℕ) (f : freeObj k n ⟶ residueObj k)
    (v : Free k n) (hv : ∀ i, res k (v i)=0) : f.hom v=0 := by
  classical
  let B := basis k n
  have he : (∑ i, v i • B i)=v := by
    have h := B.sum_repr v
    simpa [B,basis,Pi.basisFun_repr] using h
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
  change f.hom (D k n v)=0
  exact hom_kills_origin k n f _ (D_res_zero k n v)

def homEval (n : ℕ) : (freeObj k n ⟶ residueObj k) ≃ₗ[R k] (Fin (n+1) → k) :=
  ModuleCat.homLinearEquiv.trans ((basis k n).constr (R k)).symm

abbrev extObj (n : ℕ) :=
  (((Ext (R k) (ModuleCat (R k)) n).obj (Opposite.op (residueObj k))).obj (residueObj k))

/-- Actual derived Ext, in all degrees, by the genuine minimal free resolution. -/
def extEquiv (n : ℕ) : extObj k n ≃ₗ[R k] (Fin (n+1) → k) := by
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
def dimK (X : ModuleCat (R k)) : ℕ := Module.finrank k ((scalarFunctor k).obj X)
def residueTupleRestriction (n : ℕ) :
    (scalarFunctor k).obj (ModuleCat.of (R k) (Fin (n+1) → k)) ≃ₗ[k] (Fin (n+1) → k) :=
  { Equiv.refl _ with
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro a f
      funext i
      change res k (algebraMap k (R k) a)*f i=a*f i
      rw [res_scalar] }

theorem actual_betti (n : ℕ) : dimK k (extObj k n)=n+1 := by
  unfold dimK
  let e := ((scalarFunctor k).mapIso (extEquiv k n).toModuleIso).toLinearEquiv
  rw [e.finrank_eq,(residueTupleRestriction k n).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem degree3_betti : dimK k (extObj k 3)=4 := actual_betti k 3

abbrev F := tensorRight (residueObj k)

def tensorEquiv (n : ℕ) : ((F k).obj (freeObj k n)) ≃ₗ[R k] (Fin (n+1) → k) :=
  (TensorProduct.comm (R k) (Free k n) k).trans
    (TensorProduct.piScalarRight (R k) (R k) k (Fin (n+1)))

theorem tensorEquiv_apply (n : ℕ) (p : Free k n) (a : k) :
    tensorEquiv k n (p ⊗ₜ[R k] a)=fun i => res k (p i)*a := by
  simp [tensorEquiv]
  rfl

theorem tensor_diff_zero (n : ℕ) : (F k).map (dhom k n)=0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro p a
  change TensorProduct.map (D k n) (LinearMap.id : k →ₗ[R k] k) (p ⊗ₜ a)=0
  rw [TensorProduct.map_tmul,LinearMap.id_apply]
  apply (tensorEquiv k n).injective
  rw [tensorEquiv_apply]
  have hz : tensorEquiv k n 0=0 := (tensorEquiv k n).map_zero
  refine Eq.trans ?_ hz.symm
  funext i
  change res k (D k n p i)*a=0
  rw [D_res_zero,zero_mul]

abbrev torObj (n : ℕ) := (((Tor' (ModuleCat (R k)) n).obj (residueObj k)).obj (residueObj k))
abbrev tensorComplex := ((F k).mapHomologicalComplex (ComplexShape.down ℕ)).obj (resolution k).complex
theorem tensorComplex_d_zero (n : ℕ) : (tensorComplex k).d (n+1) n=0 := by
  change (F k).map ((resolution k).complex.d (n+1) n)=0
  rw [show (resolution k).complex.d (n+1) n=dhom k n from complex_d k n]
  exact tensor_diff_zero k n

/-- The actual Tor Betti numbers: the tensor complex is the actual finite free
basis after reducing each rank-(n+1) term at the actual maximal ideal. -/
def torEquiv (n : ℕ) : torObj k n ≃ₗ[R k] (Fin (n+1) → k) := by
  let C := tensorComplex k
  let e₁ : C.homology n ≅ C.opcycles n := by
    cases n with
    | zero => exact ChainComplex.isoHomologyι₀ C
    | succ n => exact C.isoHomologyι (n+1) n (by simp) (tensorComplex_d_zero k n)
  let e₂ : C.X n ≅ C.opcycles n :=
    C.pOpcyclesIso (n+1) n (by simp) (tensorComplex_d_zero k n)
  exact ((resolution k).isoLeftDerivedObj (F k) n ≪≫ e₁ ≪≫ e₂.symm).toLinearEquiv.trans
    (tensorEquiv k n)

theorem actual_tor_betti (n : ℕ) : dimK k (torObj k n)=n+1 := by
  unfold dimK
  let e := ((scalarFunctor k).mapIso (torEquiv k n).toModuleIso).toLinearEquiv
  rw [e.finrank_eq,(residueTupleRestriction k n).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem actual_tor_degree_three : dimK k (torObj k 3)=4 := actual_tor_betti k 3

/-- Degree-three ordered source basis: ξₓγₓ, ξᵧγₓ, ξₓγᵧ, ξᵧγᵧ;
degree two is γᵧ, ξₓξᵧ, γₓ in horizontal-degree order. -/
theorem D3_x_gammaX :
    D k 2 (basis k 3 (3 : Fin 4)) = ![0,0,x k] := by
  funext i; fin_cases i <;> norm_num [D_apply,basis,Pi.basisFun_apply,Pi.single_apply,sgn,V,vPow,Fin.ext_iff]
theorem D3_y_gammaX :
    D k 2 (basis k 3 (2 : Fin 4)) = ![0,x k,y k] := by
  funext i; fin_cases i <;> norm_num [D_apply,basis,Pi.basisFun_apply,Pi.single_apply,sgn,V,vPow,Fin.ext_iff]
theorem D3_x_gammaY :
    D k 2 (basis k 3 (1 : Fin 4)) = ![x k,-(y k)^2,0] := by
  funext i; fin_cases i <;> norm_num [D_apply,basis,Pi.basisFun_apply,Pi.single_apply,sgn,V,vPow,Fin.ext_iff]; ring
theorem D3_y_gammaY :
    D k 2 (basis k 3 (0 : Fin 4)) = ![y k,0,0] := by
  funext i; fin_cases i <;> norm_num [D_apply,basis,Pi.basisFun_apply,Pi.single_apply,sgn,V,vPow,Fin.ext_iff]

/-- Direct formula in the same actual divided-power basis, degree two to one. -/
theorem D2_formula (p : Free k 2) :
    D k 1 p = ![x k*p 1+(y k)^2*p 0,x k*p 2-y k*p 1] := by
  funext i; fin_cases i <;> norm_num [D_apply,sgn,V,vPow]; ring

/-- Recompute each degree-three column independently with D2_formula. -/
theorem D2_x_gammaX : D k 1 ![0,0,x k]=0 := by
  rw [D2_formula]
  funext i; fin_cases i <;> simp
  have h := x_sq k
  linear_combination h
theorem D2_y_gammaX : D k 1 ![0,x k,y k]=0 := by
  rw [D2_formula]
  funext i; fin_cases i <;> simp
  · have h := x_sq k
    linear_combination h
  · ring
theorem D2_x_gammaY : D k 1 ![x k,-(y k)^2,0]=0 := by
  rw [D2_formula]
  funext i; fin_cases i <;> simp
  · ring
  · have h := y_cube k
    linear_combination -h
theorem D2_y_gammaY : D k 1 ![y k,0,0]=0 := by
  rw [D2_formula]
  funext i; fin_cases i <;> simp
  have h := y_cube k
  linear_combination h

end
end MathLibrary.HomologicalAlgebra.RectangularTateResolution
