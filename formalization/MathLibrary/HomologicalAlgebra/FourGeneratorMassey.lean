import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-! # A closed fourth generator and the full Massey coset -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Module ExteriorAlgebra
open scoped ExteriorAlgebra
namespace MathLibrary.HomologicalAlgebra.FourGeneratorMassey

noncomputable section
abbrev V := Fin 4 → ℚ
abbrev A := ExteriorAlgebra ℚ V
abbrev Grade (n : ℕ) := ⋀[ℚ]^n V
abbrev B0 := Pi.basisFun ℚ (Fin 4)
abbrev B := B0.ExteriorAlgebra
abbrev gen (i : Fin 4) := ExteriorAlgebra.ι ℚ (B0 i)
abbrev a := gen 0
abbrev b := gen 1
abbrev t := gen 2
abbrev e := gen 3
abbrev ab := a*b
abbrev atv := a*t
abbrev ae := a*e
abbrev Q : QuadraticForm ℚ V := 0

/-- Contract against the coordinate dual to t in the real exterior algebra. -/
def cT : A →ₗ[ℚ] A :=
  CliffordAlgebra.contractLeft (Q:=Q) (LinearMap.proj (2:Fin 4))

abbrev parity : A →ₐ[ℚ] A := CliffordAlgebra.involute (Q:=Q)

theorem contract_ι (v : V) : cT (ExteriorAlgebra.ι ℚ v) = algebraMap ℚ A (v 2) :=
  CliffordAlgebra.contractLeft_ι Q _ v

theorem contract_ι_mul (v : V) (x : A) :
    cT (ExteriorAlgebra.ι ℚ v * x) =
      (v 2) • x - ExteriorAlgebra.ι ℚ v * cT x :=
  CliffordAlgebra.contractLeft_ι_mul _ v x

theorem contraction_product (x y : A) :
    cT (x*y) = cT x*y+parity x*cT y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    change cT (algebraMap ℚ A r * y) = cT (algebraMap ℚ A r)*y + parity (algebraMap ℚ A r)*cT y
    unfold cT
    rw [CliffordAlgebra.contractLeft_algebraMap_mul (Q:=Q),
      CliffordAlgebra.contractLeft_algebraMap,AlgHom.commutes,zero_mul,zero_add]
  | add x z hx hz =>
    simp only [add_mul,map_add,hx,hz]
    abel
  | ι_mul x v hx =>
    change cT ((ExteriorAlgebra.ι ℚ v*x)*y) =
      cT (ExteriorAlgebra.ι ℚ v*x)*y + parity (ExteriorAlgebra.ι ℚ v*x)*cT y
    rw [mul_assoc,contract_ι_mul,hx,contract_ι_mul,map_mul,CliffordAlgebra.involute_ι]
    simp only [mul_add,smul_mul_assoc,neg_mul,mul_assoc,sub_eq_add_neg,neg_add,add_mul]
    abel

theorem gen_swap (x y : V) :
    ExteriorAlgebra.ι ℚ x * ExteriorAlgebra.ι ℚ y =
      -(ExteriorAlgebra.ι ℚ y * ExteriorAlgebra.ι ℚ x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

theorem ab_central (x : A) : ab*x=x*ab := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r ab).symm
  | ι v =>
    change (a*b)*(ExteriorAlgebra.ι ℚ v) = ExteriorAlgebra.ι ℚ v*(a*b)
    rw [mul_assoc,show b*ExteriorAlgebra.ι ℚ v = -(ExteriorAlgebra.ι ℚ v*b) from gen_swap (B0 1) v,
      mul_neg,← mul_assoc,show a*ExteriorAlgebra.ι ℚ v = -(ExteriorAlgebra.ι ℚ v*a) from gen_swap (B0 0) v,
      neg_mul,neg_neg,mul_assoc]
  | mul x y hx hy =>
    rw [← mul_assoc,hx,mul_assoc,hy,← mul_assoc]
  | add x y hx hy => rw [mul_add,add_mul,hx,hy]

/-- The differential dt=ab is the product of left multiplication by
the central even element ab with contraction by the t-coordinate. -/
def d : A →ₗ[ℚ] A :=
  (LinearMap.mul ℚ A ab).comp cT

theorem d_apply (x : A) : d x=ab*cT x := rfl

theorem product_rule (x y : A) : d (x*y)=d x*y+parity x*d y := by
  simp only [d_apply,contraction_product,mul_add,← mul_assoc]
  rw [ab_central (parity x),mul_assoc (parity x) a b]

theorem d_gen (i : Fin 4) : d (gen i) = if i=2 then ab else 0 := by
  change ab*cT (ExteriorAlgebra.ι ℚ (B0 i)) = _
  rw [contract_ι,Pi.basisFun_apply]
  by_cases h:i=2
  · subst i; simp
  · simp [h,Ne.symm h]

theorem d_a : d a=0 := by rw [d_gen]; simp (config := {decide := true})
theorem d_b : d b=0 := by rw [d_gen]; simp (config := {decide := true})
theorem d_t : d t=ab := by rw [d_gen]; simp
theorem d_e : d e=0 := by rw [d_gen]; simp (config := {decide := true})

theorem d_one : d (1:A)=0 := by
  rw [d_apply]
  unfold cT
  rw [CliffordAlgebra.contractLeft_one,mul_zero]

theorem contract_ab_zero : cT ab=0 := by
  change cT (ExteriorAlgebra.ι ℚ (B0 0)*b) = 0
  rw [contract_ι_mul]
  change B0 0 2 • b - a*cT (ExteriorAlgebra.ι ℚ (B0 1))=0
  rw [contract_ι]
  simp [Pi.basisFun_apply]

theorem d_square (x : A) : d (d x)=0 := by
  rw [d_apply,d_apply,contraction_product,contract_ab_zero,
    show cT (cT x)=0 from CliffordAlgebra.contractLeft_contractLeft _ x,
    mul_zero,zero_mul,add_zero,mul_zero]

/-- The actual exterior basis and its correspondence with products. -/
theorem basis_mul_embedding {n : ℕ} (f : Fin n ↪o Fin 4) :
    B (Set.powersetCard.ofFinEmbEquiv f).val =
      ExteriorAlgebra.ιMulti ℚ n (B0 ∘ f) := by
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  simp only [ExteriorAlgebra.ιMulti_family,Equiv.symm_apply_apply]

def singEmb (i : Fin 4) : Fin 1 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i) (by
    intro x y h
    have := x.isLt
    have := y.isLt
    exact False.elim (by omega))

theorem basis_single (i : Fin 4) :
    B {i} = ExteriorAlgebra.ι ℚ (B0 i) := by
  have hs : (Set.powersetCard.ofFinEmbEquiv (singEmb i)).val = {i} := by
    ext j
    change j ∈ Set.powersetCard.ofFinEmbEquiv (singEmb i) ↔ _
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    simp [singEmb,eq_comm]
  rw [← hs,basis_mul_embedding]
  rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one]
  rfl

def pairEmb (i j : Fin 4) (h : i<j) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono ![i,j] (by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all)

theorem basis_pair (i j : Fin 4) (h : i<j) :
    B {i,j} = ExteriorAlgebra.ι ℚ (B0 i) * ExteriorAlgebra.ι ℚ (B0 j) := by
  have hs : (Set.powersetCard.ofFinEmbEquiv (pairEmb i j h)).val = {i,j} := by
    ext x
    change x ∈ Set.powersetCard.ofFinEmbEquiv (pairEmb i j h) ↔ _
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    constructor
    · rintro ⟨u,rfl⟩
      fin_cases u <;> simp [pairEmb]
    · intro hh
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [← hs,basis_mul_embedding]
  rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply,mul_one]
  rfl

theorem basis_grade (s : Finset (Fin 4)) : B s ∈ Grade s.card := by
  rw [← Set.powersetCard.val_ofCard (s_card := (rfl : s.card=s.card)),
    ExteriorAlgebra.basis_eq_coe_basis]
  exact Subtype.property _

theorem basis_ab : B {0,1} = ab := basis_pair 0 1 (by decide)
theorem basis_at : B {0,2} = atv := basis_pair 0 2 (by decide)
theorem basis_ae : B {0,3} = ae := basis_pair 0 3 (by decide)


theorem ab_ne_zero : ab≠0 := by rw [← basis_ab]; exact B.ne_zero _

theorem gen_grade (i : Fin 4) : gen i ∈ Grade 1 := by
  change ExteriorAlgebra.ι ℚ (B0 i) ∈ Grade 1
  rw [← basis_single]
  exact basis_grade {i}

theorem ab_grade : ab ∈ Grade 2 := by rw [← basis_ab]; exact basis_grade {0,1}
theorem at_grade : atv ∈ Grade 2 := by rw [← basis_at]; exact basis_grade {0,2}
theorem ae_grade : ae ∈ Grade 2 := by rw [← basis_ae]; exact basis_grade {0,3}

theorem grade_span (n : ℕ) :
    Grade n = Submodule.span ℚ (Set.range (fun s : Set.powersetCard (Fin 4) n => B s.val)) := by
  simp only [ExteriorAlgebra.basis_apply_powersetCard]
  exact (exteriorPower.ιMulti_family_span_fixedDegree_of_span ℚ B0.span_eq).symm

theorem ι_grade (v : V) : ExteriorAlgebra.ι ℚ v ∈ Grade 1 := by
  change ExteriorAlgebra.ι ℚ v ∈ (LinearMap.range (ExteriorAlgebra.ι ℚ : V →ₗ[ℚ] A))^1
  rw [pow_one]
  exact LinearMap.mem_range_self _ _

theorem ιMulti_grade (n : ℕ) (f : Fin n → V) : ExteriorAlgebra.ιMulti ℚ n f ∈ Grade n := by
  rw [← exteriorPower.ιMulti_apply_coe]
  exact Subtype.property _

theorem parity_ιMulti (n : ℕ) (f : Fin n → V) :
    parity (ExteriorAlgebra.ιMulti ℚ n f) =
      ((-1:ℚ)^n) • ExteriorAlgebra.ιMulti ℚ n f := by
  induction n with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply,map_one,pow_zero,one_smul]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,map_mul,CliffordAlgebra.involute_ι,ih,
      neg_mul,mul_smul_comm,← neg_smul,pow_succ,mul_neg,mul_one]

theorem d_ι (v : V) : d (ExteriorAlgebra.ι ℚ v) = (v 2) • ab := by
  rw [d_apply,contract_ι,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]

theorem d_ιMulti_grade (n : ℕ) (f : Fin n → V) :
    d (ExteriorAlgebra.ιMulti ℚ n f) ∈ Grade (n+1) := by
  induction n with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply,d_one]
    exact Submodule.zero_mem _
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,product_rule,d_ι,CliffordAlgebra.involute_ι]
    apply Submodule.add_mem
    · have ha := SetLike.mul_mem_graded
          (Submodule.smul_mem _ (f 0 2) ab_grade) (ιMulti_grade n (Matrix.vecTail f))
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ha
    · have ha := SetLike.mul_mem_graded
          (Submodule.neg_mem _ (ι_grade (f 0))) (ih (Matrix.vecTail f))
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ha

theorem d_homogeneous (n : ℕ) {x : A} (hx : x ∈ Grade n) : d x ∈ Grade (n+1) := by
  rw [grade_span] at hx
  refine Submodule.span_induction (p:=fun x _ => d x ∈ Grade (n+1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s,rfl⟩
    change d (B s.val) ∈ Grade (n+1)
    rw [ExteriorAlgebra.basis_apply_powersetCard]
    exact d_ιMulti_grade n _
  · change d (0:A) ∈ Grade (n+1)
    rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy h1 h2
    rw [map_add]; exact Submodule.add_mem _ h1 h2
  · intro c x hx h
    rw [map_smul]; exact Submodule.smul_mem _ c h

theorem parity_homogeneous (n : ℕ) {x : A} (hx : x ∈ Grade n) :
    parity x = ((-1:ℚ)^n) • x := by
  rw [grade_span] at hx
  refine Submodule.span_induction (p:=fun x _ => parity x=((-1:ℚ)^n) • x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s,rfl⟩
    change parity (B s.val) = ((-1:ℚ)^n) • B s.val
    rw [ExteriorAlgebra.basis_apply_powersetCard]
    exact parity_ιMulti n _
  · simp
  · intro x y hx hy h1 h2
    simp [h1,h2,smul_add]
  · intro c x hx h
    simp [h,smul_comm c ((-1:ℚ)^n)]

theorem graded_leibniz (n : ℕ) {x y : A} (hx : x ∈ Grade n) :
    d (x*y) = d x*y + ((-1:ℚ)^n) • (x*d y) := by
  rw [product_rule,parity_homogeneous n hx,smul_mul_assoc]

theorem degree1_ι {x : A} (hx : x∈Grade 1) :
    ∃ v : V, ExteriorAlgebra.ι ℚ v=x := by
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι ℚ : V →ₗ[ℚ] A))^1 at hx
  rwa [pow_one] at hx

theorem generator_expansion (v : V) :
    ExteriorAlgebra.ι ℚ v = v 0•a+v 1•b+v 2•t+v 3•e := by
  have hv : v=v 0•B0 0+v 1•B0 1+v 2•B0 2+v 3•B0 3 := by
    funext i
    fin_cases i <;> simp [Pi.basisFun_apply]
  conv_lhs => rw [hv]
  simp only [map_add,map_smul]

theorem degree1_cycle_expansion {x : A} (hx : x∈Grade 1) (h : d x=0) :
    ∃ α β δ : ℚ, x=α•a+β•b+δ•e := by
  obtain ⟨v,rfl⟩ := degree1_ι hx
  rw [d_ι] at h
  have hv : v 2=0 := (smul_eq_zero.mp h).resolve_right ab_ne_zero
  exact ⟨v 0,v 1,v 3,by rw [generator_expansion,hv,zero_smul,add_zero]⟩

theorem d_ab : d ab=0 := by
  change d (a*b)=0
  rw [product_rule,d_a,d_b,zero_mul,mul_zero,add_zero]

theorem a_sq : a*a=0 := ExteriorAlgebra.ι_sq_zero _
theorem ba : b*a= -ab := gen_swap (B0 1) (B0 0)
theorem ta : t*a= -atv := gen_swap (B0 2) (B0 0)
theorem ea : e*a= -ae := gen_swap (B0 3) (B0 0)

theorem parity_a : parity a= -a := CliffordAlgebra.involute_ι _

theorem d_at : d atv=0 := by
  change d (a*t)=0
  rw [product_rule,d_a,d_t,parity_a,zero_mul,zero_add,neg_mul,← mul_assoc,a_sq,zero_mul,neg_zero]

theorem d_ae : d ae=0 := by
  change d (a*e)=0
  rw [product_rule,d_a,d_e,zero_mul,mul_zero,add_zero]


theorem basis_empty : B ∅ = 1 := by
  rw [ExteriorAlgebra.basis_apply_ofCard (n:=0) B0 (by simp)]
  exact ExteriorAlgebra.ιMulti_zero_apply _

theorem d_grade_zero {x : A} (hx : x∈Grade 0) : d x=0 := by
  rw [grade_span] at hx
  refine Submodule.span_induction (p:=fun x _ => d x=0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s,rfl⟩
    have h : s.val=∅ := Finset.card_eq_zero.mp s.property
    change d (B s.val)=0
    rw [h,basis_empty,d_one]
  · simp
  · intro x y hx hy h1 h2
    change d (x+y)=0
    rw [map_add,h1,h2,add_zero]
  · intro c x hx h
    change d (c•x)=0
    rw [map_smul,h,smul_zero]

/-- Actual positive-degree cohomology of the four-generator DGA. -/
def Cycles (n : ℕ) : Submodule ℚ A := Grade n ⊓ LinearMap.ker d
def Boundaries (n : ℕ) : Submodule ℚ A := (Grade (n-1)).map d

theorem boundary_is_cycle (n : ℕ) (hn : n>0) : Boundaries n ≤ Cycles n := by
  rintro x ⟨v,hv,rfl⟩
  refine ⟨?_,d_square v⟩
  have hd := d_homogeneous (n-1) hv
  have heq : n-1+1=n := by omega
  rwa [heq] at hd

def BoundaryInCycle (n : ℕ) : Submodule ℚ (Cycles n) :=
  (Boundaries n).comap (Cycles n).subtype
abbrev H (n : ℕ) := Cycles n ⧸ BoundaryInCycle n
def cls {n : ℕ} (x : Cycles n) : H n := Submodule.Quotient.mk x

theorem boundary1_zero : Boundaries 1=⊥ := by
  apply le_antisymm
  · rintro x ⟨v,hv,rfl⟩
    rw [Submodule.mem_bot]
    exact d_grade_zero hv
  · exact bot_le

theorem boundaries2 : Boundaries 2 = ℚ ∙ ab := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hv1 : v∈Grade 1 := hv
    obtain ⟨w,rfl⟩ := degree1_ι hv1
    rw [d_ι]
    exact Submodule.mem_span_singleton.mpr ⟨w 2,rfl⟩
  · intro hx
    obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨q•t,Submodule.smul_mem _ q (gen_grade 2),by simp [d_t]⟩

theorem boundary1_in_cycles_zero : BoundaryInCycle 1=⊥ := by
  rw [BoundaryInCycle,boundary1_zero]
  exact LinearMap.ker_eq_bot.mpr Subtype.val_injective

def ac : Cycles 1 := ⟨a,gen_grade 0,d_a⟩
def bc : Cycles 1 := ⟨b,gen_grade 1,d_b⟩
def ec : Cycles 1 := ⟨e,gen_grade 3,d_e⟩
def abc : Cycles 2 := ⟨ab,ab_grade,d_ab⟩
def atc : Cycles 2 := ⟨atv,at_grade,d_at⟩
def aec : Cycles 2 := ⟨ae,ae_grade,d_ae⟩

/-- The actual quotient classes of at and ae are linearly independent.
This is checked on true exterior-monomial coordinates, not assumed. -/
theorem class_at_ae_independent (r s : ℚ) (h : r•cls atc+s•cls aec=0) :
    r=0 ∧ s=0 := by
  change r•(BoundaryInCycle 2).mkQ atc+s•(BoundaryInCycle 2).mkQ aec=0 at h
  rw [← map_smul,← map_smul,← map_add] at h
  have hx := (Submodule.Quotient.mk_eq_zero _).mp h
  change r•atv+s•ae ∈ Boundaries 2 at hx
  rw [boundaries2] at hx
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [← basis_ab,← basis_at,← basis_ae] at hc
  have h1 := congrArg (B.coord {0,2}) hc
  have h2 := congrArg (B.coord {0,3}) hc
  have habat : ({0,1}:Finset (Fin 4))≠{0,2} := by decide
  have habae : ({0,1}:Finset (Fin 4))≠{0,3} := by decide
  have hatae : ({0,2}:Finset (Fin 4))≠{0,3} := by decide
  simp [B.coord_apply,habat,habae,hatae,Ne.symm hatae] at h1 h2
  exact ⟨h1.symm,h2.symm⟩

/-- Actual degree-one primitives for the triple (a,b,a). -/
structure DefiningSystem where
  u : Grade 1
  v : Grade 1
  du : d u.val=a*b
  dv : d v.val=b*a

def baseSystem : DefiningSystem where
  u := ⟨t,gen_grade 2⟩
  v := ⟨-t,Submodule.neg_mem _ (gen_grade 2)⟩
  du := d_t
  dv := by rw [ba]; simp [d_t]

/-- Literal formula (38.1) with the odd first input, yielding a true
closed two-vector for each of the possible defining systems. -/
def masseyValue (s : DefiningSystem) : Cycles 2 :=
  ⟨s.u.val*a+a*s.v.val,Submodule.add_mem _
    (SetLike.mul_mem_graded s.u.property (gen_grade 0))
    (SetLike.mul_mem_graded (gen_grade 0) s.v.property),by
    change d (s.u.val*a+a*s.v.val)=0
    rw [map_add,graded_leibniz 1 s.u.property,graded_leibniz 1 (gen_grade 0),
      s.du,s.dv,d_a,mul_zero,smul_zero,zero_mul,zero_add,add_zero]
    simp [mul_assoc]⟩

def masseySet : Set (H 2) := Set.range fun s : DefiningSystem => cls (masseyValue s)

theorem base_value : (masseyValue baseSystem).val=(-2:ℚ) • atv := by
  change t*a+a*(-t)=(-2:ℚ) • atv
  rw [ta,mul_neg]
  have h : (-2:ℚ)=(-1)+(-1) := by norm_num
  rw [h,add_smul,neg_smul,one_smul]

theorem base_class : cls (masseyValue baseSystem)=(-2:ℚ) • cls atc := by
  change (BoundaryInCycle 2).mkQ (masseyValue baseSystem)=(-2:ℚ)•(BoundaryInCycle 2).mkQ atc
  rw [← map_smul]
  congr 1
  exact Subtype.ext base_value

/-- The left and right products of arbitrary degree-one cycles with a
have no directions apart from ab (a boundary) and ae. -/
theorem ambiguity_two_coordinates (x y : Cycles 1) :
    ∃ r s : ℚ, x.val*a+a*y.val=r•ab+s•ae := by
  obtain ⟨l,m,n,hx⟩ := degree1_cycle_expansion x.property.1 x.property.2
  obtain ⟨l',m',n',hy⟩ := degree1_cycle_expansion y.property.1 y.property.2
  refine ⟨m'-m,n'-n,?_⟩
  rw [hx,hy]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,a_sq,ba,ea,
    smul_zero,zero_add,smul_neg,sub_eq_add_neg]
  change -(m•ab) + -(n•ae) + (m'•ab+n'•ae) =
    (m' + -m)•ab+(n' + -n)•ae
  rw [add_smul,add_smul,neg_smul,neg_smul]
  abel

theorem class_ab_zero : cls abc=0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change ab ∈ Boundaries 2
  rw [boundaries2]
  exact Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩

/-- Every defining-system value lies in the claimed affine line. -/
theorem every_massey_value (s : DefiningSystem) :
    ∃ c : ℚ, cls (masseyValue s)=(-2:ℚ)•cls atc+c•cls aec := by
  let x : Cycles 1 := ⟨s.u.val-t,Submodule.sub_mem _ s.u.property (gen_grade 2),
    by change d (s.u.val-t)=0; rw [map_sub,s.du,d_t,sub_self]⟩
  let y : Cycles 1 := ⟨s.v.val+t,Submodule.add_mem _ s.v.property (gen_grade 2),
    by change d (s.v.val+t)=0; rw [map_add,s.dv,d_t,ba,neg_add_cancel]⟩
  obtain ⟨q,c,hxy⟩ := ambiguity_two_coordinates x y
  refine ⟨c,?_⟩
  have hd : (masseyValue s).val-(masseyValue baseSystem).val=
      x.val*a+a*y.val := by
    change s.u.val*a+a*s.v.val-(t*a+a*(-t))=(s.u.val-t)*a+a*(s.v.val+t)
    rw [mul_neg,sub_mul,mul_add]
    abel
  have heq : masseyValue s = masseyValue baseSystem+q•abc+c•aec := by
    apply Subtype.ext
    change (masseyValue s).val=(masseyValue baseSystem).val+q•ab+c•ae
    rw [hxy] at hd
    have h := eq_add_of_sub_eq hd
    rw [h]
    abel
  change (BoundaryInCycle 2).mkQ (masseyValue s)=_
  rw [heq,map_add,map_add,map_smul,map_smul]
  change cls (masseyValue baseSystem)+q•cls abc+c•cls aec=_
  rw [base_class,class_ab_zero,smul_zero,add_zero]

/-- Every point of the claimed affine line occurs by taking u=t and
v=-t+c e. No element is only postulated to belong to the set. -/
def realize (c : ℚ) : DefiningSystem where
  u := baseSystem.u
  v := ⟨-t+c•e,Submodule.add_mem _ (Submodule.neg_mem _ (gen_grade 2))
    (Submodule.smul_mem _ c (gen_grade 3))⟩
  du := baseSystem.du
  dv := by change d (-t+c•e)=b*a; rw [map_add,map_neg,map_smul,d_t,d_e,smul_zero,add_zero,ba]

theorem realized_class (c : ℚ) :
    cls (masseyValue (realize c))=(-2:ℚ)•cls atc+c•cls aec := by
  have heq : masseyValue (realize c)=masseyValue baseSystem+c•aec := by
    apply Subtype.ext
    change t*a+a*(-t+c•e)=(t*a+a*(-t))+c•ae
    rw [mul_add,mul_smul_comm,← add_assoc]
  change (BoundaryInCycle 2).mkQ (masseyValue (realize c))=_
  rw [heq,map_add,map_smul]
  change cls (masseyValue baseSystem)+c•cls aec=_
  rw [base_class]

/-- The entire actual coset in H². -/
theorem full_massey_coset :
    masseySet = {z : H 2 | ∃ c : ℚ, z=(-2:ℚ)•cls atc+c•cls aec} := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact every_massey_value s
  · rintro ⟨c,rfl⟩
    exact ⟨realize c,realized_class c⟩

theorem massey_excludes_zero : (0:H 2)∉masseySet := by
  rw [full_massey_coset]
  rintro ⟨c,h⟩
  have hc := class_at_ae_independent (-2) c h.symm
  norm_num at hc


end
end MathLibrary.HomologicalAlgebra.FourGeneratorMassey
