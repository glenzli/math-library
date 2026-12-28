import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-! # The exterior DGA on three rational generators with dt=ab -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Module ExteriorAlgebra
open scoped ExteriorAlgebra
namespace MathLibrary.HomologicalAlgebra.ThreeGeneratorMassey

noncomputable section
abbrev V := Fin 3 → ℚ
abbrev A := ExteriorAlgebra ℚ V
abbrev Grade (n : ℕ) := ⋀[ℚ]^n V
abbrev B0 := Pi.basisFun ℚ (Fin 3)
abbrev B := B0.ExteriorAlgebra
abbrev a := ExteriorAlgebra.ι ℚ (B0 0)
abbrev b := ExteriorAlgebra.ι ℚ (B0 1)
abbrev t := ExteriorAlgebra.ι ℚ (B0 2)
abbrev ab := a*b
abbrev atv := a*t
abbrev bt := b*t
abbrev abt := a*b*t

theorem basis_mul_embedding {n : ℕ} (f : Fin n ↪o Fin 3) :
    B (Set.powersetCard.ofFinEmbEquiv f).val =
      ExteriorAlgebra.ιMulti ℚ n (B0 ∘ f) := by
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  simp only [ExteriorAlgebra.ιMulti_family,Equiv.symm_apply_apply]

def singEmb (i : Fin 3) : Fin 1 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i) (by
    intro x y h
    have := x.isLt
    have := y.isLt
    exact False.elim (by omega))

theorem basis_single (i : Fin 3) :
    B {i} = ExteriorAlgebra.ι ℚ (B0 i) := by
  have hs : (Set.powersetCard.ofFinEmbEquiv (singEmb i)).val = {i} := by
    ext j
    change j ∈ Set.powersetCard.ofFinEmbEquiv (singEmb i) ↔ _
    rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    simp [singEmb,eq_comm]
  rw [← hs,basis_mul_embedding]
  rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one]
  rfl

def pairEmb (i j : Fin 3) (h : i<j) : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![i,j] (by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all)

theorem basis_pair (i j : Fin 3) (h : i<j) :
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

theorem basis_empty : B ∅ = 1 := by
  rw [ExteriorAlgebra.basis_apply_ofCard (n:=0) B0 (by simp)]
  exact ExteriorAlgebra.ιMulti_zero_apply _

theorem basis_full : B (Finset.univ : Finset (Fin 3)) = abt := by
  have hs : (Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 3)).toOrderEmbedding)).val =
      (Finset.univ : Finset (Fin 3)) := by
    ext x
    change x ∈ Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 3)).toOrderEmbedding) ↔ _
    simp
  rw [← hs,basis_mul_embedding]
  rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one,
    ← mul_assoc]
  rfl

theorem basis_grade (s : Finset (Fin 3)) : B s ∈ Grade s.card := by
  rw [← Set.powersetCard.val_ofCard (s_card := (rfl : s.card=s.card)),
    ExteriorAlgebra.basis_eq_coe_basis]
  exact Subtype.property _

theorem basis_ab : B {0,1} = ab := basis_pair 0 1 (by decide)
theorem basis_at : B {0,2} = atv := basis_pair 0 2 (by decide)
theorem basis_bt : B {1,2} = bt := basis_pair 1 2 (by decide)

theorem finset_cases (s : Finset (Fin 3)) :
    s=∅ ∨ s={0} ∨ s={1} ∨ s={2} ∨ s={0,1} ∨ s={0,2} ∨ s={1,2} ∨ s=Finset.univ := by
  by_cases h0 : (0:Fin 3) ∈ s <;> by_cases h1 : (1:Fin 3) ∈ s <;>
    by_cases h2 : (2:Fin 3) ∈ s
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp_all)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all))))))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all)))))))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all))))
  · exact Or.inl (by ext i; fin_cases i <;> simp_all)

def d : A →ₗ[ℚ] A := (B.coord {2}).smulRight ab

theorem d_basis (s : Finset (Fin 3)) :
    d (B s) = if s = {2} then ab else 0 := by
  classical
  by_cases h : s={2}
  · subst s
    simp [d]
  · simp [d, B.coord_apply, B.repr_self, h, Ne.symm h]

theorem d_on_a : d a = 0 := by change d (ExteriorAlgebra.ι ℚ (B0 0)) = 0; rw [← basis_single 0,d_basis]; simp (config := {decide := true})
theorem d_on_b : d b = 0 := by change d (ExteriorAlgebra.ι ℚ (B0 1)) = 0; rw [← basis_single 1,d_basis]; simp (config := {decide := true})
theorem d_on_t : d t = ab := by change d (ExteriorAlgebra.ι ℚ (B0 2)) = ab; rw [← basis_single 2,d_basis]; simp
theorem d_on_ab : d ab = 0 := by rw [← basis_ab,d_basis]; simp (config := {decide := true})

theorem d_square (x : A) : d (d x) = 0 := by
  change d (B.coord {2} x • ab) = 0
  simp [d_on_ab]

theorem basis_product_intersect {s r : Finset (Fin 3)} (h : ¬Disjoint s r) :
    B s * B r = 0 :=
  ExteriorAlgebra.basis_mul_of_not_disjoint B0 (Set.powersetCard.ofCard (rfl : s.card=s.card))
    (Set.powersetCard.ofCard (rfl : r.card=r.card)) h

theorem basis_product_disjoint {s r : Finset (Fin 3)} (h : Disjoint s r) :
    ∃ ε : ℤˣ, B s * B r = ε • B (s ∪ r) := by
  let si : Set.powersetCard (Fin 3) s.card := Set.powersetCard.ofCard rfl
  let ri : Set.powersetCard (Fin 3) r.card := Set.powersetCard.ofCard rfl
  refine ⟨(Set.powersetCard.permOfDisjoint (s:=si) (t:=ri) h).sign,?_⟩
  have hh := ExteriorAlgebra.basis_mul_of_disjoint B0 si ri h
  simpa [si,ri,Set.powersetCard.coe_disjUnion,Finset.disjUnion_eq_union] using hh

theorem differential_nonempty_product {s r : Finset (Fin 3)}
    (hs : s.Nonempty) (hr : r.Nonempty) : d (B s * B r) = 0 := by
  by_cases h : Disjoint s r
  · obtain ⟨ε,hε⟩ := basis_product_disjoint h
    have hn : s ∪ r ≠ {2} := by
      intro heq
      obtain ⟨x,hx⟩ := hs
      obtain ⟨y,hy⟩ := hr
      have hx' : x=2 := Finset.mem_singleton.mp (heq ▸ Finset.mem_union_left _ hx)
      have hy' : y=2 := Finset.mem_singleton.mp (heq ▸ Finset.mem_union_right _ hy)
      exact Finset.disjoint_left.mp h hx (hx'.trans hy'.symm ▸ hy)
    rw [hε]
    -- Integer-unit scaling commutes with any additive linear map.
    change d ((ε:ℤ) • B (s ∪ r)) = 0
    rw [map_zsmul, d_basis, if_neg hn, zsmul_zero]
  · rw [basis_product_intersect h,map_zero]

theorem ab_disjoint_only {s : Finset (Fin 3)} (h : Disjoint ({0,1}:Finset (Fin 3)) s)
    (hs : s.Nonempty) : s={2} := by
  have h0 : (0:Fin 3) ∉ s := fun hm => Finset.disjoint_left.mp h (by simp) hm
  have h1 : (1:Fin 3) ∉ s := fun hm => Finset.disjoint_left.mp h (by simp) hm
  obtain ⟨x,hx⟩ := hs
  have hx2 : x=2 := by fin_cases x <;> simp_all
  have h2 : (2:Fin 3) ∈ s := hx2 ▸ hx
  ext i
  fin_cases i <;> simp_all

theorem ab_left_zero {s : Finset (Fin 3)} (hs : s.Nonempty) (ht : s≠{2}) :
    ab * B s = 0 := by
  rw [← basis_ab]
  exact basis_product_intersect (fun h => ht (ab_disjoint_only h hs))

theorem ab_right_zero {s : Finset (Fin 3)} (hs : s.Nonempty) (ht : s≠{2}) :
    B s * ab = 0 := by
  rw [← basis_ab]
  exact basis_product_intersect (fun h => ht (ab_disjoint_only h.symm hs))

theorem generators_swap (i j : Fin 3) :
    ExteriorAlgebra.ι ℚ (B0 i) * ExteriorAlgebra.ι ℚ (B0 j) =
      -(ExteriorAlgebra.ι ℚ (B0 j) * ExteriorAlgebra.ι ℚ (B0 i)) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (B0 i) (B0 j))

theorem t_ab_commute : t*ab = ab*t := by
  change t*(a*b) = (a*b)*t
  rw [← mul_assoc, show t*a = -(a*t) from generators_swap 2 0, neg_mul,
    mul_assoc a t b, show t*b = -(b*t) from generators_swap 2 1,
    mul_neg, neg_neg, ← mul_assoc]

/-- Parity operator, on the true exterior-monomial basis. -/
def parity : A →ₗ[ℚ] A :=
  B.constr ℚ (fun s => ((-1:ℚ)^s.card) • B s)

theorem parity_basis (s : Finset (Fin 3)) :
    parity (B s) = ((-1:ℚ)^s.card) • B s :=
  B.constr_basis ℚ _ s

theorem basis_leibniz (s r : Finset (Fin 3)) :
    d (B s * B r) = d (B s) * B r + parity (B s) * d (B r) := by
  classical
  by_cases hs : s=∅
  · subst s
    rw [parity_basis,d_basis,basis_empty]
    simp (config := {decide := true})
  by_cases hr : r=∅
  · subst r
    rw [d_basis ∅,basis_empty]
    simp (config := {decide := true})
  have hs' : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
  have hr' : r.Nonempty := Finset.nonempty_iff_ne_empty.mpr hr
  rw [differential_nonempty_product hs' hr',d_basis,d_basis,parity_basis,smul_mul_assoc]
  by_cases hst : s={2} <;> by_cases hrt : r={2}
  · subst s; subst r
    simp only [if_true,Finset.card_singleton,pow_one,neg_smul,one_smul]
    rw [basis_single 2]
    change 0 = ab*t + -(t*ab)
    rw [t_ab_commute,add_neg_cancel]
  · simp [hst,hrt,ab_left_zero hr' hrt]
  · simp [hst,hrt,ab_right_zero hs' hst]
  · simp [hst,hrt]

/-- Extend the signed product rule from the genuine basis to the entire algebra. -/
theorem leibniz (x y : A) :
    d (x*y) = d x*y + parity x*d y := by
  refine Submodule.span_induction₂
    (p:=fun x y _ _ => d (x*y) = d x*y + parity x*d y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (B.mem_span x) (B.mem_span y)
  · rintro _ _ ⟨s,rfl⟩ ⟨r,rfl⟩
    exact basis_leibniz s r
  · intro y hy; simp
  · intro x hx; simp
  · intro x y z hx hy hz h1 h2
    simp only [add_mul,map_add,h1,h2]
    abel
  · intro x y z hx hy hz h1 h2
    simp only [mul_add,map_add,h1,h2]
    abel
  · intro c x y hx hy h
    simp only [smul_mul_assoc,map_smul,h,smul_add]
  · intro c x y hx hy h
    simp only [mul_smul_comm,map_smul,h,smul_add]

/-- Actual degree spaces spanned by the monomials of that cardinality. -/
theorem grade_span (n : ℕ) :
    Grade n = Submodule.span ℚ (Set.range (fun s : Set.powersetCard (Fin 3) n => B s.val)) := by
  simp only [ExteriorAlgebra.basis_apply_powersetCard]
  exact (exteriorPower.ιMulti_family_span_fixedDegree_of_span ℚ B0.span_eq).symm

theorem coord_away_degree (n : ℕ) {x : A} (hx : x ∈ Grade n)
    (s : Finset (Fin 3)) (hs : s.card ≠ n) : B.coord s x = 0 := by
  rw [grade_span] at hx
  refine Submodule.span_induction (p:=fun x _ => B.coord s x=0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r,rfl⟩
    have h : r.val ≠ s := fun he => hs (he ▸ r.property)
    simp [B.coord_apply,Ne.symm h]
  · simp
  · intro x y hx hy h1 h2; rw [map_add,h1,h2,add_zero]
  · intro c x hx h; simp [h]

theorem parity_homogeneous (n : ℕ) {x : A} (hx : x ∈ Grade n) :
    parity x = ((-1:ℚ)^n) • x := by
  rw [grade_span] at hx
  refine Submodule.span_induction (p:=fun x _ => parity x = ((-1:ℚ)^n) • x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r,rfl⟩
    rw [parity_basis,r.property]
  · simp
  · intro x y hx hy h1 h2
    simp [h1,h2,smul_add]
  · intro c x hx h
    simp [h,smul_comm c ((-1:ℚ)^n)]

theorem d_homogeneous (n : ℕ) {x : A} (hx : x ∈ Grade n) : d x ∈ Grade (n+1) := by
  by_cases h : n=1
  · subst n
    change B.coord {2} x • ab ∈ Grade 2
    apply Submodule.smul_mem
    rw [← basis_ab]
    exact basis_grade ({0,1}:Finset (Fin 3))
  · change B.coord {2} x • ab ∈ Grade (n+1)
    rw [coord_away_degree n hx {2} (by simpa using Ne.symm h),zero_smul]
    exact Submodule.zero_mem _

theorem graded_leibniz (n : ℕ) {x y : A} (hx : x ∈ Grade n) :
    d (x*y) = d x*y + ((-1:ℚ)^n) • (x*d y) := by
  rw [leibniz,parity_homogeneous n hx,smul_mul_assoc]


/-- There is exactly one exterior basis index in degree three, the
full generator set. Thus all three-vectors are multiples of abt. -/
theorem degree3_span : Grade 3 = ℚ ∙ abt := by
  rw [grade_span]
  congr 1
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    have h : s.val = Finset.univ := Finset.eq_univ_of_card _ (s.property.trans (Fintype.card_fin 3).symm)
    change B s.val ∈ ({abt}:Set A)
    rw [h,basis_full]
    exact Set.mem_singleton _
  · intro h
    have hx : x=abt := h
    subst x
    exact ⟨Set.powersetCard.ofCard (s:=Finset.univ) (by simp),basis_full⟩


theorem d_away_degree_one (n : ℕ) {x : A} (hx : x ∈ Grade n) (hn : n≠1) : d x=0 := by
  change B.coord {2} x • ab = 0
  rw [coord_away_degree n hx {2} (by simpa using Ne.symm hn),zero_smul]

theorem degree1_expansion {x : A} (hx : x ∈ Grade 1) :
    ∃ α β γ : ℚ, x = α•a + β•b + γ•t := by
  rw [grade_span] at hx
  refine Submodule.span_induction
    (p:=fun x _ => ∃ α β γ : ℚ, x=α•a+β•b+γ•t) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s,rfl⟩
    have hs : s.val.card=1 := s.property
    rcases finset_cases s.val with h|h|h|h|h|h|h|h
    · simp [h] at hs
    · exact ⟨1,0,0,by change B s.val = _; rw [h,basis_single]; simp⟩
    · exact ⟨0,1,0,by change B s.val = _; rw [h,basis_single]; simp⟩
    · exact ⟨0,0,1,by change B s.val = _; rw [h,basis_single]; simp⟩
    all_goals rw [h] at hs; contradiction
  · exact ⟨0,0,0,by simp⟩
  · rintro x y hx hy ⟨l,m,n,rfl⟩ ⟨l',m',n',rfl⟩
    exact ⟨l+l',m+m',n+n',by simp only [add_smul]; abel⟩
  · rintro c x hx ⟨l,m,n,rfl⟩
    exact ⟨c*l,c*m,c*n,by simp [smul_add,smul_smul]⟩

theorem ab_ne_zero : ab ≠ 0 := by rw [← basis_ab]; exact B.ne_zero _
theorem bt_ne_zero : bt ≠ 0 := by rw [← basis_bt]; exact B.ne_zero _
theorem abt_ne_zero : abt ≠ 0 := by rw [← basis_full]; exact B.ne_zero _

theorem cycle1_expansion {x : A} (hx : x ∈ Grade 1) (hd : d x=0) :
    ∃ α β : ℚ, x=α•a+β•b := by
  obtain ⟨α,β,γ,rfl⟩ := degree1_expansion hx
  simp only [map_add,map_smul,d_on_a,d_on_b,d_on_t,smul_zero,zero_add] at hd
  have hg : γ=0 := (smul_eq_zero.mp hd).resolve_right ab_ne_zero
  exact ⟨α,β,by simp [hg]⟩

theorem a_grade : a ∈ Grade 1 := by
  change ExteriorAlgebra.ι ℚ (B0 0) ∈ Grade 1
  rw [← basis_single]
  exact basis_grade {0}

theorem b_grade : b ∈ Grade 1 := by
  change ExteriorAlgebra.ι ℚ (B0 1) ∈ Grade 1
  rw [← basis_single]
  exact basis_grade {1}

theorem t_grade : t ∈ Grade 1 := by
  change ExteriorAlgebra.ι ℚ (B0 2) ∈ Grade 1
  rw [← basis_single]
  exact basis_grade {2}

theorem ab_grade : ab ∈ Grade 2 := by rw [← basis_ab]; exact basis_grade {0,1}
theorem at_grade : atv ∈ Grade 2 := by rw [← basis_at]; exact basis_grade {0,2}
theorem bt_grade : bt ∈ Grade 2 := by rw [← basis_bt]; exact basis_grade {1,2}
theorem abt_grade : abt ∈ Grade 3 := by rw [← basis_full]; exact basis_grade Finset.univ

theorem a_sq : a*a=0 := ExteriorAlgebra.ι_sq_zero _
theorem b_sq : b*b=0 := ExteriorAlgebra.ι_sq_zero _
theorem ba : b*a= -ab := generators_swap 1 0
theorem tb : t*b= -bt := generators_swap 2 1
theorem a_ab_zero : a*ab=0 := by rw [← mul_assoc,a_sq,zero_mul]
theorem b_ab_zero : b*ab=0 := by rw [← mul_assoc,ba,neg_mul,mul_assoc,b_sq,mul_zero,neg_zero]

/-- Genuine cohomology cycles and boundary submodule in positive degree. -/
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

theorem boundaries2 : Boundaries 2 = ℚ ∙ ab := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨B.coord {2} v,rfl⟩
  · rintro hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨c•t,Submodule.smul_mem _ _ t_grade,by simp [d_on_t]⟩

theorem boundaries_zero (n : ℕ) (hn : n-1≠1) : Boundaries n=⊥ := by
  apply le_antisymm
  · rintro x ⟨v,hv,rfl⟩
    rw [Submodule.mem_bot]
    exact d_away_degree_one (n-1) hv hn
  · exact bot_le

theorem boundary_in_cycle_zero (n : ℕ) (hn : n-1≠1) : BoundaryInCycle n=⊥ := by
  rw [BoundaryInCycle,boundaries_zero n hn]
  exact LinearMap.ker_eq_bot.mpr Subtype.val_injective

def h1ToCycle : H 1 ≃ₗ[ℚ] Cycles 1 :=
  Submodule.quotEquivOfEqBot _ (boundary_in_cycle_zero 1 (by decide))

def ac : Cycles 1 := ⟨a,a_grade,d_on_a⟩
def bc : Cycles 1 := ⟨b,b_grade,d_on_b⟩
def atc : Cycles 2 := ⟨atv,at_grade,d_away_degree_one 2 at_grade (by decide)⟩
def btc : Cycles 2 := ⟨bt,bt_grade,d_away_degree_one 2 bt_grade (by decide)⟩
def abtc : Cycles 3 := ⟨abt,abt_grade,d_away_degree_one 3 abt_grade (by decide)⟩

theorem class3_nonzero : cls abtc ≠ 0 := by
  intro h
  have hb := (Submodule.Quotient.mk_eq_zero _).mp h
  rw [boundary_in_cycle_zero 3 (by decide),Submodule.mem_bot] at hb
  exact abt_ne_zero (congrArg Subtype.val hb)

theorem class2_nonzero : cls btc ≠ 0 := by
  intro h
  have hb := (Submodule.Quotient.mk_eq_zero _).mp h
  change bt ∈ Boundaries 2 at hb
  rw [boundaries2] at hb
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hb
  have he := congrArg (B.coord {1,2}) hc
  rw [← basis_ab,← basis_bt] at he
  simp [B.coord_apply] at he
  have hn : ({0,1}:Finset (Fin 3)) ≠ {1,2} := by decide
  simp [hn] at he

theorem cycle_product {m n : ℕ} (x : Cycles m) (y : Cycles n) :
    x.val*y.val ∈ Cycles (m+n) := by
  have hx : x.val ∈ Grade m := x.property.1
  have hy : y.val ∈ Grade n := y.property.1
  have hdx : d x.val=0 := x.property.2
  have hdy : d y.val=0 := y.property.2
  refine ⟨SetLike.mul_mem_graded hx hy,?_⟩
  change d (x.val*y.val)=0
  simp [graded_leibniz m hx,hdx,hdy]

def multiplyFromCycle (x : Cycles 1) : Cycles 2 →ₗ[ℚ] Cycles 3 where
  toFun y := ⟨x.val*y.val,cycle_product x y⟩
  map_add' y z := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' c y := by apply Subtype.ext; exact mul_smul_comm _ _ _

theorem cycle1_mul_ab (x : Cycles 1) : x.val*ab=0 := by
  obtain ⟨l,m,heq⟩ := cycle1_expansion x.property.1 x.property.2
  rw [heq,add_mul,smul_mul_assoc,smul_mul_assoc,a_ab_zero,b_ab_zero]
  simp

def mul12FromCycle (x : Cycles 1) : H 2 →ₗ[ℚ] H 3 :=
  (BoundaryInCycle 2).liftQ ((BoundaryInCycle 3).mkQ.comp (multiplyFromCycle x))
    (by
      intro y hy
      change y.val ∈ Boundaries 2 at hy
      rw [boundaries2] at hy
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hy
      have hz : multiplyFromCycle x y = 0 := by
        apply Subtype.ext
        change x.val*y.val=0
        rw [← hc,mul_smul_comm,cycle1_mul_ab,smul_zero]
      change (BoundaryInCycle 3).mkQ (multiplyFromCycle x y) = 0
      rw [hz,map_zero])

/-- The actual cohomology product H¹ × H² → H³, via the genuine quotient maps. -/
def mul12 (x : H 1) (y : H 2) : H 3 := mul12FromCycle (h1ToCycle x) y

theorem mul12_classes (x : Cycles 1) (y : Cycles 2) :
    mul12 (cls x) (cls y) = cls (multiplyFromCycle x y) := by
  unfold mul12 h1ToCycle cls
  rw [Submodule.quotEquivOfEqBot_apply_mk]
  rfl

theorem first_product : mul12 (cls ac) (cls btc) = cls abtc := by
  rw [mul12_classes]
  congr 1
  apply Subtype.ext
  change a*(b*t)=a*b*t
  exact (mul_assoc _ _ _).symm

theorem second_product : mul12 (cls bc) (cls atc) = -cls abtc := by
  rw [mul12_classes]
  change (BoundaryInCycle 3).mkQ (multiplyFromCycle bc atc) =
    - (BoundaryInCycle 3).mkQ abtc
  rw [← map_neg]
  congr 1
  apply Subtype.ext
  change b*(a*t)= -(a*b*t)
  rw [← mul_assoc,ba,neg_mul]

theorem both_products_nonzero :
    mul12 (cls ac) (cls btc) ≠ 0 ∧ mul12 (cls bc) (cls atc) ≠ 0 := by
  rw [first_product,second_product]
  exact ⟨class3_nonzero,neg_ne_zero.mpr class3_nonzero⟩


/-- Any pair of closed degree-one elements has product in the true boundary line. -/
theorem cycle1_product_boundary (x y : Cycles 1) :
    x.val*y.val ∈ Boundaries 2 := by
  obtain ⟨l,m,hx⟩ := cycle1_expansion x.property.1 x.property.2
  obtain ⟨l',m',hy⟩ := cycle1_expansion y.property.1 y.property.2
  rw [boundaries2,Submodule.mem_span_singleton]
  refine ⟨l*m'-m*l',?_⟩
  rw [hx,hy]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,a_sq,b_sq,ba,smul_zero,
    zero_add,add_zero,smul_smul,smul_neg,sub_eq_add_neg]
  change (l*m' + -(m*l')) • ab = -((l'*m) • ab) + (m'*l) • ab
  rw [add_smul,mul_comm m l',mul_comm l m',neg_smul,add_comm]

theorem degree1_classes_product_zero (x y : Cycles 1) :
    cls (⟨x.val*y.val,cycle_product x y⟩ : Cycles 2) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact cycle1_product_boundary x y

/-- All actual degree-one primitives defining the triple (b,a,b). -/
structure DefiningSystem where
  u : Grade 1
  v : Grade 1
  du : d u.val=b*a
  dv : d v.val=a*b

def baseSystem : DefiningSystem where
  u := ⟨-t,Submodule.neg_mem _ t_grade⟩
  v := ⟨t,t_grade⟩
  du := by rw [ba]; simp [d_on_t]
  dv := d_on_t

/-- Literal degree-two Massey value for the odd first input b. -/
def masseyValue (s : DefiningSystem) : Cycles 2 := by
  let w := s.u.val*b+b*s.v.val
  have h : w ∈ Grade 2 :=
    Submodule.add_mem _ (SetLike.mul_mem_graded s.u.property b_grade)
      (SetLike.mul_mem_graded b_grade s.v.property)
  exact ⟨w,h,d_away_degree_one 2 h (by decide)⟩

def masseySet : Set (H 2) := Set.range (fun s : DefiningSystem => cls (masseyValue s))

theorem base_value : (masseyValue baseSystem).val=(2:ℚ) • bt := by
  change (-t)*b+b*t=(2:ℚ) • bt
  rw [neg_mul,tb,neg_neg]
  have h : (2:ℚ)=1+1 := by norm_num
  rw [h,add_smul,one_smul]

/-- Every possible defining system differs from the chosen one by the actual
boundary line. Thus indeterminacy contains only the zero cohomology class. -/
theorem all_values_boundary_difference (s : DefiningSystem) :
    (masseyValue s).val - (masseyValue baseSystem).val ∈ Boundaries 2 := by
  let x : Cycles 1 := ⟨s.u.val+t,Submodule.add_mem _ s.u.property t_grade,
    by change d (s.u.val+t)=0; rw [map_add,s.du,d_on_t,ba,neg_add_cancel]⟩
  let y : Cycles 1 := ⟨s.v.val-t,Submodule.sub_mem _ s.v.property t_grade,
    by change d (s.v.val-t)=0; rw [map_sub,s.dv,d_on_t,sub_self]⟩
  have hx := cycle1_product_boundary x bc
  have hy := cycle1_product_boundary bc y
  have hxy : x.val*b+b*y.val ∈ Boundaries 2 := Submodule.add_mem _ hx hy
  have heq : (masseyValue s).val - (masseyValue baseSystem).val =
      x.val*b+b*y.val := by
    change s.u.val*b+b*s.v.val-((-t)*b+b*t) = (s.u.val+t)*b+b*(s.v.val-t)
    rw [neg_mul,add_mul,mul_sub]
    abel
  rw [heq]
  exact hxy

theorem all_values_same_class (s : DefiningSystem) :
    cls (masseyValue s) = cls (masseyValue baseSystem) := by
  apply (Submodule.Quotient.eq _).mpr
  exact all_values_boundary_difference s

theorem base_class : cls (masseyValue baseSystem) = (2:ℚ) • cls btc := by
  change (BoundaryInCycle 2).mkQ (masseyValue baseSystem) = (2:ℚ) • (BoundaryInCycle 2).mkQ btc
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  exact base_value

theorem full_massey_singleton : masseySet = {(2:ℚ) • cls btc} := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    change cls (masseyValue s) ∈ _
    rw [Set.mem_singleton_iff,all_values_same_class,base_class]
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst z
    exact ⟨baseSystem,base_class⟩

theorem massey_excludes_zero : (0:H 2) ∉ masseySet := by
  rw [full_massey_singleton,Set.mem_singleton_iff]
  exact Ne.symm (smul_ne_zero (by norm_num : (2:ℚ)≠0) class2_nonzero)


end
end MathLibrary.HomologicalAlgebra.ThreeGeneratorMassey
