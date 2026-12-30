import MathLibrary.AnalyticCombinatorics.TrinomialInteriorSaddle
import Mathlib.Data.ZMod.Basic

namespace MathLibrary.AnalyticCombinatorics
open Finset Set MvPolynomial
open scoped Classical
noncomputable section

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialPolynomial : MvPolynomial (Fin 2) ℝ := 1+X 0^2+X 1^2

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialFactor_pow (n : ℕ) (a : Fin 2) :
    (1+X a^2 : MvPolynomial (Fin 2) ℝ)^n=
      ∑ i∈range (n+1),monomial (Finsupp.single a (2*i)) (n.choose i:ℝ) := by
  rw [add_comm 1 (X a^2),add_pow]
  apply sum_congr rfl
  intro i hi
  simp only [one_pow,mul_one]
  rw [←pow_mul,X_pow_eq_monomial,←C_eq_coe_nat,mul_comm,C_mul_monomial,mul_one]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialPolynomial_pow (n : ℕ) :
    squareTrinomialPolynomial^n=∑ i∈range (n+1),∑ j∈range (n-i+1),
      monomial (diagonalExponent (2*i) (2*j)) ((n.choose i:ℝ)*((n-i).choose j:ℝ)) := by
  rw [squareTrinomialPolynomial,show (1+X 0^2+X 1^2 : MvPolynomial (Fin 2) ℝ)=
    X 0^2+(1+X 1^2) by ring,add_pow]
  apply sum_congr rfl
  intro i hi
  rw [squareTrinomialFactor_pow,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [←pow_mul,X_pow_eq_monomial,monomial_mul,one_mul,←C_eq_coe_nat,mul_comm,C_mul_monomial]
  simp only [diagonalExponent]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialCoeff (n k l : ℕ) : ℝ :=
  coeff (diagonalExponent k l) (squareTrinomialPolynomial^n)

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialCoeff_even (n k l : ℕ) :
    squareTrinomialCoeff n (2*k) (2*l)=trinomialCoeff n k l := by
  rw [squareTrinomialCoeff,squareTrinomialPolynomial_pow,trinomialCoeff,
    trinomialPolynomial_pow,coeff_sum,coeff_sum]
  simp_rw [coeff_sum,coeff_monomial,productBernoulliExponent_eq]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have he : 2*i=2*k ∧ 2*j=2*l ↔ i=k ∧ j=l := by omega
  simp only [he]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialCoeff_off_lattice (n k l : ℕ) (h : ¬2∣k ∨ ¬2∣l) :
    squareTrinomialCoeff n k l=0 := by
  rw [squareTrinomialCoeff,squareTrinomialPolynomial_pow,coeff_sum]
  simp_rw [coeff_sum,coeff_monomial,productBernoulliExponent_eq]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have he : ¬(2*i=k ∧ 2*j=l) := by
    intro he
    rcases h with h|h
    · exact h ⟨i,he.1.symm⟩
    · exact h ⟨j,he.2.symm⟩
  rw [if_neg he]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialCoeff_nonzero (n k l : ℕ) :
    squareTrinomialCoeff n k l≠0 ↔ 2∣k ∧ 2∣l ∧ k+l≤2*n := by
  by_cases hk : 2∣k
  · by_cases hl : 2∣l
    · obtain ⟨i,rfl⟩:=hk
      obtain ⟨j,rfl⟩:=hl
      rw [squareTrinomialCoeff_even,trinomialCoeff_nonzero]
      constructor
      · intro h
        exact ⟨⟨i,rfl⟩,⟨j,rfl⟩,by omega⟩
      · intro h
        omega
    · rw [squareTrinomialCoeff_off_lattice n k l (Or.inr hl)]
      simp [hl]
  · rw [squareTrinomialCoeff_off_lattice n k l (Or.inl hk)]
    simp [hk]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialSupport : Set (ℤ×ℤ) :=
  {z | ∃ k l : ℕ,z=((k:ℤ),(l:ℤ)) ∧ squareTrinomialCoeff 1 k l≠0}

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialSupport_exact :
    squareTrinomialSupport={((0:ℤ),0),((2:ℤ),0),((0:ℤ),2)} := by
  ext z
  constructor
  · rintro ⟨k,l,rfl,h⟩
    have hk := (squareTrinomialCoeff_nonzero 1 k l).mp h
    obtain ⟨i,rfl⟩:=hk.1
    obtain ⟨j,rfl⟩:=hk.2.1
    have hh : (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) := by omega
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl)
    · exact ⟨0,0,by norm_num,(squareTrinomialCoeff_nonzero 1 0 0).mpr (by omega)⟩
    · exact ⟨2,0,by norm_num,(squareTrinomialCoeff_nonzero 1 2 0).mpr (by omega)⟩
    · exact ⟨0,2,by norm_num,(squareTrinomialCoeff_nonzero 1 0 2).mpr (by omega)⟩

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialLattice : AddSubgroup (ℤ×ℤ) :=
  AddSubgroup.closure ((fun z : ℤ×ℤ=>z-0) '' squareTrinomialSupport)

/-- Actual quotient homomorphism by the two even-coordinate constraints. Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialResidue : (ℤ×ℤ) →+ (ZMod 2×ZMod 2) where
  toFun z := ((z.1:ZMod 2),(z.2:ZMod 2))
  map_zero' := by simp
  map_add' := by intro a b; simp

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialResidue_surjective : Function.Surjective squareTrinomialResidue := by
  intro z
  obtain ⟨a,ha⟩:=ZMod.intCast_surjective z.1
  obtain ⟨b,hb⟩:=ZMod.intCast_surjective z.2
  exact ⟨(a,b),Prod.ext ha hb⟩

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialLattice_kernel : squareTrinomialLattice=squareTrinomialResidue.ker := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨a,ha,rfl⟩
    rw [squareTrinomialSupport_exact] at ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl <;>
      norm_num [AddMonoidHom.mem_ker,squareTrinomialResidue] <;> exact ZMod.natCast_self 2
  · intro z hz
    have hzero : squareTrinomialResidue z=0 := hz
    have ha : (z.1:ZMod 2)=0 := congrArg Prod.fst hzero
    have hb : (z.2:ZMod 2)=0 := congrArg Prod.snd hzero
    obtain ⟨a,hea⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd z.1 2).mp ha
    obtain ⟨b,heb⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd z.2 2).mp hb
    have hx : ((2:ℤ),0)∈squareTrinomialLattice :=
      AddSubgroup.subset_closure ⟨((2:ℤ),0),by rw [squareTrinomialSupport_exact]; simp,sub_zero _⟩
    have hy : ((0:ℤ),2)∈squareTrinomialLattice :=
      AddSubgroup.subset_closure ⟨((0:ℤ),2),by rw [squareTrinomialSupport_exact]; simp,sub_zero _⟩
    have hh:=squareTrinomialLattice.add_mem (squareTrinomialLattice.zsmul_mem hx a)
      (squareTrinomialLattice.zsmul_mem hy b)
    have hez : a • ((2:ℤ),0)+b • ((0:ℤ),2)=z := by
      ext <;> simp [hea,heb,mul_comm]
    rwa [hez] at hh

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialLattice_mem (z : ℤ×ℤ) :
    z∈squareTrinomialLattice ↔ (2:ℤ)∣z.1 ∧ (2:ℤ)∣z.2 := by
  rw [squareTrinomialLattice_kernel,AddMonoidHom.mem_ker]
  change ((z.1:ZMod 2),(z.2:ZMod 2))=0 ↔ _
  change ((z.1:ZMod 2),(z.2:ZMod 2))=(0,0) ↔ _
  simp only [Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialLattice_index : squareTrinomialLattice.index=4 := by
  rw [squareTrinomialLattice_kernel,AddSubgroup.index_ker,
    squareTrinomialResidue.range_eq_top_of_surjective squareTrinomialResidue_surjective,
    AddSubgroup.card_top,Nat.card_eq_fintype_card,Fintype.card_prod]
  simp [ZMod.card]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_eval (r s : ℝ) :
    squareTrinomialPolynomial.eval ![r,s]=1+r^2+s^2 := by
  simp [squareTrinomialPolynomial]

/-- The actual scaled exponent outcomes, and their normalized tilt at positive radii. Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialOutcome (i : Fin 3) (j : Fin 2) : ℝ := 2*trinomialOutcome i j

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialMass (r s : ℝ) (i : Fin 3) : ℝ :=
  ![(1:ℝ),r^2,s^2] i/(squareTrinomialPolynomial.eval ![r,s])

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialMass_eq (r s : ℝ) (i : Fin 3) :
    squareTrinomialMass r s i=trinomialMass (r^2) (s^2) i := by
  rw [squareTrinomialMass,trinomialMass,squareTrinomial_eval,trinomialPolynomial_eval]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialPMF (r s : ℝ) (hr : 0<r) (hs : 0<s) : PMF (Fin 3) :=
  PMF.ofFintype (fun i=>ENNReal.ofReal (squareTrinomialMass r s i)) (by
    simp_rw [squareTrinomialMass_eq]
    rw [←ENNReal.ofReal_sum_of_nonneg
      (fun i _=>(trinomialMass_pos (r^2) (s^2) (by positivity) (by positivity) i).le),
      trinomialMass_sum (r^2) (s^2) (by positivity) (by positivity),ENNReal.ofReal_one])

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialPMF_mass (r s : ℝ) (hr : 0<r) (hs : 0<s) (i : Fin 3) :
    (squareTrinomialPMF r s hr hs i).toReal=trinomialMass (r^2) (s^2) i := by
  rw [squareTrinomialPMF,PMF.ofFintype_apply,squareTrinomialMass_eq,
    ENNReal.toReal_ofReal (trinomialMass_pos (r^2) (s^2) (by positivity) (by positivity) i).le]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_center_mass (i : Fin 3) :
    (squareTrinomialPMF 1 1 one_pos one_pos i).toReal=1/3 := by
  rw [squareTrinomialPMF_mass]
  fin_cases i <;> norm_num [trinomialMass,trinomialPolynomial_eval]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialMean (r s : ℝ) (hr : 0<r) (hs : 0<s) (j : Fin 2) : ℝ :=
  ∑ i:Fin 3,(squareTrinomialPMF r s hr hs i).toReal*squareTrinomialOutcome i j

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_center_mean (j : Fin 2) :
    squareTrinomialMean 1 1 one_pos one_pos j=2/3 := by
  fin_cases j <;> simp [squareTrinomialMean,squareTrinomial_center_mass,
    squareTrinomialOutcome,trinomialOutcome,Fin.sum_univ_three] <;> norm_num

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_center_second (j : Fin 2) :
    ∑ i:Fin 3,(squareTrinomialPMF 1 1 one_pos one_pos i).toReal*
      (squareTrinomialOutcome i j)^2=4/3 := by
  fin_cases j <;> simp [squareTrinomial_center_mass,squareTrinomialOutcome,
    trinomialOutcome,Fin.sum_univ_three] <;> norm_num

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialOutcome_exclusive (i : Fin 3) :
    squareTrinomialOutcome i 0*squareTrinomialOutcome i 1=0 := by
  fin_cases i <;> norm_num [squareTrinomialOutcome,trinomialOutcome]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialCovariance (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    Matrix (Fin 2) (Fin 2) ℝ := fun a b=>
  ∑ i:Fin 3,(squareTrinomialPMF r s hr hs i).toReal*
    (squareTrinomialOutcome i a-squareTrinomialMean r s hr hs a)*
    (squareTrinomialOutcome i b-squareTrinomialMean r s hr hs b)

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_center_covariance :
    squareTrinomialCovariance 1 1 one_pos one_pos=!![(8/9:ℝ),-4/9;-4/9,8/9] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [squareTrinomialCovariance,squareTrinomial_center_mass,
      squareTrinomial_center_mean,squareTrinomialOutcome,trinomialOutcome,Fin.sum_univ_three] <;> norm_num

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_center_det :
    (squareTrinomialCovariance 1 1 one_pos one_pos).det=16/27 := by
  rw [squareTrinomial_center_covariance,Matrix.det_fin_two]
  norm_num

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_center_matching (m : ℕ) (hm : 0<m) (j : Fin 2) :
    squareTrinomialMean 1 1 one_pos one_pos j=((2*m:ℕ):ℝ)/((3*m:ℕ):ℝ) := by
  rw [squareTrinomial_center_mean]
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp [hmR]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_equal_alpha (m : ℕ) (hm : 0<m) :
    trinomialAlpha (3*m) m=1/3 := by
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  unfold trinomialAlpha binomialInteriorP
  push_cast
  field_simp [hmR]

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_equal_beta (m : ℕ) (hm : 0<m) :
    trinomialBeta (3*m) m=1/3 := by
  exact squareTrinomial_equal_alpha m hm

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_equal_gamma (m : ℕ) (hm : 0<m) :
    trinomialGamma (3*m) m m=1/3 := by
  rw [trinomialGamma_eq (3*m) m m (by omega) (by omega),squareTrinomial_equal_alpha m hm,
    squareTrinomial_equal_beta m hm]
  norm_num

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
def squareTrinomialCentralMain (n : ℕ) : ℝ :=
  3^n*Real.sqrt 27/(2*Real.pi*(n:ℝ))

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_center_saddle (m : ℕ) (hm : 0<m) :
    (squareTrinomialLattice.index:ℝ)*(squareTrinomialPolynomial.eval ![(1:ℝ),1])^(3*m)*
      (((1:ℝ)^(2*m))⁻¹)*(((1:ℝ)^(2*m))⁻¹)/
      (2*Real.pi*((3*m:ℕ):ℝ)*Real.sqrt ((squareTrinomialCovariance 1 1 one_pos one_pos).det))=
      squareTrinomialCentralMain (3*m) := by
  have hn : 0<((3*m:ℕ):ℝ) := by exact_mod_cast (show 0<3*m by omega)
  have hs : Real.sqrt (27:ℝ)≠0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [squareTrinomialLattice_index,squareTrinomial_eval,squareTrinomial_center_det,
    squareTrinomialCentralMain]
  norm_num
  rw [show Real.sqrt (16:ℝ)=4 by rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  field_simp [hs,Real.pi_ne_zero,hn.ne']

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomialMain_exact (m : ℕ) (hm : 0<m) :
    trinomialMain (3*m) m m=squareTrinomialCentralMain (3*m) := by
  have hn : 0<((3*m:ℕ):ℝ) := by exact_mod_cast (show 0<3*m by omega)
  have hs : Real.sqrt (27:ℝ)≠0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [trinomialMain_written,squareTrinomial_equal_alpha m hm,squareTrinomial_equal_beta m hm,
    squareTrinomial_equal_gamma m hm,show 3*m-m-m=m by omega,squareTrinomialCentralMain]
  simp only [←inv_pow,show (1/3:ℝ)⁻¹=3 by norm_num,←pow_add,show m+m+m=3*m by omega]
  rw [show (1/3:ℝ)*(1/3)*(1/3)=(27:ℝ)⁻¹ by norm_num,Real.sqrt_inv]
  field_simp [hs,Real.pi_ne_zero,hn.ne']

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_central_factorial (m : ℕ) :
    squareTrinomialCoeff (3*m) (2*m) (2*m)=((3*m).factorial:ℝ)/(m.factorial:ℝ)^3 := by
  rw [squareTrinomialCoeff_even,trinomialCoeff_factorial (3*m) m m (by omega),
    show 3*m-m-m=m by omega]
  ring

/-- Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_central_uniform (m : ℕ) (hm : 0<m) :
    ∃ E : ℝ,squareTrinomialCoeff (3*m) (2*m) (2*m)=
      squareTrinomialCentralMain (3*m)*(1+E) ∧ |E|≤(5/3:ℝ)/((3*m:ℕ):ℝ) := by
  obtain ⟨E,hE,hb⟩:=trinomial_uniform_factorization (1/3) (by norm_num)
    (3*m) m m hm hm (by omega)
    (by rw [squareTrinomial_equal_alpha m hm]) (by rw [squareTrinomial_equal_beta m hm])
    (by rw [squareTrinomial_equal_gamma m hm])
  refine ⟨E,?_,?_⟩
  · rw [squareTrinomialCoeff_even,hE,squareTrinomialMain_exact m hm]
  · convert hb using 1
    norm_num

/-- Original n-divisible-by-three statement with both target counts 2n/3. Math Workspace anchor: h-dd9e0119f9881b95 -/
theorem squareTrinomial_central_divisible (n : ℕ) (hn : 0<n) (hdiv : 3∣n) :
    ∃ E : ℝ,squareTrinomialCoeff n (2*n/3) (2*n/3)=
      squareTrinomialCentralMain n*(1+E) ∧ |E|≤(5/3:ℝ)/(n:ℝ) := by
  obtain ⟨m,rfl⟩:=hdiv
  have hm : 0<m := by omega
  rw [show 2*(3*m)/3=2*m by omega]
  exact squareTrinomial_central_uniform m hm

end
end MathLibrary.AnalyticCombinatorics
