import MathLibrary.AnalyticCombinatorics.SquareTrinomialSaddle

namespace MathLibrary.AnalyticCombinatorics
open Finset Set MvPolynomial
open scoped Classical
noncomputable section

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialPolynomial : MvPolynomial (Fin 2) ℝ := 1+X 0*X 1+X 1^2

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialPolynomial_pow (n : ℕ) :
    shearTrinomialPolynomial^n=∑ i∈range (n+1),∑ j∈range (n-i+1),
      monomial (diagonalExponent i (i+2*j)) ((n.choose i:ℝ)*((n-i).choose j:ℝ)) := by
  rw [shearTrinomialPolynomial,show (1+X 0*X 1+X 1^2 : MvPolynomial (Fin 2) ℝ)=
    X 0*X 1+(1+X 1^2) by ring,add_pow]
  apply sum_congr rfl
  intro i hi
  rw [squareTrinomialFactor_pow,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  simp only [mul_pow,X_pow_eq_monomial,monomial_mul,one_mul]
  rw [←C_eq_coe_nat,mul_comm,C_mul_monomial]
  simp only [diagonalExponent,add_assoc,Finsupp.single_add]

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialCoeff (n k l : ℕ) : ℝ :=
  coeff (diagonalExponent k l) (shearTrinomialPolynomial^n)

/-- Actual coefficient under the non-diagonal integral basis change. Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialCoeff_transform (n k j : ℕ) :
    shearTrinomialCoeff n k (k+2*j)=trinomialCoeff n k j := by
  rw [shearTrinomialCoeff,shearTrinomialPolynomial_pow,trinomialCoeff,
    trinomialPolynomial_pow,coeff_sum,coeff_sum]
  simp_rw [coeff_sum,coeff_monomial,productBernoulliExponent_eq]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have he : a=k ∧ a+2*b=k+2*j ↔ a=k ∧ b=j := by omega
  simp only [he]

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialCoeff_unreachable (n k l : ℕ) (h : ¬∃ j : ℕ,l=k+2*j) :
    shearTrinomialCoeff n k l=0 := by
  rw [shearTrinomialCoeff,shearTrinomialPolynomial_pow,coeff_sum]
  simp_rw [coeff_sum,coeff_monomial,productBernoulliExponent_eq]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have he : ¬(i=k ∧ i+2*j=l) := by
    rintro ⟨rfl,hj'⟩
    exact h ⟨j,hj'.symm⟩
  rw [if_neg he]

/-- All genuine accessible nonnegative exponents satisfy both the lattice
congruence and the independent nonnegative-count restrictions. Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialCoeff_nonzero (n k l : ℕ) :
    shearTrinomialCoeff n k l≠0 ↔ k≤l ∧ 2∣(l-k) ∧ k+l≤2*n := by
  by_cases h : ∃ j : ℕ,l=k+2*j
  · obtain ⟨j,rfl⟩:=h
    rw [shearTrinomialCoeff_transform,trinomialCoeff_nonzero]
    constructor
    · intro hj
      exact ⟨by omega,⟨j,by omega⟩,by omega⟩
    · intro hh
      omega
  · rw [shearTrinomialCoeff_unreachable n k l h]
    constructor
    · intro h0
      contradiction
    · rintro ⟨hkl,⟨j,hj⟩,hbound⟩
      exact False.elim (h ⟨j,by omega⟩)

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialSupport : Set (ℤ×ℤ) :=
  {z | ∃ k l : ℕ,z=((k:ℤ),(l:ℤ)) ∧ shearTrinomialCoeff 1 k l≠0}

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialSupport_exact :
    shearTrinomialSupport={((0:ℤ),0),((1:ℤ),1),((0:ℤ),2)} := by
  ext z
  constructor
  · rintro ⟨k,l,rfl,h⟩
    obtain ⟨hkl,⟨j,hj⟩,hbound⟩:=(shearTrinomialCoeff_nonzero 1 k l).mp h
    have hh : (k=0 ∧ l=0) ∨ (k=1 ∧ l=1) ∨ (k=0 ∧ l=2) := by omega
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl)
    · exact ⟨0,0,by norm_num,(shearTrinomialCoeff_nonzero 1 0 0).mpr (by omega)⟩
    · exact ⟨1,1,by norm_num,(shearTrinomialCoeff_nonzero 1 1 1).mpr (by omega)⟩
    · exact ⟨0,2,by norm_num,(shearTrinomialCoeff_nonzero 1 0 2).mpr (by omega)⟩

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialLattice : AddSubgroup (ℤ×ℤ) :=
  AddSubgroup.closure ((fun z : ℤ×ℤ=>z-0) '' shearTrinomialSupport)

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialResidue : (ℤ×ℤ) →+ ZMod 2 where
  toFun z := ((z.2-z.1:ℤ):ZMod 2)
  map_zero' := by simp
  map_add' := by intro a b; simp; ring

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialResidue_surjective : Function.Surjective shearTrinomialResidue := by
  intro z
  obtain ⟨a,ha⟩:=ZMod.intCast_surjective z
  exact ⟨(0,a),by simpa [shearTrinomialResidue] using ha⟩

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialLattice_kernel : shearTrinomialLattice=shearTrinomialResidue.ker := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨a,ha,rfl⟩
    rw [shearTrinomialSupport_exact] at ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl <;>
      norm_num [AddMonoidHom.mem_ker,shearTrinomialResidue]
    exact ZMod.natCast_self 2
  · intro z hz
    have hzero : ((z.2-z.1:ℤ):ZMod 2)=0 := hz
    obtain ⟨b,hb⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd (z.2-z.1) 2).mp hzero
    have hx : ((1:ℤ),1)∈shearTrinomialLattice :=
      AddSubgroup.subset_closure ⟨((1:ℤ),1),by rw [shearTrinomialSupport_exact]; simp,sub_zero _⟩
    have hy : ((0:ℤ),2)∈shearTrinomialLattice :=
      AddSubgroup.subset_closure ⟨((0:ℤ),2),by rw [shearTrinomialSupport_exact]; simp,sub_zero _⟩
    have hh:=shearTrinomialLattice.add_mem (shearTrinomialLattice.zsmul_mem hx z.1)
      (shearTrinomialLattice.zsmul_mem hy b)
    have hez : z.1 • ((1:ℤ),1)+b • ((0:ℤ),2)=z := by
      ext <;> simp
      omega
    rwa [hez] at hh

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialLattice_mem (z : ℤ×ℤ) :
    z∈shearTrinomialLattice ↔ (2:ℤ)∣z.2-z.1 := by
  rw [shearTrinomialLattice_kernel,AddMonoidHom.mem_ker]
  change ((z.2-z.1:ℤ):ZMod 2)=0 ↔ _
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd (z.2-z.1) 2

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialLattice_index : shearTrinomialLattice.index=2 := by
  rw [shearTrinomialLattice_kernel,AddSubgroup.index_ker,
    shearTrinomialResidue.range_eq_top_of_surjective shearTrinomialResidue_surjective,
    AddSubgroup.card_top,Nat.card_eq_fintype_card,ZMod.card]

/-- True integer basis and its coordinate map. Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialBasisZ : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;1,2]
/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialTransform (z : ℤ×ℤ) : ℤ×ℤ := (z.1,z.1+2*z.2)

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialBasisZ_action (z : ℤ×ℤ) :
    shearTrinomialBasisZ.mulVec ![z.1,z.2]=
      ![(shearTrinomialTransform z).1,(shearTrinomialTransform z).2] := by
  funext i
  fin_cases i <;> simp [shearTrinomialBasisZ,shearTrinomialTransform,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialBasisZ_det : shearTrinomialBasisZ.det=2 := by
  rw [shearTrinomialBasisZ,Matrix.det_fin_two]
  norm_num

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialTransform_injective : Function.Injective shearTrinomialTransform := by
  intro a b h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change a.1=b.1 at hx
  change a.1+2*a.2=b.1+2*b.2 at hy
  exact Prod.ext hx (by omega)

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialLattice_coordinates (z : ℤ×ℤ) :
    z∈shearTrinomialLattice ↔ ∃! w : ℤ×ℤ,shearTrinomialTransform w=z := by
  rw [shearTrinomialLattice_mem]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨(z.1,c),?_,?_⟩
    · apply Prod.ext
      · rfl
      · change z.1+2*c=z.2
        omega
    · intro w hw
      apply shearTrinomialTransform_injective
      rw [hw]
      apply Prod.ext
      · rfl
      · change z.2=z.1+2*c
        omega
  · rintro ⟨w,hw,_⟩
    have hx:=congrArg Prod.fst hw
    have hy:=congrArg Prod.snd hw
    change w.1=z.1 at hx
    change w.1+2*w.2=z.2 at hy
    exact ⟨w.2,by omega⟩

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_central_coordinates (m : ℕ) :
    shearTrinomialTransform ((m:ℤ),(m:ℤ))=((m:ℤ),((3*m:ℕ):ℤ)) := by
  apply Prod.ext
  · rfl
  · dsimp [shearTrinomialTransform]
    ring

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_eval (r s : ℝ) :
    shearTrinomialPolynomial.eval ![r,s]=1+r*s+s^2 := by
  simp [shearTrinomialPolynomial]

/-- Same basis over the reals, acting on the genuine exponent outcomes. Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialBasis : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;1,2]
/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialOutcome (i : Fin 3) : Fin 2→ℝ := ![![(0:ℝ),0],![1,1],![0,2]] i

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialOutcome_transform (i : Fin 3) :
    shearTrinomialOutcome i=shearTrinomialBasis.mulVec (trinomialOutcome i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [shearTrinomialOutcome,shearTrinomialBasis,trinomialOutcome,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialBasis_det : shearTrinomialBasis.det=2 := by
  rw [shearTrinomialBasis,Matrix.det_fin_two]
  norm_num

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialMass (r s : ℝ) (i : Fin 3) : ℝ :=
  ![(1:ℝ),r*s,s^2] i/(shearTrinomialPolynomial.eval ![r,s])

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialMass_eq (r s : ℝ) (i : Fin 3) :
    shearTrinomialMass r s i=trinomialMass (r*s) (s^2) i := by
  rw [shearTrinomialMass,trinomialMass,shearTrinomial_eval,trinomialPolynomial_eval]

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialPMF (r s : ℝ) (hr : 0<r) (hs : 0<s) : PMF (Fin 3) :=
  PMF.ofFintype (fun i=>ENNReal.ofReal (shearTrinomialMass r s i)) (by
    simp_rw [shearTrinomialMass_eq]
    rw [←ENNReal.ofReal_sum_of_nonneg
      (fun i _=>(trinomialMass_pos (r*s) (s^2) (by positivity) (by positivity) i).le),
      trinomialMass_sum (r*s) (s^2) (by positivity) (by positivity),ENNReal.ofReal_one])

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomialPMF_mass (r s : ℝ) (hr : 0<r) (hs : 0<s) (i : Fin 3) :
    (shearTrinomialPMF r s hr hs i).toReal=trinomialMass (r*s) (s^2) i := by
  rw [shearTrinomialPMF,PMF.ofFintype_apply,shearTrinomialMass_eq,
    ENNReal.toReal_ofReal (trinomialMass_pos (r*s) (s^2) (by positivity) (by positivity) i).le]

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_center_mass (i : Fin 3) :
    (shearTrinomialPMF 1 1 one_pos one_pos i).toReal=1/3 := by
  rw [shearTrinomialPMF_mass]
  fin_cases i <;> norm_num [trinomialMass,trinomialPolynomial_eval]

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialMean (r s : ℝ) (hr : 0<r) (hs : 0<s) (j : Fin 2) : ℝ :=
  ∑ i:Fin 3,(shearTrinomialPMF r s hr hs i).toReal*shearTrinomialOutcome i j

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_center_mean :
    shearTrinomialMean 1 1 one_pos one_pos=![1/3,1] := by
  funext j
  fin_cases j <;> simp [shearTrinomialMean,shearTrinomial_center_mass,
    shearTrinomialOutcome,Fin.sum_univ_three]
  norm_num

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_center_matching (m : ℕ) (hm : 0<m) :
    shearTrinomialMean 1 1 one_pos one_pos=
      ![((m:ℕ):ℝ)/((3*m:ℕ):ℝ),((3*m:ℕ):ℝ)/((3*m:ℕ):ℝ)] := by
  have hn : 0<((3*m:ℕ):ℝ) := by exact_mod_cast (show 0<3*m by omega)
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  rw [shearTrinomial_center_mean,div_self hn.ne']
  have hh : (m:ℝ)/((3*m:ℕ):ℝ)=1/3 := by
    push_cast
    field_simp [hmR]
  rw [hh]

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
def shearTrinomialCovariance (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    Matrix (Fin 2) (Fin 2) ℝ := fun a b=>
  ∑ i:Fin 3,(shearTrinomialPMF r s hr hs i).toReal*
    (shearTrinomialOutcome i a-shearTrinomialMean r s hr hs a)*
    (shearTrinomialOutcome i b-shearTrinomialMean r s hr hs b)

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_center_covariance :
    shearTrinomialCovariance 1 1 one_pos one_pos=!![(2/9:ℝ),0;0,2/3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearTrinomialCovariance,shearTrinomial_center_mass,
      shearTrinomial_center_mean,shearTrinomialOutcome,Fin.sum_univ_three] <;> norm_num

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_transformed_covariance :
    trinomialCovariance 1 1 one_pos one_pos=!![(2/9:ℝ),-1/9;-1/9,2/9] := by
  rw [trinomialCovariance_exact]
  norm_num

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_transformed_det :
    (trinomialCovariance 1 1 one_pos one_pos).det=1/27 := by
  rw [shearTrinomial_transformed_covariance,Matrix.det_fin_two]
  norm_num

/-- At the true matching tilt the actual original covariance is U Σ Uᵀ. Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_covariance_transform :
    shearTrinomialCovariance 1 1 one_pos one_pos=
      shearTrinomialBasis*trinomialCovariance 1 1 one_pos one_pos*shearTrinomialBasis.transpose := by
  rw [shearTrinomial_center_covariance,shearTrinomial_transformed_covariance]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shearTrinomialBasis,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_center_det :
    (shearTrinomialCovariance 1 1 one_pos one_pos).det=4/27 := by
  rw [shearTrinomial_covariance_transform,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,shearTrinomialBasis_det,shearTrinomial_transformed_det]
  norm_num

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_center_saddle (m : ℕ) (hm : 0<m) :
    (shearTrinomialLattice.index:ℝ)*(shearTrinomialPolynomial.eval ![(1:ℝ),1])^(3*m)*
      (((1:ℝ)^m)⁻¹)*(((1:ℝ)^(3*m))⁻¹)/
      (2*Real.pi*((3*m:ℕ):ℝ)*Real.sqrt ((shearTrinomialCovariance 1 1 one_pos one_pos).det))=
      squareTrinomialCentralMain (3*m) := by
  have hn : 0<((3*m:ℕ):ℝ) := by exact_mod_cast (show 0<3*m by omega)
  have hs : Real.sqrt (27:ℝ)≠0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [shearTrinomialLattice_index,shearTrinomial_eval,shearTrinomial_center_det,
    squareTrinomialCentralMain]
  norm_num
  rw [show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  field_simp [hs,Real.pi_ne_zero,hn.ne']

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_central_coeff (m : ℕ) :
    shearTrinomialCoeff (3*m) m (3*m)=squareTrinomialCoeff (3*m) (2*m) (2*m) := by
  have hh : m+2*m=3*m := by omega
  calc
    _ = shearTrinomialCoeff (3*m) m (m+2*m) :=
      congrArg (shearTrinomialCoeff (3*m) m) hh.symm
    _ = trinomialCoeff (3*m) m m := shearTrinomialCoeff_transform (3*m) m m
    _ = _ := (squareTrinomialCoeff_even (3*m) m m).symm

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_central_uniform (m : ℕ) (hm : 0<m) :
    ∃ E : ℝ,shearTrinomialCoeff (3*m) m (3*m)=
      squareTrinomialCentralMain (3*m)*(1+E) ∧ |E|≤(5/3:ℝ)/((3*m:ℕ):ℝ) := by
  rw [shearTrinomial_central_coeff]
  exact squareTrinomial_central_uniform m hm

/-- Math Workspace anchor: h-3a05d3edf5d2d89d -/
theorem shearTrinomial_central_divisible (n : ℕ) (hn : 0<n) (hdiv : 3∣n) :
    ∃ E : ℝ,shearTrinomialCoeff n (n/3) n=
      squareTrinomialCentralMain n*(1+E) ∧ |E|≤(5/3:ℝ)/(n:ℝ) := by
  obtain ⟨m,rfl⟩:=hdiv
  have hm : 0<m := by omega
  rw [show 3*m/3=m by omega]
  exact shearTrinomial_central_uniform m hm

end
end MathLibrary.AnalyticCombinatorics
