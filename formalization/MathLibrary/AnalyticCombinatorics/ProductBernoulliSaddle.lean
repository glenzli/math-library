import MathLibrary.AnalyticCombinatorics.DiagonalBivariateSaddle
import Mathlib.GroupTheory.Index

namespace MathLibrary.AnalyticCombinatorics
open Finset Set MvPolynomial
open scoped Classical
noncomputable section

/-- The actual polynomial of two independent binary choices. Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliPolynomial : MvPolynomial (Fin 2) ℝ :=
  (1+X 0)*(1+X 1)

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliExponent_eq (i j k l : ℕ) :
    diagonalExponent i j=diagonalExponent k l ↔ i=k ∧ j=l := by
  constructor
  · intro h
    exact ⟨by simpa only [diagonalExponent_zero] using (congrArg (fun z : Fin 2→₀ℕ=>z 0) h),
      by simpa only [diagonalExponent_one] using (congrArg (fun z : Fin 2→₀ℕ=>z 1) h)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliFactor_pow (n : ℕ) (a : Fin 2) :
    (1+X a : MvPolynomial (Fin 2) ℝ)^n=∑ i∈range (n+1),
      monomial (Finsupp.single a i) (n.choose i:ℝ) := by
  rw [add_comm 1 (X a),add_pow]
  apply sum_congr rfl
  intro i hi
  simp only [one_pow,mul_one,X_pow_eq_monomial]
  rw [←C_eq_coe_nat,mul_comm,C_mul_monomial,mul_one]

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliPolynomial_pow (n : ℕ) :
    productBernoulliPolynomial^n=∑ i∈range (n+1),∑ j∈range (n+1),
      monomial (diagonalExponent i j) ((n.choose i:ℝ)*(n.choose j:ℝ)) := by
  rw [productBernoulliPolynomial,mul_pow,productBernoulliFactor_pow,
    productBernoulliFactor_pow,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [monomial_mul]
  rfl

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliCoeff (n k l : ℕ) : ℝ :=
  coeff (diagonalExponent k l) (productBernoulliPolynomial^n)

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliCoeff_exact (n k l : ℕ) :
    productBernoulliCoeff n k l=(n.choose k:ℝ)*(n.choose l:ℝ) := by
  rw [productBernoulliCoeff,productBernoulliPolynomial_pow,coeff_sum]
  simp_rw [coeff_sum,coeff_monomial,productBernoulliExponent_eq]
  calc
    _ = ∑ i∈range (n+1),if i=k then (n.choose i:ℝ)*(n.choose l:ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases hik : i=k
      · simp only [hik,true_and]
        by_cases hl : l≤n
        · simp [Finset.sum_ite_eq',Finset.mem_range,show l<n+1 by omega]
        · simp [Finset.sum_ite_eq',Finset.mem_range,show ¬l<n+1 by omega,
            Nat.choose_eq_zero_of_lt (by omega : n<l)]
      · simp [hik]
    _ = _ := by
      by_cases hk : k≤n
      · simp [Finset.sum_ite_eq',Finset.mem_range,show k<n+1 by omega]
      · simp [Finset.sum_ite_eq',Finset.mem_range,show ¬k<n+1 by omega,
          Nat.choose_eq_zero_of_lt (by omega : n<k)]

/-- The actual integer support, obtained from nonzero coefficients of P. Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliSupport : Set (ℤ×ℤ) :=
  {z | ∃ k l : ℕ,z=((k:ℤ),(l:ℤ)) ∧ productBernoulliCoeff 1 k l≠0}

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliSupport_zero : (0 : ℤ×ℤ)∈productBernoulliSupport := by
  refine ⟨0,0,rfl,?_⟩
  rw [productBernoulliCoeff_exact]
  norm_num

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliSupport_x : ((1:ℤ),0)∈productBernoulliSupport := by
  refine ⟨1,0,by norm_num,?_⟩
  rw [productBernoulliCoeff_exact]
  norm_num

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliSupport_y : ((0:ℤ),1)∈productBernoulliSupport := by
  refine ⟨0,1,by norm_num,?_⟩
  rw [productBernoulliCoeff_exact]
  norm_num

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliSupport_xy : ((1:ℤ),1)∈productBernoulliSupport := by
  refine ⟨1,1,by norm_num,?_⟩
  rw [productBernoulliCoeff_exact]
  norm_num

/-- Difference lattice based at the actual support point a=(0,0). Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliLattice : AddSubgroup (ℤ×ℤ) :=
  AddSubgroup.closure ((fun z:ℤ×ℤ=>z-0) '' productBernoulliSupport)

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliLattice_top :
    productBernoulliLattice=⊤ := by
  have hx : ((1:ℤ),0)∈productBernoulliLattice :=
    AddSubgroup.subset_closure ⟨((1:ℤ),0),productBernoulliSupport_x,sub_zero _⟩
  have hy : ((0:ℤ),1)∈productBernoulliLattice :=
    AddSubgroup.subset_closure ⟨((0:ℤ),1),productBernoulliSupport_y,sub_zero _⟩
  apply top_unique
  intro z _
  have hh := productBernoulliLattice.add_mem
    (productBernoulliLattice.zsmul_mem hx z.1)
    (productBernoulliLattice.zsmul_mem hy z.2)
  simpa using hh

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliLattice_index :
    productBernoulliLattice.index=1 := by
  rw [productBernoulliLattice_top,AddSubgroup.index_top]

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliAtom (r : ℝ) (i : Fin 2) : ℝ :=
  r^i.val/(1+r)

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliMass (r s : ℝ) (ij : Fin 2×Fin 2) : ℝ :=
  productBernoulliAtom r ij.1*productBernoulliAtom s ij.2

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_eval (r s : ℝ) :
    productBernoulliPolynomial.eval ![r,s]=(1+r)*(1+s) := by
  simp [productBernoulliPolynomial]

/-- Atom masses are exactly the positive-radius tilt of the actual P. Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliMass_actual (r s : ℝ) (ij : Fin 2×Fin 2) :
    productBernoulliMass r s ij=
      r^ij.1.val*s^ij.2.val/(productBernoulliPolynomial.eval ![r,s]) := by
  rw [productBernoulli_eval,productBernoulliMass,productBernoulliAtom,
    productBernoulliAtom,div_mul_div_comm]

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliAtom_sum (r : ℝ) (hr : 0<r) :
    ∑ i:Fin 2,productBernoulliAtom r i=1 := by
  rw [Fin.sum_univ_two]
  simp [productBernoulliAtom]
  field_simp [show 1+r≠0 by positivity]

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliMass_pos (r s : ℝ) (hr : 0<r) (hs : 0<s) (ij : Fin 2×Fin 2) :
    0<productBernoulliMass r s ij := by
  unfold productBernoulliMass productBernoulliAtom
  positivity

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliMass_sum (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    ∑ ij:Fin 2×Fin 2,productBernoulliMass r s ij=1 := by
  rw [Fintype.sum_prod_type]
  simp only [productBernoulliMass,←Finset.mul_sum,productBernoulliAtom_sum s hs,mul_one]
  exact productBernoulliAtom_sum r hr

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliPMF (r s : ℝ) (hr : 0<r) (hs : 0<s) : PMF (Fin 2×Fin 2) :=
  PMF.ofFintype (fun ij=>ENNReal.ofReal (productBernoulliMass r s ij)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg
      (fun ij _=>(productBernoulliMass_pos r s hr hs ij).le),
      productBernoulliMass_sum r s hr hs,ENNReal.ofReal_one])

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliPMF_mass (r s : ℝ) (hr : 0<r) (hs : 0<s) (ij : Fin 2×Fin 2) :
    (productBernoulliPMF r s hr hs ij).toReal=productBernoulliMass r s ij := by
  rw [productBernoulliPMF,PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (productBernoulliMass_pos r s hr hs ij).le]

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_marginal_x (r s : ℝ) (hr : 0<r) (hs : 0<s) (i : Fin 2) :
    ∑ j:Fin 2,(productBernoulliPMF r s hr hs (i,j)).toReal=productBernoulliAtom r i := by
  simp only [productBernoulliPMF_mass,productBernoulliMass,←Finset.mul_sum,
    productBernoulliAtom_sum s hs,mul_one]

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_marginal_y (r s : ℝ) (hr : 0<r) (hs : 0<s) (j : Fin 2) :
    ∑ i:Fin 2,(productBernoulliPMF r s hr hs (i,j)).toReal=productBernoulliAtom s j := by
  simp only [productBernoulliPMF_mass,productBernoulliMass,←Finset.sum_mul,
    productBernoulliAtom_sum r hr,one_mul]

/-- Exact factorization into actual marginal masses, hence independence. Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_independent (r s : ℝ) (hr : 0<r) (hs : 0<s) (i j : Fin 2) :
    (productBernoulliPMF r s hr hs (i,j)).toReal=
      (∑ b:Fin 2,(productBernoulliPMF r s hr hs (i,b)).toReal)*
      (∑ a:Fin 2,(productBernoulliPMF r s hr hs (a,j)).toReal) := by
  rw [productBernoulli_marginal_x,productBernoulli_marginal_y,
    productBernoulliPMF_mass]
  rfl

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliOutcome (ij : Fin 2×Fin 2) : Fin 2→ℝ :=
  ![(ij.1.val:ℝ),(ij.2.val:ℝ)]

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliMean (r s : ℝ) (hr : 0<r) (hs : 0<s) (i : Fin 2) : ℝ :=
  ∑ ij:Fin 2×Fin 2,(productBernoulliPMF r s hr hs ij).toReal*productBernoulliOutcome ij i

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliMean_exact (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    productBernoulliMean r s hr hs=![r/(1+r),s/(1+s)] := by
  funext i
  fin_cases i <;>
    simp [productBernoulliMean,productBernoulliPMF_mass,productBernoulliMass,
      productBernoulliAtom,productBernoulliOutcome,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    field_simp [show 1+r≠0 by positivity,show 1+s≠0 by positivity]

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliCovariance (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j=>
  ∑ ij:Fin 2×Fin 2,(productBernoulliPMF r s hr hs ij).toReal*
    (productBernoulliOutcome ij i-productBernoulliMean r s hr hs i)*
    (productBernoulliOutcome ij j-productBernoulliMean r s hr hs j)

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliCovariance_exact (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    productBernoulliCovariance r s hr hs=
      Matrix.diagonal ![r/(1+r)*(1-r/(1+r)),s/(1+s)*(1-s/(1+s))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [productBernoulliCovariance,productBernoulliMean_exact,productBernoulliPMF_mass,
      productBernoulliMass,productBernoulliAtom,productBernoulliOutcome,Fintype.sum_prod_type,
      Fin.sum_univ_two,Matrix.diagonal] <;>
    field_simp [show 1+r≠0 by positivity,show 1+s≠0 by positivity] <;> ring

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_radius_formula (n k : ℕ) (hk : 0<k) (hkn : k<n) :
    binomialInteriorRadius n k/(1+binomialInteriorRadius n k)=binomialInteriorP n k := by
  obtain ⟨hr,hm⟩ := binomialInterior_matching n k hk hkn
  rwa [bernoulliTilt_mean] at hm

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_matching (n k l : ℕ) (hk : 0<k) (hkn : k<n)
    (hl : 0<l) (hln : l<n) :
    productBernoulliMean (binomialInteriorRadius n k) (binomialInteriorRadius n l)
      (binomialInterior_matching n k hk hkn).1 (binomialInterior_matching n l hl hln).1 =
    ![binomialInteriorP n k,binomialInteriorP n l] := by
  rw [productBernoulliMean_exact,productBernoulli_radius_formula n k hk hkn,
    productBernoulli_radius_formula n l hl hln]


/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_matching_unique (n k l : ℕ) (hk : 0<k) (hkn : k<n)
    (hl : 0<l) (hln : l<n) (r s : ℝ) (hr : 0<r) (hs : 0<s)
    (hm : productBernoulliMean r s hr hs=![binomialInteriorP n k,binomialInteriorP n l]) :
    r=binomialInteriorRadius n k ∧ s=binomialInteriorRadius n l := by
  have hmx := congrFun hm 0
  have hmy := congrFun hm 1
  rw [productBernoulliMean_exact] at hmx hmy
  have hx : r/(1+r)=binomialInteriorP n k := by simpa using hmx
  have hy : s/(1+s)=binomialInteriorP n l := by simpa using hmy
  constructor
  · apply binomialInterior_matching_unique n k hk hkn r hr
    rw [bernoulliTilt_mean]
    exact hx
  · apply binomialInterior_matching_unique n l hl hln s hs
    rw [bernoulliTilt_mean]
    exact hy

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_matched_covariance (n k l : ℕ) (hk : 0<k) (hkn : k<n)
    (hl : 0<l) (hln : l<n) :
    productBernoulliCovariance (binomialInteriorRadius n k) (binomialInteriorRadius n l)
      (binomialInterior_matching n k hk hkn).1 (binomialInterior_matching n l hl hln).1 =
    Matrix.diagonal ![binomialInteriorP n k*binomialInteriorQ n k,
      binomialInteriorP n l*binomialInteriorQ n l] := by
  rw [productBernoulliCovariance_exact,productBernoulli_radius_formula n k hk hkn,
    productBernoulli_radius_formula n l hl hln,binomialInteriorQ,binomialInteriorQ]

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_matched_det (n k l : ℕ) (hk : 0<k) (hkn : k<n)
    (hl : 0<l) (hln : l<n) :
    (productBernoulliCovariance (binomialInteriorRadius n k) (binomialInteriorRadius n l)
      (binomialInterior_matching n k hk hkn).1 (binomialInterior_matching n l hl hln).1).det =
    binomialInteriorP n k*binomialInteriorQ n k*binomialInteriorP n l*binomialInteriorQ n l := by
  rw [productBernoulli_matched_covariance n k l hk hkn hl hln,Matrix.det_fin_two]
  simp [Matrix.diagonal]
  ring

/-- Full-rank two-dimensional saddle main term written explicitly as in the solution. Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliSaddleMain (n k l : ℕ) : ℝ :=
  ((binomialInteriorP n k)^k)⁻¹*((binomialInteriorQ n k)^(n-k))⁻¹*
  ((binomialInteriorP n l)^l)⁻¹*((binomialInteriorQ n l)^(n-l))⁻¹/
    (2*Real.pi*(n:ℝ)*Real.sqrt (binomialInteriorP n k*binomialInteriorQ n k*
      binomialInteriorP n l*binomialInteriorQ n l))

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliMain_mul (n k l : ℕ) (hk : 0<k) (hkn : k<n)
    (hl : 0<l) (hln : l<n) :
    productBernoulliSaddleMain n k l=binomialInteriorMain n k*binomialInteriorMain n l := by
  obtain ⟨hp,hp'⟩ := binomialInterior_pq_pos n k hk hkn
  obtain ⟨hq,hq'⟩ := binomialInterior_pq_pos n l hl hln
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hfac : 0≤2*Real.pi*(n:ℝ) := by positivity
  have ha : 0≤2*Real.pi*(n:ℝ)*binomialInteriorP n k*binomialInteriorQ n k := by positivity
  have hden : Real.sqrt (2*Real.pi*(n:ℝ)*binomialInteriorP n k*binomialInteriorQ n k)*
      Real.sqrt (2*Real.pi*(n:ℝ)*binomialInteriorP n l*binomialInteriorQ n l)=
      2*Real.pi*(n:ℝ)*Real.sqrt (binomialInteriorP n k*binomialInteriorQ n k*
        binomialInteriorP n l*binomialInteriorQ n l) := by
    rw [←Real.sqrt_mul ha]
    rw [show (2*Real.pi*(n:ℝ)*binomialInteriorP n k*binomialInteriorQ n k)*
        (2*Real.pi*(n:ℝ)*binomialInteriorP n l*binomialInteriorQ n l)=
        (2*Real.pi*(n:ℝ))^2*(binomialInteriorP n k*binomialInteriorQ n k*
          binomialInteriorP n l*binomialInteriorQ n l) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hfac]
  rw [productBernoulliSaddleMain,binomialInteriorMain_written,
    binomialInteriorMain_written,div_mul_div_comm,hden]
  ring

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulliMain_saddle (n k l : ℕ) (hk : 0<k) (hkn : k<n)
    (hl : 0<l) (hln : l<n) :
    (productBernoulliLattice.index:ℝ)*
      (productBernoulliPolynomial.eval ![binomialInteriorRadius n k,binomialInteriorRadius n l])^n*
      ((binomialInteriorRadius n k)^k)⁻¹*((binomialInteriorRadius n l)^l)⁻¹/
      (2*Real.pi*(n:ℝ)*Real.sqrt ((productBernoulliCovariance
        (binomialInteriorRadius n k) (binomialInteriorRadius n l)
        (binomialInterior_matching n k hk hkn).1 (binomialInterior_matching n l hl hln).1).det)) =
    productBernoulliSaddleMain n k l := by
  rw [productBernoulliLattice_index,Nat.cast_one,one_mul,productBernoulli_eval,
    productBernoulli_matched_det n k l hk hkn hl hln,productBernoulliMain_mul n k l hk hkn hl hln,
    ←binomialInterior_saddleMain_exact n k hk hkn,←binomialInterior_saddleMain_exact n l hl hln,
    bernoulliTilt_eval,bernoulliTilt_eval,binomialInterior_variance n k hk hkn,
    binomialInterior_variance n l hl hln,mul_pow,div_mul_div_comm]
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hp,hp'⟩ := binomialInterior_pq_pos n k hk hkn
  obtain ⟨hq,hq'⟩ := binomialInterior_pq_pos n l hl hln
  rw [←Real.sqrt_mul (show 0≤2*Real.pi*(n:ℝ)*
      (binomialInteriorP n k*binomialInteriorQ n k) by positivity)]
  rw [show (2*Real.pi*(n:ℝ)*(binomialInteriorP n k*binomialInteriorQ n k))*
      (2*Real.pi*(n:ℝ)*(binomialInteriorP n l*binomialInteriorQ n l))=
      (2*Real.pi*(n:ℝ))^2*(binomialInteriorP n k*binomialInteriorQ n k*
        binomialInteriorP n l*binomialInteriorQ n l) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
def productBernoulliErrorConstant (eps : ℝ) : ℝ :=
  let C:=2*((1+2/eps)/12)
  2*C+C*C

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_uniform_error (eps : ℝ) (heps : 0<eps) (n k l : ℕ)
    (hk : 0<k) (hkn : k<n) (hl : 0<l) (hln : l<n)
    (hp : eps≤binomialInteriorP n k) (hp' : eps≤binomialInteriorQ n k)
    (hq : eps≤binomialInteriorP n l) (hq' : eps≤binomialInteriorQ n l) :
    ∃ E : ℝ,productBernoulliCoeff n k l=productBernoulliSaddleMain n k l*(1+E) ∧
      |E|≤productBernoulliErrorConstant eps/(n:ℝ) := by
  let C : ℝ:=2*((1+2/eps)/12)
  have hC : 0≤C := by dsimp [C]; positivity
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  obtain ⟨E1,h1,hb1⟩:=binomialInterior_uniform_factorization eps heps n k hk hkn hp hp'
  obtain ⟨E2,h2,hb2⟩:=binomialInterior_uniform_factorization eps heps n l hl hln hq hq'
  change |E1|≤C/(n:ℝ) at hb1
  change |E2|≤C/(n:ℝ) at hb2
  refine ⟨E1+E2+E1*E2,?_,?_⟩
  · rw [productBernoulliCoeff_exact,←binomialInteriorActual_choose,←binomialInteriorActual_choose,
      productBernoulliMain_mul n k l hk hkn hl hln,h1,h2]
    ring
  · have hCn : 0≤C/(n:ℝ) := by positivity
    have hc : C/(n:ℝ)≤C := by
      rw [div_le_iff₀ hn]
      nlinarith
    have habs : |E1*E2|≤(C/(n:ℝ))*C := by
      rw [abs_mul]
      exact mul_le_mul hb1 (hb2.trans hc) (abs_nonneg _) hCn
    calc
      _ ≤ |E1+E2|+|E1*E2| := abs_add_le _ _
      _ ≤ (|E1|+|E2|)+|E1*E2| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (C/(n:ℝ)+C/(n:ℝ))+(C/(n:ℝ))*C := by linarith
      _ = _ := by dsimp [productBernoulliErrorConstant,C]; ring

/-- A fixed compact set in the open square keeps all four Bernoulli probabilities uniformly positive. Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_compact_bounds (K : Set (ℝ×ℝ)) (hK : IsCompact K)
    (hInt : ∀ z∈K,0<z.1 ∧ z.1<1 ∧ 0<z.2 ∧ z.2<1) :
    ∃ eps : ℝ,0<eps ∧ ∀ z∈K,eps≤z.1 ∧ eps≤1-z.1 ∧ eps≤z.2 ∧ eps≤1-z.2 := by
  by_cases hne : K.Nonempty
  · let f : ℝ×ℝ→ℝ := fun z=>min (min z.1 (1-z.1)) (min z.2 (1-z.2))
    have hf : Continuous f :=
      (continuous_fst.min (continuous_const.sub continuous_fst)).min
        (continuous_snd.min (continuous_const.sub continuous_snd))
    obtain ⟨z,hz,hmin⟩:=hK.exists_isMinOn hne hf.continuousOn
    have hi:=hInt z hz
    have hfpos : 0<f z := by
      dsimp [f]
      exact lt_min (lt_min hi.1 (sub_pos.mpr hi.2.1))
        (lt_min hi.2.2.1 (sub_pos.mpr hi.2.2.2))
    refine ⟨f z,hfpos,?_⟩
    intro w hw
    have hfw : f z≤f w := hmin hw
    change f z≤min (min w.1 (1-w.1)) (min w.2 (1-w.2)) at hfw
    exact ⟨(hfw.trans (min_le_left _ _)).trans (min_le_left _ _),
      (hfw.trans (min_le_left _ _)).trans (min_le_right _ _),
      (hfw.trans (min_le_right _ _)).trans (min_le_left _ _),
      (hfw.trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  · refine ⟨1,one_pos,?_⟩
    intro w hw
    exact False.elim (hne ⟨w,hw⟩)

/-- Math Workspace anchor: h-01f15a9e446e8725 -/
theorem productBernoulli_uniform_compact (K : Set (ℝ×ℝ)) (hK : IsCompact K)
    (hInt : ∀ z∈K,0<z.1 ∧ z.1<1 ∧ 0<z.2 ∧ z.2<1) :
    ∃ C : ℝ,0<C ∧ ∀ n k l : ℕ,0<k → k<n → 0<l → l<n →
      (binomialInteriorP n k,binomialInteriorP n l)∈K →
      ∃ E : ℝ,productBernoulliCoeff n k l=productBernoulliSaddleMain n k l*(1+E) ∧
        |E|≤C/(n:ℝ) := by
  obtain ⟨eps,heps,hbounds⟩:=productBernoulli_compact_bounds K hK hInt
  refine ⟨productBernoulliErrorConstant eps,by unfold productBernoulliErrorConstant; positivity,?_⟩
  intro n k l hk hkn hl hln hm
  have hb:=hbounds _ hm
  exact productBernoulli_uniform_error eps heps n k l hk hkn hl hln hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

end
end MathLibrary.AnalyticCombinatorics
