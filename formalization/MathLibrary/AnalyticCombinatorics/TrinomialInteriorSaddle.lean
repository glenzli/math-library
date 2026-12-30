import MathLibrary.AnalyticCombinatorics.ProductBernoulliSaddle

namespace MathLibrary.AnalyticCombinatorics
open Finset Set MvPolynomial
open scoped Classical
noncomputable section

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialPolynomial : MvPolynomial (Fin 2) ℝ := 1+X 0+X 1

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialPolynomial_pow (n : ℕ) :
    trinomialPolynomial^n=∑ i∈range (n+1),∑ j∈range (n-i+1),
      monomial (diagonalExponent i j) ((n.choose i:ℝ)*((n-i).choose j:ℝ)) := by
  rw [trinomialPolynomial,show (1+X 0+X 1 : MvPolynomial (Fin 2) ℝ)=X 0+(1+X 1) by ring,
    add_pow]
  apply sum_congr rfl
  intro i hi
  rw [productBernoulliFactor_pow,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [X_pow_eq_monomial,monomial_mul,one_mul,←C_eq_coe_nat,mul_comm,C_mul_monomial]
  simp only [diagonalExponent]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialCoeff (n k l : ℕ) : ℝ :=
  coeff (diagonalExponent k l) (trinomialPolynomial^n)

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialCoeff_exact (n k l : ℕ) :
    trinomialCoeff n k l=(n.choose k:ℝ)*((n-k).choose l:ℝ) := by
  rw [trinomialCoeff,trinomialPolynomial_pow,coeff_sum]
  simp_rw [coeff_sum,coeff_monomial,productBernoulliExponent_eq]
  calc
    _ = ∑ i∈range (n+1),if i=k then (n.choose i:ℝ)*((n-i).choose l:ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases hik : i=k
      · subst i
        simp only [true_and]
        by_cases hl : l≤n-k
        · simp [Finset.sum_ite_eq',Finset.mem_range,show l<n-k+1 by omega]
        · simp [Finset.sum_ite_eq',Finset.mem_range,show ¬l<n-k+1 by omega,
            Nat.choose_eq_zero_of_lt (by omega : n-k<l)]
      · simp [hik]
    _ = _ := by
      by_cases hk : k≤n
      · simp [Finset.sum_ite_eq',Finset.mem_range,show k<n+1 by omega]
      · simp [Finset.sum_ite_eq',Finset.mem_range,show ¬k<n+1 by omega,
          Nat.choose_eq_zero_of_lt (by omega : n<k)]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialCoeff_nonzero (n k l : ℕ) :
    trinomialCoeff n k l≠0 ↔ k+l≤n := by
  rw [trinomialCoeff_exact]
  constructor
  · intro h
    by_contra! hn
    by_cases hk : k≤n
    · rw [Nat.choose_eq_zero_of_lt (by omega : n-k<l),Nat.cast_zero,mul_zero] at h
      contradiction
    · rw [Nat.choose_eq_zero_of_lt (by omega : n<k),Nat.cast_zero,zero_mul] at h
      contradiction
  · intro h
    exact mul_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega : k≤n)).ne')
      (by exact_mod_cast (Nat.choose_pos (by omega : l≤n-k)).ne')

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialCoeff_factorial (n k l : ℕ) (h : k+l≤n) :
    trinomialCoeff n k l=(n.factorial:ℝ)/((k.factorial:ℝ)*(l.factorial:ℝ)*((n-k-l).factorial:ℝ)) := by
  rw [trinomialCoeff_exact,binomialInterior_choose_factorial n k (by omega),
    binomialInterior_choose_factorial (n-k) l (by omega)]
  have h1 : (k.factorial:ℝ)≠0 := by positivity
  have h2 : ((n-k).factorial:ℝ)≠0 := by positivity
  have h3 : (l.factorial:ℝ)≠0 := by positivity
  have h4 : ((n-k-l).factorial:ℝ)≠0 := by positivity
  field_simp [h1,h2,h3,h4]

/-- The support determined by actual coefficients of the single polynomial. Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialSupport : Set (ℤ×ℤ) :=
  {z | ∃ k l : ℕ,z=((k:ℤ),(l:ℤ)) ∧ trinomialCoeff 1 k l≠0}

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialSupport_exact :
    trinomialSupport={((0:ℤ),0),((1:ℤ),0),((0:ℤ),1)} := by
  ext z
  constructor
  · rintro ⟨k,l,rfl,h⟩
    have hk := (trinomialCoeff_nonzero 1 k l).mp h
    have hh : (k=0 ∧ l=0) ∨ (k=1 ∧ l=0) ∨ (k=0 ∧ l=1) := by omega
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl)
    · refine ⟨0,0,by norm_num,(trinomialCoeff_nonzero 1 0 0).mpr (by omega)⟩
    · refine ⟨1,0,by norm_num,(trinomialCoeff_nonzero 1 1 0).mpr (by omega)⟩
    · refine ⟨0,1,by norm_num,(trinomialCoeff_nonzero 1 0 1).mpr (by omega)⟩

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialLattice : AddSubgroup (ℤ×ℤ) :=
  AddSubgroup.closure ((fun z:ℤ×ℤ=>z-0) '' trinomialSupport)

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialLattice_top : trinomialLattice=⊤ := by
  have hx : ((1:ℤ),0)∈trinomialLattice :=
    AddSubgroup.subset_closure ⟨((1:ℤ),0),by rw [trinomialSupport_exact]; simp,sub_zero _⟩
  have hy : ((0:ℤ),1)∈trinomialLattice :=
    AddSubgroup.subset_closure ⟨((0:ℤ),1),by rw [trinomialSupport_exact]; simp,sub_zero _⟩
  apply top_unique
  intro z _
  have hh:=trinomialLattice.add_mem (trinomialLattice.zsmul_mem hx z.1)
    (trinomialLattice.zsmul_mem hy z.2)
  simpa using hh

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialLattice_index : trinomialLattice.index=1 := by
  rw [trinomialLattice_top,AddSubgroup.index_top]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialPolynomial_eval (r s : ℝ) :
    trinomialPolynomial.eval ![r,s]=1+r+s := by simp [trinomialPolynomial]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialOutcome (i : Fin 3) : Fin 2→ℝ :=
  ![![(0:ℝ),0],![1,0],![0,1]] i

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialOutcome_exclusive (i : Fin 3) :
    trinomialOutcome i 0*trinomialOutcome i 1=0 := by
  fin_cases i <;> norm_num [trinomialOutcome]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialMass (r s : ℝ) (i : Fin 3) : ℝ :=
  ![(1:ℝ),r,s] i/(trinomialPolynomial.eval ![r,s])

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialMass_pos (r s : ℝ) (hr : 0<r) (hs : 0<s) (i : Fin 3) :
    0<trinomialMass r s i := by
  fin_cases i <;> simp [trinomialMass,trinomialPolynomial_eval] <;> positivity

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialMass_sum (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    ∑ i:Fin 3,trinomialMass r s i=1 := by
  simp [Fin.sum_univ_three,trinomialMass,trinomialPolynomial_eval]
  field_simp [show 1+r+s≠0 by positivity]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialPMF (r s : ℝ) (hr : 0<r) (hs : 0<s) : PMF (Fin 3) :=
  PMF.ofFintype (fun i=>ENNReal.ofReal (trinomialMass r s i)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>(trinomialMass_pos r s hr hs i).le),
      trinomialMass_sum r s hr hs,ENNReal.ofReal_one])

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialPMF_mass (r s : ℝ) (hr : 0<r) (hs : 0<s) (i : Fin 3) :
    (trinomialPMF r s hr hs i).toReal=trinomialMass r s i := by
  rw [trinomialPMF,PMF.ofFintype_apply,ENNReal.toReal_ofReal (trinomialMass_pos r s hr hs i).le]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialMean (r s : ℝ) (hr : 0<r) (hs : 0<s) (j : Fin 2) : ℝ :=
  ∑ i:Fin 3,(trinomialPMF r s hr hs i).toReal*trinomialOutcome i j

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialMean_exact (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    trinomialMean r s hr hs=![r/(1+r+s),s/(1+r+s)] := by
  funext j
  fin_cases j <;> simp [trinomialMean,trinomialPMF_mass,trinomialOutcome,
    trinomialMass,trinomialPolynomial_eval,Fin.sum_univ_three]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialCovariance (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    Matrix (Fin 2) (Fin 2) ℝ := fun a b=>
  ∑ i:Fin 3,(trinomialPMF r s hr hs i).toReal*
    (trinomialOutcome i a-trinomialMean r s hr hs a)*
    (trinomialOutcome i b-trinomialMean r s hr hs b)

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialCovariance_exact (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    trinomialCovariance r s hr hs=
      let a:=r/(1+r+s)
      let b:=s/(1+r+s)
      !![a*(1-a),-a*b; -a*b,b*(1-b)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trinomialCovariance,trinomialMean_exact,trinomialPMF_mass,trinomialMass,
      trinomialOutcome,trinomialPolynomial_eval,Fin.sum_univ_three] <;>
    field_simp [show 1+r+s≠0 by positivity] <;> ring

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialAlpha (n k : ℕ) : ℝ := binomialInteriorP n k
/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialBeta (n l : ℕ) : ℝ := binomialInteriorP n l
/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialGamma (n k l : ℕ) : ℝ := ((n-k-l:ℕ):ℝ)/(n:ℝ)

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialGamma_eq (n k l : ℕ) (hn : 0<n) (hkl : k+l≤n) :
    trinomialGamma n k l=1-trinomialAlpha n k-trinomialBeta n l := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold trinomialGamma trinomialAlpha trinomialBeta binomialInteriorP
  rw [Nat.cast_sub (by omega : l≤n-k),Nat.cast_sub (by omega : k≤n)]
  field_simp [hnR]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialInterior_pos (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    0<trinomialAlpha n k ∧ 0<trinomialBeta n l ∧ 0<trinomialGamma n k l := by
  have hn : 0<n := by omega
  have hrem : 0<n-k-l := by omega
  unfold trinomialAlpha trinomialBeta trinomialGamma binomialInteriorP
  exact ⟨by positivity,by positivity,by positivity⟩

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialRadiusX (n k l : ℕ) : ℝ := trinomialAlpha n k/trinomialGamma n k l
/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialRadiusY (n k l : ℕ) : ℝ := trinomialBeta n l/trinomialGamma n k l

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialRadiusX_pos (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    0<trinomialRadiusX n k l := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  exact div_pos ha hg

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialRadiusY_pos (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    0<trinomialRadiusY n k l := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  exact div_pos hb hg

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialRadius_sum (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    1+trinomialRadiusX n k l+trinomialRadiusY n k l=(trinomialGamma n k l)⁻¹ := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  have he:=trinomialGamma_eq n k l (by omega) hkl.le
  unfold trinomialRadiusX trinomialRadiusY
  field_simp [hg.ne']
  linarith

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_matching (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    trinomialMean (trinomialRadiusX n k l) (trinomialRadiusY n k l)
      (trinomialRadiusX_pos n k l hk hl hkl) (trinomialRadiusY_pos n k l hk hl hkl)=
      ![trinomialAlpha n k,trinomialBeta n l] := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  rw [trinomialMean_exact,trinomialRadius_sum n k l hk hl hkl]
  unfold trinomialRadiusX trinomialRadiusY
  simp [div_eq_mul_inv,hg.ne']

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_matching_unique (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n)
    (r s : ℝ) (hr : 0<r) (hs : 0<s)
    (hm : trinomialMean r s hr hs=![trinomialAlpha n k,trinomialBeta n l]) :
    r=trinomialRadiusX n k l ∧ s=trinomialRadiusY n k l := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  have he:=trinomialGamma_eq n k l (by omega) hkl.le
  have hx:=congrFun hm 0
  have hy:=congrFun hm 1
  rw [trinomialMean_exact] at hx hy
  change r/(1+r+s)=trinomialAlpha n k at hx
  change s/(1+r+s)=trinomialBeta n l at hy
  have hsum : 0<1+r+s := by positivity
  have hgamma : trinomialGamma n k l=(1+r+s)⁻¹ := by
    rw [he,←hx,←hy]
    field_simp [hsum.ne']
    ring
  constructor
  · rw [trinomialRadiusX,←hx,hgamma]
    field_simp [hsum.ne']
  · rw [trinomialRadiusY,←hy,hgamma]
    field_simp [hsum.ne']

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_matched_mass (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n)
    (i : Fin 3) :
    (trinomialPMF (trinomialRadiusX n k l) (trinomialRadiusY n k l)
      (trinomialRadiusX_pos n k l hk hl hkl) (trinomialRadiusY_pos n k l hk hl hkl) i).toReal =
      ![trinomialGamma n k l,trinomialAlpha n k,trinomialBeta n l] i := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  rw [trinomialPMF_mass,trinomialMass,trinomialPolynomial_eval,trinomialRadius_sum n k l hk hl hkl]
  fin_cases i <;> simp [trinomialRadiusX,trinomialRadiusY,div_eq_mul_inv,hg.ne']

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_matched_covariance (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    trinomialCovariance (trinomialRadiusX n k l) (trinomialRadiusY n k l)
      (trinomialRadiusX_pos n k l hk hl hkl) (trinomialRadiusY_pos n k l hk hl hkl)=
      let a:=trinomialAlpha n k
      let b:=trinomialBeta n l
      !![a*(1-a),-a*b; -a*b,b*(1-b)] := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  rw [trinomialCovariance_exact,trinomialRadius_sum n k l hk hl hkl]
  simp [trinomialRadiusX,trinomialRadiusY,div_eq_mul_inv,hg.ne']

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_matched_negative (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    trinomialCovariance (trinomialRadiusX n k l) (trinomialRadiusY n k l)
      (trinomialRadiusX_pos n k l hk hl hkl) (trinomialRadiusY_pos n k l hk hl hkl) 0 1 <0 := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  rw [trinomial_matched_covariance n k l hk hl hkl]
  change -trinomialAlpha n k*trinomialBeta n l<0
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hb

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_matched_det (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    (trinomialCovariance (trinomialRadiusX n k l) (trinomialRadiusY n k l)
      (trinomialRadiusX_pos n k l hk hl hkl) (trinomialRadiusY_pos n k l hk hl hkl)).det=
      trinomialAlpha n k*trinomialBeta n l*trinomialGamma n k l := by
  rw [trinomial_matched_covariance n k l hk hl hkl,Matrix.det_fin_two,
    trinomialGamma_eq n k l (by omega) hkl.le]
  simp
  ring


/-- Actual correlation coefficient for the finite joint law. Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialCorrelation (r s : ℝ) (hr : 0<r) (hs : 0<s) : ℝ :=
  let cov:=trinomialCovariance r s hr hs
  cov 0 1/Real.sqrt (cov 0 0*cov 1 1)

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_matched_correlation_negative (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    trinomialCorrelation (trinomialRadiusX n k l) (trinomialRadiusY n k l)
      (trinomialRadiusX_pos n k l hk hl hkl) (trinomialRadiusY_pos n k l hk hl hkl)<0 := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  have he:=trinomialGamma_eq n k l (by omega) hkl.le
  have ha' : 0<1-trinomialAlpha n k := by linarith
  have hb' : 0<1-trinomialBeta n l := by linarith
  unfold trinomialCorrelation
  rw [trinomial_matched_covariance n k l hk hl hkl]
  change -(trinomialAlpha n k)*trinomialBeta n l/
    Real.sqrt ((trinomialAlpha n k*(1-trinomialAlpha n k))*
      (trinomialBeta n l*(1-trinomialBeta n l)))<0
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hb)
    (by positivity)

/-- The original explicit leading term. Math Workspace anchor: h-d2d5c849f3f90a15 -/
def trinomialMain (n k l : ℕ) : ℝ :=
  ((trinomialAlpha n k)^k*(trinomialBeta n l)^l*(trinomialGamma n k l)^(n-k-l)*
    (2*Real.pi*(n:ℝ)*Real.sqrt (trinomialAlpha n k*trinomialBeta n l*trinomialGamma n k l)))⁻¹

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialMain_written (n k l : ℕ) :
    trinomialMain n k l=
      ((trinomialGamma n k l)^(n-k-l))⁻¹*((trinomialAlpha n k)^k)⁻¹*
      ((trinomialBeta n l)^l)⁻¹/
      (2*Real.pi*(n:ℝ)*Real.sqrt (trinomialAlpha n k*trinomialBeta n l*trinomialGamma n k l)) := by
  unfold trinomialMain
  simp [div_eq_mul_inv]
  ring

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialMain_pos (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    0<trinomialMain n k l := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  unfold trinomialMain
  positivity

/-- The literal tilted two-dimensional saddle factor gives the explicit main term. Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomialMain_saddle (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    (trinomialLattice.index:ℝ)*
      (trinomialPolynomial.eval ![trinomialRadiusX n k l,trinomialRadiusY n k l])^n*
      ((trinomialRadiusX n k l)^k)⁻¹*((trinomialRadiusY n k l)^l)⁻¹/
      (2*Real.pi*(n:ℝ)*Real.sqrt ((trinomialCovariance (trinomialRadiusX n k l)
        (trinomialRadiusY n k l) (trinomialRadiusX_pos n k l hk hl hkl)
        (trinomialRadiusY_pos n k l hk hl hkl)).det))=
      trinomialMain n k l := by
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [trinomialLattice_index,Nat.cast_one,one_mul,trinomialPolynomial_eval,
    trinomialRadius_sum n k l hk hl hkl,trinomial_matched_det n k l hk hl hkl,
    trinomialMain_written]
  unfold trinomialRadiusX trinomialRadiusY
  rw [inv_pow,div_pow,div_pow,inv_div,inv_div]
  have hsplit : n=k+l+(n-k-l) := by omega
  have hpow : (trinomialGamma n k l)^n=(trinomialGamma n k l)^k*
      (trinomialGamma n k l)^l*(trinomialGamma n k l)^(n-k-l) := by
    calc
      _ = (trinomialGamma n k l)^(k+l+(n-k-l)) := congrArg
        (fun j : ℕ=>(trinomialGamma n k l)^j) hsplit
      _ = _ := by rw [pow_add,pow_add]
  rw [hpow]
  have hA : (trinomialAlpha n k)^k≠0 := pow_ne_zero _ ha.ne'
  have hB : (trinomialBeta n l)^l≠0 := pow_ne_zero _ hb.ne'
  have hG1 : (trinomialGamma n k l)^k≠0 := pow_ne_zero _ hg.ne'
  have hG2 : (trinomialGamma n k l)^l≠0 := pow_ne_zero _ hg.ne'
  have hG3 : (trinomialGamma n k l)^(n-k-l)≠0 := pow_ne_zero _ hg.ne'
  have hD : 2*Real.pi*(n:ℝ)*Real.sqrt (trinomialAlpha n k*trinomialBeta n l*
      trinomialGamma n k l)≠0 := by positivity
  field_simp [hA,hB,hG1,hG2,hG3,hD]

/-- Exact log relative error obtained from the factorial coefficient, not by
assuming the multivariate theorem. Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_log_ratio (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    Real.log (trinomialCoeff n k l/trinomialMain n k l)=
      stirlingLogGap n-stirlingLogGap k-stirlingLogGap l-stirlingLogGap (n-k-l) := by
  have hn : 0<n := by omega
  have hm : 0<n-k-l := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hlR : 0<(l:ℝ) := by exact_mod_cast hl
  have hmR : 0<((n-k-l:ℕ):ℝ) := by exact_mod_cast hm
  have hsplit : (n:ℝ)=(k:ℝ)+(l:ℝ)+((n-k-l:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : l≤n-k),Nat.cast_sub (by omega : k≤n)]
    ring
  obtain ⟨ha,hb,hg⟩:=trinomialInterior_pos n k l hk hl hkl
  have hc : 0<trinomialCoeff n k l := by rw [trinomialCoeff_factorial n k l hkl.le]; positivity
  have hmain:=trinomialMain_pos n k l hk hl hkl
  rw [Real.log_div hc.ne' hmain.ne',trinomialCoeff_factorial n k l hkl.le,
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),stirlingLogGap_formula n hn,
    stirlingLogGap_formula k hk,stirlingLogGap_formula l hl,stirlingLogGap_formula (n-k-l) hm]
  unfold trinomialMain
  have hvar : 0<trinomialAlpha n k*trinomialBeta n l*trinomialGamma n k l := by positivity
  rw [Real.log_inv,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hnR.ne',
    Real.log_mul (by norm_num) Real.pi_ne_zero,Real.log_sqrt hvar.le,
    Real.log_mul (by positivity) hg.ne',Real.log_mul ha.ne' hb.ne']
  have haLog : Real.log (trinomialAlpha n k)=Real.log (k:ℝ)-Real.log (n:ℝ) := by
    unfold trinomialAlpha binomialInteriorP
    rw [Real.log_div hkR.ne' hnR.ne']
  have hbLog : Real.log (trinomialBeta n l)=Real.log (l:ℝ)-Real.log (n:ℝ) := by
    unfold trinomialBeta binomialInteriorP
    rw [Real.log_div hlR.ne' hnR.ne']
  have hgLog : Real.log (trinomialGamma n k l)=Real.log ((n-k-l:ℕ):ℝ)-Real.log (n:ℝ) := by
    unfold trinomialGamma
    rw [Real.log_div hmR.ne' hnR.ne']
  rw [haLog,hbLog,hgLog,hsplit]
  ring

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_ratio_exp (n k l : ℕ) (hk : 0<k) (hl : 0<l) (hkl : k+l<n) :
    trinomialCoeff n k l/trinomialMain n k l=
      Real.exp (stirlingLogGap n-stirlingLogGap k-stirlingLogGap l-stirlingLogGap (n-k-l)) := by
  have hc : 0<trinomialCoeff n k l := by rw [trinomialCoeff_factorial n k l hkl.le]; positivity
  rw [←trinomial_log_ratio n k l hk hl hkl,Real.exp_log (div_pos hc
    (trinomialMain_pos n k l hk hl hkl))]

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_uniform_error (eps : ℝ) (heps : 0<eps) (n k l : ℕ)
    (hk : 0<k) (hl : 0<l) (hkl : k+l<n)
    (ha : eps≤trinomialAlpha n k) (hb : eps≤trinomialBeta n l)
    (hg : eps≤trinomialGamma n k l) :
    |trinomialCoeff n k l/trinomialMain n k l-1|≤(2*((1+3/eps)/12))/(n:ℝ) := by
  have hn : 0<n := by omega
  have hm : 0<n-k-l := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hlR : 0<(l:ℝ) := by exact_mod_cast hl
  have hmR : 0<((n-k-l:ℕ):ℝ) := by exact_mod_cast hm
  have hak : eps*(n:ℝ)≤(k:ℝ) := by
    unfold trinomialAlpha binomialInteriorP at ha
    exact (le_div_iff₀ hnR).mp ha
  have hbl : eps*(n:ℝ)≤(l:ℝ) := by
    unfold trinomialBeta binomialInteriorP at hb
    exact (le_div_iff₀ hnR).mp hb
  have hgm : eps*(n:ℝ)≤((n-k-l:ℕ):ℝ) := by
    unfold trinomialGamma at hg
    exact (le_div_iff₀ hnR).mp hg
  let d:=stirlingLogGap n-stirlingLogGap k-stirlingLogGap l-stirlingLogGap (n-k-l)
  have h0:=stirlingLogGap_nonneg n hn
  have h1:=stirlingLogGap_nonneg k hk
  have h2:=stirlingLogGap_nonneg l hl
  have h3:=stirlingLogGap_nonneg (n-k-l) hm
  have h0u:=stirlingLogGap_upper n hn
  have h1u:=stirlingLogGap_upper k hk
  have h2u:=stirlingLogGap_upper l hl
  have h3u:=stirlingLogGap_upper (n-k-l) hm
  have hd : |d|≤1/(12*(n:ℝ))+1/(12*(k:ℝ))+1/(12*(l:ℝ))+1/(12*((n-k-l:ℕ):ℝ)) := by
    apply abs_le.mpr
    dsimp [d]
    constructor <;> linarith
  have hsmall (j : ℕ) (hj : 0<j) : (1:ℝ)/(12*(j:ℝ))≤1/12 := by
    have hjR : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hd1 : |d|≤1 := by
    have hnn:=hsmall n hn
    have hkk:=hsmall k hk
    have hll:=hsmall l hl
    have hmm:=hsmall (n-k-l) hm
    linarith
  rw [trinomial_ratio_exp n k l hk hl hkl]
  change |Real.exp d-1|≤_
  apply (Real.abs_exp_sub_one_le hd1).trans
  have hup (j : ℝ) (hj : eps*(n:ℝ)≤j) :
      (1:ℝ)/(12*j)≤1/(12*(eps*(n:ℝ))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    _ ≤ 2*(1/(12*(n:ℝ))+1/(12*(eps*(n:ℝ)))+1/(12*(eps*(n:ℝ)))+
        1/(12*(eps*(n:ℝ)))) := by linarith [hup k hak,hup l hbl,hup _ hgm]
    _ = _ := by field_simp [heps.ne',hnR.ne']; ring

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_uniform_factorization (eps : ℝ) (heps : 0<eps) (n k l : ℕ)
    (hk : 0<k) (hl : 0<l) (hkl : k+l<n)
    (ha : eps≤trinomialAlpha n k) (hb : eps≤trinomialBeta n l)
    (hg : eps≤trinomialGamma n k l) :
    ∃ E : ℝ,trinomialCoeff n k l=trinomialMain n k l*(1+E) ∧
      |E|≤(2*((1+3/eps)/12))/(n:ℝ) := by
  refine ⟨trinomialCoeff n k l/trinomialMain n k l-1,?_,
    trinomial_uniform_error eps heps n k l hk hl hkl ha hb hg⟩
  have hp:=trinomialMain_pos n k l hk hl hkl
  field_simp [hp.ne']
  ring

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_compact_bounds (K : Set (ℝ×ℝ)) (hK : IsCompact K)
    (hInt : ∀ z∈K,0<z.1 ∧ 0<z.2 ∧ z.1+z.2<1) :
    ∃ eps : ℝ,0<eps ∧ ∀ z∈K,eps≤z.1 ∧ eps≤z.2 ∧ eps≤1-z.1-z.2 := by
  by_cases hne : K.Nonempty
  · let f : ℝ×ℝ→ℝ := fun z=>min (min z.1 z.2) (1-z.1-z.2)
    have hf : Continuous f :=
      (continuous_fst.min continuous_snd).min
        ((continuous_const.sub continuous_fst).sub continuous_snd)
    obtain ⟨z,hz,hmin⟩:=hK.exists_isMinOn hne hf.continuousOn
    have hi:=hInt z hz
    have hfpos : 0<f z := by
      dsimp [f]
      exact lt_min (lt_min hi.1 hi.2.1) (by linarith [hi.2.2])
    refine ⟨f z,hfpos,?_⟩
    intro w hw
    have hfw : f z≤f w := hmin hw
    change f z≤min (min w.1 w.2) (1-w.1-w.2) at hfw
    exact ⟨(hfw.trans (min_le_left _ _)).trans (min_le_left _ _),
      (hfw.trans (min_le_left _ _)).trans (min_le_right _ _),
      hfw.trans (min_le_right _ _)⟩
  · refine ⟨1,one_pos,?_⟩
    intro w hw
    exact False.elim (hne ⟨w,hw⟩)

/-- Math Workspace anchor: h-d2d5c849f3f90a15 -/
theorem trinomial_uniform_compact (K : Set (ℝ×ℝ)) (hK : IsCompact K)
    (hInt : ∀ z∈K,0<z.1 ∧ 0<z.2 ∧ z.1+z.2<1) :
    ∃ C : ℝ,0<C ∧ ∀ n k l : ℕ,
      (trinomialAlpha n k,trinomialBeta n l)∈K →
      ∃ E : ℝ,trinomialCoeff n k l=trinomialMain n k l*(1+E) ∧ |E|≤C/(n:ℝ) := by
  obtain ⟨eps,heps,hbounds⟩:=trinomial_compact_bounds K hK hInt
  refine ⟨2*((1+3/eps)/12),by positivity,?_⟩
  intro n k l hm
  have hi:=hInt _ hm
  have hn : 0<n := by
    by_contra! h
    have he : n=0 := by omega
    simp [trinomialAlpha,binomialInteriorP,he] at hi
  have hk : 0<k := by
    by_contra! h
    have he : k=0 := by omega
    simp [trinomialAlpha,binomialInteriorP,he] at hi
  have hl : 0<l := by
    by_contra! h
    have he : l=0 := by omega
    simp [trinomialBeta,binomialInteriorP,he] at hi
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hklR : (k:ℝ)+(l:ℝ)<(n:ℝ) := by
    have h := hi.2.2
    change (k:ℝ)/(n:ℝ)+(l:ℝ)/(n:ℝ)<1 at h
    rw [←add_div,div_lt_iff₀ hnR,one_mul] at h
    exact h
  have hkl : k+l<n := by exact_mod_cast hklR
  have hb:=hbounds _ hm
  apply trinomial_uniform_factorization eps heps n k l hk hl hkl hb.1 hb.2.1
  rw [trinomialGamma_eq n k l (by omega) hkl.le]
  exact hb.2.2

end
end MathLibrary.AnalyticCombinatorics
