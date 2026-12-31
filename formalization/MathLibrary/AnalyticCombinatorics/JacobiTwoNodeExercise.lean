import MathLibrary.AnalyticCombinatorics.MotzkinHankelNumericExercise

namespace MathLibrary.AnalyticCombinatorics
open Matrix Polynomial Finset
open scoped Matrix BigOperators
noncomputable section

/-- The genuine two-site truncation of the original Jacobi matrix. Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_matrix :
    motzkinJacobi (fun _=>0) (fun _=>1) 1 =
      (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [motzkinJacobi_apply]

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_action (v:Fin 2→ℝ) :
    motzkinJacobi (fun _=>0) (fun _=>1) 1 *ᵥ v=![v 1,v 0] := by
  rw [jacobiTwoNode_matrix]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- The two eigenvector coordinate equations follow from the actual action. Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_eigen_coordinates (l:ℝ) (v:Fin 2→ℝ)
    (hv:motzkinJacobi (fun _=>0) (fun _=>1) 1 *ᵥ v=l • v) :
    v 1=l*v 0 ∧ v 0=l*v 1 := by
  rw [jacobiTwoNode_action] at hv
  exact ⟨by simpa [Pi.smul_apply,smul_eq_mul] using congrFun hv 0,
    by simpa [Pi.smul_apply,smul_eq_mul] using congrFun hv 1⟩

/-- No other genuine eigenvalues are possible, by the actual two equations
and nonzero eigenvector condition. Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_eigen_only (l:ℝ) (v:Fin 2→ℝ) (hne:v≠0)
    (hv:motzkinJacobi (fun _=>0) (fun _=>1) 1 *ᵥ v=l • v) :
    l= -1 ∨ l=1 := by
  obtain ⟨h0,h1⟩:=jacobiTwoNode_eigen_coordinates l v hv
  have hv0:v 0≠0:=by
    intro h
    have hz:v 1=0:=by rw [h0,h,mul_zero]
    apply hne
    funext i
    fin_cases i
    · exact h
    · exact hz
  have he:(l*l-1)*v 0=0:=by
    calc
      (l*l-1)*v 0 = l*(l*v 0)-v 0:=by ring
      _=0:=by rw [←h0,←h1,sub_self]
  have hl:l*l-1=0:=(mul_eq_zero.mp he).resolve_right hv0
  have hf:(l+1)*(l-1)=0:=by nlinarith
  rcases mul_eq_zero.mp hf with hp|hm
  · left; linarith
  · right; linarith

/-- A genuine unit eigenvector at either of the two nodes. Math Workspace anchor: h-1a6efaf1b5d485cd -/
def jacobiTwoNode_vector (l:ℝ) : Fin 2→ℝ :=
  ![1/Real.sqrt 2,l*(1/Real.sqrt 2)]

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_half :
    (1/Real.sqrt 2)^2= (1/2:ℝ) := by
  have hp:0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  have hs:Real.sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
  rw [div_pow,one_pow,hs]

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_vector_eigen (l:ℝ) (hl:l= -1 ∨ l=1) :
    motzkinJacobi (fun _=>0) (fun _=>1) 1 *ᵥ jacobiTwoNode_vector l=
      l • jacobiTwoNode_vector l := by
  rw [jacobiTwoNode_action]
  rcases hl with h|h <;> subst l <;> funext i <;> fin_cases i <;>
    norm_num [jacobiTwoNode_vector,Pi.smul_apply,smul_eq_mul]

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_vector_unit (l:ℝ) (hl:l= -1 ∨ l=1) :
    dotProduct (jacobiTwoNode_vector l) (jacobiTwoNode_vector l)=1 := by
  rcases hl with h|h <;> subst l <;>
    simp [dotProduct,Fin.sum_univ_two,jacobiTwoNode_vector,←pow_two] <;> norm_num

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_spectrum (l:ℝ) :
    (∃ v:Fin 2→ℝ,v≠0 ∧
      motzkinJacobi (fun _=>0) (fun _=>1) 1 *ᵥ v=l • v) ↔ l= -1 ∨ l=1 := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact jacobiTwoNode_eigen_only l v hv he
  · intro hl
    refine ⟨jacobiTwoNode_vector l,?_,jacobiTwoNode_vector_eigen l hl⟩
    intro h
    have hu:=jacobiTwoNode_vector_unit l hl
    rw [h] at hu
    simp [dotProduct] at hu

/-- Original weight |⟨e₀,v⟩|², independently of the allowed sign choice. Math Workspace anchor: h-1a6efaf1b5d485cd -/
def jacobiTwoNode_weight (v:Fin 2→ℝ) : ℝ :=
  |dotProduct (motzkinJacobiBasis 1 0) v|^2

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_basis_dot (v:Fin 2→ℝ) :
    dotProduct (motzkinJacobiBasis 1 0) v=v 0 := by
  simp [dotProduct,motzkinJacobiBasis]

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_weight_unit (l:ℝ) (v:Fin 2→ℝ)
    (hl:l= -1 ∨ l=1)
    (hv:motzkinJacobi (fun _=>0) (fun _=>1) 1 *ᵥ v=l • v)
    (hu:dotProduct v v=1) : jacobiTwoNode_weight v=1/2 := by
  have h0: v 1=l*v 0:=(jacobiTwoNode_eigen_coordinates l v hv).1
  rw [dotProduct,Fin.sum_univ_two,h0] at hu
  rw [jacobiTwoNode_weight,jacobiTwoNode_basis_dot,sq_abs]
  rcases hl with h|h <;> subst l <;> nlinarith

/-- The actual two nodes in increasing order. Math Workspace anchor: h-1a6efaf1b5d485cd -/
def jacobiTwoNode_value (i:Fin 2) : ℝ := ![-1,1] i

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_value_cases (i:Fin 2) :
    jacobiTwoNode_value i= -1 ∨ jacobiTwoNode_value i=1 := by
  fin_cases i <;> simp [jacobiTwoNode_value]

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_chosen_weight (i:Fin 2) :
    jacobiTwoNode_weight (jacobiTwoNode_vector (jacobiTwoNode_value i))=1/2 :=
  jacobiTwoNode_weight_unit _ _ (jacobiTwoNode_value_cases i)
    (jacobiTwoNode_vector_eigen _ (jacobiTwoNode_value_cases i))
    (jacobiTwoNode_vector_unit _ (jacobiTwoNode_value_cases i))

/-- The original finite quadrature from the actual unit eigenvectors. Math Workspace anchor: h-1a6efaf1b5d485cd -/
def jacobiTwoNode_Q (p:Polynomial ℝ) : ℝ :=
  ∑ i:Fin 2,jacobiTwoNode_weight (jacobiTwoNode_vector (jacobiTwoNode_value i))*
    p.eval (jacobiTwoNode_value i)

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_Q_pow (m:ℕ) :
    jacobiTwoNode_Q (X^m)=((-1:ℝ)^m+1)/2 := by
  unfold jacobiTwoNode_Q
  simp_rw [jacobiTwoNode_chosen_weight]
  rw [Fin.sum_univ_two]
  simp [jacobiTwoNode_value]
  ring

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_Q_even (m:ℕ) :
    jacobiTwoNode_Q (X^(2*m))=1 := by
  rw [jacobiTwoNode_Q_pow,pow_mul]
  norm_num

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_Q_odd (m:ℕ) :
    jacobiTwoNode_Q (X^(2*m+1))=0 := by
  rw [jacobiTwoNode_Q_pow,pow_succ,pow_mul]
  norm_num

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_Q_values :
    jacobiTwoNode_Q 1=1 ∧ jacobiTwoNode_Q X=0 ∧ jacobiTwoNode_Q (X^2)=1 ∧
      jacobiTwoNode_Q (X^3)=0 ∧ jacobiTwoNode_Q (X^4)=1 := by
  exact ⟨by simpa using jacobiTwoNode_Q_even 0,by simpa using jacobiTwoNode_Q_odd 0,
    by simpa using jacobiTwoNode_Q_even 1,by simpa using jacobiTwoNode_Q_odd 1,
    by simpa using jacobiTwoNode_Q_even 2⟩

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_original_values :
    motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 0=1 ∧
      motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 1=0 ∧
      motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 2=1 ∧
      motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 3=0 ∧
      motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 4=2 :=
  ⟨motzkinHankelNumeric_mu0,motzkinHankelNumeric_mu1,motzkinHankelNumeric_mu2,
    motzkinHankelNumeric_mu3,motzkinHankelNumeric_mu4⟩

/-- The first actual mismatch is at degree four; the value of the omitted
path is b₁b₂=1, as in the solution. Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_first_error (m:ℕ) (hm:m<4) :
    motzkinMomentL (fun _=>0) (fun _=>1) (X^m)=jacobiTwoNode_Q (X^m) := by
  rw [motzkinMomentL_X_pow,jacobiTwoNode_Q_pow]
  interval_cases m <;> norm_num [motzkinHankelNumeric_mu0,motzkinHankelNumeric_mu1,
    motzkinHankelNumeric_mu2,motzkinHankelNumeric_mu3]

/-- Math Workspace anchor: h-1a6efaf1b5d485cd -/
theorem jacobiTwoNode_error4 :
    motzkinMomentL (fun _=>0) (fun _=>1) (X^4)-jacobiTwoNode_Q (X^4)=
      (fun _ : ℕ=>(1:ℝ)) 1 * (fun _ : ℕ=>(1:ℝ)) 2 := by
  rw [motzkinMomentL_X_pow,motzkinHankelNumeric_mu4,jacobiTwoNode_Q_pow]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
