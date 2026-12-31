import MathLibrary.AnalyticCombinatorics.JacobiTwoNodeExercise

namespace MathLibrary.AnalyticCombinatorics
open Matrix Polynomial Finset
open scoped Matrix BigOperators
noncomputable section

/-- Genuine three-site truncation of the unit descent, zero horizontal
Jacobi matrix. Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_matrix :
    motzkinJacobi (fun _=>0) (fun _=>1) 2 =
      (!![0,1,0;1,0,1;0,1,0] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [motzkinJacobi_apply]

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_action (v:Fin 3→ℝ) :
    motzkinJacobi (fun _=>0) (fun _=>1) 2 *ᵥ v=![v 1,v 0+v 2,v 1] := by
  rw [jacobiThreeNode_matrix]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]

/-- The genuine characteristic determinant at every real scalar equals
the original cubic polynomial P₃, not just its three proposed roots. Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_characteristic (x:ℝ) :
    (x • (1:Matrix (Fin 3) (Fin 3) ℝ)-
      motzkinJacobi (fun _=>0) (fun _=>1) 2).det=x^3-2*x := by
  rw [jacobiThreeNode_matrix]
  have he:x • (1:Matrix (Fin 3) (Fin 3) ℝ)-
      (!![0,1,0;1,0,1;0,1,0]:Matrix (Fin 3) (Fin 3) ℝ)=
      !![x,-1,0;-1,x,-1;0,-1,x] := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [he,Matrix.det_fin_three]
  change x*x*x-x*(-1)*(-1)-(-1)*(-1)*x+(-1)*(-1)*0+
    0*(-1)*(-1)-0*x*0=x^3-2*x
  ring

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_characteristic_P3 (x:ℝ) :
    (x • (1:Matrix (Fin 3) (Fin 3) ℝ)-
      motzkinJacobi (fun _=>0) (fun _=>1) 2).det=
      (motzkinOrthPoly (fun _=>0) (fun _=>1) 3).eval x := by
  rw [jacobiThreeNode_characteristic,motzkinHankelNumeric_P3]
  simp

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_eigen_coordinates (l:ℝ) (v:Fin 3→ℝ)
    (hv:motzkinJacobi (fun _=>0) (fun _=>1) 2 *ᵥ v=l • v) :
    v 1=l*v 0 ∧ v 0+v 2=l*v 1 ∧ v 1=l*v 2 := by
  rw [jacobiThreeNode_action] at hv
  exact ⟨by simpa [Pi.smul_apply,smul_eq_mul] using congrFun hv 0,
    by simpa [Pi.smul_apply,smul_eq_mul] using congrFun hv 1,
    by simpa [Pi.smul_apply,smul_eq_mul] using congrFun hv 2⟩

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_third_coordinate (l:ℝ) (v:Fin 3→ℝ)
    (hv:motzkinJacobi (fun _=>0) (fun _=>1) 2 *ᵥ v=l • v) :
    v 2=(l^2-1)*v 0 := by
  obtain ⟨h0,h1,_⟩:=jacobiThreeNode_eigen_coordinates l v hv
  rw [h0] at h1
  calc
    v 2 = l*(l*v 0)-v 0:=by linarith
    _=(l^2-1)*v 0:=by ring

/-- Full exclusion of further nodes via actual eigenvector equations. Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_eigen_only (l:ℝ) (v:Fin 3→ℝ) (hne:v≠0)
    (hv:motzkinJacobi (fun _=>0) (fun _=>1) 2 *ᵥ v=l • v) :
    l= -Real.sqrt 2 ∨ l=0 ∨ l=Real.sqrt 2 := by
  obtain ⟨h0,h1,h2⟩:=jacobiThreeNode_eigen_coordinates l v hv
  have hv0:v 0≠0:=by
    intro h
    have hz:v 1=0:=by rw [h0,h,mul_zero]
    have hz2:v 2=0:=by rw [h,hz,zero_add,mul_zero] at h1; exact h1
    apply hne
    funext i
    fin_cases i
    · exact h
    · exact hz
    · exact hz2
  rw [h0,jacobiThreeNode_third_coordinate l v hv] at h2
  have he:(l*(l^2-2))*v 0=0:=by nlinarith [h2]
  have hpoly:l*(l^2-2)=0:=(mul_eq_zero.mp he).resolve_right hv0
  rcases mul_eq_zero.mp hpoly with hz|hs
  · exact Or.inr (Or.inl hz)
  · have hf:(l+Real.sqrt 2)*(l-Real.sqrt 2)=0:=by
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
    rcases mul_eq_zero.mp hf with hp|hm
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))

/-- Actual normalized vectors. Multiplying by sqrt 2 or 2 respectively
recovers the exact vectors (1,0,-1) and (1,lambda,1) in the solution. Math Workspace anchor: h-4efcef8e53df3368 -/
def jacobiThreeNode_vector (l:ℝ) : Fin 3→ℝ :=
  if l=0 then ![1/Real.sqrt 2,0,-(1/Real.sqrt 2)]
  else ![1/2,l/2,1/2]

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_square (l:ℝ)
    (hl:l= -Real.sqrt 2 ∨ l=0 ∨ l=Real.sqrt 2) (hn:l≠0) : l^2=2 := by
  rcases hl with h|h|h
  · rw [h,neg_sq,Real.sq_sqrt (by norm_num)]
  · exact (hn h).elim
  · rw [h,Real.sq_sqrt (by norm_num)]

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_vector_eigen (l:ℝ)
    (hl:l= -Real.sqrt 2 ∨ l=0 ∨ l=Real.sqrt 2) :
    motzkinJacobi (fun _=>0) (fun _=>1) 2 *ᵥ jacobiThreeNode_vector l=
      l • jacobiThreeNode_vector l := by
  rw [jacobiThreeNode_action]
  by_cases he:l=0
  · subst l
    funext i
    fin_cases i <;> norm_num [jacobiThreeNode_vector,Pi.smul_apply,smul_eq_mul]
    change (Real.sqrt 2)⁻¹ + -(Real.sqrt 2)⁻¹=0
    ring
  · have hs:=jacobiThreeNode_square l hl he
    funext i
    fin_cases i <;> simp [jacobiThreeNode_vector,he,Pi.smul_apply,smul_eq_mul] <;>
      nlinarith

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_vector_unit (l:ℝ)
    (hl:l= -Real.sqrt 2 ∨ l=0 ∨ l=Real.sqrt 2) :
    dotProduct (jacobiThreeNode_vector l) (jacobiThreeNode_vector l)=1 := by
  by_cases he:l=0
  · subst l
    norm_num [jacobiThreeNode_vector,dotProduct,Fin.sum_univ_three,←pow_two]
    change (1/2:ℝ)+(-(Real.sqrt 2)⁻¹)^2=1
    rw [neg_sq,inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  · have hs:=jacobiThreeNode_square l hl he
    simp [jacobiThreeNode_vector,he,dotProduct,Fin.sum_univ_three]
    nlinarith

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_spectrum (l:ℝ) :
    (∃ v:Fin 3→ℝ,v≠0 ∧
      motzkinJacobi (fun _=>0) (fun _=>1) 2 *ᵥ v=l • v) ↔
        l= -Real.sqrt 2 ∨ l=0 ∨ l=Real.sqrt 2 := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact jacobiThreeNode_eigen_only l v hv he
  · intro hl
    refine ⟨jacobiThreeNode_vector l,?_,jacobiThreeNode_vector_eigen l hl⟩
    intro h
    have hu:=jacobiThreeNode_vector_unit l hl
    rw [h] at hu
    simp [dotProduct] at hu

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
def jacobiThreeNode_weight (v:Fin 3→ℝ) : ℝ :=
  |dotProduct (motzkinJacobiBasis 2 0) v|^2

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_basis_dot (v:Fin 3→ℝ) :
    dotProduct (motzkinJacobiBasis 2 0) v=v 0 := by
  simp [dotProduct,motzkinJacobiBasis]

/-- Any actual unit eigenvector at any of the three nodes gives the same
genuine first-coordinate squared weight. Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_weight_unit (l:ℝ) (v:Fin 3→ℝ)
    (hl:l= -Real.sqrt 2 ∨ l=0 ∨ l=Real.sqrt 2)
    (hv:motzkinJacobi (fun _=>0) (fun _=>1) 2 *ᵥ v=l • v)
    (hu:dotProduct v v=1) :
    jacobiThreeNode_weight v=if l=0 then 1/2 else 1/4 := by
  obtain ⟨h0,_,_⟩:=jacobiThreeNode_eigen_coordinates l v hv
  have h2:=jacobiThreeNode_third_coordinate l v hv
  rw [jacobiThreeNode_weight,jacobiThreeNode_basis_dot,sq_abs]
  by_cases he:l=0
  · rw [if_pos he]
    rw [he,zero_mul] at h0
    rw [he] at h2
    simp at h2
    rw [dotProduct,Fin.sum_univ_three,h0,h2] at hu
    nlinarith
  · rw [if_neg he]
    have hs:=jacobiThreeNode_square l hl he
    rw [hs] at h2
    have ht:v 2=v 0:=by linarith
    have eq:dotProduct v v=(2+l^2)*v 0^2:=by
      rw [dotProduct,Fin.sum_univ_three,h0,ht]
      ring
    rw [eq,hs] at hu
    nlinarith

/-- Nodes in increasing order and their actual eigenvector weights. Math Workspace anchor: h-4efcef8e53df3368 -/
def jacobiThreeNode_value (i:Fin 3) : ℝ := ![-Real.sqrt 2,0,Real.sqrt 2] i

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_value_cases (i:Fin 3) :
    jacobiThreeNode_value i= -Real.sqrt 2 ∨ jacobiThreeNode_value i=0 ∨
      jacobiThreeNode_value i=Real.sqrt 2 := by
  fin_cases i <;> simp [jacobiThreeNode_value]

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_value_increasing : StrictMono jacobiThreeNode_value := by
  intro i j hij
  have hp:0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  change i.val<j.val at hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [jacobiThreeNode_value]

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_chosen_weight (i:Fin 3) :
    jacobiThreeNode_weight (jacobiThreeNode_vector (jacobiThreeNode_value i))=
      if i=1 then 1/2 else 1/4 := by
  rw [jacobiThreeNode_weight_unit _ _ (jacobiThreeNode_value_cases i)
    (jacobiThreeNode_vector_eigen _ (jacobiThreeNode_value_cases i))
    (jacobiThreeNode_vector_unit _ (jacobiThreeNode_value_cases i))]
  have hp:(Real.sqrt 2)≠0:=(Real.sqrt_pos.2 (by norm_num)).ne'
  fin_cases i <;> simp [jacobiThreeNode_value,hp]

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
def jacobiThreeNode_Q (p:Polynomial ℝ) : ℝ :=
  ∑ i:Fin 3,jacobiThreeNode_weight (jacobiThreeNode_vector (jacobiThreeNode_value i))*
    p.eval (jacobiThreeNode_value i)

/-- Actual sixth-degree quadrature from the three eigenvalue weights. Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_Q6 : jacobiThreeNode_Q (X^6)=4 := by
  unfold jacobiThreeNode_Q
  simp_rw [jacobiThreeNode_chosen_weight,Polynomial.eval_pow,Polynomial.eval_X]
  rw [Fin.sum_univ_three]
  change (1/4:ℝ)*(-Real.sqrt 2)^6+(1/2:ℝ)*0^6+(1/4:ℝ)*(Real.sqrt 2)^6=4
  have hs:(Real.sqrt 2)^6=8:=by
    calc
      (Real.sqrt 2)^6=((Real.sqrt 2)^2)^3:=pow_mul _ 2 3
      _=8:=by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [show (-Real.sqrt 2)^6=(Real.sqrt 2)^6 by ring,hs]
  norm_num

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_mu6 :
    motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 6=5 := by
  simpa [catalan_three] using (motzkinNoHorizontal_even (R:=ℝ) 0 3)

/-- Actual finite quadrature monomial formula at every degree. Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_Q_pow (m:ℕ) :
    jacobiThreeNode_Q (X^m)=
      (1/4:ℝ)*(-Real.sqrt 2)^m+(1/2:ℝ)*0^m+(1/4:ℝ)*(Real.sqrt 2)^m := by
  unfold jacobiThreeNode_Q
  simp_rw [jacobiThreeNode_chosen_weight,Polynomial.eval_pow,Polynomial.eval_X]
  rw [Fin.sum_univ_three]
  rfl

/-- The true length-five odd path moment is zero. Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_mu5 :
    motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 5=0 := by
  simpa using (motzkinNoHorizontal_odd (R:=ℝ) 0 2)

/-- Compare the original moments at every smaller degree; thus the
sixth-degree error is genuinely the first mismatch. Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_first_error (m:ℕ) (hm:m<6) :
    motzkinMomentL (fun _=>0) (fun _=>1) (X^m)=jacobiThreeNode_Q (X^m) := by
  rw [motzkinMomentL_X_pow,jacobiThreeNode_Q_pow]
  have hs:(Real.sqrt 2)^2=2:=Real.sq_sqrt (by norm_num)
  have h4:(Real.sqrt 2)^4=4:=by
    calc
      (Real.sqrt 2)^4=((Real.sqrt 2)^2)^2:=pow_mul _ 2 2
      _=4:=by rw [hs]; norm_num
  interval_cases m
  · norm_num [motzkinHankelNumeric_mu0]
  · rw [motzkinHankelNumeric_mu1]; ring
  · rw [motzkinHankelNumeric_mu2,neg_sq,hs]; norm_num
  · rw [motzkinHankelNumeric_mu3]; ring
  · rw [motzkinHankelNumeric_mu4,show (-Real.sqrt 2)^4=(Real.sqrt 2)^4 by ring,h4]; norm_num
  · rw [jacobiThreeNode_mu5]; ring

/-- Math Workspace anchor: h-4efcef8e53df3368 -/
theorem jacobiThreeNode_error6 :
    motzkinMomentL (fun _=>0) (fun _=>1) (X^6)-jacobiThreeNode_Q (X^6)=
      (fun _ : ℕ=>(1:ℝ)) 1*(fun _ : ℕ=>(1:ℝ)) 2*(fun _ : ℕ=>(1:ℝ)) 3 := by
  rw [motzkinMomentL_X_pow,jacobiThreeNode_mu6,jacobiThreeNode_Q6]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
