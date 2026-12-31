import MathLibrary.AnalyticCombinatorics.JacobiTwoNodeExercise
import MathLibrary.AnalyticCombinatorics.MotzkinTwoLevelExercise

namespace MathLibrary.AnalyticCombinatorics
open Matrix Finset
open scoped Matrix BigOperators
noncomputable section

/-- Only the stipulated first weights enter the actual two-site matrix. Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_matrix (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) :
    motzkinJacobi a b 1=(!![1,1;1,3]:Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [motzkinJacobi_apply,ha0,ha1,hb1]

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_action (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) (v:Fin 2→ℝ) :
    motzkinJacobi a b 1 *ᵥ v=![v 0+v 1,v 0+3*v 1] := by
  rw [jacobiAsymmetricTwo_matrix a b ha0 ha1 hb1]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- The real characteristic determinant agrees with the polynomial in the
original answer for every scalar x. Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_characteristic (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) (x:ℝ) :
    (x • (1:Matrix (Fin 2) (Fin 2) ℝ)-motzkinJacobi a b 1).det=x^2-4*x+2 := by
  rw [jacobiAsymmetricTwo_matrix a b ha0 ha1 hb1,Matrix.det_fin_two]
  simp [Matrix.smul_apply,Matrix.sub_apply]
  ring

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_eigen_coordinates (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) (l:ℝ) (v:Fin 2→ℝ)
    (hv:motzkinJacobi a b 1 *ᵥ v=l • v) :
    v 1=(l-1)*v 0 ∧ v 0+3*v 1=l*v 1 := by
  rw [jacobiAsymmetricTwo_action a b ha0 ha1 hb1] at hv
  have h0:v 0+v 1=l*v 0:=by
    simpa [Pi.smul_apply,smul_eq_mul] using congrFun hv 0
  exact ⟨by linarith,by simpa [Pi.smul_apply,smul_eq_mul] using congrFun hv 1⟩

/-- All genuine nonzero eigenvectors satisfy the exact quadratic. Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_eigen_only (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) (l:ℝ) (v:Fin 2→ℝ) (hne:v≠0)
    (hv:motzkinJacobi a b 1 *ᵥ v=l • v) :
    l=2-Real.sqrt 2 ∨ l=2+Real.sqrt 2 := by
  obtain ⟨h0,h1⟩:=jacobiAsymmetricTwo_eigen_coordinates a b ha0 ha1 hb1 l v hv
  have hv0:v 0≠0:=by
    intro h
    have hz:v 1=0:=by rw [h0,h,mul_zero]
    apply hne
    funext i
    fin_cases i
    · exact h
    · exact hz
  rw [h0] at h1
  have he:(l^2-4*l+2)*v 0=0:=by nlinarith [h1]
  have hp:l^2-4*l+2=0:=(mul_eq_zero.mp he).resolve_right hv0
  have hs:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hf:(l-(2-Real.sqrt 2))*(l-(2+Real.sqrt 2))=0:=by nlinarith
  exact (mul_eq_zero.mp hf).imp (fun hz=>by linarith) (fun hz=>by linarith)

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_root (l:ℝ)
    (hl:l=2-Real.sqrt 2 ∨ l=2+Real.sqrt 2) : l^2-4*l+2=0 := by
  have hs:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  rcases hl with he|he <;> rw [he] <;> nlinarith

/-- True eigenvector normalization and the actual unit vector. Math Workspace anchor: h-5661835131cd043b -/
def jacobiAsymmetricTwo_radius (l:ℝ) : ℝ := Real.sqrt (1+(l-1)^2)

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_radius_pos (l:ℝ) : 0<jacobiAsymmetricTwo_radius l :=
  Real.sqrt_pos.2 (by positivity)

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_radius_sq (l:ℝ) :
    jacobiAsymmetricTwo_radius l^2=1+(l-1)^2 :=
  Real.sq_sqrt (by positivity)

/-- Math Workspace anchor: h-5661835131cd043b -/
def jacobiAsymmetricTwo_vector (l:ℝ) : Fin 2→ℝ :=
  ![1/jacobiAsymmetricTwo_radius l,(l-1)/jacobiAsymmetricTwo_radius l]

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_vector_eigen (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) (l:ℝ)
    (hl:l=2-Real.sqrt 2 ∨ l=2+Real.sqrt 2) :
    motzkinJacobi a b 1 *ᵥ jacobiAsymmetricTwo_vector l=
      l • jacobiAsymmetricTwo_vector l := by
  rw [jacobiAsymmetricTwo_action a b ha0 ha1 hb1]
  have hr:jacobiAsymmetricTwo_radius l≠0:=(jacobiAsymmetricTwo_radius_pos l).ne'
  have hp:=jacobiAsymmetricTwo_root l hl
  funext i
  fin_cases i
  · simp [jacobiAsymmetricTwo_vector,Pi.smul_apply,smul_eq_mul]
    ring
  · simp [jacobiAsymmetricTwo_vector,Pi.smul_apply,smul_eq_mul]
    field_simp [hr]
    nlinarith

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_vector_unit (l:ℝ) :
    dotProduct (jacobiAsymmetricTwo_vector l) (jacobiAsymmetricTwo_vector l)=1 := by
  have hr:jacobiAsymmetricTwo_radius l≠0:=(jacobiAsymmetricTwo_radius_pos l).ne'
  calc
    _=(1+(l-1)^2)/(jacobiAsymmetricTwo_radius l)^2:=by
      simp [dotProduct,Fin.sum_univ_two,jacobiAsymmetricTwo_vector]
      field_simp [hr]
    _=1:=by rw [jacobiAsymmetricTwo_radius_sq]; exact div_self (by positivity)

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_spectrum (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) (l:ℝ) :
    (∃ v:Fin 2→ℝ,v≠0 ∧ motzkinJacobi a b 1 *ᵥ v=l • v) ↔
      l=2-Real.sqrt 2 ∨ l=2+Real.sqrt 2 := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact jacobiAsymmetricTwo_eigen_only a b ha0 ha1 hb1 l v hv he
  · intro hl
    refine ⟨jacobiAsymmetricTwo_vector l,?_,
      jacobiAsymmetricTwo_vector_eigen a b ha0 ha1 hb1 l hl⟩
    intro he
    have h:=jacobiAsymmetricTwo_vector_unit l
    rw [he] at h
    simp [dotProduct] at h

/-- Actual first-coordinate weight for any genuine unit eigenvector. Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_weight_formula (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) (l:ℝ) (v:Fin 2→ℝ)
    (hv:motzkinJacobi a b 1 *ᵥ v=l • v) (hu:dotProduct v v=1) :
    jacobiTwoNode_weight v=1/(1+(l-1)^2) := by
  have he: v 1=(l-1)*v 0:=(jacobiAsymmetricTwo_eigen_coordinates a b ha0 ha1 hb1 l v hv).1
  rw [jacobiTwoNode_weight,jacobiTwoNode_basis_dot,sq_abs]
  apply (eq_div_iff (show (1+(l-1)^2:ℝ)≠0 by positivity)).2
  rw [dotProduct,Fin.sum_univ_two,he] at hu
  nlinarith

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_weight_plus (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) (v:Fin 2→ℝ)
    (hv:motzkinJacobi a b 1 *ᵥ v=(2+Real.sqrt 2) • v) (hu:dotProduct v v=1) :
    jacobiTwoNode_weight v=(Real.sqrt 2-1)/(2*Real.sqrt 2) := by
  rw [jacobiAsymmetricTwo_weight_formula a b ha0 ha1 hb1 _ v hv hu]
  have hs:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hp:0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  apply (div_eq_div_iff (show (1+(2+Real.sqrt 2-1)^2:ℝ)≠0 by positivity)
    (show (2*Real.sqrt 2:ℝ)≠0 by positivity)).2
  linear_combination -(Real.sqrt 2+1)*hs

/-- Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_weight_minus (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) (v:Fin 2→ℝ)
    (hv:motzkinJacobi a b 1 *ᵥ v=(2-Real.sqrt 2) • v) (hu:dotProduct v v=1) :
    jacobiTwoNode_weight v=(Real.sqrt 2+1)/(2*Real.sqrt 2) := by
  rw [jacobiAsymmetricTwo_weight_formula a b ha0 ha1 hb1 _ v hv hu]
  have hs:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hp:0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  apply (div_eq_div_iff (show (1+(2-Real.sqrt 2-1)^2:ℝ)≠0 by positivity)
    (show (2*Real.sqrt 2:ℝ)≠0 by positivity)).2
  linear_combination -(Real.sqrt 2-1)*hs

/-- The two-level truncation as the exact formal rational series stated in
the answer, with true normalized inverse of the denominator. Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_pade (a b:ℕ→ℝ)
    (ha0:a 0=1) (ha1:a 1=3) (hb1:b 1=1) :
    motzkinJFinite a b 0 1=
      (1-PowerSeries.C (3:ℝ)*PowerSeries.X)*
      PowerSeries.invOfUnit
        (1-PowerSeries.C (4:ℝ)*PowerSeries.X+
          PowerSeries.C (2:ℝ)*PowerSeries.X^2) 1 := by
  have he:motzkinTwoLevelDenom a b=
      1-PowerSeries.C (4:ℝ)*PowerSeries.X+
        PowerSeries.C (2:ℝ)*PowerSeries.X^2:=by
    rw [motzkinTwoLevelDenom,ha0,ha1,hb1]
    have hc3:PowerSeries.C (3:ℝ)=(3:PowerSeries ℝ):=
      map_natCast (PowerSeries.C : ℝ→+*PowerSeries ℝ) 3
    have hc4:PowerSeries.C (4:ℝ)=(4:PowerSeries ℝ):=
      map_natCast (PowerSeries.C : ℝ→+*PowerSeries ℝ) 4
    have hc2:PowerSeries.C (2:ℝ)=(2:PowerSeries ℝ):=
      map_natCast (PowerSeries.C : ℝ→+*PowerSeries ℝ) 2
    rw [hc3,hc4,hc2]
    simp
    ring
  rw [motzkinJTwoLevel_rational,ha1,he]

/-- Original true path coefficient identity, including precise nonzero
fourth-order difference with arbitrary later real horizontal weights. Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_first_error (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (hb1:b 1=1) :
    (∀ n<4,PowerSeries.coeff n (motzkinSeries a b 0-motzkinJFinite a b 0 1)=0) ∧
      PowerSeries.coeff 4 (motzkinSeries a b 0-motzkinJFinite a b 0 1)=b 2 ∧ 0<b 2 := by
  obtain ⟨hzero,hfour⟩:=motzkinJTwoLevel_error_coeffs a b
  rw [hb1,one_mul] at hfour
  exact ⟨hzero,hfour,hb 1⟩

/-- Changing arbitrary horizontal weights leaves the very first missed
coefficient invariant, rather than just its numerical value at one example. Math Workspace anchor: h-5661835131cd043b -/
theorem jacobiAsymmetricTwo_error_independent_a (a a' b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (hb1:b 1=1) :
    PowerSeries.coeff 4 (motzkinSeries a b 0-motzkinJFinite a b 0 1)=
      PowerSeries.coeff 4 (motzkinSeries a' b 0-motzkinJFinite a' b 0 1) := by
  rw [(jacobiAsymmetricTwo_first_error a b hb hb1).2.1,
    (jacobiAsymmetricTwo_first_error a' b hb hb1).2.1]

end
end MathLibrary.AnalyticCombinatorics
