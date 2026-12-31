import MathLibrary.AnalyticCombinatorics.MotzkinHankelOrthogonality
import MathLibrary.AnalyticCombinatorics.MotzkinOrdinaryNumbersExercise

namespace MathLibrary.AnalyticCombinatorics
open Matrix Polynomial Finset
open scoped Matrix BigOperators
noncomputable section

/-- The actual path moments at a_h=0 and b_h=1. The previously proved
horizontal-step deletion bijection gives these exact values. Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_mu0 :
    motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 0=1 := motzkinNoHorizontal_empty 0

/-- Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_mu1 :
    motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 1=0 := by
  simpa using (motzkinNoHorizontal_odd (R:=ℝ) 0 0)

/-- Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_mu2 :
    motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 2=1 := by
  simpa using (motzkinNoHorizontal_even (R:=ℝ) 0 1)

/-- Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_mu3 :
    motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 3=0 := by
  simpa using (motzkinNoHorizontal_odd (R:=ℝ) 0 1)

/-- Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_mu4 :
    motzkinMoment (fun _=>(0:ℝ)) (fun _=>1) 0 4=2 := by
  simpa [catalan_two] using (motzkinNoHorizontal_even (R:=ℝ) 0 2)

/-- The genuine Hankel matrix formed from the actual five moments. Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_matrix :
    motzkinHankel (fun _=>0) (fun _=>1) 3 =
      (!![1,0,1;0,1,0;1,0,2] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [motzkinHankel,motzkinHankelNumeric_mu0,motzkinHankelNumeric_mu1,
      motzkinHankelNumeric_mu2,motzkinHankelNumeric_mu3,motzkinHankelNumeric_mu4]

/-- Independently evaluate D_3 by the explicitly displayed matrix. Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_det3 :
    (motzkinHankel (fun _=>0) (fun _=>1) 3).det=1 := by
  rw [motzkinHankelNumeric_matrix,Matrix.det_fin_three]
  change (1:ℝ)*1*2-1*0*0-0*0*2+0*0*1+1*0*0-1*1*1=1
  norm_num

/-- Every actual D_n is one by the full determinant theorem (30.7). Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_detAll (n:ℕ) :
    (motzkinHankel (fun _=>0) (fun _=>1) n).det=1 := by
  rw [motzkinHankel_det _ _ (fun _=>by norm_num)]
  simp

/-- The original polynomial family specializes to the exact recurrence in
the answer, with no additional hypotheses. Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_recurrence (j:ℕ) :
    motzkinOrthPoly (fun _=>0) (fun _=>1) (j+2)=
      X*motzkinOrthPoly (fun _=>0) (fun _=>1) (j+1)-
        motzkinOrthPoly (fun _=>0) (fun _=>1) j := by
  rw [motzkinOrthPoly]
  simp

/-- Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_P0 :
    motzkinOrthPoly (fun _=>0) (fun _=>1) 0=(1:Polynomial ℝ) := rfl

/-- Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_P1 :
    motzkinOrthPoly (fun _=>0) (fun _=>1) 1=(X:Polynomial ℝ) := by
  simp [motzkinOrthPoly]

/-- Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_P2 :
    motzkinOrthPoly (fun _=>0) (fun _=>1) 2=(X^2-1:Polynomial ℝ) := by
  rw [motzkinHankelNumeric_recurrence 0,motzkinHankelNumeric_P1,motzkinHankelNumeric_P0]
  ring

/-- Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_P3 :
    motzkinOrthPoly (fun _=>0) (fun _=>1) 3=(X^3-2*X:Polynomial ℝ) := by
  rw [motzkinHankelNumeric_recurrence 1,motzkinHankelNumeric_P2,motzkinHankelNumeric_P1]
  ring

/-- Every member is genuinely monic, not merely the four examples. Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_monic (j:ℕ) :
    (motzkinOrthPoly (fun _=>0) (fun _=>1) j).Monic :=
  (motzkinOrthPoly_monic _ _ j).1

/-- Actual L(P_iP_j)=delta_ij: the original norms (squared) are exactly one. Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_orthonormal (i j:ℕ) :
    motzkinMomentL (fun _=>0) (fun _=>1)
      (motzkinOrthPoly (fun _=>0) (fun _=>1) i*
        motzkinOrthPoly (fun _=>0) (fun _=>1) j)=if i=j then 1 else 0 := by
  rw [motzkinOrthPoly_orthogonal _ _ (fun _=>by norm_num)]
  simp [motzkinJacobiNorm]

/-- Math Workspace anchor: h-56cdc9fea433b3a9 -/
theorem motzkinHankelNumeric_norm (j:ℕ) :
    motzkinMomentL (fun _=>0) (fun _=>1)
      (motzkinOrthPoly (fun _=>0) (fun _=>1) j^2)=1 := by
  simpa [pow_two] using motzkinHankelNumeric_orthonormal j j

end
end MathLibrary.AnalyticCombinatorics
