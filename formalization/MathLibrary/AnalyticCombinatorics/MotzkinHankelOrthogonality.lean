import MathLibrary.AnalyticCombinatorics.MotzkinJacobiMoments
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Block

namespace MathLibrary.AnalyticCombinatorics
open Finset Matrix Polynomial
open scoped Matrix BigOperators Polynomial
noncomputable section
local notation "PR" => Polynomial ℝ

/-- The genuine moment functional on real polynomials, extended linearly
from their actual coefficients and the original finite path moments. Math Workspace anchor: h-fb582e21f5d20dfa -/
def motzkinMomentL (a b:ℕ→ℝ) : PR →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun n=> {
    toFun:=fun c=>c*motzkinMoment a b 0 n
    map_add':=fun x y=>by ring
    map_smul':=fun r x=>by simp [smul_eq_mul,mul_assoc] })

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinMomentL_sum (a b:ℕ→ℝ) (p:PR) :
    motzkinMomentL a b p=
      ∑ k∈range (p.natDegree+1),p.coeff k*motzkinMoment a b 0 k := by
  change p.sum (fun k c=>c*motzkinMoment a b 0 k)=_
  rw [Polynomial.sum_over_range _ (fun _=>zero_mul _)]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinMomentL_X_pow (a b:ℕ→ℝ) (n:ℕ) :
    motzkinMomentL a b (X^n)=motzkinMoment a b 0 n := by
  rw [motzkinMomentL_sum,Polynomial.natDegree_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hk
    simp [Polynomial.coeff_X_pow,hk]
  · simp

/-- Actual monic recurrence from (30.6). Math Workspace anchor: h-fb582e21f5d20dfa -/
def motzkinOrthPoly (a b:ℕ→ℝ) : ℕ→PR
  | 0=>1
  | 1=>X-C (a 0)
  | n+2=>(X-C (a (n+1)))*motzkinOrthPoly a b (n+1)-C (b (n+1))*motzkinOrthPoly a b n

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinOrthPoly_monicDegree (a b:ℕ→ℝ) (n:ℕ) :
    Polynomial.IsMonicOfDegree (motzkinOrthPoly a b n) n := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    cases n with
    | zero=>simp [motzkinOrthPoly,Polynomial.isMonicOfDegree_zero_iff]
    | succ n=>
      cases n with
      | zero=>exact Polynomial.isMonicOfDegree_X_sub_one _
      | succ n=>
        rw [motzkinOrthPoly]
        have h1:=ih (n+1) (by omega)
        have h0:=ih n (by omega)
        have hh:Polynomial.IsMonicOfDegree ((X-C (a (n+1)))*motzkinOrthPoly a b (n+1)) (n+2):=by
          convert (Polynomial.isMonicOfDegree_X_sub_one (a (n+1))).mul h1 using 1; omega
        apply hh.sub
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [h0.natDegree_eq]; omega)

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinOrthPoly_monic (a b:ℕ→ℝ) (n:ℕ) :
    (motzkinOrthPoly a b n).Monic ∧ (motzkinOrthPoly a b n).natDegree=n :=
  ⟨(motzkinOrthPoly_monicDegree a b n).monic,
    (motzkinOrthPoly_monicDegree a b n).natDegree_eq⟩

/-- Product of the actual positive square-root edge weights. Math Workspace anchor: h-fb582e21f5d20dfa -/
def motzkinJacobiScale (b:ℕ→ℝ) (j:ℕ) : ℝ :=
  ∏ r∈range j,Real.sqrt (b (r+1))

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
def motzkinJacobiNorm (b:ℕ→ℝ) (j:ℕ) : ℝ :=
  ∏ r∈range j,b (r+1)

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobiScale_succ (b:ℕ→ℝ) (j:ℕ) :
    motzkinJacobiScale b (j+1)=motzkinJacobiScale b j*Real.sqrt (b (j+1)) := by
  unfold motzkinJacobiScale
  rw [Finset.prod_range_succ]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobiNorm_succ (b:ℕ→ℝ) (j:ℕ) :
    motzkinJacobiNorm b (j+1)=motzkinJacobiNorm b j*b (j+1) := by
  unfold motzkinJacobiNorm
  rw [Finset.prod_range_succ]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobiScale_sq (b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (j:ℕ) :
    motzkinJacobiScale b j^2=motzkinJacobiNorm b j := by
  induction j with
  | zero=>simp [motzkinJacobiScale,motzkinJacobiNorm]
  | succ j ih=>
    rw [motzkinJacobiScale_succ,motzkinJacobiNorm_succ,mul_pow,ih,Real.sq_sqrt (hb j).le]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobiScale_pos (b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (j:ℕ) :
    0<motzkinJacobiScale b j := by
  unfold motzkinJacobiScale
  exact Finset.prod_pos fun r _=>Real.sqrt_pos.2 (hb r)

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobiNorm_pos (b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (j:ℕ) :
    0<motzkinJacobiNorm b j:=by
  rw [←motzkinJacobiScale_sq b hb]
  exact pow_pos (motzkinJacobiScale_pos b hb j) 2

/-- True matrix powers are symmetric. Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobi_pow_transpose (a b:ℕ→ℝ) (h n:ℕ) :
    ((motzkinJacobi a b h)^n)ᵀ=(motzkinJacobi a b h)^n := by
  rw [Matrix.transpose_pow,motzkinJacobi_transpose]

/-- The entries above reachable path height vanish, using the actual
tridiagonal support of J rather than a formal matrix-shape assumption. Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobi_pow_col_zero (a b:ℕ→ℝ) (h n:ℕ) (i:Fin (h+1))
    (hi:n < i.val) : ((motzkinJacobi a b h)^n) i 0=0 := by
  induction n generalizing i with
  | zero=>
    have hne:i≠0:=by intro e; subst i; simp at hi
    simp [hne]
  | succ n ih=>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk:n<k.val
    · rw [ih k hk,mul_zero]
    · have h₁:i.val≠k.val:=by omega
      have h₂:i.val+1≠k.val:=by omega
      have h₃:k.val+1≠i.val:=by omega
      rw [motzkinJacobi_apply,if_neg h₁,if_neg h₂,if_neg h₃,zero_mul]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobi_pow_col_diag (a b:ℕ→ℝ) (h j:ℕ) (hj:j<h+1) :
    ((motzkinJacobi a b h)^j) ⟨j,hj⟩ 0=motzkinJacobiScale b j := by
  induction j with
  | zero=>simp [motzkinJacobiScale]
  | succ j ih=>
    let k:Fin (h+1):=⟨j,by omega⟩
    rw [pow_succ',Matrix.mul_apply,Finset.sum_eq_single k,motzkinJacobiScale_succ]
    · have hk:((motzkinJacobi a b h)^j) k 0=motzkinJacobiScale b j:=ih k.isLt
      rw [hk,motzkinJacobi_apply]
      change (if j+1=j then a (j+1) else if j+1+1=j then Real.sqrt (b j) else
        if j+1=j+1 then Real.sqrt (b (j+1)) else 0)*motzkinJacobiScale b j=_
      rw [if_neg (by omega),if_neg (by omega),if_pos rfl,mul_comm]
    · intro i _ hne
      by_cases hi:j < i.val
      · rw [motzkinJacobi_pow_col_zero a b h j i hi,mul_zero]
      · have hv:i.val≠j:=fun he=>hne (Fin.ext he)
        have h₁:j+1≠i.val:=by omega
        have h₂:j+1+1≠i.val:=by omega
        have h₃:i.val+1≠j+1:=by omega
        rw [motzkinJacobi_apply,if_neg h₁,if_neg h₂,if_neg h₃,zero_mul]
    · simp

/-- The genuine standard vector e_j, defined also as zero outside range. Math Workspace anchor: h-fb582e21f5d20dfa -/
def motzkinJacobiBasis (h j:ℕ) : Fin (h+1)→ℝ :=
  fun i=>if i.val=j then 1 else 0

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobi_mulBasis_entry (a b:ℕ→ℝ) (h j:ℕ) (hj:j<h+1) (i:Fin (h+1)) :
    (motzkinJacobi a b h *ᵥ motzkinJacobiBasis h j) i=motzkinJacobi a b h i ⟨j,hj⟩ := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single ⟨j,hj⟩]
  · simp [motzkinJacobiBasis]
  · intro k _ hk
    have he:k.val≠j:=fun e=>hk (Fin.ext e)
    simp [motzkinJacobiBasis,he]
  · simp

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobi_mulBasis_zero (a b:ℕ→ℝ) (h:ℕ) :
    motzkinJacobi a b h *ᵥ motzkinJacobiBasis h 0=
      a 0 • motzkinJacobiBasis h 0+Real.sqrt (b 1) • motzkinJacobiBasis h 1 := by
  funext i
  rw [motzkinJacobi_mulBasis_entry a b h 0 (by omega),motzkinJacobi_apply]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,motzkinJacobiBasis]
  by_cases h0:i.val=0
  · simp [h0]
  · by_cases h1:i.val=1
    · simp [h1]
    · have h2:i.val+1≠0:=by omega
      have h3:0+1≠i.val:=by omega
      simp [h0,h1,h3]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobi_mulBasis_succ (a b:ℕ→ℝ) (h j:ℕ) (hj:j+1<h+1) :
    motzkinJacobi a b h *ᵥ motzkinJacobiBasis h (j+1)=
      Real.sqrt (b (j+1)) • motzkinJacobiBasis h j+
      a (j+1) • motzkinJacobiBasis h (j+1)+
      Real.sqrt (b (j+2)) • motzkinJacobiBasis h (j+2) := by
  funext i
  rw [motzkinJacobi_mulBasis_entry a b h (j+1) hj,motzkinJacobi_apply]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,motzkinJacobiBasis]
  by_cases h0:i.val=j
  · simp [h0]
  · by_cases h1:i.val=j+1
    · simp [h1]
    · by_cases h2:i.val=j+2
      · simp [h2]
      · have he':j+1+1≠i.val:=by omega
        simp [h0,h1,h2,he']

/-- Actual polynomial matrix evaluation followed by its zero column. Math Workspace anchor: h-fb582e21f5d20dfa -/
def motzkinPolyColumn (a b:ℕ→ℝ) (h:ℕ) (p:PR) : Fin (h+1)→ℝ :=
  fun i=>(Polynomial.aeval (motzkinJacobi a b h) p) i 0

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinPolyColumn_one (a b:ℕ→ℝ) (h:ℕ) :
    motzkinPolyColumn a b h 1=motzkinJacobiBasis h 0 := by
  funext i
  by_cases hi:i=0
  · subst i
    simp [motzkinPolyColumn,motzkinJacobiBasis]
  · have hv:i.val≠0:=fun he=>hi (Fin.ext he)
    simp [motzkinPolyColumn,motzkinJacobiBasis,hi,hv]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinPolyColumn_sub (a b:ℕ→ℝ) (h:ℕ) (p q:PR) :
    motzkinPolyColumn a b h (p-q)=motzkinPolyColumn a b h p-motzkinPolyColumn a b h q := by
  funext i
  simp [motzkinPolyColumn]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinPolyColumn_X_mul (a b:ℕ→ℝ) (h:ℕ) (p:PR) :
    motzkinPolyColumn a b h (X*p)=motzkinJacobi a b h *ᵥ motzkinPolyColumn a b h p := by
  funext i
  simp only [motzkinPolyColumn,map_mul,Polynomial.aeval_X,Matrix.mul_apply,Matrix.mulVec,dotProduct]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinPolyColumn_C_mul (a b:ℕ→ℝ) (h:ℕ) (c:ℝ) (p:PR) :
    motzkinPolyColumn a b h (C c*p)=c • motzkinPolyColumn a b h p := by
  funext i
  simp only [motzkinPolyColumn,map_mul,Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul,one_mul,Matrix.smul_apply,Pi.smul_apply]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinPolyColumn_X_sub_C_mul (a b:ℕ→ℝ) (h:ℕ) (c:ℝ) (p:PR) :
    motzkinPolyColumn a b h ((X-C c)*p)=
      motzkinJacobi a b h *ᵥ motzkinPolyColumn a b h p-c • motzkinPolyColumn a b h p := by
  rw [sub_mul,motzkinPolyColumn_sub,motzkinPolyColumn_X_mul,motzkinPolyColumn_C_mul]

/-- Actual polynomial recurrence evaluated on J_N gives the square-root
product times e_j, for all j<N, exactly as in the source proof. Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinOrthPoly_column (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h n:ℕ) (hn:n<h+1) :
    motzkinPolyColumn a b h (motzkinOrthPoly a b n)=
      motzkinJacobiScale b n • motzkinJacobiBasis h n := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    cases n with
    | zero=>
      simp [motzkinOrthPoly,motzkinPolyColumn_one,motzkinJacobiScale]
    | succ n=>
      cases n with
      | zero=>
        rw [motzkinOrthPoly,show (X-C (a 0):PR)=(X-C (a 0))*1 by ring,
          motzkinPolyColumn_X_sub_C_mul,motzkinPolyColumn_one,motzkinJacobi_mulBasis_zero]
        funext i
        simp [motzkinJacobiScale,Pi.smul_apply,smul_eq_mul]
      | succ n=>
        rw [motzkinOrthPoly,motzkinPolyColumn_sub,motzkinPolyColumn_X_sub_C_mul,
          motzkinPolyColumn_C_mul,ih (n+1) (by omega) (by omega),
          ih n (by omega) (by omega),Matrix.mulVec_smul,
          motzkinJacobi_mulBasis_succ a b h n (by omega)]
        funext i
        simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [motzkinJacobiScale_succ b (n+1),motzkinJacobiScale_succ b n]
        have hs:=Real.sq_sqrt (hb n).le
        linear_combination (motzkinJacobiScale b n*motzkinJacobiBasis h n i)*hs

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinMomentL_eval_entry (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h:ℕ) (p:PR) (hp:p.natDegree<2*(h+1)) :
    motzkinMomentL a b p=(Polynomial.aeval (motzkinJacobi a b h) p) 0 0 := by
  rw [motzkinMomentL_sum,Polynomial.aeval_eq_sum_range,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hlt:k<2*(h+1):=by have he:=Finset.mem_range.mp hk; omega
  rw [Matrix.smul_apply,smul_eq_mul,motzkinJacobi_moment a b hb h k hlt]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinPoly_eval_transpose (a b:ℕ→ℝ) (h:ℕ) (p:PR) :
    (Polynomial.aeval (motzkinJacobi a b h) p)ᵀ=
      Polynomial.aeval (motzkinJacobi a b h) p := by
  rw [Polynomial.aeval_eq_sum_range,Matrix.transpose_sum]
  simp only [Matrix.transpose_smul,motzkinJacobi_pow_transpose]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinMomentL_pair (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h:ℕ) (p q:PR) (hp:p.natDegree+q.natDegree<2*(h+1)) :
    motzkinMomentL a b (p*q)=
      dotProduct (motzkinPolyColumn a b h p) (motzkinPolyColumn a b h q) := by
  rw [motzkinMomentL_eval_entry a b hb h (p*q) (Polynomial.natDegree_mul_le.trans_lt hp),
    map_mul,Matrix.mul_apply]
  unfold dotProduct motzkinPolyColumn
  apply Finset.sum_congr rfl
  intro i _
  have he:=congrArg (fun A:Matrix (Fin (h+1)) (Fin (h+1)) ℝ=>A i 0)
    (motzkinPoly_eval_transpose a b h p)
  change (Polynomial.aeval (motzkinJacobi a b h) p) 0 i=
    (Polynomial.aeval (motzkinJacobi a b h) p) i 0 at he
  rw [he]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobiBasis_dot (h i j:ℕ) (hi:i<h+1) (_hj:j<h+1) :
    dotProduct (motzkinJacobiBasis h i) (motzkinJacobiBasis h j)=
      if i=j then 1 else 0 := by
  unfold dotProduct
  rw [Finset.sum_eq_single (⟨i,hi⟩:Fin (h+1))]
  · simp [motzkinJacobiBasis]
  · intro k _ hk
    have he:k.val≠i:=fun e=>hk (Fin.ext e)
    simp [motzkinJacobiBasis,he]
  · simp

/-- The full orthogonality identity in (30.7). Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinOrthPoly_orthogonal (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (i j:ℕ) :
    motzkinMomentL a b (motzkinOrthPoly a b i*motzkinOrthPoly a b j)=
      if i=j then motzkinJacobiNorm b i else 0 := by
  let h:=max i j
  have hi:i<h+1:=by dsimp [h]; omega
  have hj:j<h+1:=by dsimp [h]; omega
  have hp:(motzkinOrthPoly a b i).natDegree+(motzkinOrthPoly a b j).natDegree<2*(h+1):=by
    rw [(motzkinOrthPoly_monic a b i).2,(motzkinOrthPoly_monic a b j).2]
    omega
  rw [motzkinMomentL_pair a b hb h _ _ hp,motzkinOrthPoly_column a b hb h i hi,
    motzkinOrthPoly_column a b hb h j hj,smul_dotProduct,dotProduct_smul,
    motzkinJacobiBasis_dot h i j hi hj]
  by_cases he:i=j
  · subst j
    simp [smul_eq_mul,←pow_two,motzkinJacobiScale_sq b hb]
  · simp [he]

/-- The leading nonzero coefficient cannot be cancelled in the highest
reachable row: true triangular Krylov entries give an explicit witness. Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinPolyColumn_top (a b:ℕ→ℝ) (h:ℕ) (p:PR) (hp:p.natDegree<h+1) :
    motzkinPolyColumn a b h p ⟨p.natDegree,hp⟩=
      p.leadingCoeff*motzkinJacobiScale b p.natDegree := by
  unfold motzkinPolyColumn
  rw [Polynomial.aeval_eq_sum_range,Matrix.sum_apply,Finset.sum_eq_single p.natDegree]
  · rw [Matrix.smul_apply,smul_eq_mul,Polynomial.leadingCoeff,
      motzkinJacobi_pow_col_diag a b h p.natDegree hp]
  · intro k hk hne
    have hlt:k<p.natDegree:=by have he:=Finset.mem_range.mp hk; omega
    rw [Matrix.smul_apply,motzkinJacobi_pow_col_zero a b h k _ hlt,smul_zero]
  · simp

/-- True positive definiteness on every nonzero real polynomial. Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinMomentL_positive (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (p:PR) (hp:p≠0) : 0<motzkinMomentL a b (p*p) := by
  let h:=p.natDegree
  have he:p.natDegree<h+1:=by omega
  have hs:p.natDegree+p.natDegree<2*(h+1):=by omega
  rw [motzkinMomentL_pair a b hb h p p hs]
  unfold dotProduct
  apply Finset.sum_pos' (fun i _=>mul_self_nonneg _)
  let i:Fin (h+1):=⟨p.natDegree,he⟩
  refine ⟨i,mem_univ _,mul_self_pos.mpr ?_⟩
  change motzkinPolyColumn a b h p ⟨p.natDegree,he⟩≠0
  rw [motzkinPolyColumn_top a b h p he]
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (motzkinJacobiScale_pos b hb _).ne'

/-- The original Hankel moments (including the actual empty matrix). Math Workspace anchor: h-fb582e21f5d20dfa -/
def motzkinHankel (a b:ℕ→ℝ) (N:ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>motzkinMoment a b 0 (i.val+j.val)

/-- Krylov matrix, whose j-th actual column is J_N^j e₀. Math Workspace anchor: h-fb582e21f5d20dfa -/
def motzkinKrylov (a b:ℕ→ℝ) (h:ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) ℝ :=
  fun i j=>((motzkinJacobi a b h)^j.val) i 0

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinHankel_factor (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    motzkinHankel a b (h+1)=(motzkinKrylov a b h)ᵀ*motzkinKrylov a b h := by
  ext i j
  have hn:i.val+j.val<2*(h+1):=by have h1:=i.isLt; have h2:=j.isLt; omega
  change motzkinMoment a b 0 (i.val+j.val)=_
  rw [←motzkinJacobi_moment a b hb h (i.val+j.val) hn,pow_add,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,motzkinKrylov]
  apply Finset.sum_congr rfl
  intro k _
  have he:=congrArg (fun A:Matrix (Fin (h+1)) (Fin (h+1)) ℝ=>A k 0)
    (motzkinJacobi_pow_transpose a b h i.val)
  change ((motzkinJacobi a b h)^i.val) 0 k=((motzkinJacobi a b h)^i.val) k 0 at he
  rw [he]

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinKrylov_triangular (a b:ℕ→ℝ) (h:ℕ) :
    (motzkinKrylov a b h).BlockTriangular id := by
  intro i j hij
  exact motzkinJacobi_pow_col_zero a b h j.val i hij

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinKrylov_det (a b:ℕ→ℝ) (h:ℕ) :
    (motzkinKrylov a b h).det=∏ j∈range (h+1),motzkinJacobiScale b j := by
  rw [Matrix.det_of_upperTriangular (motzkinKrylov_triangular a b h)]
  calc
    _ = ∏ j:Fin (h+1),motzkinJacobiScale b j.val := by
      apply Finset.prod_congr rfl
      intro j _
      exact motzkinJacobi_pow_col_diag a b h j.val j.isLt
    _ = _:=Fin.prod_univ_eq_prod_range _ _

/-- Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinJacobiNorm_prod (b:ℕ→ℝ) (h:ℕ) :
    (∏ j∈range (h+1),motzkinJacobiNorm b j)=
      ∏ r∈range h,b (r+1)^(h-r) := by
  induction h with
  | zero=>simp [motzkinJacobiNorm]
  | succ h ih=>
    rw [Finset.prod_range_succ,ih,motzkinJacobiNorm_succ,Finset.prod_range_succ]
    unfold motzkinJacobiNorm
    have he:(∏ r∈range h,b (r+1)^(h+1-r))=
        (∏ r∈range h,b (r+1)^(h-r))*(∏ r∈range h,b (r+1)):=by
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro r hr
      rw [show h+1-r=(h-r)+1 by have hh:=Finset.mem_range.mp hr; omega,pow_succ]
    rw [he]
    simp
    ring

/-- The exact determinant expression in (30.7), including D_0=1. Math Workspace anchor: h-fb582e21f5d20dfa -/
theorem motzkinHankel_det (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (N:ℕ) :
    (motzkinHankel a b N).det=∏ r∈range (N-1),b (r+1)^(N-(r+1)) := by
  cases N with
  | zero=>simp
  | succ h=>
    rw [motzkinHankel_factor a b hb h,Matrix.det_mul,Matrix.det_transpose,motzkinKrylov_det,
      ←Finset.prod_mul_distrib]
    simp_rw [←pow_two,motzkinJacobiScale_sq b hb,motzkinJacobiNorm_prod]
    apply Finset.prod_congr (by simp)
    intro r _
    simp [Nat.succ_sub_succ_eq_sub]

end
end MathLibrary.AnalyticCombinatorics
