import MathLibrary.AnalyticCombinatorics.BoundedDyckTwoWallReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul

namespace MathLibrary.AnalyticCombinatorics
open Finset Matrix
open scoped Classical Matrix
noncomputable section

/-- Math Workspace anchor: h-f3329072664fa936 -/
def wallSineTheta (h : ℕ) (j : Fin (h+1)) : ℝ :=
    Real.pi*((j.val:ℝ)+1)/((h:ℝ)+2)

/-- Math Workspace anchor: h-f3329072664fa936 -/
def wallSineEigenvalue (h : ℕ) (j : Fin (h+1)) : ℝ :=
    2*Real.cos (wallSineTheta h j)

/-- Math Workspace anchor: h-f3329072664fa936 -/
def wallSineAt (h : ℕ) (j : Fin (h+1)) (s : ℤ) : ℝ :=
    Real.sin (wallSineTheta h j*(s:ℝ))

/-- Math Workspace anchor: h-f3329072664fa936 -/
def wallSineVec (h : ℕ) (j i : Fin (h+1)) : ℝ :=
    wallSineAt h j ((i.val:ℤ)+1)

/-- Actual adjacency matrix on the h+1 legal sites 1,...,h+1. Math Workspace anchor: h-f3329072664fa936 -/
def wallSineAdj (h : ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) ℝ :=
    fun i k=>if i.val+1=k.val ∨ k.val+1=i.val then 1 else 0

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineAdj_transpose (h : ℕ) : (wallSineAdj h)ᵀ=wallSineAdj h := by
  ext i k
  simp [wallSineAdj,or_comm]

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineTheta_bounds (h : ℕ) (j : Fin (h+1)) :
    0<wallSineTheta h j ∧ wallSineTheta h j<Real.pi := by
  have hh : (0:ℝ)<(h:ℝ)+2:=by positivity
  have hj : (j.val:ℝ)+1<(h:ℝ)+2:=by exact_mod_cast (show j.val+1<h+2 by omega)
  unfold wallSineTheta
  exact ⟨div_pos (mul_pos Real.pi_pos (by positivity)) hh,
    (div_lt_iff₀ hh).2 (by nlinarith [mul_lt_mul_of_pos_left hj Real.pi_pos])⟩

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineTheta_strictMono (h : ℕ) : StrictMono (wallSineTheta h) := by
  intro i j hij
  have h' : (i.val:ℝ)+1<(j.val:ℝ)+1:=by exact_mod_cast (show i.val+1<j.val+1 by exact Nat.succ_lt_succ hij)
  unfold wallSineTheta
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h' Real.pi_pos) (by positivity)

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineEigenvalue_strictAnti (h : ℕ) : StrictAnti (wallSineEigenvalue h) := by
  intro i j hij
  have hi:=wallSineTheta_bounds h i
  have hj:=wallSineTheta_bounds h j
  have hlt:=wallSineTheta_strictMono h hij
  unfold wallSineEigenvalue
  exact mul_lt_mul_of_pos_left (Real.strictAntiOn_cos ⟨hi.1.le,hi.2.le⟩ ⟨hj.1.le,hj.2.le⟩ hlt) (by norm_num)

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineAt_wall_zero (h : ℕ) (j : Fin (h+1)) : wallSineAt h j 0=0 := by
  simp [wallSineAt]

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineAt_wall_top (h : ℕ) (j : Fin (h+1)) :
    wallSineAt h j ((h:ℤ)+2)=0 := by
  unfold wallSineAt wallSineTheta
  have he : Real.pi*((j.val:ℝ)+1)/((h:ℝ)+2)*(((h:ℤ)+2:ℤ):ℝ)=
      ((j.val+1:ℕ):ℝ)*Real.pi:=by push_cast; field_simp
  rw [he,Real.sin_nat_mul_pi]

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineAt_rec (h : ℕ) (j : Fin (h+1)) (s : ℤ) :
    wallSineAt h j (s-1)+wallSineAt h j (s+1)=
      wallSineEigenvalue h j*wallSineAt h j s := by
  unfold wallSineAt wallSineEigenvalue
  push_cast
  rw [mul_sub,mul_add,mul_one,Real.sin_sub,Real.sin_add]
  ring

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineVec_symm (h : ℕ) (i j : Fin (h+1)) :
    wallSineVec h i j=wallSineVec h j i := by
  unfold wallSineVec wallSineAt wallSineTheta
  congr 1
  push_cast
  ring

/-- Sum of a function at an actual legal site, otherwise zero. Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSine_site_sum (h : ℕ) (f : ℤ→ℝ) (s : ℤ) :
    (∑ k : Fin (h+1),if (k.val:ℤ)+1=s then f ((k.val:ℤ)+1) else 0)=
      if 0<s ∧ s<(h:ℤ)+2 then f s else 0 := by
  by_cases hs:0<s ∧ s<(h:ℤ)+2
  · rw [if_pos hs]
    let i : Fin (h+1):=⟨(s-1).toNat,by omega⟩
    have hi : (i.val:ℤ)+1=s:=by dsimp [i]; omega
    rw [Finset.sum_eq_single i]
    · rw [if_pos hi,hi]
    · intro k _ hk
      apply if_neg
      intro he
      apply hk
      apply Fin.ext
      omega
    · simp
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    intro he
    exact hs (by omega)

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineAdj_mulVec (h : ℕ) (f : ℤ→ℝ)
    (h0:f 0=0) (hM:f ((h:ℤ)+2)=0) (i : Fin (h+1)) :
    (wallSineAdj h *ᵥ (fun k=>f ((k.val:ℤ)+1))) i=
      f (i.val:ℤ)+f ((i.val:ℤ)+2) := by
  unfold Matrix.mulVec dotProduct wallSineAdj
  have he : ∀ k : Fin (h+1),
      (if i.val+1=k.val ∨ k.val+1=i.val then (1:ℝ) else 0)*f ((k.val:ℤ)+1)=
        (if (k.val:ℤ)+1=(i.val:ℤ) then f ((k.val:ℤ)+1) else 0)+
        (if (k.val:ℤ)+1=(i.val:ℤ)+2 then f ((k.val:ℤ)+1) else 0):=by
    intro k
    by_cases ha:i.val+1=k.val
    · have h1 : (k.val:ℤ)+1≠(i.val:ℤ):=by omega
      have h2 : (k.val:ℤ)+1=(i.val:ℤ)+2:=by omega
      simp [ha,h2]
    · by_cases hb:k.val+1=i.val
      · have h1 : (k.val:ℤ)+1=(i.val:ℤ):=by omega
        have h2 : (k.val:ℤ)+1≠(i.val:ℤ)+2:=by omega
        simp [ha,hb,h1]
      · have h1 : (k.val:ℤ)+1≠(i.val:ℤ):=by omega
        have h2 : (k.val:ℤ)+1≠(i.val:ℤ)+2:=by omega
        simp [ha,hb,h1,h2]
  simp only [he,Finset.sum_add_distrib,wallSine_site_sum]
  congr 1
  · split_ifs with hp
    · rfl
    · have h : (i.val:ℤ)=0:=by omega
      rw [h,h0]
  · split_ifs with hp
    · rfl
    · have h : (i.val:ℤ)+2=(h:ℤ)+2:=by omega
      rw [h,hM]

/-- Exact eigenvectors of the actual path graph adjacency matrix. Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSine_eigen (h : ℕ) (j : Fin (h+1)) :
    wallSineAdj h *ᵥ wallSineVec h j=wallSineEigenvalue h j • wallSineVec h j := by
  funext i
  change (wallSineAdj h *ᵥ (fun k=>wallSineAt h j ((k.val:ℤ)+1))) i=
    wallSineEigenvalue h j*wallSineAt h j ((i.val:ℤ)+1)
  rw [wallSineAdj_mulVec _ _ (wallSineAt_wall_zero _ _) (wallSineAt_wall_top _ _)]
  have hrec:=wallSineAt_rec h j ((i.val:ℤ)+1)
  rw [show (i.val:ℤ)+1-1=(i.val:ℤ) by ring,show (i.val:ℤ)+1+1=(i.val:ℤ)+2 by ring] at hrec
  exact hrec

/-- The actual sine eigenvectors are pairwise orthogonal, by the
symmetry of the true path adjacency matrix and strict eigenvalues. Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSine_orthogonal (h : ℕ) (i j : Fin (h+1)) (hij:i≠j) :
    dotProduct (wallSineVec h i) (wallSineVec h j)=0 := by
  have he :
      dotProduct (wallSineVec h i) (wallSineAdj h *ᵥ wallSineVec h j)=
      dotProduct (wallSineAdj h *ᵥ wallSineVec h i) (wallSineVec h j) := by
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,wallSineAdj_transpose]
  rw [wallSine_eigen,wallSine_eigen,dotProduct_smul,smul_dotProduct] at he
  change wallSineEigenvalue h j*dotProduct (wallSineVec h i) (wallSineVec h j)=
      wallSineEigenvalue h i*dotProduct (wallSineVec h i) (wallSineVec h j) at he
  have hne : wallSineEigenvalue h j≠wallSineEigenvalue h i:=
    (wallSineEigenvalue_strictAnti h).injective.ne hij.symm
  have hzero : (wallSineEigenvalue h j-wallSineEigenvalue h i)*
      dotProduct (wallSineVec h i) (wallSineVec h j)=0:=by rw [sub_mul,he,sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- A finite trigonometric telescoping form of the complete
unit-root sum, sufficient for the exact normalization. Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSine_cos_sum_telescoping (θ : ℝ) (m : ℕ) :
    2*Real.sin θ*(∑ k∈range m,Real.cos (2*θ*(k:ℝ)))=
      Real.sin (2*θ*(m:ℝ)-θ)+Real.sin θ := by
  induction m with
  | zero => simp [Real.sin_neg]
  | succ m ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    push_cast
    rw [show 2*θ*((m:ℝ)+1)-θ=2*θ*(m:ℝ)+θ by ring,Real.sin_sub,Real.sin_add]
    ring

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSine_cos_complete_sum (h : ℕ) (j : Fin (h+1)) :
    (∑ k∈range (h+2),Real.cos (2*wallSineTheta h j*(k:ℝ)))=0 := by
  have ht:=wallSine_cos_sum_telescoping (wallSineTheta h j) (h+2)
  have he : 2*wallSineTheta h j*((h+2:ℕ):ℝ)-wallSineTheta h j=
      -wallSineTheta h j+((j.val+1:ℕ):ℝ)*(2*Real.pi):=by
    unfold wallSineTheta
    push_cast
    field_simp
    ring
  rw [he,Real.sin_add_nat_mul_two_pi,Real.sin_neg,neg_add_cancel] at ht
  have hj:=wallSineTheta_bounds h j
  have hsin:=Real.sin_pos_of_pos_of_lt_pi hj.1 hj.2
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSine_cos_legal_sum (h : ℕ) (j : Fin (h+1)) :
    (∑ k : Fin (h+1),Real.cos (2*wallSineTheta h j*((k.val:ℝ)+1)))= -1 := by
  have hsum:=wallSine_cos_complete_sum h j
  rw [show h+2=(h+1)+1 by omega,Finset.sum_range_succ'] at hsum
  simp only [Nat.cast_zero,mul_zero,Real.cos_zero] at hsum
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>Real.cos (2*wallSineTheta h j*((k:ℝ)+1))) (h+1)]
  have he : (∑ k∈range (h+1),Real.cos (2*wallSineTheta h j*((k:ℝ)+1)))=
      ∑ k∈range (h+1),Real.cos (2*wallSineTheta h j*((k+1:ℕ):ℝ)):=by
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    rfl
  rw [he]
  linarith

/-- Exact squared norm of each sine eigenvector: M/2. Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSine_norm_sq (h : ℕ) (j : Fin (h+1)) :
    dotProduct (wallSineVec h j) (wallSineVec h j)=((h:ℝ)+2)/2 := by
  unfold dotProduct
  have hs := wallSine_cos_legal_sum h j
  have he : (∑ k : Fin (h+1),wallSineVec h j k*wallSineVec h j k)=
      ∑ k : Fin (h+1),(1-Real.cos (2*wallSineTheta h j*((k.val:ℝ)+1)))/2 := by
    apply Finset.sum_congr rfl
    intro k _
    unfold wallSineVec wallSineAt
    push_cast
    rw [show 2*wallSineTheta h j*((k.val:ℝ)+1)=2*(wallSineTheta h j*((k.val:ℝ)+1)) by ring,
      Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (wallSineTheta h j*((k.val:ℝ)+1))]
  rw [he]
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hs]
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- Actual transfer vector, not a recurrence surrogate. Math Workspace anchor: h-f3329072664fa936 -/
def wallSineState (h m : ℕ) (i : Fin (h+1)) : ℝ :=
    (wallBoundedCount ((h:ℤ)+2) m ((i.val:ℤ)+1):ℝ)

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineState_zero (h : ℕ) (i : Fin (h+1)) :
    wallSineState h 0 i=if i=0 then 1 else 0 := by
  unfold wallSineState
  rw [wallBoundedCount_zero _ _ (by omega)]
  by_cases hi:i=0
  · subst i; simp
  · have hv : i.val≠0:=fun hh=>hi (Fin.ext hh)
    have hne : (i.val:ℤ)+1≠1:=by omega
    simp [hi,hne]

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineState_succ (h m : ℕ) :
    wallSineAdj h *ᵥ wallSineState h m=wallSineState h (m+1) := by
  funext i
  let M : ℤ := (h:ℤ)+2
  let f : ℤ→ℝ := fun s=>(wallBoundedCount M m s:ℝ)
  have h0 : f 0=0:=by
    unfold f
    rw [wallBoundedCount_outside _ _ _ (by omega),Int.cast_zero]
  have hM : f M=0:=by
    unfold f
    rw [wallBoundedCount_outside _ _ _ (by omega),Int.cast_zero]
  change (wallSineAdj h *ᵥ (fun k=>f ((k.val:ℤ)+1))) i=
      (wallBoundedCount M (m+1) ((i.val:ℤ)+1):ℝ)
  have hMi : 0<(i.val:ℤ)+1 ∧ (i.val:ℤ)+1<M:=by unfold M; omega
  rw [wallSineAdj_mulVec _ _ h0 hM,wallBoundedCount_succ _ _ _ hMi,
    show (i.val:ℤ)+1-1=(i.val:ℤ) by ring,
    show (i.val:ℤ)+1+1=(i.val:ℤ)+2 by ring,Int.cast_add]

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineState_matrix_pow (h m : ℕ) :
    wallSineState h m=(wallSineAdj h)^m *ᵥ wallSineState h 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [←wallSineState_succ h m,ih,pow_succ',Matrix.mulVec_mulVec]

/-- The actual Dyck count is the (1,1) entry of the indicated even
power of the actual path adjacency matrix. Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineAdj_dyck_count (h n : ℕ) :
    ((wallSineAdj h)^(2*n)) 0 0=(boundedDyckCount n h:ℝ) := by
  have he:=congrFun (wallSineState_matrix_pow h (2*n)) (0:Fin (h+1))
  have h0 : wallSineState h (2*n) 0=(boundedDyckCount n h:ℝ):=by
    unfold wallSineState
    change (wallBoundedCount ((h:ℤ)+2) (2*n) 1:ℝ)=_
    rw [wallBoundedCount_eq_Dyck,Int.cast_natCast]
  rw [h0] at he
  rw [he]
  unfold Matrix.mulVec dotProduct
  simp only [wallSineState_zero]
  rw [Finset.sum_eq_single (0:Fin (h+1))]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Source spectral kernel from the actual sine vectors, with the
correct normalization M/2 and all modes, not a recursive definition. Math Workspace anchor: h-f3329072664fa936 -/
def wallSineKernel (h m : ℕ) (s : ℤ) : ℝ :=
    (2/((h:ℝ)+2))*∑ j : Fin (h+1),
      wallSineAt h j 1 * wallSineAt h j s * (wallSineEigenvalue h j)^m

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineKernel_wall_zero (h m : ℕ) :
    wallSineKernel h m 0=0 := by
  simp [wallSineKernel,wallSineAt_wall_zero]

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineKernel_wall_top (h m : ℕ) :
    wallSineKernel h m ((h:ℤ)+2)=0 := by
  simp [wallSineKernel,wallSineAt_wall_top]

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineKernel_succ (h m : ℕ) (s : ℤ) :
    wallSineKernel h (m+1) s=wallSineKernel h m (s-1)+wallSineKernel h m (s+1) := by
  unfold wallSineKernel
  rw [←mul_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  have hr:=wallSineAt_rec h j s
  calc
    _ = wallSineAt h j 1*(wallSineEigenvalue h j)^m*
        (wallSineEigenvalue h j*wallSineAt h j s) := by ring
    _ = _ := by rw [←hr]; ring

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineKernel_initial_site (h : ℕ) (i : Fin (h+1)) :
    wallSineKernel h 0 ((i.val:ℤ)+1)=if i=0 then 1 else 0 := by
  unfold wallSineKernel
  simp only [pow_zero,mul_one]
  have he : (∑ j : Fin (h+1),wallSineAt h j 1*wallSineAt h j ((i.val:ℤ)+1))=
      dotProduct (wallSineVec h 0) (wallSineVec h i):=by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro j _
    rw [wallSineVec_symm h 0 j,wallSineVec_symm h i j]
    rfl
  rw [he]
  by_cases hi:i=0
  · subst i
    rw [if_pos rfl,wallSine_norm_sq]
    field_simp
  · rw [if_neg hi,wallSine_orthogonal h 0 i (by intro he; exact hi he.symm),mul_zero]

/-- Identification with the actual bounded-path counts for every
time and legal position, using the verified true path recurrence. Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineKernel_eq_bounded (h m : ℕ) (s : ℤ) (hs:0≤s ∧ s<=(h:ℤ)+2) :
    wallSineKernel h m s=(wallBoundedCount ((h:ℤ)+2) m s:ℝ) := by
  induction m generalizing s with
  | zero =>
    by_cases h0:s=0
    · subst s; rw [wallSineKernel_wall_zero,wallBoundedCount_outside _ _ _ (by omega),Int.cast_zero]
    · by_cases h1:s=(h:ℤ)+2
      · subst s; rw [wallSineKernel_wall_top,wallBoundedCount_outside _ _ _ (by omega),Int.cast_zero]
      · let i : Fin (h+1):=⟨(s-1).toNat,by omega⟩
        have hi : (i.val:ℤ)+1=s:=by dsimp [i]; omega
        rw [←hi,wallSineKernel_initial_site,wallBoundedCount_zero _ _ (by omega)]
        by_cases hj:i=0
        · subst i; simp
        · have hv : i.val≠0:=fun hh=>hj (Fin.ext hh)
          have hne : (i.val:ℤ)+1≠1:=by omega
          simp [hj,hne]
  | succ m ih =>
    by_cases h0:s=0
    · subst s; rw [wallSineKernel_wall_zero,wallBoundedCount_outside _ _ _ (by omega),Int.cast_zero]
    · by_cases h1:s=(h:ℤ)+2
      · subst s; rw [wallSineKernel_wall_top,wallBoundedCount_outside _ _ _ (by omega),Int.cast_zero]
      · rw [wallSineKernel_succ,wallBoundedCount_succ _ _ _ (by omega),
          ih (s-1) (by omega),ih (s+1) (by omega),Int.cast_add]

/-- Exact source sine spectral formula for all n,h including n=0,
with the ordinary zeroth-power convention even at eigenvalue zero. Math Workspace anchor: h-f3329072664fa936 -/
theorem boundedDyckSine_spectrum (n h : ℕ) :
    (boundedDyckCount n h:ℝ)=
      (2/((h:ℝ)+2))*∑ j : Fin (h+1),
        Real.sin (wallSineTheta h j)^2*(wallSineEigenvalue h j)^(2*n) := by
  have he:=wallSineKernel_eq_bounded h (2*n) 1 (by omega)
  rw [wallBoundedCount_eq_Dyck,Int.cast_natCast] at he
  rw [←he]
  unfold wallSineKernel wallSineAt
  simp only [Int.cast_one,mul_one,pow_two]

/-- Math Workspace anchor: h-f3329072664fa936 -/
def wallSineWeight (h : ℕ) (j : Fin (h+1)) : ℝ :=
    2/((h:ℝ)+2)*Real.sin (wallSineTheta h j)^2

/-- Math Workspace anchor: h-f3329072664fa936 -/
def wallSineBase (h : ℕ) (j : Fin (h+1)) : ℝ :=
    (wallSineEigenvalue h j)^2

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineWeight_pos (h : ℕ) (j : Fin (h+1)) : 0<wallSineWeight h j := by
  have hj:=wallSineTheta_bounds h j
  have hs:=Real.sin_pos_of_pos_of_lt_pi hj.1 hj.2
  unfold wallSineWeight
  positivity

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem boundedDyckSine_weighted (n h : ℕ) :
    (boundedDyckCount n h:ℝ)=∑ j : Fin (h+1),wallSineWeight h j*(wallSineBase h j)^n := by
  rw [boundedDyckSine_spectrum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold wallSineWeight wallSineBase
  rw [pow_mul]
  ring

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineTheta_last (h : ℕ) :
    wallSineTheta h (Fin.last h)=Real.pi-wallSineTheta h 0 := by
  unfold wallSineTheta
  simp only [Fin.val_last,Fin.val_zero,Nat.cast_zero,zero_add,mul_one]
  field_simp
  ring

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineEigenvalue_last (h : ℕ) :
    wallSineEigenvalue h (Fin.last h)= -wallSineEigenvalue h 0 := by
  unfold wallSineEigenvalue
  rw [wallSineTheta_last,Real.cos_pi_sub]
  ring

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineWeight_last (h : ℕ) :
    wallSineWeight h (Fin.last h)=wallSineWeight h 0 := by
  unfold wallSineWeight
  rw [wallSineTheta_last,Real.sin_pi_sub]

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineBase_last (h : ℕ) :
    wallSineBase h (Fin.last h)=wallSineBase h 0 := by
  unfold wallSineBase
  rw [wallSineEigenvalue_last]
  ring

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineEigenvalue_first_pos (h : ℕ) (hh:1≤h) :
    0<wallSineEigenvalue h 0 := by
  have h1 : 0<wallSineTheta h 0:=(wallSineTheta_bounds _ _).1
  have h2 : wallSineTheta h 0<Real.pi/2:=by
    unfold wallSineTheta
    simp only [Fin.val_zero,Nat.cast_zero,zero_add,mul_one]
    have ht:(2:ℝ)<(h:ℝ)+2:=by exact_mod_cast (show 2<h+2 by omega)
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) ht
  unfold wallSineEigenvalue
  have hp:=Real.cos_pos_of_mem_Ioo (show wallSineTheta h 0∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],h2⟩)
  positivity

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineBase_first_pos (h : ℕ) (hh:1≤h) : 0<wallSineBase h 0 := by
  have hv:=wallSineEigenvalue_first_pos h hh
  unfold wallSineBase
  positivity

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineBase_inner_lt (h : ℕ) (j : Fin (h+1)) (h0:j≠0) (hl:j≠Fin.last h) :
    wallSineBase h j<wallSineBase h 0 := by
  have h0' : (0:Fin (h+1))<j:=lt_of_le_of_ne (Fin.zero_le j) h0.symm
  have hl' : j<Fin.last h:=lt_of_le_of_ne (Fin.le_last j) hl
  have h1:=wallSineEigenvalue_strictAnti h h0'
  have h2:=wallSineEigenvalue_strictAnti h hl'
  rw [wallSineEigenvalue_last] at h2
  unfold wallSineBase
  exact sq_lt_sq' h2 h1

/-- The actual set of remaining sine modes after the two endpoints. Math Workspace anchor: h-f3329072664fa936 -/
def wallSineInnerModes (h : ℕ) : Finset (Fin (h+1)) :=
    (Finset.univ.erase 0).erase (Fin.last h)

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSineInnerModes_mem (h : ℕ) (j : Fin (h+1)) :
    j∈wallSineInnerModes h ↔ j≠0 ∧ j≠Fin.last h := by
  simp [wallSineInnerModes,and_comm]

/-- Exact two-endpoint main term, including its factor two. Math Workspace anchor: h-f3329072664fa936 -/
theorem boundedDyckSine_main_remainder (n h : ℕ) (hh:1≤h) :
    (boundedDyckCount n h:ℝ)=
      (2*wallSineWeight h 0)*(wallSineBase h 0)^n+
      ∑ j∈wallSineInnerModes h,wallSineWeight h j*(wallSineBase h j)^n := by
  have hn : (Fin.last h:Fin (h+1))≠0:=by
    intro he
    have hv:=congrArg Fin.val he
    simp at hv
    omega
  have hmem : Fin.last h∈(Finset.univ:Finset (Fin (h+1))).erase 0:=by
    simp [hn]
  rw [boundedDyckSine_weighted,←Finset.sum_erase_add _ _ (Finset.mem_univ (0:Fin (h+1))),
    ←Finset.sum_erase_add _ _ hmem,wallSineWeight_last,wallSineBase_last]
  unfold wallSineInnerModes
  ring

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSine_main_factor (h : ℕ) :
    2*wallSineWeight h 0=4/((h:ℝ)+2)*Real.sin (Real.pi/((h:ℝ)+2))^2 := by
  unfold wallSineWeight wallSineTheta
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,mul_one]
  ring

/-- Math Workspace anchor: h-f3329072664fa936 -/
theorem wallSine_base_factor (h : ℕ) :
    wallSineBase h 0=4*Real.cos (Real.pi/((h:ℝ)+2))^2 := by
  unfold wallSineBase wallSineEigenvalue wallSineTheta
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,mul_one]
  ring

/-- True exponential relative error for the fixed-height leading
term, with a single fixed ratio strictly less than one. Math Workspace anchor: h-f3329072664fa936 -/
theorem boundedDyckSine_relative_error (h : ℕ) (hh:1≤h) :
    ∃ ρ C : ℝ,0≤ρ ∧ ρ<1 ∧ 0≤C ∧
      ∀ n : ℕ,|(boundedDyckCount n h:ℝ)/
        ((2*wallSineWeight h 0)*(wallSineBase h 0)^n)-1|≤C*ρ^n := by
  let B:=wallSineBase h 0
  let W:=2*wallSineWeight h 0
  let T:=wallSineInnerModes h
  have hB : 0<B:=wallSineBase_first_pos h hh
  have hW : 0<W:=by unfold W; have hp:=wallSineWeight_pos h 0; positivity
  let S : Finset ℝ := insert 0 (T.image (fun j=>wallSineBase h j/B))
  have hS : S.Nonempty:=by unfold S; simp
  let ρ:=S.max' hS
  have hρ0 : 0≤ρ:=by
    apply Finset.le_max'
    unfold S; simp
  have hρ1 : ρ<1:=by
    apply (Finset.max'_lt_iff S hS).2
    intro x hx
    unfold S at hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · norm_num
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
      have hj' := (wallSineInnerModes_mem h j).1 hj
      exact (div_lt_one hB).2 (wallSineBase_inner_lt h j hj'.1 hj'.2)
  let C:ℝ:=(∑ j∈T,wallSineWeight h j)/W
  have hC : 0≤C:=by
    unfold C
    exact div_nonneg (Finset.sum_nonneg fun j _=>(wallSineWeight_pos h j).le) hW.le
  refine ⟨ρ,C,hρ0,hρ1,hC,?_⟩
  intro n
  have hmain : 0<W*B^n:=by positivity
  have he:=boundedDyckSine_main_remainder n h hh
  change (boundedDyckCount n h:ℝ)=W*B^n+∑ j∈T,wallSineWeight h j*(wallSineBase h j)^n at he
  have hnonneg : 0≤∑ j∈T,wallSineWeight h j*(wallSineBase h j)^n:=by
    apply Finset.sum_nonneg
    intro j _
    have hw:=wallSineWeight_pos h j
    unfold wallSineBase
    positivity
  have hbound : (∑ j∈T,wallSineWeight h j*(wallSineBase h j)^n)≤
      (∑ j∈T,wallSineWeight h j)*(ρ^n*B^n):=by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hjρ : wallSineBase h j/B≤ρ:=by
      apply Finset.le_max'
      unfold S; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)
    have hbj : 0≤wallSineBase h j:=by unfold wallSineBase; positivity
    have hbase : wallSineBase h j≤ρ*B:=(div_le_iff₀ hB).1 hjρ
    apply mul_le_mul_of_nonneg_left _ (wallSineWeight_pos h j).le
    rw [←mul_pow]
    exact pow_le_pow_left₀ hbj hbase _
  change |(boundedDyckCount n h:ℝ)/(W*B^n)-1|≤C*ρ^n
  have hx : (boundedDyckCount n h:ℝ)/(W*B^n)-1=
      (∑ j∈T,wallSineWeight h j*(wallSineBase h j)^n)/(W*B^n):=by
    rw [he]
    field_simp
    ring
  rw [hx,abs_of_nonneg (div_nonneg hnonneg hmain.le)]
  apply (div_le_iff₀ hmain).2
  have heC : C*ρ^n*(W*B^n)=(∑ j∈T,wallSineWeight h j)*(ρ^n*B^n):=by
    unfold C
    field_simp
  rw [heC]
  exact hbound

/-- At h=1 no remaining modes exist, so the two-endpoint expression
is exactly the whole count, not just asymptotic. Math Workspace anchor: h-f3329072664fa936 -/
theorem boundedDyckSine_height_one_exact (n : ℕ) :
    (boundedDyckCount n 1:ℝ)=
      (2*wallSineWeight 1 0)*(wallSineBase 1 0)^n := by
  rw [boundedDyckSine_main_remainder n 1 (by norm_num)]
  have he : wallSineInnerModes 1=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hh:=(wallSineInnerModes_mem 1 j).1 hj
    have h0:j.val≠0:=fun h=>hh.1 (Fin.ext h)
    have h1:j.val≠1:=fun h=>hh.2 (Fin.ext h)
    omega
  simp [he]

end
end MathLibrary.AnalyticCombinatorics
