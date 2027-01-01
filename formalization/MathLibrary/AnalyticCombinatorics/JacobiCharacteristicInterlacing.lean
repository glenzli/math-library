import MathLibrary.AnalyticCombinatorics.JacobiGaussianQuadrature
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Roots

namespace MathLibrary.AnalyticCombinatorics
open Matrix Polynomial Finset Module
open scoped BigOperators Matrix InnerProductSpace
noncomputable section

/-- On the actual finite eigenvector, the orthogonal polynomial recurrence
is the same as the coordinate propagation, including the first point
outside the truncation. No assumed characteristic-polynomial identity. Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinOrthPoly_eigen_recurrence (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) (l:ℝ) (v:Fin (h+1)→ℝ)
    (he:motzkinJacobi a b h *ᵥ v=l • v) (m:ℕ) (hm:m≤h+1) :
    (motzkinOrthPoly a b m).eval l*v 0=
      motzkinJacobiScale b m*motzkinJacobiExtend h v m := by
  let f:=motzkinJacobiExtend h v
  have hf:(fun i:Fin (h+1)=>f i.val)=v:=by
    funext i
    exact motzkinJacobiExtend_inside h v i
  have hrow(k:ℕ) (hk:k<h+1):
      Real.sqrt (b (k+1))*f (k+1)+a k*f k+
        (if 0<k then Real.sqrt (b k)*f (k-1) else 0)=l*f k := by
    let i:Fin (h+1):=⟨k,hk⟩
    have hh:=congrFun he i
    rw [←hf,motzkinJacobi_mulVec a b h f
      (fun j hj=>motzkinJacobiExtend_outside h v j hj)] at hh
    exact hh
  have hf0:f 0=v 0:=motzkinJacobiExtend_inside h v 0
  change (motzkinOrthPoly a b m).eval l*v 0=motzkinJacobiScale b m*f m
  induction m using Nat.strong_induction_on with
  | h m ih=>
    cases m with
    | zero=>simp [motzkinOrthPoly,motzkinJacobiScale,hf0]
    | succ m=>
      cases m with
      | zero=>
        have hh:=hrow 0 (by omega)
        simp [hf0] at hh
        simp only [motzkinOrthPoly,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
          motzkinJacobiScale_succ,show motzkinJacobiScale b 0=1 by simp [motzkinJacobiScale],one_mul]
        linarith
      | succ m=>
        have hh:=hrow (m+1) (by omega)
        simp only [Nat.zero_lt_succ,if_true,Nat.add_sub_cancel] at hh
        have heq:motzkinJacobiScale b (m+1)*Real.sqrt (b (m+1))=
            b (m+1)*motzkinJacobiScale b m:=by
          rw [motzkinJacobiScale_succ b m,mul_assoc,Real.mul_self_sqrt (hb m).le]
          ring
        rw [motzkinOrthPoly,Polynomial.eval_sub,Polynomial.eval_mul,
          Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
          Polynomial.eval_mul,Polynomial.eval_C,sub_mul,mul_assoc,mul_assoc,
          ih (m+1) (by omega) (by omega),ih m (by omega) (by omega),
          motzkinJacobiScale_succ b (m+1)]
        have hmul:=congrArg (fun x=>motzkinJacobiScale b (m+1)*x) hh
        have heq' := congrArg (fun x=>x*f m) heq
        push_cast at *
        nlinarith only [hmul,heq']

/-- All genuine N eigenvalues are zeros of the Nth actual recurrence polynomial. Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinOrthPoly_node_root (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h:ℕ) (i:Fin (h+1)) :
    (motzkinOrthPoly a b (h+1)).eval (motzkinGaussNode a b h i)=0 := by
  let v:=motzkinGaussVector a b h i
  have hx:=motzkinOrthPoly_eigen_recurrence a b hb h _ v
    (motzkinGaussVector_eigen a b h i) (h+1) (by omega)
  rw [motzkinJacobiExtend_outside h v (h+1) (by omega),mul_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_right (motzkinJacobi_eigen_first_nonzero a b hb h _
    v (motzkinGaussVector_ne_zero a b h i) (motzkinGaussVector_eigen a b h i))

/-- Exact actual characteristic polynomial identity. Compare the genuine
distinct spectral factors with the monic recurrence polynomial of degree N. Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobi_charpoly_eq (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    (motzkinJacobi a b h).charpoly=motzkinOrthPoly a b (h+1) := by
  classical
  let J:=motzkinJacobi a b h
  let p:=motzkinOrthPoly a b (h+1)
  let roots:Multiset ℝ:=(Finset.univ:Finset (Fin (h+1))).val.map (motzkinGaussNode a b h)
  have hp:=motzkinOrthPoly_monic a b (h+1)
  have hnd:roots.Nodup:=Multiset.Nodup.map (motzkinGaussNode_injective a b hb h) (Finset.nodup _)
  have hs:roots≤p.roots:=(Multiset.le_iff_subset hnd).2 (by
    intro x hx
    obtain ⟨i,_,rfl⟩:=Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots hp.1.ne_zero).2 (motzkinOrthPoly_node_root a b hb h i))
  have hd:((roots.map fun x=>X-C x).prod:Polynomial ℝ)∣p:=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hp.1.ne_zero roots).2 hs
  have hJ:J.charpoly=(roots.map fun x=>X-C x).prod:=by
    rw [(motzkinJacobi_hermitian a b h).charpoly_eq]
    simp only [roots,Multiset.map_map,Function.comp_def,motzkinGaussNode,Finset.prod]
    rfl
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le J.charpoly_monic hp.1
    (by rwa [hJ]) (by rw [hp.2,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])).symm

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobi_charpoly_simple_real (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    (motzkinJacobi a b h).charpoly.roots.Nodup ∧
      (motzkinJacobi a b h).charpoly.roots.card=h+1 ∧
      (∀ x:ℝ,(motzkinJacobi a b h).charpoly.eval x=0↔∃ i:Fin (h+1),motzkinGaussNode a b h i=x) := by
  classical
  have hr:(motzkinJacobi a b h).charpoly.roots=
      (Finset.univ:Finset (Fin (h+1))).val.map (motzkinGaussNode a b h):=by
    rw [(motzkinJacobi_hermitian a b h).roots_charpoly_eq_eigenvalues]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [hr]; exact Multiset.Nodup.map (motzkinGaussNode_injective a b hb h) (Finset.nodup _)
  · rw [hr,Multiset.card_map,Finset.card_val,Finset.card_univ,Fintype.card_fin]
  · intro x
    change Polynomial.IsRoot (motzkinJacobi a b h).charpoly x ↔ _
    rw [←Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,hr,Multiset.mem_map]
    simp

/-- Consecutive recurrence polynomials have no common real zero,
by recurrence propagation down to P₀=1. Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinOrthPoly_no_common_root (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (n:ℕ) (x:ℝ) : ¬((motzkinOrthPoly a b n).eval x=0 ∧ (motzkinOrthPoly a b (n+1)).eval x=0) := by
  induction n with
  | zero=>simp [motzkinOrthPoly]
  | succ n ih=>
    rintro ⟨h₁,h₂⟩
    rw [motzkinOrthPoly,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,h₁,mul_zero,zero_sub,neg_eq_zero] at h₂
    have h₀:=(mul_eq_zero.mp h₂).resolve_left (hb n).ne'
    exact ih ⟨h₀,h₁⟩

/-- The genuine spectral theorem lists eigenvalues₀ in descending order.
We merely transport its actual index to Fin N, not impose an order axiom. Math Workspace anchor: h-4a7ef81e3353b36f -/
def motzkinJacobiSortedIndex (h:ℕ) : Fin (h+1) ≃ Fin (h+1) :=
  (finCongr (Fintype.card_fin (h+1)).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
def motzkinJacobiSortedNode (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)):ℝ :=
  motzkinGaussNode a b h (motzkinJacobiSortedIndex h i)

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiSortedNode_antitone (a b:ℕ→ℝ) (h:ℕ) :
    Antitone (motzkinJacobiSortedNode a b h) := by
  intro i j hij
  simp only [motzkinJacobiSortedNode,motzkinGaussNode,Matrix.IsHermitian.eigenvalues,
    motzkinJacobiSortedIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (motzkinJacobi_hermitian a b h).eigenvalues₀_antitone (by exact hij)

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiSortedNode_strictAnti (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    StrictAnti (motzkinJacobiSortedNode a b h) := by
  intro i j hij
  exact lt_of_le_of_ne (motzkinJacobiSortedNode_antitone a b h hij.le) (by
    intro he
    exact hij.ne ((motzkinJacobiSortedIndex h).injective ((motzkinGaussNode_injective a b hb h) he.symm)))

/-- Actual sorted eigenbasis from Mathlib's symmetric spectral theorem. Math Workspace anchor: h-4a7ef81e3353b36f -/
def motzkinJacobiSortedBasis (a b:ℕ→ℝ) (h:ℕ) :
    OrthonormalBasis (Fin (h+1)) ℝ (EuclideanSpace ℝ (Fin (h+1))) :=
  (motzkinJacobi_hermitian a b h).eigenvectorBasis.reindex (motzkinJacobiSortedIndex h).symm

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiSortedBasis_eigen (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)) :
    (motzkinJacobi a b h).toEuclideanLin (motzkinJacobiSortedBasis a b h i)=
      motzkinJacobiSortedNode a b h i • motzkinJacobiSortedBasis a b h i := by
  have hi : motzkinJacobiSortedBasis a b h i =
      (motzkinJacobi_hermitian a b h).eigenvectorBasis (motzkinJacobiSortedIndex h i) := by
    exact OrthonormalBasis.reindex_apply (motzkinJacobi_hermitian a b h).eigenvectorBasis
      (motzkinJacobiSortedIndex h).symm i
  rw [hi]
  apply WithLp.ofLp_injective 2
  change motzkinJacobi a b h *ᵥ motzkinGaussVector a b h (motzkinJacobiSortedIndex h i) =
      motzkinGaussNode a b h (motzkinJacobiSortedIndex h i) •
        motzkinGaussVector a b h (motzkinJacobiSortedIndex h i)
  exact motzkinGaussVector_eigen a b h (motzkinJacobiSortedIndex h i)

/-- Actual real eigenbasis coordinate transform on ordinary finite vectors. Math Workspace anchor: h-4a7ef81e3353b36f -/
def motzkinJacobiCoord (a b:ℕ→ℝ) (h:ℕ) : (Fin (h+1)→ℝ) →ₗ[ℝ] (Fin (h+1)→ℝ) :=
  (WithLp.linearEquiv 2 ℝ _).toLinearMap.comp
    ((motzkinJacobiSortedBasis a b h).repr.toLinearEquiv.toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap)

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiCoord_inner (a b:ℕ→ℝ) (h:ℕ) (v:Fin (h+1)→ℝ) (i:Fin (h+1)) :
    motzkinJacobiCoord a b h v i=
      inner ℝ (motzkinJacobiSortedBasis a b h i) (WithLp.toLp 2 v) :=
  (motzkinJacobiSortedBasis a b h).repr_apply_apply _ _

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiCoord_preserves_square (a b:ℕ→ℝ) (h:ℕ) (v:Fin (h+1)→ℝ) :
    (∑ i, (motzkinJacobiCoord a b h v i)^2)=∑ i,v i^2 := by
  have he:inner ℝ ((motzkinJacobiSortedBasis a b h).repr (WithLp.toLp 2 v))
      ((motzkinJacobiSortedBasis a b h).repr (WithLp.toLp 2 v))=
      inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 v):=
    (motzkinJacobiSortedBasis a b h).repr.inner_map_map _ _
  change inner ℝ (WithLp.toLp 2 (motzkinJacobiCoord a b h v))
      (WithLp.toLp 2 (motzkinJacobiCoord a b h v)) =
    inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 v) at he
  simpa only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, pow_two] using he

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiCoord_mulVec (a b:ℕ→ℝ) (h:ℕ) (v:Fin (h+1)→ℝ) (i:Fin (h+1)):
    motzkinJacobiCoord a b h (motzkinJacobi a b h *ᵥ v) i=
      motzkinJacobiSortedNode a b h i*motzkinJacobiCoord a b h v i := by
  rw [motzkinJacobiCoord_inner,motzkinJacobiCoord_inner]
  change inner ℝ (motzkinJacobiSortedBasis a b h i) ((motzkinJacobi a b h).toEuclideanLin (WithLp.toLp 2 v))=_
  let B : EuclideanSpace ℝ (Fin (h+1)) := motzkinJacobiSortedBasis a b h i
  let w : EuclideanSpace ℝ (Fin (h+1)) := WithLp.toLp 2 v
  let J : EuclideanSpace ℝ (Fin (h+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (h+1)) :=
    (motzkinJacobi a b h).toEuclideanLin
  let l := motzkinJacobiSortedNode a b h i
  have hs : inner ℝ (J B) w = inner ℝ B (J w) :=
    (Matrix.isHermitian_iff_isSymmetric.mp (motzkinJacobi_hermitian a b h)) B w
  have he : J B = l • B := motzkinJacobiSortedBasis_eigen a b h i
  change inner ℝ B (J w) = l * inner ℝ B w
  calc
    _ = inner ℝ (J B) w := hs.symm
    _ = inner ℝ (l • B) w := congrArg (fun x => inner ℝ x w) he
    _ = _ := real_inner_smul_left B w l

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
def motzkinJacobiEnergy (a b:ℕ→ℝ) (h:ℕ) (v:Fin (h+1)→ℝ):ℝ :=
  dotProduct (motzkinJacobi a b h *ᵥ v) v

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiEnergy_spectral (a b:ℕ→ℝ) (h:ℕ) (v:Fin (h+1)→ℝ) :
    motzkinJacobiEnergy a b h v=
      ∑ i,motzkinJacobiSortedNode a b h i*(motzkinJacobiCoord a b h v i)^2 := by
  have he := (motzkinJacobiSortedBasis a b h).repr.inner_map_map
    (WithLp.toLp 2 v) (WithLp.toLp 2 (motzkinJacobi a b h *ᵥ v))
  change inner ℝ (WithLp.toLp 2 (motzkinJacobiCoord a b h v))
      (WithLp.toLp 2 (motzkinJacobiCoord a b h (motzkinJacobi a b h *ᵥ v))) =
    inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (motzkinJacobi a b h *ᵥ v)) at he
  have he' : dotProduct (motzkinJacobiCoord a b h (motzkinJacobi a b h *ᵥ v))
      (motzkinJacobiCoord a b h v) = dotProduct (motzkinJacobi a b h *ᵥ v) v := by
    have hl := EuclideanSpace.inner_toLp_toLp (motzkinJacobiCoord a b h v)
      (motzkinJacobiCoord a b h (motzkinJacobi a b h *ᵥ v))
    have hr := EuclideanSpace.inner_toLp_toLp v (motzkinJacobi a b h *ᵥ v)
    simpa only [star_trivial] using hl.symm.trans (he.trans hr)
  rw [motzkinJacobiEnergy, ←he']
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [motzkinJacobiCoord_mulVec]
  ring

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiEnergy_lower (a b:ℕ→ℝ) (h:ℕ) (v:Fin (h+1)→ℝ) (t:ℝ)
    (hc:∀ i:Fin (h+1),t≤motzkinJacobiSortedNode a b h i ∨ motzkinJacobiCoord a b h v i=0) :
    t*(∑ i,v i^2)≤motzkinJacobiEnergy a b h v := by
  rw [←motzkinJacobiCoord_preserves_square a b h v,motzkinJacobiEnergy_spectral,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases hc i with hi|hi
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · simp [hi]

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiEnergy_upper (a b:ℕ→ℝ) (h:ℕ) (v:Fin (h+1)→ℝ) (t:ℝ)
    (hc:∀ i:Fin (h+1),motzkinJacobiSortedNode a b h i≤t ∨ motzkinJacobiCoord a b h v i=0) :
    motzkinJacobiEnergy a b h v≤t*(∑ i,v i^2) := by
  rw [←motzkinJacobiCoord_preserves_square a b h v,motzkinJacobiEnergy_spectral,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases hc i with hi|hi
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · simp [hi]

/-- Genuine inclusion of the smaller matrix coordinate space into the
larger by appending one zero, preserving both square sum and energy. Math Workspace anchor: h-4a7ef81e3353b36f -/
def motzkinJacobiPad (h:ℕ) : (Fin (h+1)→ℝ) →ₗ[ℝ] (Fin (h+2)→ℝ) where
  toFun v:=Fin.lastCases 0 v
  map_add' v w:=by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  map_smul' c v:=by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiPad_square (h:ℕ) (v:Fin (h+1)→ℝ) :
    (∑ i,(motzkinJacobiPad h v i)^2)=∑ i,v i^2 := by
  rw [Fin.sum_univ_castSucc]
  simp [motzkinJacobiPad]

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiPad_energy (a b:ℕ→ℝ) (h:ℕ) (v:Fin (h+1)→ℝ) :
    motzkinJacobiEnergy a b (h+1) (motzkinJacobiPad h v)=motzkinJacobiEnergy a b h v := by
  unfold motzkinJacobiEnergy dotProduct
  rw [Fin.sum_univ_castSucc]
  simp only [motzkinJacobiPad,LinearMap.coe_mk,AddHom.coe_mk,Fin.lastCases_castSucc,Fin.lastCases_last,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_castSucc]
  simp [motzkinJacobi]

/-- Restriction of the actual sorted eigenbasis coefficients to a contiguous
block, a genuine linear transformation into Fin length → ℝ. Math Workspace anchor: h-4a7ef81e3353b36f -/
def motzkinJacobiCoordBlock (a b:ℕ→ℝ) (h s k:ℕ) (hs:s+k≤h+1) :
    (Fin (h+1)→ℝ) →ₗ[ℝ] (Fin k→ℝ) :=
  LinearMap.pi (fun j=> (LinearMap.proj (R:=ℝ) ⟨s+j.val,by omega⟩).comp (motzkinJacobiCoord a b h))

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiCoordBlock_apply (a b:ℕ→ℝ) (h s k:ℕ) (hs:s+k≤h+1)
    (v:Fin (h+1)→ℝ) (j:Fin k) :
    motzkinJacobiCoordBlock a b h s k hs v j=motzkinJacobiCoord a b h v ⟨s+j.val,by omega⟩:=rfl

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiSquare_pos (h:ℕ) (v:Fin (h+1)→ℝ) (hn:v≠0) :
    0<∑ i,v i^2 := by
  have he:(∑ i,v i^2)=dotProduct v v:=by simp [dotProduct,pow_two]
  rw [he]
  apply lt_of_le_of_ne
  · exact Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
  · exact fun hz=>hn (dotProduct_self_eq_zero.mp hz.symm)

/-- First weak interlacing inequality by the actual dimension argument:
small vector in its first k+1 spectral directions, padded large vector
orthogonal to the large first k directions. Exactly N−1 homogeneous
linear constraints on N-dimensional vectors. Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobi_interlace_upper_weak (a b:ℕ→ℝ) (h:ℕ) (k:Fin (h+1)) :
    motzkinJacobiSortedNode a b h k≤motzkinJacobiSortedNode a b (h+1) k.castSucc := by
  let s:=k.val+1
  let t:=h+1-s
  have hs₁ : s + t ≤ h+1 := by dsimp [s,t]; omega
  have hs₂ : 0 + k.val ≤ h+2 := by omega
  let F: (Fin (h+1)→ℝ) →ₗ[ℝ] ((Fin t→ℝ)×(Fin k.val→ℝ)):=
    (motzkinJacobiCoordBlock a b h s t hs₁).prod
      ((motzkinJacobiCoordBlock a b (h+1) 0 k.val hs₂).comp (motzkinJacobiPad h))
  have hdim:finrank ℝ ((Fin t→ℝ)×(Fin k.val→ℝ))<finrank ℝ (Fin (h+1)→ℝ):=by
    simp only [Module.finrank_prod,Module.finrank_fin_fun]
    dsimp [t,s]; omega
  obtain ⟨v,hv,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f:=F) hdim)
  have hv0:=LinearMap.mem_ker.mp hv
  have hlo:∀ i:Fin (h+1), (k < i) → motzkinJacobiCoord a b h v i=0:=by
    intro i hi
    let j:Fin t:=⟨i.val-s,by dsimp [t,s];omega⟩
    have hz:=congrFun (congrArg Prod.fst hv0) j
    change motzkinJacobiCoordBlock a b h s t hs₁ v j=0 at hz
    rw [motzkinJacobiCoordBlock_apply] at hz
    have he:(⟨s+j.val,by omega⟩:Fin (h+1))=i:=by
      apply Fin.ext; dsimp [j,s]; omega
    rw [he] at hz
    exact hz
  have hhi:∀ i:Fin (h+2), (i < k.castSucc) → motzkinJacobiCoord a b (h+1) (motzkinJacobiPad h v) i=0:=by
    intro i hi
    let j:Fin k.val:=⟨i.val,hi⟩
    have hz:=congrFun (congrArg Prod.snd hv0) j
    change motzkinJacobiCoordBlock a b (h+1) 0 k.val hs₂ (motzkinJacobiPad h v) j=0 at hz
    rw [motzkinJacobiCoordBlock_apply] at hz
    have he:(⟨0+j.val,by omega⟩:Fin (h+2))=i:=by
      apply Fin.ext; dsimp [j]; omega
    rw [he] at hz
    exact hz
  have h1:=motzkinJacobiEnergy_lower a b h v (motzkinJacobiSortedNode a b h k)
    (by
      intro i
      by_cases hi : i ≤ k
      · exact Or.inl (motzkinJacobiSortedNode_antitone a b h hi)
      · exact Or.inr (hlo i (lt_of_not_ge hi)))
  have h2:=motzkinJacobiEnergy_upper a b (h+1) (motzkinJacobiPad h v) (motzkinJacobiSortedNode a b (h+1) k.castSucc)
    (by
      intro i
      by_cases hi : k.castSucc ≤ i
      · exact Or.inl (motzkinJacobiSortedNode_antitone a b (h+1) hi)
      · exact Or.inr (hhi i (lt_of_not_ge hi)))
  rw [motzkinJacobiPad_energy,motzkinJacobiPad_square] at h2
  exact le_of_mul_le_mul_right (h1.trans h2) (motzkinJacobiSquare_pos h v hn)

/-- Other weak inequality: choose small vector in its spectral tail
beginning at k, padded large vector in its first k+2 directions.
Again there are only N−1 linear constraints. Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobi_interlace_lower_weak (a b:ℕ→ℝ) (h:ℕ) (k:Fin (h+1)) :
    motzkinJacobiSortedNode a b (h+1) k.succ≤motzkinJacobiSortedNode a b h k := by
  let s:=k.val+2
  let t:=h+2-s
  have hs₁ : 0 + k.val ≤ h+1 := by omega
  have hs₂ : s + t ≤ h+2 := by dsimp [s,t]; omega
  let F:(Fin (h+1)→ℝ) →ₗ[ℝ] ((Fin k.val→ℝ)×(Fin t→ℝ)):=
    (motzkinJacobiCoordBlock a b h 0 k.val hs₁).prod
      ((motzkinJacobiCoordBlock a b (h+1) s t hs₂).comp (motzkinJacobiPad h))
  have hdim:finrank ℝ ((Fin k.val→ℝ)×(Fin t→ℝ))<finrank ℝ (Fin (h+1)→ℝ):=by
    simp only [Module.finrank_prod,Module.finrank_fin_fun]
    dsimp [t,s]; omega
  obtain ⟨v,hv,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f:=F) hdim)
  have hv0:=LinearMap.mem_ker.mp hv
  have hlo:∀ i:Fin (h+1), (i < k) → motzkinJacobiCoord a b h v i=0:=by
    intro i hi
    let j:Fin k.val:=⟨i.val,hi⟩
    have hz:=congrFun (congrArg Prod.fst hv0) j
    change motzkinJacobiCoordBlock a b h 0 k.val hs₁ v j=0 at hz
    rw [motzkinJacobiCoordBlock_apply] at hz
    have he:(⟨0+j.val,by omega⟩:Fin (h+1))=i:=by
      apply Fin.ext; dsimp [j]; omega
    rw [he] at hz
    exact hz
  have hhi:∀ i:Fin (h+2), (k.succ < i) → motzkinJacobiCoord a b (h+1) (motzkinJacobiPad h v) i=0:=by
    intro i hi
    change k.val + 1 < i.val at hi
    let j:Fin t:=⟨i.val-s,by dsimp [t,s];omega⟩
    have hz:=congrFun (congrArg Prod.snd hv0) j
    change motzkinJacobiCoordBlock a b (h+1) s t hs₂ (motzkinJacobiPad h v) j=0 at hz
    rw [motzkinJacobiCoordBlock_apply] at hz
    have he:(⟨s+j.val,by omega⟩:Fin (h+2))=i:=by
      apply Fin.ext; dsimp [j,s]; omega
    rw [he] at hz
    exact hz
  have h1:=motzkinJacobiEnergy_upper a b h v (motzkinJacobiSortedNode a b h k)
    (by
      intro i
      by_cases hi : k ≤ i
      · exact Or.inl (motzkinJacobiSortedNode_antitone a b h hi)
      · exact Or.inr (hlo i (lt_of_not_ge hi)))
  have h2:=motzkinJacobiEnergy_lower a b (h+1) (motzkinJacobiPad h v) (motzkinJacobiSortedNode a b (h+1) k.succ)
    (by
      intro i
      by_cases hi : i ≤ k.succ
      · exact Or.inl (motzkinJacobiSortedNode_antitone a b (h+1) hi)
      · exact Or.inr (hhi i (lt_of_not_ge hi)))
  rw [motzkinJacobiPad_energy,motzkinJacobiPad_square] at h2
  exact le_of_mul_le_mul_right (h2.trans h1) (motzkinJacobiSquare_pos h v hn)

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobi_sorted_nodes_disjoint (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h:ℕ) (i:Fin (h+1)) (j:Fin (h+2)):
    motzkinJacobiSortedNode a b h i≠motzkinJacobiSortedNode a b (h+1) j := by
  intro he
  have hi:=motzkinOrthPoly_node_root a b hb h (motzkinJacobiSortedIndex h i)
  have hj:=motzkinOrthPoly_node_root a b hb (h+1) (motzkinJacobiSortedIndex (h+1) j)
  change (motzkinOrthPoly a b (h+1)).eval (motzkinJacobiSortedNode a b h i)=0 at hi
  change (motzkinOrthPoly a b (h+2)).eval (motzkinJacobiSortedNode a b (h+1) j)=0 at hj
  rw [←he] at hj
  exact motzkinOrthPoly_no_common_root a b hb (h+1) _ ⟨hi,hj⟩

/-- Strict interlacing in descending order: each old real eigenvalue lies
strictly between its two adjacent new eigenvalues. This is equivalent
to the original increasing convention by reversing finite indices. Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobi_interlace_strict (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ)
    (k:Fin (h+1)):
    motzkinJacobiSortedNode a b (h+1) k.succ<motzkinJacobiSortedNode a b h k ∧
      motzkinJacobiSortedNode a b h k<motzkinJacobiSortedNode a b (h+1) k.castSucc :=
  ⟨lt_of_le_of_ne (motzkinJacobi_interlace_lower_weak a b h k)
    (motzkinJacobi_sorted_nodes_disjoint a b hb h k k.succ).symm,
   lt_of_le_of_ne (motzkinJacobi_interlace_upper_weak a b h k)
    (motzkinJacobi_sorted_nodes_disjoint a b hb h k k.castSucc)⟩

/-- The original increasing enumeration, obtained by reversing the
genuinely sorted descending spectral enumeration. Math Workspace anchor: h-4a7ef81e3353b36f -/
def motzkinJacobiAscendingNode (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)):ℝ :=
  motzkinJacobiSortedNode a b h i.rev

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiAscendingNode_strictMono (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    StrictMono (motzkinJacobiAscendingNode a b h) := by
  intro i j hij
  exact motzkinJacobiSortedNode_strictAnti a b hb h (Fin.rev_lt_rev.mpr hij)

/-- Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiAscendingNode_exhaust (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1))
    (h:ℕ) (x:ℝ) :
    (motzkinJacobi a b h).charpoly.eval x=0↔∃ i:Fin (h+1),motzkinJacobiAscendingNode a b h i=x := by
  rw [(motzkinJacobi_charpoly_simple_real a b hb h).2.2]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨((motzkinJacobiSortedIndex h).symm i).rev,?_⟩
    simpa [motzkinJacobiAscendingNode,motzkinJacobiSortedNode] using hi
  · rintro ⟨i,hi⟩
    exact ⟨motzkinJacobiSortedIndex h i.rev,hi⟩

/-- Strict interlacing in exactly the original increasing convention. Math Workspace anchor: h-4a7ef81e3353b36f -/
theorem motzkinJacobiAscendingNode_interlace (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ)
    (k:Fin (h+1)) :
    motzkinJacobiAscendingNode a b (h+1) k.castSucc<motzkinJacobiAscendingNode a b h k ∧
      motzkinJacobiAscendingNode a b h k<motzkinJacobiAscendingNode a b (h+1) k.succ := by
  simpa only [motzkinJacobiAscendingNode, Fin.rev_castSucc, Fin.rev_succ] using motzkinJacobi_interlace_strict a b hb h k.rev

end
end MathLibrary.AnalyticCombinatorics
