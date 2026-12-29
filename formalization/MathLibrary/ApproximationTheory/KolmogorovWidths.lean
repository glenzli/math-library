import MathLibrary.LinearAlgebra.SchurHorn
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory
open Set Filter Metric
open scoped BigOperators Topology InnerProductSpace Pointwise Matrix
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def kwSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :=
  {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n}

def kwError (V : Submodule ℝ E) (K : Set E) : ℝ :=
  sSup ((fun x=>infDist x (V : Set E)) '' K)

def kwWidth (n : ℕ) (K : Set E) : ℝ :=
  sInf (Set.range (fun V : kwSpace E n=>kwError V.val K))

def kwBounded (K : Set E) : Prop := ∃ R : ℝ,∀ x∈K,‖x‖≤R

omit [InnerProductSpace ℝ E] in
theorem kw_compact_bounded (K : Set E) (hK : IsCompact K) : kwBounded K := by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:E)).mp hK.isBounded
  exact ⟨R,fun x hx=>by simpa using hR hx⟩

theorem kw_distance_norm (V : Submodule ℝ E) (x : E) : infDist x (V : Set E)≤‖x‖ := by
  simpa using Metric.infDist_le_dist_of_mem (x:=x) V.zero_mem

theorem kw_error_bdd (V : Submodule ℝ E) (K : Set E) (hK : kwBounded K) :
    BddAbove ((fun x=>infDist x (V : Set E)) '' K) := by
  obtain ⟨R,hR⟩:=hK
  refine ⟨R,?_⟩; rintro _ ⟨x,hx,rfl⟩
  exact (kw_distance_norm V x).trans (hR x hx)

theorem kw_error_nonneg (V : Submodule ℝ E) (K : Set E) (hne : K.Nonempty) (hK : kwBounded K) :
    0 ≤ kwError V K := by
  obtain ⟨x,hx⟩:=hne
  exact Metric.infDist_nonneg.trans (le_csSup (kw_error_bdd V K hK) ⟨x,hx,rfl⟩)

theorem kw_error_ge (V : Submodule ℝ E) (K : Set E) (hK : kwBounded K) {x : E} (hx : x∈K) :
    infDist x (V : Set E) ≤ kwError V K :=
  le_csSup (kw_error_bdd V K hK) ⟨x,hx,rfl⟩

theorem kw_error_le (V : Submodule ℝ E) (K : Set E) (hne : K.Nonempty) (R : ℝ)
    (h : ∀ x∈K,infDist x (V : Set E) ≤ R) : kwError V K ≤ R := by
  apply csSup_le (hne.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem kw_distance_projection (V : Submodule ℝ E) [V.HasOrthogonalProjection] (x : E) :
    infDist x (V : Set E)=‖x-V.starProjection x‖ := by
  rw [Metric.infDist_eq_iInf,Submodule.starProjection_minimal]
  simp [dist_eq_norm]

theorem kw_projection_distance_le (V : Submodule ℝ E) [V.HasOrthogonalProjection] (x : E)
    (y : E) (hy : y∈V) : ‖x-V.starProjection x‖≤‖x-y‖ := by
  rw [←kw_distance_projection]
  simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x:=x) hy

theorem kw_error_projection (V : Submodule ℝ E) [V.HasOrthogonalProjection] (K : Set E) :
    kwError V K=sSup ((fun x=>‖x-V.starProjection x‖) '' K) := by simp only [kwError,kw_distance_projection]

def kwZero (n : ℕ) : kwSpace E n := ⟨⊥,inferInstance,by simp⟩

theorem kw_width_bdd (n : ℕ) (K : Set E) (hne : K.Nonempty) (hK : kwBounded K) :
    BddBelow (Set.range (fun V : kwSpace E n=>kwError V.val K)) := by
  refine ⟨0,?_⟩; rintro _ ⟨V,rfl⟩
  exact kw_error_nonneg V.val K hne hK

theorem kw_width_nonneg (n : ℕ) (K : Set E) (hne : K.Nonempty) (hK : kwBounded K) :
    0 ≤ kwWidth n K := by
  unfold kwWidth
  apply le_csInf (show (Set.range (fun V : kwSpace E n=>kwError V.val K)).Nonempty from ⟨_,⟨kwZero n,rfl⟩⟩)
  rintro _ ⟨V,rfl⟩
  exact kw_error_nonneg V.val K hne hK

theorem kw_width_le (n : ℕ) (K : Set E) (hne : K.Nonempty) (hK : kwBounded K)
    (V : kwSpace E n) : kwWidth n K ≤ kwError V.val K :=
  csInf_le (kw_width_bdd n K hne hK) ⟨V,rfl⟩

theorem kw_width_lower (n : ℕ) (K : Set E) (R : ℝ) (h : ∀ V : kwSpace E n,R ≤ kwError V.val K) :
    R ≤ kwWidth n K := by
  unfold kwWidth
  apply le_csInf (show (Set.range (fun V : kwSpace E n=>kwError V.val K)).Nonempty from ⟨_,⟨kwZero n,rfl⟩⟩)
  rintro _ ⟨V,rfl⟩
  exact h V

theorem kw_width_approx (n : ℕ) (K : Set E) (η : ℝ) (hη : 0 < η) :
    ∃ V : kwSpace E n,kwError V.val K < kwWidth n K+η := by
  obtain ⟨_,⟨V,rfl⟩,h⟩:=exists_lt_of_csInf_lt (s:=Set.range (fun V : kwSpace E n=>kwError V.val K))
    ⟨_,⟨kwZero n,rfl⟩⟩ (show kwWidth n K < kwWidth n K+η by linarith)
  exact ⟨V,h⟩

theorem kw_width_zero (K : Set E) : kwWidth 0 K=sSup (norm '' K) := by
  have hv (V : kwSpace E 0) : V.val=(⊥ : Submodule ℝ E) := by
    haveI := V.property.1
    exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero V.property.2)
  have hS : Set.range (fun V : kwSpace E 0=>kwError V.val K)={kwError (⊥ : Submodule ℝ E) K} := by
    ext y; constructor
    · rintro ⟨V,rfl⟩; change kwError V.val K∈{kwError ⊥ K}; rw [hv V]; simp
    · intro hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨kwZero 0,rfl⟩
  rw [kwWidth,hS,csInf_singleton,kwError]
  have hbot : ((⊥ : Submodule ℝ E):Set E)={0} := by ext z; simp
  simp [hbot,Metric.infDist_singleton,dist_zero_right]

theorem kw_width_antitone (K : Set E) (hne : K.Nonempty) (hK : kwBounded K) :
    Antitone (fun n=>kwWidth n K) := by
  intro n m hnm
  apply kw_width_lower n K
  intro V
  exact kw_width_le m K hne hK ⟨V.val,V.property.1,V.property.2.trans hnm⟩

/-- Math Workspace anchor: h-bb3058bf79ac892a
任意实 Hilbert 空间非空紧集真实 Kolmogorov 宽度：对维数至多 n 的真实有限维线性子空间，取实际 infDist 的最坏上确界再取下确界，等于正交投影余量公式。零阶等于向量范数上确界，随阶数不增，紧性保证趋零。 -/
theorem kw_width_tendsto_zero (K : Set E) (hne : K.Nonempty) (hK : IsCompact K) :
    Tendsto (fun n=>kwWidth n K) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨S,hS,hcov⟩:=Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (by positivity)
  let V:=Submodule.span ℝ S
  have hV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hS
  let N := Module.finrank ℝ V
  refine ⟨N,fun m hm=>?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (kw_width_nonneg m K hne (kw_compact_bounded K hK))]
  have hbound:=kw_error_le V K hne (ε/2) (fun x hx=>by
    obtain ⟨z,hz,ht⟩:=Set.mem_iUnion₂.mp (hcov hx)
    exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hz)).trans (Metric.mem_ball.mp ht).le)
  exact ((kw_width_le m K hne (kw_compact_bounded K hK) ⟨V,hV,hm⟩).trans hbound).trans_lt (by linarith)

omit [InnerProductSpace ℝ E] in
theorem kw_sum_bounded (K L : Set E) (hK : kwBounded K) (hL : kwBounded L) : kwBounded (K+L) := by
  obtain ⟨R,hR⟩:=hK
  obtain ⟨S,hS⟩:=hL
  refine ⟨R+S,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact (norm_add_le x y).trans (add_le_add (hR x hx) (hS y hy))

theorem kw_error_sum (K L : Set E) (hneK : K.Nonempty) (hneL : L.Nonempty)
    (hK : kwBounded K) (hL : kwBounded L) (V W : Submodule ℝ E) 
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] :
    kwError (V⊔W) (K+L) ≤ kwError V K+kwError W L := by
  apply kw_error_le (V⊔W) (K+L) (hneK.add hneL)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have hmem : V.starProjection x+W.starProjection y∈V⊔W :=
    (V⊔W).add_mem ((show V ≤ V⊔W from le_sup_left) (V.starProjection_apply_mem x)) ((show W ≤ V⊔W from le_sup_right) (W.starProjection_apply_mem y))
  calc
    _ ≤ dist (x+y) (V.starProjection x+W.starProjection y) := Metric.infDist_le_dist_of_mem hmem
    _ = ‖(x-V.starProjection x)+(y-W.starProjection y)‖ := by rw [dist_eq_norm]; congr 1; abel
    _ ≤ ‖x-V.starProjection x‖+‖y-W.starProjection y‖ := norm_add_le _ _
    _ ≤ _ := by rw [←kw_distance_projection,←kw_distance_projection]; exact add_le_add (kw_error_ge V K hK hx) (kw_error_ge W L hL hy)

/-- Math Workspace anchor: h-54c1f6d2ec2d0338
同一实 Hilbert 空间中任意两个非空紧集的真实 Minkowski 和满足 d_{n+m}(K+L)≤d_n(K)+d_m(L)，不要求候选空间相互正交。 -/
theorem kw_width_sum (K L : Set E) (hneK : K.Nonempty) (hneL : L.Nonempty)
    (hK : kwBounded K) (hL : kwBounded L) (n m : ℕ) :
    kwWidth (n+m) (K+L) ≤ kwWidth n K+kwWidth m L := by
  by_contra! hh
  let η:=(kwWidth (n+m) (K+L)-(kwWidth n K+kwWidth m L))/3
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨V,hV⟩:=kw_width_approx n K η hη
  obtain ⟨W,hW⟩:=kw_width_approx m L η hη
  haveI := V.property.1
  haveI := W.property.1
  let U : Submodule ℝ E := V.val ⊔ W.val
  have hdim : Module.finrank ℝ U ≤ n+m := by
    have h:=Submodule.finrank_sup_add_finrank_inf_eq V.val W.val
    have hv:=V.property.2
    have hw:=W.property.2
    change Module.finrank ℝ U+_=_ at h
    omega
  haveI : FiniteDimensional ℝ U := by dsimp [U]; infer_instance
  have hw:=kw_width_le (n+m) (K+L) (hneK.add hneL) (kw_sum_bounded K L hK hL)
    ⟨U,inferInstance,hdim⟩
  have he:=kw_error_sum K L hneK hneL hK hL V.val W.val
  dsimp [η] at hV hW
  change kwWidth (n+m) (K+L) ≤ kwError U (K+L) at hw
  change kwError U (K+L) ≤ _ at he
  linarith

open MathLibrary.LinearAlgebra.SchurHorn

abbrev kwEuclid (M : ℕ) := EuclideanSpace ℝ (Fin M)

def kwAxis {M : ℕ} (i : Fin M) : kwEuclid M := EuclideanSpace.single i 1

def kwVertices {M : ℕ} (a : Fin M→ℝ) : Set (kwEuclid M) :=
  Set.range (fun i=>a i • kwAxis i) ∪ Set.range (fun i=> -(a i • kwAxis i))

def kwHull {M : ℕ} (a : Fin M→ℝ) : Set (kwEuclid M) := convexHull ℝ (kwVertices a)

def kwProjMat {M : ℕ} (V : Submodule ℝ (kwEuclid M)) : Matrix (Fin M) (Fin M) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin M) ℝ).toBasis (EuclideanSpace.basisFun (Fin M) ℝ).toBasis
    V.starProjection.toLinearMap

theorem kw_projMat_projection {M : ℕ} (V : Submodule ℝ (kwEuclid M)) : IsProjection (kwProjMat V) := by
  let b := (EuclideanSpace.basisFun (Fin M) ℝ)
  have hsym : (V.starProjection.toLinearMap).adjoint=V.starProjection.toLinearMap :=
    V.starProjection_isSymmetric.adjoint_eq
  have hs : kwProjMat V=(kwProjMat V)ᴴ := by
    calc
      _ = LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint V.starProjection.toLinearMap) :=
        congrArg (LinearMap.toMatrix b.toBasis b.toBasis) hsym.symm
      _ = _ := LinearMap.toMatrix_adjoint b b V.starProjection.toLinearMap
  refine ⟨?_,?_⟩
  · rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    exact hs.symm
  · unfold kwProjMat
    rw [←LinearMap.toMatrix_comp]
    congr 1
    apply LinearMap.ext
    intro x
    change V.starProjection (V.starProjection x)=V.starProjection x
    exact V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)

theorem kw_projMat_rank {M : ℕ} (V : Submodule ℝ (kwEuclid M)) :
    (kwProjMat V).rank=Module.finrank ℝ V := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun (Fin M) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin M) ℝ).toBasis,kwProjMat,Matrix.toLin_toMatrix]
  change Module.finrank ℝ (LinearMap.range V.starProjection.toLinearMap)=_
  rw [Submodule.range_starProjection]

theorem kw_axis_norm {M : ℕ} (i : Fin M) : ‖kwAxis i‖=1 := by simp [kwAxis]

theorem kw_projMat_diag {M : ℕ} (V : Submodule ℝ (kwEuclid M)) (i : Fin M) :
    kwProjMat V i i=‖V.starProjection (kwAxis i)‖^2 := by
  have h:=projection_diagonal_eq_sq_norm (kw_projMat_projection V) i
  have he : (WithLp.toLp 2 ((kwProjMat V)*ᵥ Pi.single i 1) : kwEuclid M)=V.starProjection (kwAxis i) := by
    change (kwProjMat V).toEuclideanLin (kwAxis i)=_
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,kwProjMat,Matrix.toLin_toMatrix]
    rfl
  rwa [he] at h

theorem kw_axis_dist_sq {M : ℕ} (V : Submodule ℝ (kwEuclid M)) (i : Fin M) (a : ℝ) :
    (infDist (a • kwAxis i) (V:Set (kwEuclid M)))^2=a^2*(1-kwProjMat V i i) := by
  rw [kw_distance_projection,map_smul,←smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,kw_projMat_diag]
  have hh:=Submodule.norm_sq_eq_add_norm_sq_projection (kwAxis i) V
  rw [kw_axis_norm,one_pow] at hh
  change 1=‖V.starProjection (kwAxis i)‖^2+‖Vᗮ.starProjection (kwAxis i)‖^2 at hh
  rw [Submodule.starProjection_orthogonal_val] at hh
  rw [show ‖kwAxis i-V.starProjection (kwAxis i)‖^2=1-‖V.starProjection (kwAxis i)‖^2 by linarith]

theorem kw_matrix_space {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (hP : IsProjection P) :
    ∃ V : Submodule ℝ (kwEuclid M),Module.finrank ℝ V=P.rank ∧ kwProjMat V=P := by
  let A:=P.toEuclideanLin
  let b:=EuclideanSpace.basisFun (Fin M) ℝ
  have hA : A.IsSymmetricProjection := by
    refine ⟨?_,?_⟩
    · change A*A=A
      change A.comp A=A
      dsimp [A]
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      rw [←Matrix.toLin_mul,hP.2]
    · have htr : Pᴴ=P := (Matrix.conjTranspose_eq_transpose_of_trivial P).trans hP.1
      have he : A.adjoint=A := by
        calc
          _ = P.conjTranspose.toEuclideanLin := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint P).symm
          _ = _ := congrArg (fun C : Matrix (Fin M) (Fin M) ℝ=>C.toEuclideanLin) htr
      intro x y
      rw [←LinearMap.adjoint_inner_right,he]
  obtain ⟨hproj,hAproj⟩:=LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hA
  let V := LinearMap.range A
  refine ⟨V,?_,?_⟩
  · rw [Matrix.rank_eq_finrank_range_toLin P b.toBasis b.toBasis]; rfl
  · unfold kwProjMat
    rw [←hAproj]
    exact LinearMap.toMatrix_toLin _ _ _

theorem kw_hull_nonempty {M : ℕ} (hM : 0 < M) (a : Fin M→ℝ) : (kwHull a).Nonempty := by
  let i : Fin M := ⟨0,hM⟩
  exact ⟨a i • kwAxis i,subset_convexHull ℝ _ (Or.inl ⟨i,rfl⟩)⟩

theorem kw_hull_compact {M : ℕ} (a : Fin M→ℝ) : IsCompact (kwHull a) := by
  apply Set.Finite.isCompact_convexHull
  exact (Set.finite_range _).union (Set.finite_range _)

theorem kw_hull_vertex_le {M : ℕ} (a : Fin M→ℝ) (V : Submodule ℝ (kwEuclid M))
    (i : Fin M) : infDist (a i • kwAxis i) (V:Set (kwEuclid M)) ≤ kwError V (kwHull a) :=
  kw_error_ge V _ (kw_compact_bounded _ (kw_hull_compact a)) (subset_convexHull ℝ _ (Or.inl ⟨i,rfl⟩))

theorem kw_hull_bound {M : ℕ} (hM : 0 < M) (a : Fin M→ℝ) (V : Submodule ℝ (kwEuclid M))
    (t : ℝ) (_ht : 0 ≤ t) (h : ∀ i,infDist (a i • kwAxis i) (V:Set (kwEuclid M)) ≤ t) :
    kwError V (kwHull a) ≤ t := by
  apply kw_error_le _ _ (kw_hull_nonempty hM a)
  have hconv : Convex ℝ {z : kwEuclid M | ‖z-V.starProjection z‖≤t} := by
    let A := (ContinuousLinearMap.id ℝ (kwEuclid M)-V.starProjection).toLinearMap
    convert (convex_closedBall (0:kwEuclid M) t).linear_preimage A using 1
    ext z
    simp [A,Metric.mem_closedBall,dist_zero_right]
  have hsub : kwVertices a⊆{z : kwEuclid M | ‖z-V.starProjection z‖≤t} := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · change ‖a i • kwAxis i-V.starProjection (a i • kwAxis i)‖≤t
      rw [←kw_distance_projection]; exact h i
    · change ‖-(a i • kwAxis i)-V.starProjection (-(a i • kwAxis i))‖≤t
      rw [map_neg,show -(a i • kwAxis i)- -V.starProjection (a i • kwAxis i)= -(a i • kwAxis i-V.starProjection (a i • kwAxis i)) by abel,norm_neg,←kw_distance_projection]
      exact h i
  intro z hz
  rw [kw_distance_projection]
  exact convexHull_min hsub hconv hz

theorem kw_hull_error_iff {M : ℕ} (hM : 0 < M) (a : Fin M→ℝ) (V : Submodule ℝ (kwEuclid M))
    (t : ℝ) (ht : 0 ≤ t) :
    kwError V (kwHull a) ≤ t ↔ ∀ i,infDist (a i • kwAxis i) (V:Set (kwEuclid M)) ≤ t :=
  ⟨fun h i=>(kw_hull_vertex_le a V i).trans h,kw_hull_bound hM a V t ht⟩

def kwThreshold {M : ℕ} (a : Fin M→ℝ) (t : ℝ) (i : Fin M) : ℝ := max 0 (1-t^2/(a i)^2)

def kwFeasible {M : ℕ} (a : Fin M→ℝ) (n : ℕ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∑ i,kwThreshold a t i ≤ n}

theorem kw_threshold_bounds {M : ℕ} (a : Fin M→ℝ) (t : ℝ) (i : Fin M) :
    kwThreshold a t i∈Icc 0 1 := by
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem kw_fill_diag {M n : ℕ} (hn : n ≤ M) (l : Fin M→ℝ)
    (hl : ∀ i,l i∈Icc 0 1) (hs : ∑ i,l i ≤ n) :
    ∃ d : Fin M→ℝ,(∀ i,l i ≤ d i ∧ d i∈Icc 0 1) ∧ (∑ i,d i)=(n:ℝ) := by
  let S:=∑ i,l i
  have hs' : S ≤ (n:ℝ) := hs
  have hM : (n:ℝ) ≤ M := by exact_mod_cast hn
  by_cases h:S=(M:ℝ)
  · refine ⟨l,fun i=>⟨le_rfl,hl i⟩,le_antisymm hs (by linarith)⟩
  have hden : 0 < (M:ℝ)-S := sub_pos.mpr (lt_of_le_of_ne (hs'.trans hM) h)
  let r:=((n:ℝ)-S)/((M:ℝ)-S)
  have hr : 0 ≤ r ∧ r ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs') hden.le,(div_le_one hden).mpr (sub_le_sub_right hM _)⟩
  let d:=fun i=>l i+r*(1-l i)
  refine ⟨d,?_,?_⟩
  · intro i
    have h1 := mul_nonneg hr.1 (sub_nonneg.mpr (hl i).2)
    have h2 := mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.mpr (hl i).2)
    dsimp [d]
    exact ⟨by linarith,by linarith [(hl i).1],by linarith⟩
  · unfold d
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change S+r*((M:ℝ)-S)=n
    dsimp [r]
    field_simp
    ring

theorem kw_hull_threshold_necessity {M n : ℕ} (a : Fin M→ℝ) (ha : ∀ i,0 < a i)
    (V : kwSpace (kwEuclid M) n) (t : ℝ) (ht : 0 ≤ t) (h : kwError V.val (kwHull a) ≤ t) :
    t∈kwFeasible a n := by
  let P:=kwProjMat V.val
  have hP :=kw_projMat_projection V.val
  have hrank : P.rank ≤ n := (kw_projMat_rank V.val).trans_le V.property.2
  have htrace:=projection_trace_eq_rank hP
  have hsum : ∑ i,P i i ≤ (n:ℝ) := by
    change P.trace ≤ (n:ℝ)
    rw [htrace]
    exact_mod_cast hrank
  refine ⟨ht,?_⟩
  apply le_trans (Finset.sum_le_sum (fun i _=>?_)) hsum
  have hd:infDist (a i • kwAxis i) (V.val:Set (kwEuclid M)) ≤ t := (kw_hull_vertex_le a V.val i).trans h
  have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hd 2
  rw [kw_axis_dist_sq] at hsq
  have hle : 1-t^2/(a i)^2 ≤ P i i := by
    have hdiv := (le_div_iff₀ (sq_pos_of_pos (ha i))).mpr (show (1-P i i)*(a i)^2 ≤ t^2 by nlinarith)
    linarith
  exact max_le (projection_diagonal_mem_Icc hP i).1 hle

theorem kw_hull_threshold_sufficiency {M n : ℕ} (hM : 0 < M) (hn : n ≤ M) (a : Fin M→ℝ) (ha : ∀ i,0 < a i)
    (t : ℝ) (ht : t∈kwFeasible a n) : ∃ V : kwSpace (kwEuclid M) n,kwError V.val (kwHull a) ≤ t := by
  obtain ⟨d,hd,hs⟩:=kw_fill_diag hn (kwThreshold a t) (kw_threshold_bounds a t) ht.2
  obtain ⟨P,hP,hr,hdiag⟩:=(projection_diagonal_iff hn d).mpr ⟨fun i=>(hd i).2,hs⟩
  obtain ⟨V,hV,hmat⟩:=kw_matrix_space P hP
  refine ⟨⟨V,inferInstance,(hV.trans hr).le⟩,kw_hull_bound hM a V t ht.1 ?_⟩
  intro i
  apply (sq_le_sq₀ Metric.infDist_nonneg ht.1).mp
  rw [kw_axis_dist_sq,hmat]
  have hdi : P i i=d i := congrFun hdiag i
  rw [hdi]
  have hh := (le_max_right (0:ℝ) (1-t^2/(a i)^2)).trans (hd i).1
  have he : 1-d i ≤ t^2/(a i)^2 := by linarith
  have hmul := (le_div_iff₀ (sq_pos_of_pos (ha i))).mp he
  nlinarith

/-- Math Workspace anchor: h-520ce4998f467807
真实欧氏空间中加权坐标凸包，0≤n≤M、M≥1、每个 a_i>0；宽度恰所有 t≥0 且 ∑max(1−t²/a_i²,0)≤n 的下确界。 -/
theorem kw_hull_width_formula {M n : ℕ} (hM : 0 < M) (hn : n ≤ M) (a : Fin M→ℝ) (ha : ∀ i,0 < a i) :
    kwWidth n (kwHull a)=sInf (kwFeasible a n) := by
  have hne:=kw_hull_nonempty hM a
  have hb:=kw_compact_bounded _ (kw_hull_compact a)
  have hF : (kwFeasible a n).Nonempty :=
    ⟨_,kw_hull_threshold_necessity a ha (kwZero n) _ (kw_error_nonneg _ _ hne hb) le_rfl⟩
  have hFb : BddBelow (kwFeasible a n) := ⟨0,fun _ ht=>ht.1⟩
  apply le_antisymm
  · apply le_csInf hF
    intro t ht
    obtain ⟨V,hV⟩:=kw_hull_threshold_sufficiency hM hn a ha t ht
    exact (kw_width_le n _ hne hb V).trans hV
  · apply kw_width_lower n
    intro V
    exact csInf_le hFb (kw_hull_threshold_necessity a ha V _ (kw_error_nonneg _ _ hne hb) le_rfl)

theorem kw_unweighted_feasible {M n : ℕ} (hM : 0 < M) (hn : n ≤ M) (t : ℝ) (ht : 0 ≤ t) :
    t∈kwFeasible (fun _ : Fin M=>1) n ↔ Real.sqrt (1-(n:ℝ)/M) ≤ t := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hn' : (n:ℝ) ≤ M := by exact_mod_cast hn
  have hnonneg : 0 ≤ 1-(n:ℝ)/M := sub_nonneg.mpr ((div_le_one hM').mpr hn')
  have hs : (Real.sqrt (1-(n:ℝ)/M))^2=1-(n:ℝ)/M := Real.sq_sqrt hnonneg
  have hspos:=Real.sqrt_nonneg (1-(n:ℝ)/M)
  change (0 ≤ t ∧ (∑ i : Fin M,max 0 (1-t^2/(1:ℝ)^2)) ≤ (n:ℝ)) ↔ _
  simp only [ht,true_and,one_pow,div_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (1-t^2)) hM'.le
    have h2 : 1-t^2 ≤ (n:ℝ)/M := (le_div_iff₀ hM').mpr (by nlinarith [h1.trans h])
    exact (sq_le_sq₀ hspos ht).mp (by linarith)
  · intro h
    have h2:1-(n:ℝ)/M ≤ t^2 := hs.symm.le.trans (pow_le_pow_left₀ hspos h 2)
    have h3 : 1-t^2 ≤ (n:ℝ)/M := by linarith
    have h4:=max_le (div_nonneg (by positivity : 0 ≤ (n:ℝ)) hM'.le) h3
    exact (mul_le_mul_of_nonneg_left h4 hM'.le).trans_eq (by field_simp)

/-- Math Workspace anchor: h-960bf3f94632453e
M>0 无权坐标凸包的真实宽度 √(1−n/M)；若 n<M，任何仅保留不超过 n 个坐标的子空间误差仍等于 1，而混合坐标可以严格减小（正维时）。 -/
theorem kw_unweighted_width {M n : ℕ} (hM : 0 < M) (hn : n ≤ M) :
    kwWidth n (kwHull (fun _ : Fin M=>1))=Real.sqrt (1-(n:ℝ)/M) := by
  rw [kw_hull_width_formula hM hn _ (by intro; norm_num)]
  apply le_antisymm
  · apply csInf_le ⟨0,fun _ ht=>ht.1⟩
    exact (kw_unweighted_feasible hM hn _ (Real.sqrt_nonneg _)).mpr le_rfl
  · apply le_csInf ⟨_,(kw_unweighted_feasible hM hn _ (Real.sqrt_nonneg _)).mpr le_rfl⟩
    intro t ht
    exact (kw_unweighted_feasible hM hn t ht.1).mp ht

def kwAxisSpace {M : ℕ} (S : Finset (Fin M)) : Submodule ℝ (kwEuclid M) := Submodule.span ℝ (kwAxis '' (S : Set (Fin M)))

theorem kw_axis_orthonormal {M : ℕ} : Orthonormal ℝ (kwAxis : Fin M→kwEuclid M) := EuclideanSpace.orthonormal_single

theorem kw_axis_missed {M : ℕ} (S : Finset (Fin M)) (i : Fin M) (hi : i∉S) :
    infDist (kwAxis i) (kwAxisSpace S : Set (kwEuclid M))=1 := by
  have hsub:kwAxisSpace S ≤ (ℝ ∙ kwAxis i)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    exact kw_axis_orthonormal.inner_eq_zero (fun h=>hi (h ▸ hj))
  have hmem:kwAxis i∈(kwAxisSpace S)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hsub hv)
  rw [kw_distance_projection,(Submodule.starProjection_apply_eq_zero_iff _).mpr hmem,sub_zero,kw_axis_norm]

theorem kw_coordinate_error {M : ℕ} (hM : 0 < M) (S : Finset (Fin M)) (hS : S.card < M) :
    kwError (kwAxisSpace S) (kwHull (fun _ : Fin M=>1))=1 := by
  have hne : ∃ i : Fin M,i∉S := by
    by_contra! h
    have he:S=Finset.univ := Finset.eq_univ_of_forall h
    rw [he,Finset.card_univ,Fintype.card_fin] at hS
    omega
  obtain ⟨i,hi⟩:=hne
  apply le_antisymm
  · apply kw_hull_bound hM _ _ 1 (by norm_num)
    intro j
    rw [one_smul]
    exact (kw_distance_norm _ _).trans_eq (kw_axis_norm j)
  · have h := kw_hull_vertex_le (fun _ : Fin M=>1) (kwAxisSpace S) i
    rwa [one_smul,kw_axis_missed S i hi] at h

def kwUniformNormal (M : ℕ) : kwEuclid M := WithLp.toLp 2 (fun _=>1/Real.sqrt M)

theorem kw_uniform_normal_norm {M : ℕ} (hM : 0 < M) : ‖kwUniformNormal M‖=1 := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hs:=Real.sq_sqrt hM'.le
  have hh : ‖kwUniformNormal M‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ _i : Fin M,(1/Real.sqrt M)^2)=1
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,one_pow,hs]
    field_simp
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using hh)

def kwUniformPlane (M : ℕ) : Submodule ℝ (kwEuclid M) := (ℝ ∙ kwUniformNormal M)ᗮ

theorem kw_uniform_plane_dim {M : ℕ} (hM : 0 < M) : Module.finrank ℝ (kwUniformPlane M)=M-1 := by
  have hn : kwUniformNormal M≠0 := by intro h; have hh:=kw_uniform_normal_norm hM; rw [h,norm_zero] at hh; norm_num at hh
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ kwUniformNormal M)
  rw [finrank_span_singleton hn,finrank_euclideanSpace_fin] at h
  change 1+Module.finrank ℝ (kwUniformPlane M)=M at h
  omega

theorem kw_inner_axis {M : ℕ} (v : kwEuclid M) (i : Fin M) :
    ⟪v,kwAxis i⟫_ℝ=v.ofLp i := by
  simpa [kwAxis] using (EuclideanSpace.inner_single_right (𝕜:=ℝ) i 1 v)

theorem kw_uniform_plane_eq_sum {M : ℕ} (hM : 0 < M) (v : kwEuclid M) :
    v∈kwUniformPlane M ↔ (∑ i,v.ofLp i)=0 := by
  rw [kwUniformPlane,Submodule.mem_orthogonal_singleton_iff_inner_right]
  have he : ⟪kwUniformNormal M,v⟫_ℝ = ∑ i,(1/Real.sqrt (M:ℝ))*v.ofLp i := by
    simpa [kwUniformNormal, dotProduct, mul_comm, star_trivial] using
      (EuclideanSpace.inner_eq_star_dotProduct (kwUniformNormal M) v)
  rw [he,←Finset.mul_sum,mul_eq_zero]
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  simp [Nat.ne_of_gt hM]

theorem kw_unit_line_proj_norm (u x : E) (hu : ‖u‖=1) :
    ‖(ℝ ∙ u).starProjection x‖=|⟪u,x⟫_ℝ| := by
  simp [Submodule.starProjection_singleton ℝ,hu,norm_smul]

theorem kw_unit_line_dist_sq (u x : E) (hu : ‖u‖=1) :
    (infDist x ((ℝ ∙ u):Set E))^2=‖x‖^2-⟪u,x⟫_ℝ^2 := by
  rw [kw_distance_projection]
  have hh:=Submodule.norm_sq_eq_add_norm_sq_projection x (ℝ ∙ u)
  change ‖x‖^2=‖(ℝ ∙ u).starProjection x‖^2+‖((ℝ ∙ u)ᗮ).starProjection x‖^2 at hh
  rw [kw_unit_line_proj_norm u x hu,sq_abs,Submodule.starProjection_orthogonal_val] at hh
  linarith

theorem kw_uniform_plane_vertex {M : ℕ} (hM : 0 < M) (i : Fin M) :
    infDist (kwAxis i) (kwUniformPlane M:Set (kwEuclid M))=1/Real.sqrt M ∧
      infDist (-kwAxis i) (kwUniformPlane M:Set (kwEuclid M))=1/Real.sqrt M := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  constructor
  · rw [kw_distance_projection,kwUniformPlane,Submodule.starProjection_orthogonal_val,sub_sub_cancel,kw_unit_line_proj_norm _ _ (kw_uniform_normal_norm hM),kw_inner_axis]
    simp [kwUniformNormal]
  · rw [kw_distance_projection,kwUniformPlane,Submodule.starProjection_orthogonal_val,sub_sub_cancel,map_neg,norm_neg,kw_unit_line_proj_norm _ _ (kw_uniform_normal_norm hM),kw_inner_axis]
    simp [kwUniformNormal]

/-- Math Workspace anchor: h-cca69cf46c02ad3f
对 M≥1 无权坐标凸包，真实 d_{M−1}=1/√M；法向量 (1,…,1)/√M 的正交补确为 ∑x_i=0 的超平面，维数为 M−1。每个正负顶点距离恰1/√M，真实最坏误差达到。 -/
theorem kw_uniform_plane_optimal {M : ℕ} (hM : 0 < M) :
    kwWidth (M-1) (kwHull (fun _ : Fin M=>1))=1/Real.sqrt M ∧
      kwError (kwUniformPlane M) (kwHull (fun _ : Fin M=>1))=1/Real.sqrt M := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have h := kw_unweighted_width hM (Nat.sub_le M 1)
  have he : Real.sqrt (1-((M-1:ℕ):ℝ)/M)=1/Real.sqrt M := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hM').mpr (by exact_mod_cast Nat.sub_le M 1))),div_pow,one_pow,Real.sq_sqrt hM'.le,Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_one]
    field_simp
    ring
  rw [he] at h
  refine ⟨h,le_antisymm ?_ ?_⟩
  · apply kw_hull_bound hM _ _ _ (by positivity)
    intro i; rw [one_smul]; exact (kw_uniform_plane_vertex hM i).1.le
  · rw [←h]
    exact kw_width_le (M-1) _ (kw_hull_nonempty hM _) (kw_compact_bounded _ (kw_hull_compact _))
      ⟨kwUniformPlane M,inferInstance,(kw_uniform_plane_dim hM).le⟩

def kwTripleA (i : Fin 3) : ℝ := if i.val=0 then 3 else if i.val=1 then 2 else 1

def kwTripleU : kwEuclid 3 := WithLp.toLp 2 (fun i=>if i.val=0 then 3/Real.sqrt 13 else if i.val=1 then 2/Real.sqrt 13 else 0)

def kwTripleT : ℝ := 6/Real.sqrt 13

theorem kw_triple_t : 1 < kwTripleT ∧ kwTripleT < 2 ∧ kwTripleT^2=36/13 := by
  have hs:Real.sqrt 13^2=13 := Real.sq_sqrt (by norm_num)
  have hp:0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hsq:kwTripleT^2=36/13 := by unfold kwTripleT; rw [div_pow,hs]; norm_num
  have ht : 0 < kwTripleT := by unfold kwTripleT; positivity
  exact ⟨(sq_lt_sq₀ (by norm_num) ht.le).mp (by rw [hsq]; norm_num),
    (sq_lt_sq₀ ht.le (by norm_num)).mp (by rw [hsq]; norm_num),hsq⟩

theorem kw_triple_a_pos (i : Fin 3) : 0 < kwTripleA i := by fin_cases i <;> norm_num [kwTripleA]

theorem kw_triple_u_norm : ‖kwTripleU‖=1 := by
  have hs:Real.sqrt 13^2=13 := Real.sq_sqrt (by norm_num)
  have hh : ‖kwTripleU‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (3/Real.sqrt 13)^2+(2/Real.sqrt 13)^2+0^2=1
    rw [div_pow,div_pow,hs]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using hh)

theorem kw_line_axis_dist_sq {M : ℕ} (u : kwEuclid M) (hu : ‖u‖=1) (i : Fin M) (a : ℝ) :
    (infDist (a • kwAxis i) ((ℝ ∙ u):Set (kwEuclid M)))^2=a^2*(1-(u.ofLp i)^2) := by
  rw [kw_unit_line_dist_sq u _ hu,norm_smul,kw_axis_norm,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right,kw_inner_axis]
  ring

theorem kw_triple_vertex_distances :
    (infDist (kwTripleA 0 • kwAxis 0) ((ℝ ∙ kwTripleU):Set (kwEuclid 3)))^2=36/13 ∧
    (infDist (kwTripleA 1 • kwAxis 1) ((ℝ ∙ kwTripleU):Set (kwEuclid 3)))^2=36/13 ∧
    (infDist (kwTripleA 2 • kwAxis 2) ((ℝ ∙ kwTripleU):Set (kwEuclid 3)))^2=1 := by
  have hs:Real.sqrt 13^2=13 := Real.sq_sqrt (by norm_num)
  rw [kw_line_axis_dist_sq kwTripleU kw_triple_u_norm,kw_line_axis_dist_sq kwTripleU kw_triple_u_norm,
      kw_line_axis_dist_sq kwTripleU kw_triple_u_norm]
  norm_num [kwTripleA,kwTripleU,div_pow,hs]; decide

theorem kw_triple_feasible_min (t : ℝ) (ht : t∈kwFeasible kwTripleA 1) : kwTripleT ≤ t := by
  have hh:=ht.2
  rw [Fin.sum_univ_three] at hh
  norm_num [kwThreshold,kwTripleA] at hh
  have h1:=le_max_right (0:ℝ) (1-t^2/9)
  have h2:=le_max_right (0:ℝ) (1-t^2/4)
  have h3:=le_max_left (0:ℝ) (1-t^2)
  have hsq : 36/13 ≤ t^2 := by linarith
  apply (sq_le_sq₀ (le_of_lt (by linarith [kw_triple_t.1] : 0 < kwTripleT)) ht.1).mp
  rwa [kw_triple_t.2.2]

theorem kw_triple_feasible : kwTripleT∈kwFeasible kwTripleA 1 := by
  refine ⟨by linarith [kw_triple_t.1],?_⟩
  rw [Fin.sum_univ_three]
  norm_num [kwThreshold,kwTripleA,kw_triple_t.2.2,max_def]

/-- Math Workspace anchor: h-124aa38b576aed7f
实际 a=(3,2,1) 的加权坐标凸包宽度 d₁=6/√13，严格位于 (1,2)；单位向量 (3,2,0)/√13 所张直线达到，三正顶点距离平方36/13、36/13、1。 -/
theorem kw_triple_width :
    kwWidth 1 (kwHull kwTripleA)=kwTripleT ∧ kwError (ℝ ∙ kwTripleU) (kwHull kwTripleA)=kwTripleT := by
  have h : kwWidth 1 (kwHull kwTripleA)=kwTripleT := by
    rw [kw_hull_width_formula (by decide : 0 < 3) (by decide : 1 ≤ 3) _ kw_triple_a_pos]
    exact le_antisymm (csInf_le ⟨0,fun _ ht=>ht.1⟩ kw_triple_feasible)
      (le_csInf ⟨_,kw_triple_feasible⟩ kw_triple_feasible_min)
  have hT : 0 ≤ kwTripleT := by linarith [kw_triple_t.1]
  refine ⟨h,le_antisymm (kw_hull_bound (by decide) kwTripleA (ℝ ∙ kwTripleU) kwTripleT hT ?_) ?_⟩
  · intro i
    apply (sq_le_sq₀ Metric.infDist_nonneg hT).mp
    fin_cases i
    · exact kw_triple_vertex_distances.1.trans_le kw_triple_t.2.2.symm.le
    · exact kw_triple_vertex_distances.2.1.trans_le kw_triple_t.2.2.symm.le
    · exact kw_triple_vertex_distances.2.2.trans_le (by rw [kw_triple_t.2.2]; norm_num)
  · rw [←h]
    have hne:kwTripleU≠0 := by intro he; have hh:=kw_triple_u_norm; rw [he,norm_zero] at hh; norm_num at hh
    exact kw_width_le 1 _ (kw_hull_nonempty (by decide) _) (kw_compact_bounded _ (kw_hull_compact _))
      ⟨ℝ ∙ kwTripleU,inferInstance,(finrank_span_singleton hne).le⟩

section Operators
variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def kwUnitImage (T : G→L[ℝ] H) : Set H := T '' closedBall 0 1

omit [CompleteSpace G] [CompleteSpace H] in
theorem kw_unit_image_nonempty (T : G→L[ℝ] H) : (kwUnitImage T).Nonempty := ⟨0,⟨0,by simp,by simp⟩⟩

omit [CompleteSpace G] [CompleteSpace H] in
theorem kw_unit_image_bounded (T : G→L[ℝ] H) : kwBounded (kwUnitImage T) := by
  refine ⟨‖T‖,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (T.le_opNorm x).trans ((mul_le_mul_of_nonneg_left (by simpa using hx : ‖x‖≤1) (norm_nonneg _)).trans_eq (mul_one _))

def kwGram (T : G→L[ℝ] H) : G→L[ℝ] G := T.adjoint.comp T

theorem kw_gram_symmetric (T : G→L[ℝ] H) : (kwGram T).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪T.adjoint (T x),y⟫_ℝ=⟪x,T.adjoint (T y)⟫_ℝ
  rw [T.adjoint_inner_left,T.adjoint_inner_right]

theorem kw_gram_norm_sq (T : G→L[ℝ] H) (x : G) : ⟪x,kwGram T x⟫_ℝ=‖T x‖^2 := by
  change ⟪x,T.adjoint (T x)⟫_ℝ=_
  rw [T.adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem kw_gram_compact (T : G→L[ℝ] H) (hT : IsCompactOperator T) : IsCompactOperator (kwGram T) :=
  hT.clm_comp T.adjoint

def kwEigFamily (S : G→L[ℝ] G) (k : ℕ) (t : ℝ) : Prop :=
  ∃ u : Fin k→G,∃ lam : Fin k→ℝ,Orthonormal ℝ u ∧ ∀ i,t^2 < lam i ∧ S (u i)=lam i • u i

def kwSingularThreshold (T : G→L[ℝ] H) (n : ℕ) : Set ℝ :=
  insert 0 {t | 0 < t ∧ kwEigFamily (kwGram T) (n+1) t}

def kwSingularValue (T : G→L[ℝ] H) (n : ℕ) : ℝ :=
  sSup (kwSingularThreshold T n)

theorem kw_eig_norm (T : G→L[ℝ] H) (u : G) (lam : ℝ) (hu : ‖u‖=1) (he : kwGram T u=lam • u) :
    ‖T u‖^2=lam := by
  rw [←kw_gram_norm_sq,he,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]

theorem kw_singular_threshold_bdd (T : G→L[ℝ] H) (n : ℕ) : BddAbove (kwSingularThreshold T n) := by
  refine ⟨‖T‖,?_⟩
  rintro t (rfl|⟨ht,u,lam,hu,he⟩)
  · exact norm_nonneg _
  · have hh:=T.le_opNorm (u 0)
    rw [hu.norm_eq_one,mul_one] at hh
    have hlam:=kw_eig_norm T (u 0) (lam 0) (hu.norm_eq_one 0) (he 0).2
    exact ((sq_lt_sq₀ ht.le (norm_nonneg _)).mp ((he 0).1.trans_eq hlam.symm)).le.trans hh

theorem kw_singular_nonneg (T : G→L[ℝ] H) (n : ℕ) : 0 ≤ kwSingularValue T n :=
  le_csSup (kw_singular_threshold_bdd T n) (Set.mem_insert 0 _)

theorem kw_eig_span_bound (T : G→L[ℝ] H) (k : ℕ) (t : ℝ) (u : Fin k→G) (lam : Fin k→ℝ)
    (hu : Orthonormal ℝ u) (he : ∀ i,t^2 ≤ lam i ∧ kwGram T (u i)=lam i • u i)
    (x : G) (hx : x∈Submodule.span ℝ (Set.range u)) :
    t^2*‖x‖^2≤‖T x‖^2 := by
  obtain ⟨c,rfl⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hc : ‖∑ i,c i • u i‖^2=∑ i,(c i)^2 := by
    rw [←real_inner_self_eq_norm_sq,hu.inner_sum c c Finset.univ]
    simp [pow_two]
  have hS : kwGram T (∑ i,c i • u i)=∑ i,(c i*lam i) • u i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,(he i).2,smul_smul]
  rw [hc,←kw_gram_norm_sq,hS,hu.inner_sum c (fun i=>c i*lam i) Finset.univ,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [starRingEnd_apply,star_trivial]
  nlinarith [mul_nonneg (sq_nonneg (c i)) (sub_nonneg.mpr (he i).1)]

omit [CompleteSpace G] [CompleteSpace H] in
theorem kw_finite_kernel {n : ℕ} (u : Fin (n+1)→G) (hu : Orthonormal ℝ u)
    (T : G→L[ℝ] H) (V : Submodule ℝ H) [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V ≤ n) :
    ∃ x∈Submodule.span ℝ (Set.range u),‖x‖=1 ∧ V.starProjection (T x)=0 := by
  let W:=Submodule.span ℝ (Set.range u)
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let A : W→ₗ[ℝ] V := V.orthogonalProjection.toLinearMap.comp (T.toLinearMap.comp W.subtype)
  have hdim : Module.finrank ℝ W=n+1 := by rw [finrank_span_eq_card hu.linearIndependent,Fintype.card_fin]
  have hr : Module.finrank ℝ A.range ≤ n := (Submodule.finrank_le _).trans hV
  have hk : A.ker≠⊥ := by
    intro he
    have hh:=A.finrank_range_add_finrank_ker
    rw [he,finrank_bot,add_zero,hdim] at hh
    omega
  obtain ⟨z,hz,hz0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hnorm : 0<‖z‖ := norm_pos_iff.mpr hz0
  let y : W := ‖z‖⁻¹ • z
  have hy : ‖y‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnorm.le),inv_mul_cancel₀ hnorm.ne']
  have hyA : A y=0 := by dsimp [y]; rw [map_smul,LinearMap.mem_ker.mp hz,smul_zero]
  refine ⟨y.val,y.property,hy,?_⟩
  exact congrArg Subtype.val hyA

theorem kw_family_lower (T : G→L[ℝ] H) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (u : Fin (n+1)→G) (lam : Fin (n+1)→ℝ) (hu : Orthonormal ℝ u)
    (he : ∀ i,t^2 ≤ lam i ∧ kwGram T (u i)=lam i • u i) :
    t ≤ kwWidth n (kwUnitImage T) := by
  apply kw_width_lower
  intro V
  haveI := V.property.1
  obtain ⟨x,hx,hn,hP⟩:=kw_finite_kernel u hu T V.val V.property.2
  have hh:=kw_eig_span_bound T (n+1) t u lam hu he x hx
  rw [hn,one_pow,mul_one] at hh
  have hi : T x∈kwUnitImage T := ⟨x,by simp [hn],rfl⟩
  have hg := kw_error_ge V.val _ (kw_unit_image_bounded T) hi
  rw [kw_distance_projection,hP,sub_zero] at hg
  exact ((sq_le_sq₀ ht (norm_nonneg _)).mp hh).trans hg

theorem kw_singular_lower (T : G→L[ℝ] H) (n : ℕ) : kwSingularValue T n ≤ kwWidth n (kwUnitImage T) := by
  apply csSup_le ⟨0,Set.mem_insert 0 _⟩
  rintro t (rfl|⟨ht,u,lam,hu,he⟩)
  · exact kw_width_nonneg _ _ (kw_unit_image_nonempty T) (kw_unit_image_bounded T)
  · exact kw_family_lower T n t ht.le u lam hu (fun i=>⟨(he i).1.le,(he i).2⟩)

theorem kw_no_family_above (T : G→L[ℝ] H) (n : ℕ) (t : ℝ) (ht : kwSingularValue T n < t) :
    ¬kwEigFamily (kwGram T) (n+1) t := by
  intro he
  exact (not_le_of_gt ht) (le_csSup (kw_singular_threshold_bdd T n) (Or.inr ⟨(kw_singular_nonneg T n).trans_lt ht,he⟩))

omit [CompleteSpace G] in
theorem kw_maximal_family (S : G→L[ℝ] G) (t : ℝ) (n : ℕ) (hn : ¬kwEigFamily S (n+1) t) :
    ∃ k ≤ n,kwEigFamily S k t ∧ ¬kwEigFamily S (k+1) t := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,Orthonormal.of_isEmpty _,fun i=>Fin.elim0 i⟩,hn⟩
  | succ n ih =>
    by_cases h:kwEigFamily S (n+1) t
    · exact ⟨n+1,le_rfl,h,hn⟩
    obtain ⟨k,hk,h1,h2⟩:=ih h
    exact ⟨k,hk.trans (Nat.le_succ _),h1,h2⟩

omit [CompleteSpace G] in
theorem kw_eig_span_invariant (S : G→L[ℝ] G) {k : ℕ} (u : Fin k→G) (lam : Fin k→ℝ)
    (he : ∀ i,S (u i)=lam i • u i) (x : G) (hx : x∈Submodule.span ℝ (Set.range u)) :
    S x∈Submodule.span ℝ (Set.range u) := by
  obtain ⟨c,rfl⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,he i]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

omit [CompleteSpace G] in
theorem kw_complement_invariant (S : G→L[ℝ] G) (hS : S.toLinearMap.IsSymmetric) {k : ℕ}
    (u : Fin k→G) (lam : Fin k→ℝ) (he : ∀ i,S (u i)=lam i • u i)
    (x : G) (hx : x∈(Submodule.span ℝ (Set.range u))ᗮ) :
    S x∈(Submodule.span ℝ (Set.range u))ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hh:=hx (S y) (kw_eig_span_invariant S u lam he y hy)
  exact (hS y x).symm.trans hh

omit [CompleteSpace G] in
theorem kw_extend_family (S : G→L[ℝ] G) {k : ℕ} (t : ℝ) (u : Fin k→G) (lam : Fin k→ℝ)
    (hu : Orthonormal ℝ u) (he : ∀ i,t^2 < lam i ∧ S (u i)=lam i • u i)
    (x : G) (hx : x∈(Submodule.span ℝ (Set.range u))ᗮ) (hn : ‖x‖=1)
    (a : ℝ) (ha : t^2 < a) (hS : S x=a • x) :
    kwEigFamily S (k+1) t := by
  refine ⟨Matrix.vecCons x u,Matrix.vecCons a lam,?_,?_⟩
  · rw [orthonormal_vecCons_iff]
    exact ⟨hn,fun i=>((Submodule.mem_orthogonal' _ _).mp hx) (u i) (Submodule.subset_span ⟨i,rfl⟩),hu⟩
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa using And.intro ha hS
    · simpa using he j

set_option backward.isDefEq.respectTransparency false in
theorem kw_restriction_norm (T : G→L[ℝ] H) (hT : IsCompactOperator T) (t : ℝ) {k : ℕ}
    (u : Fin k→G) (lam : Fin k→ℝ) (hu : Orthonormal ℝ u)
    (he : ∀ i,t^2 < lam i ∧ kwGram T (u i)=lam i • u i)
    (hmax : ¬kwEigFamily (kwGram T) (k+1) t) :
    ∀ x∈(Submodule.span ℝ (Set.range u))ᗮ,‖kwGram T x‖≤t^2*‖x‖ := by
  let W:=Submodule.span ℝ (Set.range u)
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hinv : ∀ x∈(Wᗮ),kwGram T x∈(Wᗮ) := kw_complement_invariant (kwGram T) (kw_gram_symmetric T) u lam (fun i=>(he i).2)
  let R : (Wᗮ)→L[ℝ] (Wᗮ) := ⟨(kwGram T).toLinearMap.restrict hinv,by
    exact ((kwGram T).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcompact : IsCompactOperator R := (kw_gram_compact T hT).restrict' hinv
  have hsym : R.toLinearMap.IsSymmetric := (kw_gram_symmetric T).restrict_invariant hinv
  have hS : spectralRadius ℝ R = ‖R‖₊ := R.spectralRadius_eq_nnnorm hsym.isSelfAdjoint
  have hspec : ∀ a∈spectrum ℝ R,‖a‖≤t^2 := by
    intro a ha
    by_cases hz:a=0
    · rw [hz,norm_zero]; positivity
    have hEig := (hcompact.hasEigenvalue_iff_mem_spectrum hz).mpr ha
    obtain ⟨z,hzEig⟩:=hEig.exists_hasEigenvector
    obtain ⟨heq,hzne⟩ := Module.End.hasEigenvector_iff.mp hzEig
    have heq' : R z=a • z := Module.End.mem_eigenspace_iff.mp heq
    have hEq : kwGram T z.val=a • z.val := congrArg Subtype.val heq'
    have hnorm : 0<‖z.val‖ := norm_pos_iff.mpr (fun h=>hzne (Subtype.ext h))
    have hpos : 0 ≤ a := by
      have hh:=kw_gram_norm_sq T z.val
      rw [hEq,real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
      by_contra! hn
      have hneg:=mul_neg_of_neg_of_pos hn (sq_pos_of_pos hnorm)
      linarith [sq_nonneg ‖T z.val‖]
    rw [Real.norm_eq_abs,abs_of_nonneg hpos]
    by_contra! hlt
    let x := ‖z.val‖⁻¹ • z.val
    have hx : x∈(Wᗮ) := (Wᗮ).smul_mem _ z.property
    have hnx : ‖x‖=1 := by dsimp [x]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnorm.le),inv_mul_cancel₀ hnorm.ne']
    have heqx : kwGram T x = a • x := by dsimp [x]; rw [map_smul,hEq,smul_smul,smul_smul,mul_comm]
    exact hmax (kw_extend_family (kwGram T) t u lam hu he x hx hnx a hlt heqx)
  let B : NNReal := ⟨t^2,sq_nonneg _⟩
  have hB : spectralRadius ℝ R ≤ (B:ENNReal) := by
    unfold spectralRadius
    apply iSup₂_le
    intro a ha
    apply ENNReal.coe_le_coe.mpr
    exact hspec a ha
  rw [hS] at hB
  have hR : ‖R‖≤t^2 := ENNReal.coe_le_coe.mp hB
  intro x hx
  exact (R.le_opNorm (⟨x,hx⟩:(Wᗮ))).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

theorem kw_complement_T_bound (T : G→L[ℝ] H) (t : ℝ) (ht : 0 ≤ t) (x : G)
    (h : ‖kwGram T x‖≤t^2*‖x‖) :
    ‖T x‖≤t*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp
  rw [←kw_gram_norm_sq,mul_pow]
  calc
    _≤‖x‖*‖kwGram T x‖ := real_inner_le_norm _ _
    _≤‖x‖*(t^2*‖x‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _=_ := by ring

omit [CompleteSpace G] [CompleteSpace H] in
theorem kw_upper_from_complement (T : G→L[ℝ] H) (n : ℕ) (W : Submodule ℝ G)
    [FiniteDimensional ℝ W] (hw : Module.finrank ℝ W ≤ n) (t : ℝ) (ht : 0 ≤ t)
    (hcomp : ∀ x∈Wᗮ,‖T x‖≤t*‖x‖) : kwWidth n (kwUnitImage T) ≤ t := by
  let V := W.map T.toLinearMap
  have hV : Module.finrank ℝ V ≤ n := by
    have hh:=LinearMap.finrank_range_le (T.toLinearMap.comp W.subtype)
    rw [LinearMap.range_comp,Submodule.range_subtype] at hh
    exact hh.trans hw
  haveI : FiniteDimensional ℝ V := inferInstance
  refine (kw_width_le n _ (kw_unit_image_nonempty T) (kw_unit_image_bounded T) ⟨V,inferInstance,hV⟩).trans ?_
  apply kw_error_le _ _ (kw_unit_image_nonempty T) t
  rintro _ ⟨x,hx,rfl⟩
  have hxnorm : ‖x‖≤1 := by simpa using hx
  have hproj : T (W.starProjection x) ∈ V := ⟨_,W.starProjection_apply_mem x,rfl⟩
  have hq := hcomp (x-W.starProjection x) (W.sub_starProjection_mem_orthogonal x)
  have hn : ‖x-W.starProjection x‖≤‖x‖ := by
    rw [←Submodule.starProjection_orthogonal_val]
    exact Wᗮ.norm_starProjection_apply_le x
  calc
    _ ≤ dist (T x) (T (W.starProjection x)) := Metric.infDist_le_dist_of_mem hproj
    _=‖T (x-W.starProjection x)‖ := by rw [dist_eq_norm,map_sub]
    _ ≤ _ := hq.trans ((mul_le_mul_of_nonneg_left (hn.trans hxnorm) ht).trans_eq (mul_one t))

theorem kw_singular_upper (T : G→L[ℝ] H) (hT : IsCompactOperator T) (n : ℕ) :
    kwWidth n (kwUnitImage T) ≤ kwSingularValue T n := by
  by_contra! hlt
  let t := (kwWidth n (kwUnitImage T)+kwSingularValue T n)/2
  have ht : kwSingularValue T n < t := by dsimp [t]; linarith
  have htn : 0 ≤ t := (kw_singular_nonneg T n).trans ht.le
  obtain ⟨k,hk,⟨u,lam,hu,he⟩,hmax⟩:=kw_maximal_family (kwGram T) t n (kw_no_family_above T n t ht)
  let W:=Submodule.span ℝ (Set.range u)
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hW : Module.finrank ℝ W ≤ n := by rw [finrank_span_eq_card hu.linearIndependent,Fintype.card_fin]; exact hk
  have hcomp:=kw_restriction_norm T hT t u lam hu he hmax
  have hh:=kw_upper_from_complement T n W hW t htn (fun x hx=>kw_complement_T_bound T t htn x (hcomp x hx))
  dsimp [t] at hh
  linarith

/-- Math Workspace anchor: h-00ff15ffee67cafe
任意实 Hilbert 空间之间的真实紧连续线性算子 T，闭单位球像确实紧。真实宽度恰第 n+1 个奇异值，有限秩尾部为零，奇异值不增并趋零。 -/
theorem kw_compact_ellipsoid_width (T : G→L[ℝ] H) (hT : IsCompactOperator T) (n : ℕ) :
    kwWidth n (kwUnitImage T)=kwSingularValue T n :=
  le_antisymm (kw_singular_upper T hT n) (kw_singular_lower T n)

theorem kw_image_dual_inequality (T : G→L[ℝ] H) (y : H) (hy : y∈closure (kwUnitImage T)) (z : H) :
    |⟪y,z⟫_ℝ|≤‖T.adjoint z‖ := by
  let C : Set H := {v | |⟪z,v⟫_ℝ|≤‖T.adjoint z‖}
  have hc : IsClosed C := isClosed_le (continuous_abs.comp (innerSL ℝ z).continuous) continuous_const
  have hsub : kwUnitImage T⊆C := by
    rintro _ ⟨x,hx,rfl⟩
    change |⟪z,T x⟫_ℝ|≤_
    rw [←T.adjoint_inner_left]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (by simpa using hx : ‖x‖≤1) (norm_nonneg _)).trans_eq (mul_one _))
  have hh: y∈C := closure_minimal hsub hc hy
  change |⟪z,y⟫_ℝ|≤_ at hh
  rwa [real_inner_comm] at hh

theorem kw_unit_image_closed (T : G→L[ℝ] H) : IsClosed (kwUnitImage T) := by
  apply isClosed_of_closure_subset
  intro y hy
  let A:=T.adjoint.toLinearMap
  let F: H→ₗ[ℝ] ℝ := (innerSL ℝ y).toLinearMap
  have hbound (z : H) : ‖F z‖≤‖A z‖ := kw_image_dual_inequality T y hy z
  have hker : A.ker ≤ F.ker := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    exact norm_eq_zero.mp (le_antisymm (by simpa [hz] using hbound z) (norm_nonneg _))
  let L : A.range→ₗ[ℝ] ℝ := (A.ker.liftQ F hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hL (z : H) : L (A.rangeRestrict z)=F z := by
    have he : A.quotKerEquivRange (Submodule.Quotient.mk z)=A.rangeRestrict z :=
      Subtype.ext (LinearMap.quotKerEquivRange_apply_mk A z)
    rw [←he]
    change (A.ker.liftQ F hker) (A.quotKerEquivRange.symm (A.quotKerEquivRange (Submodule.Quotient.mk z)))=_
    rw [LinearEquiv.symm_apply_apply,Submodule.liftQ_apply]
  have hLnorm (x : A.range) : ‖L x‖≤1*‖x‖ := by
    obtain ⟨z,hz⟩:=x.property
    have he:A.rangeRestrict z=x := Subtype.ext hz
    rw [←he,hL,one_mul]
    exact hbound z
  let Lc:=L.mkContinuous 1 hLnorm
  obtain ⟨g,hg,hgn⟩:=Real.exists_extension_norm_eq A.range Lc
  let x:=(InnerProductSpace.toDual ℝ G).symm g
  have hx : ‖x‖≤1 := by
    change ‖(InnerProductSpace.toDual ℝ G).symm g‖≤1
    rw [(InnerProductSpace.toDual ℝ G).symm.norm_map,hgn]
    exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have he : T x=y := by
    apply ext_inner_right ℝ
    intro z
    rw [←T.adjoint_inner_right]
    change ⟪x,A z⟫_ℝ=F z
    rw [show ⟪x,A z⟫_ℝ=g (A z) from InnerProductSpace.toDual_symm_apply]
    exact (hg (A.rangeRestrict z)).trans (hL z)
  exact ⟨x,by simpa using hx,he⟩

theorem kw_unit_image_compact (T : G→L[ℝ] H) (hT : IsCompactOperator T) : IsCompact (kwUnitImage T) :=
  (hT.isCompact_closure_image_closedBall (1:ℝ)).of_isClosed_subset (kw_unit_image_closed T) subset_closure

theorem kw_singular_count_characterization (T : G→L[ℝ] H) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    t < kwSingularValue T n ↔ kwEigFamily (kwGram T) (n+1) t := by
  constructor
  · intro h
    obtain ⟨r,hr,htr⟩ := (lt_csSup_iff (kw_singular_threshold_bdd T n) ⟨0,Set.mem_insert 0 _⟩).mp h
    rcases hr with hr|⟨hr,⟨u,lam,hu,he⟩⟩
    · subst r; linarith
    · exact ⟨u,lam,hu,fun i=>⟨((sq_lt_sq₀ ht.le hr.le).mpr htr).trans (he i).1,(he i).2⟩⟩
  · rintro ⟨u,lam,hu,he⟩
    obtain ⟨i,_,hi⟩:=Finset.exists_min_image (Finset.univ : Finset (Fin (n+1))) lam Finset.univ_nonempty
    let r := (t+Real.sqrt (lam i))/2
    have hl : 0 < lam i := (sq_nonneg t).trans_lt (he i).1
    have hs : Real.sqrt (lam i)^2=lam i := Real.sq_sqrt hl.le
    have htr : t < Real.sqrt (lam i) := (sq_lt_sq₀ ht.le (Real.sqrt_nonneg _)).mp (by rw [hs]; exact (he i).1)
    have hr : t < r := by dsimp [r]; linarith
    have hrpos : 0 < r := ht.trans hr
    have hrs : r < Real.sqrt (lam i) := by dsimp [r]; linarith
    have hrr : kwEigFamily (kwGram T) (n+1) r := by
      refine ⟨u,lam,hu,fun j=>⟨?_,(he j).2⟩⟩
      exact (((sq_lt_sq₀ hrpos.le (Real.sqrt_nonneg _)).mpr hrs).trans_eq hs).trans_le (hi j (Finset.mem_univ _))
    exact hr.trans_le (le_csSup (kw_singular_threshold_bdd T n) (Or.inr ⟨hrpos,hrr⟩))

theorem kw_singular_antitone (T : G→L[ℝ] H) (hT : IsCompactOperator T) :
    Antitone (kwSingularValue T) := by
  intro n m hn
  rw [←kw_compact_ellipsoid_width T hT n,←kw_compact_ellipsoid_width T hT m]
  exact kw_width_antitone _ (kw_unit_image_nonempty T) (kw_unit_image_bounded T) hn

theorem kw_singular_tendsto_zero (T : G→L[ℝ] H) (hT : IsCompactOperator T) :
    Tendsto (kwSingularValue T) atTop (𝓝 0) := by
  have he : kwSingularValue T=(fun n=>kwWidth n (kwUnitImage T)) := funext (fun n=>(kw_compact_ellipsoid_width T hT n).symm)
  rw [he]
  exact kw_width_tendsto_zero _ (kw_unit_image_nonempty T) (kw_unit_image_compact T hT)

end Operators
section Diagonal
open scoped ENNReal lp
variable {ι : Type*}
abbrev kwL2 (ι : Type*) := ℓ²(ι, ℝ)

theorem kw_lp_sq (x : kwL2 ι) : ‖x‖^2=∑' i,(x i)^2 := by
  simpa [Real.norm_eq_abs,Real.rpow_natCast,sq_abs] using
    (lp.norm_rpow_eq_tsum (p:=2) (by norm_num) x)

theorem kw_lp_summable (x : kwL2 ι) : Summable (fun i=>(x i)^2) := by
  simpa [Real.norm_eq_abs,Real.rpow_natCast,sq_abs] using
    ((lp.memℓp x).summable (by norm_num : 0<(2:ENNReal).toReal))

theorem kw_lp_mem (x : ι→ℝ) (h : Summable (fun i=>(x i)^2)) : Memℓp x 2 := by
  apply memℓp_gen
  simpa [Real.norm_eq_abs,Real.rpow_natCast,sq_abs] using h

theorem kw_mul_sq_le (s x B : ℝ) (hB : 0≤B) (hs : |s|≤B) :
    (s*x)^2≤B^2*x^2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by rw [←sq_abs s]; exact (sq_le_sq₀ (abs_nonneg _) hB).mpr hs) (sq_nonneg _)

def kwLpMul (s : ι→ℝ) (B : ℝ) (hB : 0≤B) (hs : ∀ i,|s i|≤B) (x : kwL2 ι) : kwL2 ι :=
  ⟨fun i=>s i*x i,kw_lp_mem _ (((kw_lp_summable x).mul_left (B^2)).of_nonneg_of_le
    (fun i=>sq_nonneg (s i * x i)) (fun i=>kw_mul_sq_le _ _ _ hB (hs i)))⟩

theorem kwLpMul_apply (s : ι→ℝ) (B : ℝ) (hB : 0≤B) (hs : ∀ i,|s i|≤B) (x : kwL2 ι) (i : ι) :
    kwLpMul s B hB hs x i=s i*x i := rfl

theorem kw_lp_multiplier_bound (x y : kwL2 ι) (B : ℝ) (hB : 0≤B)
    (h : ∀ i,(y i)^2≤B^2*(x i)^2) : ‖y‖≤B*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  rw [mul_pow,kw_lp_sq y,kw_lp_sq x,←tsum_mul_left]
  exact (kw_lp_summable y).tsum_le_tsum h ((kw_lp_summable x).mul_left _)

def kwLpLinear (s : ι→ℝ) (B : ℝ) (hB : 0≤B) (hs : ∀ i,|s i|≤B) :
    kwL2 ι →ₗ[ℝ] kwL2 ι where
  toFun := kwLpMul s B hB hs
  map_add' x y := by
    apply lp.ext
    funext i
    change s i*(x i+y i)=s i*x i+s i*y i
    ring
  map_smul' a x := by
    apply lp.ext
    funext i
    change s i*(a*x i)=a*(s i*x i)
    ring

def kwLpDiagonal (s : ι→ℝ) (B : ℝ) (hB : 0≤B) (hs : ∀ i,|s i|≤B) :
    kwL2 ι→L[ℝ] kwL2 ι :=
  (kwLpLinear s B hB hs).mkContinuous B (fun x=>kw_lp_multiplier_bound x _ B hB
    (fun i=>kw_mul_sq_le _ _ _ hB (hs i)))

theorem kw_lp_diagonal_apply (s : ι→ℝ) (B : ℝ) (hB : 0≤B) (hs : ∀ i,|s i|≤B) (x : kwL2 ι) (i : ι) :
    kwLpDiagonal s B hB hs x i=s i*x i := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
def kwDiagonal (b : HilbertBasis ι ℝ H) (s : ι→ℝ) (B : ℝ) (hB : 0≤B) (hs : ∀ i,|s i|≤B) : H→L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((kwLpDiagonal s B hB hs).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace H] in
theorem kw_diagonal_repr (b : HilbertBasis ι ℝ H) (s : ι→ℝ) (B : ℝ) (hB : 0≤B) (hs : ∀ i,|s i|≤B)
    (x : H) (i : ι) : b.repr (kwDiagonal b s B hB hs x) i=s i*(b.repr x i) := by
  change b.repr (b.repr.symm (kwLpDiagonal s B hB hs (b.repr x))) i=_
  rw [LinearIsometryEquiv.apply_symm_apply,kw_lp_diagonal_apply]

omit [CompleteSpace H] in
theorem kw_diagonal_basis (b : HilbertBasis ι ℝ H) (s : ι→ℝ) (B : ℝ) (hB : 0≤B) (hs : ∀ i,|s i|≤B)
    (i : ι) : kwDiagonal b s B hB hs (b i)=s i • b i := by
  classical
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [kw_diagonal_repr,map_smul,b.repr_self]
  by_cases h:j=i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

theorem kw_diagonal_gram_basis (b : HilbertBasis ι ℝ H) (s : ι→ℝ) (B : ℝ) (hB : 0≤B)
    (hs : ∀ i,|s i|≤B) (i : ι) :
    kwGram (kwDiagonal b s B hB hs) (b i)=(s i)^2 • b i := by
  let T:=kwDiagonal b s B hB hs
  change T.adjoint (T (b i))=_
  apply ext_inner_right ℝ
  intro z
  rw [T.adjoint_inner_left]
  change ⟪kwDiagonal b s B hB hs (b i),kwDiagonal b s B hB hs z⟫_ℝ=_
  rw [kw_diagonal_basis,real_inner_smul_left,real_inner_smul_left,
    ←b.repr_apply_apply,kw_diagonal_repr,b.repr_apply_apply]
  ring

omit [CompleteSpace H] in
theorem kw_diagonal_tail_bound (b : HilbertBasis ι ℝ H) (s : ι→ℝ) (B : ℝ) (hB : 0≤B)
    (hs : ∀ i,|s i|≤B) {n : ℕ} (u : Fin n→ι) (t : ℝ) (ht : 0≤t)
    (hTail : ∀ i, i ∉ Set.range u → |s i|≤t) :
    ∀ x∈(Submodule.span ℝ (Set.range (b ∘ u)))ᗮ, ‖kwDiagonal b s B hB hs x‖≤t*‖x‖ := by
  intro x hx
  rw [←b.repr.norm_map (kwDiagonal b s B hB hs x),←b.repr.norm_map x]
  apply kw_lp_multiplier_bound _ _ t ht
  intro i
  rw [kw_diagonal_repr]
  by_cases hi:i∈Set.range u
  · obtain ⟨j,rfl⟩:=hi
    have hz : b.repr x (u j)=0 := by
      rw [b.repr_apply_apply]
      exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨j,rfl⟩)
    simp [hz]
  · exact kw_mul_sq_le _ _ t ht (hTail i hi)

omit [CompleteSpace H] in
theorem kw_diagonal_upper (b : HilbertBasis ι ℝ H) (s : ι→ℝ) (B : ℝ) (hB : 0≤B)
    (hs : ∀ i,|s i|≤B) (n : ℕ) (u : Fin n→ι) (t : ℝ) (ht : 0≤t)
    (hTail : ∀ i, i ∉ Set.range u → |s i|≤t) :
    kwWidth n (kwUnitImage (kwDiagonal b s B hB hs))≤t := by
  classical
  let W:=Submodule.span ℝ (Set.range (b ∘ u))
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hdim : Module.finrank ℝ W≤n := by
    haveI := Fintype.ofFinite (Set.range (b ∘ u))
    exact (finrank_span_le_card _).trans (by rw [Set.toFinset_card]; exact (Fintype.card_range_le (b ∘ u)).trans_eq (Fintype.card_fin n))
  exact kw_upper_from_complement _ n W hdim t ht (kw_diagonal_tail_bound b s B hB hs u t ht hTail)

theorem kw_diagonal_lower (b : HilbertBasis ι ℝ H) (s : ι→ℝ) (B : ℝ) (hB : 0≤B)
    (hs : ∀ i,|s i|≤B) (n : ℕ) (u : Fin (n+1)→ι) (hu : Function.Injective u)
    (t : ℝ) (ht : 0≤t) (hHead : ∀ j,t≤|s (u j)|) :
    t≤kwWidth n (kwUnitImage (kwDiagonal b s B hB hs)) := by
  refine kw_family_lower _ n t ht (b ∘ u) (fun j=>(s (u j))^2) (b.orthonormal.comp u hu) ?_
  intro j
  refine ⟨?_,kw_diagonal_gram_basis b s B hB hs (u j)⟩
  change t^2 ≤ (s (u j))^2
  rw [←sq_abs (s (u j))]
  exact (sq_le_sq₀ ht (abs_nonneg _)).mpr (hHead j)

omit [CompleteSpace H] in
theorem kw_diagonal_finite_tail_zero {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (T : G→L[ℝ] H) (n : ℕ)
    (hr : FiniteDimensional ℝ T.toLinearMap.range) (hn : Module.finrank ℝ T.toLinearMap.range≤n) :
    kwWidth n (kwUnitImage T)=0 := by
  refine le_antisymm ((kw_width_le n _ (kw_unit_image_nonempty T) (kw_unit_image_bounded T)
    ⟨T.toLinearMap.range,hr,hn⟩).trans ?_) (kw_width_nonneg n _ (kw_unit_image_nonempty T) (kw_unit_image_bounded T))
  apply kw_error_le _ _ (kw_unit_image_nonempty T)
  rintro _ ⟨x,hx,rfl⟩
  exact (Metric.infDist_zero_of_mem (show T x ∈ (T.toLinearMap.range : Set H) from ⟨x,rfl⟩)).le

def kwDiag3Weight (i : Fin 3) : ℝ := if i.val=0 then 5 else if i.val=1 then 3 else 1

theorem kw_diag3_bound (i : Fin 3) : |kwDiag3Weight i|≤5 := by
  fin_cases i <;> norm_num [kwDiag3Weight]

def kwDiag3Basis : HilbertBasis (Fin 3) ℝ (kwEuclid 3) := (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis

def kwDiag3 : kwEuclid 3→L[ℝ] kwEuclid 3 :=
  kwDiagonal kwDiag3Basis kwDiag3Weight 5 (by norm_num) kw_diag3_bound

theorem kw_diag3_basis (i : Fin 3) : kwDiag3 (kwAxis i)=kwDiag3Weight i • kwAxis i := by
  have hb : kwDiag3Basis i=kwAxis i := by
    change (⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis)) i=kwAxis i
    rw [OrthonormalBasis.coe_toHilbertBasis,kwAxis,EuclideanSpace.basisFun_apply]
  rw [←hb]
  exact kw_diagonal_basis _ _ _ _ _ i

theorem kw_diag3_weight_nonneg (i : Fin 3) : 0≤kwDiag3Weight i := by
  fin_cases i <;> norm_num [kwDiag3Weight]

theorem kw_diag3_antitone : Antitone kwDiag3Weight := by
  intro i j hij
  change i.val ≤ j.val at hij
  unfold kwDiag3Weight
  split_ifs <;> norm_num <;> omega

theorem kw_diag3_width (n : Fin 3) : kwWidth n.val (kwUnitImage kwDiag3)=kwDiag3Weight n := by
  let u : Fin n.val→Fin 3 := Fin.castLE n.isLt.le
  let v : Fin (n.val+1)→Fin 3 := Fin.castLE (by omega)
  have hv : Function.Injective v := fun a b h=>Fin.ext (congrArg (fun x : Fin 3=>x.val) h)
  have htail (i : Fin 3) (hi : i∉Set.range u) : |kwDiag3Weight i|≤kwDiag3Weight n := by
    rw [abs_of_nonneg (kw_diag3_weight_nonneg i)]
    apply kw_diag3_antitone
    change n.val ≤ i.val
    by_contra! h
    exact hi ⟨⟨i.val,h⟩,Fin.ext rfl⟩
  have hhead (j : Fin (n.val+1)) : kwDiag3Weight n≤|kwDiag3Weight (v j)| := by
    rw [abs_of_nonneg (kw_diag3_weight_nonneg _)]
    apply kw_diag3_antitone
    change j.val ≤ n.val
    omega
  exact le_antisymm (kw_diagonal_upper _ _ _ _ _ _ u _ (kw_diag3_weight_nonneg n) htail)
    (kw_diagonal_lower _ _ _ _ _ _ v hv _ (kw_diag3_weight_nonneg n) hhead)

/-- Math Workspace anchor: h-cce3c4097c2c1b2c
实际欧氏三维算子 diag(5,3,1) 的单位球像四个宽度 5,3,1,0；任意一维子空间的真实最坏距离≥3，第一坐标达到。 -/
theorem kw_diag3_widths :
    kwWidth 0 (kwUnitImage kwDiag3)=5 ∧ kwWidth 1 (kwUnitImage kwDiag3)=3 ∧
    kwWidth 2 (kwUnitImage kwDiag3)=1 ∧ kwWidth 3 (kwUnitImage kwDiag3)=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [kwDiag3Weight] using kw_diag3_width (0:Fin 3)
  · simpa [kwDiag3Weight] using kw_diag3_width (1:Fin 3)
  · simpa [kwDiag3Weight] using kw_diag3_width (2:Fin 3)
  · have hdim : Module.finrank ℝ kwDiag3.toLinearMap.range≤3 := by
      exact (Submodule.finrank_le _).trans_eq (by simp [kwEuclid])
    exact kw_diagonal_finite_tail_zero kwDiag3 3 inferInstance hdim

theorem kw_diag3_any_line (V : Submodule ℝ (kwEuclid 3)) (hV : Module.finrank ℝ V≤1) :
    3≤kwError V (kwUnitImage kwDiag3) := by
  rw [←kw_diag3_widths.2.1]
  exact kw_width_le 1 _ (kw_unit_image_nonempty _) (kw_unit_image_bounded _) ⟨V,inferInstance,hV⟩

theorem kw_diag3_first_axis_optimal : kwError (ℝ ∙ kwAxis (0:Fin 3)) (kwUnitImage kwDiag3)=3 := by
  let T:=kwDiag3
  let W:=ℝ ∙ kwAxis (0:Fin 3)
  let u : Fin 1→Fin 3 := fun _=>0
  have hu : Set.range (kwDiag3Basis ∘ u)={kwAxis (0:Fin 3)} := by
    have hb : kwDiag3Basis 0=kwAxis (0:Fin 3) := by
      change (⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis)) 0=kwAxis (0:Fin 3)
      rw [OrthonormalBasis.coe_toHilbertBasis,kwAxis,EuclideanSpace.basisFun_apply]
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      simpa [u] using hb
    · intro hy
      exact ⟨0,by simpa [u,hb] using (Set.mem_singleton_iff.mp hy).symm⟩
  have hW : Submodule.span ℝ (Set.range (kwDiag3Basis ∘ u))=W := by rw [hu]
  have ht : ∀ i ∉ Set.range u, |kwDiag3Weight i|≤3 := by
    intro i hi
    fin_cases i
    · exact (hi ⟨0,rfl⟩).elim
    · norm_num [kwDiag3Weight]
    · norm_num [kwDiag3Weight]
  have htail := kw_diagonal_tail_bound kwDiag3Basis kwDiag3Weight 5 (by norm_num) kw_diag3_bound u 3 (by norm_num) ht
  rw [hW] at htail
  have hInv : ∀ x∈W,T x∈W := by
    intro x hx
    obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hx
    rw [map_smul,kw_diag3_basis,smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  apply le_antisymm
  · apply kw_error_le _ _ (kw_unit_image_nonempty T)
    rintro _ ⟨x,hx,rfl⟩
    have hn : ‖x-W.starProjection x‖≤‖x‖ := by
      rw [←Submodule.starProjection_orthogonal_val]
      exact Wᗮ.norm_starProjection_apply_le x
    have hxnorm : ‖x‖≤1 := by simpa using hx
    calc
      _≤dist (T x) (T (W.starProjection x)) := Metric.infDist_le_dist_of_mem (hInv _ (W.starProjection_apply_mem x))
      _=‖T (x-W.starProjection x)‖ := by rw [dist_eq_norm,map_sub]
      _≤3*‖x-W.starProjection x‖ := htail _ (W.sub_starProjection_mem_orthogonal x)
      _≤3 := by nlinarith [hn.trans hxnorm]
  · have hne : kwAxis (0:Fin 3)≠0 := by intro h; have hh:=kw_axis_norm (0:Fin 3); rw [h,norm_zero] at hh; norm_num at hh
    exact kw_diag3_any_line _ (finrank_span_singleton hne).le


theorem kw_singular_finite_rank_zero {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (T : G→L[ℝ] H) (hT : IsCompactOperator T) (n : ℕ)
    (hr : FiniteDimensional ℝ T.toLinearMap.range) (hn : Module.finrank ℝ T.toLinearMap.range≤n) :
    kwSingularValue T n=0 := by
  rw [←kw_compact_ellipsoid_width T hT]
  exact kw_diagonal_finite_tail_zero T n hr hn

theorem kw_diagonal_nat_width (b : HilbertBasis ℕ ℝ H) (s : ℕ→ℝ) (B : ℝ) (hB : 0≤B)
    (hs : ∀ i,|s i|≤B) (hpos : ∀ i,0≤s i) (hmono : Antitone s) (n : ℕ) :
    kwWidth n (kwUnitImage (kwDiagonal b s B hB hs))=s n := by
  refine le_antisymm (kw_diagonal_upper b s B hB hs n Fin.val (s n) (hpos n) ?_)
    (kw_diagonal_lower b s B hB hs n Fin.val Fin.val_injective (s n) (hpos n) ?_)
  · intro i hi
    rw [abs_of_nonneg (hpos i)]
    apply hmono
    by_contra! hn
    exact hi ⟨⟨i,hn⟩,rfl⟩
  · intro i
    rw [abs_of_nonneg (hpos i.val)]
    exact hmono (Nat.le_of_lt_succ i.isLt)

theorem kw_diagonal_nat_compact (b : HilbertBasis ℕ ℝ H) (s : ℕ→ℝ) (B : ℝ) (hB : 0≤B)
    (hs : ∀ i,|s i|≤B) (hpos : ∀ i,0≤s i) (hmono : Antitone s)
    (hzero : Tendsto s atTop (𝓝 0)) : IsCompactOperator (kwDiagonal b s B hB hs) := by
  let T:=kwDiagonal b s B hB hs
  let W (n : ℕ):=Submodule.span ℝ (Set.range (b ∘ (Fin.val : Fin n→ℕ)))
  letI (n : ℕ) : FiniteDimensional ℝ (W n) := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let Q (n : ℕ) : H→L[ℝ] H := T.comp (W n).starProjection
  have hc (n : ℕ) : IsCompactOperator (Q n) := by
    have hp : IsCompactOperator ((W n).orthogonalProjection : H→L[ℝ] W n) :=
      isCompactOperator_of_locallyCompactSpace_dom _
    exact (hp.clm_comp (W n).subtypeL).clm_comp T
  have hbound (n : ℕ) : ‖T-Q n‖≤s n := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hpos n)
    intro x
    change ‖T x-T ((W n).starProjection x)‖≤_
    rw [←map_sub]
    have ht : ∀ i, i∉Set.range (Fin.val : Fin n→ℕ) → |s i|≤s n := by
      intro i hi
      rw [abs_of_nonneg (hpos i)]
      apply hmono
      by_contra! hh
      exact hi ⟨⟨i,hh⟩,rfl⟩
    have h := kw_diagonal_tail_bound b s B hB hs (Fin.val : Fin n→ℕ) (s n) (hpos n) ht
      (x-(W n).starProjection x) ((W n).sub_starProjection_mem_orthogonal x)
    have hn : ‖x-(W n).starProjection x‖≤‖x‖ := by
      rw [←Submodule.starProjection_orthogonal_val]
      exact (W n)ᗮ.norm_starProjection_apply_le x
    exact h.trans (mul_le_mul_of_nonneg_left hn (hpos n))
  have ht : Tendsto Q atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩:=(Metric.tendsto_atTop.mp hzero) ε hε
    refine ⟨N,fun n hn=>?_⟩
    rw [dist_comm,dist_eq_norm]
    exact (hbound n).trans_lt (by simpa [Real.dist_eq,abs_of_nonneg (hpos n)] using hN n hn)
  exact isCompactOperator_of_tendsto ht (Eventually.of_forall hc)

end Diagonal
section Sobolev
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In the ordered real Fourier basis, index 0 is constant and indices 2k-1,2k are frequency k. -/
def kwFrequency (n : ℕ) := (n+1)/2

def kwSobBase (n : ℕ) : ℝ := 1+(kwFrequency n:ℝ)^2

def kwSobWeight (s : ℝ) (n : ℕ) : ℝ := kwSobBase n ^ (-s/2)

theorem kw_frequency_mono : Monotone kwFrequency := by
  intro n m h
  unfold kwFrequency
  omega

theorem kw_sob_base_pos (n : ℕ) : 0 < kwSobBase n := by unfold kwSobBase; positivity

theorem kw_sob_base_ge_one (n : ℕ) : 1≤kwSobBase n := by unfold kwSobBase; linarith [sq_nonneg (kwFrequency n:ℝ)]

theorem kw_sob_weight_pos (s : ℝ) (n : ℕ) : 0<kwSobWeight s n :=
  Real.rpow_pos_of_pos (kw_sob_base_pos _) _

theorem kw_sob_weight_le_one (s : ℝ) (hs : 0<s) (n : ℕ) : |kwSobWeight s n|≤1 := by
  rw [abs_of_pos (kw_sob_weight_pos s n)]
  unfold kwSobWeight
  calc
    _ ≤ (1:ℝ)^(-s/2) := Real.rpow_le_rpow_of_nonpos zero_lt_one (kw_sob_base_ge_one _) (by linarith)
    _=1 := Real.one_rpow _

theorem kw_sob_weight_antitone (s : ℝ) (hs : 0<s) : Antitone (kwSobWeight s) := by
  intro n m h
  apply Real.rpow_le_rpow_of_nonpos (kw_sob_base_pos n) _ (by linarith)
  unfold kwSobBase
  gcongr
  exact_mod_cast kw_frequency_mono h

theorem kw_sob_base_atTop : Tendsto kwSobBase atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone
  · intro n m h
    unfold kwSobBase
    gcongr
    exact_mod_cast kw_frequency_mono h
  · intro b
    obtain ⟨m,hm⟩:=exists_nat_ge (max b 1)
    refine ⟨2*m,?_⟩
    have hf : kwFrequency (2*m)=m := by unfold kwFrequency; omega
    unfold kwSobBase
    rw [hf]
    have hb : b≤(m:ℝ) := (le_max_left _ _).trans hm
    nlinarith [sq_nonneg ((m:ℝ)-1)]

theorem kw_sob_weight_tendsto_zero (s : ℝ) (hs : 0<s) : Tendsto (kwSobWeight s) atTop (𝓝 0) := by
  have h:= (tendsto_rpow_neg_atTop (y:=s/2) (by positivity)).comp kw_sob_base_atTop
  convert h using 1
  ext n
  unfold kwSobWeight Function.comp
  rw [neg_div]

def kwSobOperator (b : HilbertBasis ℕ ℝ H) (s : ℝ) (hs : 0<s) : H→L[ℝ] H :=
  kwDiagonal b (kwSobWeight s) 1 zero_le_one (kw_sob_weight_le_one s hs)

def kwSobEnergy (b : HilbertBasis ℕ ℝ H) (s : ℝ) (x : H) (n : ℕ) : ℝ :=
  (kwSobBase n)^s*(b.repr x n)^2

def kwSobBall (b : HilbertBasis ℕ ℝ H) (s : ℝ) : Set H :=
  {x | Summable (kwSobEnergy b s x) ∧ ∑' n,kwSobEnergy b s x n ≤ 1}

omit [CompleteSpace H] in
theorem kw_sob_energy_div (b : HilbertBasis ℕ ℝ H) (s : ℝ) (x : H) (n : ℕ) :
    kwSobEnergy b s x n=(b.repr x n / kwSobWeight s n)^2 := by
  unfold kwSobEnergy kwSobWeight
  rw [show -s/2=-(s/2) by ring,Real.rpow_neg (kw_sob_base_pos n).le,div_inv_eq_mul,mul_pow,
    ←Real.rpow_natCast (kwSobBase n ^ (s/2)) 2,←Real.rpow_mul (kw_sob_base_pos n).le]
  norm_num
  ring

omit [CompleteSpace H] in
theorem kw_sob_ball_eq_image (b : HilbertBasis ℕ ℝ H) (s : ℝ) (hs : 0<s) :
    kwSobBall b s=kwUnitImage (kwSobOperator b s hs) := by
  ext x
  constructor
  · rintro ⟨hSum,hLe⟩
    let c : kwL2 ℕ := ⟨fun n=>b.repr x n / kwSobWeight s n,kw_lp_mem _ (by
      simpa only [←kw_sob_energy_div] using hSum)⟩
    let y:=b.repr.symm c
    have hy : ‖y‖≤1 := by
      rw [←b.repr.norm_map y]
      change ‖b.repr (b.repr.symm c)‖≤1
      rw [LinearIsometryEquiv.apply_symm_apply]
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [one_pow,kw_lp_sq]
      simpa only [show ∀ n, (c n)^2=kwSobEnergy b s x n from fun n=>(kw_sob_energy_div b s x n).symm] using hLe
    refine ⟨y,by simpa using hy,b.repr.injective ?_⟩
    apply lp.ext
    funext n
    change b.repr (kwDiagonal b (kwSobWeight s) 1 zero_le_one (kw_sob_weight_le_one s hs) y) n=b.repr x n
    rw [kw_diagonal_repr,show b.repr y=c from b.repr.apply_symm_apply c]
    change kwSobWeight s n*(b.repr x n/kwSobWeight s n)=b.repr x n
    field_simp [(kw_sob_weight_pos s n).ne']
  · rintro ⟨y,hy,rfl⟩
    have he (n : ℕ) : kwSobEnergy b s (kwSobOperator b s hs y) n=(b.repr y n)^2 := by
      rw [kw_sob_energy_div]
      unfold kwSobOperator
      rw [kw_diagonal_repr,mul_div_cancel_left₀ _ (kw_sob_weight_pos s n).ne']
    refine ⟨?_,?_⟩
    · change Summable (fun n=>kwSobEnergy b s (kwSobOperator b s hs y) n)
      simpa only [he] using kw_lp_summable (b.repr y)
    · rw [show (∑' n,kwSobEnergy b s (kwSobOperator b s hs y) n)=(∑' n,(b.repr y n)^2) from tsum_congr he,
        ←kw_lp_sq,b.repr.norm_map]
      have hnorm : ‖y‖≤1 := by simpa using hy
      nlinarith [norm_nonneg y]

theorem kw_sob_operator_compact (b : HilbertBasis ℕ ℝ H) (s : ℝ) (hs : 0<s) : IsCompactOperator (kwSobOperator b s hs) :=
  kw_diagonal_nat_compact _ _ _ _ _ (fun n=>(kw_sob_weight_pos s n).le) (kw_sob_weight_antitone s hs) (kw_sob_weight_tendsto_zero s hs)

theorem kw_sob_ball_compact (b : HilbertBasis ℕ ℝ H) (s : ℝ) (hs : 0<s) : IsCompact (kwSobBall b s) := by
  rw [kw_sob_ball_eq_image b s hs]
  exact kw_unit_image_compact _ (kw_sob_operator_compact b s hs)

theorem kw_sob_width (b : HilbertBasis ℕ ℝ H) (s : ℝ) (hs : 0<s) (n : ℕ) :
    kwWidth n (kwSobBall b s)=kwSobWeight s n := by
  rw [kw_sob_ball_eq_image b s hs]
  exact kw_diagonal_nat_width b _ _ _ _ (fun i=>(kw_sob_weight_pos s i).le) (kw_sob_weight_antitone s hs) n

theorem kw_sob_frequency_pairs (s : ℝ) (k : ℕ) (hk : 0<k) :
    kwSobWeight s (2*k-1)=kwSobWeight s (2*k) := by
  have h : kwFrequency (2*k-1)=kwFrequency (2*k) := by unfold kwFrequency; omega
  simp [kwSobWeight,kwSobBase,h]

theorem kw_sob_width_example (b : HilbertBasis ℕ ℝ H) :
    kwWidth 2 (kwSobBall b 2)=1/2 ∧ kwWidth 3 (kwSobBall b 2)=1/5 ∧
    kwWidth 4 (kwSobBall b 2)=1/5 ∧ kwWidth 5 (kwSobBall b 2)=1/10 := by
  repeat rw [kw_sob_width b 2 (by norm_num)]
  norm_num [kwSobWeight,kwSobBase,kwFrequency,Real.rpow_neg_one]

theorem kw_sob_width_pair (b : HilbertBasis ℕ ℝ H) (s : ℝ) (hs : 0<s) (k : ℕ) (hk : 0<k) :
    kwWidth (2*k-1) (kwSobBall b s)=kwWidth (2*k) (kwSobBall b s) := by
  rw [kw_sob_width b s hs,kw_sob_width b s hs,kw_sob_frequency_pairs s k hk]

theorem kw_sob_rate (s : ℝ) (hs : 0<s) (n : ℕ) (hn : 0<n) :
    (2:ℝ)^(-s/2)*(n:ℝ)^(-s) ≤ kwSobWeight s n ∧
      kwSobWeight s n ≤ 2^s*(n:ℝ)^(-s) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have h1 : (n:ℝ)≤2*(kwFrequency n:ℝ) := by
    exact_mod_cast (show n≤2*kwFrequency n by unfold kwFrequency; omega)
  have h2 : (kwFrequency n:ℝ)≤n := by
    exact_mod_cast (show kwFrequency n≤n by unfold kwFrequency; omega)
  have hk : 0≤(kwFrequency n:ℝ) := by positivity
  have hsq1 : ((n:ℝ)/2)^2≤(kwFrequency n:ℝ)^2 :=
    (sq_le_sq₀ (by positivity) hk).mpr (by linarith)
  have hsq2 : (kwFrequency n:ℝ)^2≤(n:ℝ)^2 :=
    (sq_le_sq₀ hk hnr.le).mpr h2
  have hnr1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hnr2 : (1:ℝ)≤(n:ℝ)^2 := by nlinarith
  have hl : ((n:ℝ)/2)^2≤kwSobBase n := by unfold kwSobBase; linarith
  have hu : kwSobBase n≤2*(n:ℝ)^2 := by unfold kwSobBase; linarith
  have hlower := Real.rpow_le_rpow_of_nonpos (kw_sob_base_pos n) hu (show -s/2≤0 by linarith)
  have hupper := Real.rpow_le_rpow_of_nonpos (show 0<((n:ℝ)/2)^2 by positivity) hl (show -s/2≤0 by linarith)
  have hp (x : ℝ) (hx : 0≤x) : (x^2)^(-s/2)=x^(-s) := by
    rw [←Real.rpow_natCast x 2,←Real.rpow_mul hx]
    norm_num
    congr 1
    ring
  constructor
  · rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (sq_nonneg (n:ℝ)),hp _ hnr.le] at hlower
    exact hlower
  · rw [hp _ (by positivity),Real.div_rpow hnr.le (by norm_num),show (2:ℝ)^(-s)=((2:ℝ)^s)⁻¹ from Real.rpow_neg (by norm_num) _,
      div_inv_eq_mul,mul_comm] at hupper
    exact hupper

theorem kw_sob_prefix_optimal (b : HilbertBasis ℕ ℝ H) (s : ℝ) (hs : 0<s) (n : ℕ) :
    kwError (Submodule.span ℝ (Set.range (b ∘ (Fin.val : Fin n→ℕ)))) (kwSobBall b s)=kwSobWeight s n := by
  let T:=kwSobOperator b s hs
  let W:=Submodule.span ℝ (Set.range (b ∘ (Fin.val : Fin n→ℕ)))
  haveI : FiniteDimensional ℝ W:=FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hdim : Module.finrank ℝ W=n := by
    rw [finrank_span_eq_card (b.orthonormal.comp _ Fin.val_injective).linearIndependent,Fintype.card_fin]
  have hinv : ∀ x∈W,T x∈W := kw_eig_span_invariant T _ _ (fun i=>kw_diagonal_basis b _ _ _ _ i.val)
  have htail:∀ i,i∉Set.range (Fin.val : Fin n→ℕ) → |kwSobWeight s i|≤kwSobWeight s n := by
    intro i hi
    rw [abs_of_pos (kw_sob_weight_pos s i)]
    apply kw_sob_weight_antitone s hs
    by_contra! hh
    exact hi ⟨⟨i,hh⟩,rfl⟩
  have hT := kw_diagonal_tail_bound b (kwSobWeight s) 1 zero_le_one (kw_sob_weight_le_one s hs) (Fin.val : Fin n→ℕ) (kwSobWeight s n)
    (kw_sob_weight_pos s n).le htail
  change kwError W (kwSobBall b s)=_
  rw [kw_sob_ball_eq_image b s hs]
  refine le_antisymm ?_ ?_
  · apply kw_error_le _ _ (kw_unit_image_nonempty T)
    rintro _ ⟨x,hx,rfl⟩
    have hn : ‖x-W.starProjection x‖≤‖x‖ := by
      rw [←Submodule.starProjection_orthogonal_val]
      exact Wᗮ.norm_starProjection_apply_le x
    have hxnorm : ‖x‖≤1 := by simpa using hx
    calc
      _≤dist (T x) (T (W.starProjection x)) := Metric.infDist_le_dist_of_mem (hinv _ (W.starProjection_apply_mem x))
      _=‖T (x-W.starProjection x)‖ := by rw [dist_eq_norm,map_sub]
      _≤kwSobWeight s n * ‖x-W.starProjection x‖ := hT _ (W.sub_starProjection_mem_orthogonal x)
      _≤_ := (mul_le_mul_of_nonneg_left (hn.trans hxnorm) (kw_sob_weight_pos s n).le).trans_eq (mul_one _)
  · rw [←kw_sob_width b s hs n,kw_sob_ball_eq_image b s hs]
    exact kw_width_le n _ (kw_unit_image_nonempty T) (kw_unit_image_bounded T) ⟨W,inferInstance,hdim.le⟩


def kwSobPairEnergy (b : HilbertBasis ℕ ℝ H) (s : ℝ) (x : H) (j : ℕ) : ℝ :=
  (1+((j:ℝ)+1)^2)^s*((b.repr x (2*j+1))^2+(b.repr x (2*j+2))^2)

omit [CompleteSpace H] in
theorem kw_sob_pair_energy_eq (b : HilbertBasis ℕ ℝ H) (s : ℝ) (x : H) (j : ℕ) :
    kwSobPairEnergy b s x j=kwSobEnergy b s x (2*j+1)+kwSobEnergy b s x (2*j+2) := by
  have h1 : kwFrequency (2*j+1)=j+1 := by unfold kwFrequency; omega
  have h2 : kwFrequency (2*j+2)=j+1 := by unfold kwFrequency; omega
  unfold kwSobPairEnergy kwSobEnergy kwSobBase
  rw [h1,h2]
  push_cast
  ring

omit [CompleteSpace H] in
theorem kw_sob_energy_nonneg (b : HilbertBasis ℕ ℝ H) (s : ℝ) (x : H) (j : ℕ) :
    0≤kwSobEnergy b s x j := mul_nonneg (Real.rpow_nonneg (kw_sob_base_pos _).le _) (sq_nonneg _)

omit [CompleteSpace H] in
theorem kw_sob_paired_ball (b : HilbertBasis ℕ ℝ H) (s : ℝ) (x : H) :
    x∈kwSobBall b s ↔ Summable (kwSobPairEnergy b s x) ∧
      (b.repr x 0)^2+∑' j,kwSobPairEnergy b s x j≤1 := by
  let F:=kwSobEnergy b s x
  let G:=kwSobPairEnergy b s x
  have hG : ∀ j,G j=F (2*j+1)+F (2*j+2) := kw_sob_pair_energy_eq b s x
  have hf : ∀ j,0≤F j := kw_sob_energy_nonneg b s x
  have h0 : F 0=(b.repr x 0)^2 := by norm_num [F,kwSobEnergy,kwSobBase,kwFrequency,Real.one_rpow]
  have hsummable : Summable F ↔ Summable G := by
    constructor
    · intro h
      have h1 : Summable (fun j=>F (2*j+1)) := h.comp_injective (by intro i j hij; change 2*i+1=2*j+1 at hij; omega)
      have h2 : Summable (fun j=>F (2*j+2)) := h.comp_injective (by intro i j hij; change 2*i+2=2*j+2 at hij; omega)
      exact (h1.add h2).congr (fun j=>(hG j).symm)
    · intro h
      have h1 : Summable (fun j=>F (2*j+1)) := h.of_nonneg_of_le (fun j=>hf _) (fun j=>by rw [hG]; linarith [hf (2*j+2)])
      have h2 : Summable (fun j=>F (2*j+2)) := h.of_nonneg_of_le (fun j=>hf _) (fun j=>by rw [hG]; linarith [hf (2*j+1)])
      exact (Summable.even_add_odd (f:=fun j=>F (j+1)) h1 h2).comp_nat_add
  have hsum (h : Summable F) : (∑' j,F j)=(b.repr x 0)^2+∑' j,G j := by
    have h1 : Summable (fun j=>F (2*j+1)) := h.comp_injective (by intro i j hij; change 2*i+1=2*j+1 at hij; omega)
    have h2 : Summable (fun j=>F (2*j+2)) := h.comp_injective (by intro i j hij; change 2*i+2=2*j+2 at hij; omega)
    rw [h.tsum_eq_zero_add,h0,←tsum_even_add_odd (f:=fun j=>F (j+1)) h1 h2,
      ←(h1.hasSum.add h2.hasSum).tsum_eq]
    congr 1
    exact tsum_congr (fun j=>(hG j).symm)
  change Summable F ∧ (∑' j,F j)≤1 ↔ Summable G ∧ (b.repr x 0)^2+∑' j,G j≤1
  exact ⟨fun ⟨hs,hb⟩=>⟨hsummable.mp hs,by rwa [hsum hs] at hb⟩,
    fun ⟨hs,hb⟩=>⟨hsummable.mpr hs,by rwa [hsum (hsummable.mpr hs)]⟩⟩


end Sobolev
section Fourier
open MeasureTheory
open scoped ComplexConjugate
local instance kwPeriodPositive : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
abbrev kwPeriodicReal := Lp ℝ 2 (@AddCircle.haarAddCircle (2*Real.pi) kwPeriodPositive)
abbrev kwPeriodicComplex := Lp ℂ 2 (@AddCircle.haarAddCircle (2*Real.pi) kwPeriodPositive)
def kwFourier (k : ℤ) : kwPeriodicComplex := @fourierBasis (2*Real.pi) kwPeriodPositive k
def kwCScale : ℂ := ((1/Real.sqrt 2 : ℝ):ℂ)
def kwSScale : ℂ := -(Complex.I*kwCScale)
def kwCosMode (k : ℤ) : kwPeriodicComplex := kwCScale • (kwFourier k+kwFourier (-k))
def kwSinMode (k : ℤ) : kwPeriodicComplex := kwSScale • (kwFourier k-kwFourier (-k))
def kwComplexMode (n : ℕ) : kwPeriodicComplex :=
  if n=0 then kwFourier 0 else
    if n%2=1 then kwCosMode (kwFrequency n:ℤ) else kwSinMode (kwFrequency n:ℤ)

def kwRealEmbed : kwPeriodicReal→L[ℝ] kwPeriodicComplex := Complex.ofRealCLM.compLpL 2 _
def kwRealMode (n : ℕ) : kwPeriodicReal := Complex.reCLM.compLp (kwComplexMode n)

theorem kw_fourier_ae (k : ℤ) : ⇑(kwFourier k) =ᵐ[@AddCircle.haarAddCircle (2*Real.pi) kwPeriodPositive] fourier k := by
  change ⇑(@fourierBasis (2*Real.pi) kwPeriodPositive k) =ᵐ[_] _
  rw [coe_fourierBasis]
  exact coeFn_fourierLp 2 k

theorem kw_cos_real (k : ℤ) : ∀ᵐ x ∂(@AddCircle.haarAddCircle (2*Real.pi) kwPeriodPositive), (kwCosMode k x).im=0 := by
  unfold kwCosMode
  filter_upwards [Lp.coeFn_smul kwCScale (kwFourier k+kwFourier (-k)),
    Lp.coeFn_add (kwFourier k) (kwFourier (-k)),kw_fourier_ae k,kw_fourier_ae (-k)] with x hs ha hk hn
  change (kwCScale • (kwFourier k+kwFourier (-k))) x = _ at hs
  rw [hs]
  change (kwCScale * ((kwFourier k+kwFourier (-k)) x)).im=0
  rw [show ((kwFourier k+kwFourier (-k)) x) = kwFourier k x+kwFourier (-k) x from ha,
    hk,hn,fourier_neg]
  simp [kwCScale,Complex.mul_im]

theorem kw_sin_real (k : ℤ) : ∀ᵐ x ∂(@AddCircle.haarAddCircle (2*Real.pi) kwPeriodPositive), (kwSinMode k x).im=0 := by
  unfold kwSinMode
  filter_upwards [Lp.coeFn_smul kwSScale (kwFourier k-kwFourier (-k)),
    Lp.coeFn_sub (kwFourier k) (kwFourier (-k)),kw_fourier_ae k,kw_fourier_ae (-k)] with x hs hd hk hn
  rw [hs]
  change (kwSScale * ((kwFourier k-kwFourier (-k)) x)).im=0
  rw [show ((kwFourier k-kwFourier (-k)) x) = kwFourier k x-kwFourier (-k) x from hd,
    hk,hn,fourier_neg]
  simp [kwSScale,kwCScale,Complex.mul_im,Complex.mul_re]

theorem kw_complex_mode_real (n : ℕ) :
    ∀ᵐ x ∂(@AddCircle.haarAddCircle (2*Real.pi) kwPeriodPositive), (kwComplexMode n x).im=0 := by
  unfold kwComplexMode
  split_ifs with hn hp
  · filter_upwards [kw_fourier_ae 0] with x hx
    rw [hx,fourier_zero]
    simp
  · exact kw_cos_real _
  · exact kw_sin_real _

theorem kw_embed_real_mode (n : ℕ) : kwRealEmbed (kwRealMode n)=kwComplexMode n := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (kwRealMode n),
    Complex.reCLM.coeFn_compLp (kwComplexMode n),kw_complex_mode_real n] with x he hr hi
  change (kwRealEmbed (kwRealMode n)) x=(kwRealMode n x:ℂ) at he
  rw [he]
  change kwRealMode n x=(kwComplexMode n x).re at hr
  rw [hr]
  apply Complex.ext <;> simp [hi]

theorem kw_embed_inner (x y : kwPeriodicReal) :
    ⟪kwRealEmbed x,kwRealEmbed y⟫_ℂ=(⟪x,y⟫_ℝ:ℂ) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL x,Complex.ofRealCLM.coeFn_compLpL y] with a hx hy
  change (kwRealEmbed x) a=(x a:ℂ) at hx
  change (kwRealEmbed y) a=(y a:ℂ) at hy
  rw [hx,hy]
  simp
  change (y a:ℂ)*(x a:ℂ)=((y a*x a:ℝ):ℂ)
  norm_cast

theorem kw_fourier_inner (i j : ℤ) :
    ⟪kwFourier i,kwFourier j⟫_ℂ=(if i=j then 1 else 0) := by
  exact (orthonormal_iff_ite.mp (@fourierBasis (2*Real.pi) kwPeriodPositive).orthonormal) i j

theorem kw_cscale_sq : conj kwCScale * kwCScale=1/2 := by
  have h : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hs : (Real.sqrt 2)≠0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply Complex.ext
  · simp [kwCScale,Complex.mul_re]
    field_simp
    nlinarith
  · simp [kwCScale,Complex.mul_im]

theorem kw_sscale_sq : conj kwSScale * kwSScale=1/2 := by
  unfold kwSScale
  simp only [map_neg,map_mul,Complex.conj_I,neg_mul, mul_neg,neg_neg]
  calc
    _= (Complex.I*(-Complex.I))*(conj kwCScale*kwCScale) := by ring
    _=1/2 := by rw [kw_cscale_sq]; simp [mul_neg,Complex.I_mul_I]

theorem kw_cos_cos_inner (k l : ℤ) (hk : 0<k) (hl : 0<l) :
    ⟪kwCosMode k,kwCosMode l⟫_ℂ=(if k=l then 1 else 0) := by
  unfold kwCosMode
  have h1:k≠-l := by omega
  have h2:-k≠l := by omega
  simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,kw_fourier_inner,
    h1,h2,if_false,neg_inj,add_zero,zero_add]
  split_ifs
  · calc
      _=(conj kwCScale*kwCScale)*2 := by ring
      _=1 := by rw [kw_cscale_sq]; norm_num
  · ring

theorem kw_sin_sin_inner (k l : ℤ) (hk : 0<k) (hl : 0<l) :
    ⟪kwSinMode k,kwSinMode l⟫_ℂ=(if k=l then 1 else 0) := by
  unfold kwSinMode
  have h1:k≠-l := by omega
  have h2:-k≠l := by omega
  simp only [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,kw_fourier_inner,
    h1,h2,if_false,neg_inj,sub_zero,zero_sub]
  split_ifs
  · calc
      _=(conj kwSScale*kwSScale)*2 := by ring
      _=1 := by rw [kw_sscale_sq]; norm_num
  · ring

theorem kw_cos_sin_inner (k l : ℤ) (hk : 0<k) (hl : 0<l) :
    ⟪kwCosMode k,kwSinMode l⟫_ℂ=0 := by
  unfold kwCosMode kwSinMode
  have h1:k≠-l := by omega
  have h2:-k≠l := by omega
  simp only [inner_smul_left,inner_smul_right,inner_sub_right,inner_add_left,kw_fourier_inner,
    h1,h2,if_false,neg_inj,zero_add]
  ring

theorem kw_sin_cos_inner (k l : ℤ) (hk : 0<k) (hl : 0<l) :
    ⟪kwSinMode k,kwCosMode l⟫_ℂ=0 := by
  rw [←inner_conj_symm,kw_cos_sin_inner l k hl hk,map_zero]

theorem kw_fourier_zero_cos (k : ℤ) (hk : 0<k) : ⟪kwFourier 0,kwCosMode k⟫_ℂ=0 := by
  unfold kwCosMode
  have h1:(0:ℤ)≠k := by omega
  have h2:(0:ℤ)≠-k := by omega
  simp [inner_smul_right,inner_add_right,kw_fourier_inner,h1,h2]

theorem kw_fourier_zero_sin (k : ℤ) (hk : 0<k) : ⟪kwFourier 0,kwSinMode k⟫_ℂ=0 := by
  unfold kwSinMode
  have h1:(0:ℤ)≠k := by omega
  have h2:(0:ℤ)≠-k := by omega
  simp [inner_smul_right,inner_sub_right,kw_fourier_inner,h1,h2]

theorem kw_cos_fourier_zero (k : ℤ) (hk : 0<k) : ⟪kwCosMode k,kwFourier 0⟫_ℂ=0 := by
  rw [←inner_conj_symm,kw_fourier_zero_cos k hk,map_zero]

theorem kw_sin_fourier_zero (k : ℤ) (hk : 0<k) : ⟪kwSinMode k,kwFourier 0⟫_ℂ=0 := by
  rw [←inner_conj_symm,kw_fourier_zero_sin k hk,map_zero]

theorem kw_frequency_pos (n : ℕ) (hn : n≠0) : (0:ℤ)<kwFrequency n := by
  unfold kwFrequency
  omega

theorem kw_frequency_parity_eq (n m : ℕ) (hp : n%2=m%2) :
    ((kwFrequency n:ℤ)=kwFrequency m) ↔ n=m := by
  unfold kwFrequency
  omega

theorem kw_complex_mode_orthonormal : Orthonormal ℂ kwComplexMode := by
  rw [orthonormal_iff_ite]
  intro n m
  by_cases hn:n=0
  · subst n
    by_cases hm:m=0
    · subst m
      change ⟪kwFourier 0,kwFourier 0⟫_ℂ=1
      exact (kw_fourier_inner 0 0).trans (if_pos rfl)
    · by_cases hp:m%2=1
      · simp [kwComplexMode,hm,hp,kw_fourier_zero_cos _ (kw_frequency_pos _ hm),Ne.symm hm]
      · simp [kwComplexMode,hm,hp,kw_fourier_zero_sin _ (kw_frequency_pos _ hm),Ne.symm hm]
  · by_cases hm:m=0
    · subst m
      by_cases hp:n%2=1
      · simp [kwComplexMode,hn,hp,kw_cos_fourier_zero _ (kw_frequency_pos _ hn)]
      · simp [kwComplexMode,hn,hp,kw_sin_fourier_zero _ (kw_frequency_pos _ hn)]
    · by_cases hp:n%2=1 <;> by_cases hq:m%2=1
      · rw [kwComplexMode,kwComplexMode,if_neg hn,if_neg hm,if_pos hp,if_pos hq,
          kw_cos_cos_inner _ _ (kw_frequency_pos _ hn) (kw_frequency_pos _ hm)]
        by_cases hh:n=m <;> simp [kw_frequency_parity_eq n m (by omega : n%2=m%2), hh]
      · have hne:n≠m := by omega
        simp [kwComplexMode,hn,hm,hp,hq,kw_cos_sin_inner _ _ (kw_frequency_pos _ hn) (kw_frequency_pos _ hm),hne]
      · have hne:n≠m := by omega
        simp [kwComplexMode,hn,hm,hp,hq,kw_sin_cos_inner _ _ (kw_frequency_pos _ hn) (kw_frequency_pos _ hm),hne]
      · rw [kwComplexMode,kwComplexMode,if_neg hn,if_neg hm,if_neg hp,if_neg hq,
          kw_sin_sin_inner _ _ (kw_frequency_pos _ hn) (kw_frequency_pos _ hm)]
        by_cases hh:n=m <;> simp [kw_frequency_parity_eq n m (by omega : n%2=m%2), hh]

theorem kw_real_mode_orthonormal : Orthonormal ℝ kwRealMode := by
  rw [orthonormal_iff_ite]
  intro n m
  apply Complex.ofReal_injective
  rw [←kw_embed_inner,kw_embed_real_mode,kw_embed_real_mode,orthonormal_iff_ite.mp kw_complex_mode_orthonormal]
  split_ifs <;> simp

theorem kw_cos_mode_index (k : ℕ) (hk : 0<k) : kwComplexMode (2*k-1)=kwCosMode (k:ℤ) := by
  unfold kwComplexMode
  rw [if_neg (by omega),if_pos (by omega)]
  congr 1
  unfold kwFrequency
  omega

theorem kw_sin_mode_index (k : ℕ) (hk : 0<k) : kwComplexMode (2*k)=kwSinMode (k:ℤ) := by
  unfold kwComplexMode
  rw [if_neg (by omega),if_neg (by omega)]
  congr 1
  unfold kwFrequency
  omega

theorem kw_real_modes_total : (Submodule.span ℝ (Set.range kwRealMode))ᗮ=⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hzero (n : ℕ) : ⟪kwComplexMode n,kwRealEmbed x⟫_ℂ=0 := by
    rw [←kw_embed_real_mode,kw_embed_inner, (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨n,rfl⟩)]
    simp
  have h0 : ⟪kwFourier 0,kwRealEmbed x⟫_ℂ=0 := by simpa [kwComplexMode] using hzero 0
  have hC : conj kwCScale≠0 := by
    intro h
    have hh:=kw_cscale_sq
    rw [h,zero_mul] at hh
    norm_num at hh
  have hS : conj kwSScale≠0 := by
    intro h
    have hh:=kw_sscale_sq
    rw [h,zero_mul] at hh
    norm_num at hh
  have hp (k : ℕ) (hk : 0<k) : ⟪kwFourier k,kwRealEmbed x⟫_ℂ=0 ∧ ⟪kwFourier (-(k:ℤ)),kwRealEmbed x⟫_ℂ=0 := by
    have hc:=hzero (2*k-1)
    have hs:=hzero (2*k)
    rw [kw_cos_mode_index k hk,kwCosMode,inner_smul_left,inner_add_left,mul_eq_zero] at hc
    rw [kw_sin_mode_index k hk,kwSinMode,inner_smul_left,inner_sub_left,mul_eq_zero] at hs
    have hc':=hc.resolve_left hC
    have hs':=hs.resolve_left hS
    constructor
    · linear_combination (1/2:ℂ)*hc' + (1/2:ℂ)*hs'
    · linear_combination (1/2:ℂ)*hc' - (1/2:ℂ)*hs'
  have hAll (k : ℤ) : ⟪kwFourier k,kwRealEmbed x⟫_ℂ=0 := by
    by_cases hk:k=0
    · simpa [hk] using h0
    · by_cases hpos:0<k
      · have hh: (k.toNat:ℤ)=k := Int.toNat_of_nonneg hpos.le
        simpa only [hh] using (hp k.toNat (by omega)).1
      · have hh: ((-k).toNat:ℤ)=-k := Int.toNat_of_nonneg (by omega)
        simpa only [hh,neg_neg] using (hp (-k).toNat (by omega)).2
  let b:=@fourierBasis (2*Real.pi) kwPeriodPositive
  have hz : kwRealEmbed x=0 := by
    apply b.repr.injective
    apply lp.ext
    funext k
    rw [b.repr_apply_apply,map_zero]
    exact hAll k
  rw [Submodule.mem_bot]
  have hnorm:=kw_embed_inner x x
  rw [hz,inner_zero_left,real_inner_self_eq_norm_sq] at hnorm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_injective (by simpa using hnorm.symm)))

def kwRealFourierBasis : HilbertBasis ℕ ℝ kwPeriodicReal :=
  HilbertBasis.mkOfOrthogonalEqBot kw_real_mode_orthonormal kw_real_modes_total

theorem kw_real_fourier_basis_apply (n : ℕ) : kwRealFourierBasis n=kwRealMode n := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot kw_real_mode_orthonormal kw_real_modes_total) n

def kwPeriodicSobBall (s : ℝ) := kwSobBall kwRealFourierBasis s

/-- Math Workspace anchor: h-53abb8b1eb5886b9
真实圆周 AddCircle(2π) 上归一化 Haar 实 L² 的周期 Sobolev 球；真实常数和成对正弦余弦完备正交基（a.e.），成对加权能量与系数 ℓ² 单位球的紧对角算子像严格等价；宽度及奇异值精确等于 (1+ceil(n/2)^2)^(-s/2)，最低频 n 方向达到宽度，且对 n≥1 为 n^{-s} 的双边常数界。 -/
theorem kw_periodic_sob_width (s : ℝ) (hs : 0<s) (n : ℕ) :
    kwWidth n (kwPeriodicSobBall s)=kwSobWeight s n :=
  kw_sob_width kwRealFourierBasis s hs n

theorem kw_periodic_sob_compact (s : ℝ) (hs : 0<s) : IsCompact (kwPeriodicSobBall s) :=
  kw_sob_ball_compact kwRealFourierBasis s hs

/-- Math Workspace anchor: h-bafd0f09a4d677f6
真实圆周实周期 Sobolev 球 s=2 的 d₂,d₃,d₄,d₅ 分别 1/2,1/5,1/5,1/10。每个正频的正余弦对引起 d_{2k−1}=d_{2k}，下一频率严格降低。 -/
theorem kw_periodic_sob_example :
    kwWidth 2 (kwPeriodicSobBall 2)=1/2 ∧ kwWidth 3 (kwPeriodicSobBall 2)=1/5 ∧
    kwWidth 4 (kwPeriodicSobBall 2)=1/5 ∧ kwWidth 5 (kwPeriodicSobBall 2)=1/10 :=
  kw_sob_width_example kwRealFourierBasis

theorem kw_fourier_exp (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle (2*Real.pi))=Complex.exp (((k:ℝ)*x:ℝ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem kw_real_mode_zero_ae :
    ⇑(kwRealMode 0) =ᵐ[@AddCircle.haarAddCircle (2*Real.pi) kwPeriodPositive] fun _=>1 := by
  unfold kwRealMode
  filter_upwards [Complex.reCLM.coeFn_compLp (kwComplexMode 0),kw_fourier_ae 0] with x h hz
  change (Complex.reCLM.compLp (kwComplexMode 0)) x = _ at h
  rw [h]
  change (kwFourier 0 x).re=1
  rw [hz,fourier_zero]
  simp

theorem kw_real_cos_mode_ae (k : ℕ) (hk : 0<k) :
    ⇑(kwRealMode (2*k-1)) =ᵐ[@AddCircle.haarAddCircle (2*Real.pi) kwPeriodPositive]
      fun x=> (Real.sqrt 2)*(fourier (k:ℤ) x).re := by
  unfold kwRealMode
  rw [kw_cos_mode_index k hk]
  filter_upwards [Complex.reCLM.coeFn_compLp (kwCosMode (k:ℤ)),Lp.coeFn_smul kwCScale (kwFourier (k:ℤ)+kwFourier (-(k:ℤ))),
    Lp.coeFn_add (kwFourier (k:ℤ)) (kwFourier (-(k:ℤ))),kw_fourier_ae (k:ℤ),kw_fourier_ae (-(k:ℤ))] with x hr hs ha hp hn
  rw [hr]
  change (kwCosMode (k:ℤ) x).re=_
  unfold kwCosMode
  rw [hs]
  change (kwCScale * ((kwFourier (k:ℤ)+kwFourier (-(k:ℤ))) x)).re=_
  rw [show ((kwFourier (k:ℤ)+kwFourier (-(k:ℤ))) x)=kwFourier (k:ℤ) x+kwFourier (-(k:ℤ)) x from ha,
    hp,hn,fourier_neg]
  simp [kwCScale,Complex.mul_re]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  ring

theorem kw_real_sin_mode_ae (k : ℕ) (hk : 0<k) :
    ⇑(kwRealMode (2*k)) =ᵐ[@AddCircle.haarAddCircle (2*Real.pi) kwPeriodPositive]
      fun x=> (Real.sqrt 2)*(fourier (k:ℤ) x).im := by
  unfold kwRealMode
  rw [kw_sin_mode_index k hk]
  filter_upwards [Complex.reCLM.coeFn_compLp (kwSinMode (k:ℤ)),Lp.coeFn_smul kwSScale (kwFourier (k:ℤ)-kwFourier (-(k:ℤ))),
    Lp.coeFn_sub (kwFourier (k:ℤ)) (kwFourier (-(k:ℤ))),kw_fourier_ae (k:ℤ),kw_fourier_ae (-(k:ℤ))] with x hr hs hd hp hn
  rw [hr]
  change (kwSinMode (k:ℤ) x).re=_
  unfold kwSinMode
  rw [hs]
  change (kwSScale * ((kwFourier (k:ℤ)-kwFourier (-(k:ℤ))) x)).re=_
  rw [show ((kwFourier (k:ℤ)-kwFourier (-(k:ℤ))) x)=kwFourier (k:ℤ) x-kwFourier (-(k:ℤ)) x from hd,
    hp,hn,fourier_neg]
  simp [kwSScale,kwCScale,Complex.mul_re,Complex.mul_im]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  ring

theorem kw_fourier_cos_sin (k : ℤ) (x : ℝ) :
    (fourier k (x : AddCircle (2*Real.pi))).re=Real.cos (k*x) ∧
      (fourier k (x : AddCircle (2*Real.pi))).im=Real.sin (k*x) := by
  rw [kw_fourier_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl,rfl⟩

theorem kw_periodic_sob_singular (s : ℝ) (hs : 0<s) (n : ℕ) :
    kwSingularValue (kwSobOperator kwRealFourierBasis s hs) n=kwSobWeight s n := by
  rw [←kw_compact_ellipsoid_width _ (kw_sob_operator_compact kwRealFourierBasis s hs),
    ←kw_sob_ball_eq_image kwRealFourierBasis s hs]
  exact kw_periodic_sob_width s hs n

theorem kw_periodic_sob_pair_strict (s : ℝ) (hs : 0<s) (k : ℕ) (hk : 0<k) :
    kwWidth (2*k-1) (kwPeriodicSobBall s)=kwWidth (2*k) (kwPeriodicSobBall s) ∧
    kwWidth (2*k) (kwPeriodicSobBall s)>kwWidth (2*k+1) (kwPeriodicSobBall s) := by
  refine ⟨kw_sob_width_pair kwRealFourierBasis s hs k hk,?_⟩
  rw [kw_periodic_sob_width s hs,kw_periodic_sob_width s hs]
  apply Real.rpow_lt_rpow_of_neg (kw_sob_base_pos _) _ (by linarith)
  unfold kwSobBase kwFrequency
  have h1 : (2*k+1)/2=k := by omega
  have h2 : (2*k+1+1)/2=k+1 := by omega
  rw [h1,h2]
  push_cast
  nlinarith [show (0:ℝ)≤k by positivity]


end Fourier



end
end MathLibrary.ApproximationTheory
