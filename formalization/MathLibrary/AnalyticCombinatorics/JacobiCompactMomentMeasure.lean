import MathLibrary.AnalyticCombinatorics.JacobiGaussianQuadrature
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace MathLibrary.AnalyticCombinatorics
open Matrix Polynomial MeasureTheory Filter Set Finset
open scoped BigOperators Topology ENNReal Matrix
noncomputable section

/-- All actual spectral nodes lie in the common compact interval.
Use a maximal absolute coordinate of the genuine eigenvector and the
actual zero-extended tridiagonal equation. Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinGaussNode_abs_le (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j, |a j|≤A) (hb:∀ j, b (j+1)≤B)
    (h:ℕ) (i:Fin (h+1)) :
    |motzkinGaussNode a b h i|≤A+2*Real.sqrt B := by
  classical
  let v:=motzkinGaussVector a b h i
  let f:=motzkinJacobiExtend h v
  obtain ⟨j,_,hj⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin (h+1))) (fun k=>|v k|) Finset.univ_nonempty
  have hmax(k:ℕ):|f k|≤|v j|:=by
    by_cases hk:k<h+1
    · simpa [f,motzkinJacobiExtend,hk] using hj ⟨k,hk⟩ (Finset.mem_univ _)
    · simp [f,motzkinJacobiExtend,hk]
  have hpos:0 < |v j| :=by
    by_contra hn
    have hz:v=0:=by
      funext k
      have hh:=hj k (Finset.mem_univ k)
      have hk:|v k|=0:=le_antisymm (hh.trans (le_of_not_gt hn)) (abs_nonneg _)
      exact abs_eq_zero.mp hk
    exact motzkinGaussVector_ne_zero a b h i hz
  have he:=congrFun (motzkinGaussVector_eigen a b h i) j
  change (motzkinJacobi a b h *ᵥ v) j=motzkinGaussNode a b h i*v j at he
  have hfun:(fun k:Fin (h+1)=>f k.val)=v:=by
    funext k
    exact motzkinJacobiExtend_inside h v k
  rw [←hfun,motzkinJacobi_mulVec a b h f
    (fun k hk=>motzkinJacobiExtend_outside h v k hk)] at he
  change Real.sqrt (b (j.val+1))*f (j.val+1)+a j.val*f j.val+
      (if 0<j.val then Real.sqrt (b j.val)*f (j.val-1) else 0)=
      motzkinGaussNode a b h i*f j.val at he
  have he' : Real.sqrt (b (j.val+1))*f (j.val+1)+a j.val*f j.val+
      (if 0<j.val then Real.sqrt (b j.val)*f (j.val-1) else 0)=
      motzkinGaussNode a b h i*v j :=
    he.trans (congrArg (fun x=>motzkinGaussNode a b h i*x) (motzkinJacobiExtend_inside h v j))
  have hu:|Real.sqrt (b (j.val+1))*f (j.val+1)|≤Real.sqrt B*|v j|:=by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (hb _)) (hmax _) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hm:|a j.val*f j.val|≤A*|v j|:=by
    rw [abs_mul]
    exact mul_le_mul (ha _) (hmax _) (abs_nonneg _) ((abs_nonneg _).trans (ha j.val))
  have hd:|(if 0<j.val then Real.sqrt (b j.val)*f (j.val-1) else 0)|≤Real.sqrt B*|v j|:=by
    split
    · rename_i hposj
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      have hbj:b j.val≤B:=by
        have hh:=hb (j.val-1)
        rwa [show j.val-1+1=j.val by omega] at hh
      exact mul_le_mul (Real.sqrt_le_sqrt hbj) (hmax _) (abs_nonneg _) (Real.sqrt_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have ht:|motzkinGaussNode a b h i| * |v j| ≤ (A+2*Real.sqrt B) * |v j| :=by
    rw [←abs_mul,←he']
    have hh:=abs_add_le (Real.sqrt (b (j.val+1))*f (j.val+1)+a j.val*f j.val)
      (if 0<j.val then Real.sqrt (b j.val)*f (j.val-1) else 0)
    have hh' := abs_add_le (Real.sqrt (b (j.val+1))*f (j.val+1)) (a j.val*f j.val)
    linarith
  exact le_of_mul_le_mul_right ht hpos

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
abbrev MotzkinMomentInterval (M:ℝ):=Set.Icc (-M) M

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
def motzkinGaussCompactNode (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hb:∀ j,b (j+1)≤B)
    (h:ℕ) (i:Fin (h+1)) : MotzkinMomentInterval (A+2*Real.sqrt B) :=
  ⟨motzkinGaussNode a b h i,abs_le.mp (motzkinGaussNode_abs_le a b A B ha hb h i)⟩

/-- Literal finite Gaussian probability law on the compact interval. Math Workspace anchor: h-3d9bb68070b22505 -/
def motzkinGaussCompactMeasure (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hb:∀ j,b (j+1)≤B) (h:ℕ) :
    Measure (MotzkinMomentInterval (A+2*Real.sqrt B)) :=
  ∑ i:Fin (h+1),ENNReal.ofReal (motzkinGaussWeight a b h i) •
    Measure.dirac (motzkinGaussCompactNode a b A B ha hb h i)

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinGaussCompactMeasure_univ (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hb:∀ j,b (j+1)≤B) (h:ℕ) :
    motzkinGaussCompactMeasure a b A B ha hb h Set.univ=1 := by
  classical
  unfold motzkinGaussCompactMeasure
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>(show 0≤motzkinGaussWeight a b h i from sq_nonneg _)),
    motzkinGaussWeight_sum,ENNReal.ofReal_one]

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
def motzkinGaussCompactLaw (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hb:∀ j,b (j+1)≤B) (h:ℕ) :
    ProbabilityMeasure (MotzkinMomentInterval (A+2*Real.sqrt B)) :=
  ⟨motzkinGaussCompactMeasure a b A B ha hb h,⟨motzkinGaussCompactMeasure_univ a b A B ha hb h⟩⟩

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinGaussCompact_integral (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hb:∀ j,b (j+1)≤B) (h:ℕ)
    (f:MotzkinMomentInterval (A+2*Real.sqrt B)→ℝ) :
    (∫ x,f x ∂(motzkinGaussCompactLaw a b A B ha hb h : Measure _))=
      ∑ i:Fin (h+1),motzkinGaussWeight a b h i*f (motzkinGaussCompactNode a b A B ha hb h i) := by
  classical
  change (∫ x,f x ∂motzkinGaussCompactMeasure a b A B ha hb h)=_
  unfold motzkinGaussCompactMeasure
  rw [integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal ((show 0≤motzkinGaussWeight a b h i from sq_nonneg _)),smul_eq_mul]
  · intro i _
    exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
def motzkinMomentEvaluation (M:ℝ) (m:ℕ):C(MotzkinMomentInterval M,ℝ):=
  ⟨fun x=>(x.val)^m,continuous_subtype_val.pow m⟩

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinGaussCompact_exact (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hb:∀ j,0<b (j+1)) (hbB:∀ j,b (j+1)≤B) (h m:ℕ)
    (hm:m<2*(h+1)) :
    (∫ x,(Subtype.val x)^m ∂(motzkinGaussCompactLaw a b A B ha hbB h : Measure (MotzkinMomentInterval (A+2*Real.sqrt B))))=motzkinMoment a b 0 m := by
  rw [motzkinGaussCompact_integral]
  have he:=motzkinGaussQ_exact a b hb h (X^m) (by simpa using hm)
  rw [motzkinMomentL_X_pow,motzkinGaussQ] at he
  simpa [motzkinGaussCompactNode] using he.symm

/-- Probability measures on the same compact interval with identical ordinary
moments integrate every polynomial identically. Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinCompact_polynomial_eq (M:ℝ) (μ ν:ProbabilityMeasure (MotzkinMomentInterval M))
    (hm:∀ m:ℕ,(∫ x,(Subtype.val x)^m ∂(μ:Measure (MotzkinMomentInterval M)))=∫ x,(Subtype.val x)^m ∂(ν:Measure (MotzkinMomentInterval M)))
    (p:Polynomial ℝ) :
    (∫ x,p.eval (Subtype.val x) ∂(μ:Measure (MotzkinMomentInterval M)))=∫ x,p.eval (Subtype.val x) ∂(ν:Measure (MotzkinMomentInterval M)) := by
  have hi (ξ:ProbabilityMeasure (MotzkinMomentInterval M)) (j:ℕ) :
      Integrable (fun x:MotzkinMomentInterval M=>p.coeff j*x.val^j) (ξ:Measure (MotzkinMomentInterval M)) := by
    exact ((BoundedContinuousFunction.mkOfCompact (motzkinMomentEvaluation M j)).integrable _).const_mul _
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finset_sum _ (fun j _=>hi μ j),integral_finset_sum _ (fun j _=>hi ν j)]
  simp_rw [integral_const_mul,hm]

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinCompact_integral_norm_bound (M:ℝ)
    (μ:ProbabilityMeasure (MotzkinMomentInterval M)) (f:C(MotzkinMomentInterval M,ℝ)) :
    |∫ x,f x ∂(μ:Measure (MotzkinMomentInterval M))|≤‖f‖ := by
  simpa [Real.norm_eq_abs,Measure.real] using
    (norm_integral_le_of_norm_le_const (μ:=(μ:Measure (MotzkinMomentInterval M)))
      (Filter.Eventually.of_forall (fun x=>f.norm_coe_le_norm x)))

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinCompact_integrable (M:ℝ) (μ:ProbabilityMeasure (MotzkinMomentInterval M))
    (f:C(MotzkinMomentInterval M,ℝ)) : Integrable f (μ:Measure (MotzkinMomentInterval M)) :=
  (BoundedContinuousFunction.mkOfCompact f).integrable _

/-- Exact uniqueness for all probability measures on the fixed interval,
by genuine uniform polynomial approximation, not merely for atomic laws. Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinCompact_moments_injective (M:ℝ) (μ ν:ProbabilityMeasure (MotzkinMomentInterval M))
    (hm:∀ m:ℕ,(∫ x,(Subtype.val x)^m ∂(μ:Measure (MotzkinMomentInterval M)))=∫ x,(Subtype.val x)^m ∂(ν:Measure (MotzkinMomentInterval M))) : μ=ν := by
  apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding _).injective
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro g
  let f:=g.toContinuousMap
  change (∫ x,f x ∂(μ:Measure (MotzkinMomentInterval M)))=∫ x,f x ∂(ν:Measure (MotzkinMomentInterval M))
  by_contra hn
  let δ := |(∫ x,f x ∂(μ:Measure (MotzkinMomentInterval M)))-(∫ x,f x ∂(ν:Measure (MotzkinMomentInterval M)))|
  have hδ : 0 < δ :=abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨p,hp⟩:=exists_polynomial_near_continuousMap (-M) M f (δ/3) (by positivity)
  let q:=p.toContinuousMapOn (MotzkinMomentInterval M)
  change ‖q-f‖<δ/3 at hp
  have hq:(∫ x,q x ∂(μ:Measure (MotzkinMomentInterval M)))=∫ x,q x ∂(ν:Measure (MotzkinMomentInterval M)):=
    motzkinCompact_polynomial_eq M μ ν hm p
  have hu:=motzkinCompact_integral_norm_bound M μ (q-f)
  have hv:=motzkinCompact_integral_norm_bound M ν (q-f)
  change |∫ x,q x-f x ∂(μ:Measure (MotzkinMomentInterval M))|≤‖q-f‖ at hu
  change |∫ x,q x-f x ∂(ν:Measure (MotzkinMomentInterval M))|≤‖q-f‖ at hv
  rw [integral_sub (motzkinCompact_integrable M μ q) (motzkinCompact_integrable M μ f)] at hu
  rw [integral_sub (motzkinCompact_integrable M ν q) (motzkinCompact_integrable M ν f)] at hv
  have hh:=abs_add_le ((∫ x,f x ∂(μ:Measure (MotzkinMomentInterval M)))-(∫ x,q x ∂(μ:Measure (MotzkinMomentInterval M))))
      ((∫ x,q x ∂(ν:Measure (MotzkinMomentInterval M)))-(∫ x,f x ∂(ν:Measure (MotzkinMomentInterval M))))
  rw [abs_sub_comm (∫ x,f x ∂(μ:Measure (MotzkinMomentInterval M)))] at hh
  rw [hq] at hh hu
  have he:((∫ x,f x ∂(μ:Measure (MotzkinMomentInterval M)))-(∫ x,q x ∂(ν:Measure (MotzkinMomentInterval M))))+
      ((∫ x,q x ∂(ν:Measure (MotzkinMomentInterval M)))-(∫ x,f x ∂(ν:Measure (MotzkinMomentInterval M))))=
        (∫ x,f x ∂(μ:Measure (MotzkinMomentInterval M)))-(∫ x,f x ∂(ν:Measure (MotzkinMomentInterval M))):=by ring
  rw [he] at hh
  change δ≤_ at hh
  linarith

/-- Genuine existence, unique compact moment law, and full weak convergence.
Compactness of probability measures is Mathlib's RMK-based compactness
theorem; polynomial moments are eventually exactly those of the original
unbounded path model. Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinGaussCompact_limit (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hb:∀ j,0<b (j+1)) (hbB:∀ j,b (j+1)≤B) :
    ∃ μ:ProbabilityMeasure (MotzkinMomentInterval (A+2*Real.sqrt B)),
      (∀ m:ℕ,(∫ x,(Subtype.val x)^m ∂(μ:Measure (MotzkinMomentInterval (A+2*Real.sqrt B))))=motzkinMoment a b 0 m) ∧
      (∀ ν:ProbabilityMeasure (MotzkinMomentInterval (A+2*Real.sqrt B)),
        (∀ m:ℕ,(∫ x,(Subtype.val x)^m ∂(ν:Measure (MotzkinMomentInterval (A+2*Real.sqrt B))))=motzkinMoment a b 0 m)→ν=μ) ∧
      Tendsto (motzkinGaussCompactLaw a b A B ha hbB) atTop (𝓝 μ) := by
  let M:=A+2*Real.sqrt B
  let seq:=motzkinGaussCompactLaw a b A B ha hbB
  have hc (μ:ProbabilityMeasure (MotzkinMomentInterval M)) (hμ:MapClusterPt μ atTop seq) (m:ℕ):
      (∫ x,(Subtype.val x)^m ∂(μ:Measure (MotzkinMomentInterval M)))=motzkinMoment a b 0 m := by
    have hclosed:IsClosed {ν:ProbabilityMeasure (MotzkinMomentInterval M)|
        (∫ x,motzkinMomentEvaluation M m x ∂(ν:Measure (MotzkinMomentInterval M)))=motzkinMoment a b 0 m}:=
      isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap _) continuous_const
    exact hclosed.mem_of_mapClusterPt hμ (by
      filter_upwards [eventually_ge_atTop m] with h hh
      exact motzkinGaussCompact_exact a b A B ha hb hbB h m (by omega))
  obtain ⟨μ,hμ⟩:=exists_clusterPt_of_compactSpace (Filter.map seq atTop)
  refine ⟨μ,hc μ hμ,?_,?_⟩
  · intro ν hν
    exact motzkinCompact_moments_injective M ν μ (fun m=>(hν m).trans (hc μ hμ m).symm)
  · apply tendsto_nhds_of_unique_mapClusterPt
    intro ν hν
    exact motzkinCompact_moments_injective M ν μ (fun m=>(hc ν hν m).trans (hc μ hμ m).symm)

/-- For every continuous function on the interval itself, not only globally
bounded continuous functions on the real line, weak convergence gives
the literal integrals of the compact Gaussian rules. Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinGaussCompact_continuous_integral_limit (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hbB:∀ j,b (j+1)≤B)
    (μ:ProbabilityMeasure (MotzkinMomentInterval (A+2*Real.sqrt B)))
    (ht:Tendsto (motzkinGaussCompactLaw a b A B ha hbB) atTop (𝓝 μ))
    (g:C(MotzkinMomentInterval (A+2*Real.sqrt B),ℝ)) :
    Tendsto (fun h=>∑ i:Fin (h+1),motzkinGaussWeight a b h i*
        g (motzkinGaussCompactNode a b A B ha hbB h i)) atTop
      (𝓝 (∫ x,g x ∂(μ:Measure (MotzkinMomentInterval (A+2*Real.sqrt B))))) := by
  have hi:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (BoundedContinuousFunction.mkOfCompact g)
  simpa only [BoundedContinuousFunction.mkOfCompact_apply,motzkinGaussCompact_integral] using hi

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
def motzkinIntervalPush (M:ℝ) (μ:ProbabilityMeasure (MotzkinMomentInterval M)) : ProbabilityMeasure ℝ :=
  μ.map measurable_subtype_coe.aemeasurable

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinIntervalPush_supported (M:ℝ) (μ:ProbabilityMeasure (MotzkinMomentInterval M)) :
    (motzkinIntervalPush M μ:Measure ℝ) (MotzkinMomentInterval M)ᶜ=0 := by
  rw [motzkinIntervalPush,ProbabilityMeasure.map_apply' _ _ isClosed_Icc.measurableSet.compl]
  have he : (Subtype.val : MotzkinMomentInterval M→ℝ) ⁻¹' (MotzkinMomentInterval M)ᶜ=∅:=by
    ext x
    simp
  rw [he,measure_empty]

/-- Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinIntervalPush_integral (M:ℝ) (μ:ProbabilityMeasure (MotzkinMomentInterval M)) (g:ℝ→ℝ) :
    (∫ x,g x ∂(motzkinIntervalPush M μ:Measure ℝ))=∫ x,g (Subtype.val x) ∂(μ:Measure (MotzkinMomentInterval M)) := by
  exact (MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).integral_map g

/-- Every real probability supported on this interval is the pushforward
of an actual interval probability, with no additional regularity assumption. Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinIntervalPush_surjective_supported (M:ℝ) (μ:ProbabilityMeasure ℝ)
    (hs:(μ:Measure ℝ) (MotzkinMomentInterval M)ᶜ=0) :
    ∃ ν:ProbabilityMeasure (MotzkinMomentInterval M),motzkinIntervalPush M ν=μ := by
  let K:=MotzkinMomentInterval M
  let e:K→ℝ:=Subtype.val
  have he:MeasurableEmbedding e:=MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet
  have hK:MeasurableSet K:=isClosed_Icc.measurableSet
  have hmass:(μ:Measure ℝ) K=1:=by
    have hh:=measure_add_measure_compl (μ:=(μ:Measure ℝ)) hK
    simpa [K,hs] using hh
  let ν:ProbabilityMeasure K:=⟨(μ:Measure ℝ).comap e,⟨by
    rw [Measure.comap_apply e he.injective (fun _ ht=>he.measurableSet_image' ht) _ MeasurableSet.univ,
      Set.image_univ,Subtype.range_val]
    exact hmass⟩⟩
  refine ⟨ν,ProbabilityMeasure.toMeasure_injective ?_⟩
  ext s hs'
  change ((μ:Measure ℝ).comap e).map e s=(μ:Measure ℝ) s
  rw [Measure.map_apply he.measurable hs',Measure.comap_apply e he.injective
    (fun _ ht=>he.measurableSet_image' ht) _ (he.measurable hs'),Set.image_preimage_eq_inter_range,
    Subtype.range_val,←Measure.restrict_apply hs',Measure.restrict_eq_self_of_ae_mem]
  exact hs

/-- Actual real Gaussian rule as a weighted sum of Dirac measures. Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinGaussCompact_push_atom (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hb:∀ j,b (j+1)≤B) (h:ℕ) :
    (motzkinIntervalPush (A+2*Real.sqrt B) (motzkinGaussCompactLaw a b A B ha hb h):Measure ℝ)=
      ∑ i:Fin (h+1),ENNReal.ofReal (motzkinGaussWeight a b h i) •
        Measure.dirac (motzkinGaussNode a b h i) := by
  classical
  ext s hs
  rw [motzkinIntervalPush,ProbabilityMeasure.map_apply' _ _ hs]
  change motzkinGaussCompactMeasure a b A B ha hb h (Subtype.val ⁻¹' s)=_
  unfold motzkinGaussCompactMeasure
  rw [Measure.finset_sum_apply,Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply',hs,measurable_subtype_coe hs]
  congr 1

/-- Corollary 31.4 in its original real-measure formulation. This is
uniqueness among all probability measures supported on the fixed compact
interval; the finite measures are the literal original spectral atoms.
The interval formulation additionally establishes integral convergence
for every continuous function defined on the interval itself. Math Workspace anchor: h-3d9bb68070b22505 -/
theorem motzkinBoundedMomentMeasure (a b:ℕ→ℝ) (A B:ℝ)
    (ha:∀ j,|a j|≤A) (hb:∀ j,0<b (j+1)) (hbB:∀ j,b (j+1)≤B) :
    ∃ μ:ProbabilityMeasure ℝ,
      (μ:Measure ℝ) (MotzkinMomentInterval (A+2*Real.sqrt B))ᶜ=0 ∧
      (∀ m:ℕ,(∫ x,x^m ∂(μ:Measure ℝ))=motzkinMoment a b 0 m) ∧
      (∀ ν:ProbabilityMeasure ℝ,(ν:Measure ℝ) (MotzkinMomentInterval (A+2*Real.sqrt B))ᶜ=0→
        (∀ m:ℕ,(∫ x,x^m ∂(ν:Measure ℝ))=motzkinMoment a b 0 m)→ν=μ) ∧
      Tendsto (fun h=>motzkinIntervalPush (A+2*Real.sqrt B)
          (motzkinGaussCompactLaw a b A B ha hbB h)) atTop (𝓝 μ) := by
  obtain ⟨ν,hm,hu,ht⟩:=motzkinGaussCompact_limit a b A B ha hb hbB
  let M:=A+2*Real.sqrt B
  refine ⟨motzkinIntervalPush M ν,motzkinIntervalPush_supported M ν,?_,?_,?_⟩
  · intro m
    rw [motzkinIntervalPush_integral]
    exact hm m
  · intro μ hs hμ
    obtain ⟨ξ,hξ⟩:=motzkinIntervalPush_surjective_supported M μ hs
    have hxm(m:ℕ):(∫ x,(Subtype.val x)^m ∂(ξ:Measure (MotzkinMomentInterval M)))=motzkinMoment a b 0 m:=by
      rw [←motzkinIntervalPush_integral M ξ (fun x=>x^m),hξ,hμ]
    rw [←hξ,hu ξ hxm]
  · exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_subtype_val

end
end MathLibrary.AnalyticCombinatorics
