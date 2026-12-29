import MathLibrary.OpticalCoherence.CountableBernoulliTiltSaddlepoint

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal Topology ProbabilityTheory unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
def bernoulliSideTail {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (m e:ℤ) : ℝ :=
  μ.real {ω|0≤e*((bernoulliSpectralTotalNat X ω:ℤ)-m)}

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_side_tail_upper {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (m:ℤ) :
    bernoulliSideTail μ X m 1=μ.real {ω|m≤(bernoulliSpectralTotalNat X ω:ℤ)} := by
  unfold bernoulliSideTail
  congr 1
  ext ω
  simp

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_side_tail_lower {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (m:ℤ) :
    bernoulliSideTail μ X m (-1)=μ.real {ω|(bernoulliSpectralTotalNat X ω:ℤ)≤m} := by
  unfold bernoulliSideTail
  congr 1
  ext ω
  simp

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_side_tail_sum (hp:Summable p) (m e:ℤ) (he:e=1∨e= -1) :
    Summable (fun k:ℕ=>bernoulliIntegerMass μ X (m+e*(k:ℤ))) ∧
    bernoulliSideTail μ X m e=∑' k:ℕ,bernoulliIntegerMass μ X (m+e*(k:ℤ)) := by
  let f:=fun k:ℕ=>{ω|(bernoulliSpectralTotalNat X ω:ℤ)=m+e*(k:ℤ)}
  have hF:⋃ k,f k={ω|0≤e*((bernoulliSpectralTotalNat X ω:ℤ)-m)}:=by
    ext ω
    simp only [mem_iUnion,mem_setOf_eq,f]
    rcases he with rfl|rfl
    · constructor
      · rintro ⟨k,hk⟩;simp only [one_mul] at hk ⊢;omega
      · intro hk
        simp only [one_mul] at hk
        let k:=((bernoulliSpectralTotalNat X ω:ℤ)-m).toNat
        have hk':(k:ℤ)=(bernoulliSpectralTotalNat X ω:ℤ)-m:=Int.toNat_of_nonneg hk
        exact ⟨k,by omega⟩
    · constructor
      · rintro ⟨k,hk⟩;simp only [neg_mul,one_mul] at hk ⊢;omega
      · intro hk
        simp only [neg_mul,one_mul] at hk
        let k:=(m-(bernoulliSpectralTotalNat X ω:ℤ)).toNat
        have hk':(k:ℤ)=m-(bernoulliSpectralTotalNat X ω:ℤ):=Int.toNat_of_nonneg (by omega)
        exact ⟨k,by omega⟩
  have hdis:Pairwise (fun j k : ℕ => AEDisjoint μ (f j) (f k)):=by
    intro j k hjk
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro ω hj hk
    change (bernoulliSpectralTotalNat X ω:ℤ)=m+e*(j:ℤ) at hj
    change (bernoulliSpectralTotalNat X ω:ℤ)=m+e*(k:ℤ) at hk
    rcases he with rfl|rfl <;> simp only [one_mul,neg_mul] at hj hk <;> omega
  have hf:∀ k,NullMeasurableSet (f k) μ:=by
    intro k
    exact ((measurable_of_countable (fun n:ℕ=>(n:ℤ))).comp_aemeasurable
      (bernoulli_total_nat_aemeasurable h hp)).nullMeasurableSet_preimage (measurableSet_singleton _)
  have hsum:=measure_iUnion₀ hdis hf
  have hfinite:(∑' k,μ (f k))≠∞:=by rw [←hsum];exact measure_ne_top _ _
  refine ⟨ENNReal.summable_toReal hfinite,?_⟩
  unfold bernoulliSideTail
  rw [←hF,measureReal_def,hsum,ENNReal.tsum_toReal_eq (fun _=>measure_ne_top _ _)]
  rfl

end Actual

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
def geometricTailWeight (r:ℝ) (k:ℕ) : ℝ := (1-Real.exp (-r))*Real.exp (-r)^k

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem geometric_tail_weight_nonneg (r:ℝ) (hr:0<r) (k:ℕ) : 0≤geometricTailWeight r k := by
  unfold geometricTailWeight
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem geometric_tail_weight_hasSum (r:ℝ) (hr:0<r) :
    HasSum (geometricTailWeight r) 1 := by
  let q:=Real.exp (-r)
  have hq:0<q:=Real.exp_pos _
  have hq1:q<1:=by unfold q;rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by linarith)
  have hs:HasSum (fun k:ℕ=>q^k) (1-q)⁻¹:=hasSum_geometric_of_lt_one hq.le hq1
  have hh:=hs.mul_left (1-q)
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt hq1))] at hh
  exact hh

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem geometric_tail_weight_first_moment (r:ℝ) (hr:0<r) :
    Summable (fun k:ℕ=>geometricTailWeight r k*(k:ℝ)) ∧
    (∑' k:ℕ,geometricTailWeight r k*(k:ℝ))≤1/r := by
  let q:=Real.exp (-r)
  have hq:0<q:=Real.exp_pos _
  have hq1:q<1:=by unfold q;rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by linarith)
  have hnorm:‖q‖<1:=by rw [Real.norm_of_nonneg hq.le];exact hq1
  have hs:=hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hm:=hs.mul_left (1-q)
  have he:(fun k:ℕ=>geometricTailWeight r k*(k:ℝ))=fun k:ℕ=>(1-q)*((k:ℝ)*q^k):=by
    funext k;unfold geometricTailWeight q;ring_nf
  rw [he]
  refine ⟨hm.summable,?_⟩
  rw [hm.tsum_eq]
  have hh:(1-q)*(q/(1-q)^2)=q/(1-q):=by field_simp [sub_ne_zero.mpr (ne_of_gt hq1)]
  rw [hh]
  have hh':q/(1-q)=1/(Real.exp r-1):=by
    unfold q
    rw [Real.exp_neg]
    have he:1<Real.exp r:=by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr hr
    have hne:1-(Real.exp r)⁻¹≠0:=by
      rw [←Real.exp_neg]
      change 1-q≠0
      exact sub_ne_zero.mpr (ne_of_gt hq1)
    field_simp [hne,ne_of_gt (Real.exp_pos r),ne_of_gt (sub_pos.mpr he)]
  rw [hh']
  have he:0<Real.exp r-1:=by linarith [Real.add_one_le_exp r]
  exact one_div_le_one_div_of_le hr (by linarith [Real.add_one_le_exp r])

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem gaussian_density_origin_lipschitz (x:ℝ) :
    |standardGaussianDensity x-(Real.sqrt (2*Real.pi))⁻¹|≤
      (Real.sqrt (2*Real.pi))⁻¹*|x| := by
  let H:ℝ:=(Real.sqrt (2*Real.pi))⁻¹
  have hH:0≤H:=by unfold H;positivity
  have hex:Real.exp (-(x^2)/2)≤1:=Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  unfold standardGaussianDensity
  change |H*Real.exp (-(x^2)/2)-H|≤H*|x|
  rw [show H*Real.exp (-(x^2)/2)-H=H*(Real.exp (-(x^2)/2)-1) by ring_nf,
    abs_mul,abs_of_nonneg hH,abs_of_nonpos (sub_nonpos.mpr hex)]
  apply mul_le_mul_of_nonneg_left _ hH
  by_cases hx:|x|≤2
  · have hab:0≤|x|:=abs_nonneg _
    have hsq:|x|^2=x^2:=sq_abs _
    have hb:|x|^2≤2*|x|:=by nlinarith [mul_nonneg hab (sub_nonneg.mpr hx)]
    have he:=Real.add_one_le_exp (-(x^2)/2)
    nlinarith
  · have he:0≤Real.exp (-(x^2)/2):=Real.exp_nonneg _
    linarith


/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
def bernoulliGaussianLocalL1 {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) : ℝ :=
  (∫ t:ℝ,‖bernoulliCutoffChar μ X p t-gaussianFourierFactor t‖)/(2*Real.pi)

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_gaussian_local_l1_nonneg {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) : 0≤bernoulliGaussianLocalL1 μ X p := by
  unfold bernoulliGaussianLocalL1
  exact div_nonneg (integral_nonneg fun _=>norm_nonneg _) (by positivity)

section Actual2
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_side_tilted_weight_identity (hp:Summable p) (e:ℤ) (he:e=1∨e= -1)
    (r:ℝ) (m:ℤ) :
    (1-Real.exp (-r))*Real.sqrt (bernoulliTiltSeries2 p ((e:ℝ)*r))*
      Real.exp (bernoulliSaddleRate μ X p ((e:ℝ)*r) m)*bernoulliSideTail μ X m e =
      ∑' k:ℕ,geometricTailWeight r k*
        (Real.sqrt (bernoulliTiltSeries2 p ((e:ℝ)*r))*
        bernoulliIntegerMass (spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one ((e:ℝ)*r)))
          spectralBernoulliCoordinate (m+e*(k:ℤ))) := by
  let s:ℝ:=(e:ℝ)*r
  let K:=bernoulliCumulantSeries p s
  let a:=bernoulliSaddleRate μ X p s m
  let d:=Real.sqrt (bernoulliTiltSeries2 p s)
  let ν:=spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s)
  let P:=fun k:ℕ=>bernoulliIntegerMass μ X (m+e*(k:ℤ))
  let Q:=fun k:ℕ=>bernoulliIntegerMass ν spectralBernoulliCoordinate (m+e*(k:ℤ))
  let A:ℝ:=(1-Real.exp (-r))*d*Real.exp a
  have hs0:s*(e:ℝ)=r:=by rcases he with rfl|rfl <;> unfold s <;> norm_num
  have ha:a=s*(m:ℝ)-K:=bernoulli_saddle_rate_eq h hp s m
  have hmass(k:ℕ):P k=Real.exp (-a)*(Real.exp (-r)^k)*Q k:=by
    unfold P Q ν
    rw [bernoulli_tilted_integer_mass h hp s]
    have hE:K-s*((m+e*(k:ℤ):ℤ):ℝ)= -a+(k:ℝ)*(-r):=by
      push_cast
      rw [ha]
      calc
        _= -(s*(m:ℝ)-K)-(s*(e:ℝ))*(k:ℝ):=by ring_nf
        _=_:=by rw [hs0];ring_nf
    change Real.exp (K-s*((m+e*(k:ℤ):ℤ):ℝ))*Q k=_
    rw [hE,Real.exp_add,Real.exp_nat_mul]
  have hterm(k:ℕ):A*P k=geometricTailWeight r k*(d*Q k):=by
    rw [hmass]
    unfold A geometricTailWeight
    have heq:Real.exp a*Real.exp (-a)=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _=(1-Real.exp (-r))*Real.exp (-r)^k*d*Q k*(Real.exp a*Real.exp (-a)):=by ring_nf
      _=_:=by rw [heq,mul_one];ring_nf
  change A*bernoulliSideTail μ X m e=∑' k,geometricTailWeight r k*(d*Q k)
  have hsP:Summable P:=(bernoulli_side_tail_sum h hp m e he).1
  rw [(bernoulli_side_tail_sum h hp m e he).2,←hsP.tsum_mul_left A]
  exact tsum_congr hterm

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_geometric_weighted_gaussian_error (hp:Summable p) (e:ℤ) (he:e=1∨e= -1)
    (r:ℝ) (hr:0<r) (m:ℤ) (hD:0<(∑' j,bernoulliSpectralVariance p j))
    (hm:(∑' j,p j)=(m:ℝ)) :
    |(∑' k:ℕ,geometricTailWeight r k*
      (Real.sqrt (∑' j,bernoulliSpectralVariance p j)*
        bernoulliIntegerMass μ X (m+e*(k:ℤ))))-(Real.sqrt (2*Real.pi))⁻¹|
      ≤bernoulliGaussianLocalL1 μ X p+(Real.sqrt (2*Real.pi))⁻¹/
        (r*Real.sqrt (∑' j,bernoulliSpectralVariance p j)) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  let H:ℝ:=(Real.sqrt (2*Real.pi))⁻¹
  let R:=bernoulliGaussianLocalL1 μ X p
  let w:=geometricTailWeight r
  let F:=fun k:ℕ=>d*bernoulliIntegerMass μ X (m+e*(k:ℤ))
  have hd:0<d:=Real.sqrt_pos.mpr hD
  have hH:0≤H:=by unfold H;positivity
  have hR:0≤R:=bernoulli_gaussian_local_l1_nonneg μ X p
  have hws:=geometric_tail_weight_hasSum r hr
  have hwm:=geometric_tail_weight_first_moment r hr
  have hW(k:ℕ):0≤w k:=geometric_tail_weight_nonneg r hr k
  have hErr(k:ℕ):|F k-H|≤R+(H/d)*(k:ℝ):=by
    let x:ℝ:=((m+e*(k:ℤ):ℤ):ℝ)-(∑' j,p j)
    have hx:x=(e:ℝ)*(k:ℝ):=by unfold x;rw [hm];push_cast;ring_nf
    have hL:=bernoulli_local_clt_uniform_error h hp (m+e*(k:ℤ)) hD
    change |F k-standardGaussianDensity (x/d)|≤R at hL
    have hLip:=gaussian_density_origin_lipschitz (x/d)
    have hxnorm:|x/d|=(k:ℝ)/d:=by
      rw [hx,abs_div,abs_of_pos hd,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤k)]
      have he':|(e:ℝ)|=1:=by rcases he with rfl|rfl <;> norm_num
      rw [he',one_mul]
    rw [hxnorm] at hLip
    calc
      _≤|F k-standardGaussianDensity (x/d)|+|standardGaussianDensity (x/d)-H|:=abs_sub_le _ _ _
      _≤R+H*((k:ℝ)/d):=add_le_add hL hLip
      _=_:=by ring_nf
  let V:=fun k:ℕ=>w k*(F k-H)
  let G:=fun k:ℕ=>w k*R+(H/d)*(w k*(k:ℝ))
  have hG:Summable G:=(hws.summable.mul_right R).add (hwm.1.mul_left (H/d))
  have hb(k:ℕ):‖V k‖≤G k:=by
    unfold V G
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hW k)]
    calc
      _≤w k*(R+H/d*(k:ℝ)):=mul_le_mul_of_nonneg_left (hErr k) (hW k)
      _=_:=by ring_nf
  have hV:Summable V:=hG.of_norm_bounded hb
  have hF:Summable (fun k=>w k*F k):=by
    convert hV.add (hws.summable.mul_right H) using 1
    funext k;unfold V w;ring_nf
  have heq:(∑' k,V k)=(∑' k,w k*F k)-H:=by
    unfold V
    simp_rw [mul_sub]
    rw [hF.tsum_sub (hws.summable.mul_right H),hws.summable.tsum_mul_right,hws.tsum_eq,one_mul]
  have hsum:(∑' k,G k)≤R+H/(r*d):=by
    unfold G
    rw [(hws.summable.mul_right R).tsum_add (hwm.1.mul_left _),hws.summable.tsum_mul_right,
      hws.tsum_eq,one_mul,hwm.1.tsum_mul_left]
    calc
      _≤R+H/d*(1/r):=by linarith [mul_le_mul_of_nonneg_left hwm.2 (div_nonneg hH hd.le)]
      _=_:=by ring_nf
  change |(∑' k,w k*F k)-H|≤R+H/(r*d)
  rw [←heq,←Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm hV.norm).trans (hV.norm.tsum_le_tsum hb hG)).trans hsum


/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_side_tilted_finite_error (hp:Summable p) (e:ℤ) (he:e=1∨e= -1)
    (r:ℝ) (hr:0<r) (m:ℤ)
    (hD:0<bernoulliTiltSeries2 p ((e:ℝ)*r))
    (hm:deriv (bernoulliActualCenteredCumulant μ X p) ((e:ℝ)*r)=(m:ℝ)-(∑' j,p j)) :
    |(1-Real.exp (-r))*Real.sqrt (bernoulliTiltSeries2 p ((e:ℝ)*r))*
      Real.exp (bernoulliSaddleRate μ X p ((e:ℝ)*r) m)*bernoulliSideTail μ X m e-
      (Real.sqrt (2*Real.pi))⁻¹|≤
      bernoulliGaussianLocalL1
        (spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one ((e:ℝ)*r)))
        spectralBernoulliCoordinate (fun j=>bernoulliTiltProb (p j) ((e:ℝ)*r))+
      (Real.sqrt (2*Real.pi))⁻¹/(r*Real.sqrt (bernoulliTiltSeries2 p ((e:ℝ)*r))) := by
  let s:ℝ:=(e:ℝ)*r
  let q:=fun j=>bernoulliTiltProb (p j) s
  let ν:=spectralBernoulliProduct (tiltedSpectrumParameter p h.p_nonneg h.p_le_one s)
  have hq:IndependentBernoulliSpectrum ν spectralBernoulliCoordinate q:=tilted_spectrum_family p h.p_nonneg h.p_le_one s
  have hqs:Summable q:=tilted_spectrum_summable p h.p_nonneg h.p_le_one hp s
  have hqmean:(∑' j,q j)=(m:ℝ):=by
    have ht:deriv (bernoulliActualCenteredCumulant μ X p) s=
      bernoulliTiltSeries1 p s-(∑' j,p j):=(bernoulli_centered_cumulant_hasDerivAt h hp s).deriv
    rw [hm] at ht
    change _=(∑' j,q j)-(∑' j,p j) at ht
    linarith
  rw [bernoulli_side_tilted_weight_identity h hp e he r m]
  exact bernoulli_geometric_weighted_gaussian_error hq hqs e he r hr m hD hqmean

end Actual2

section Family
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀c,Summable (p c))
include h hp

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_source_precise_side_tail (e:ℤ) (he:e=1∨e= -1) (B:ℝ)
    (r:ℝ→ℝ) (m:ℝ→ℤ)
    (hr:∀ c,0<r c) (hB:∀ c,r c≤B)
    (hm:∀ c,deriv (bernoulliActualCenteredCumulant (μ c) (X c) (p c)) ((e:ℝ)*r c)=
      (m c:ℝ)-(∑' j,p c j))
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hsep:Tendsto (fun c=>r c*Real.sqrt (bernoulliTiltSeries2 (p c) ((e:ℝ)*r c))) atTop atTop) :
    Tendsto (fun c=>(1-Real.exp (-r c))*
      Real.sqrt (2*Real.pi*bernoulliTiltSeries2 (p c) ((e:ℝ)*r c))*
      Real.exp (bernoulliSaddleRate (μ c) (X c) (p c) ((e:ℝ)*r c) (m c))*
      bernoulliSideTail (μ c) (X c) (m c) e) atTop (𝓝 1) := by
  let s:=fun c=>(e:ℝ)*r c
  let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let Dq:=fun c=>bernoulliTiltSeries2 (p c) (s c)
  let d:=fun c=>Real.sqrt (Dq c)
  let H:ℝ:=(Real.sqrt (2*Real.pi))⁻¹
  let K:ℝ:=Real.sqrt (2*Real.pi)
  let q:=fun c j=>bernoulliTiltProb (p c j) (s c)
  let ν:=fun c=>spectralBernoulliProduct (tiltedSpectrumParameter (p c) (h c).p_nonneg (h c).p_le_one (s c))
  let Xq:=fun _ : ℝ=>spectralBernoulliCoordinate
  let L:=fun c=>(1-Real.exp (-r c))*d c*
    Real.exp (bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c))*bernoulliSideTail (μ c) (X c) (m c) e
  let R:=fun c=>bernoulliGaussianLocalL1 (ν c) (Xq c) (q c)
  have hK:0<K:=by unfold K;positivity
  have hq:∀ c,IndependentBernoulliSpectrum (ν c) (Xq c) (q c):=fun c=>
    tilted_spectrum_family (p c) (h c).p_nonneg (h c).p_le_one (s c)
  have hqs:∀ c,Summable (q c):=fun c=>tilted_spectrum_summable (p c) (h c).p_nonneg (h c).p_le_one (hp c) (s c)
  haveI hν:∀ c,IsProbabilityMeasure (ν c):=fun c=>by unfold ν;infer_instance
  have hDq:Tendsto Dq atTop atTop:=by
    apply tendsto_atTop_mono (fun c=>?_) ((tendsto_const_mul_atTop_of_pos (Real.exp_pos (-B))).mpr hD)
    have hs:|s c|≤B:=by
      have heq:|(e:ℝ)|=1:=by rcases he with h1|h1 <;> rw [h1] <;> norm_num
      unfold s
      rw [abs_mul,heq,one_mul,abs_of_pos (hr c)]
      exact hB c
    have hDnon:0≤D c:=tsum_nonneg (bernoulli_spectral_variance_nonneg (h c))
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hDnon).trans
      (bernoulli_tilt_series_variance_bounds (p c) (hp c) (h c).p_nonneg (h c).p_le_one (s c)).1
  have hR:Tendsto R atTop (𝓝 0):=by
    have heq:(fun c=>∑' j,bernoulliSpectralVariance (q c) j)=Dq:=rfl
    have hh:=bernoulli_cutoff_l1_tendsto ν Xq q hq hqs (heq ▸ hDq)
    simpa [R,bernoulliGaussianLocalL1,div_eq_mul_inv] using hh.mul_const ((2*Real.pi)⁻¹)
  have hHsep:Tendsto (fun c=>H/(r c*d c)) atTop (𝓝 0):=hsep.const_div_atTop H
  have hbound:Tendsto (fun c=>R c+H/(r c*d c)) atTop (𝓝 0):=by simpa using hR.add hHsep
  have habs:Tendsto (fun c=>|L c-H|) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ hbound
    filter_upwards [hDq.eventually_ge_atTop 1] with c hc
    exact bernoulli_side_tilted_finite_error (h c) (hp c) e he (r c) (hr c) (m c)
      (by change 0<Dq c;linarith) (hm c)
  have hL:Tendsto L atTop (𝓝 H):=tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have hkl:Tendsto (fun c=>K*L c) atTop (𝓝 (K*H)):=hL.const_mul K
  have hKH:K*H=1:=mul_inv_cancel₀ (ne_of_gt hK)
  rw [hKH] at hkl
  apply hkl.congr
  intro c
  rw [Real.sqrt_mul (by positivity)]
  unfold K L d Dq s
  ring_nf


/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_source_theorem362_upper (B:ℝ) (s:ℝ→ℝ) (m:ℝ→ℤ)
    (hs:∀ c,0<s c) (hB:∀ c,s c≤B)
    (hm:∀ c,deriv (bernoulliActualCenteredCumulant (μ c) (X c) (p c)) (s c)=
      (m c:ℝ)-(∑' j,p c j))
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hsep:Tendsto (fun c=>s c*Real.sqrt (bernoulliTiltSeries2 (p c) (s c))) atTop atTop) :
    Tendsto (fun c=>(1-Real.exp (-s c))*
      Real.sqrt (2*Real.pi*bernoulliTiltSeries2 (p c) (s c))*
      Real.exp (bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c))*
      (μ c).real {ω|m c≤(bernoulliSpectralTotalNat (X c) ω:ℤ)}) atTop (𝓝 1) := by
  have hh:=bernoulli_source_precise_side_tail μ X p h hp 1 (Or.inl rfl) B s m hs hB
    (by simpa only [Int.cast_one,one_mul] using hm) hD
    (by simpa only [Int.cast_one,one_mul] using hsep)
  simpa only [Int.cast_one,one_mul,bernoulli_side_tail_upper] using hh

/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_source_theorem362_lower (B:ℝ) (s:ℝ→ℝ) (m:ℝ→ℤ)
    (hs:∀ c,s c<0) (hB:∀ c,-B≤s c)
    (hm:∀ c,deriv (bernoulliActualCenteredCumulant (μ c) (X c) (p c)) (s c)=
      (m c:ℝ)-(∑' j,p c j))
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hsep:Tendsto (fun c=>|s c| * Real.sqrt (bernoulliTiltSeries2 (p c) (s c))) atTop atTop) :
    Tendsto (fun c=>(1-Real.exp (s c))*
      Real.sqrt (2*Real.pi*bernoulliTiltSeries2 (p c) (s c))*
      Real.exp (bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c))*
      (μ c).real {ω|(bernoulliSpectralTotalNat (X c) ω:ℤ)≤m c}) atTop (𝓝 1) := by
  let r:=fun c=> -s c
  have hr(c:ℝ):0<r c:=neg_pos.mpr (hs c)
  have hrB(c:ℝ):r c≤B:=by unfold r;linarith [hB c]
  have hsabs(c:ℝ):|s c|= -s c:=abs_of_neg (hs c)
  have hsep':Tendsto (fun c=>r c*Real.sqrt (bernoulliTiltSeries2 (p c) (((-1:ℤ):ℝ)*r c))) atTop atTop:=by
    unfold r
    simpa only [hsabs,Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_neg] using hsep
  have hh:=bernoulli_source_precise_side_tail μ X p h hp (-1) (Or.inr rfl) B r m hr hrB
    (by unfold r;simpa only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_neg] using hm) hD hsep'
  unfold r at hh
  simpa only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_neg,bernoulli_side_tail_lower] using hh


/-- Math Workspace anchor: h-a5007db9df4d7b6a。真实可数 Bernoulli 双侧精确格点尾概率。 -/
theorem bernoulli_source_theorem362_ratio (e:ℤ) (he:e=1∨e= -1) (B:ℝ)
    (r:ℝ→ℝ) (m:ℝ→ℤ)
    (hr:∀ c,0<r c) (hB:∀ c,r c≤B)
    (hm:∀ c,deriv (bernoulliActualCenteredCumulant (μ c) (X c) (p c)) ((e:ℝ)*r c)=
      (m c:ℝ)-(∑' j,p c j))
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hsep:Tendsto (fun c=>r c*Real.sqrt (bernoulliTiltSeries2 (p c) ((e:ℝ)*r c))) atTop atTop) :
    Tendsto (fun c=>bernoulliSideTail (μ c) (X c) (m c) e /
      (Real.exp (-bernoulliSaddleRate (μ c) (X c) (p c) ((e:ℝ)*r c) (m c))/
        ((1-Real.exp (-r c))*Real.sqrt (2*Real.pi*bernoulliTiltSeries2 (p c) ((e:ℝ)*r c))))) atTop (𝓝 1) := by
  apply (bernoulli_source_precise_side_tail μ X p h hp e he B r m hr hB hm hD hsep).congr
  intro c
  rw [div_div_eq_mul_div]
  simp only [Real.exp_neg,div_inv_eq_mul]
  ring_nf

end Family
end MathLibrary.OpticalCoherence
