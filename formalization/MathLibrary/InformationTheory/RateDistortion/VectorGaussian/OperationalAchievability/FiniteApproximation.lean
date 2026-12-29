import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.OperationalAchievability.SquareQuantization
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.OperationalAchievability.QuantizedInformation

/-!
# Lifting finite lossy codes under quadratic mean distortion
-/

open scoped BigOperators ENNReal Topology
open Classical Filter MeasureTheory ProbabilityTheory Set
open MathLibrary.InformationTheory.BlockCoding
open MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

def meanSquareEnergy {n : ℕ} (μ : Measure Ω) (f : Fin n → Ω → E) : ℝ≥0∞ :=
  (∑ i, squareEnergy μ (f i)) / (n:ℝ≥0∞)

omit [SecondCountableTopology E] in
theorem meanSquareEnergy_eq_integral {n : ℕ} (hn : 0 < n) (μ : Measure Ω) {f : Fin n → Ω → E}
    (hf : ∀ i, Measurable (f i)) :
    meanSquareEnergy μ f = ∫⁻ w, ENNReal.ofReal ((∑ i, ‖f i w‖^2)/(n:ℝ)) ∂μ := by
  let g (i : Fin n) (w : Ω) := ENNReal.ofReal (‖f i w‖^2)
  have hg (i : Fin n) : Measurable (g i) :=
    ENNReal.measurable_ofReal.comp ((hf i).norm.pow_const _)
  have he (w : Ω) : ENNReal.ofReal ((∑ i, ‖f i w‖^2)/(n:ℝ)) = (∑ i, g i w)/(n:ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [he,div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_fun_sum _ fun i _ => hg i),
    lintegral_finset_sum _ (fun i _ => hg i)]
  rfl

theorem meanSquareEnergy_add_le {n : ℕ} (μ : Measure Ω)
    {f g : Fin n → Ω → E} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    {t : ℝ} (ht : 0 < t) :
    meanSquareEnergy μ (fun i => f i+g i) ≤
      ENNReal.ofReal (1+t) * meanSquareEnergy μ f + ENNReal.ofReal (1+t⁻¹) * meanSquareEnergy μ g := by
  unfold meanSquareEnergy
  simp_rw [div_eq_mul_inv]
  rw [← mul_assoc,← mul_assoc,← add_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  gcongr with i _
  exact squareEnergy_add_le μ (hf i) (hg i) ht

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem finite_lintegral_ofReal {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (p : PMF γ) (f : γ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂p.toMeasure) = ENNReal.ofReal (∑ x, (p x).toReal * f x) := by
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (.of_forall hf), PMF.integral_eq_sum]
  rfl

omit [SecondCountableTopology E] in
private theorem liftedCode_virtualEnergy {n M : ℕ} (hn : 0 < n) (P : Measure E)
    [IsProbabilityMeasure P] {q : E → α} (hq : Measurable q) (r : α → E)
    (p : PMF α) (hp : P.map q = p.toMeasure) (C : Code α α n M) :
    let B := Measure.pi (fun _ : Fin n => P)
    let Q := fun x : Fin n → E => fun i => q (x i)
    meanSquareEnergy B (fun i x => r (Q x i) - r (C.reconstruct (Q x) i)) =
      ENNReal.ofReal (C.expectedDistortion p (fun a b => ‖r a-r b‖^2)) := by
  dsimp only
  let Q : (Fin n → E) → (Fin n → α) := fun x i => q (x i)
  let F (w : Fin n → α) := wordDistortion (fun a b => ‖r a-r b‖^2) w (C.reconstruct w)
  let B : Measure (Fin n → E) := Measure.pi (fun _ => P)
  have hQ : Measurable Q := measurable_pi_lambda _ fun i => hq.comp (measurable_pi_apply i)
  have hB : B.map Q = (iidLaw p n).toMeasure := by
    rw [iidLaw_toMeasure]
    change (Measure.pi (fun _ : Fin n => P)).map Q = _
    rw [Measure.pi_map_pi (fun _ => hq.aemeasurable),hp]
  have hf (i : Fin n) : Measurable (fun w : Fin n → α => r (w i)-r (C.reconstruct w i)) :=
    measurable_of_countable _
  have hf' (i : Fin n) : Measurable (fun x : Fin n → E =>
      r (q (x i))-r (C.reconstruct (fun j => q (x j)) i)) := (hf i).comp hQ
  rw [meanSquareEnergy_eq_integral hn _ hf']
  change (∫⁻ w, ENNReal.ofReal (F (Q w)) ∂B) = _
  have hm : Measurable (fun w => ENNReal.ofReal (F w)) := measurable_of_countable _
  rw [← lintegral_map hm hQ,hB]
  exact finite_lintegral_ofReal _ F (fun _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

omit [SecondCountableTopology E] in
theorem iid_meanSquareEnergy {n : ℕ} (hn : 0 < n) (P : Measure E)
    [IsProbabilityMeasure P] {f : E → E} (hf : Measurable f) :
    meanSquareEnergy (Measure.pi (fun _ : Fin n => P)) (fun i x => f (x i)) = squareEnergy P f := by
  have he (i : Fin n) : squareEnergy (Measure.pi (fun _ : Fin n => P)) (fun x => f (x i)) =
      squareEnergy P f := by
    have hm := measurePreserving_eval (fun _ : Fin n => P) i
    change squareEnergy (Measure.pi (fun _ : Fin n => P)) (f ∘ Function.eval i) = _
    rw [← squareEnergy_map _ hm.measurable hf,hm.map_eq]
  unfold meanSquareEnergy
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]
  rw [mul_comm (n:ℝ≥0∞) (squareEnergy P f),mul_assoc,ENNReal.mul_inv_cancel
    (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n),mul_one]

private theorem liftedCode_distortion_le {n M : ℕ} (hn : 0 < n) (P : Measure E)
    [IsProbabilityMeasure P] {q : E → α} (hq : Measurable q) (r : α → E)
    (p : PMF α) (hp : P.map q = p.toMeasure) (C : Code α α n M) {t : ℝ} (ht : 0 < t) :
    meanSquareEnergy (Measure.pi (fun _ : Fin n => P))
      (fun i x => x i-r (C.reconstruct (fun j => q (x j)) i)) ≤
      ENNReal.ofReal (1+t⁻¹)*squareEnergy P (fun x => x-r (q x)) +
        ENNReal.ofReal (1+t)*ENNReal.ofReal (C.expectedDistortion p (fun a b => ‖r a-r b‖^2)) := by
  let B : Measure (Fin n → E) := Measure.pi (fun _ => P)
  let f (i : Fin n) (x : Fin n → E) := r (q (x i))-r (C.reconstruct (fun j => q (x j)) i)
  let g (i : Fin n) (x : Fin n → E) := x i-r (q (x i))
  have hQ : Measurable (fun x : Fin n → E => fun i => q (x i)) :=
    measurable_pi_lambda _ fun i => hq.comp (measurable_pi_apply i)
  have hf (i : Fin n) : Measurable (f i) :=
    (measurable_of_countable (fun w : Fin n → α => r (w i)-r (C.reconstruct w i))).comp hQ
  have hx : Measurable (fun x : E => x-r (q x)) :=
    measurable_id.sub ((measurable_of_countable r).comp hq)
  have hg (i : Fin n) : Measurable (g i) := hx.comp (measurable_pi_apply i)
  have he : (fun i (x : Fin n → E) => x i-r (C.reconstruct (fun j => q (x j)) i)) = fun i => f i+g i := by
    funext i x
    change _ = (r (q (x i))-r (C.reconstruct (fun j => q (x j)) i))+(x i-r (q (x i)))
    abel
  change meanSquareEnergy B _ ≤ _
  rw [he,add_comm]
  exact (meanSquareEnergy_add_le B hf hg ht).trans_eq (by
    rw [liftedCode_virtualEnergy hn P hq r p hp C,iid_meanSquareEnergy hn P hx])

/-- Finite-alphabet coding applies after quadratic-mean quantization of both marginals.
The distortion bound controls the error made when the original input is passed to the
quantized encoder. The output is an actual vector over the original metric space. -/
theorem continuous_square_achievability_of_joint [StandardBorelSpace E]
    (μ : Measure (E × E)) [IsProbabilityMeasure μ] (hX : squareEnergy μ.fst (@id E) ≠ ⊤)
    (hY : squareEnergy μ.snd (@id E) ≠ ⊤) (hI : jointInformation μ ≠ ⊤)
    (D ρ : ℝ) (hD : squareEnergy μ (fun w => w.1-w.2) < ENNReal.ofReal D)
    (hρ : (jointInformation μ).toReal < ρ) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
      ∃ (M : ℕ) (encode : (Fin n → E) → Fin M) (decode : Fin M → Fin n → E),
        0 < M ∧ Measurable encode ∧ Measurable decode ∧ Real.log M/n ≤ ρ ∧
        meanSquareEnergy (Measure.pi (fun _ : Fin n => μ.fst))
          (fun i x => x i-decode (encode x) i) ≤ ENNReal.ofReal D := by
  let d := (squareEnergy μ (fun w => w.1-w.2)).toReal
  let I := (jointInformation μ).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hDf : squareEnergy μ (fun w => w.1-w.2) ≠ ⊤ := ne_top_of_lt hD
  have hDp : 0 < D := ENNReal.ofReal_pos.mp ((zero_le _).trans_lt hD)
  have hd : d < D := by
    have h := (ENNReal.toReal_lt_toReal hDf ENNReal.ofReal_ne_top).mpr hD
    rwa [ENNReal.toReal_ofReal hDp.le] at h
  have hPoly : ContinuousAt (fun t : ℝ => (1+t)^2*d) 0 := by fun_prop
  have htNear : ∀ᶠ t : ℝ in 𝓝 0, (1+t)^2*d < D :=
    hPoly.eventually_lt continuousAt_const (by simpa using hd)
  have hdir : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0:ℝ) := eventually_mem_nhdsWithin
  obtain ⟨t,ht0,htD⟩ := (hdir.and (htNear.filter_mono nhdsWithin_le_nhds)).exists
  have ht : 0 < t := ht0
  let A := 1+t
  let B := 1+t⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let k := A*(4*B+1)+B
  have hk : 0 < k := by dsimp [k]; positivity
  let ε := min ((D-A^2*d)/(2*k)) ((ρ-I)/(2*Real.log 2))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < ε := lt_min
    (div_pos (sub_pos.mpr htD) (by positivity)) (div_pos (sub_pos.mpr hρ) (by positivity))
  have hkε : k*ε ≤ (D-A^2*d)/2 := by
    have he := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hk)).mp
      (min_le_left ((D-A^2*d)/(2*k)) ((ρ-I)/(2*Real.log 2)))
    change ε*(2*k) ≤ D-A^2*d at he
    linarith only [he]
  have hrε : I + ε*Real.log 2 ≤ ρ := by
    have he := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hlog)).mp
      (min_le_right ((D-A^2*d)/(2*k)) ((ρ-I)/(2*Real.log 2)))
    change ε*(2*Real.log 2) ≤ ρ-I at he
    linarith only [he,hε.le,hlog.le,mul_nonneg hε.le hlog.le]
  have hTarget : A*(A*d+4*B*ε+ε)+B*ε < D := by
    calc
      _ = A^2*d+k*ε := by dsimp [k]; ring
      _ ≤ A^2*d+(D-A^2*d)/2 := add_le_add_right hkε _
      _ < D := by linarith only [htD]
  have hCombined : MemLp (@id E) 2 (μ.fst+μ.snd) := by
    apply (memLp_two_iff_energy_ne_top _ measurable_id).2
    rw [squareEnergy,lintegral_add_measure]
    exact ENNReal.add_ne_top.mpr ⟨hX,hY⟩
  obtain ⟨s,hs⟩ := exists_simpleFunc_squareEnergy_lt (μ.fst+μ.snd) measurable_id
    hCombined (ENNReal.ofReal_pos.mpr hε)
  let q (x : E) : ↥s.range := ⟨s x,s.mem_range_self x⟩
  let r (a : ↥s.range) : E := a
  letI : Nonempty ↥s.range := ⟨q 0⟩
  have hq : Measurable q := s.measurable.subtype_mk
  let f (w : E × E) := w.1-w.2
  let eX (x : E) := s x-x
  let gX : E × E → E := eX ∘ Prod.fst
  let gY : E × E → E := (-eX) ∘ Prod.snd
  have heX : Measurable eX := s.measurable.sub measurable_id
  have hf : Measurable f := measurable_fst.sub measurable_snd
  have hgX : Measurable gX := heX.comp measurable_fst
  have hgY : Measurable gY := heX.neg.comp measurable_snd
  have hXS : squareEnergy μ.fst eX ≤ ENNReal.ofReal ε :=
    (le_add_of_nonneg_right (zero_le (squareEnergy μ.snd eX))).trans
      (by simpa [eX,squareEnergy,lintegral_add_measure] using hs.le)
  have hYS : squareEnergy μ.snd eX ≤ ENNReal.ofReal ε :=
    (le_add_of_nonneg_left (zero_le (squareEnergy μ.fst eX))).trans
      (by simpa [eX,squareEnergy,lintegral_add_measure] using hs.le)
  have hXg : squareEnergy μ gX ≤ ENNReal.ofReal ε := by
    rw [← squareEnergy_map μ measurable_fst heX]
    exact hXS
  have hYg : squareEnergy μ gY ≤ ENNReal.ofReal ε := by
    have hm : Measurable (-eX) := heX.neg
    change squareEnergy μ ((-eX) ∘ Prod.snd) ≤ _
    rw [← squareEnergy_map μ measurable_snd hm,squareEnergy_neg]
    exact hYS
  have hxLoss : squareEnergy μ.fst (fun x => x-r (q x)) ≤ ENNReal.ofReal ε := by
    have he : (fun x => x-r (q x)) = -eX := funext fun x => (neg_sub (s x) x).symm
    rw [he,squareEnergy_neg]
    exact hXS
  have hsDiff : (fun w : E × E => s w.1-s w.2) = f+(gX+gY) := by
    funext w
    dsimp [f,gX,gY,eX]
    abel
  have hErr : squareEnergy μ (gX+gY) ≤ ENNReal.ofReal (4*ε) := by
    calc
      _ ≤ ENNReal.ofReal (1+(1:ℝ))*squareEnergy μ gX +
          ENNReal.ofReal (1+(1:ℝ)⁻¹)*squareEnergy μ gY :=
        squareEnergy_add_le μ hgX hgY (by norm_num)
      _ ≤ ENNReal.ofReal 2*ENNReal.ofReal ε + ENNReal.ofReal 2*ENNReal.ofReal ε := by
        norm_num only [inv_one,one_add_one_eq_two]
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
  have hVirtual : squareEnergy μ (fun w => s w.1-s w.2) ≤ ENNReal.ofReal (A*d+4*B*ε) := by
    rw [hsDiff]
    calc
      _ ≤ ENNReal.ofReal A*squareEnergy μ f+ENNReal.ofReal B*squareEnergy μ (gX+gY) :=
        squareEnergy_add_le μ hf (hgX.add hgY) ht
      _ ≤ ENNReal.ofReal A*ENNReal.ofReal d+ENNReal.ofReal B*ENNReal.ofReal (4*ε) := by
        rw [ENNReal.ofReal_toReal hDf]
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_mul hB.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
  let L := μ.map (Prod.map q q)
  letI : IsProbabilityMeasure L := μ.isProbabilityMeasure_map (hq.prodMap hq).aemeasurable
  let J := L.toPMF
  let p := J.map Prod.fst
  let W := RateDistortion.rowsOfJoint J
  let loss : ↥s.range → ↥s.range → ℝ := fun a b => ‖r a-r b‖^2
  have hJ : J.toMeasure = L := L.toPMF_toMeasure
  have hp : μ.fst.map q = p.toMeasure := by
    change (μ.map Prod.fst).map q = (J.map Prod.fst).toMeasure
    rw [← PMF.toMeasure_map _ J measurable_fst,hJ,Measure.map_map hq measurable_fst]
    change _ = (μ.map (Prod.map q q)).map Prod.fst
    rw [Measure.map_map measurable_fst (hq.prodMap hq)]
    rfl
  have hJch : channelJoint p W = J := RateDistortion.channelJoint_rowsOfJoint J
  have hMId : mutualInformation J * Real.log 2 ≤ I := quantizedPMF_information_le μ hI hq hq
  have hLett : ENNReal.ofReal (RateDistortion.channelDistortion p loss W) ≤
      ENNReal.ofReal (A*d+4*B*ε) := by
    rw [RateDistortion.channelDistortion,hJch,RateDistortion.jointDistortion,
      ← Fintype.sum_prod_type (fun w : ↥s.range × ↥s.range => (J w).toReal * loss w.1 w.2),
      ← finite_lintegral_ofReal J (fun w => loss w.1 w.2) (fun _ => sq_nonneg _),hJ]
    change (∫⁻ w : ↥s.range × ↥s.range, ENNReal.ofReal (loss w.1 w.2) ∂L) ≤ _
    have hmeas : Measurable (fun w : ↥s.range × ↥s.range => ENNReal.ofReal (loss w.1 w.2)) :=
      measurable_of_countable _
    rw [show L = μ.map (Prod.map q q) from rfl,lintegral_map hmeas (hq.prodMap hq)]
    exact hVirtual
  have hb : 0 ≤ A*d+4*B*ε := by positivity
  have hLettR : RateDistortion.channelDistortion p loss W ≤ A*d+4*B*ε :=
    (ENNReal.ofReal_le_ofReal_iff hb).mp hLett
  obtain ⟨N,hN⟩ := lossy_block_achievability p loss W (fun _ _ => sq_nonneg _) ε hε
  refine ⟨N,fun n hnN => ?_⟩
  obtain ⟨hn,M,C,hM,hRate,hLoss⟩ := hN n hnN
  let encode (x : Fin n → E) := C.encode (fun i => q (x i))
  let decode (j : Fin M) (i : Fin n) := r (C.decode j i)
  have hEncode : Measurable encode := (measurable_of_countable C.encode).comp
    (measurable_pi_lambda _ fun i => hq.comp (measurable_pi_apply i))
  refine ⟨hn,M,encode,decode,hM,hEncode,measurable_of_countable decode,?_,?_⟩
  · have hi := mul_le_mul_of_nonneg_right hRate hlog.le
    rw [hJch,indexRate,Real.logb] at hi
    have he : Real.log (M:ℝ) / Real.log 2 / (n:ℝ) * Real.log 2 = Real.log M/n := by
      field_simp [hlog.ne',Nat.cast_ne_zero.mpr hn.ne']
    rw [he,add_mul] at hi
    linarith only [hi,hMId,hrε]
  · have hc : C.expectedDistortion p loss ≤ A*d+4*B*ε+ε :=
      hLoss.trans (add_le_add_left hLettR _)
    calc
      _ ≤ ENNReal.ofReal B*squareEnergy μ.fst (fun x => x-r (q x)) +
          ENNReal.ofReal A*ENNReal.ofReal (C.expectedDistortion p loss) :=
        liftedCode_distortion_le hn μ.fst hq r p hp C ht
      _ ≤ ENNReal.ofReal B*ENNReal.ofReal ε +
          ENNReal.ofReal A*ENNReal.ofReal (A*d+4*B*ε+ε) := by
        gcongr
      _ = ENNReal.ofReal (A*(A*d+4*B*ε+ε)+B*ε) := by
        rw [← ENNReal.ofReal_mul hB.le,← ENNReal.ofReal_mul hA.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),add_comm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hTarget.le

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
