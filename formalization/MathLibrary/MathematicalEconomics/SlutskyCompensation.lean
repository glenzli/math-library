import MathLibrary.MathematicalEconomics.ShephardEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Set Filter Topology BigOperators Asymptotics
namespace MathLibrary.MathematicalEconomics

noncomputable def marshall_choice {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ) : Goods n := by
  classical
  exact if h : (Marshall U p m).Nonempty then Classical.choose h else 0

theorem marshall_choice_mem {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hU : ContinuousOn U (Ici 0)) :
    marshall_choice U p m∈Marshall U p m := by
  classical
  unfold marshall_choice
  rw [dif_pos (Marshall_exists U p m hp hm hU).1]
  exact Classical.choose_spec (Marshall_exists U p m hp hm hU).1

theorem positive_price_near {n : ℕ} (p : Goods n) (hp : positive_prices p) :
    ∀ᶠ q : Goods n in 𝓝 p, positive_prices q :=
  eventually_all.mpr fun i=>((continuous_apply i).continuousAt.tendsto).eventually_const_lt (hp i)

theorem spend_symm {n : ℕ} (p x : Goods n) : finite_spend p x=finite_spend x p := by
  simp [finite_spend,mul_comm]

theorem differentiable_expenditure_gradient {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty)
    (hd : DifferentiableAt ℝ (fun q=>expenditure_value U q u) p)
    (x : Goods n) (hx : x∈Hicks U p u) :
    HasFDerivAt (fun q=>expenditure_value U q u) (spend_linear x) p := by
  let E := fun q=>expenditure_value U q u
  have H : IsLocalMax (fun q=>E q-spend_linear x q) p := by
    have hh : E p-spend_linear x p=0 := by rw [spend_linear_apply,hx.2]; exact sub_self _
    filter_upwards [positive_price_near p hp] with q hq
    change E q-spend_linear x q≤E p-spend_linear x p
    rw [hh,spend_linear_apply]
    exact sub_nonpos.mpr ((Hicks_exists U q u hq hU hu).2.2 ⟨x,hx.1,rfl⟩)
  have hD := hd.hasFDerivAt.sub (spend_linear x).hasFDerivAt
  have hEq := sub_eq_zero.mp (H.hasFDerivAt_eq_zero hD)
  rw [←hEq]
  exact hd.hasFDerivAt

noncomputable def spend_operator {n : ℕ} : Goods n →L[ℝ] (Goods n →L[ℝ] ℝ) :=
  ∑ i : Fin (n+1), (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

@[simp] theorem spend_operator_apply {n : ℕ} (x : Goods n) :
    spend_operator x=spend_linear x := by
  simp [spend_operator,spend_linear,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]

theorem spend_linear_norm_bound {n : ℕ} (x : Goods n) :
    ‖spend_linear x‖≤(n+1:ℝ)*‖x‖ := by
  apply (spend_linear x).opNorm_le_bound (by positivity)
  intro v
  rw [spend_linear_apply]
  exact (finite_spend_norm_bound v x).trans_eq (by ring)

theorem hicks_scale_choice {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u a : ℝ)
    (hp : positive_prices p) (ha : 0<a) (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty) :
    hicks_choice U (a • p) u=hicks_choice U p u := by
  unfold hicks_choice
  rw [(expenditure_scale U p u a hp ha hU hu).2]

theorem hicks_marshall_choice {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (u : ℝ)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (h₀ : U 0≤u) (hu : (finite_target U u).Nonempty) :
    hicks_choice U p u=marshall_choice U p (expenditure_value U p u) := by
  unfold hicks_choice marshall_choice
  rw [Hicks_eq_Marshall U p u hp hU hmono h₀ hu]

noncomputable def slutsky_matrix {n : ℕ} (D : Goods n →L[ℝ] Goods n) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j=>D (Pi.single j 1) i

theorem basis_spend {n : ℕ} (x : Goods n) (i : Fin (n+1)) :
    finite_spend (Pi.single i 1) x=x i := by
  unfold finite_spend
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem basis_expansion {n : ℕ} (v : Goods n) :
    v=∑ i, v i • (Pi.single i (1:ℝ):Goods n) := by
  ext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem slutsky_matrix_mulVec {n : ℕ} (D : Goods n →L[ℝ] Goods n) (v : Goods n) :
    (slutsky_matrix D).mulVec v=D v := by
  ext i
  conv_rhs=>rw [basis_expansion v]
  rw [map_sum,Finset.sum_apply]
  simp only [Matrix.mulVec,dotProduct,slutsky_matrix,ContinuousLinearMap.map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem hicks_derivative_nonpositive {n : ℕ} (U : Goods n→ℝ) (u : ℝ) (p : Goods n)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty)
    (D : Goods n →L[ℝ] Goods n)
    (hd : HasFDerivAt (fun q=>hicks_choice U q u) D p) :
    ∀ v : Goods n, finite_spend v (D v)≤0 := by
  intro v
  let q : ℝ→Goods n := fun t=>p+t • v
  let g : ℝ→ℝ := fun t=>spend_linear v (hicks_choice U (q t) u-hicks_choice U p u)
  have hq : HasDerivAt q v 0 := by
    simpa [q] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hg' : HasDerivAt (fun t=>hicks_choice U (q t) u) (D v) 0 := by
    have hh : HasFDerivAt (fun q=>hicks_choice U q u) D (q 0) := by simpa [q] using hd
    have h := hh.comp (0:ℝ) hq.hasFDerivAt
    simpa [q,Function.comp_def] using h.hasDerivAt
  have hg : HasDerivAt g (finite_spend v (D v)) 0 := by
    have H := (spend_linear v).hasFDerivAt.comp (0:ℝ) (hg'.sub_const (hicks_choice U p u)).hasFDerivAt
    have hh := H.hasDerivAt
    simpa [g,Function.comp_def,spend_symm] using hh
  have hp' : ∀ᶠ t : ℝ in 𝓝 0, positive_prices (q t) :=
    hq.continuousAt.tendsto.eventually (by simpa [q] using positive_price_near p hp)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have hsl : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), slope g 0 t≤0 := by
    filter_upwards [hp'.filter_mono nhdsWithin_le_nhds,hpos] with t hqt ht
    have H := (Hicks_price_bounds U u p (q t) (hicks_choice U p u) (hicks_choice U (q t) u)
      hp hqt hU hu (hicks_choice_mem U p u hp hU hu) (hicks_choice_mem U (q t) u hqt hU hu)).2.2
    have H' : q t-p=t • v := by simp [q]
    rw [H',finite_spend_pscale,spend_symm v] at H
    have hneg : g t≤0 := by
      dsimp [g]
      rw [spend_linear_apply]
      exact nonpos_of_mul_nonpos_right H ht
    have hg0 : g 0=0 := by simp [g,q,finite_spend]
    rw [slope_def_field,hg0,sub_zero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hneg ht.le
  letI : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have htend := hg.tendsto_slope.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ ({0}:Set ℝ)ᶜ from fun t ht=>ne_of_gt ht))
  exact le_of_tendsto htend hsl

theorem hicks_derivative_radial_zero {n : ℕ} (U : Goods n→ℝ) (u : ℝ) (p : Goods n)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty)
    (D : Goods n →L[ℝ] Goods n)
    (hd : HasFDerivAt (fun q=>hicks_choice U q u) D p) : D p=0 := by
  have hs : HasDerivAt (fun a : ℝ=>a • p) p 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const p
  have hd' : HasFDerivAt (fun q=>hicks_choice U q u) D ((1:ℝ) • p) := by simpa using hd
  have H := (hd'.comp (1:ℝ) hs.hasFDerivAt).hasDerivAt
  have hh : HasDerivAt (fun a : ℝ=>hicks_choice U (a • p) u) (D p) 1 := by
    simpa [Function.comp_def] using H
  have ha : ∀ᶠ a : ℝ in 𝓝 1, 0<a := Ioi_mem_nhds (by norm_num)
  have hz : HasDerivAt (fun a : ℝ=>hicks_choice U (a • p) u) 0 1 :=
    (hasDerivAt_const (1:ℝ) (hicks_choice U p u)).congr_of_eventuallyEq
      (ha.mono fun a ha=>hicks_scale_choice U p u a hp ha hU hu)
  exact hh.unique hz

theorem hicks_derivative_symmetric {n : ℕ} (U : Goods n→ℝ) (u : ℝ) (p : Goods n)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty)
    (hE : ContDiffAt ℝ 2 (fun q=>expenditure_value U q u) p)
    (D : Goods n →L[ℝ] Goods n)
    (hd : HasFDerivAt (fun q=>hicks_choice U q u) D p) :
    ∀ v w : Goods n, finite_spend w (D v)=finite_spend v (D w) := by
  let E := fun q=>expenditure_value U q u
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ E q :=
    (hE.eventually (by norm_num)).mono fun q hq=>hq.differentiableAt (by norm_num)
  have hEq : (fun q=>fderiv ℝ E q)=ᶠ[𝓝 p] (fun q=>spend_operator (hicks_choice U q u)) := by
    filter_upwards [positive_price_near p hp,hdiff] with q hq hq'
    rw [spend_operator_apply]
    exact (differentiable_expenditure_gradient U q u hq hU hu hq' _ (hicks_choice_mem U q u hq hU hu)).fderiv
  have hder := (spend_operator.hasFDerivAt.comp p hd).congr_of_eventuallyEq hEq
  have hsym := hE.isSymmSndFDerivAt (by norm_num [minSmoothness])
  intro v w
  have hh := hsym.eq v w
  rw [hder.fderiv] at hh
  simpa [ContinuousLinearMap.comp_apply] using hh

/-- Math Workspace anchor: h-30dad860e44be4a5 Slutsky 分解. -/
theorem actual_slutsky {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0<m) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (hM : ContDiffAt ℝ 1 (fun z : Goods n × ℝ=>marshall_choice U z.1 z.2) (p,m))
    (hE : ContDiffAt ℝ 2 (fun q=>expenditure_value U q (indirect_value U p m)) p)
    (hunique : ∀ᶠ q in 𝓝 p, ∃ x, Hicks U q (indirect_value U p m)={x}) :
    let u := indirect_value U p m
    let x := marshall_choice U p m
    let J := fderiv ℝ (fun z : Goods n × ℝ=>marshall_choice U z.1 z.2) (p,m)
    let D := fderiv ℝ (fun q=>hicks_choice U q u) p
    let S := slutsky_matrix D
    Hicks U p u={x} ∧ HasFDerivAt (fun q=>hicks_choice U q u) D p ∧
    (∀ v, D v=J (v,finite_spend v x)) ∧
    (∀ i j, S i j=(J (Pi.single j 1,0)) i+x j*(J (0,1)) i) ∧
    S.IsSymm ∧ (∀ v, finite_spend v (S.mulVec v)≤0) ∧ S.mulVec p=0 ∧
    (∀ v w, finite_spend w (D v)=finite_spend v (D w)) ∧
    (∀ v w, (fderiv ℝ (fderiv ℝ (fun q=>expenditure_value U q u)) p v) w=finite_spend w (D v)) := by
  dsimp only
  let u := indirect_value U p m
  let x := marshall_choice U p m
  let E := fun q=>expenditure_value U q u
  let J := fderiv ℝ (fun z : Goods n × ℝ=>marshall_choice U z.1 z.2) (p,m)
  have ⟨hbase,hreach⟩ := Marshall_reaches_goal U p m hp hm.le hU
  have hInv : E p=m := (consumer_dual_inverse U p m (U 0) hp hm.le hU hmono le_rfl ⟨0,le_rfl,le_rfl⟩).1
  have hhx : x∈Hicks U p u := by
    rw [←Marshall_eq_Hicks U p m hp hm.le hU hmono]
    exact marshall_choice_mem U p m hp hm.le hU
  have hE' := differentiable_expenditure_gradient U p u hp hU hreach (hE.differentiableAt (by norm_num)) x hhx
  let D' := J.comp ((ContinuousLinearMap.id ℝ (Goods n)).prod (spend_linear x))
  have hd₁ : HasFDerivAt (fun q=>marshall_choice U q (E q)) D' p := by
    have H := hM.differentiableAt (by norm_num)
    have h := (hasFDerivAt_id p).prodMk hE'
    have hJ : HasFDerivAt (fun z : Goods n × ℝ=>marshall_choice U z.1 z.2) J (p,E p) := by rw [hInv]; exact H.hasFDerivAt
    exact hJ.comp p h
  have hd₂ : HasFDerivAt (fun q=>hicks_choice U q u) D' p :=
    hd₁.congr_of_eventuallyEq ((positive_price_near p hp).mono fun q hq=>hicks_marshall_choice U q u hq hU hmono hbase hreach)
  have hd := hd₂.fderiv
  rw [show (fderiv ℝ (fun q=>hicks_choice U q (indirect_value U p m)) p)=D' from hd]
  have hdSym := hicks_derivative_symmetric U u p hp hU hreach hE D' hd₂
  obtain ⟨y,hy⟩ := hunique.self_of_nhds
  have hxy : x=y := by rw [hy,mem_singleton_iff] at hhx; exact hhx
  refine ⟨by simpa only [←hxy] using hy,hd₂,?_,?_,?_,?_,?_,hdSym,?_⟩
  · intro v
    simp [D',J,x,spend_linear_apply]
  · intro i j
    unfold slutsky_matrix
    change D' (Pi.single j 1) i=_
    simp only [D',ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,spend_linear_apply,basis_spend]
    have heq : (Pi.single j (1:ℝ),x j)=(Pi.single j 1,0)+x j • ((0:Goods n),(1:ℝ)) := by simp
    rw [heq, J.map_add,J.map_smul]
    simp [J,x]
  · apply Matrix.IsSymm.ext
    intro i j
    have H := hdSym (Pi.single i 1) (Pi.single j 1)
    simpa [slutsky_matrix,basis_spend] using H
  · intro v
    rw [slutsky_matrix_mulVec]
    exact hicks_derivative_nonpositive U u p hp hU hreach D' hd₂ v
  · rw [slutsky_matrix_mulVec]
    exact hicks_derivative_radial_zero U u p hp hU hreach D' hd₂
  · intro v w
    have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ E q :=
      (hE.eventually (by norm_num)).mono fun q hq=>hq.differentiableAt (by norm_num)
    have hEq : (fun q=>fderiv ℝ E q)=ᶠ[𝓝 p] (fun q=>spend_operator (hicks_choice U q u)) := by
      filter_upwards [positive_price_near p hp,hdiff] with q hq hq'
      rw [spend_operator_apply]
      exact (differentiable_expenditure_gradient U q u hq hU hreach hq' _ (hicks_choice_mem U q u hq hU hreach)).fderiv
    have H := (spend_operator.hasFDerivAt.comp p hd₂).congr_of_eventuallyEq hEq
    change fderiv ℝ (fderiv ℝ E) p v w=_
    rw [H.fderiv]
    simp


theorem quadratic_spend_derivative {n : ℕ} (D : Goods n →L[ℝ] Goods n)
    (hs : ∀ v w, finite_spend w (D v)=finite_spend v (D w))
    (p q : Goods n) :
    HasFDerivAt (fun r=>1/2*finite_spend (r-p) (D (r-p))) (spend_linear (D (q-p))) q := by
  let f : Goods n→Goods n := fun r=>r-p
  have hf : HasFDerivAt f (ContinuousLinearMap.id ℝ (Goods n)) q := (hasFDerivAt_id q).sub_const p
  have hD := D.hasFDerivAt.comp q hf
  have hB := spend_operator.hasFDerivAt.comp q hD
  have H := (hB.clm_apply hf).const_mul (1/2:ℝ)
  have Heq : (fun r=>1/2*((spend_operator ∘ (D ∘ f)) r) (f r)) =
      (fun r=>1/2*finite_spend (r-p) (D (r-p))) := by
    funext r
    simp [f]
  rw [Heq] at H
  convert H using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,Function.comp_apply,spend_operator_apply,spend_linear_apply,smul_eq_mul,f]
  rw [hs v (q-p)]
  ring

theorem actual_expenditure_second_order {n : ℕ} (U : Goods n→ℝ) (u : ℝ) (p : Goods n)
    (hp : positive_prices p) (hU : ContinuousOn U (Ici 0)) (hu : (finite_target U u).Nonempty)
    (hE : ContDiffAt ℝ 2 (fun q=>expenditure_value U q u) p)
    (D : Goods n→L[ℝ] Goods n)
    (hd : HasFDerivAt (fun q=>hicks_choice U q u) D p) :
    (fun q=>expenditure_value U q u-expenditure_value U p u-
      finite_spend (q-p) (hicks_choice U p u)-1/2*finite_spend (q-p) (D (q-p))) =o[𝓝 p]
      (fun q=>‖q-p‖^2) := by
  let E := fun q=>expenditure_value U q u
  let h := fun q=>hicks_choice U q u
  let R := fun q=>E q-E p-finite_spend (q-p) (h p)-1/2*finite_spend (q-p) (D (q-p))
  let r := fun q=>h q-h p-D (q-p)
  have hs := hicks_derivative_symmetric U u p hp hU hu hE D hd
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ E q :=
    (hE.eventually (by norm_num)).mono fun q hq=>hq.differentiableAt (by norm_num)
  have hR : ∀ᶠ q in 𝓝 p, HasFDerivAt R (spend_linear (r q)) q := by
    filter_upwards [positive_price_near p hp,hdiff] with q hq hq'
    have he := differentiable_expenditure_gradient U q u hq hU hu hq' (h q) (hicks_choice_mem U q u hq hU hu)
    have hl := (spend_linear (h p)).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const p)
    have H := ((he.sub_const (E p)).sub hl).sub (quadratic_spend_derivative D hs p q)
    have heq : (spend_linear (h q)- (spend_linear (h p)).comp (ContinuousLinearMap.id ℝ (Goods n)) -
        spend_linear (D (q-p)))=spend_linear (r q) := by
      ext v
      simp [spend_linear_apply,r,finite_spend_xsub]
    rw [heq] at H
    simpa [R,Function.comp_def] using H
  have hR0 : R p=0 := by simp [R,finite_spend]
  change R =o[𝓝 p] (fun q=>‖q-p‖^2)
  apply isLittleO_iff.mpr
  intro ε hε
  have hε' : 0<ε/(n+1:ℝ) := div_pos hε (by positivity)
  have hbound : ∀ᶠ q in 𝓝 p, ‖r q‖≤(ε/(n+1:ℝ))*‖q-p‖ :=
    hd.isLittleO.bound hε'
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hR.and hbound)
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
  let K := Metric.closedBall p (‖q-p‖)
  have hq' : ‖q-p‖<δ := by simpa [Metric.mem_ball,dist_eq_norm] using hq
  have hK : ∀ z∈K, z∈Metric.ball p δ := by
    intro z hz
    have hz' : ‖z-p‖≤‖q-p‖ := by simpa [K,Metric.mem_closedBall,dist_eq_norm] using hz
    exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz'.trans_lt hq')
  have hder : ∀ z∈K, HasFDerivWithinAt R (spend_linear (r z)) K z :=
    fun z hz=>(hball z (hK z hz)).1.hasFDerivWithinAt
  have hb : ∀ z∈K, ‖spend_linear (r z)‖≤ε*‖q-p‖ := by
    intro z hz
    have hz' : ‖z-p‖≤‖q-p‖ := by simpa [K,Metric.mem_closedBall,dist_eq_norm] using hz
    calc
      _ ≤ (n+1:ℝ)*‖r z‖ := spend_linear_norm_bound (r z)
      _ ≤ (n+1:ℝ)*((ε/(n+1:ℝ))*‖z-p‖) := mul_le_mul_of_nonneg_left (hball z (hK z hz)).2 (by positivity)
      _ = ε*‖z-p‖ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hz' hε.le
  have hpK : p∈K := by simp [K,Metric.mem_closedBall]
  have hqK : q∈K := by simp [K,Metric.mem_closedBall,dist_eq_norm]
  have H := (convex_closedBall p ‖q-p‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hb hpK hqK
  rw [hR0,sub_zero] at H
  simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖q-p‖),pow_two,mul_assoc] using H

theorem finite_compensation_bound {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0≤m) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y) :
    ∀ x∈Marshall U p m, ∀ q : Goods n, positive_prices q →
      expenditure_value U q (indirect_value U p m)≤finite_spend q x ∧
      (expenditure_value U q (indirect_value U p m)=finite_spend q x ↔
        x∈Hicks U q (indirect_value U p m)) := by
  intro x hx q hq
  have hxH : x∈Hicks U p (indirect_value U p m) := by
    rw [←Marshall_eq_Hicks U p m hp hm hU hmono]
    exact hx
  have hu : (finite_target U (indirect_value U p m)).Nonempty := ⟨x,hxH.1⟩
  have hL := (Hicks_exists U q (indirect_value U p m) hq hU hu).2.2 ⟨x,hxH.1,rfl⟩
  exact ⟨hL,fun h=>⟨hxH.1,h.symm⟩,fun h=>h.2.symm⟩

/-- Math Workspace anchor: h-cacb5c43666821ef 有限补偿的差. -/
theorem finite_compensation_difference {n : ℕ} (U : Goods n→ℝ) (p : Goods n) (m : ℝ)
    (hp : positive_prices p) (hm : 0<m) (hU : ContinuousOn U (Ici 0))
    (hmono : ∀ x y : Goods n, 0≤x → x≤y → x≠y → U x<U y)
    (hM : ContDiffAt ℝ 1 (fun z : Goods n × ℝ=>marshall_choice U z.1 z.2) (p,m))
    (hE : ContDiffAt ℝ 2 (fun q=>expenditure_value U q (indirect_value U p m)) p)
    (hunique : ∀ᶠ q in 𝓝 p, ∃ x, Hicks U q (indirect_value U p m)={x}) :
    let u := indirect_value U p m
    let x := marshall_choice U p m
    let D := fderiv ℝ (fun q=>hicks_choice U q u) p
    let S := slutsky_matrix D
    (∀ q : Goods n, positive_prices q →
      expenditure_value U q u≤finite_spend q x ∧
      (expenditure_value U q u=finite_spend q x ↔ x∈Hicks U q u)) ∧
    (∀ q : Goods n, finite_spend q x=m+finite_spend (q-p) x) ∧
    (∀ a:ℝ, 0<a → expenditure_value U (a • p) u=finite_spend (a • p) x) ∧
    ((fun q=>expenditure_value U q u-m-finite_spend (q-p) x-
      1/2*finite_spend (q-p) (S.mulVec (q-p))) =o[𝓝 p] (fun q=>‖q-p‖^2)) := by
  dsimp only
  let u := indirect_value U p m
  let x := marshall_choice U p m
  have hx := marshall_choice_mem U p m hp hm.le hU
  have hCost := Marshall_tight U p m hp hm.le hU hmono hx
  have hxH : x∈Hicks U p u := by
    rw [←Marshall_eq_Hicks U p m hp hm.le hU hmono]
    exact hx
  have hu : (finite_target U u).Nonempty := ⟨x,hxH.1⟩
  have E : expenditure_value U p u=m := hxH.2.symm.trans hCost
  have hchoice : hicks_choice U p u=x := by
    have H := (actual_slutsky U p m hp hm hU hmono hM hE hunique).1
    have H' := hicks_choice_mem U p u hp hU hu
    change Hicks U p u={x} at H
    rw [H,mem_singleton_iff] at H'
    exact H'
  refine ⟨?_,?_,?_,?_⟩
  · exact finite_compensation_bound U p m hp hm.le hU hmono x hx
  · intro q
    rw [finite_spend_psub,hCost]
    ring
  · intro a ha
    rw [(expenditure_scale U p u a hp ha hU hu).1,finite_spend_pscale,E,hCost]
  · have hd := (actual_slutsky U p m hp hm hU hmono hM hE hunique).2.1
    have H := actual_expenditure_second_order U u p hp hU hu hE _ hd
    rw [E,hchoice] at H
    simpa only [slutsky_matrix_mulVec] using H


noncomputable def negative_outer {n : ℕ} (a : ℝ) (v : Goods n) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j=> -a*v i*v j

theorem negative_outer_mulVec {n : ℕ} (a : ℝ) (v z : Goods n) :
    (negative_outer a v).mulVec z=(-a*finite_spend v z) • v := by
  ext i
  simp only [Matrix.mulVec,dotProduct,negative_outer,Pi.smul_apply,smul_eq_mul,finite_spend]
  rw [mul_comm (-a*∑ j, v j*z j) (v i),←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem negative_outer_quadratic {n : ℕ} (a : ℝ) (v z : Goods n) :
    finite_spend z ((negative_outer a v).mulVec z)= -a*(finite_spend v z)^2 := by
  rw [negative_outer_mulVec,finite_spend_xscale,spend_symm z v]
  ring

theorem matrix2_mulVec (S : Matrix (Fin 2) (Fin 2) ℝ) (p : Goods 1) (i : Fin 2) :
    S.mulVec p i=S i 0*p 0+S i 1*p 1 := by
  change (∑ j, S i j*p j)=_
  rw [Fin.sum_univ_two]

/-- Math Workspace anchor: h-8040a61bc950df47 两商品补偿矩阵的形式. -/
theorem two_good_slutsky_rank (p : Goods 1) (hp : positive_prices p)
    (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hSym : S.IsSymm) (hNeg : ∀ v : Goods 1, finite_spend v (S.mulVec v)≤0)
    (hZero : S.mulVec p=0) :
    let v := two_goods (p 1) (-p 0)
    finite_spend v p=0 ∧
    ∃ a≥0, S=negative_outer a v ∧ S 0 1=a*p 0*p 1 ∧ S 1 0=a*p 0*p 1 ∧
      0≤S 0 1 ∧ 0≤S 1 0 ∧
      (∀ x>0, ∃ b c : ℝ, S 0 1-x*b<0 ∧ 0<S 0 1-x*c) := by
  dsimp only
  have h₀ : S 0 0*p 0+S 0 1*p 1=0 := by
    have h := congrFun hZero (0:Fin 2)
    simpa [matrix2_mulVec] using h
  have h₁ : S 1 0*p 0+S 1 1*p 1=0 := by
    have h := congrFun hZero (1:Fin 2)
    simpa [matrix2_mulVec] using h
  have hsym : S 1 0=S 0 1 := congrFun (congrFun hSym (0:Fin 2)) (1:Fin 2)
  have h00 : S 0 0≤0 := by
    have H := hNeg (two_goods 1 0)
    simpa [two_goods_spend,matrix2_mulVec] using H
  let a := -(S 0 0)/(p 1)^2
  have ha : 0≤a := div_nonneg (neg_nonneg.mpr h00) (sq_nonneg _)
  have hA : S 0 0= -a*(p 1)^2 := by
    dsimp [a]
    field_simp [(hp 1).ne']
  have hB : S 0 1=a*p 0*p 1 := by
    have h : p 1*(S 0 1-a*p 0*p 1)=0 := by rw [hA] at h₀; nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hp 1).ne')
  have hC : S 1 1= -a*(p 0)^2 := by
    rw [hsym,hB] at h₁
    have h : p 1*(S 1 1+a*(p 0)^2)=0 := by nlinarith
    linarith [(mul_eq_zero.mp h).resolve_left (hp 1).ne']
  have hPos : 0≤a*p 0*p 1 := by positivity [hp 0,hp 1]
  refine ⟨?_,a,ha,?_,hB,hsym.trans hB,by rw [hB]; exact hPos,by rw [hsym,hB]; exact hPos,?_⟩
  · rw [two_goods_spend]; simp; ring
  · ext i j
    fin_cases i <;> fin_cases j
    · change S 0 0 = negative_outer a _ 0 0
      rw [hA]
      simp [negative_outer]; ring
    · change S 0 1 = negative_outer a _ 0 1
      rw [hB]
      simp [negative_outer]; ring
    · change S 1 0 = negative_outer a _ 1 0
      rw [hsym,hB]
      simp [negative_outer]
    · change S 1 1 = negative_outer a _ 1 1
      rw [hC]
      simp [negative_outer]; ring
  · intro x hx
    refine ⟨(S 0 1+1)/x,(S 0 1-1)/x,?_,?_⟩
    · have h : x*((S 0 1+1)/x)=S 0 1+1 := by field_simp [hx.ne']
      linarith
    · have h : x*((S 0 1-1)/x)=S 0 1-1 := by field_simp [hx.ne']
      linarith

def three_good_v : Goods 2 := ![1,1,-2]

@[simp] theorem three_good_v0 : three_good_v 0=1 := by rfl
@[simp] theorem three_good_v1 : three_good_v 1=1 := by rfl
@[simp] theorem three_good_v2 : three_good_v 2 = -2 := by rfl

/-- Math Workspace anchor: h-591d08d34f9cd0e4 三商品局部必要条件. -/
theorem three_good_slutsky_counterexample :
    let v := three_good_v
    let p : Goods 2 := fun _=>1
    let S := negative_outer 1 v
    S≠0 ∧ S.IsSymm ∧ (∀ z : Goods 2, finite_spend z (S.mulVec z)= -(finite_spend v z)^2 ∧
      finite_spend z (S.mulVec z)≤0) ∧ S.mulVec p=0 ∧
    S 0 0 = -1 ∧ S 0 1 = -1 ∧ S 0 2=2 ∧
    S 1 0 = -1 ∧ S 1 1 = -1 ∧ S 1 2=2 ∧
    S 2 0=2 ∧ S 2 1=2 ∧ S 2 2 = -4 ∧ S 0 1<0 ∧ S 2 1>0 ∧
    finite_spend p (fun i=>S i 1)=0 := by
  dsimp only
  let S := negative_outer 1 three_good_v
  have h01 : S 0 1 = -1 := by norm_num [S,negative_outer]
  have hNe : S≠0 := by
    intro h
    have H := congrFun (congrFun h (0:Fin 3)) (1:Fin 3)
    change S 0 1=0 at H
    linarith
  have hSym : S.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp [S,negative_outer]; ring
  have hQuad : ∀ z : Goods 2, finite_spend z (S.mulVec z)= -(finite_spend three_good_v z)^2 := by
    intro z
    simpa [S] using negative_outer_quadratic (1:ℝ) three_good_v z
  refine ⟨hNe,hSym,fun z=>⟨hQuad z,by rw [hQuad]; exact neg_nonpos.mpr (sq_nonneg _)⟩,?_,
    ?_,h01,?_,?_,?_,?_,?_,?_,?_,by change S 0 1<0; rw [h01]; norm_num,?_,?_⟩
  · rw [negative_outer_mulVec]
    have H : finite_spend three_good_v (fun _=>1)=0 := by
      unfold finite_spend
      rw [Fin.sum_univ_three]
      norm_num
    rw [H]
    simp
  all_goals norm_num [S,negative_outer,finite_spend,Fin.sum_univ_three]
  rw [Fin.sum_univ_three]; norm_num


noncomputable def unit_sqrt (x : Goods 1) : ℝ := Real.sqrt (x 0)+Real.sqrt (x 1)
noncomputable def unit_H (p : Goods 1) : ℝ := 1/p 0+1/p 1
noncomputable def root_h (p : Goods 1) (u : ℝ) : Goods 1 := fun i=>u^2/(p i^2*unit_H p^2)
noncomputable def root_x (p : Goods 1) (m : ℝ) : Goods 1 := fun i=>m/(p i^2*unit_H p)

theorem root_H_positive (p : Goods 1) (hp : positive_prices p) : 0<unit_H p := by
  unfold unit_H
  positivity [hp 0,hp 1]

theorem root_choices (p : Goods 1) (m u : ℝ) (hp : positive_prices p) (hm : 0≤m) (hu : 0≤u) :
    indirect_value unit_sqrt p m=Real.sqrt (m*unit_H p) ∧
    Marshall unit_sqrt p m={root_x p m} ∧
    expenditure_value unit_sqrt p u=u^2/unit_H p ∧
    Hicks unit_sqrt p u={root_h p u} ∧
    marshall_choice unit_sqrt p m=root_x p m ∧ hicks_choice unit_sqrt p u=root_h p u := by
  have H := (sqrt_unweighted_example p m u hp hm hu).2
  change indirect_value unit_sqrt p m=Real.sqrt (m*unit_H p) ∧
    Marshall unit_sqrt p m={root_x p m} ∧ expenditure_value unit_sqrt p u=u^2/unit_H p ∧ Hicks unit_sqrt p u={root_h p u} at H
  have hU : Continuous unit_sqrt := by unfold unit_sqrt; exact (Real.continuous_sqrt.comp (continuous_apply 0)).add (Real.continuous_sqrt.comp (continuous_apply 1))
  have hT : (finite_target unit_sqrt u).Nonempty := ⟨two_goods (u^2) 0,two_goods_nonnegative _ _ (sq_nonneg _) le_rfl,by simp [unit_sqrt,Real.sqrt_sq hu]⟩
  have hx := marshall_choice_mem unit_sqrt p m hp hm hU.continuousOn
  have hh := hicks_choice_mem unit_sqrt p u hp hU.continuousOn hT
  rw [H.2.1,mem_singleton_iff] at hx
  rw [H.2.2.2,mem_singleton_iff] at hh
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2,hx,hh⟩

theorem root_h_differentiable (p : Goods 1) (hp : positive_prices p) (u : ℝ) (hu : 0≤u) :
    DifferentiableAt ℝ (fun q=>hicks_choice unit_sqrt q u) p := by
  have HH : DifferentiableAt ℝ unit_H p := by
    unfold unit_H
    have hc : DifferentiableAt ℝ (fun _ : Goods 1=>(1:ℝ)) p := differentiableAt_const _
    have h₀ : DifferentiableAt ℝ (fun q : Goods 1=>q 0) p := differentiableAt_apply 0 p
    have h₁ : DifferentiableAt ℝ (fun q : Goods 1=>q 1) p := differentiableAt_apply 1 p
    have D₀ := hc.mul (h₀.inv (hp 0).ne')
    have D₁ := hc.mul (h₁.inv (hp 1).ne')
    simpa only [div_eq_mul_inv] using D₀.add D₁
  have H : DifferentiableAt ℝ (fun q=>root_h q u) p := by
    apply differentiableAt_pi.mpr
    intro i
    change DifferentiableAt ℝ (fun q : Goods 1=>u^2/(q i^2*unit_H q^2)) p
    have hc : DifferentiableAt ℝ (fun _ : Goods 1=>u^2) p := differentiableAt_const _
    have hD : DifferentiableAt ℝ (fun q : Goods 1=>q i^2*unit_H q^2) p :=
      ((differentiableAt_apply (𝕜:=ℝ) i p).pow 2).mul (HH.pow 2)
    have hh := hc.mul (hD.inv (mul_ne_zero (pow_ne_zero _ (hp i).ne') (pow_ne_zero _ (root_H_positive p hp).ne')))
    simpa only [div_eq_mul_inv] using hh
  apply H.congr_of_eventuallyEq
  exact (positive_price_near p hp).mono fun q hq=>(root_choices q 0 u hq le_rfl hu).2.2.2.2.2

theorem root_ratio_first (t : ℝ) (ht : 0<t) :
    hicks_choice unit_sqrt (two_goods t 1) 2=two_goods (4/(t+1)^2) (4*t^2/(t+1)^2) := by
  rw [(root_choices (two_goods t 1) 0 2 (two_goods_positive t 1 ht (by norm_num)) le_rfl (by norm_num)).2.2.2.2.2]
  have h : t+1≠0 := by linarith
  apply two_goods_ext
  · simp [root_h,unit_H]; field_simp [ht.ne',h]; ring
  · simp [root_h,unit_H]; field_simp [ht.ne',h]; ring

theorem root_ratio_second (t : ℝ) (ht : 0<t) :
    hicks_choice unit_sqrt (two_goods 1 t) 2=two_goods (4*t^2/(t+1)^2) (4/(t+1)^2) := by
  rw [(root_choices (two_goods 1 t) 0 2 (two_goods_positive 1 t (by norm_num) ht) le_rfl (by norm_num)).2.2.2.2.2]
  have h : t+1≠0 := by linarith
  apply two_goods_ext
  · simp [root_h,unit_H]; field_simp [ht.ne',h]; ring
  · simp [root_h,unit_H]; field_simp [ht.ne',h]; ring

theorem root_first_simple_deriv : HasDerivAt (fun t : ℝ=>4/(t+1)^2) (-1) 1 := by
  have h := ((hasDerivAt_id (1:ℝ)).add_const 1).pow 2
  convert (hasDerivAt_const (1:ℝ) (4:ℝ)).div h (by norm_num) using 1
  norm_num

theorem root_second_simple_deriv : HasDerivAt (fun t : ℝ=>4*t^2/(t+1)^2) 1 1 := by
  have h := ((hasDerivAt_id (1:ℝ)).add_const 1).pow 2
  have hn := ((hasDerivAt_id (1:ℝ)).pow 2).const_mul 4
  convert hn.div h (by norm_num) using 1
  norm_num

theorem root_price_direction (j : Fin 2) :
    HasDerivAt (fun t : ℝ=> (two_goods 1 1 : Goods 1)+(t-1) • (Pi.single j (1:ℝ):Goods 1))
      (Pi.single j (1:ℝ)) 1 := by
  simpa using (((hasDerivAt_id (1:ℝ)).sub_const 1).smul_const (Pi.single j (1:ℝ):Goods 1)).const_add (two_goods 1 1)

theorem root_price_path0 (t : ℝ) :
    (two_goods 1 1 : Goods 1)+(t-1) • (Pi.single 0 (1:ℝ):Goods 1)=two_goods t 1 := by
  apply two_goods_ext
  · simp
  · simp

theorem root_price_path1 (t : ℝ) :
    (two_goods 1 1 : Goods 1)+(t-1) • (Pi.single 1 (1:ℝ):Goods 1)=two_goods 1 t := by
  apply two_goods_ext
  · simp
  · simp

theorem root_hicks_matrix :
    let p := two_goods 1 1
    let D := fderiv ℝ (fun q=>hicks_choice unit_sqrt q 2) p
    let S := slutsky_matrix D
    S 0 0 = -1 ∧ S 0 1=1 ∧ S 1 0=1 ∧ S 1 1 = -1 := by
  dsimp only
  let p := two_goods 1 1
  let D := fderiv ℝ (fun q=>hicks_choice unit_sqrt q 2) p
  have H := (root_h_differentiable p (two_goods_positive 1 1 (by norm_num) (by norm_num)) 2 (by norm_num)).hasFDerivAt
  have Hd (j : Fin 2) : HasDerivAt (fun t : ℝ=>hicks_choice unit_sqrt (p+(t-1) • (Pi.single j (1:ℝ):Goods 1)) 2) (D (Pi.single j 1)) 1 := by
    exact H.comp_hasDerivAt_of_eq 1 (root_price_direction j) (by simp [p])
  have h₀ := Hd 0
  have h₁ := Hd 1
  simp only [p,root_price_path0] at h₀
  simp only [p,root_price_path1] at h₁
  have hDer₀ (i : Fin 2) : HasDerivAt (fun t=>hicks_choice unit_sqrt (two_goods t 1) 2 i) (D (Pi.single 0 1) i) 1 :=
    ((ContinuousLinearMap.proj i : Goods 1→L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt 1 h₀
  have hDer₁ (i : Fin 2) : HasDerivAt (fun t=>hicks_choice unit_sqrt (two_goods 1 t) 2 i) (D (Pi.single 1 1) i) 1 :=
    ((ContinuousLinearMap.proj i : Goods 1→L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt 1 h₁
  have en : ∀ᶠ t : ℝ in 𝓝 1, 0<t := Ioi_mem_nhds (by norm_num)
  have A : HasDerivAt (fun t=>hicks_choice unit_sqrt (two_goods t 1) 2 0) (-1) 1 := root_first_simple_deriv.congr_of_eventuallyEq (en.mono fun t ht=>by dsimp only; rw [root_ratio_first t ht,two_goods_zero])
  have B : HasDerivAt (fun t=>hicks_choice unit_sqrt (two_goods t 1) 2 1) 1 1 := root_second_simple_deriv.congr_of_eventuallyEq (en.mono fun t ht=>by dsimp only; rw [root_ratio_first t ht,two_goods_one])
  have C : HasDerivAt (fun t=>hicks_choice unit_sqrt (two_goods 1 t) 2 0) 1 1 := root_second_simple_deriv.congr_of_eventuallyEq (en.mono fun t ht=>by dsimp only; rw [root_ratio_second t ht,two_goods_zero])
  have E : HasDerivAt (fun t=>hicks_choice unit_sqrt (two_goods 1 t) 2 1) (-1) 1 := root_first_simple_deriv.congr_of_eventuallyEq (en.mono fun t ht=>by dsimp only; rw [root_ratio_second t ht,two_goods_one])
  exact ⟨(hDer₀ 0).unique A,(hDer₁ 0).unique C,(hDer₀ 1).unique B,(hDer₁ 1).unique E⟩

theorem root_marshall_derivatives :
    HasDerivAt (fun t : ℝ=> marshall_choice unit_sqrt (two_goods t 1) 2 0) (-3/2) 1 ∧
    HasDerivAt (fun m : ℝ=> marshall_choice unit_sqrt (two_goods 1 1) m 0) (1/2) 2 := by
  have ht : ∀ᶠ t : ℝ in 𝓝 1, 0<t := Ioi_mem_nhds (by norm_num)
  have hd := (hasDerivAt_id (1:ℝ)).mul ((hasDerivAt_id (1:ℝ)).add_const 1)
  have H : HasDerivAt (fun t : ℝ=>2/(t*(t+1))) (-3/2) 1 := by
    convert (hasDerivAt_const (1:ℝ) (2:ℝ)).div hd (by norm_num) using 1
    norm_num
  refine ⟨H.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [ht] with t ht'
    rw [(root_choices (two_goods t 1) 2 0 (two_goods_positive t 1 ht' (by norm_num)) (by norm_num) le_rfl).2.2.2.2.1]
    have hn : t+1≠0 := by linarith
    simp [root_x,unit_H]
    field_simp [ht'.ne',hn]; ring
  · have hM : ∀ᶠ m : ℝ in 𝓝 2, 0<m := Ioi_mem_nhds (by norm_num)
    have h : HasDerivAt (fun m : ℝ=>m/2) (1/2) 2 := by simpa using (hasDerivAt_id (2:ℝ)).div_const (2:ℝ)
    apply h.congr_of_eventuallyEq
    filter_upwards [hM] with m hm
    rw [(root_choices (two_goods 1 1) m 0 (two_goods_positive 1 1 (by norm_num) (by norm_num)) hm.le le_rfl).2.2.2.2.1]
    norm_num [root_x,unit_H]

/-- Math Workspace anchor: h-70289fac628d3bc3 两种有限补偿的实际最优束. -/
theorem root_finite_compensation_exercise :
    let p := two_goods 1 1
    let q := two_goods 2 1
    let m : ℝ := 2
    let x := marshall_choice unit_sqrt p m
    let u := indirect_value unit_sqrt p m
    let H := expenditure_value unit_sqrt q u
    let S := finite_spend q x
    let D := fderiv ℝ (fun r=>hicks_choice unit_sqrt r u) p
    unit_H p=2 ∧ Marshall unit_sqrt p m={two_goods 1 1} ∧ x=two_goods 1 1 ∧ u=2 ∧
    (slutsky_matrix D) 0 0 = -1 ∧ (slutsky_matrix D) 0 1=1 ∧
    (slutsky_matrix D) 1 0=1 ∧ (slutsky_matrix D) 1 1 = -1 ∧
    HasDerivAt (fun t : ℝ=>marshall_choice unit_sqrt (two_goods t 1) 2 0) (-3/2) 1 ∧
    HasDerivAt (fun m : ℝ=>marshall_choice unit_sqrt p m 0) (1/2) 2 ∧
    unit_H q=3/2 ∧ H=8/3 ∧ Hicks unit_sqrt q u={two_goods (4/9) (16/9)} ∧
    S=3 ∧ Marshall unit_sqrt q S={two_goods (1/2) 2} ∧
    finite_spend q x≤S ∧ u<unit_sqrt (two_goods (1/2) 2) := by
  dsimp only
  let p := two_goods 1 1
  let q := two_goods 2 1
  have hp := two_goods_positive 1 1 (by norm_num) (by norm_num)
  have hq := two_goods_positive 2 1 (by norm_num) (by norm_num)
  have H₁ : unit_H p=2 := by norm_num [p,unit_H]
  have H₂ : unit_H q=3/2 := by norm_num [q,unit_H]
  have A := root_choices p 2 2 hp (by norm_num) (by norm_num)
  have B := root_choices q 3 2 hq (by norm_num) (by norm_num)
  have hV : indirect_value unit_sqrt p 2=2 := by rw [A.1,H₁]; norm_num
  have hX : root_x p 2=two_goods 1 1 := by apply two_goods_ext <;> norm_num [root_x,p,H₁]
  have hH : root_h q 2=two_goods (4/9) (16/9) := by apply two_goods_ext <;> norm_num [root_h,q,H₂]
  have hM : root_x q 3=two_goods (1/2) 2 := by apply two_goods_ext <;> norm_num [root_x,q,H₂]
  have hx := A.2.2.2.2.1.trans hX
  have hS : finite_spend q (marshall_choice unit_sqrt p 2)=3 := by rw [hx,two_goods_spend]; norm_num [q]
  have ⟨d₀,d₁⟩ := root_marshall_derivatives
  rw [show indirect_value unit_sqrt (two_goods 1 1) 2=2 from hV,show finite_spend (two_goods 2 1) (marshall_choice unit_sqrt (two_goods 1 1) 2)=3 from hS]
  refine ⟨H₁,by rw [A.2.1,hX],hx,rfl,?_,?_,?_,?_,d₀,d₁,H₂,?_,?_,?_,?_,?_,?_⟩
  · exact root_hicks_matrix.1
  · exact root_hicks_matrix.2.1
  · exact root_hicks_matrix.2.2.1
  · exact root_hicks_matrix.2.2.2
  · rw [B.2.2.1,H₂]; norm_num
  · rw [B.2.2.2.1,hH]
  · rfl
  · rw [B.2.1,hM]
  · exact le_rfl
  · change 2<Real.sqrt (1/2)+Real.sqrt 2
    have h₃ : (2/3:ℝ)<Real.sqrt (1/2) := Real.lt_sqrt (by norm_num) |>.mpr (by norm_num)
    have h₄ : (4/3:ℝ)<Real.sqrt 2 := Real.lt_sqrt (by norm_num) |>.mpr (by norm_num)
    linarith

end MathLibrary.MathematicalEconomics
