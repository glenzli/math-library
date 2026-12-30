import MathLibrary.ApproximationTheory.TensorStripSeries
import MathLibrary.ApproximationTheory.PeriodicTrapezoid
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.TensorStripTrapezoid
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.TensorStripCoefficient
open MathLibrary.ApproximationTheory.TensorStripSeries
open Set Filter Function MeasureTheory
open scoped BigOperators Topology Classical
noncomputable section

abbrev WGridIndex {d:ℕ}(N:Fin d→ℕ):=∀ i:Fin d,Fin (N i)
def wGrid {d:ℕ}(N:Fin d→ℕ)(j:WGridIndex N):Fin d→ℝ:=fun i=>qGrid (N i) (j i)
def wCount {d:ℕ}(N:Fin d→ℕ):ℕ:=∏ i,N i
def wMean {d:ℕ}(N:Fin d→ℕ)(y:WGridIndex N→ℂ):ℂ:=(wCount N:ℂ)⁻¹*∑ j,y j
def wQ {d:ℕ}(N:Fin d→ℕ)(f:(Fin d→ℂ)→ℂ):ℂ:=wMean N (fun j=>f (fun i=>(wGrid N j i:ℂ)))
def wMultiple {d:ℕ}(N:Fin d→ℕ)(l:Fin d→ℤ):Fin d→ℤ:=fun i=>l i*(N i:ℤ)
def wDiv {d:ℕ}(N:Fin d→ℕ)(k:Fin d→ℤ):Prop:=∀ i,(N i:ℤ)∣k i
def wScale {d:ℕ}(a:Fin d→ℝ)(N:Fin d→ℕ):Fin d→ℝ:=fun i=>a i*N i
def wBound {d:ℕ}(M:ℝ)(a:Fin d→ℝ)(N:Fin d→ℕ):ℝ:=
  M*((∏ i,(1+Real.exp (-wScale a N i))/(1-Real.exp (-wScale a N i)))-1)

theorem w_count_pos {d:ℕ}{N:Fin d→ℕ}(hN:∀ i,0<N i):0<wCount N:=by
  unfold wCount
  exact Finset.prod_pos (fun i _=>hN i)

theorem w_count_card {d:ℕ}(N:Fin d→ℕ):Fintype.card (WGridIndex N)=wCount N:=by
  simp [WGridIndex,wCount,Fintype.card_pi]

theorem w_orth {d:ℕ}{N:Fin d→ℕ}(hN:∀ i,0<N i)(k:Fin d→ℤ):
    wMean N (fun j=>vBasis k (wGrid N j))=if wDiv N k then 1 else 0:=by
  classical
  unfold wMean wCount vBasis wGrid
  have hprod:(∑ j:WGridIndex N,∏ i,pExp (k i) (qGrid (N i) (j i):ℂ))=
      ∏ i,∑ j:Fin (N i),pExp (k i) (qGrid (N i) j:ℂ):=by
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun i:Fin d=>(Finset.univ:Finset (Fin (N i))))
        (fun i j=>pExp (k i) (qGrid (N i) j:ℂ))).symm
  rw [hprod,Nat.cast_prod,←Finset.prod_inv_distrib,←Finset.prod_mul_distrib]
  have hi:∀ i:Fin d,(N i:ℂ)⁻¹*(∑ j:Fin (N i),pExp (k i) (qGrid (N i) j:ℂ))=
      if (N i:ℤ)∣k i then 1 else 0:=by
    intro i
    rw [show (∑ j:Fin (N i),pExp (k i) (qGrid (N i) j:ℂ))=
      ∑ j∈Finset.range (N i),pExp (k i) (qGrid (N i) j:ℂ) from
        Fin.sum_univ_eq_sum_range (fun j:ℕ=>pExp (k i) (qGrid (N i) j:ℂ)) (N i),q_orth (hN i)]
  simp_rw [hi]
  by_cases h:wDiv N k
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i _=>if_pos (h i))
  · rw [if_neg h]
    obtain ⟨i,hi⟩:=not_forall.mp (show ¬∀ i,(N i:ℤ)∣k i from h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem w_multiple_inj {d:ℕ}{N:Fin d→ℕ}(hN:∀ i,0<N i):Injective (wMultiple N):=by
  intro x y h
  funext i
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (hN i).ne') (congrFun h i)

def wMultipleEquiv {d:ℕ}(N:Fin d→ℕ)(hN:∀ i,0<N i): (Fin d→ℤ)≃{k:Fin d→ℤ // wDiv N k}:=
  Equiv.ofBijective (fun l=>⟨wMultiple N l,fun i=>dvd_mul_left _ _⟩) (by
    constructor
    · intro x y h
      exact w_multiple_inj hN (congrArg Subtype.val h)
    · rintro ⟨k,hk⟩
      let l:Fin d→ℤ:=fun i=>Classical.choose (hk i)
      refine ⟨l,Subtype.ext ?_⟩
      funext i
      change l i*(N i:ℤ)=k i
      rw [mul_comm]
      exact (Classical.choose_spec (hk i)).symm)

theorem w_alias {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i):
    wQ N f=∑' l:Fin (n+1)→ℤ,uCoeff f (wMultiple N l):=by
  classical
  have hs:∀ j:WGridIndex N,HasSum (fun k=>vTerm f k (wGrid N j)) (f (fun i=>(wGrid N j i:ℂ))):=
    fun j=>v_series ha f hf (wGrid N j)
  have H:HasSum (fun k=>∑ j:WGridIndex N,vTerm f k (wGrid N j))
      (∑ j:WGridIndex N,f (fun i=>(wGrid N j i:ℂ))):=hasSum_sum (fun j _=>hs j)
  have H':=H.mul_left ((wCount N:ℂ)⁻¹)
  have he:∀ k:Fin (n+1)→ℤ,(wCount N:ℂ)⁻¹*(∑ j:WGridIndex N,vTerm f k (wGrid N j))=
      if wDiv N k then uCoeff f k else 0:=by
    intro k
    simp only [vTerm,←Finset.mul_sum]
    rw [mul_left_comm,←wMean,w_orth hN]
    split_ifs <;> simp
  simp_rw [he] at H'
  change HasSum (fun k:Fin (n+1)→ℤ=>if wDiv N k then uCoeff f k else 0) (wQ N f) at H'
  rw [←H'.tsum_eq]
  have hsub:(∑' k:{k:Fin (n+1)→ℤ // wDiv N k},uCoeff f k.val)=
      ∑' k:Fin (n+1)→ℤ,if wDiv N k then uCoeff f k else 0:=by
    simpa only [Set.indicator_apply,Set.mem_setOf_eq] using
      tsum_subtype {k:Fin (n+1)→ℤ | wDiv N k} (uCoeff f)
  rw [←hsub]
  exact ((wMultipleEquiv N hN).tsum_eq (fun k=>uCoeff f k.val)).symm

theorem w_major_scaled {d:ℕ}(a:Fin d→ℝ)(N:Fin d→ℕ)(l:Fin d→ℤ):
    uExponent a (wMultiple N l)=uExponent (wScale a N) l:=by
  unfold uExponent
  apply Finset.sum_congr rfl
  intro i _
  simp only [wMultiple,wScale,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  ring

theorem w_scale_pos {d:ℕ}{a:Fin d→ℝ}{N:Fin d→ℕ}(ha:∀ i,0<a i)(hN:∀ i,0<N i):
    ∀ i,0<wScale a N i:=by
  intro i
  unfold wScale
  exact mul_pos (ha i) (Nat.cast_pos.mpr (hN i))

theorem w_alias_norm_bound {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f)(N:Fin (n+1)→ℕ)(l:Fin (n+1)→ℤ):
    ‖uCoeff f (wMultiple N l)‖≤M*vMajor (wScale a N) l:=by
  rw [v_major_exp,←w_major_scaled]
  exact u_coeff_decay ha f hf _

theorem w_zero_multiple {d:ℕ}(N:Fin d→ℕ):wMultiple N 0=0:=by
  funext i
  simp [wMultiple]

theorem w_major_zero {d:ℕ}(a:Fin d→ℝ):vMajor a 0=1:=by simp [vMajor]

theorem w_error {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i):
    ‖wQ N f-vIntegral f‖≤wBound M a N:=by
  classical
  let u: (Fin (n+1)→ℤ)→ℂ:=fun l=>uCoeff f (wMultiple N l)
  let b:=wScale a N
  let B: (Fin (n+1)→ℤ)→ℝ:=fun l=>M*vMajor b l
  let T: (Fin (n+1)→ℤ)→ℂ:=fun l=>if l=0 then 0 else u l
  let R: (Fin (n+1)→ℤ)→ℝ:=fun l=>if l=0 then 0 else B l
  have hB:Summable B:=(v_major_summable b (w_scale_pos ha hN)).mul_left M
  have hU:Summable (fun l=>‖u l‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (w_alias_norm_bound ha f hf N) hB
  have hT:Summable (fun l=>‖T l‖):=hU.of_norm_bounded (fun l=>by
    dsimp [T];split_ifs <;> simp)
  have hR:Summable R:=hB.norm.of_norm_bounded (fun l=>by
    dsimp [R];split_ifs <;> simp)
  have hTR:∀ l,‖T l‖≤R l:=by
    intro l
    dsimp [T,R]
    split_ifs
    · simp
    · exact w_alias_norm_bound ha f hf N l
  have h0:u 0=vIntegral f:=by unfold u;rw [w_zero_multiple,v_zero_coeff]
  have htail:wQ N f-vIntegral f=∑' l,T l:=by
    rw [w_alias ha f hf N hN]
    change (∑' l,u l)-vIntegral f=_
    rw [hU.of_norm.tsum_eq_add_tsum_ite 0,h0,add_sub_cancel_left]
  have hRsum:(∑' l,R l)=wBound M a N:=by
    have H:=hB.tsum_eq_add_tsum_ite (0:Fin (n+1)→ℤ)
    change (∑' l,B l)=B 0+∑' l,R l at H
    have hprod:(∑' l,B l)=M*∏ i,(1+Real.exp (-b i))/(1-Real.exp (-b i)):=by
      unfold B
      rw [tsum_mul_left,v_major_total b (w_scale_pos ha hN)]
    have hzero:B 0=M:=by simp [B,w_major_zero]
    rw [hprod,hzero] at H
    unfold wBound
    dsimp [b] at H
    nlinarith
  rw [htail,←hRsum]
  exact (norm_tsum_le_tsum_norm hT).trans (hT.tsum_le_tsum hTR hR)

theorem w_mean_add {d:ℕ}(N:Fin d→ℕ)(x e:WGridIndex N→ℂ):
    wMean N (fun j=>x j+e j)=wMean N x+wMean N e:=by
  simp [wMean,Finset.sum_add_distrib,mul_add]

theorem w_mean_noise {d:ℕ}{N:Fin d→ℕ}(hN:∀ i,0<N i)(δ:ℝ)(e:WGridIndex N→ℂ)
    (he:∀ j,‖e j‖≤δ):‖wMean N e‖≤δ:=by
  have hp:0<(wCount N:ℝ):=Nat.cast_pos.mpr (w_count_pos hN)
  have H:‖∑ j:WGridIndex N,e j‖≤(wCount N:ℝ)*δ:=by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑ _:WGridIndex N,δ:=Finset.sum_le_sum (fun j _=>he j)
      _=_:=by simp [wCount,nsmul_eq_mul]
  rw [wMean,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _≤(wCount N:ℝ)⁻¹*((wCount N:ℝ)*δ):=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hp.le)
    _=δ:=by rw [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

/-- Math Workspace anchor: h-39d28a79b28cb6a7
真实有限张量网格采样均值，按各坐标单位根正交及有限和与绝对收敛级数交换，得到全部坐标整除的精确混叠重索引；删除全零频率的乘积误差界和确定性噪声加 δ。 -/
theorem w_noisy_error {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i)
    (δ:ℝ)(e:WGridIndex N→ℂ)(he:∀ j,‖e j‖≤δ):
    ‖wMean N (fun j=>f (fun i=>(wGrid N j i:ℂ))+e j)-vIntegral f‖≤wBound M a N+δ:=by
  rw [w_mean_add]
  change ‖wQ N f+wMean N e-vIntegral f‖≤_
  rw [show wQ N f+wMean N e-vIntegral f=(wQ N f-vIntegral f)+wMean N e by ring]
  exact (norm_add_le _ _).trans (add_le_add (w_error ha f hf N hN) (w_mean_noise hN δ e he))

/-- Math Workspace anchor: h-26b86d00709b584f
完整配对：真实逐坐标正交、精确张量混叠、删除全零项的乘积上界、加确定性点噪声 δ。 -/
theorem w_ex2 {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i):
    (∀ k,wMean N (fun j=>vBasis k (wGrid N j))=if wDiv N k then 1 else 0) ∧
    wQ N f=(∑' l:Fin (n+1)→ℤ,uCoeff f (wMultiple N l)) ∧
    ‖wQ N f-vIntegral f‖≤wBound M a N ∧
    (∀ (δ:ℝ) (e:WGridIndex N→ℂ),(∀ j,‖e j‖≤δ)→
      ‖wMean N (fun j=>f (fun i=>(wGrid N j i:ℂ))+e j)-vIntegral f‖≤wBound M a N+δ):=
  ⟨w_orth hN,w_alias ha f hf N hN,w_error ha f hf N hN,w_noisy_error ha f hf N hN⟩

end
end MathLibrary.ApproximationTheory.TensorStripTrapezoid
