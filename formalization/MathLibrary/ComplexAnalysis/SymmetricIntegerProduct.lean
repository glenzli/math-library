import MathLibrary.ComplexAnalysis.NormalInfiniteProducts
import MathLibrary.ComplexAnalysis.WeierstrassElementaryFactors
import Mathlib.Analysis.PSeries

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology BigOperators Classical

noncomputable section

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
theorem elementaryFactor_symmetric_pair (w : ℂ) :
    weierstrassElementaryFactor 1 w * weierstrassElementaryFactor 1 (-w) = 1-w^2 := by
  have he : ∀ z : ℂ, weierstrassElementaryExponent 1 z=z := by
    intro z; simp [weierstrassElementaryExponent]
  simp only [weierstrassElementaryFactor,he]
  rw [show (1-w)*Complex.exp w*((1- -w)*Complex.exp (-w)) =
    ((1-w)*(1+w))*(Complex.exp w*Complex.exp (-w)) by ring,
    ← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  ring

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
def symmetricIntegerDeviation (n : ℕ) (z : ℂ) : ℂ :=
  -z^2 / ((n+1:ℕ):ℂ)^2

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
def symmetricIntegerProduct (z : ℂ) : ℂ :=
  normalProductLimit symmetricIntegerDeviation z

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
def symmetricIntegerEntire (z : ℂ) : ℂ := z*symmetricIntegerProduct z

private theorem symDev_entire (n : ℕ) : Differentiable ℂ (symmetricIntegerDeviation n) := by
  unfold symmetricIntegerDeviation
  fun_prop

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
theorem symmetricIntegerDeviation_bound {n : ℕ} {z : ℂ} {R : ℝ}
    (hz : ‖z‖≤R) :
    ‖symmetricIntegerDeviation n z‖ ≤ R^2/((n+1:ℕ):ℝ)^2 := by
  rw [symmetricIntegerDeviation,norm_div,norm_neg,norm_pow,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)

private theorem symDev_normal : NormallySummableDeviation univ symmetricIntegerDeviation := by
  intro K hK hn _
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
  let R := ‖x‖
  have hs : Summable (fun n : ℕ => 1/((n+1:ℕ):ℝ)^2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply (hs.mul_left (R^2)).of_norm_bounded
  intro n
  have hcont : ContinuousOn (fun z => ‖symmetricIntegerDeviation n z‖) K :=
    (symDev_entire n).continuous.continuousOn.norm
  have hn0 : 0≤compactDeviationSup symmetricIntegerDeviation K n :=
    (norm_nonneg _).trans (le_csSup (hK.bddAbove_image hcont) (mem_image_of_mem _ hx))
  rw [Real.norm_eq_abs,abs_of_nonneg hn0,compactDeviationSup,mul_one_div]
  apply csSup_le (hn.image _)
  rintro _ ⟨z,hz,rfl⟩
  exact symmetricIntegerDeviation_bound (hmax hz)

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
theorem symmetricIntegerProduct_formula (z : ℂ) :
    symmetricIntegerEntire z = z * ∏' n : ℕ, (1-z^2/((n+1:ℕ):ℂ)^2) := by
  simp [symmetricIntegerEntire,symmetricIntegerProduct,normalProductLimit,
    symmetricIntegerDeviation,sub_eq_add_neg,neg_div]

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
theorem symmetricIntegerProduct_converges :
    TendstoLocallyUniformlyOn (fun N z =>
      ∏ n ∈ Finset.range N, (1-z^2/((n+1:ℕ):ℂ)^2))
        symmetricIntegerProduct atTop univ ∧
    Differentiable ℂ symmetricIntegerEntire := by
  have hu : ∀ n, DifferentiableOn ℂ (symmetricIntegerDeviation n) univ :=
    fun n => (symDev_entire n).differentiableOn
  have he : normalProductPartial symmetricIntegerDeviation =
      (fun N z => ∏ n ∈ Finset.range N, (1-z^2/((n+1:ℕ):ℂ)^2)) := by
    funext N z
    simp [normalProductPartial,symmetricIntegerDeviation,sub_eq_add_neg,neg_div]
  have hd : Differentiable ℂ symmetricIntegerProduct :=
    differentiableOn_univ.mp (normalProduct_holomorphic isOpen_univ hu symDev_normal)
  refine ⟨?_,differentiable_id.mul hd⟩
  rw [← he]
  exact normalProduct_locally_uniform isOpen_univ hu symDev_normal

private theorem symProduct_at_zero : symmetricIntegerProduct 0=1 := by
  simp [symmetricIntegerProduct,normalProductLimit,symmetricIntegerDeviation]

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
theorem symmetricIntegerEntire_derivative_zero : deriv symmetricIntegerEntire 0=1 := by
  have hd : Differentiable ℂ symmetricIntegerProduct :=
    differentiableOn_univ.mp (normalProduct_holomorphic isOpen_univ
      (fun n => (symDev_entire n).differentiableOn) symDev_normal)
  have h := ((hasDerivAt_id (0:ℂ)).mul (hd.differentiableAt.hasDerivAt))
  simpa [symmetricIntegerEntire,symProduct_at_zero] using h.deriv

private theorem symFactor_zero_iff (n : ℕ) (z : ℂ) :
    (1+symmetricIntegerDeviation n z=0) ↔
    z=((n+1:ℕ):ℂ) ∨ z= -((n+1:ℕ):ℂ) := by
  have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold symmetricIntegerDeviation
  rw [neg_div,← sub_eq_add_neg]
  have he : 1-z^2/((n+1:ℕ):ℂ)^2=0 ↔ z^2=((n+1:ℕ):ℂ)^2 := by
    rw [sub_eq_zero]
    constructor
    · intro h
      have h' := (div_eq_iff (pow_ne_zero _ hn)).mp h.symm
      simpa using h'
    · intro h
      rw [h,div_self (pow_ne_zero _ hn)]
  rw [he,sq_eq_sq_iff_eq_or_eq_neg]

private theorem symFactor_order (n : ℕ) (z : ℂ) :
    analyticOrderAt (fun w => 1+symmetricIntegerDeviation n w) z =
      if 1+symmetricIntegerDeviation n z=0 then 1 else 0 := by
  have hf : Differentiable ℂ (fun w => 1+symmetricIntegerDeviation n w) :=
    (symDev_entire n).const_add 1
  have ha := (hf.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  split_ifs with h
  · apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h
    have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have hz : z≠0 := by
      rcases (symFactor_zero_iff n z).mp h with h'|h'
      · rw [h']; exact hn
      · rw [h']; exact neg_ne_zero.mpr hn
    rw [show deriv (fun w => 1+symmetricIntegerDeviation n w) z =
      -(2:ℂ)*z/((n+1:ℕ):ℂ)^2 by simp [symmetricIntegerDeviation]]
    exact div_ne_zero (mul_ne_zero (by norm_num) hz) (pow_ne_zero _ hn)
  · exact ha.analyticOrderAt_eq_zero.mpr h

private theorem symFactor_distinct {n k : ℕ} {z : ℂ}
    (hn : 1+symmetricIntegerDeviation n z=0) (hk : 1+symmetricIntegerDeviation k z=0) :
    n=k := by
  rcases (symFactor_zero_iff n z).mp hn with h|h
  <;> rcases (symFactor_zero_iff k z).mp hk with h'|h'
  <;> have he := congrArg Complex.re (h.symm.trans h')
  <;> simp at he
  <;> first | exact_mod_cast he | linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) k]

private theorem symFactor_nontrivial (n : ℕ) :
    ¬ EqOn (fun z => 1+symmetricIntegerDeviation n z) 0 univ := by
  intro h
  have he := h (mem_univ (0:ℂ))
  simp [symmetricIntegerDeviation] at he

private theorem symProduct_order (z : ℂ) :
    analyticOrderAt symmetricIntegerProduct z =
      if ∃ n : ℕ, 1+symmetricIntegerDeviation n z=0 then 1 else 0 := by
  classical
  obtain ⟨N,hN,ho,_,_⟩ := normalProduct_zero_orders isOpen_univ isConnected_univ
    (fun n => (symDev_entire n).differentiableOn) symFactor_nontrivial symDev_normal (mem_univ z)
  change analyticOrderAt (normalProductLimit symmetricIntegerDeviation) z = _
  rw [ho]
  simp_rw [symFactor_order]
  split_ifs with h
  · obtain ⟨n,hn⟩ := h
    have hm : n∈Finset.range N := Finset.mem_range.mpr (lt_of_not_ge fun h' => hN n h' hn)
    rw [Finset.sum_eq_single n]
    · simp [hn]
    · intro k hk hne
      exact if_neg (fun hk' => hne (symFactor_distinct hk' hn))
    · intro h; exact (h hm).elim
  · push Not at h
    simp [h]

private theorem integer_nonzero_as_signed_succ (k : ℤ) (hk : k≠0) :
    ∃ n : ℕ, (k:ℂ)=((n+1:ℕ):ℂ) ∨ (k:ℂ)= -((n+1:ℕ):ℂ) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (hk rfl).elim
    | succ n => exact ⟨n,Or.inl (by simp)⟩
  | negSucc n => exact ⟨n,Or.inr (by simp [Int.negSucc_eq])⟩

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
theorem symmetricIntegerEntire_order (z : ℂ) :
    analyticOrderAt symmetricIntegerEntire z =
      if ∃ k : ℤ, z=(k:ℂ) then 1 else 0 := by
  classical
  have hd : Differentiable ℂ symmetricIntegerProduct :=
    differentiableOn_univ.mp (normalProduct_holomorphic isOpen_univ
      (fun n => (symDev_entire n).differentiableOn) symDev_normal)
  have ha := (hd.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  change analyticOrderAt ((id : ℂ→ℂ)*symmetricIntegerProduct) z = _
  rw [analyticOrderAt_mul analyticAt_id ha]
  by_cases hz:z=0
  · subst z
    rw [analyticOrderAt_id,ha.analyticOrderAt_eq_zero.mpr (by rw [symProduct_at_zero]; exact one_ne_zero),add_zero]
    exact if_pos ⟨0,by simp⟩ |>.symm
  · rw [(analyticAt_id : AnalyticAt ℂ (id : ℂ→ℂ) z).analyticOrderAt_eq_zero.mpr hz,zero_add,symProduct_order]
    have he : (∃ n : ℕ, 1+symmetricIntegerDeviation n z=0) ↔ ∃ k : ℤ, z=(k:ℂ) := by
      constructor
      · rintro ⟨n,hn⟩
        rcases (symFactor_zero_iff n z).mp hn with h | h
        · exact ⟨((n+1:ℕ):ℤ),by simpa using h⟩
        · exact ⟨-((n+1:ℕ):ℤ),by simpa using h⟩
      · rintro ⟨k,hk⟩
        have hne : k≠0 := by intro h; simp [h] at hk; exact hz hk
        obtain ⟨n,h|h⟩ := integer_nonzero_as_signed_succ k hne
        · exact ⟨n,(symFactor_zero_iff n z).mpr (Or.inl (hk.trans h))⟩
        · exact ⟨n,(symFactor_zero_iff n z).mpr (Or.inr (hk.trans h))⟩
    simp [he]

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
theorem symmetricIntegerEntire_zero_iff (z : ℂ) :
    symmetricIntegerEntire z=0 ↔ ∃ k : ℤ, z=(k:ℂ) := by
  classical
  have ha := (symmetricIntegerProduct_converges.2.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  rw [← ha.analyticOrderAt_ne_zero,symmetricIntegerEntire_order]
  split_ifs <;> simp_all

/-- Math Workspace anchor: h-92e0b13cd1f31944 -/
theorem symmetricIntegerEntire_nonnormalization :
    let V := fun z : ℂ => Complex.exp z*symmetricIntegerEntire z
    Differentiable ℂ V ∧ (∀ z, analyticOrderAt V z=analyticOrderAt symmetricIntegerEntire z) ∧
      deriv V 0=1 ∧ V≠symmetricIntegerEntire := by
  dsimp
  have hD := symmetricIntegerProduct_converges.2
  refine ⟨Complex.differentiable_exp.mul hD,?_,?_,?_⟩
  · intro z
    have ha := (hD.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
    have he : AnalyticAt ℂ Complex.exp z := by fun_prop
    change analyticOrderAt (Complex.exp * symmetricIntegerEntire) z=_
    rw [analyticOrderAt_mul he ha,he.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _),zero_add]
  · have h := (Complex.hasDerivAt_exp (0:ℂ)).mul hD.differentiableAt.hasDerivAt
    have hzero : symmetricIntegerEntire 0=0 := by simp [symmetricIntegerEntire]
    simpa [hzero,symmetricIntegerEntire_derivative_zero] using h.deriv
  · intro he
    have h := congrFun he (1/2:ℂ)
    have hW : symmetricIntegerEntire (1/2)≠0 := by
      intro hzero
      obtain ⟨k,hk⟩ := (symmetricIntegerEntire_zero_iff _).mp hzero
      have hr := congrArg Complex.re hk
      norm_num at hr
      have hi : (2:ℝ)*(k:ℝ)=1 := by linarith
      have hj : 2*k=1 := by exact_mod_cast hi
      omega
    have hexp : Complex.exp (1/2:ℂ)≠1 := by
      intro h'
      have hreal : Real.exp (1/2)=1 := by
        have hh : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by push_cast; rfl
        rw [hh,← Complex.ofReal_exp] at h'
        exact_mod_cast h'
      exact (ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1/2))) hreal
    exact hexp (mul_right_cancel₀ hW (by simpa using h))

end
end MathLibrary.ComplexAnalysis
