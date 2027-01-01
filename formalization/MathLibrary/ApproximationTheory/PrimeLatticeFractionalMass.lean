import MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower

namespace MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
def lFracA (r : ℝ) : ℝ := 2*(riemannZeta ((2*r : ℝ) : ℂ)).re

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
def lFracS {d : ℕ} (s : Fin d → ℝ) (lam : ℝ) : ℝ :=
  ∑' k : {k : lFrequency d // k≠0},(lWeight s k)^(-lam)

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
abbrev lFracDivisible (p d : ℕ) :=
  {k : lFrequency d // k≠0 ∧ ∀ i,(p:ℤ)∣k i}

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
def lFracT {d : ℕ} (p : ℕ) (s : Fin d → ℝ) (lam : ℝ) : ℝ :=
  ∑' k : lFracDivisible p d,(lWeight s k)^(-lam)

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
def lFracScale {d : ℕ} (p : ℕ) (k : lFrequency d) : lFrequency d :=
  fun i => (p:ℤ)*k i

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_scale_zero {d : ℕ} (p : ℕ) : lFracScale p (0:lFrequency d)=0 := by
  funext i
  simp [lFracScale]

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_scale_nonzero {d p : ℕ} (hp : 0<p) {k : lFrequency d} (hk : k≠0) :
    lFracScale p k≠0 := by
  intro H
  apply hk
  funext i
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  have hi : (p:ℤ)*k i=0 := by
    simpa only [lFracScale,Pi.zero_apply] using congrFun H i
  exact (mul_eq_zero.mp hi).resolve_left hp0

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
def lFracScaleMap {d p : ℕ} (hp : 0<p) (k : {k : lFrequency d // k≠0}) :
    lFracDivisible p d :=
  ⟨lFracScale p k.val,l_frac_scale_nonzero hp k.property,fun i=>⟨k.val i,rfl⟩⟩

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_scale_bijective {d p : ℕ} (hp : 0<p) :
    Function.Bijective (lFracScaleMap (d:=d) hp) := by
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  constructor
  · intro a b h
    apply Subtype.ext
    funext i
    apply mul_left_cancel₀ hp0
    exact congrArg (fun k : lFracDivisible p d=>k.val i) h
  · intro k
    choose m hm using k.property.2
    have hm0 : m≠0 := by
      intro h
      apply k.property.1
      funext i
      rw [hm i,h,Pi.zero_apply,mul_zero]
    refine ⟨⟨m,hm0⟩,Subtype.ext ?_⟩
    funext i
    exact (hm i).symm

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
def lFracScaleEquiv {d p : ℕ} (hp : 0<p) :
    {k : lFrequency d // k≠0} ≃ lFracDivisible p d :=
  Equiv.ofBijective (lFracScaleMap hp) (l_frac_scale_bijective hp)

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_T_reindex {d p : ℕ} (hp : 0<p) (s : Fin d → ℝ) (lam : ℝ) :
    lFracT p s lam=∑' k : {k : lFrequency d // k≠0},(lWeight s (lFracScale p k.val))^(-lam) := by
  let e := lFracScaleEquiv (d:=d) hp
  unfold lFracT
  calc
    _ = ∑' k : {k : lFrequency d // k≠0},(lWeight s (e k).val)^(-lam) := (e.tsum_eq _).symm
    _ = _ := rfl

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_tsum_nonzero {ι : Type*} [Zero ι] (f : ι → ℝ) (hf : Summable f) :
    (∑' k : {k : ι // k≠0},f k)=(∑' k,f k)-f 0 := by
  have H := hf.tsum_eq_add_tsum_ite 0
  calc
    _ = ∑' k : ι,({k : ι | k≠0} : Set ι).indicator f k := tsum_subtype {k : ι | k≠0} f
    _ = ∑' k : ι,if k=0 then 0 else f k := by
      apply tsum_congr
      intro k
      by_cases hk : k=0 <;> simp [Set.indicator,hk]
    _ = _ := by linarith

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_S_summable {d : ℕ} (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    Summable (fun k : {k : lFrequency d // k≠0}=>(lWeight s k)^(-lam)) :=
  (l_frac_weight_summable hd hs hl).subtype {k : lFrequency d | k≠0}

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_T_summable {d p : ℕ} (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    Summable (fun k : lFracDivisible p d=>(lWeight s k)^(-lam)) :=
  (l_frac_weight_summable hd hs hl).subtype {k : lFrequency d | k≠0 ∧ ∀ i,(p:ℤ)∣k i}

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_S_exact {d : ℕ} (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    lFracS s lam= (∏ i, (1+lFracA (s i*lam)))-1 := by
  have H := (l_inv_weight_sum (fun i=>s i*lam) (l_frac_smooth_pos hd hs hl).2).2
  have hf := l_frac_weight_summable hd hs hl
  calc
    _ = (∑' k : lFrequency d,(lWeight s k)^(-lam))-(lWeight s 0)^(-lam) :=
      l_frac_tsum_nonzero (fun k : lFrequency d=>(lWeight s k)^(-lam)) hf
    _ = (∑' k : lFrequency d,(lWeight (fun i=>s i*lam) k)⁻¹)-1 := by
      simp_rw [l_frac_weight_inv,l_weight_zero,inv_one]
    _ = _ := congrArg (fun x : ℝ=>x-1) H

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_factor_scale_nonzero (r : ℝ) {p : ℕ} (hp : 0<p) {m : ℤ} (hm : m≠0) :
    lFactorInv r ((p:ℤ)*m)=(p:ℝ)^(-(2*r))*lFactorInv r m := by
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  rw [l_factorInv_nonzero r (mul_ne_zero hp0 hm),l_factorInv_nonzero r hm]
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ)≤p)]
  exact Real.mul_rpow (Nat.cast_nonneg p) (abs_nonneg _)

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_factor_scale_sum {r : ℝ} (hr : 1/2<r) {p : ℕ} (hp : 0<p) :
    Summable (fun m : ℤ=>lFactorInv r ((p:ℤ)*m)) ∧
      (∑' m : ℤ,lFactorInv r ((p:ℤ)*m))=1+lFracA r*(p:ℝ)^(-(2*r)) := by
  let C := (p:ℝ)^(-(2*r))
  have he (m : ℤ) : lFactorInv r ((p:ℤ)*m)=C*lFactorInv r m+(if m=0 then 1-C else 0) := by
    by_cases hm : m=0
    · subst m
      rw [mul_zero,l_factorInv_zero,if_pos rfl,mul_one]
      ring
    · rw [l_frac_factor_scale_nonzero r hp hm,if_neg hm,add_zero]
  have H1 := (l_factorInv_summable hr).mul_left C
  have H2 := hasSum_ite_eq (0:ℤ) (1-C)
  refine ⟨(H1.add H2.summable).congr (fun m=>(he m).symm),?_⟩
  calc
    _ = ∑' m : ℤ,(C*lFactorInv r m+(if m=0 then 1-C else 0)) := tsum_congr he
    _ = (∑' m : ℤ,C*lFactorInv r m)+(∑' m : ℤ,if m=0 then 1-C else 0) :=
      H1.tsum_add H2.summable
    _ = _ := by
      rw [tsum_mul_left,l_factorInv_tsum hr,H2.tsum_eq]
      unfold lFracA C
      ring

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_scaled_full_sum {d p : ℕ} (hp : 0<p) (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    Summable (fun k : lFrequency d=>(lWeight s (lFracScale p k))^(-lam)) ∧
      (∑' k : lFrequency d,(lWeight s (lFracScale p k))^(-lam))=
        ∏ i,(1+lFracA (s i*lam)*(p:ℝ)^(-(2*(s i*lam)))) := by
  let f := fun (i : Fin d) (m : ℤ)=>lFactorInv (s i*lam) ((p:ℤ)*m)
  have hsm := (l_frac_smooth_pos hd hs hl).2
  obtain ⟨h,H⟩:=l_finite_product_sum d f
    (fun i m=>inv_nonneg.mpr (l_factor_nonneg _ _)) (fun i=>(l_frac_factor_scale_sum (hsm i) hp).1)
  have he (k : lFrequency d) : (lWeight s (lFracScale p k))^(-lam)=∏ i,f i (k i) := by
    simp only [l_frac_weight_inv,l_inv_product,lFracScale,f]
  refine ⟨h.congr (fun k=>(he k).symm),?_⟩
  calc
    _ = ∑' k : lFrequency d,∏ i,f i (k i) := tsum_congr he
    _ = ∏ i,∑' m : ℤ,f i m := H
    _ = _ := Finset.prod_congr rfl (fun i _=>(l_frac_factor_scale_sum (hsm i) hp).2)

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_T_exact {d p : ℕ} (hp : 0<p) (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    lFracT p s lam=(∏ i,(1+lFracA (s i*lam)*(p:ℝ)^(-(2*(s i*lam)))))-1 := by
  obtain ⟨h,H⟩:=l_frac_scaled_full_sum hp hd hs hl
  calc
    _ = ∑' k : {k : lFrequency d // k≠0},(lWeight s (lFracScale p k.val))^(-lam) :=
      l_frac_T_reindex hp s lam
    _ = (∑' k : lFrequency d,(lWeight s (lFracScale p k))^(-lam))-
      (lWeight s (lFracScale p 0))^(-lam) :=
      l_frac_tsum_nonzero (fun k : lFrequency d=>(lWeight s (lFracScale p k))^(-lam)) h
    _ = _ := by rw [H,l_frac_scale_zero,l_weight_zero,Real.one_rpow]

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_scale_weight_bound {d p : ℕ} (hp : 0<p) (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    {k : lFrequency d} (hk : k≠0) :
    (lWeight s (lFracScale p k))^(-lam)≤
      (p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam))*(lWeight s k)^(-lam) := by
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  obtain ⟨hl0,hsm⟩:=l_frac_smooth_pos hd hs hl
  let cap := (p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam))
  let f := fun i : Fin d=>if k i=0 then (1:ℝ) else (p:ℝ)^(-(2*(s i*lam)))
  have hn (i : Fin d) : 0≤f i := by
    by_cases h : k i=0
    · simp [f,h]
    · change 0≤(if k i=0 then (1:ℝ) else (p:ℝ)^(-(2*(s i*lam))))
      rw [if_neg h]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle (i : Fin d) : f i≤1 := by
    by_cases h : k i=0
    · simp [f,h]
    · change (if k i=0 then (1:ℝ) else (p:ℝ)^(-(2*(s i*lam))))≤1
      rw [if_neg h]
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hp1 (show -(2*(s i*lam))≤0 by linarith [hsm i])
  have hne : ∃ j, k j≠0 := by
    by_contra h
    apply hk
    funext i
    by_contra hi
    exact h ⟨i,hi⟩
  obtain ⟨j,hj⟩:=hne
  have hfj : f j≤cap := by
    change (if k j=0 then (1:ℝ) else (p:ℝ)^(-(2*(s j*lam))))≤cap
    rw [if_neg hj]
    have hmul := mul_le_mul_of_nonneg_right ((l_prime_min_spec hd s).2 j) hl0.le
    exact Real.rpow_le_rpow_of_exponent_le hp1 (show -(2*(s j*lam))≤-(2*lPrimeMinSmooth hd s*lam) by nlinarith)
  let g := fun i : Fin d=>if i=j then cap else 1
  have hg : (∏ i,g i)=cap := by
    rw [Finset.prod_eq_single j]
    · simp [g]
    · intro i _ hi
      simp [g,hi]
    · simp
  have hprod : (∏ i,f i)≤cap := by
    rw [←hg]
    apply Finset.prod_le_prod (fun i _=>hn i)
    intro i _
    by_cases hi : i=j
    · subst i
      simpa [g] using hfj
    · simpa [g,hi] using hle i
  have he (i : Fin d) : lFactorInv (s i*lam) ((p:ℤ)*k i)=f i*lFactorInv (s i*lam) (k i) := by
    by_cases h : k i=0
    · simp [h,f,l_factorInv_zero]
    · change lFactorInv (s i*lam) ((p:ℤ)*k i)=
        (if k i=0 then (1:ℝ) else (p:ℝ)^(-(2*(s i*lam))))*lFactorInv (s i*lam) (k i)
      rw [l_frac_factor_scale_nonzero (s i*lam) hp h,if_neg h]
  simp_rw [l_frac_weight_inv,l_inv_product]
  change (∏ i,lFactorInv (s i*lam) ((p:ℤ)*k i))≤cap*(∏ i,lFactorInv (s i*lam) (k i))
  calc
    _ = ∏ i,f i*lFactorInv (s i*lam) (k i) := Finset.prod_congr rfl (fun i _=>he i)
    _ = (∏ i,f i)*(∏ i,lFactorInv (s i*lam) (k i)) := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod
      (Finset.prod_nonneg (fun i _=>inv_nonneg.mpr (l_factor_nonneg _ _)))

/-- Math Workspace anchor: h-9b9d675a6c89eedf -/
theorem l_frac_T_bound {d p : ℕ} (hp : 0<p) (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    lFracT p s lam≤(p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam))*lFracS s lam := by
  let C := (p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam))
  have h : Summable (fun k : {k : lFrequency d // k≠0}=>(lWeight s (lFracScale p k.val))^(-lam)) :=
    (l_frac_scaled_full_sum hp hd hs hl).1.subtype {k : lFrequency d | k≠0}
  have hS := l_frac_S_summable hd hs hl
  calc
    _ = ∑' k : {k : lFrequency d // k≠0},(lWeight s (lFracScale p k.val))^(-lam) :=
      l_frac_T_reindex hp s lam
    _ ≤ ∑' k : {k : lFrequency d // k≠0},C*(lWeight s k)^(-lam) :=
      h.tsum_le_tsum (fun k=>l_frac_scale_weight_bound hp hd hs hl k.property) (hS.mul_left C)
    _ = _ := tsum_mul_left

end
end MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
