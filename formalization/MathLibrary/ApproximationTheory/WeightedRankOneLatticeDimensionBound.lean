import MathLibrary.ApproximationTheory.WeightedRankOneLatticeTelescoping

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeDimensionBound
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeTelescoping
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
def lCBCZetaCoeff (s lam : ℝ) : ℝ := 2*(riemannZeta ((2*(s*lam):ℝ):ℂ)).re

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_A_factor (s γ lam : ℝ) : lCBCA s γ lam=lCBCZetaCoeff s lam*γ^lam := by
  unfold lCBCA lCBCZetaCoeff
  ring

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_zeta_coeff_nonneg {s lam : ℝ} (hs : 1/2<s*lam) : 0≤lCBCZetaCoeff s lam := by
  have H := l_cbc_A_nonneg (γ:=1) (by norm_num) hs
  rw [l_cbc_A_factor,Real.one_rpow,mul_one] at H
  exact H

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_frac_smooth_lower {s0 lam : ℝ} (hs0 : 1/2<s0)
    (hl : 1/(2*s0)<lam) : 0<lam ∧ 1/2<s0*lam := by
  have h2 : 0<2*s0 := by linarith
  have h0 := (one_div_pos.mpr h2).trans hl
  have H := (div_lt_iff₀ h2).mp hl
  refine ⟨h0,?_⟩
  nlinarith

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_A_smooth_mono {s0 s γ lam : ℝ} (hg : 0<γ) (hl : 0<lam)
    (hs0 : 1/2<s0*lam) (hss : s0≤s) : lCBCA s γ lam≤lCBCA s0 γ lam := by
  have hs : 1/2<s*lam := hs0.trans_le (mul_le_mul_of_nonneg_right hss hl.le)
  obtain ⟨h,H⟩:=l_cbc_frac_row_punctured hg hs
  obtain ⟨h0,H0⟩:=l_cbc_frac_row_punctured hg hs0
  rw [←H,←H0]
  apply h.tsum_le_tsum _ h0
  intro k
  have hab : (1:ℝ)≤|(k.val:ℝ)| := by exact_mod_cast Int.one_le_abs k.property
  rw [l_cbc_factor_fractional s hg lam,l_cbc_factor_fractional s0 hg lam,
    l_weighted_inv_nonzero (s*lam) (γ^lam) k.property,l_weighted_inv_nonzero (s0*lam) (γ^lam) k.property]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hg.le lam)
  exact Real.rpow_le_rpow_of_exponent_le hab (by nlinarith [mul_le_mul_of_nonneg_right hss hl.le])

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_A_reference_bound {s0 s γ lam : ℝ} (hg : 0<γ) (hl : 0<lam)
    (hs0 : 1/2<s0*lam) (hss : s0≤s) : lCBCA s γ lam≤lCBCZetaCoeff s0 lam*γ^lam :=
  (l_cbc_A_smooth_mono hg hl hs0 hss).trans_eq (l_cbc_A_factor s0 γ lam)

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
def lCBCSeqPrefix (a : ℕ → ℝ) (d : ℕ) : Fin d → ℝ := fun i=>a i.val

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
def lCBCDimensionExp (s0 : ℝ) (γ : ℕ → ℝ) (lam : ℝ) : ℝ :=
  Real.exp (lCBCZetaCoeff s0 lam*(∑' j,(γ j)^lam))

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_sum_prefix_le {γ : ℕ → ℝ} {lam : ℝ} (hg : ∀ j,0<γ j)
    (hS : Summable (fun j=>(γ j)^lam)) (d : ℕ) :
    (∑ i : Fin d,(γ i.val)^lam)≤∑' j,(γ j)^lam := by
  rw [Fin.sum_univ_eq_sum_range (fun j=>(γ j)^lam)]
  exact hS.sum_le_tsum (Finset.range d) (fun j _=>Real.rpow_nonneg (hg j).le lam)

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_sum_A_bound {s0 : ℝ} {s γ : ℕ → ℝ} {lam : ℝ}
    (hss : ∀ j,s0≤s j) (hg : ∀ j,0<γ j) (hl : 0<lam) (hs0 : 1/2<s0*lam)
    (hS : Summable (fun j=>(γ j)^lam)) (d : ℕ) :
    (∑ i : Fin d,lCBCA (s i.val) (γ i.val) lam)≤lCBCZetaCoeff s0 lam*(∑' j,(γ j)^lam) := by
  calc
    _ ≤ ∑ i : Fin d,lCBCZetaCoeff s0 lam*(γ i.val)^lam :=
      Finset.sum_le_sum (fun i _=>l_cbc_A_reference_bound (hg i.val) hl hs0 (hss i.val))
    _ = lCBCZetaCoeff s0 lam*(∑ i : Fin d,(γ i.val)^lam) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (l_cbc_sum_prefix_le hg hS d) (l_cbc_zeta_coeff_nonneg hs0)

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_dimension_exp_bound {s0 : ℝ} {s γ : ℕ → ℝ} {lam : ℝ}
    (hss : ∀ j,s0≤s j) (hg : ∀ j,0<γ j) (hl : 0<lam) (hs0 : 1/2<s0*lam)
    (hS : Summable (fun j=>(γ j)^lam)) (d : ℕ) :
    lCBCProd (lCBCSeqPrefix s d) (lCBCSeqPrefix γ d) lam≤lCBCDimensionExp s0 γ lam := by
  have hA (i : Fin d) : 0≤lCBCA (s i.val) (γ i.val) lam :=
    l_cbc_A_nonneg (hg i.val) (hs0.trans_le (mul_le_mul_of_nonneg_right (hss i.val) hl.le))
  unfold lCBCProd lCBCSeqPrefix lCBCDimensionExp
  calc
    _ ≤ ∏ i : Fin d,Real.exp (lCBCA (s i.val) (γ i.val) lam) :=
      Finset.prod_le_prod (fun i _=>by linarith [hA i])
        (fun i _=>by simpa only [add_comm] using Real.add_one_le_exp (lCBCA (s i.val) (γ i.val) lam))
    _ = Real.exp (∑ i : Fin d,lCBCA (s i.val) (γ i.val) lam) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (l_cbc_sum_A_bound hss hg hl hs0 hS d)

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_dimension_exp_ge_one {s0 lam : ℝ} {γ : ℕ → ℝ} (hg : ∀ j,0<γ j)
    (hs0 : 1/2<s0*lam) : 1≤lCBCDimensionExp s0 γ lam := by
  unfold lCBCDimensionExp
  rw [←Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonneg (l_cbc_zeta_coeff_nonneg hs0)
    (tsum_nonneg (fun j=>Real.rpow_nonneg (hg j).le lam)))

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
def lCBCDimensionConstant (s0 : ℝ) (γ : ℕ → ℝ) (lam : ℝ) : ℝ :=
  (4*(lCBCDimensionExp s0 γ lam-1))^(1/(2*lam))

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_dimension_constant_nonneg {s0 lam : ℝ} {γ : ℕ → ℝ} (hg : ∀ j,0<γ j)
    (hs0 : 1/2<s0*lam) : 0≤lCBCDimensionConstant s0 γ lam :=
  Real.rpow_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (l_cbc_dimension_exp_ge_one hg hs0))) _

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_dimension_independent_rate {s0 : ℝ} {s γ : ℕ → ℝ} {lam : ℝ}
    (hs0 : 1/2<s0) (hss : ∀ j,s0≤s j) (hg : ∀ j,0<γ j)
    (hl : 1/(2*s0)<lam) (h1 : lam≤1) (hS : Summable (fun j=>(γ j)^lam))
    (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (hd : 0<d) (θ : lTorus d) :
    lWeightedEDet (lCBCSeqPrefix s d) (lCBCSeqPrefix γ d) p
      (lCBCVector p d (lCBCSeqPrefix s d) (lCBCSeqPrefix γ d)) θ≤
        lCBCDimensionConstant s0 γ lam*(p:ℝ)^(-(1/(2*lam))) := by
  obtain ⟨h0,hsm0⟩:=l_cbc_frac_smooth_lower hs0 hl
  let sv := lCBCSeqPrefix s d
  let gv := lCBCSeqPrefix γ d
  have hsv : ∀ i,1/2<sv i := fun i=>hs0.trans_le (hss i.val)
  have hgv : ∀ i,0<gv i := fun i=>hg i.val
  have hsm : ∀ i,1/2<sv i*lam := fun i=>hsm0.trans_le (mul_le_mul_of_nonneg_right (hss i.val) h0.le)
  obtain ⟨i,hi⟩:=(l_prime_min_spec hd sv).1
  have hmin : s0≤lPrimeMinSmooth hd sv := (show s0≤sv i from hss i.val).trans_eq hi
  have hml : 1/(2*lPrimeMinSmooth hd sv)<lam :=
    (one_div_le_one_div_of_le (by linarith : 0<2*s0) (by linarith : 2*s0≤2*lPrimeMinSmooth hd sv)).trans_lt hl
  have H := l_cbc_fixed_dimension_rate (p:=p) hd hsv hgv hml h1 θ
  have hB : lCBCProd sv gv lam≤lCBCDimensionExp s0 γ lam := l_cbc_dimension_exp_bound hss hg h0 hsm0 hS d
  have hP : 0≤lCBCProd sv gv lam-1 := sub_nonneg.mpr (l_cbc_prod_ge_one hgv hsm)
  refine H.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  unfold lCBCDimensionConstant
  exact Real.rpow_le_rpow (mul_nonneg (by norm_num) hP)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hB 1) (by norm_num))
    (div_nonneg (by norm_num) (mul_nonneg (by norm_num) h0.le))

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_near_threshold_exponent {s0 : ℝ} {γ : ℕ → ℝ} (hs0 : 1/2<s0)
    (hnear : ∀ δ : ℝ,0<δ → ∃ lam : ℝ,1/(2*s0)<lam ∧ lam≤1 ∧ lam<1/(2*s0)+δ ∧
      Summable (fun j=>(γ j)^lam)) (eps : ℝ) (heps : 0<eps) :
    ∃ lam : ℝ,1/(2*s0)<lam ∧ lam≤1 ∧ s0-eps<1/(2*lam) ∧ Summable (fun j=>(γ j)^lam) := by
  let b := max (1/2:ℝ) (s0-eps)
  have hb : b<s0 := max_lt hs0 (sub_lt_self _ heps)
  have hb0 : 0<2*b := by have H : 1/2≤b := le_max_left _ _; linarith
  have hlt : 1/(2*s0)<1/(2*b) := one_div_lt_one_div_of_lt hb0 (by linarith)
  obtain ⟨lam,hl,h1,hclose,hS⟩:=hnear (1/(2*b)-1/(2*s0)) (sub_pos.mpr hlt)
  have hlb : lam<1/(2*b) := by linarith
  have h0 := (l_cbc_frac_smooth_lower hs0 hl).1
  have hprod := (lt_div_iff₀ hb0).mp hlb
  have hE : b<1/(2*lam) := (lt_div_iff₀ (by linarith : 0<2*lam)).mpr (by nlinarith)
  exact ⟨lam,hl,h1,(le_max_right (1/2:ℝ) (s0-eps)).trans_lt hE,hS⟩

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_uniform_near_optimal {s0 : ℝ} {s γ : ℕ → ℝ} (hs0 : 1/2<s0)
    (hss : ∀ j,s0≤s j) (hg : ∀ j,0<γ j)
    (hnear : ∀ δ : ℝ,0<δ → ∃ lam : ℝ,1/(2*s0)<lam ∧ lam≤1 ∧ lam<1/(2*s0)+δ ∧
      Summable (fun j=>(γ j)^lam)) (eps : ℝ) (heps : 0<eps) :
    ∃ lam : ℝ,1/(2*s0)<lam ∧ lam≤1 ∧ s0-eps<1/(2*lam) ∧
      Summable (fun j=>(γ j)^lam) ∧ 0≤lCBCDimensionConstant s0 γ lam ∧
      ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (_ : 0<d) (θ : lTorus d),
        lWeightedEDet (lCBCSeqPrefix s d) (lCBCSeqPrefix γ d) p
          (lCBCVector p d (lCBCSeqPrefix s d) (lCBCSeqPrefix γ d)) θ≤
          lCBCDimensionConstant s0 γ lam*(p:ℝ)^(-s0+eps) := by
  obtain ⟨lam,hl,h1,hE,hS⟩:=l_cbc_near_threshold_exponent hs0 hnear eps heps
  have hC := l_cbc_dimension_constant_nonneg hg (l_cbc_frac_smooth_lower hs0 hl).2
  refine ⟨lam,hl,h1,hE,hS,hC,?_⟩
  intro p hp d hd θ
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp.out.one_lt.le
  have hpw : (p:ℝ)^(-(1/(2*lam)))≤(p:ℝ)^(-s0+eps) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  exact (l_cbc_dimension_independent_rate hs0 hss hg hl h1 hS p d hd θ).trans (mul_le_mul_of_nonneg_left hpw hC)

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_unweighted_axis_value {d p : ℕ} (hp : 0<p) (s : ℝ) (i : Fin d) :
    lWeightedInvWeight (fun _ : Fin d=>s) (fun _=>1) (Pi.single i (p:ℤ))=(p:ℝ)^(-(2*s)) := by
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne'
  unfold lWeightedInvWeight
  rw [Finset.prod_eq_single i,Pi.single_eq_same,l_weighted_inv_nonzero s 1 hp0]
  · simp [abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ)≤p)]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,l_weighted_inv_zero]
  · simp

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_unweighted_mass_lower {d p : ℕ} (hp : 0<p) {s : ℝ} (hs : 1/2<s) (z : lFrequency d) :
    (d:ℝ)*(p:ℝ)^(-(2*s))≤lWeightedDetMass (fun _ : Fin d=>s) (fun _=>1) p z := by
  let D := ↥(lDualNonzero p z)
  let a : Fin d → D := fun i=>⟨Pi.single i (p:ℤ),l_det_axis_mem hp z i⟩
  have hinj : Function.Injective a := by
    intro i j h
    by_contra hne
    have H := congrArg (fun k : D=>k.val i) h
    change (Pi.single i (p:ℤ) : lFrequency d) i=(Pi.single j (p:ℤ) : lFrequency d) i at H
    rw [Pi.single_eq_same,Pi.single_eq_of_ne hne] at H
    exact (show (p:ℤ)≠0 by exact_mod_cast hp.ne') H
  let e : Fin d ↪ D := ⟨a,hinj⟩
  let F := (Finset.univ : Finset (Fin d)).map e
  let W := lWeightedInvWeight (fun _ : Fin d=>s) (fun _=>1)
  have H := (l_weighted_det_mass_summable (s:=fun _ : Fin d=>s) (γ:=fun _=>1)
    (fun _=>hs) (fun _=>by norm_num) p z).sum_le_tsum F
      (fun k _=>(l_weighted_product_pos (fun _ : Fin d=>s) (γ:=fun _=>1) (fun _=>by norm_num) k.val).le)
  calc
    _ = ∑ i : Fin d,W (a i).val := by
      simp_rw [show ∀ i : Fin d,W (a i).val=(p:ℝ)^(-(2*s)) from fun i=>l_cbc_unweighted_axis_value hp s i]
      simp [nsmul_eq_mul]
    _ = ∑ k∈F,W k.val := by unfold F; rw [Finset.sum_map]; rfl
    _ ≤ _ := H

/-- Math Workspace anchor: h-07ae5fe55dc1b3bf -/
theorem l_cbc_unweighted_no_uniform_bound {s : ℝ} (hs : 1/2<s) (C : ℝ) :
    ∃ d : ℕ,0<d ∧ ∀ (z : lFrequency d) (θ : lTorus d),
      C<lWeightedEDet (fun _ : Fin d=>s) (fun _=>1) 2 z θ := by
  have ha : 0<(2:ℝ)^(-(2*s)) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨d,hD⟩:=exists_nat_gt (C^2/((2:ℝ)^(-(2*s))))
  have hd : 0<d := by
    have H : (0:ℝ)<d := (div_nonneg (sq_nonneg C) ha.le).trans_lt hD
    exact_mod_cast H
  refine ⟨d,hd,?_⟩
  intro z θ
  have hLo := l_cbc_unweighted_mass_lower (p:=2) (by norm_num) hs z
  have hE := l_weighted_det_exact_square hd (s:=fun _ : Fin d=>s) (γ:=fun _=>1)
    (fun _=>hs) (fun _=>by norm_num) (N:=2) (by norm_num) z θ
  have hSq : C^2<(lWeightedEDet (fun _ : Fin d=>s) (fun _=>1) 2 z θ)^2 := by
    rw [hE.2.1]
    exact ((div_lt_iff₀ ha).mp hD).trans_le hLo
  have hn : 0≤lWeightedEDet (fun _ : Fin d=>s) (fun _=>1) 2 z θ := hE.1.symm ▸ Real.sqrt_nonneg _
  by_contra! h
  exact hSq.not_ge ((sq_le_sq₀ hn (hn.trans h)).mpr h)

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeDimensionBound
