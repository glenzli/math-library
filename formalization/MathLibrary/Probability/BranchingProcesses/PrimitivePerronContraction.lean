import MathLibrary.LinearAlgebra.PerronFrobenius

open Filter Topology Matrix Finset
open scoped Matrix BigOperators ENNReal Matrix.Norms.Operator

namespace MathLibrary.Probability.BranchingProcesses
open MathLibrary.LinearAlgebra.PerronFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The positive power of a primitive normalized matrix gives a strict
spectral contraction for the residual of the *original* matrix. -/
theorem primitive_perron_residual_radius_lt_one {A : Matrix ι ι ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = ρ • v) (hwA : w ᵥ* A = ρ • w)
    (hpair : w ⬝ᵥ v = 1)
    (hprim : ∃ r : ℕ, 0 < r ∧ ∀ i j, 0 < (A ^ r) i j) :
    spectralRadius ℂ ((ρ⁻¹ • A - Matrix.vecMulVec v w).map Complex.ofReal) < 1 := by
  obtain ⟨r,hr,hAr⟩ := hprim
  let B := ρ⁻¹ • A
  let J := Matrix.vecMulVec v w
  let Q := B - J
  have hBv : B *ᵥ v = v := by
    dsimp only [B]
    rw [Matrix.smul_mulVec,hAv,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
  have hwB : w ᵥ* B = w := by
    dsimp only [B]
    rw [Matrix.vecMul_smul,hwA,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
  have hBrv (n : ℕ) : B ^ n *ᵥ v = v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← Matrix.mulVec_mulVec,hBv,ih]
  have hwBr (n : ℕ) : w ᵥ* B ^ n = w := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← Matrix.vecMul_vecMul,ih,hwB]
  have hBpos : ∀ i j,0 < (B ^ r) i j := by
    intro i j
    dsimp only [B]
    rw [smul_pow,Matrix.smul_apply,smul_eq_mul]
    exact mul_pos (pow_pos (inv_pos.mpr hρ) _) (hAr i j)
  have hp := (perron_residual_spectral_radius (A:=B ^ r) hBpos
    (r:=1) zero_lt_one hv (by simpa using hBrv r) (by simpa using hwBr r) hpair)
  have hblock : spectralRadius ℂ ((B ^ r - J).map Complex.ofReal) < 1 := by
    exact (by simpa [J] using hp.1 : spectralRadius ℂ ((B ^ r - J).map Complex.ofReal) =
      perron_gap_ratio (B ^ r) 1) ▸ hp.2
  have hx : B ^ r - J = Q ^ r := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have he := perron_power_decomposition hρ.ne' hAv hwA hpair n
    rw [← smul_pow] at he
    change B ^ (n+1) = J+Q^(n+1) at he
    rw [he,add_sub_cancel_left]
  rw [hx] at hblock
  have hmap : (Q ^ r).map Complex.ofReal = (Q.map Complex.ofReal)^r := by
    exact map_pow (Complex.ofRealHom.mapMatrix (m:=ι)) Q r
  rw [hmap] at hblock
  have hpow := (spectrum.spectralRadius_pow_le (𝕜:=ℂ) (Q.map Complex.ofReal) r hr.ne').trans_lt hblock
  change spectralRadius ℂ (Q.map Complex.ofReal) < 1
  by_contra! hbad
  exact (not_lt_of_ge (one_le_pow₀ hbad)) hpow

/-- Primitive Perron matrices contract geometrically in every fixed
finite-dimensional matrix seminorm (and hence every matrix norm).
The arbitrary primitive positive power is handled using the existing
strictly-positive Perron theorem; no mixing assumption is added. -/
theorem primitive_perron_geometric_seminorm {A : Matrix ι ι ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = ρ • v) (hwA : w ᵥ* A = ρ • w)
    (hpair : w ⬝ᵥ v = 1)
    (hprim : ∃ r : ℕ, 0 < r ∧ ∀ i j, 0 < (A ^ r) i j)
    (S : Seminorm ℝ (Matrix ι ι ℝ)) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ η < 1 ∧ ∀ n : ℕ,
      S (ρ⁻¹ ^ n • A ^ n - Matrix.vecMulVec v w) ≤ C * η ^ n := by
  classical
  let Q := ρ⁻¹ • A - Matrix.vecMulVec v w
  let T := Q.map Complex.ofReal
  let E := fun n : ℕ => ρ⁻¹ ^ n • A ^ n - Matrix.vecMulVec v w
  have hrad : spectralRadius ℂ T < 1 :=
    primitive_perron_residual_radius_lt_one hρ hv hAv hwA hpair hprim
  have htop : spectralRadius ℂ T ≠ ∞ := ne_top_of_lt hrad
  have hrad' : (spectralRadius ℂ T).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal htop (by simp : (1:ℝ≥0∞) ≠ ∞)).mpr hrad
  obtain ⟨η,hη, hη1⟩ := exists_between hrad'
  have hη0 : 0 < η := ENNReal.toReal_nonneg.trans_lt hη
  have hθ : spectralRadius ℂ T < ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hη0).mpr hη
  have hg := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T).eventually (gt_mem_nhds hθ)
  have hN : ∀ᶠ k : ℕ in atTop, ‖T^k‖ ≤ η^k := by
    filter_upwards [hg,eventually_gt_atTop (0:ℕ)] with k hk hk₀
    have hk' : ‖T^k‖ ^ (1 / (k:ℝ)) < η := (ENNReal.ofReal_lt_ofReal_iff hη0).mp hk
    have hkp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk₀
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk' hkp
    rw [← Real.rpow_mul (norm_nonneg _),one_div_mul_cancel hkp.ne',Real.rpow_one,Real.rpow_natCast] at hp
    exact hp.le
  have hentries : ∀ᶠ k : ℕ in atTop, ∀ i j, ‖E k i j‖ ≤ η^k := by
    filter_upwards [hN,eventually_gt_atTop (0:ℕ)] with k hk hk₀ i j
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
    have he := perron_power_decomposition hρ.ne' hAv hwA hpair n
    have hE : E (n+1) = Q^(n+1) := by
      dsimp only [E,Q]
      rw [he,add_sub_cancel_left]
    have hmap : T^(n+1) = (Q^(n+1)).map Complex.ofReal := by
      exact (map_pow (Complex.ofRealHom.mapMatrix (m:=ι)) Q _).symm
    have hnorm : ‖(T^(n+1)) i j‖ ≤ ‖T^(n+1)‖ := by
      change (‖(T^(n+1)) i j‖₊ : ℝ) ≤ ‖T^(n+1)‖
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.single_le_sum (fun k _ => zero_le ‖(T^(n+1)) i k‖₊) (mem_univ j)).trans
        (Finset.le_sup (f := fun i => ∑ j,‖(T^(n+1)) i j‖₊) (mem_univ i))
    rw [hE]
    exact (by simpa [hmap,Complex.norm_real] using hnorm : ‖(Q^(n+1)) i j‖ ≤ ‖T^(n+1)‖).trans hk
  let C₀ := ∑ i : ι, ∑ j : ι, S (Matrix.single i j 1)
  have hC₀ : 0 ≤ C₀ := sum_nonneg fun i _=>sum_nonneg fun j _=>apply_nonneg S _
  have hlarge : ∀ᶠ k : ℕ in atTop, S (E k) ≤ C₀ * η^k := by
    filter_upwards [hentries] with k hk
    calc
      S (E k) = S (∑ i,∑ j, Matrix.single i j (E k i j)) :=
        congrArg S (Matrix.matrix_eq_sum_single (E k))
      _ ≤ ∑ i,∑ j,S (Matrix.single i j (E k i j)) :=
        (Finset.le_sum_of_subadditive S (map_zero S).le (map_add_le_add S) _ _).trans
          (sum_le_sum fun i _=>Finset.le_sum_of_subadditive S (map_zero S).le (map_add_le_add S) _ _)
      _ ≤ ∑ i, ∑ j, η^k * S (Matrix.single i j 1) := by
        refine sum_le_sum fun i _=>sum_le_sum fun j _=>?_
        rw [show Matrix.single i j (E k i j) = (E k i j) • Matrix.single i j 1 by
          rw [Matrix.smul_single,smul_eq_mul,mul_one],map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hk i j) (apply_nonneg S _)
      _ = C₀ * η^k := by simp only [← mul_sum,C₀];rw [mul_comm]
  obtain ⟨N,hN⟩ := eventually_atTop.1 hlarge
  let C₁ := ∑ n ∈ range N,S (E n)/η^n
  have hC₁ : 0 ≤ C₁ := sum_nonneg fun n _=>div_nonneg (apply_nonneg S _) (pow_nonneg hη0.le _)
  refine ⟨C₀+C₁,η,add_nonneg hC₀ hC₁,hη0,hη1,fun n=>?_⟩
  change S (E n) ≤ (C₀+C₁)*η^n
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) (pow_nonneg hη0.le _))
  · have hs : S (E n)/η^n ≤ C₁ := Finset.single_le_sum (f:=fun k=>S (E k)/η^k)
      (fun k _=>div_nonneg (apply_nonneg S _) (pow_nonneg hη0.le _))
      (mem_range.mpr (lt_of_not_ge hn))
    exact ((div_le_iff₀ (pow_pos hη0 _)).mp hs).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) (pow_nonneg hη0.le _))

/-- A single geometric bound simultaneously controls every coordinate
of the normalized primitive mean matrix. -/
theorem primitive_perron_geometric_entries {A : Matrix ι ι ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = ρ • v) (hwA : w ᵥ* A = ρ • w)
    (hpair : w ⬝ᵥ v = 1)
    (hprim : ∃ r : ℕ, 0 < r ∧ ∀ i j, 0 < (A ^ r) i j) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ η < 1 ∧ ∀ (n : ℕ) i j,
      ‖(ρ⁻¹ ^ n • A ^ n - Matrix.vecMulVec v w) i j‖ ≤ C * η ^ n := by
  obtain ⟨C,η,hC,hη,hη1,hb⟩ := primitive_perron_geometric_seminorm hρ hv hAv hwA hpair hprim
    (normSeminorm ℝ (Matrix ι ι ℝ))
  refine ⟨C,η,hC,hη,hη1,fun n i j=>?_⟩
  let E := ρ⁻¹ ^ n • A ^ n - Matrix.vecMulVec v w
  have he : ‖E i j‖ ≤ ‖E‖ := by
    change (‖E i j‖₊ : ℝ) ≤ ‖E‖
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast (Finset.single_le_sum (fun k _=>zero_le ‖E i k‖₊) (mem_univ j)).trans
      (Finset.le_sup (f:=fun i=>∑ j,‖E i j‖₊) (mem_univ i))
  exact he.trans (hb n)

end MathLibrary.Probability.BranchingProcesses
