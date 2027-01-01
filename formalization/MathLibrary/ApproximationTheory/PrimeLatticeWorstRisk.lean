import MathLibrary.ApproximationTheory.PrimeLatticeJointRisk
import MathLibrary.ApproximationTheory.RankOneLatticeRMS

namespace MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeJointRisk
open MathLibrary.ApproximationTheory.RankOneLatticeRMS
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_min_index {d : ℕ} (hd : 0<d) (s : Fin d → ℝ) :
    ∃ j, ∀ i, s j≤s i := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ s hne
  exact ⟨j,fun i=>hj i (Finset.mem_univ _)⟩

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
def lPrimeMinSmooth {d : ℕ} (hd : 0<d) (s : Fin d → ℝ) : ℝ :=
  s (Classical.choose (l_prime_min_index hd s))

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_min_spec {d : ℕ} (hd : 0<d) (s : Fin d → ℝ) :
    (∃ j, s j=lPrimeMinSmooth hd s) ∧ ∀ i, lPrimeMinSmooth hd s≤s i :=
  ⟨⟨Classical.choose (l_prime_min_index hd s),rfl⟩,
    Classical.choose_spec (l_prime_min_index hd s)⟩

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_min_gt_half {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) : 1/2<lPrimeMinSmooth hd s := by
  obtain ⟨j,hj⟩:= (l_prime_min_spec hd s).1
  rw [←hj]
  exact hs j

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_axis_nonzero {d : ℕ} (i : Fin d) {a : ℤ} (ha : a≠0) :
    (Pi.single i a : lFrequency d)≠0 := by
  intro h
  apply ha
  simpa only [Pi.single_eq_same,Pi.zero_apply] using congrFun h i

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_axis_weight {d : ℕ} (s : Fin d → ℝ) (i : Fin d) (a : ℤ) :
    lWeight s (Pi.single i a)=lFactor (s i) a := by
  unfold lWeight
  rw [Finset.prod_eq_single i,Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,lFactor]
  · simp

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_unit_axis_prob {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) (i : Fin d) :
    lPrimeCollisionProbability (p:=p) hd (Pi.single i (1:ℤ))=lPrimeQ p d := by
  have Hnot : ¬∀ j,(p:ℤ)∣(Pi.single i (1:ℤ) : lFrequency d) j := by
    intro H
    have hdv : (p:ℤ)∣(1:ℤ) := by simpa only [Pi.single_eq_same] using H i
    have hz : (1:ZMod p)=0 := by
      simpa only [Int.cast_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd (1:ℤ) p).mpr hdv
    exact one_ne_zero hz
  rw [l_prime_collision_probability,if_neg Hnot]

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_scaled_axis_prob {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) (i : Fin d) :
    lPrimeCollisionProbability (p:=p) hd (Pi.single i (p:ℤ))=1 := by
  have H : ∀ j,(p:ℤ)∣(Pi.single i (p:ℤ) : lFrequency d) j := by
    intro j
    by_cases h : j=i
    · subst j
      simp
    · rw [Pi.single_eq_of_ne h]
      exact dvd_zero _
  rw [l_prime_collision_probability,if_pos H]

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_unit_axis_inv {d : ℕ} (s : Fin d → ℝ) (i : Fin d) :
    (lWeight s (Pi.single i (1:ℤ)))⁻¹=1 := by
  rw [l_prime_axis_weight]
  simp [lFactor]

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_scaled_axis_inv {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    (s : Fin d → ℝ) (i : Fin d) :
    (lWeight s (Pi.single i (p:ℤ)))⁻¹=(p:ℝ)^(-(2*s i)) := by
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp.out.one_lt.le
  rw [l_prime_axis_weight,lFactor,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),
    max_eq_right hp1,Real.rpow_neg (Nat.cast_nonneg p)]

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_divisible_inv_bound {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {k : lFrequency d}
    (hk : k≠0) (hdiv : ∀ i,(p:ℤ)∣k i) :
    (lWeight s k)⁻¹≤(p:ℝ)^(-(2*lPrimeMinSmooth hd s)) := by
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp.out.one_lt.le
  have hcoord : ∃ i, k i≠0 := by
    by_contra h
    apply hk
    funext i
    by_contra hi
    exact h ⟨i,hi⟩
  obtain ⟨i,hi⟩:=hcoord
  obtain ⟨a,ha⟩:=hdiv i
  have ha0 : a≠0 := by
    intro h
    exact hi (by rw [ha,h,mul_zero])
  have ha1 : (1:ℝ)≤|(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha0
  have hab : (p:ℝ)≤|(k i:ℝ)| := by
    rw [ha,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg p)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha1 (Nat.cast_nonneg p : (0:ℝ)≤p)
  have hexp : 2*lPrimeMinSmooth hd s≤2*s i := by
    linarith [(l_prime_min_spec hd s).2 i]
  have H : (p:ℝ)^(2*lPrimeMinSmooth hd s)≤lWeight s k := by
    calc
      _ ≤ (p:ℝ)^(2*s i) := Real.rpow_le_rpow_of_exponent_le hp1 hexp
      _ ≤ lFactor (s i) (k i) := by
        unfold lFactor
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hab.trans (le_max_right _ _)) (by linarith [hs i])
      _ ≤ _ := l_coordinate_weight_le (fun j=>by linarith [hs j]) k i
  rw [Real.rpow_neg (Nat.cast_nonneg p)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith : (0:ℝ)<p) _) H

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
def lPrimeWorstBound {d : ℕ} (p : ℕ) (hd : 0<d) (s : Fin d → ℝ) : ℝ :=
  max (lPrimeQ p d) ((p:ℝ)^(-(2*lPrimeMinSmooth hd s)))

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_worst_bound_nonneg {p : ℕ} {d : ℕ} (hd : 0<d) (s : Fin d → ℝ) :
    0≤lPrimeWorstBound p hd s :=
  (Real.rpow_nonneg (Nat.cast_nonneg p) _).trans (le_max_right _ _)

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_collision_le_weight {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {k : lFrequency d} (hk : k≠0) :
    lPrimeCollisionProbability (p:=p) hd k ≤ lPrimeWorstBound p hd s*lWeight s k := by
  rw [l_prime_collision_probability]
  by_cases hdiv : ∀ i,(p:ℤ)∣k i
  · rw [if_pos hdiv]
    have h := (l_prime_divisible_inv_bound (p:=p) hd hs hk hdiv).trans
      (show (p:ℝ)^(-(2*lPrimeMinSmooth hd s))≤lPrimeWorstBound p hd s from le_max_right _ _)
    have H:=mul_le_mul_of_nonneg_right h (l_weight_pos s k).le
    rw [inv_mul_cancel₀ (l_weight_pos s k).ne'] at H
    exact H
  · rw [if_neg hdiv]
    calc
      _ ≤ lPrimeWorstBound p hd s := le_max_left _ _
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (l_weight_ge_one (fun i=>by linarith [hs i]) k)
          (l_prime_worst_bound_nonneg hd s)

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
def lPrimeRiskValues {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) (s : Fin d → ℝ) : Set ℝ :=
  {r | ∃ f : C(lTorus d,ℂ),
    Summable (fun k=>lWeight s k*‖mFourierCoeff f k‖^2) ∧
    lNormSq s (mFourierCoeff f)≤1 ∧ r=lPrimeJointMSE (p:=p) hd f}

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
def lPrimeWorstRisk {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) (s : Fin d → ℝ) : ℝ :=
  sSup (lPrimeRiskValues (p:=p) hd s)

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_joint_mse_upper {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k=>lWeight s k*‖mFourierCoeff f k‖^2)) :
    lPrimeJointMSE (p:=p) hd f ≤ lPrimeWorstBound p hd s*lNormSq s (mFourierCoeff f) := by
  let D : Set (lFrequency d) := {k | k≠0}
  let M := lPrimeWorstBound p hd s
  let c := mFourierCoeff f
  have hn (k : ↥D) : (0:ℝ)≤lPrimeCollisionProbability (p:=p) hd k.val*‖c k.val‖^2 :=
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hl (k : ↥D) : lPrimeCollisionProbability (p:=p) hd k.val*‖c k.val‖^2 ≤
      M*(lWeight s k.val*‖c k.val‖^2) := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (l_prime_collision_le_weight (p:=p) hd hs (show k.val≠0 from k.property)) (sq_nonneg _)
  have hw : Summable (fun k : ↥D=>lWeight s k.val*‖c k.val‖^2) := hc.subtype _
  have hM := hw.mul_left M
  have hr := hM.of_nonneg_of_le hn hl
  calc
    _ = ∑' k : ↥D,lPrimeCollisionProbability (p:=p) hd k.val*‖c k.val‖^2 :=
      l_prime_joint_fourier_mse hs hd f hc
    _ ≤ ∑' k : ↥D,M*(lWeight s k.val*‖c k.val‖^2) := hr.tsum_le_tsum hl hM
    _ = M*(∑' k : ↥D,lWeight s k.val*‖c k.val‖^2) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Summable.tsum_subtype_le (fun k : lFrequency d=>lWeight s k*‖c k‖^2) D
        (fun k=>mul_nonneg (l_weight_pos s k).le (sq_nonneg _)) hc)
      (l_prime_worst_bound_nonneg hd s)

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_single_joint_witness {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {k : lFrequency d} (hk : k≠0) :
    ∃ f : C(lTorus d,ℂ), Summable (fun j=>lWeight s j*‖mFourierCoeff f j‖^2) ∧
      lNormSq s (mFourierCoeff f)=1 ∧
      lPrimeJointMSE (p:=p) hd f=lPrimeCollisionProbability (p:=p) hd k*(lWeight s k)⁻¹ := by
  let c := lRmsSingleCoeff s k
  obtain ⟨hw,_⟩:=l_single_coeff_moments s k
  have hcoeff : mFourierCoeff (lSeries c)=c := funext (l_series_fourier hs hw.summable)
  have hsum : Summable (fun j=>lWeight s j*‖mFourierCoeff (lSeries c) j‖^2) := by
    rw [hcoeff]
    exact hw.summable
  refine ⟨lSeries c,hsum,?_,?_⟩
  · rw [hcoeff,lNormSq]
    exact hw.tsum_eq
  · rw [l_prime_joint_fourier_mse hs hd (lSeries c) hsum,hcoeff]
    let j : {x : lFrequency d // x≠0} := ⟨k,hk⟩
    rw [tsum_eq_single j]
    · change lPrimeCollisionProbability (p:=p) hd k*‖c k‖^2=_
      have hc : ‖c k‖^2=(lWeight s k)⁻¹ := by
        change ‖lRmsSingleCoeff s k k‖^2=(lWeight s k)⁻¹
        rw [lRmsSingleCoeff,if_pos rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (l_weight_pos s k).le]
      rw [hc]
    · intro b hb
      have hbk : b.val≠k := fun H=>hb (Subtype.ext H)
      simp [c,lRmsSingleCoeff,hbk]

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_unit_witness {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (i : Fin d) :
    lPrimeQ p d ∈ lPrimeRiskValues (p:=p) hd s := by
  obtain ⟨f,hc,hu,hr⟩:=l_prime_single_joint_witness (p:=p) hd hs
    (l_prime_axis_nonzero i (by norm_num : (1:ℤ)≠0))
  rw [l_prime_unit_axis_prob,l_prime_unit_axis_inv,mul_one] at hr
  exact ⟨f,hc,hu.le,hr.symm⟩

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_scaled_witness {p : ℕ} [hp : Fact p.Prime] {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (i : Fin d) :
    (p:ℝ)^(-(2*s i)) ∈ lPrimeRiskValues (p:=p) hd s := by
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨f,hc,hu,hr⟩:=l_prime_single_joint_witness (p:=p) hd hs
    (l_prime_axis_nonzero i hp0)
  rw [l_prime_scaled_axis_prob,l_prime_scaled_axis_inv,one_mul] at hr
  exact ⟨f,hc,hu.le,hr.symm⟩

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_worst_risk_greatest {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) :
    IsGreatest (lPrimeRiskValues (p:=p) hd s) (lPrimeWorstBound p hd s) := by
  constructor
  · obtain ⟨i,hi⟩:=(l_prime_min_spec hd s).1
    by_cases H : lPrimeQ p d≤(p:ℝ)^(-(2*lPrimeMinSmooth hd s))
    · rw [lPrimeWorstBound,max_eq_right H,←hi]
      exact l_prime_scaled_witness hd hs i
    · rw [lPrimeWorstBound,max_eq_left (le_of_not_ge H)]
      exact l_prime_unit_witness hd hs i
  · rintro x ⟨f,hc,hu,rfl⟩
    exact (l_prime_joint_mse_upper hd hs f hc).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (l_prime_worst_bound_nonneg hd s))

/-- Math Workspace anchor: h-9048b3d7fd4d9ebe -/
theorem l_prime_worst_risk_exact {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) :
    lPrimeWorstRisk (p:=p) hd s =
      max (lPrimeQ p d) ((p:ℝ)^(-(2*lPrimeMinSmooth hd s))) :=
  (l_prime_worst_risk_greatest (p:=p) hd hs).csSup_eq

end
end MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
