import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open MeasureTheory
open scoped ENNReal

/-- The actual Euclidean four-dimensional open ball of the exercise.
Math Workspace anchor: h-479ce0d8e6135dd7 -/
noncomputable def smallerFourBall (p : ℕ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.ball 0 (Real.sqrt (19*(p:ℝ)/10))

/-- Exact Lebesgue volume, the strict lower bound from π>3, and
the strict sixteenfold-covolume threshold.
Math Workspace anchor: h-479ce0d8e6135dd7 -/
theorem smaller_four_ball_volume (p : ℕ) (hp : 0<p) :
    volume (smallerFourBall p)=ENNReal.ofReal (361*Real.pi^2/200*(p:ℝ)^2) ∧
    (3249/200:ℝ)*(p:ℝ)^2 < 361*Real.pi^2/200*(p:ℝ)^2 ∧
    (16:ℝ)*(p:ℝ)^2 < (3249/200:ℝ)*(p:ℝ)^2 ∧
    ENNReal.ofReal (16*(p:ℝ)^2)<volume (smallerFourBall p) := by
  let r := Real.sqrt (19*(p:ℝ)/10)
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  have hr : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=19*(p:ℝ)/10 := Real.sq_sqrt (by positivity)
  have hv : volume (smallerFourBall p)=ENNReal.ofReal r^4 *
      ENNReal.ofReal (Real.pi^2/2) := by
    simpa [smallerFourBall,r] using
      (InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)
        (0:EuclideanSpace ℝ (Fin 4)) r)
  have hvol : volume (smallerFourBall p)=ENNReal.ofReal (361*Real.pi^2/200*(p:ℝ)^2) := by
    rw [hv,← ENNReal.ofReal_pow hr,← ENNReal.ofReal_mul (pow_nonneg hr 4)]
    congr 1
    rw [show r^4=(r^2)^2 by ring,hr2]
    ring
  have hpi : (9:ℝ)<Real.pi^2 := by nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
  have hp2 : 0<(p:ℝ)^2 := by positivity
  have hlow : (3249/200:ℝ)*(p:ℝ)^2 < 361*Real.pi^2/200*(p:ℝ)^2 := by
    apply mul_lt_mul_of_pos_right _ hp2
    linarith
  have hthreshold : (16:ℝ)*(p:ℝ)^2 < (3249/200:ℝ)*(p:ℝ)^2 := by
    apply mul_lt_mul_of_pos_right _ hp2
    norm_num
  refine ⟨hvol,hlow,hthreshold,?_⟩
  rw [hvol]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hthreshold.trans hlow)

/-- A positive integer multiple of p lying below the smaller squared
radius is exactly p; no equality claim on arbitrary real lengths.
Math Workspace anchor: h-479ce0d8e6135dd7 -/
theorem smaller_four_ball_integer_lock (p n : ℕ) (hp : 0<p) (hn : 0<n)
    (hd : p∣n) (hsmall : (n:ℝ)<19*(p:ℝ)/10) : n=p := by
  obtain ⟨k,hk⟩ := hd
  have hkpos : 0<k := by
    by_contra! hz
    have hzero : k=0 := by omega
    simp [hzero] at hk
    omega
  by_cases he : k=1
  · simpa [he] using hk
  · have hk2 : 2≤k := by omega
    have h2 : p*2≤n := by rw [hk]; exact Nat.mul_le_mul_left p hk2
    have h2R : (p:ℝ)*2≤(n:ℝ) := by exact_mod_cast h2
    have hpR : 0<(p:ℝ) := by exact_mod_cast hp
    linarith

/-- The source's actual Minkowski application, on the preceding lattice
data (fundamental-domain volume p² and integral multiple squared norms).
These are explicit hypotheses, not a claim to have constructed that lattice.
Math Workspace anchor: h-479ce0d8e6135dd7 -/
theorem smaller_four_ball_minkowski_lock (p : ℕ) (hp : 0<p)
    {L : AddSubgroup (EuclideanSpace ℝ (Fin 4))} [Countable L]
    {F : Set (EuclideanSpace ℝ (Fin 4))}
    (fund : IsAddFundamentalDomain L F volume)
    (hF : volume F=ENNReal.ofReal ((p:ℝ)^2))
    (hInt : ∀ w : L, ∃ n : ℕ, p∣n ∧ ‖(w:EuclideanSpace ℝ (Fin 4))‖^2=(n:ℝ)) :
    ∃ w : L, w≠0 ∧ (w:EuclideanSpace ℝ (Fin 4))∈smallerFourBall p ∧
      ‖(w:EuclideanSpace ℝ (Fin 4))‖^2=(p:ℝ) := by
  have hvol := (smaller_four_ball_volume p hp).2.2.2
  have hmul : volume F * 2^Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) <
      volume (smallerFourBall p) := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))=4 := by simp
    rw [hF,hdim]
    have he : ENNReal.ofReal ((p:ℝ)^2)*2^4=ENNReal.ofReal (16*(p:ℝ)^2) := by
      rw [show (2:ℝ≥0∞)^4=ENNReal.ofReal 16 by norm_num,
        ← ENNReal.ofReal_mul (sq_nonneg (p:ℝ))]
      congr 1
      ring
    rw [he]
    exact hvol
  have hsym : ∀ x∈smallerFourBall p, -x∈smallerFourBall p := by
    intro x hx
    simpa [smallerFourBall,Metric.mem_ball,dist_eq_norm] using hx
  have hconv : Convex ℝ (smallerFourBall p) := convex_ball _ _
  obtain ⟨w,hw,hmem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    fund hsym hconv hmul
  obtain ⟨n,hd,hlen⟩ := hInt w
  have hne : (w:EuclideanSpace ℝ (Fin 4))≠0 := by
    intro he
    apply hw
    exact Subtype.ext he
  have hnorm : 0<‖(w:EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.mpr hne
  have hn : 0<n := by
    by_contra! hz
    have hn0 : n=0 := by omega
    rw [hn0,Nat.cast_zero] at hlen
    nlinarith
  have hr : ‖(w:EuclideanSpace ℝ (Fin 4))‖<Real.sqrt (19*(p:ℝ)/10) := by
    simpa [smallerFourBall,Metric.mem_ball,dist_eq_norm] using hmem
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  have hr2 : (Real.sqrt (19*(p:ℝ)/10))^2=19*(p:ℝ)/10 :=
    Real.sq_sqrt (by positivity)
  have hsmall : (n:ℝ)<19*(p:ℝ)/10 := by
    have hs : ‖(w:EuclideanSpace ℝ (Fin 4))‖^2 <
        (Real.sqrt (19*(p:ℝ)/10))^2 := by
      nlinarith [sq_nonneg (Real.sqrt (19*(p:ℝ)/10)-‖(w:EuclideanSpace ℝ (Fin 4))‖)]
    rwa [hlen,hr2] at hs
  have hnp := smaller_four_ball_integer_lock p n hp hn hd hsmall
  exact ⟨w,hw,hmem,by simpa [hnp] using hlen⟩

end MathLibrary.ClassicalNumberTheory
