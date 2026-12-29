import MathLibrary.AnalyticCombinatorics.UnicyclicCircleEdge
import MathLibrary.AnalyticCombinatorics.TreeDistanceRayleigh

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter
open scoped Classical Topology
noncomputable section

/-- The real cast of the exact actual graph weight from (16.2). Math Workspace anchor: h-34ea030ec0270dfa -/
def realUnicyclicWeight (n k : ℕ) : ℝ := (unicyclicWeight n k:ℝ)

/-- Math Workspace anchor: h-34ea030ec0270dfa -/
theorem realUnicyclicWeight_prod (n k : ℕ) :
    realUnicyclicWeight n k=∏ j∈range k,(1-(j:ℝ)/(n:ℝ)) := by
  simp [realUnicyclicWeight,unicyclicWeight,Rat.cast_prod]

/-- Math Workspace anchor: h-34ea030ec0270dfa -/
theorem realUnicyclicWeight_pos (n k : ℕ) (hn : 0<n) (hkn : k≤n) :
    0<realUnicyclicWeight n k := by
  rw [realUnicyclicWeight_prod]
  apply Finset.prod_pos
  intro j hj
  have hjn : j<n := (mem_range.mp hj).trans_le hkn
  exact sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ)<n)).mpr (by exact_mod_cast hjn))

/-- The exact Gaussian-product normalization used in chapter 17,
only the actual permissible simple cycle lengths 3,...,n. Math Workspace anchor: h-34ea030ec0270dfa -/
def unicyclicLengthNormalizer (n : ℕ) : ℝ :=
  ∑ k∈Icc 3 n, realUnicyclicWeight n k

/-- Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicLengthNormalizer_pos (n : ℕ) (hn : 3≤n) : 0<unicyclicLengthNormalizer n := by
  unfold unicyclicLengthNormalizer
  apply sum_pos' (fun k hk => (realUnicyclicWeight_pos n k (by omega) (mem_Icc.mp hk).2).le)
  exact ⟨3,mem_Icc.mpr ⟨le_rfl,hn⟩,realUnicyclicWeight_pos n 3 (by omega) hn⟩

/-- Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicLengthNormalizer_graph_count (n : ℕ) :
    (Nat.card (UnicyclicGraph (Fin n)):ℝ)=(n:ℝ)^(n-1)/2*unicyclicLengthNormalizer n := by
  rw [unicyclicLength_partition,Nat.cast_sum,unicyclicLengthNormalizer,mul_sum]
  have he : Icc 3 n=(range (n+1)).filter (fun k => 3≤k) := by
    ext k
    simp only [mem_Icc,mem_filter,mem_range]
    omega
  rw [he,sum_filter]
  apply sum_congr rfl
  intro k hk
  have hkn : k≤n := by have := mem_range.mp hk; omega
  by_cases h : 3≤k
  · rw [if_pos h]
    have hh := congrArg (fun x : ℚ => (x:ℝ)) (unicyclicCount_weight n k h hkn)
    push_cast at hh
    exact hh
  · rw [if_neg h,unicyclicCount_small n k (by omega)]
    simp

/-- The probability of each actual cycle length is exactly its product
weight divided by the normalization D_n. Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicLengthPMF_normalized (n k : ℕ) (hn : 3≤n) (hk : 3≤k) (hkn : k≤n) :
    (unicyclicLengthPMF n hn k).toReal =
      realUnicyclicWeight n k/unicyclicLengthNormalizer n := by
  rw [unicyclicLengthPMF_real,unicyclicLengthNormalizer_graph_count n]
  have h : (unicyclicCount n k:ℝ)=(n:ℝ)^(n-1)/2*realUnicyclicWeight n k := by
    have h' := congrArg (fun x : ℚ => (x:ℝ)) (unicyclicCount_weight n k hk hkn)
    push_cast at h'
    exact h'
  have hn' : 0<n := by omega
  rw [h,mul_div_mul_left _ _ (by positivity)]

/-- Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicLengthPMF_zero (n k : ℕ) (hn : 3≤n) (h : k<3 ∨ n<k) :
    (unicyclicLengthPMF n hn k).toReal=0 := by
  rw [unicyclicLengthPMF_real]
  rcases h with h|h
  · rw [unicyclicCount_small n k h,Nat.cast_zero,zero_div]
  · rw [unicyclicCount_large n k h,Nat.cast_zero,zero_div]

/-- Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicSumIndices (k : ℕ) :
    (∑ j∈range k,(j:ℝ))=(k:ℝ)*((k:ℝ)-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

/-- All actual positive weights are bounded by the linear logarithmic
term, uniformly even for cycle lengths comparable to n. Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicWeight_linear_gaussian (n k : ℕ) (hn : 0<n) (hkn : k≤n) :
    realUnicyclicWeight n k≤Real.exp (-((k:ℝ)*((k:ℝ)-1)/(2*(n:ℝ)))) := by
  have hn0 : (0:ℝ)<n := by positivity
  rw [realUnicyclicWeight_prod]
  calc
    _ ≤ ∏ j∈range k,Real.exp (-((j:ℝ)/(n:ℝ))) := by
      apply Finset.prod_le_prod
      · intro j hj
        have hle : (j:ℝ)≤n := by exact_mod_cast (mem_range.mp hj).le.trans hkn
        exact sub_nonneg.mpr ((div_le_one hn0).mpr hle)
      · intro j hj
        exact Real.one_sub_le_exp_neg _
    _ = _ := by
      rw [←Real.exp_sum]
      congr 1
      rw [sum_neg_distrib,←sum_div,unicyclicSumIndices]
      ring

/-- Exact full-range estimate (17.2), including the positivity. Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicWeight_global_gaussian (n k : ℕ) (hk : 3≤k) (hkn : k≤n) :
    0<realUnicyclicWeight n k ∧
      realUnicyclicWeight n k≤Real.exp (-((k:ℝ)^2/(4*(n:ℝ)))) := by
  have hn : 0<n := by omega
  refine ⟨realUnicyclicWeight_pos n k hn hkn,?_⟩
  apply (unicyclicWeight_linear_gaussian n k hn hkn).trans
  apply Real.exp_le_exp.mpr
  have hkR : (3:ℝ)≤k := by exact_mod_cast hk
  have hnum : (k:ℝ)^2≤2*(k:ℝ)*((k:ℝ)-1) := by
    nlinarith [mul_nonneg (show (0:ℝ)≤k by positivity) (show (0:ℝ)≤(k:ℝ)-2 by linarith)]
  have hq := div_le_div_of_nonneg_right hnum (by positivity : 0≤4*(n:ℝ))
  have he : 2*(k:ℝ)*((k:ℝ)-1)/(4*(n:ℝ))=(k:ℝ)*((k:ℝ)-1)/(2*(n:ℝ)) := by ring
  rw [he] at hq
  linarith

/-- Quantified logarithmic Taylor bound; the exact summation of the linear
term uses k(k−1)/2, and the quadratic errors have total O(k³/n²). Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicWeight_log_linear_error (n k : ℕ) (hn : 0<n)
    (hsmall : (k:ℝ)/(n:ℝ)≤1/2) :
    |Real.log (realUnicyclicWeight n k)+(k:ℝ)*((k:ℝ)-1)/(2*(n:ℝ))|≤
      2*(k:ℝ)^3/(n:ℝ)^2 := by
  have hn0 : (0:ℝ)<n := by positivity
  have hj (j : ℕ) (h : j∈range k) : (j:ℝ)/(n:ℝ)≤(k:ℝ)/(n:ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_range.mp h).le) hn0.le
  rw [realUnicyclicWeight_prod,Real.log_prod (fun j h => sub_ne_zero.mpr (by
    have := (hj j h).trans hsmall
    linarith))]
  have hsum : (k:ℝ)*((k:ℝ)-1)/(2*(n:ℝ))=∑ j∈range k, (j:ℝ)/(n:ℝ) := by
    rw [←sum_div,unicyclicSumIndices]
    ring
  rw [hsum,←sum_add_distrib]
  calc
    _ ≤ ∑ j∈range k, |Real.log (1-(j:ℝ)/(n:ℝ))+(j:ℝ)/(n:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈range k, 2*((k:ℝ)/(n:ℝ))^2 := by
      apply sum_le_sum
      intro j h
      have h0 : (0:ℝ)≤(j:ℝ)/(n:ℝ) := by positivity
      exact (rayleigh_log_error h0 ((hj j h).trans hsmall)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (hj j h) 2) (by norm_num))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

/-- Replacing k(k−1) by k² adds exactly the additional k/(2n) term. Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicWeight_log_square_error (n k : ℕ) (hn : 0<n)
    (hsmall : (k:ℝ)/(n:ℝ)≤1/2) :
    |Real.log (realUnicyclicWeight n k)+(k:ℝ)^2/(2*(n:ℝ))|≤
      2*(k:ℝ)^3/(n:ℝ)^2+(k:ℝ)/(2*(n:ℝ)) := by
  rw [show Real.log (realUnicyclicWeight n k)+(k:ℝ)^2/(2*(n:ℝ)) =
    (Real.log (realUnicyclicWeight n k)+(k:ℝ)*((k:ℝ)-1)/(2*(n:ℝ)))+
      (k:ℝ)/(2*(n:ℝ)) by ring]
  calc
    _ ≤ |Real.log (realUnicyclicWeight n k)+(k:ℝ)*((k:ℝ)-1)/(2*(n:ℝ))|+
        |(k:ℝ)/(2*(n:ℝ))| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (by positivity : 0≤(k:ℝ)/(2*(n:ℝ)))]
      exact add_le_add (unicyclicWeight_log_linear_error n k hn hsmall) le_rfl

/-- The actual uniform O_M(n^-1/2) bound (17.1), with an explicit constant
depending only on M, and a common eventual range for every valid k. Math Workspace anchor: h-34ea030ec0270dfa -/
theorem unicyclicWeight_uniform_short (M : ℝ) (hM : 0<M) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 3≤k → (k:ℝ)≤M*Real.sqrt (n:ℝ) →
      ∃ e : ℝ, realUnicyclicWeight n k=Real.exp (-((k:ℝ)^2/(2*(n:ℝ)))+e) ∧
        |e|≤(2*M^3+M/2)/Real.sqrt (n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_ge_atTop (2*M)] with n hn hs
  intro k hk hkM
  have hn' : 0<n := by omega
  let s := Real.sqrt (n:ℝ)
  have hspos : 0<s := Real.sqrt_pos.2 (by positivity)
  have hsq : s^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have hsn : 2*M≤s := hs
  have hklarge : (k:ℝ)≤(n:ℝ)/2 := by
    rw [←hsq]
    nlinarith [mul_nonneg hspos.le (show 0≤s-2*M by linarith),show (k:ℝ)≤M*s from hkM]
  have hsmall : (k:ℝ)/(n:ℝ)≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ))).mpr
    linarith
  have hkn : k≤n := by
    exact_mod_cast (show (k:ℝ)≤(n:ℝ) by linarith)
  let e := Real.log (realUnicyclicWeight n k)+(k:ℝ)^2/(2*(n:ℝ))
  refine ⟨e,?_,?_⟩
  · rw [show -((k:ℝ)^2/(2*(n:ℝ)))+e=Real.log (realUnicyclicWeight n k) by dsimp [e]; ring,
      Real.exp_log (realUnicyclicWeight_pos n k (by omega) hkn)]
  · change |e|≤(2*M^3+M/2)/s
    calc
      _ ≤ 2*(k:ℝ)^3/(n:ℝ)^2+(k:ℝ)/(2*(n:ℝ)) :=
        unicyclicWeight_log_square_error n k (by omega) hsmall
      _ ≤ 2*(M*s)^3/(n:ℝ)^2+M*s/(2*(n:ℝ)) := by
        have hpos : 0≤(k:ℝ) := by positivity
        have hpow := pow_le_pow_left₀ hpos (show (k:ℝ)≤M*s from hkM) 3
        exact add_le_add
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (sq_nonneg _))
          (div_le_div_of_nonneg_right hkM (by positivity))
      _ = _ := by
        rw [←hsq]
        field_simp

end
end MathLibrary.AnalyticCombinatorics
