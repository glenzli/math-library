import MathLibrary.Probability.BranchingProcesses.MultitypeExtinction
import MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- Actual extended mean number of type-j children of a type-i parent.
The law ν i is the entire offspring vector law. -/
noncomputable def typed_mean_extended {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (i j : Fin d) : ℝ≥0∞ :=
  ∫⁻ k, (k j:ℝ≥0∞) ∂ν i

/-- Real mean matrix for the finite-mean theorem. -/
noncomputable def typed_mean_matrix {d : ℕ} (ν : Fin d → Measure (TypeCounts d)) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => (typed_mean_extended ν i j).toReal

def typed_finite_mean {d : ℕ} (ν : Fin d → Measure (TypeCounts d)) : Prop :=
  ∀ i j, typed_mean_extended ν i j ≠ ∞

theorem typed_mean_matrix_eq_integral {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (i j : Fin d) :
    typed_mean_matrix ν i j = ∫ k, (k j:ℝ) ∂ν i := by
  symm
  simpa [typed_mean_matrix,typed_mean_extended] using
    (integral_toReal (μ := ν i)
      (measurable_of_countable (fun k : TypeCounts d => (k j:ℝ≥0∞))).aemeasurable
      (ae_of_all _ fun k => ENNReal.natCast_lt_top (k j)))

theorem typed_mean_matrix_nonneg {d : ℕ} (ν : Fin d → Measure (TypeCounts d)) (i j : Fin d) :
    0 ≤ typed_mean_matrix ν i j := ENNReal.toReal_nonneg

private theorem typed_mean_extended_eq_tsum {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (i j : Fin d) :
    typed_mean_extended ν i j = ∑' k : TypeCounts d, (k j:ℝ≥0∞)*ν i {k} :=
  lintegral_countable' _

private theorem typed_mass_hasSum {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin d) :
    HasSum (fun k : TypeCounts d => (ν i {k}).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (ν i).toPMF.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq (ν i).toPMF.apply_ne_top,(ν i).toPMF.tsum_coe,ENNReal.toReal_one] at h
  simpa only [Measure.toPMF_apply] using h

theorem typed_mean_matrix_hasSum {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] (hfin : typed_finite_mean ν) (i j : Fin d) :
    HasSum (fun k : TypeCounts d => (ν i {k}).toReal*(k j:ℝ)) (typed_mean_matrix ν i j) := by
  have hne := hfin i j
  rw [typed_mean_extended_eq_tsum] at hne
  have hs := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (fun k : TypeCounts d =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top (k j)) (measure_ne_top (ν i) {k})),
    ← typed_mean_extended_eq_tsum] at hs
  simpa [typed_mean_matrix,ENNReal.toReal_mul,mul_comm] using hs

/-- Total weight over the actual children of a fixed count vector. -/
def typed_weight_sum {d : ℕ} (h : Fin d → ℝ) (k : TypeCounts d) : ℝ :=
  ∑ j : Fin d, (k j:ℝ)*h j

/-- Defect from one of the product returning the joint non-survival
conditional probability of a fixed offspring count vector. -/
def typed_defect {d : ℕ} (h : Fin d → ℝ) (k : TypeCounts d) : ℝ :=
  1-∏ j : Fin d, (1-h j)^k j

private theorem typed_weight_sum_eq_children {d : ℕ} (h : Fin d → ℝ) (k : TypeCounts d) :
    typed_weight_sum h k = ∑ c ∈ typed_children k, h c.1 := by
  rw [typed_weight_sum,typed_children,Finset.sum_sigma]
  simp [nsmul_eq_mul]

private theorem typed_defect_eq_children {d : ℕ} (h : Fin d → ℝ) (k : TypeCounts d) :
    typed_defect h k = 1-∏ c ∈ typed_children k, (1-h c.1) := by
  rw [typed_defect,typed_children,Finset.prod_sigma]
  simp

private theorem defect_prod_bounds {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1) :
    0 ≤ 1-∏ i ∈ s,(1-h i) ∧ 1-∏ i ∈ s,(1-h i) ≤ ∑ i ∈ s,h i := by
  classical
  have hP : ∀ t : Finset ι, 0 ≤ ∏ i ∈ t,(1-h i) := fun t =>
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h1 i)
  have hQ : ∀ t : Finset ι, (∏ i ∈ t,(1-h i)) ≤ 1 := fun t =>
    Finset.prod_le_one (fun i _ => sub_nonneg.mpr (h1 i)) (fun i _ => by linarith [h0 i])
  refine ⟨sub_nonneg.mpr (hQ s),?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hnonneg := sub_nonneg.mpr (hQ s)
    have hfac : (1-h i)*(1-∏ j ∈ s,(1-h j)) ≤ 1-∏ j ∈ s,(1-h j) :=
      mul_le_of_le_one_left hnonneg (by linarith [h0 i])
    linarith

/-- The finite union/defect bound, without any probabilistic independence
assumption on the coordinates of a single offspring vector. -/
theorem typed_defect_bounds {d : ℕ} {h : Fin d → ℝ} (hh : h ∈ Set.Icc 0 1)
    (k : TypeCounts d) :
    0 ≤ typed_defect h k ∧ typed_defect h k ≤ typed_weight_sum h k := by
  rw [typed_defect_eq_children,typed_weight_sum_eq_children]
  exact defect_prod_bounds _ _ (fun c => hh.1 c.1) (fun c => hh.2 c.1)

private theorem defect_prod_pos_of_mem {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1) {a : ι} (ha : a ∈ s) (hp : 0 < h a) :
    0 < 1-∏ i ∈ s,(1-h i) := by
  classical
  rw [← Finset.prod_erase_mul _ _ ha]
  have hle : (∏ i ∈ s.erase a,(1-h i)) ≤ 1 :=
    Finset.prod_le_one (fun i _ => sub_nonneg.mpr (h1 i)) (fun i _ => by linarith [h0 i])
  have hn := sub_nonneg.mpr (h1 a)
  have hle' := mul_le_mul_of_nonneg_right hle hn
  linarith

theorem typed_defect_positive_of_child {d : ℕ} {h : Fin d → ℝ}
    (hh : h ∈ Set.Icc 0 1) (k : TypeCounts d) (j : Fin d)
    (hk : 0 < k j) (hj : 0 < h j) : 0 < typed_defect h k := by
  rw [typed_defect_eq_children]
  apply defect_prod_pos_of_mem (typed_children k) (fun c : TypedChild d => h c.1) (fun c => hh.1 c.1) (fun c => hh.2 c.1)
    (a := ⟨j,0⟩)
  · simp [typed_children,hk]
  · exact hj

private theorem defect_prod_strict {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1)
    (hcard : 1 < s.card) :
    1-∏ i ∈ s,(1-h i) < ∑ i ∈ s,h i := by
  classical
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hne
  have hs : (s.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨b,hb⟩ := hs
  have hD := defect_prod_pos_of_mem (s.erase a) h (fun i => (hp i).le) h1 hb (hp b)
  have hB := (defect_prod_bounds (s.erase a) h (fun i => (hp i).le) h1).2
  have ha' : 0 < h a := hp a
  have hmul : (1-h a)*(1-∏ i ∈ s.erase a,(1-h i)) < 1-∏ i ∈ s.erase a,(1-h i) :=
    mul_lt_of_lt_one_left hD (by linarith)
  rw [← Finset.prod_erase_mul _ _ ha,← Finset.sum_erase_add _ _ ha]
  linarith

/-- Strictness of the defect bound for an actual offspring vector with
two or more children, when every survival component is positive. -/
theorem typed_defect_strict_of_multiple_children {d : ℕ} {h : Fin d → ℝ}
    (hp : ∀ j, 0 < h j) (h1 : h ≤ 1) (k : TypeCounts d) (hk : 1 < ∑ j : Fin d,k j) :
    typed_defect h k < typed_weight_sum h k := by
  rw [typed_defect_eq_children,typed_weight_sum_eq_children]
  apply defect_prod_strict (typed_children k) (fun c : TypedChild d => h c.1) (fun c => hp c.1) (fun c => h1 c.1)
  simpa [typed_children,Finset.card_sigma] using hk

private theorem typed_defect_le_one {d : ℕ} {h : Fin d → ℝ} (hh : h ∈ Set.Icc 0 1)
    (k : TypeCounts d) : typed_defect h k ≤ 1 := by
  unfold typed_defect
  have hP : 0 ≤ ∏ j : Fin d,(1-h j)^k j :=
    Finset.prod_nonneg fun j _ => pow_nonneg (sub_nonneg.mpr (hh.2 j)) _
  linarith

theorem typed_weight_mean_hasSum {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] (hfin : typed_finite_mean ν) (h : Fin d → ℝ) (i : Fin d) :
    HasSum (fun k : TypeCounts d => (ν i {k}).toReal*typed_weight_sum h k)
      ((typed_mean_matrix ν *ᵥ h) i) := by
  have hs := hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun j _ =>
    (typed_mean_matrix_hasSum ν hfin i j).mul_right (h j)
  have he : (fun k : TypeCounts d => (ν i {k}).toReal*typed_weight_sum h k) =
      fun k => ∑ j : Fin d, ((ν i {k}).toReal*(k j:ℝ))*h j := by
    funext k
    rw [typed_weight_sum,Finset.mul_sum]
    simp_rw [mul_assoc]
  rw [he]
  exact hs

theorem typed_defect_hasSum {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] {h : Fin d → ℝ} (hh : h ∈ Set.Icc 0 1) (i : Fin d) :
    HasSum (fun k : TypeCounts d => (ν i {k}).toReal*typed_defect h k)
      (1-typed_real_offspring_pgf ν (1-h) i) := by
  let f := fun k : TypeCounts d => (ν i {k}).toReal*∏ j : Fin d,(1-h j)^k j
  have hfn : ∀ k, 0 ≤ f k := fun k =>
    mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun j _ => pow_nonneg (sub_nonneg.mpr (hh.2 j)) _)
  have hfl : ∀ k, f k ≤ (ν i {k}).toReal := fun k =>
    mul_le_of_le_one_right ENNReal.toReal_nonneg <|
      Finset.prod_le_one (fun j _ => pow_nonneg (sub_nonneg.mpr (hh.2 j)) _)
        (fun j _ => pow_le_one₀ (sub_nonneg.mpr (hh.2 j)) (sub_le_self _ (hh.1 j)))
  have hfs := (Summable.of_nonneg_of_le hfn hfl (typed_mass_hasSum ν i).summable).hasSum
  have hs := (typed_mass_hasSum ν i).sub hfs
  change HasSum _ (1-∑' k : TypeCounts d, f k)
  convert hs using 1
  funext k
  simp only [f,typed_defect]
  ring

/-- Expected PGF defect is bounded by the genuine first-moment matrix
evaluated at the vector of per-child survival probabilities. -/
theorem typed_expected_defect_le_mean {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] (hfin : typed_finite_mean ν)
    {h : Fin d → ℝ} (hh : h ∈ Set.Icc 0 1) (i : Fin d) :
    1-typed_real_offspring_pgf ν (1-h) i ≤ (typed_mean_matrix ν *ᵥ h) i := by
  rw [← (typed_defect_hasSum ν hh i).tsum_eq,← (typed_weight_mean_hasSum ν hfin h i).tsum_eq]
  exact Summable.tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (typed_defect_bounds hh k).2 ENNReal.toReal_nonneg)
    (typed_defect_hasSum ν hh i).summable (typed_weight_mean_hasSum ν hfin h i).summable

theorem typed_expected_defect_strict {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] (hfin : typed_finite_mean ν)
    {h : Fin d → ℝ} (hp : ∀ j, 0 < h j) (h1 : h ≤ 1) (i : Fin d)
    (k : TypeCounts d) (hpk : 0 < (ν i {k}).toReal) (hk : 1 < ∑ j : Fin d,k j) :
    1-typed_real_offspring_pgf ν (1-h) i < (typed_mean_matrix ν *ᵥ h) i := by
  have hh : h ∈ Set.Icc 0 1 := ⟨fun j => (hp j).le,h1⟩
  rw [← (typed_defect_hasSum ν hh i).tsum_eq,← (typed_weight_mean_hasSum ν hfin h i).tsum_eq]
  exact Summable.tsum_lt_tsum
    (fun k => mul_le_mul_of_nonneg_left (typed_defect_bounds hh k).2 ENNReal.toReal_nonneg)
    (mul_lt_mul_of_pos_left (typed_defect_strict_of_multiple_children hp h1 k hk) hpk)
    (typed_defect_hasSum ν hh i).summable (typed_weight_mean_hasSum ν hfin h i).summable

private theorem typed_mean_pos_has_atom {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] (hfin : typed_finite_mean ν) (i j : Fin d)
    (hpos : 0 < typed_mean_matrix ν i j) :
    ∃ k : TypeCounts d, 0 < (ν i {k}).toReal ∧ 0 < k j := by
  by_contra! hn
  have he : (fun k : TypeCounts d => (ν i {k}).toReal*(k j:ℝ)) = 0 := by
    funext k
    by_cases hk : 0 < k j
    · have hmass : (ν i {k}).toReal = 0 := le_antisymm (le_of_not_gt fun hp => (not_lt_of_ge (hn k hp)) hk) ENNReal.toReal_nonneg
      simp [hmass]
    · have hz : k j = 0 := by omega
      simp [hz]
  have hs := (typed_mean_matrix_hasSum ν hfin i j).tsum_eq
  rw [he] at hs
  change (∑' k : TypeCounts d, (0:ℝ)) = _ at hs
  rw [tsum_zero] at hs
  linarith

private theorem typed_positive_event_has_atom {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin d) (E : Set (TypeCounts d)) (h : 0 < ν i E) :
    ∃ k ∈ E, 0 < (ν i {k}).toReal := by
  by_contra! hn
  have hz : ∀ k : E, ν i {(k:TypeCounts d)} = 0 := by
    intro k
    have he : (ν i {(k:TypeCounts d)}).toReal = 0 := le_antisymm
      (hn k k.property) ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp he).resolve_right (measure_ne_top _ _)
  have hE : E = ⋃ k : E, ({(k:TypeCounts d)} : Set (TypeCounts d)) := by
    ext k
    simp
  rw [hE] at h
  exact (ne_of_gt h) (measure_iUnion_null hz)

/-- Survival vector, the actual complement of the eventual extinction
probability for each ancestor type. -/
noncomputable def typed_survival {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] : Fin d → ℝ :=
  1-typed_real_eventual_extinction ν

theorem typed_survival_mem_cube {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] : typed_survival ν ∈ Set.Icc 0 1 := by
  have h := (typed_real_eventual_extinction_least_fixed_point ν).1.1
  exact ⟨fun i => sub_nonneg.mpr (h.2 i),fun i => by
    change 1-typed_real_eventual_extinction ν i ≤ 1
    exact sub_le_self _ (h.1 i)⟩

theorem typed_survival_eq_complement_probability {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin d) :
    typed_survival ν i = (typed_tree_measure ν i ((⋃ n,typed_empty_generation n)ᶜ)).toReal := by
  rw [measure_compl (MeasurableSet.iUnion fun n => measurableSet_typed_empty_generation n)
    (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp [typed_survival,typed_real_eventual_extinction,typed_eventual_extinction]

private theorem typed_survival_fixed_defect {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin d) :
    typed_survival ν i = 1-typed_real_offspring_pgf ν (1-typed_survival ν) i := by
  have he : 1-typed_survival ν = typed_real_eventual_extinction ν := by
    funext j
    simp [typed_survival]
  rw [he,(typed_real_eventual_extinction_least_fixed_point ν).1.2]
  rfl

theorem typed_survival_le_mean {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] (hfin : typed_finite_mean ν) :
    typed_survival ν ≤ typed_mean_matrix ν *ᵥ typed_survival ν := by
  intro i
  rw [typed_survival_fixed_defect ν i]
  exact typed_expected_defect_le_mean ν hfin (typed_survival_mem_cube ν) i

/-- Positive survival propagates backward along every positive entry of
the actual offspring mean matrix. -/
theorem typed_survival_of_mean_edge {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] (hfin : typed_finite_mean ν) (i j : Fin d)
    (hM : 0 < typed_mean_matrix ν i j) (hj : 0 < typed_survival ν j) :
    0 < typed_survival ν i := by
  obtain ⟨k,hpk,hk⟩ := typed_mean_pos_has_atom ν hfin i j hM
  have hh := typed_survival_mem_cube ν
  have hdef := typed_defect_positive_of_child hh k j hk hj
  have hs := typed_defect_hasSum ν hh i
  have hp : 0 < (ν i {k}).toReal*typed_defect (typed_survival ν) k :=
    mul_pos hpk hdef
  have he := hs.summable.le_tsum k
    (fun l _ => mul_nonneg ENNReal.toReal_nonneg (typed_defect_bounds hh l).1)
  rw [hs.tsum_eq] at he
  rw [typed_survival_fixed_defect ν i]
  exact hp.trans_le he

/-- Connectivity of the positive mean-entry graph with paths of length
zero allowed for identical endpoints, exactly as the textbook's type
graph description. On a singleton this includes the zero matrix. -/
def typed_mean_connected {d : ℕ} (ν : Fin d → Measure (TypeCounts d)) : Prop :=
  @Quiver.IsStronglyConnected (Fin d) (typed_mean_matrix ν).toQuiver

noncomputable def typed_spectral_radius {d : ℕ} (ν : Fin d → Measure (TypeCounts d)) : ℝ :=
  (spectralRadius ℂ ((typed_mean_matrix ν).map Complex.ofReal)).toReal

/-- Reuse the established irreducible Perron theorem of the linear-algebra
library. The graph convention's exceptional singleton zero matrix is
handled explicitly, with positive constant eigenvectors and eigenvalue zero. -/
theorem typed_mean_perron {d : ℕ} [NeZero d] (ν : Fin d → Measure (TypeCounts d))
    (hc : typed_mean_connected ν) :
    ∃ v w : Fin d → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      0 ≤ typed_spectral_radius ν ∧
      typed_mean_matrix ν *ᵥ v = typed_spectral_radius ν • v ∧
      w ᵥ* typed_mean_matrix ν = typed_spectral_radius ν • w := by
  let M := typed_mean_matrix ν
  let o : Fin d := Fin.ofNat d 0
  have hM : ∀ i j, 0 ≤ M i j := typed_mean_matrix_nonneg ν
  have hIr (h : M.IsIrreducible) : ∃ v w : Fin d → ℝ, (∀ i, 0 < v i) ∧
      (∀ i, 0 < w i) ∧ 0 ≤ typed_spectral_radius ν ∧
      M *ᵥ v = typed_spectral_radius ν • v ∧
      w ᵥ* M = typed_spectral_radius ν • w := by
    obtain ⟨r,hr,v,w,hv,hw,hvM,hwM,_,hrho⟩ :=
      MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices.irreducible_perron_vectors h o
    have he : typed_spectral_radius ν = r := by
      unfold typed_spectral_radius
      change (spectralRadius ℂ (M.map Complex.ofReal)).toReal = r
      rw [hrho,ENNReal.toReal_ofReal hr.le]
    exact ⟨v,w,hv,hw,he.symm ▸ hr.le,by rw [he]; exact hvM,by rw [he]; exact hwM⟩
  rcases subsingleton_or_nontrivial (Fin d) with hs|hn
  · letI := hs
    by_cases hp : 0 < M o o
    · apply hIr
      refine ⟨hM,?_⟩
      intro i j
      have hj : j = i := Subsingleton.elim _ _
      subst j
      letI : Quiver (Fin d) := M.toQuiver
      have hii : 0 < M i i := by rw [Subsingleton.elim i o]; exact hp
      exact ⟨Quiver.Path.nil.cons (PLift.up hii),by simp⟩
    · have hz : M = 0 := by
        ext i j
        change M i j = 0
        rw [Subsingleton.elim i o,Subsingleton.elim j o]
        exact le_antisymm (le_of_not_gt hp) (hM o o)
      have hrho : typed_spectral_radius ν = 0 := by
        unfold typed_spectral_radius
        change (spectralRadius ℂ (M.map Complex.ofReal)).toReal = 0
        rw [hz,Matrix.map_zero _ Complex.ofReal_zero,spectrum.spectralRadius_zero,ENNReal.toReal_zero]
      refine ⟨1,1,fun _ => zero_lt_one,fun _ => zero_lt_one,by rw [hrho],?_ ,?_⟩
      · change M *ᵥ 1 = typed_spectral_radius ν • 1
        rw [hz,hrho,Matrix.zero_mulVec,zero_smul]
      · change 1 ᵥ* M = typed_spectral_radius ν • 1
        rw [hz,hrho,vecMul_zero,zero_smul]
  · letI := hn
    apply hIr
    exact (MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices.irreducible_iff_stronglyConnected hM).mpr hc

theorem typed_survival_positive_all_of_connected {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hc : typed_mean_connected ν)
    (j : Fin d) (hj : 0 < typed_survival ν j) : ∀ i, 0 < typed_survival ν i := by
  let M := typed_mean_matrix ν
  letI : Quiver (Fin d) := M.toQuiver
  have hprop {a b : Fin d} (p : Quiver.Path a b) :
      0 < typed_survival ν b → 0 < typed_survival ν a := by
    induction p with
    | nil => exact id
    | @cons b c p e ih =>
      intro hh
      exact ih (typed_survival_of_mean_edge ν hfin b c e.down hh)
  intro i
  obtain ⟨p⟩ := hc i j
  exact hprop p hj

private theorem typed_survival_dot_nonnegative {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    0 ≤ w ⬝ᵥ typed_survival ν := Finset.sum_nonneg fun i _ =>
  mul_nonneg (hw i).le ((typed_survival_mem_cube ν).1 i)

private theorem typed_survival_dot_positive {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (hex : ∃ i, 0 < typed_survival ν i) :
    0 < w ⬝ᵥ typed_survival ν := by
  obtain ⟨i,hi⟩ := hex
  exact (Finset.sum_pos_iff_of_nonneg fun j _ =>
    mul_nonneg (hw j).le ((typed_survival_mem_cube ν).1 j)).mpr
    ⟨i,Finset.mem_univ _,mul_pos (hw i) hi⟩

/-- Subcritical spectral radius forces actual extinction with probability one
for every root type. The proof uses the left Perron direction and the
actual survival fixed point rather than assuming a conditional-mean law. -/
theorem typed_subcritical_extinction {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hc : typed_mean_connected ν)
    (hrho : typed_spectral_radius ν < 1) :
    typed_real_eventual_extinction ν = 1 := by
  obtain ⟨v,w,hv,hw,hr,hvM,hwM⟩ := typed_mean_perron ν hc
  let h := typed_survival ν
  have hle : w ⬝ᵥ h ≤ w ⬝ᵥ (typed_mean_matrix ν *ᵥ h) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (typed_survival_le_mean ν hfin i) (hw i).le
  rw [Matrix.dotProduct_mulVec,hwM,smul_dotProduct,smul_eq_mul] at hle
  funext i
  by_contra hi
  have hh := (typed_survival_mem_cube ν).1 i
  have hhi : 0 < typed_survival ν i := by
    apply lt_of_le_of_ne hh
    intro hz
    apply hi
    change 0 = 1-typed_real_eventual_extinction ν i at hz
    change typed_real_eventual_extinction ν i = 1
    linarith
  have hp : 0 < w ⬝ᵥ h := typed_survival_dot_positive ν w hw ⟨i,hhi⟩
  have hlt := mul_lt_of_lt_one_left hp hrho
  exact (not_lt_of_ge hle) hlt

/-- A critical irreducible type graph with positive probability of two
or more children for at least one type has almost-sure extinction. -/
theorem typed_critical_multiple_extinction {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hc : typed_mean_connected ν)
    (hrho : typed_spectral_radius ν = 1)
    (hbranch : ∃ i, 0 < ν i {k | 1 < ∑ j : Fin d,k j}) :
    typed_real_eventual_extinction ν = 1 := by
  obtain ⟨v,w,hv,hw,hr,hvM,hwM⟩ := typed_mean_perron ν hc
  obtain ⟨j,hj⟩ := hbranch
  obtain ⟨k,hk,hpk⟩ := typed_positive_event_has_atom ν j {k | 1 < ∑ j : Fin d,k j} hj
  let h := typed_survival ν
  funext i
  by_contra hi
  have hh := (typed_survival_mem_cube ν).1 i
  have hhi : 0 < h i := by
    apply lt_of_le_of_ne hh
    intro hz
    apply hi
    change 0 = 1-typed_real_eventual_extinction ν i at hz
    change typed_real_eventual_extinction ν i = 1
    linarith
  have hall : ∀ i, 0 < h i := typed_survival_positive_all_of_connected ν hfin hc i hhi
  have hstrict : h j < (typed_mean_matrix ν *ᵥ h) j := by
    change typed_survival ν j < _
    rw [typed_survival_fixed_defect ν j]
    exact typed_expected_defect_strict ν hfin hall (typed_survival_mem_cube ν).2 j k hpk hk
  have hlt : w ⬝ᵥ h < w ⬝ᵥ (typed_mean_matrix ν *ᵥ h) :=
    Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (typed_survival_le_mean ν hfin i) (hw i).le)
      ⟨j,Finset.mem_univ _, mul_lt_mul_of_pos_left hstrict (hw j)⟩
  rw [Matrix.dotProduct_mulVec,hwM,hrho,one_smul] at hlt
  exact lt_irrefl _ hlt

theorem typed_real_pgf_monoOn_cube {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i, IsProbabilityMeasure (ν i)] : MonotoneOn (typed_real_offspring_pgf ν) (Set.Icc 0 1) := by
  intro s hs t ht hst i
  rw [typed_real_offspring_pgf_eq_toReal ν hs.1,typed_real_offspring_pgf_eq_toReal ν ht.1]
  have ht' : (fun j => ENNReal.ofReal (t j)) ≤ 1 := fun j => ENNReal.ofReal_le_one.mpr (ht.2 j)
  exact ENNReal.toReal_mono
    (ne_of_lt ((typed_offspring_pgf_le_one ν ht' i).trans_lt ENNReal.one_lt_top))
    (typed_offspring_pgf_mono ν (fun j => ENNReal.ofReal_le_ofReal (hst j)) i)

private theorem typed_real_extinction_at_mem_cube {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)] (n : ℕ) :
    typed_real_extinction_at ν n ∈ Set.Icc 0 1 := by
  refine ⟨fun _ => ENNReal.toReal_nonneg,fun i => ?_⟩
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (typed_extinction_at_le_one ν n i)).trans_eq
    ENNReal.toReal_one

/-- A supersolution anywhere in the real unit cube dominates the actual
extinction vector, by comparing every genuine finite-generation iterate. -/
theorem typed_eventual_extinction_le_of_supersolution {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    {s : Fin d → ℝ} (hs : s ∈ Set.Icc 0 1) (hF : typed_real_offspring_pgf ν s ≤ s) :
    typed_real_eventual_extinction ν ≤ s := by
  have hrec (n : ℕ) : typed_real_extinction_at ν (n+1) =
      typed_real_offspring_pgf ν (typed_real_extinction_at ν n) := by
    rw [typed_real_extinction_at_iterate ν (n+1), Function.iterate_succ_apply',
      ← typed_real_extinction_at_iterate ν n]
  have hiter : ∀ n, typed_real_extinction_at ν n ≤ s := by
    intro n
    induction n with
    | zero => rw [typed_real_extinction_at_iterate]; exact hs.1
    | succ n ih =>
      rw [hrec]
      exact ((typed_real_pgf_monoOn_cube ν) (typed_real_extinction_at_mem_cube ν n) hs ih).trans hF
  intro i
  exact le_of_tendsto ((tendsto_pi_nhds.mp (typed_real_extinction_at_tendsto ν)) i)
    (Eventually.of_forall fun n => hiter n i)

private theorem directional_product_deriv {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    HasDerivAt (fun ε : ℝ => ∏ j ∈ s,(1-ε*v j)) (-∑ j ∈ s,v j) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | insert j s hj ih =>
    have hjD : HasDerivAt (fun ε : ℝ => 1-ε*v j) (-v j) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const (v j) |>.const_sub 1
    have hprod := hjD.mul ih
    convert hprod using 1
    · funext ε
      simp [Finset.prod_insert hj]
    · simp [Finset.sum_insert hj]
      ring

/-- At the zero perturbation, the derivative of the finite offspring
defect along v is exactly its weighted actual child count. -/
theorem typed_defect_directional_deriv {d : ℕ} (v : Fin d → ℝ) (k : TypeCounts d) :
    HasDerivAt (fun ε : ℝ => typed_defect (fun j => ε*v j) k)
      (typed_weight_sum v k) 0 := by
  have h := (directional_product_deriv (typed_children k) (fun c => v c.1)).const_sub (1:ℝ)
  convert h using 1
  · funext ε
    exact typed_defect_eq_children (fun j => ε*v j) k
  · rw [typed_weight_sum_eq_children,neg_neg]

private theorem directional_partial_defect_deriv {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (v : Fin d → ℝ) (i : Fin d)
    (S : Finset (TypeCounts d)) :
    HasDerivAt (fun ε : ℝ => ∑ k ∈ S, (ν i {k}).toReal *
      typed_defect (fun j => ε*v j) k)
      (∑ k ∈ S, (ν i {k}).toReal * typed_weight_sum v k) 0 := by
  have hh := HasDerivAt.sum (u := S) (A := fun k ε => (ν i {k}).toReal *
      typed_defect (fun j => ε*v j) k) (fun k _ => (typed_defect_directional_deriv v k).const_mul (ν i {k}).toReal)
  convert hh using 1
  funext ε
  simp [Finset.sum_apply]

private theorem weighted_mean_partial_witness {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (v : Fin d → ℝ) (i : Fin d)
    (hgt : v i < (typed_mean_matrix ν *ᵥ v) i) :
    ∃ S : Finset (TypeCounts d), v i < ∑ k ∈ S, (ν i {k}).toReal * typed_weight_sum v k := by
  have hs := typed_weight_mean_hasSum ν hfin v i
  change Tendsto (fun S : Finset (TypeCounts d) => ∑ k ∈ S,(ν i {k}).toReal*typed_weight_sum v k)
    atTop (𝓝 ((typed_mean_matrix ν *ᵥ v) i)) at hs
  exact (hs.eventually (Ioi_mem_nhds hgt)).exists

/-- Supercriticality yields a strict common supersolution strictly inside
the cube. We take derivatives only of finite partial offspring-law sums.
A finite witnessed directional mean greater than v_i suffices, avoiding
any unwarranted differentiation of an infinite series. -/
theorem typed_supercritical_supersolution {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (v : Fin d → ℝ)
    (hv : ∀ i, 0 < v i) (hMv : ∀ i, v i < (typed_mean_matrix ν *ᵥ v) i) :
    ∃ s : Fin d → ℝ, s ∈ Set.Icc 0 1 ∧ (∀ i, s i < 1) ∧
      typed_real_offspring_pgf ν s ≤ s := by
  classical
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, (fun j => ε*v j) ∈ Set.Icc 0 1 := by
    have hj : ∀ j : Fin d, ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ ε*v j ∧ ε*v j ≤ 1 := by
      intro j
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/v j from div_pos zero_lt_one (hv j))] with ε hε
      exact ⟨mul_nonneg hε.1.le (hv j).le,((lt_div_iff₀ (hv j)).mp hε.2).le⟩
    exact (Filter.eventually_all.mpr hj).mono fun ε h => ⟨fun j => (h j).1,fun j => (h j).2⟩
  have hpositive : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hlocal : ∀ i : Fin d, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε*v i < 1-typed_real_offspring_pgf ν (1-fun j => ε*v j) i := by
    intro i
    obtain ⟨S,hS⟩ := weighted_mean_partial_witness ν hfin v i (hMv i)
    let g : ℝ → ℝ := fun ε => ∑ k ∈ S,(ν i {k}).toReal*typed_defect (fun j => ε*v j) k
    let a := ∑ k ∈ S,(ν i {k}).toReal*typed_weight_sum v k
    have hD : HasDerivAt g a 0 := directional_partial_defect_deriv ν v i S
    have hzero : g 0 = 0 := by simp [g,typed_defect]
    have hsl : Tendsto (slope g 0) (𝓝[>] (0:ℝ)) (𝓝 a) :=
      hD.tendsto_slope.mono_left (nhdsWithin_mono _ fun ε hε => by
        change 0 < ε at hε
        exact hε.ne')
    have hlocal' : ∀ᶠ ε : ℝ in 𝓝[>] 0, v i < slope g 0 ε :=
      hsl.eventually (Ioi_mem_nhds hS)
    filter_upwards [hlocal',hpositive,hsmall] with ε hε hεpos hεsmall
    have hε' : v i < g ε / ε := by simpa [slope_def_field,hzero] using hε
    have hlt : ε*v i < g ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hεpos).mp hε'
    have hs := typed_defect_hasSum ν hεsmall i
    have hle := Summable.sum_le_tsum S
      (fun k _ => mul_nonneg ENNReal.toReal_nonneg (typed_defect_bounds hεsmall k).1) hs.summable
    rw [hs.tsum_eq] at hle
    exact hlt.trans_le hle
  obtain ⟨ε,hεpos,hεsmall,hεlarge⟩ :=
    (hpositive.and (hsmall.and (Filter.eventually_all.mpr hlocal))).exists
  refine ⟨1-(fun j => ε*v j),⟨fun j => sub_nonneg.mpr (hεsmall.2 j),
    fun j => sub_le_self _ (hεsmall.1 j)⟩,fun j => sub_lt_self _ (mul_pos hεpos (hv j)),?_⟩
  intro i
  have hh := hεlarge i
  change typed_real_offspring_pgf ν (1-fun j => ε*v j) i ≤ 1-ε*v i
  linarith

/-- The true single-ancestor process at every root type has positive
probability of indefinite survival when the irreducible mean spectral
radius exceeds one. -/
theorem typed_supercritical_survival {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hc : typed_mean_connected ν)
    (hrho : 1 < typed_spectral_radius ν) :
    ∀ i, 0 < typed_survival ν i := by
  obtain ⟨v,w,hv,hw,hr,hvM,hwM⟩ := typed_mean_perron ν hc
  have hMv : ∀ i, v i < (typed_mean_matrix ν *ᵥ v) i := by
    rw [hvM]
    intro i
    exact lt_mul_of_one_lt_left (hv i) hrho
  obtain ⟨s,hs,hlt,hF⟩ := typed_supercritical_supersolution ν hfin v hv hMv
  have hle := typed_eventual_extinction_le_of_supersolution ν hs hF
  intro i
  change 0 < 1-typed_real_eventual_extinction ν i
  exact sub_pos.mpr ((hle i).trans_lt (hlt i))

private theorem typed_weight_sum_one {d : ℕ} (k : TypeCounts d) :
    typed_weight_sum 1 k = ((∑ j : Fin d,k j):ℝ) := by
  simp [typed_weight_sum]

private theorem mass_zero_of_no_multiple {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (i : Fin d)
    (hn : ν i {k | 1 < ∑ j : Fin d,k j} = 0) (k : TypeCounts d)
    (hk : 1 < ∑ j : Fin d,k j) : (ν i {k}).toReal = 0 := by
  have he : ν i {k} = 0 :=
    measure_mono_null (fun l hl => by simpa [Set.mem_singleton_iff.mp hl] using hk) hn
  rw [he,ENNReal.toReal_zero]

private theorem at_most_one_term_le_mass {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (i : Fin d)
    (hn : ν i {k | 1 < ∑ j : Fin d,k j} = 0) (k : TypeCounts d) :
    (ν i {k}).toReal*typed_weight_sum 1 k ≤ (ν i {k}).toReal := by
  by_cases hk : 1 < ∑ j : Fin d,k j
  · simp [mass_zero_of_no_multiple ν i hn k hk]
  · rw [typed_weight_sum_one]
    have hle : ((∑ j : Fin d,k j):ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hk
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle

private theorem typed_row_sum_le_one_of_no_multiple {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hn : ∀ i, ν i {k | 1 < ∑ j : Fin d,k j} = 0) :
    typed_mean_matrix ν *ᵥ 1 ≤ 1 := by
  intro i
  change (typed_mean_matrix ν *ᵥ 1) i ≤ 1
  rw [← (typed_weight_mean_hasSum ν hfin 1 i).tsum_eq,← (typed_mass_hasSum ν i).tsum_eq]
  exact Summable.tsum_le_tsum (at_most_one_term_le_mass ν i (hn i))
    (typed_weight_mean_hasSum ν hfin 1 i).summable (typed_mass_hasSum ν i).summable

private theorem typed_critical_row_sum_one {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hc : typed_mean_connected ν)
    (hrho : typed_spectral_radius ν = 1)
    (hn : ∀ i, ν i {k | 1 < ∑ j : Fin d,k j} = 0) :
    typed_mean_matrix ν *ᵥ 1 = 1 := by
  obtain ⟨v,w,hv,hw,hr,hvM,hwM⟩ := typed_mean_perron ν hc
  have hle := typed_row_sum_le_one_of_no_multiple ν hfin hn
  have hdot : w ⬝ᵥ (typed_mean_matrix ν *ᵥ 1) = w ⬝ᵥ 1 := by
    rw [Matrix.dotProduct_mulVec,hwM,hrho,one_smul]
  funext i
  by_contra hi
  have hlt : (typed_mean_matrix ν *ᵥ 1) i < (1 : Fin d → ℝ) i := lt_of_le_of_ne (hle i) hi
  have hlt' : w ⬝ᵥ (typed_mean_matrix ν *ᵥ 1) < w ⬝ᵥ 1 :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hw j).le)
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left hlt (hw i)⟩
  rw [hdot] at hlt'
  exact lt_irrefl _ hlt'

private theorem typed_critical_no_multiple_exactly_one {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hc : typed_mean_connected ν)
    (hrho : typed_spectral_radius ν = 1)
    (hn : ∀ i, ν i {k | 1 < ∑ j : Fin d,k j} = 0) (i : Fin d) :
    ν i {k | ∑ j : Fin d,k j ≠ 1} = 0 := by
  have he := congrFun (typed_critical_row_sum_one ν hfin hc hrho hn) i
  change (typed_mean_matrix ν *ᵥ 1) i = 1 at he
  by_contra hne
  obtain ⟨k,hk,hpk⟩ := typed_positive_event_has_atom ν i {k | ∑ j : Fin d,k j ≠ 1} (pos_iff_ne_zero.mpr hne)
  change (∑ j : Fin d,k j) ≠ 1 at hk
  have hcnt : (∑ j : Fin d,k j) = 0 := by
    by_contra hp
    have hm : 1 < ∑ j : Fin d,k j := by omega
    rw [mass_zero_of_no_multiple ν i (hn i) k hm] at hpk
    exact (lt_irrefl _) hpk
  have hlt : (ν i {k}).toReal*typed_weight_sum 1 k < (ν i {k}).toReal := by
    rw [typed_weight_sum_one,← Nat.cast_sum,hcnt,Nat.cast_zero,mul_zero]
    exact hpk
  have hsum := Summable.tsum_lt_tsum (at_most_one_term_le_mass ν i (hn i)) hlt
    (typed_weight_mean_hasSum ν hfin 1 i).summable (typed_mass_hasSum ν i).summable
  rw [(typed_weight_mean_hasSum ν hfin 1 i).tsum_eq,(typed_mass_hasSum ν i).tsum_eq,he] at hsum
  exact lt_irrefl _ hsum

/-- A deterministic family with exactly one child at each possible
vertex has one actual individual in every generation. -/
theorem typed_generation_size_eq_one {d : ℕ} (x : TypedLabel d → TypeCounts d)
    (hx : ∀ v, (∑ j : Fin d, x v j) = 1) (n : ℕ) :
    typed_generation_size n x = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [typed_generation_size]
    have he : ∀ c, typed_generation_size n (typed_child_family x c) = 1 :=
      fun c => ih (typed_child_family x c) (fun v => hx (c::v))
    simp_rw [he]
    simp [typed_children,Finset.card_sigma,hx []]

/-- Critical case without multiple offspring: every type has one child
almost surely, and a genuine one-ancestor process stays at size one at
all finite generations simultaneously, almost surely. -/
theorem typed_critical_single_child_chain {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (hc : typed_mean_connected ν)
    (hrho : typed_spectral_radius ν = 1)
    (hn : ∀ i, ν i {k | 1 < ∑ j : Fin d,k j} = 0) :
    (∀ i, ν i {k | ∑ j : Fin d,k j = 1} = 1) ∧
    (∀ i, ∀ᵐ x ∂typed_tree_measure ν i, ∀ n, typed_generation_size n x = 1) := by
  have hz := typed_critical_no_multiple_exactly_one ν hfin hc hrho hn
  constructor
  · intro i
    have h := measure_add_measure_compl (μ := ν i)
      (s := {k : TypeCounts d | ∑ j : Fin d,k j = 1}) ((Set.to_countable _).measurableSet)
    change ν i {k | ∑ j : Fin d,k j = 1} + ν i {k | ∑ j : Fin d,k j ≠ 1} = ν i univ at h
    simpa [hz i] using h
  · intro i
    have hv : ∀ v : TypedLabel d, ∀ᵐ x ∂typed_tree_measure ν i, (∑ j : Fin d,x v j) = 1 := by
      intro v
      rw [ae_iff]
      change typed_tree_measure ν i ((fun x => x v) ⁻¹' {k | ∑ j : Fin d,k j ≠ 1}) = 0
      rw [← map_apply (measurable_pi_apply v) ((Set.to_countable _).measurableSet),
        typed_tree_coordinate_law]
      exact hz (label_type i v)
    have hall : ∀ᵐ x ∂typed_tree_measure ν i, ∀ v : TypedLabel d, (∑ j : Fin d,x v j) = 1 :=
      ae_all_iff.mpr hv
    exact hall.mono fun x hx n => typed_generation_size_eq_one x hx n

end MathLibrary.Probability.BranchingProcesses
