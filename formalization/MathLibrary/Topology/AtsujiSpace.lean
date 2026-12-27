import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Atsuji metric spaces
-/

open Set Filter Topology Metric TopologicalSpace

namespace MathLibrary.Topology.AtsujiSpace

variable {X : Type*} [MetricSpace X]

/-- Every continuous real-valued function is uniformly continuous. -/
def Atsuji (X : Type*) [MetricSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → UniformContinuous f

/-- It suffices to test continuous real-valued functions with range in [0,1]. -/
def BoundedUC (X : Type*) [MetricSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) → UniformContinuous f

/-- A sequence admits a convergent subsequence. -/
private def HasConvergentSubseq (u : ℕ → X) : Prop :=
  ∃ z : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z)

/-- Every sequence of distinct point pairs with distances tending to zero
has a common subsequence of both coordinates converging to the same point of
the ambient space. -/
def ClosePairCompact (X : Type*) [MetricSpace X] : Prop :=
  ∀ u v : ℕ → X, (∀ n, u n ≠ v n) →
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) →
    ∃ z : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 z) ∧ Tendsto (v ∘ φ) atTop (𝓝 z)

private theorem eventually_ne (u : ℕ → X) (h : ¬ HasConvergentSubseq u) (z : X) :
    ∀ᶠ n in atTop, u n ≠ z := by
  apply not_frequently.mp
  intro hf
  obtain ⟨φ, hφ, hval⟩ := extraction_of_frequently_atTop hf
  apply h
  refine ⟨z, φ, hφ, ?_⟩
  have he : u ∘ φ = fun _ => z := funext hval
  rw [he]
  exact tendsto_const_nhds

private theorem closed_range_of_noSubseq (u : ℕ → X) (h : ¬ HasConvergentSubseq u) :
    IsClosed (range u) := by
  apply isClosed_of_closure_subset
  intro z hz
  by_contra hnot
  have hcluster : MapClusterPt z atTop u := by
    apply mapClusterPt_iff_frequently.mpr
    intro s hs
    apply frequently_atTop.mpr
    intro N
    have hfin : (u '' Iio N).Finite := (Set.finite_Iio N).image u
    have hzne : z ∉ u '' Iio N := by
      rintro ⟨n, _, rfl⟩
      exact hnot ⟨n,rfl⟩
    have hnhds : s ∩ (u '' Iio N)ᶜ ∈ 𝓝 z :=
      inter_mem hs (hfin.isClosed.compl_mem_nhds hzne)
    obtain ⟨w, ⟨hws, hwout⟩, hw⟩ := mem_closure_iff_nhds.mp hz _ hnhds
    obtain ⟨n, rfl⟩ := hw
    refine ⟨n, ?_, hws⟩
    by_contra! hlt
    exact hwout ⟨n, hlt, rfl⟩
  exact h ⟨z, FirstCountableTopology.tendsto_subseq hcluster⟩

private theorem noSubseq_comp {u : ℕ → X} (h : ¬ HasConvergentSubseq u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ¬ HasConvergentSubseq (u ∘ φ) := by
  rintro ⟨z, ψ, hψ, hz⟩
  exact h ⟨z, φ ∘ ψ, hφ.comp hψ, hz⟩

private theorem disjoint_subseq (u v : ℕ → X)
    (hu : ¬ HasConvergentSubseq u) (hv : ¬ HasConvergentSubseq v)
    (hne : ∀ n, u n ≠ v n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Disjoint (range (u ∘ φ)) (range (v ∘ φ)) := by
  classical
  have aux (k : ℕ) :
      ∀ᶠ n in atTop, ∀ m ∈ Finset.range (k+1),
        u n ≠ v m ∧ v n ≠ u m := by
    apply (eventually_all_finset _).mpr
    intro m _
    exact (eventually_ne u hu (v m)).and (eventually_ne v hv (u m))
  have hpick (k : ℕ) :
      ∃ n > k, ∀ m ≤ k, u n ≠ v m ∧ v n ≠ u m := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (aux k)
    refine ⟨max N (k+1), ?_, ?_⟩
    · omega
    · intro m hm
      exact hN _ (le_max_left _ _) m (Finset.mem_range.mpr (by omega))
  choose next hnext havoid using hpick
  let φ : ℕ → ℕ := fun n => Nat.rec 0 (fun _ k => next k) n
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => hnext (φ n)
  refine ⟨φ, hφ, ?_⟩
  apply Set.disjoint_left.mpr
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  change v (φ j) = u (φ i) at hj
  rcases lt_trichotomy i j with hij | heq | hji
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hij))
    have hi : φ i ≤ φ j' := hφ.monotone (by omega)
    exact (havoid (φ j') (φ i) hi).2 hj
  · subst j
    exact hne _ hj.symm
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hji))
    have hj' : φ j ≤ φ i' := hφ.monotone (by omega)
    exact (havoid (φ i') (φ j) hj').1 hj.symm

private theorem atsuji_to_bounded : Atsuji X → BoundedUC X :=
  fun h f hf _ => h f hf

private theorem bounded_to_pairs : BoundedUC X → ClosePairCompact X := by
  intro h u v hne hd
  by_contra hno
  have hu : ¬ HasConvergentSubseq u := by
    rintro ⟨z, φ, hφ, hz⟩
    exact hno ⟨z, φ, hφ, hz, hz.congr_dist (hd.comp hφ.tendsto_atTop)⟩
  have hv : ¬ HasConvergentSubseq v := by
    rintro ⟨z, φ, hφ, hz⟩
    apply hu
    refine ⟨z, φ, hφ, hz.congr_dist ?_⟩
    have hdist := hd.comp hφ.tendsto_atTop
    simpa only [Function.comp_def, dist_comm (v _)] using hdist
  obtain ⟨φ, hφ, hdisj⟩ := disjoint_subseq u v hu hv hne
  have huClosed := closed_range_of_noSubseq (u ∘ φ) (noSubseq_comp hu hφ)
  have hvClosed := closed_range_of_noSubseq (v ∘ φ) (noSubseq_comp hv hφ)
  obtain ⟨f, hfu, hfv, hIcc⟩ := exists_continuous_zero_one_of_isClosed huClosed hvClosed hdisj
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuous_iff.mp (h f f.continuous hIcc) 1 zero_lt_one
  have hd' := hd.comp hφ.tendsto_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd' δ hδ
  have hdist := hN N le_rfl
  change dist (dist (u (φ N)) (v (φ N))) 0 < δ at hdist
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at hdist
  have hcontra := hsmall hdist
  have h₀ : f (u (φ N)) = 0 := hfu ⟨N,rfl⟩
  have h₁ : f (v (φ N)) = 1 := hfv ⟨N,rfl⟩
  rw [h₀, h₁] at hcontra
  norm_num [Real.dist_eq] at hcontra

private theorem pairs_to_atsuji : ClosePairCompact X → Atsuji X := by
  intro h f hf
  by_contra hnot
  rw [Metric.uniformContinuous_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hpick (n : ℕ) : ∃ x y : X,
      dist x y < 1 / ((n : ℝ)+1) ∧ ε ≤ dist (f x) (f y) := by
    exact hbad (1 / ((n : ℝ)+1)) (by positivity)
  choose u v hdist hsep using hpick
  have hne (n : ℕ) : u n ≠ v n := by
    intro he
    have hh := hsep n
    simp [he] at hh
    linarith
  have hd : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z, φ, hφ, hz, hzy⟩ := h u v hne hd
  have hlim := ((hf.tendsto z).comp hz).dist ((hf.tendsto z).comp hzy)
  rw [dist_self] at hlim
  have hzε : ε ≤ (0 : ℝ) := ge_of_tendsto hlim (Eventually.of_forall fun n => hsep (φ n))
  linarith

/-- Math Workspace anchor: h-1bb9f1499669a46d
All three Atsuji characterizations, with arbitrary nonempty metric spaces
(in fact the assertions also make sense on the empty space). -/
theorem atsuji_characterization :
    (Atsuji X ↔ BoundedUC X) ∧ (Atsuji X ↔ ClosePairCompact X) := by
  exact ⟨⟨atsuji_to_bounded, fun h => pairs_to_atsuji (bounded_to_pairs h)⟩,
    ⟨fun h => bounded_to_pairs (atsuji_to_bounded h), pairs_to_atsuji⟩⟩

end MathLibrary.Topology.AtsujiSpace
