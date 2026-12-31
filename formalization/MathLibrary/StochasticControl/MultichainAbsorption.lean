import MathLibrary.StochasticControl.ClosedCommunicatingClasses
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-! Absorption in closed sets and classes of arbitrary finite stochastic kernels. -/

open Filter
open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.AverageCost.Kernel

noncomputable section

variable {S : Type*} [Fintype S]

open Classical in
/-- The indicator of a set of states, regarded as a real column. -/
def stateIndicator (A : Finset S) (x : S) : ℝ := if x ∈ A then 1 else 0

omit [Fintype S] in
theorem stateIndicator_nonneg (A : Finset S) (x : S) : 0 ≤ stateIndicator A x := by
  classical
  by_cases hx : x ∈ A <;> simp [stateIndicator, hx]

omit [Fintype S] in
theorem stateIndicator_le_one (A : Finset S) (x : S) : stateIndicator A x ≤ 1 := by
  classical
  by_cases hx : x ∈ A <;> simp [stateIndicator, hx]

/-- The probability of being in a specified set by step `n` for a closed set. -/
def entryMass (P : Kernel S) (A : Finset S) (n : ℕ) (x : S) : ℝ :=
  (P.power n).expect (stateIndicator A) x

theorem entryMass_nonneg (P : Kernel S) (A : Finset S) (n : ℕ) (x : S) :
    0 ≤ P.entryMass A n x :=
  (P.power n x).mean_nonneg (stateIndicator_nonneg A)

theorem entryMass_le_one (P : Kernel S) (A : Finset S) (n : ℕ) (x : S) :
    P.entryMass A n x ≤ 1 := by
  simpa only [entryMass, Kernel.expect, Distribution.mean_const] using
    Discounted.mean_mono (P.power n x) (g := fun _ => 1) (stateIndicator_le_one A)

theorem weight_le_entryMass (P : Kernel S) {A : Finset S} {y : S} (hy : y ∈ A)
    (n : ℕ) (x : S) : (P.power n x).weight y ≤ P.entryMass A n x := by
  classical
  rw [← mean_atom]
  exact Discounted.mean_mono (P.power n x) (fun z => by
    by_cases hz : z = y
    · subst z
      simp [stateIndicator, atom, hy]
    · simpa [atom, hz] using stateIndicator_nonneg A z)

theorem IsClosed.entryMass_eq_one {P : Kernel S} {A : Finset S} (hA : P.IsClosed A)
    {x : S} (hx : x ∈ A) (n : ℕ) : P.entryMass A n x = 1 := by
  classical
  unfold entryMass Kernel.expect Distribution.mean
  rw [← (P.power n x).sum_eq_one]
  exact Finset.sum_congr rfl fun y _ => by
    by_cases hy : y ∈ A
    · simp [stateIndicator, hy]
    · simp [stateIndicator, hy, hA.power_weight_zero hx hy n]

theorem entryMass_eq_zero_of_excludes {P : Kernel S} {A B : Finset S}
    (hB : P.IsClosed B) {x : S} (hx : x ∈ B) (hAB : Disjoint A B) (n : ℕ) :
    P.entryMass A n x = 0 := by
  classical
  unfold entryMass Kernel.expect Distribution.mean
  apply Finset.sum_eq_zero
  intro y _
  by_cases hy : y ∈ A
  · have hyB : y ∉ B := fun hm => Finset.disjoint_left.mp hAB hy hm
    rw [hB.power_weight_zero hx hyB n, zero_mul]
  · simp [stateIndicator, hy]

theorem IsClosed.entryMass_mono {P : Kernel S} {A : Finset S} (hA : P.IsClosed A)
    (x : S) : Monotone (fun n => P.entryMass A n x) := by
  apply monotone_nat_of_le_succ
  intro n
  have hstep : stateIndicator A ≤ P.entryMass A 1 := by
    classical
    intro y
    by_cases hy : y ∈ A
    · simp [stateIndicator, hy, hA.entryMass_eq_one hy]
    · simpa [stateIndicator, hy] using P.entryMass_nonneg A 1 y
  have h := (P.power n).expect_mono hstep x
  simpa only [entryMass, P.power_expect_add n 1] using h

/-- Eventual entry probability, given by the increasing limit of finite-step masses. -/
def entryProbability (P : Kernel S) (A : Finset S) (x : S) : ℝ :=
  ⨆ n : ℕ, P.entryMass A n x

theorem IsClosed.tendsto_entryMass {P : Kernel S} {A : Finset S} (hA : P.IsClosed A) (x : S) :
    Tendsto (fun n => P.entryMass A n x) atTop (𝓝 (P.entryProbability A x)) :=
  tendsto_atTop_ciSup (hA.entryMass_mono x) ⟨1, fun _ ⟨n, hn⟩ => hn ▸ P.entryMass_le_one A n x⟩

theorem IsClosed.entryProbability_harmonic {P : Kernel S} {A : Finset S} (hA : P.IsClosed A) :
    P.expect (P.entryProbability A) = P.entryProbability A := by
  funext x
  have hsum : Tendsto (fun n => P.expect (P.entryMass A n) x) atTop
      (𝓝 (P.expect (P.entryProbability A) x)) := by
    unfold Kernel.expect Distribution.mean
    exact tendsto_finset_sum Finset.univ fun y _ =>
      tendsto_const_nhds.mul (hA.tendsto_entryMass y)
  have hshift := (hA.tendsto_entryMass x).comp (tendsto_add_atTop_nat 1)
  have he (n : ℕ) : P.expect (P.entryMass A n) x = P.entryMass A (n + 1) x := by
    unfold entryMass
    rw [power_succ_expect]
  exact tendsto_nhds_unique (by simpa only [he] using hsum) hshift

theorem IsClosed.entryProbability_eq_one {P : Kernel S} {A : Finset S} (hA : P.IsClosed A)
    {x : S} (hx : x ∈ A) : P.entryProbability A x = 1 := by
  exact tendsto_nhds_unique (by simpa only [hA.entryMass_eq_one hx] using hA.tendsto_entryMass x)
    tendsto_const_nhds

/-- The union of closed communicating classes, with transient complement. -/
def recurrentStates (P : Kernel S) : Finset S := by
  classical
  exact Finset.univ.biUnion (fun C : P.ClosedClass => C.val)

theorem mem_recurrentStates {P : Kernel S} {x : S} :
    x ∈ P.recurrentStates ↔ ∃ C : P.ClosedClass, x ∈ C.val := by
  classical
  simp [recurrentStates]

theorem isClosed_recurrentStates (P : Kernel S) : P.IsClosed P.recurrentStates := by
  intro x hx y hy
  obtain ⟨C, hC⟩ := mem_recurrentStates.mp hx
  exact mem_recurrentStates.mpr ⟨C, C.property.2.1 hC hy⟩

theorem stateIndicator_recurrent (P : Kernel S) (x : S) :
    (∑ C : P.ClosedClass, stateIndicator C.val x) = stateIndicator P.recurrentStates x := by
  classical
  by_cases hx : x ∈ P.recurrentStates
  · obtain ⟨C, hxC⟩ := mem_recurrentStates.mp hx
    rw [Finset.sum_eq_single C]
    · simp [stateIndicator, hxC, hx]
    · intro D _ hDC
      have hD : x ∉ D.val := fun h => hDC (ClosedClass.eq_of_mem h hxC)
      simp [stateIndicator, hD]
    · intro hC
      exact (hC (Finset.mem_univ C)).elim
  · have h (C : P.ClosedClass) : x ∉ C.val := fun hy => hx (mem_recurrentStates.mpr ⟨C, hy⟩)
    simp [stateIndicator, h, hx]

theorem harmonic_power {P : Kernel S} {f : S → ℝ} (hf : P.expect f = f) (n : ℕ) :
    (P.power n).expect f = f := by
  induction n with
  | zero => simp
  | succ n ih => rw [power_succ_expect, ih, hf]

/-- A harmonic column is ordered by its values on the closed classes. -/
theorem harmonic_le_of_recurrent [Nonempty S] {P : Kernel S} {f g : S → ℝ}
    (hf : P.expect f = f) (hg : P.expect g = g)
    (h : ∀ x ∈ P.recurrentStates, f x ≤ g x) : f ≤ g := by
  let d := f - g
  have hd : P.expect d = d := by dsimp only [d]; rw [expect_sub, hf, hg]
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  obtain ⟨C, y, hyC, n, hn⟩ := P.reaches_closedClass x
  have hmean : (P.power n x).mean (fun z => d x - d z) = 0 := by
    rw [(P.power n x).mean_sub, (P.power n x).mean_const]
    change d x - (P.power n).expect d x = 0
    rw [harmonic_power hd, sub_self]
  have he := (P.power n x).mean_eq_zero_iff
    (fun z => sub_nonneg.mpr (hx z (Finset.mem_univ z)))
  have hxy : d x = d y := sub_eq_zero.mp (he.mp hmean y hn)
  intro z
  exact sub_nonpos.mp ((hx z (Finset.mem_univ z)).trans
    (hxy.le.trans (sub_nonpos.mpr (h y (mem_recurrentStates.mpr ⟨C, hyC⟩)))))

theorem harmonic_eq_of_recurrent [Nonempty S] {P : Kernel S} {f g : S → ℝ}
    (hf : P.expect f = f) (hg : P.expect g = g)
    (h : ∀ x ∈ P.recurrentStates, f x = g x) : f = g :=
  le_antisymm (harmonic_le_of_recurrent hf hg fun x hx => (h x hx).le)
    (harmonic_le_of_recurrent hg hf fun x hx => (h x hx).ge)

theorem entryProbability_recurrent [Nonempty S] (P : Kernel S) :
    P.entryProbability P.recurrentStates = fun _ => 1 :=
  harmonic_eq_of_recurrent P.isClosed_recurrentStates.entryProbability_harmonic
    (P.expect_const 1) (fun _ hx => P.isClosed_recurrentStates.entryProbability_eq_one hx)

/-- Math Workspace anchor: h-28bae21641ef9850

The entry probabilities of the closed classes sum to one. -/
theorem sum_class_entryProbabilities [Nonempty S] (P : Kernel S) (x : S) :
    ∑ C : P.ClosedClass, P.entryProbability C.val x = 1 := by
  have hsum := tendsto_finset_sum (Finset.univ : Finset P.ClosedClass) fun C _ =>
    C.property.2.1.tendsto_entryMass x
  have he (n : ℕ) : (∑ C : P.ClosedClass, P.entryMass C.val n x) = P.entryMass P.recurrentStates n x := by
    unfold entryMass Kernel.expect
    rw [← mean_finite_sum]
    exact congrArg (P.power n x).mean (funext P.stateIndicator_recurrent)
  rw [← congrFun P.entryProbability_recurrent x]
  exact tendsto_nhds_unique (by simpa only [he] using hsum)
    (P.isClosed_recurrentStates.tendsto_entryMass x)

/-- Each closed class gives its own boundary value of the entry probabilities. -/
theorem class_entryProbability_boundary {P : Kernel S} (C D : P.ClosedClass)
    {x : S} (hx : x ∈ D.val) :
    P.entryProbability C.val x = @ite ℝ (C = D) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hCD : C = D
  · subst D
    simp [C.property.2.1.entryProbability_eq_one hx]
  · have hdis : Disjoint C.val D.val := Finset.disjoint_left.mpr fun _ hC hD =>
      hCD (ClosedClass.eq_of_mem hC hD)
    have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (P.entryProbability C.val x)) := by
      simpa only [entryMass_eq_zero_of_excludes D.property.2.1 hx hdis] using
        C.property.2.1.tendsto_entryMass x
    rw [if_neg hCD]
    exact tendsto_nhds_unique hlim tendsto_const_nhds

end

end MathLibrary.StochasticControl.AverageCost.Kernel
