import MathLibrary.LinearAlgebra.PerronFrobenius
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Periods of irreducible nonnegative matrices and cyclic limits

The walk uses the edge orientation of `Matrix.toQuiver`: a positive entry in row `i`
and column `j` is an arrow from `i` to `j`. Irreducibility uses positive walk lengths,
including for returns to the same vertex.
-/

namespace MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

open Matrix Quiver

variable {ι : Type*} {A : Matrix ι ι ℝ} {i j o : ι}

/-- A directed walk through positive entries. Vertices and arrows may repeat. -/
abbrev Walk (A : Matrix ι ι ℝ) (i j : ι) := @Quiver.Path ι A.toQuiver i j

private def quiverReturnLengths (Q : Quiver ι) (o : ι) : Set ℕ :=
  {k | 0 < k ∧ Nonempty {p : @Path ι Q o o // @Path.length ι Q o o p = k}}

/-- The set of lengths of positive-length walks that start and end at `o`. -/
def returnLengths (A : Matrix ι ι ℝ) (o : ι) : Set ℕ := quiverReturnLengths A.toQuiver o

/-- The period computed at the vertex `o`. -/
noncomputable def periodAt (A : Matrix ι ι ℝ) (o : ι) : ℕ := Nat.setGcd (returnLengths A o)

theorem periodAt_pos (hA : A.IsIrreducible) (o : ι) : 0 < periodAt A o := by
  letI : Quiver ι := A.toQuiver
  obtain ⟨p, hp⟩ := hA.connected o o
  refine Nat.pos_of_ne_zero fun h => ?_
  have hm : p.length ∈ returnLengths A o := ⟨hp, ⟨⟨p, rfl⟩⟩⟩
  have hz := (Nat.setGcd_eq_zero_iff.mp h) hm
  exact (Nat.ne_of_gt hp) (Set.mem_singleton_iff.mp hz)

theorem periodAt_dvd_length (p : Walk A o o) :
    letI : Quiver ι := A.toQuiver
    periodAt A o ∣ p.length := by
  letI : Quiver ι := A.toQuiver
  by_cases h : p.length = 0
  · rw [h]
    exact dvd_zero _
  · exact Nat.setGcd_dvd_of_mem (s := returnLengths A o) ⟨Nat.pos_of_ne_zero h, ⟨⟨p, rfl⟩⟩⟩

private theorem periodAt_dvd_periodAt (hA : A.IsIrreducible) (i j : ι) :
    periodAt A i ∣ periodAt A j := by
  letI : Quiver ι := A.toQuiver
  obtain ⟨u, _⟩ := hA.connected i j
  obtain ⟨v, _⟩ := hA.connected j i
  refine Nat.dvd_setGcd_iff.mpr ?_
  rintro k ⟨_, ⟨⟨t, rfl⟩⟩⟩
  have hbase : periodAt A i ∣ u.length + v.length := by
    simpa only [Path.length_comp] using periodAt_dvd_length (u.comp v)
  have hwithReturn : periodAt A i ∣ u.length + v.length + t.length := by
    simpa only [Path.length_comp, add_right_comm] using periodAt_dvd_length ((u.comp t).comp v)
  exact (Nat.dvd_add_iff_right hbase).mpr hwithReturn

/-- The gcd of the return lengths is independent of the starting vertex (Lemma 34.2). -/
theorem periodAt_eq (hA : A.IsIrreducible) (i j : ι) : periodAt A i = periodAt A j :=
  Nat.dvd_antisymm (periodAt_dvd_periodAt hA i j) (periodAt_dvd_periodAt hA j i)

private noncomputable def referenceWalk (hA : A.IsIrreducible) (i j : ι) : Walk A i j :=
  Classical.choose (hA.connected i j)

/-- The class of `i` is the residue of the length of a walk from `o` to `i`. -/
noncomputable def classOf (hA : A.IsIrreducible) (o i : ι) : ZMod (periodAt A o) :=
  letI : Quiver ι := A.toQuiver
  ((referenceWalk hA o i).length : ZMod (periodAt A o))

private theorem closed_length_cast (p : Walk A o o) :
    letI : Quiver ι := A.toQuiver
    (p.length : ZMod (periodAt A o)) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (periodAt_dvd_length p)

/-- Every reference walk gives the same label, including the length-zero walk at `o`. -/
theorem classOf_eq_cast_length (hA : A.IsIrreducible) (p : Walk A o i) :
    letI : Quiver ι := A.toQuiver
    classOf hA o i = (p.length : ZMod (periodAt A o)) := by
  letI : Quiver ι := A.toQuiver
  let r := referenceWalk hA i o
  have pref := closed_length_cast ((referenceWalk hA o i).comp r)
  have h := closed_length_cast (p.comp r)
  simp only [Path.length_comp, Nat.cast_add] at pref h
  unfold classOf
  exact add_right_cancel (pref.trans h.symm)

@[simp] theorem classOf_self (hA : A.IsIrreducible) (o : ι) : classOf hA o o = 0 := by
  letI : Quiver ι := A.toQuiver
  simpa using classOf_eq_cast_length hA (Path.nil : Walk A o o)

/-- A walk of length `k` advances its class by `k` modulo the period (Lemma 34.2). -/
theorem classOf_walk (hA : A.IsIrreducible) (o : ι) (p : Walk A i j) :
    letI : Quiver ι := A.toQuiver
    classOf hA o j = classOf hA o i + (p.length : ZMod (periodAt A o)) := by
  letI : Quiver ι := A.toQuiver
  simpa only [Path.length_comp, Nat.cast_add, classOf] using
    classOf_eq_cast_length hA ((referenceWalk hA o i).comp p)

/-- Each arrow advances one class. -/
theorem classOf_edge (hA : A.IsIrreducible) (o : ι) (hij : 0 < A i j) :
    classOf hA o j = classOf hA o i + 1 := by
  letI : Quiver ι := A.toQuiver
  let e : i ⟶ j := PLift.up hij
  simpa using classOf_walk hA o e.toPath

/-- The period labels are all attained, so their fibres give exactly `d` nonempty classes. -/
theorem classOf_surjective (hA : A.IsIrreducible) (o : ι) : Function.Surjective (classOf hA o) := by
  letI : Quiver ι := A.toQuiver
  letI : NeZero (periodAt A o) := ⟨(periodAt_pos hA o).ne'⟩
  intro c
  obtain ⟨p, hp⟩ := hA.connected o o
  have hle : periodAt A o ≤ p.length := Nat.le_of_dvd hp (periodAt_dvd_length p)
  obtain ⟨i, u, _, _, hu⟩ := p.exists_eq_comp_of_le_length (c.val_lt.le.trans hle)
  exact ⟨i, (classOf_eq_cast_length hA u).trans (by rw [hu, ZMod.natCast_zmod_val])⟩

/-- A positive entry of any power joins the prescribed pair of residue classes. -/
theorem classOf_pow_pos [Fintype ι] [DecidableEq ι] (hA : A.IsIrreducible) (o : ι)
    {k : ℕ} (hij : 0 < (A ^ k) i j) : classOf hA o j = classOf hA o i + (k : ZMod (periodAt A o)) := by
  obtain ⟨⟨p, rfl⟩⟩ := (Matrix.pow_apply_pos_iff_nonempty_path hA.nonneg k i j).mp hij
  exact classOf_walk hA o p

/-- Entries outside the prescribed cyclic class are zero at every power. -/
theorem pow_apply_eq_zero_of_class_ne [Fintype ι] [DecidableEq ι]
    (hA : A.IsIrreducible) (o : ι) {k : ℕ}
    (h : classOf hA o j ≠ classOf hA o i + (k : ZMod (periodAt A o))) : (A ^ k) i j = 0 :=
  le_antisymm (le_of_not_gt (fun hpos => h (classOf_pow_pos hA o hpos)))
    (Matrix.pow_apply_nonneg hA.nonneg k i j)

private def closedWalkLengths (A : Matrix ι ι ℝ) (o : ι) : AddSubmonoid ℕ where
  carrier := letI : Quiver ι := A.toQuiver; {k | Nonempty {p : Walk A o o // p.length = k}}
  zero_mem' := by
    letI : Quiver ι := A.toQuiver
    exact ⟨⟨Path.nil, rfl⟩⟩
  add_mem' := by
    letI : Quiver ι := A.toQuiver
    rintro _ _ ⟨⟨p, rfl⟩⟩ ⟨⟨q, rfl⟩⟩
    exact ⟨⟨p.comp q, Path.length_comp _ _⟩⟩

/-- All sufficiently large multiples of the period occur as return lengths, possibly zero. -/
theorem eventually_large_closed_walk_lengths (A : Matrix ι ι ℝ) (o : ι) :
    letI : Quiver ι := A.toQuiver
    ∃ N : ℕ, ∀ k ≥ N, periodAt A o ∣ k → Nonempty {p : Walk A o o // p.length = k} := by
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (returnLengths A o)
  have hcl : AddSubmonoid.closure (returnLengths A o) ≤ closedWalkLengths A o :=
    AddSubmonoid.closure_le.mpr fun _ hk => hk.2
  exact ⟨N, fun k hk hd => hcl (hN k hk hd)⟩

/-- For all large enough exponents, every entry allowed by the cyclic classes is positive
(Proposition 34.4). The lower bound works simultaneously for every row and column. -/
theorem eventually_pow_pos_iff_class [Fintype ι] [DecidableEq ι]
    (hA : A.IsIrreducible) (o : ι) : ∃ N : ℕ, ∀ k ≥ N, ∀ i j,
    0 < (A ^ k) i j ↔ classOf hA o j = classOf hA o i + (k : ZMod (periodAt A o)) := by
  letI : Quiver ι := A.toQuiver
  obtain ⟨N, hN⟩ := eventually_large_closed_walk_lengths A o
  let threshold (ij : ι × ι) : ℕ :=
    N + ((referenceWalk hA ij.1 o).length + (referenceWalk hA o ij.2).length)
  refine ⟨Finset.univ.sup threshold, fun k hk i j => ⟨classOf_pow_pos hA o, ?_⟩⟩
  intro hclass
  let u := referenceWalk hA i o
  let v := referenceWalk hA o j
  have huv : N + (u.length + v.length) ≤ k :=
    (Finset.le_sup (f := threshold) (Finset.mem_univ (i, j))).trans hk
  have hbase : u.length + v.length ≤ k := by omega
  let rest := k - (u.length + v.length)
  have hrest : N ≤ rest := by dsimp [rest]; omega
  have hpath := classOf_walk hA o (u.comp v)
  rw [Path.length_comp] at hpath
  have hlength : ((u.length + v.length : ℕ) : ZMod (periodAt A o)) = (k : ZMod (periodAt A o)) :=
    add_left_cancel (hpath.symm.trans hclass)
  have hcast : (rest : ZMod (periodAt A o)) = 0 := by
    dsimp [rest]
    rw [Nat.cast_sub hbase, hlength, sub_self]
  obtain ⟨⟨p, hp⟩⟩ := hN rest hrest ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  apply (Matrix.pow_apply_pos_iff_nonempty_path hA.nonneg k i j).mpr
  refine ⟨⟨(u.comp p).comp v, ?_⟩⟩
  simp only [Path.length_comp, hp]
  dsimp [rest]
  omega

/-- An irreducible nonnegative matrix is primitive exactly when its period is one. -/
theorem isPrimitive_iff_periodAt_eq_one [Fintype ι] [DecidableEq ι]
    (hA : A.IsIrreducible) (o : ι) : A.IsPrimitive ↔ periodAt A o = 1 := by
  constructor
  · rintro ⟨_, k, _, hpos⟩
    have hall : Subsingleton (ZMod (periodAt A o)) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨i, rfl⟩ := classOf_surjective hA o a
      obtain ⟨j, rfl⟩ := classOf_surjective hA o b
      exact (classOf_pow_pos hA o (hpos o i)).trans (classOf_pow_pos hA o (hpos o j)).symm
    exact ZMod.subsingleton_iff.mp hall
  · intro h
    obtain ⟨N, hN⟩ := eventually_pow_pos_iff_class hA o
    letI : Subsingleton (ZMod (periodAt A o)) := ZMod.subsingleton_iff.mpr h
    exact ⟨hA.nonneg, N + 1, by omega, fun i j =>
      (hN (N + 1) (by omega) i j).mpr (Subsingleton.elim _ _)⟩

end MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

namespace MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

open Matrix Finset Filter Set Topology
open MathLibrary.LinearAlgebra.PerronFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : Matrix ι ι ℝ}

omit [DecidableEq ι] in
private theorem positive_approximation_normalized (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 < B i j) :
    ∃ r ≥ (0 : ℝ), ∃ v w : ι → ℝ, v ∈ stdSimplex ℝ ι ∧ w ∈ stdSimplex ℝ ι ∧
      B *ᵥ v = r • v ∧ w ᵥ* B = r • w := by
  obtain ⟨r, hr, v, w, hv, hw, hBv, hwB⟩ := exists_positive_perron_pair B hB
  let sv := ∑ i, v i
  let sw := ∑ i, w i
  have hsv : 0 < sv := sum_pos (fun i _ => hv i) univ_nonempty
  have hsw : 0 < sw := sum_pos (fun i _ => hw i) univ_nonempty
  refine ⟨r, hr.le, sv⁻¹ • v, sw⁻¹ • w, ⟨fun i => mul_nonneg (inv_nonneg.mpr hsv.le) (hv i).le,
    ?_⟩, ⟨fun i => mul_nonneg (inv_nonneg.mpr hsw.le) (hw i).le, ?_⟩, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hsv.ne'
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hsw.ne'
  · rw [Matrix.mulVec_smul, hBv, smul_comm]
  · rw [Matrix.smul_vecMul, hwB, smul_comm]

omit [DecidableEq ι] [Nonempty ι] in
private theorem normalized_perron_bound {B : Matrix ι ι ℝ} {r c : ℝ} {v : ι → ℝ}
    (hB : ∀ i j, B i j ≤ c) (hv : v ∈ stdSimplex ℝ ι) (hBv : B *ᵥ v = r • v) :
    r ≤ Fintype.card ι * c := by
  calc
    r = ∑ i, (r • v) i := by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hv.2, mul_one]
    _ = ∑ i, (B *ᵥ v) i := by rw [hBv]
    _ ≤ ∑ _ : ι, c := by
      apply sum_le_sum
      intro i _
      change ∑ j, B i j * v j ≤ c
      calc
        _ ≤ ∑ j, c * v j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hB i j) (hv.1 j)
        _ = c := by rw [← mul_sum, hv.2, mul_one]
    _ = _ := by simp

omit [DecidableEq ι] in
private theorem exists_nonnegative_perron_pair (hA : ∀ i j, 0 ≤ A i j) :
    ∃ r ≥ (0 : ℝ), ∃ v w : ι → ℝ, v ∈ stdSimplex ℝ ι ∧ w ∈ stdSimplex ℝ ι ∧
      A *ᵥ v = r • v ∧ w ᵥ* A = r • w := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let B (n : ℕ) : Matrix ι ι ℝ := fun i j => A i j + ε n
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεle (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hB (n : ℕ) (i j : ι) : 0 < B n i j := add_pos_of_nonneg_of_pos (hA i j) (hεpos n)
  choose r hr v w hv hw hBv hwB using fun n => positive_approximation_normalized (B n) (hB n)
  let c : ℝ := (∑ i : ι, ∑ j : ι, A i j) + 1
  have hBb (n : ℕ) (i j : ι) : B n i j ≤ c := by
    have ha : A i j ≤ ∑ k : ι, ∑ l : ι, A k l :=
      (single_le_sum (f := A i) (fun j _ => hA i j) (mem_univ j)).trans
        (single_le_sum (f := fun k => ∑ l, A k l) (fun k _ => sum_nonneg (fun l _ => hA k l)) (mem_univ i))
    exact add_le_add ha (hεle n)
  let X (n : ℕ) := (r n, v n, w n)
  have hCompact : IsCompact (Icc (0 : ℝ) (Fintype.card ι * c) ×ˢ
      (stdSimplex ℝ ι ×ˢ stdSimplex ℝ ι)) :=
    isCompact_Icc.prod ((isCompact_stdSimplex ℝ ι).prod (isCompact_stdSimplex ℝ ι))
  obtain ⟨x, hx, φ, hφ, hX⟩ := hCompact.tendsto_subseq (x := X) fun n =>
    ⟨⟨hr n, normalized_perron_bound (hBb n) (hv n) (hBv n)⟩, hv n, hw n⟩
  change Tendsto (fun n => (r (φ n), v (φ n), w (φ n))) atTop (𝓝 x) at hX
  have hrlim : Tendsto (fun n => r (φ n)) atTop (𝓝 x.1) :=
    (continuous_fst.tendsto x).comp hX
  have hvlim (i : ι) : Tendsto (fun n => v (φ n) i) atTop (𝓝 (x.2.1 i)) :=
    (continuous_apply i |>.comp (continuous_fst.comp continuous_snd) |>.tendsto x).comp hX
  have hwlim (i : ι) : Tendsto (fun n => w (φ n) i) atTop (𝓝 (x.2.2 i)) :=
    (continuous_apply i |>.comp (continuous_snd.comp continuous_snd) |>.tendsto x).comp hX
  have hεlim : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hBl (i j : ι) : Tendsto (fun n => B (φ n) i j) atTop (𝓝 (A i j)) := by
    simpa only [B, add_zero] using hεlim.const_add (A i j)
  refine ⟨x.1, hx.1.1, x.2.1, x.2.2, hx.2.1, hx.2.2, ?_, ?_⟩
  · funext i
    have hL : Tendsto (fun n => (B (φ n) *ᵥ v (φ n)) i) atTop (𝓝 ((A *ᵥ x.2.1) i)) := by
      simpa only [Matrix.mulVec, dotProduct] using tendsto_finset_sum _
        (fun j _ => (hBl i j).mul (hvlim j))
    have hR : Tendsto (fun n => (B (φ n) *ᵥ v (φ n)) i) atTop (𝓝 ((x.1 • x.2.1) i)) := by
      simpa only [hBv, Pi.smul_apply, smul_eq_mul] using hrlim.mul (hvlim i)
    exact tendsto_nhds_unique hL hR
  · funext j
    have hL : Tendsto (fun n => (w (φ n) ᵥ* B (φ n)) j) atTop (𝓝 ((x.2.2 ᵥ* A) j)) := by
      simpa only [Matrix.vecMul, dotProduct] using tendsto_finset_sum _
        (fun i _ => (hwlim i).mul (hBl i j))
    have hR : Tendsto (fun n => (w (φ n) ᵥ* B (φ n)) j) atTop (𝓝 ((x.1 • x.2.2) j)) := by
      simpa only [hwB, Pi.smul_apply, smul_eq_mul] using hrlim.mul (hwlim j)
    exact tendsto_nhds_unique hL hR

omit [Nonempty ι] in
private theorem mulVec_pow_eigen {R : Type*} [CommSemiring R] {B : Matrix ι ι R}
    {r : R} {v : ι → R} (h : B *ᵥ v = r • v) (k : ℕ) : B ^ k *ᵥ v = r ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]

omit [Nonempty ι] in
private theorem pos_of_irreducible_simplex_eigen (hA : A.IsIrreducible) {r : ℝ} {v : ι → ℝ}
    (hv : v ∈ stdSimplex ℝ ι) (hAv : A *ᵥ v = r • v) : (∀ i, 0 < v i) ∧ 0 < r := by
  obtain ⟨j, -, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hv.1 i)).mp
    (show 0 < ∑ i, v i by rw [hv.2]; norm_num)
  have hprod (i : ι) : ∃ k > 0, 0 < (r ^ k * v i) := by
    obtain ⟨k, hk, hij⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i j
    have hpos : 0 < (A ^ k *ᵥ v) i := by
      change 0 < ∑ l, (A ^ k) i l * v l
      exact (Finset.sum_pos_iff_of_nonneg (fun l _ => mul_nonneg
        (Matrix.pow_apply_nonneg hA.nonneg k i l) (hv.1 l))).mpr ⟨j, mem_univ _, mul_pos hij hj⟩
    exact ⟨k, hk, by rwa [mulVec_pow_eigen hAv k] at hpos⟩
  have hvpos (i : ι) : 0 < v i := by
    obtain ⟨k, hk, h⟩ := hprod i
    exact lt_of_le_of_ne (hv.1 i) (fun h0 => by simp [← h0] at h)
  have hrow : ∃ l, 0 < A j l := by
    letI : Quiver ι := Aᵀ.toQuiver
    obtain ⟨p, hp⟩ := hA.transpose.connected j j
    cases p with
    | nil => simp at hp
    | @cons l _ p e => exact ⟨l, e.down⟩
  obtain ⟨l, hl⟩ := hrow
  have hpos : 0 < (A *ᵥ v) j := by
    change 0 < ∑ k, A j k * v k
    exact (Finset.sum_pos_iff_of_nonneg (fun k _ => mul_nonneg (hA.nonneg j k) (hv.1 k))).mpr
      ⟨l, mem_univ _, mul_pos hl (hvpos l)⟩
  rw [hAv] at hpos
  exact ⟨hvpos, pos_of_mul_pos_left hpos (hv.1 j)⟩

/-- The positive perturbation has a subsequential limit in the closed simplex. Irreducibility
forces both limiting vectors and the common eigenvalue to be strictly positive (Proposition 34.1). -/
theorem exists_irreducible_positive_perron_pair (hA : A.IsIrreducible) :
    ∃ r > (0 : ℝ), ∃ v w : ι → ℝ, v ∈ stdSimplex ℝ ι ∧ w ∈ stdSimplex ℝ ι ∧
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ A *ᵥ v = r • v ∧ w ᵥ* A = r • w := by
  obtain ⟨r, _, v, w, hv, hw, hAv, hwA⟩ := exists_nonnegative_perron_pair hA.nonneg
  have hwT : Aᵀ *ᵥ w = r • w := by rwa [Matrix.mulVec_transpose]
  exact ⟨r, (pos_of_irreducible_simplex_eigen hA hv hAv).2, v, w, hv, hw,
    (pos_of_irreducible_simplex_eigen hA hv hAv).1,
    (pos_of_irreducible_simplex_eigen hA.transpose hw hwT).1, hAv, hwA⟩

end MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

namespace MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

open Matrix Finset Filter Topology
open MathLibrary.LinearAlgebra.PerronFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

private theorem stationary_pow {π : ι → ℝ} (hπ : π ᵥ* P = π) (k : ℕ) : π ᵥ* P ^ k = π := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ]

omit [DecidableEq ι] in
private theorem sum_subtype_eq_sum_when_zero (f : ι → ℝ) (p : ι → Prop) [DecidablePred p]
    (h : ∀ i, ¬ p i → f i = 0) : ∑ i : {i // p i}, f i = ∑ i, f i := by
  calc
    _ = ∑ i ∈ Finset.univ.filter p, f i := by
      simpa only [Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) f (p := p))
    _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => h i (by simpa using hi)

/-- The stationary mass of a cyclic class. -/
noncomputable def classMass (hP : P.IsIrreducible) (o : ι) (π : ι → ℝ)
    (c : ZMod (periodAt P o)) : ℝ := ∑ i : {i // classOf hP o i = c}, π i

/-- A stationary probability gives each cyclic class mass `1/d`. -/
theorem stationary_classMass (hP : P.IsIrreducible) (o : ι)
    (hS : P ∈ Matrix.rowStochastic ℝ ι) {π : ι → ℝ} (hs : π ᵥ* P = π)
    (hπsum : ∑ i, π i = 1) (c : ZMod (periodAt P o)) :
    classMass hP o π c = (periodAt P o : ℝ)⁻¹ := by
  letI : NeZero (periodAt P o) := ⟨(periodAt_pos hP o).ne'⟩
  let C := classOf hP o
  let m := classMass hP o π
  have hzero {i j : ι} (h : C j ≠ C i + 1) : P i j = 0 := by
    apply le_antisymm _ (hP.nonneg i j)
    exact le_of_not_gt fun hpos => h (classOf_edge hP o hpos)
  have hshift (a : ZMod (periodAt P o)) : m (a + 1) = m a := by
    change (∑ j : {j // C j = a + 1}, π j) = ∑ i : {i // C i = a}, π i
    calc
      _ = ∑ j : {j // C j = a + 1}, ∑ i : ι, π i * P i j := by
        apply sum_congr rfl
        intro j _
        exact (congrFun hs j).symm
      _ = ∑ i : ι, ∑ j : {j // C j = a + 1}, π i * P i j := sum_comm
      _ = ∑ i : {i // C i = a}, ∑ j : {j // C j = a + 1}, π i * P i j := by
        symm
        apply sum_subtype_eq_sum_when_zero (fun i => ∑ j : {j // C j = a + 1}, π i * P i j)
          (fun i => C i = a)
        intro i hi
        apply sum_eq_zero
        intro j _
        have hj : C (j : ι) ≠ C i + 1 := fun h => hi (add_right_cancel (h.symm.trans j.property))
        rw [hzero hj, mul_zero]
      _ = ∑ i : {i // C i = a}, π i := by
        apply sum_congr rfl
        intro i _
        rw [← mul_sum, sum_subtype_eq_sum_when_zero]
        · rw [Matrix.sum_row_of_mem_rowStochastic hS, mul_one]
        · intro j hj
          exact hzero (by simpa only [i.property] using hj)
  have heq (a : ZMod (periodAt P o)) : m a = m 0 := by
    rw [← ZMod.natCast_zmod_val a]
    induction a.val with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, hshift, ih]
  have htotal : ∑ a, m a = 1 := (Fintype.sum_fiberwise C π).trans hπsum
  rw [show (∑ a, m a) = (periodAt P o : ℝ) * m 0 by simp_rw [heq]; simp [ZMod.card]] at htotal
  have hd : (periodAt P o : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (periodAt_pos hP o).ne'
  change m c = _
  rw [heq, ← one_div, eq_div_iff hd, mul_comm, htotal]

/-- The block of `P^d` indexed by the actual vertices of a cyclic class. -/
noncomputable def cyclicBlock (hP : P.IsIrreducible) (o : ι) (c : ZMod (periodAt P o)) :
    Matrix {i // classOf hP o i = c} {i // classOf hP o i = c} ℝ :=
  (P ^ periodAt P o).submatrix Subtype.val Subtype.val

private theorem pow_eq_zero_of_class_ne_dvd (hP : P.IsIrreducible) (o : ι)
    {n : ℕ} (hd : periodAt P o ∣ n) {i j : ι} (h : classOf hP o j ≠ classOf hP o i) :
    (P ^ n) i j = 0 := by
  apply pow_apply_eq_zero_of_class_ne hP o
  simpa only [(ZMod.natCast_eq_zero_iff _ _).mpr hd, add_zero] using h

/-- Restricting a power of `P^d` to a cyclic class agrees with powering the restricted block. -/
theorem cyclicBlock_pow (hP : P.IsIrreducible) (o : ι) (c : ZMod (periodAt P o)) (k : ℕ) :
    cyclicBlock hP o c ^ k = (P ^ (k * periodAt P o)).submatrix Subtype.val Subtype.val := by
  induction k with
  | zero => simp [Matrix.submatrix_one _ Subtype.val_injective]
  | succ k ih =>
    rw [pow_succ, ih, Nat.succ_mul, pow_add]
    ext i j
    change (∑ l : {l // classOf hP o l = c}, (P ^ (k * periodAt P o)) i l *
      (P ^ periodAt P o) l j) = ∑ l : ι, (P ^ (k * periodAt P o)) i l * (P ^ periodAt P o) l j
    apply sum_subtype_eq_sum_when_zero (fun l => (P ^ (k * periodAt P o)) i l *
      (P ^ periodAt P o) l j) (fun l => classOf hP o l = c)
    intro l hl
    have hz := pow_eq_zero_of_class_ne_dvd hP o (Nat.dvd_mul_left _ k) (i := i) (j := l)
      (by simpa only [i.property] using hl)
    rw [hz, zero_mul]

/-- The restricted block is row stochastic and the restricted stationary row remains stationary. -/
theorem cyclicBlock_stochastic_stationary (hP : P.IsIrreducible) (o : ι)
    (hS : P ∈ Matrix.rowStochastic ℝ ι) {π : ι → ℝ} (hs : π ᵥ* P = π)
    (c : ZMod (periodAt P o)) :
    cyclicBlock hP o c ∈ Matrix.rowStochastic ℝ {i // classOf hP o i = c} ∧
      (fun i : {i // classOf hP o i = c} => π i) ᵥ* cyclicBlock hP o c = fun i : {i // classOf hP o i = c} => π i := by
  refine ⟨Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j =>
    Matrix.pow_apply_nonneg hP.nonneg _ i j, ?_⟩, ?_⟩
  · intro i
    change (∑ j : {j // classOf hP o j = c}, (P ^ periodAt P o) i j) = 1
    rw [sum_subtype_eq_sum_when_zero]
    · exact Matrix.sum_row_of_mem_rowStochastic ((Matrix.rowStochastic ℝ ι).pow_mem hS _) i
    · intro j hj
      exact pow_eq_zero_of_class_ne_dvd hP o (dvd_refl _) (by simpa only [i.property] using hj)
  · funext j
    change (∑ i : {i // classOf hP o i = c}, π i * (P ^ periodAt P o) i j) = π j
    rw [sum_subtype_eq_sum_when_zero (fun i => π i * (P ^ periodAt P o) i j)
      (fun i => classOf hP o i = c)]
    · exact congrFun (stationary_pow hs _) j
    · intro i hi
      rw [pow_eq_zero_of_class_ne_dvd hP o (dvd_refl _) (i := i) (j := j)
        (fun h => hi (h.symm.trans j.property)), mul_zero]

private theorem primitive_stochastic_tendsto [Nonempty ι] {ν : ι → ℝ}
    (hS : P ∈ Matrix.rowStochastic ℝ ι) (hν : ν ᵥ* P = ν) (hsum : ∑ i, ν i = 1)
    {K : ℕ} (hK : 0 < K) (hpos : ∀ i j, 0 < (P ^ K) i j) :
    Tendsto (fun k : ℕ => P ^ k) atTop (𝓝 (Matrix.of fun _ j => ν j)) := by
  let L : Matrix ι ι ℝ := Matrix.of fun _ j => ν j
  have hbase : Tendsto (fun k : ℕ => P ^ (k * K)) atTop (𝓝 L) := by
    have he := tendsto_positive_stochastic_power ((Matrix.rowStochastic ℝ ι).pow_mem hS K) hpos
      (stationary_pow hν K) hsum
    have heq (k : ℕ) : P ^ (k * K) = (P ^ K) ^ k := by rw [Nat.mul_comm k K, pow_mul]
    simpa only [heq, L] using he
  have hLpow (r : ℕ) : L * P ^ r = L := by
    ext i j
    exact congrFun (stationary_pow hν r) j
  have hr (r : ℕ) : Tendsto (fun k : ℕ => P ^ (k * K + r)) atTop (𝓝 L) := by
    have hmul : Tendsto (fun k : ℕ => P ^ (k * K) * P ^ r) atTop (𝓝 (L * P ^ r)) :=
      hbase.mul tendsto_const_nhds
    simpa only [hLpow r, ← pow_add] using hmul
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hrem (r : Fin K) : ∃ T : ℕ, ∀ k ≥ T, dist ((P ^ (k * K + r)) i j) (L i j) < ε :=
    Metric.tendsto_atTop.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hr r) i) j) ε hε
  choose T hT using hrem
  let bound := Finset.univ.sup T
  refine ⟨bound * K, fun k hk => ?_⟩
  let r : Fin K := ⟨k % K, Nat.mod_lt k hK⟩
  have hle : T r ≤ k / K := (Finset.le_sup (Finset.mem_univ r)).trans ((Nat.le_div_iff_mul_le hK).mpr hk)
  have hdecomp : k / K * K + (r : ℕ) = k := by
    change k / K * K + k % K = k
    rw [Nat.mul_comm (k / K), Nat.add_comm, Nat.mod_add_div]
  simpa only [hdecomp] using hT r (k / K) hle

/-- Each cyclic block converges to a rank-one matrix with rows the conditional stationary law. -/
theorem tendsto_cyclicBlock_pow (hP : P.IsIrreducible) (o : ι)
    (hS : P ∈ Matrix.rowStochastic ℝ ι) {π : ι → ℝ} (hs : π ᵥ* P = π)
    (hπsum : ∑ i, π i = 1) (c : ZMod (periodAt P o)) :
    Tendsto (fun k : ℕ => cyclicBlock hP o c ^ k) atTop
      (𝓝 (Matrix.of fun _ j => (periodAt P o : ℝ) * π j)) := by
  let d := periodAt P o
  let C := {i // classOf hP o i = c}
  obtain ⟨i, hi⟩ := classOf_surjective hP o c
  letI : Nonempty C := ⟨⟨i, hi⟩⟩
  let ν : C → ℝ := fun j => (d : ℝ) * π j
  obtain ⟨hblock, hstat⟩ := cyclicBlock_stochastic_stationary hP o hS hs c
  have hν : ν ᵥ* cyclicBlock hP o c = ν := by
    change ((d : ℝ) • (fun j : C => π j)) ᵥ* cyclicBlock hP o c = _
    rw [Matrix.smul_vecMul, hstat]
    rfl
  have hsum : ∑ j, ν j = 1 := by
    change ∑ j : C, (d : ℝ) * π j = 1
    rw [← mul_sum]
    change (d : ℝ) * classMass hP o π c = 1
    rw [stationary_classMass hP o hS hs hπsum c]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (periodAt_pos hP o).ne')
  obtain ⟨N, hN⟩ := eventually_pow_pos_iff_class hP o
  have hd : 0 < d := periodAt_pos hP o
  have hNd : N ≤ (N + 1) * d := by
    calc N ≤ N + 1 := Nat.le_succ _
         _ = (N + 1) * 1 := by rw [Nat.mul_one]
         _ ≤ (N + 1) * d := Nat.mul_le_mul_left _ hd
  refine primitive_stochastic_tendsto hblock hν hsum (K := N + 1) (by omega) fun i j => ?_
  rw [cyclicBlock_pow]
  exact (hN _ hNd i j).mpr (by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, i.property, j.property])

/-- The row-stochastic form of the cyclic limit, for every residue (Theorem 34.5). -/
theorem tendsto_periodic_stochastic_powers (hP : P.IsIrreducible) (o : ι)
    (hS : P ∈ Matrix.rowStochastic ℝ ι) {π : ι → ℝ} (hs : π ᵥ* P = π)
    (hπsum : ∑ i, π i = 1) (r : ℕ) : ∀ i j,
    Tendsto (fun k : ℕ => (P ^ (k * periodAt P o + r)) i j) atTop
      (𝓝 (if classOf hP o j = classOf hP o i + (r : ZMod (periodAt P o))
        then (periodAt P o : ℝ) * π j else 0)) := by
  let d := periodAt P o
  let C := classOf hP o
  let M (i j : ι) : ℝ := if C j = C i then (d : ℝ) * π j else 0
  have hbase (i j : ι) : Tendsto (fun k : ℕ => (P ^ (k * d)) i j) atTop (𝓝 (M i j)) := by
    by_cases hij : C j = C i
    · let i' : {l // C l = C i} := ⟨i, rfl⟩
      let j' : {l // C l = C i} := ⟨j, hij⟩
      have h := tendsto_cyclicBlock_pow hP o hS hs hπsum (C i)
      have hentry := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i') j'
      simpa only [cyclicBlock_pow, Matrix.submatrix_apply, Matrix.of_apply, i', j', M, if_pos hij] using hentry
    · have hz (k : ℕ) : (P ^ (k * d)) i j = 0 := pow_eq_zero_of_class_ne_dvd hP o
        (Nat.dvd_mul_left _ _) hij
      simpa only [M, if_neg hij, hz] using tendsto_const_nhds
  intro i j
  change Tendsto (fun k : ℕ => (P ^ (k * d + r)) i j) atTop
    (𝓝 (if C j = C i + (r : ZMod d) then (d : ℝ) * π j else 0))
  have hl : Tendsto (fun k : ℕ => (P ^ (k * d + r)) i j) atTop
      (𝓝 (∑ l, M i l * (P ^ r) l j)) := by
    simpa only [pow_add, Matrix.mul_apply] using tendsto_finset_sum univ
      (fun l _ => (hbase i l).mul tendsto_const_nhds)
  convert hl using 2
  split_ifs with hij
  · calc
      (d : ℝ) * π j = ∑ l, (d : ℝ) * π l * (P ^ r) l j := by
        simp only [mul_assoc, ← mul_sum]
        congr 1
        exact (congrFun (stationary_pow hs r) j).symm
      _ = ∑ l, M i l * (P ^ r) l j := by
        apply sum_congr rfl
        intro l _
        by_cases hli : C l = C i
        · simp only [M, if_pos hli]
        · have hlj : C j ≠ C l + (r : ZMod d) := fun h => hli (add_right_cancel (h.symm.trans hij))
          simp only [pow_apply_eq_zero_of_class_ne hP o hlj, mul_zero]
  · symm
    apply sum_eq_zero
    intro l _
    by_cases hli : C l = C i
    · have hlj : C j ≠ C l + (r : ZMod d) := by simpa only [hli] using hij
      rw [pow_apply_eq_zero_of_class_ne hP o hlj, mul_zero]
    · simp only [M, if_neg hli, zero_mul]

end MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

namespace MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

open Matrix Finset Quiver
open MathLibrary.LinearAlgebra.PerronFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

private theorem stochastic_eigenvalue_norm_le_one {z : ι → ℂ} {μ : ℂ}
    (hS : P ∈ Matrix.rowStochastic ℝ ι) (hz : z ≠ 0)
    (he : P.map Complex.ofReal *ᵥ z = μ • z) : ‖μ‖ ≤ 1 := by
  have hn := row_stochastic_norm_mul_vec_le hS z
  rw [he, norm_smul] at hn
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hn) (norm_pos_iff.mpr hz)

/-- Equality in the row norm bound propagates along every positive arrow. -/
theorem unit_eigenvector_edge_relation
    (hP : P.IsIrreducible) (o : ι) (hS : P ∈ Matrix.rowStochastic ℝ ι) {z : ι → ℂ} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (he : P.map Complex.ofReal *ᵥ z = μ • z) :
    (∀ i, ‖z i‖ = ‖z‖) ∧ ∀ i j, 0 < P i j → z j = μ * z i := by
  letI : Quiver ι := P.toQuiver
  have hstep (i : ι) (hn : ‖z i‖ = ‖z‖) (j : ι) (hij : 0 < P i j) : z j = μ * z i := by
    have hs : (∑ j, (P i j : ℂ) * z j) = μ * z i := congrFun he i
    apply (complex_weighted_average_eq (hP.nonneg i) (Matrix.sum_row_of_mem_rowStochastic hS i)
      (norm_le_pi_norm z) (by rw [hs, norm_mul, hμ, one_mul, hn]) j hij).trans hs
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (show (univ : Finset ι).Nonempty from ⟨o, mem_univ o⟩)
    (fun i => ‖z i‖)
  have hmax : ‖z i‖ = ‖z‖ := le_antisymm (norm_le_pi_norm z i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (z i))).mpr fun j => hi ▸ le_sup' (fun i => ‖z i‖) (mem_univ j))
  have hpath {j : ι} (p : Walk P i j) : ‖z j‖ = ‖z‖ := by
    induction p with
    | nil => exact hmax
    | @cons a b p e ih => rw [hstep a ih b e.down, norm_mul, hμ, one_mul, ih]
  have hall (j : ι) : ‖z j‖ = ‖z‖ := hpath (Classical.choose (hP.connected i j))
  exact ⟨hall, fun i => hstep i (hall i)⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem mul_complex_along_walk {z : ι → ℂ} {μ : ℂ}
    (he : ∀ i j, 0 < P i j → z j = μ * z i) {i j : ι} (p : Walk P i j) :
    letI : Quiver ι := P.toQuiver
    z j = μ ^ p.length * z i := by
  letI : Quiver ι := P.toQuiver
  induction p with
  | nil => simp
  | @cons a b p e ih => rw [he a b e.down, ih, Path.length_cons, pow_succ', mul_assoc]

private theorem pow_eq_pow_of_residue {μ : ℂ} {d a b : ℕ} (hμ : μ ^ d = 1)
    (h : (a : ZMod d) = (b : ZMod d)) : μ ^ a = μ ^ b := by
  have hp (n : ℕ) : μ ^ n = μ ^ (n % d) := by
    calc
      _ = μ ^ (n % d + d * (n / d)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hμ, one_pow, mul_one]
  rw [hp a, hp b, (ZMod.natCast_eq_natCast_iff' _ _ _).mp h]

/-- The eigenmode for a period root is its powers on the cyclic classes. -/
noncomputable def peripheralMode (hP : P.IsIrreducible) (o : ι) (μ : ℂ) : ι → ℂ :=
  fun i => μ ^ (classOf hP o i).val

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem peripheralMode_self (hP : P.IsIrreducible) (o : ι) (μ : ℂ) :
    peripheralMode hP o μ o = 1 := by
  simp [peripheralMode, ZMod.val_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem peripheralMode_edge (hP : P.IsIrreducible) (o : ι) {μ : ℂ}
    (hμ : μ ^ periodAt P o = 1) {i j : ι} (hij : 0 < P i j) :
    peripheralMode hP o μ j = μ * peripheralMode hP o μ i := by
  letI : NeZero (periodAt P o) := ⟨(periodAt_pos hP o).ne'⟩
  unfold peripheralMode
  rw [← pow_succ']
  apply pow_eq_pow_of_residue hμ
  rw [Nat.cast_succ, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, classOf_edge hP o hij]

/-- Every unit eigenvalue is a period root and every eigenvector is on its class eigenline. -/
theorem unit_eigenvalue_root_and_eigenline (hP : P.IsIrreducible) (o : ι)
    (hS : P ∈ Matrix.rowStochastic ℝ ι) {z : ι → ℂ} {μ : ℂ} (hz : z ≠ 0)
    (hμ : ‖μ‖ = 1) (he : P.map Complex.ofReal *ᵥ z = μ • z) :
    μ ^ periodAt P o = 1 ∧ ∃ c : ℂ, z = c • peripheralMode hP o μ := by
  letI : Quiver ι := P.toQuiver
  letI : NeZero (periodAt P o) := ⟨(periodAt_pos hP o).ne'⟩
  obtain ⟨hnorm, harrow⟩ := unit_eigenvector_edge_relation hP o hS hμ he
  have hzo : z o ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact norm_pos_iff.mpr hz)
  have hd : μ ^ periodAt P o = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_setGcd_iff.mpr (by
    rintro k ⟨_, ⟨⟨p, rfl⟩⟩⟩
    refine orderOf_dvd_of_pow_eq_one ((mul_left_inj' hzo).mp ?_)
    rw [one_mul, ← mul_complex_along_walk harrow p]))
  refine ⟨hd, z o, ?_⟩
  funext i
  let p := Classical.choose (hP.connected o i)
  change z i = z o * peripheralMode hP o μ i
  rw [mul_complex_along_walk harrow p, peripheralMode, mul_comm (z o)]
  congr 1
  apply pow_eq_pow_of_residue hd
  rw [ZMod.natCast_zmod_val, classOf_eq_cast_length hP p]

/-- Every period root gives a nonzero eigenvector via its class eigenmode. -/
theorem peripheralMode_eigen (hP : P.IsIrreducible) (o : ι)
    (hS : P ∈ Matrix.rowStochastic ℝ ι) {μ : ℂ} (hμ : μ ^ periodAt P o = 1) :
    P.map Complex.ofReal *ᵥ peripheralMode hP o μ = μ • peripheralMode hP o μ := by
  funext i
  change (∑ j, (P i j : ℂ) * peripheralMode hP o μ j) = μ * peripheralMode hP o μ i
  calc
    _ = ∑ j, (P i j : ℂ) * (μ * peripheralMode hP o μ i) := by
      apply sum_congr rfl
      intro j _
      rcases (hP.nonneg i j).eq_or_lt with hj | hj
      · simp [← hj]
      · rw [peripheralMode_edge hP o hμ hj]
    _ = _ := by rw [← sum_mul, ← Complex.ofReal_sum, Matrix.sum_row_of_mem_rowStochastic hS,
      Complex.ofReal_one, one_mul]

/-- The unit-modulus part of the complex spectrum of a stochastic matrix is exactly the set
of its period roots. All spectral values have modulus at most one. -/
theorem stochastic_peripheral_spectrum (hP : P.IsIrreducible) (o : ι)
    (hS : P ∈ Matrix.rowStochastic ℝ ι) (μ : ℂ) :
    (μ ∈ spectrum ℂ (P.map Complex.ofReal) ∧ ‖μ‖ = 1 ↔ μ ^ periodAt P o = 1) ∧
      (μ ∈ spectrum ℂ (P.map Complex.ofReal) → ‖μ‖ ≤ 1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hm, hμ⟩
    obtain ⟨z, hz, he⟩ := (mem_matrix_spectrum_iff _ _).mp hm
    exact (unit_eigenvalue_root_and_eigenline hP o hS hz hμ he).1
  · intro hμ
    refine ⟨(mem_matrix_spectrum_iff _ _).mpr ⟨_, ?_, peripheralMode_eigen hP o hS hμ⟩,
      Complex.norm_eq_one_of_pow_eq_one hμ (periodAt_pos hP o).ne'⟩
    intro hz
    have := congrFun hz o
    simp at this
  · intro hm
    obtain ⟨z, hz, he⟩ := (mem_matrix_spectrum_iff _ _).mp hm
    exact stochastic_eigenvalue_norm_le_one hS hz he

/-- The period roots are exactly the stated complex exponential representatives. -/
theorem pow_period_eq_one_iff_exp (d : ℕ) (hd : 0 < d) (μ : ℂ) : μ ^ d = 1 ↔
    ∃ j : ℕ, j < d ∧ μ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j / (d : ℂ))) := by
  letI : NeZero d := ⟨hd.ne'⟩
  constructor
  · intro h
    have hne : μ ≠ 0 := by
      intro hμ
      rw [hμ, zero_pow hd.ne'] at h
      exact zero_ne_one h
    let u := Units.mk0 μ hne
    have hm : u ∈ rootsOfUnity d ℂ := (mem_rootsOfUnity' _ _).mpr h
    obtain ⟨j, hj, he⟩ := (Complex.mem_rootsOfUnity d u).mp hm
    exact ⟨j, hj, he.symm⟩
  · rintro ⟨j, hj, rfl⟩
    rw [← Complex.exp_nat_mul]
    have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    convert Complex.exp_int_mul_two_pi_mul_I (j : ℤ) using 1
    push_cast
    field_simp

private theorem rootMultiplicity_eq_one_of_dual_eigenline {B : Matrix ι ι ℂ} {μ : ℂ}
    {z q : ι → ℂ} (hz : z ≠ 0) (hright : B *ᵥ z = μ • z) (hleft : q ᵥ* B = μ • q)
    (hpair : q ⬝ᵥ z ≠ 0)
    (hline : ∀ x, B *ᵥ x = μ • x → ∃ c : ℂ, x = c • z) : B.charpoly.rootMultiplicity μ = 1 := by
  let C : Module.End ℂ (ι → ℂ) := B.toLin'
  let g : Module.End ℂ (ι → ℂ) := C - μ • 1
  have hg (x : ι → ℂ) : g x = B *ᵥ x - μ • x := rfl
  have hkill (x : ι → ℂ) : q ⬝ᵥ g x = 0 := by
    rw [hg, dotProduct_sub, Matrix.dotProduct_mulVec, hleft, smul_dotProduct, dotProduct_smul, sub_self]
  have hspan : ∀ (k : ℕ) (x : ι → ℂ), (g ^ k) x = 0 → ∃ c : ℂ, x = c • z := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact ⟨0, by simpa only [pow_zero, zero_smul] using hx⟩
    | succ k ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      obtain ⟨c, hc⟩ := ih (g x) hx
      have h := hkill x
      rw [hc, dotProduct_smul, smul_eq_mul] at h
      have hc0 := (mul_eq_zero.mp h).resolve_right hpair
      have hg0 : g x = 0 := hc.trans (by rw [hc0, zero_smul])
      exact hline x (sub_eq_zero.mp hg0)
  have hspace : C.maxGenEigenspace μ = Submodule.span ℂ {z} := by
    ext x
    rw [Module.End.mem_maxGenEigenspace, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨c, hc⟩ := hspan k x hk
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨1, ?_⟩
      change (g ^ 1) (c • z) = 0
      rw [pow_one, map_smul, hg, hright, sub_self, smul_zero]
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, show B.toLin' = C from rfl,
    hspace]
  exact finrank_span_singleton hz

omit [DecidableEq ι] in
private theorem peripheralMode_dual (hP : P.IsIrreducible) (o : ι) {μ : ℂ}
    (hμ : μ ^ periodAt P o = 1) {π : ι → ℝ} (hπ : π ᵥ* P = π) (hsum : ∑ i, π i = 1) :
    let q : ι → ℂ := fun i => (π i : ℂ) / peripheralMode hP o μ i
    q ᵥ* P.map Complex.ofReal = μ • q ∧ q ⬝ᵥ peripheralMode hP o μ = 1 := by
  intro q
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [h, zero_pow (periodAt_pos hP o).ne'] at hμ
    exact zero_ne_one hμ
  let z := peripheralMode hP o μ
  have hz0 (i : ι) : z i ≠ 0 := pow_ne_zero _ hμ0
  refine ⟨?_, ?_⟩
  · funext j
    change (∑ i, ((π i : ℂ) / z i) * (P i j : ℂ)) = μ * ((π j : ℂ) / z j)
    have hstat : (∑ i, (π i : ℂ) * (P i j : ℂ)) = (π j : ℂ) := by
      exact_mod_cast (congrFun hπ j)
    calc
      _ = ∑ i, (μ / z j) * ((π i : ℂ) * (P i j : ℂ)) := by
        apply sum_congr rfl
        intro i _
        rcases (hP.nonneg i j).eq_or_lt with h | h
        · simp [← h]
        · have hj : z j = μ * z i := peripheralMode_edge hP o hμ h
          rw [hj, div_mul_eq_mul_div, div_mul_eq_mul_div]
          field_simp
      _ = _ := by rw [← mul_sum, hstat]; ring
  · change (∑ i, ((π i : ℂ) / z i) * z i) = 1
    simp only [div_mul_cancel₀ _ (hz0 _), ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- Every peripheral eigenvalue of the stochastic matrix is a simple root of its
complex characteristic polynomial. -/
theorem stochastic_peripheral_algebraic_simple (hP : P.IsIrreducible) (o : ι)
    (hS : P ∈ Matrix.rowStochastic ℝ ι) {μ : ℂ} (hμ : μ ^ periodAt P o = 1)
    {π : ι → ℝ} (hπ : π ᵥ* P = π) (hsum : ∑ i, π i = 1) :
    (P.map Complex.ofReal).charpoly.rootMultiplicity μ = 1 := by
  let z := peripheralMode hP o μ
  have hz : z ≠ 0 := fun h => by simpa [z] using (congrFun h o)
  obtain ⟨hleft, hpair⟩ := peripheralMode_dual hP o hμ hπ hsum
  apply rootMultiplicity_eq_one_of_dual_eigenline hz (peripheralMode_eigen hP o hS hμ) hleft
    (by rw [hpair]; exact one_ne_zero)
  intro x hx
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, zero_smul]⟩
  · exact (unit_eigenvalue_root_and_eigenline hP o hS hx0
      (Complex.norm_eq_one_of_pow_eq_one hμ (periodAt_pos hP o).ne') hx).2

end MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

namespace MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

open Matrix Quiver Finset Filter Topology
open scoped NNReal ENNReal
open MathLibrary.LinearAlgebra.PerronFrobenius

variable {ι : Type*} {A : Matrix ι ι ℝ} {r : ℝ} {v w : ι → ℝ}

/-- Perron scaling preserves each strictly positive entry and hence the entire directed graph. -/
theorem perron_scaled_pos_iff (hr : 0 < r) (hv : ∀ i, 0 < v i) (i j : ι) :
    0 < perron_scaled_matrix A r v i j ↔ 0 < A i j := by
  unfold perron_scaled_matrix
  rw [lt_div_iff₀ (mul_pos hr (hv i)), zero_mul, mul_pos_iff_of_pos_right (hv j)]

private theorem perron_scaled_toQuiver (hr : 0 < r) (hv : ∀ i, 0 < v i) :
    (perron_scaled_matrix A r v).toQuiver = A.toQuiver := by
  unfold Matrix.toQuiver
  congr 1
  funext i j
  rw [propext (perron_scaled_pos_iff (A := A) hr hv i j)]

/-- The Perron scaling of an irreducible matrix is irreducible. -/
theorem perron_scaled_irreducible (hA : A.IsIrreducible) (hr : 0 < r) (hv : ∀ i, 0 < v i) :
    (perron_scaled_matrix A r v).IsIrreducible := by
  refine ⟨fun i j => div_nonneg (mul_nonneg (hA.nonneg i j) (hv j).le) (mul_pos hr (hv i)).le, ?_⟩
  rw [perron_scaled_toQuiver hr hv]
  exact hA.connected

/-- The original and scaled matrices have exactly the same return lengths. -/
theorem perron_scaled_returnLengths (hr : 0 < r) (hv : ∀ i, 0 < v i) (o : ι) :
    returnLengths (perron_scaled_matrix A r v) o = returnLengths A o := by
  simp only [returnLengths, perron_scaled_toQuiver hr hv]

@[simp] theorem perron_scaled_periodAt (hr : 0 < r) (hv : ∀ i, 0 < v i) (o : ι) :
    periodAt (perron_scaled_matrix A r v) o = periodAt A o := by
  rw [periodAt, perron_scaled_returnLengths hr hv, ← periodAt]

private theorem length_transport_path {Q Q' : Quiver ι} (h : Q = Q') {i j : ι}
    (p : @Path ι Q i j) :
    @Path.length ι Q' i j (h ▸ p) = @Path.length ι Q i j p := by
  cases h
  rfl

/-- The scaled and original matrices give the same class labels at the same reference vertex. -/
theorem perron_scaled_classOf_val (hA : A.IsIrreducible) (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (o i : ι) : (classOf (perron_scaled_irreducible hA hr hv) o i).val = (classOf hA o i).val := by
  letI : Quiver ι := A.toQuiver
  let P := perron_scaled_matrix A r v
  let p : Walk A o i := Classical.choose (hA.connected o i)
  let hQ : A.toQuiver = P.toQuiver := (perron_scaled_toQuiver hr hv).symm
  let p' : @Path ι P.toQuiver o i := hQ ▸ p
  have hl : @Path.length ι P.toQuiver o i p' = p.length := length_transport_path hQ p
  rw [classOf_eq_cast_length (perron_scaled_irreducible hA hr hv) p',
    classOf_eq_cast_length hA p, ZMod.val_natCast, ZMod.val_natCast, hl,
    perron_scaled_periodAt hr hv]

private theorem perron_scaled_class_step (hA : A.IsIrreducible) (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (o i j : ι) (k : ℕ) :
    (classOf (perron_scaled_irreducible hA hr hv) o j =
      classOf (perron_scaled_irreducible hA hr hv) o i +
        (k : ZMod (periodAt (perron_scaled_matrix A r v) o))) ↔
      (classOf hA o j = classOf hA o i + (k : ZMod (periodAt A o))) := by
  let d := periodAt A o
  let P := perron_scaled_matrix A r v
  let hP := perron_scaled_irreducible hA hr hv
  letI : NeZero d := ⟨(periodAt_pos hA o).ne'⟩
  letI : NeZero (periodAt P o) := ⟨(periodAt_pos hP o).ne'⟩
  rw [← (ZMod.val_injective (periodAt P o)).eq_iff, ← (ZMod.val_injective d).eq_iff]
  have hp : periodAt P o = d := perron_scaled_periodAt hr hv o
  simp only [ZMod.val_add, ZMod.val_natCast, perron_scaled_classOf_val hA hr hv, hp]

variable [Fintype ι] [DecidableEq ι]

/-- Positive scaling by a right eigenvector makes an irreducible matrix row stochastic. -/
theorem perron_scaled_irreducible_stochastic (hA : A.IsIrreducible) (hr : 0 < r)
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    perron_scaled_matrix A r v ∈ Matrix.rowStochastic ℝ ι := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨(perron_scaled_irreducible hA hr hv).nonneg, ?_⟩
  intro i
  simp only [perron_scaled_matrix, ← sum_div]
  change (A *ᵥ v) i / (r * v i) = 1
  rw [hAv]
  exact div_self (mul_pos hr (hv i)).ne'

omit [DecidableEq ι] in
/-- The coordinate products of normalized Perron vectors are the stationary probability row. -/
theorem perron_stationary_products (hr : 0 < r) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hwA : w ᵥ* A = r • w) (hpair : w ⬝ᵥ v = 1) :
    let π := fun i => w i * v i
    (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* perron_scaled_matrix A r v = π := by
  intro π
  refine ⟨fun i => mul_pos (hw i) (hv i), hpair, ?_⟩
  funext j
  change (∑ i, (w i * v i) * ((A i j * v j) / (r * v i))) = w j * v j
  calc
    _ = ∑ i, (v j / r) * (w i * A i j) := by
      apply sum_congr rfl
      intro i _
      field_simp [(hv i).ne']
    _ = _ := by
      rw [← mul_sum]
      change (v j / r) * (w ᵥ* A) j = _
      rw [hwA, Pi.smul_apply, smul_eq_mul]
      field_simp

theorem exists_irreducible_normalized_perron_pair [Nonempty ι] (hA : A.IsIrreducible) :
    ∃ r > (0 : ℝ), ∃ v w : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      A *ᵥ v = r • v ∧ w ᵥ* A = r • w ∧ w ⬝ᵥ v = 1 := by
  obtain ⟨r, hr, v, w, _, _, hv, hw, hAv, hwA⟩ := exists_irreducible_positive_perron_pair hA
  let s := w ⬝ᵥ v
  have hs : 0 < s := sum_pos (fun i _ => mul_pos (hw i) (hv i)) univ_nonempty
  refine ⟨r, hr, v, s⁻¹ • w, hv, fun i => mul_pos (inv_pos.mpr hs) (hw i), hAv, ?_, ?_⟩
  · rw [Matrix.smul_vecMul, hwA, smul_comm]
  · rw [smul_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ hs.ne'

omit [DecidableEq ι] in
private theorem perron_mode_scaling_relation (hr : 0 < r) (hv : ∀ i, 0 < v i)
    {x : ι → ℂ} {μ : ℂ} :
    let P := perron_scaled_matrix A r v
    (A.map Complex.ofReal *ᵥ x = μ • x) ↔
      (P.map Complex.ofReal *ᵥ (fun i => x i / (v i : ℂ)) =
        (μ / (r : ℂ)) • (fun i => x i / (v i : ℂ))) := by
  intro P
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hv0 (i : ι) : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
  have hp (i : ι) : (P.map Complex.ofReal *ᵥ (fun j => x j / (v j : ℂ))) i =
      ((r : ℂ) * (v i : ℂ))⁻¹ * (A.map Complex.ofReal *ᵥ x) i := by
    change (∑ j, ((A i j * v j / (r * v i) : ℝ) : ℂ) * (x j / (v j : ℂ))) =
      ((r : ℂ) * (v i : ℂ))⁻¹ * (∑ j, (A i j : ℂ) * x j)
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    push_cast
    field_simp [hv0 i, hv0 j]
  have he (i : ι) : (μ / (r : ℂ)) * ((x i) / (v i : ℂ)) =
      ((r : ℂ) * (v i : ℂ))⁻¹ * (μ * x i) := by field_simp [hv0 i]
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  change (_ = μ * x i) ↔ (P.map Complex.ofReal *ᵥ (fun j => x j / (v j : ℂ))) i =
    (μ / (r : ℂ)) * (x i / (v i : ℂ))
  rw [hp i, he i, mul_right_inj' (inv_ne_zero (mul_ne_zero hr0 (hv0 i)))]

omit [DecidableEq ι] in
private theorem perron_dual_scaling_relation (hr : 0 < r) (hv : ∀ i, 0 < v i)
    {q : ι → ℂ} {μ : ℂ}
    (hq : q ᵥ* (perron_scaled_matrix A r v).map Complex.ofReal = (μ / (r : ℂ)) • q) :
    (fun i => q i / (v i : ℂ)) ᵥ* A.map Complex.ofReal = μ • (fun i => q i / (v i : ℂ)) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hv0 (i : ι) : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
  funext j
  change (∑ i, (q i / (v i : ℂ)) * (A i j : ℂ)) = μ * (q j / (v j : ℂ))
  calc
    _ = ((r : ℂ) / (v j : ℂ)) * (q ᵥ* (perron_scaled_matrix A r v).map Complex.ofReal) j := by
      change _ = _ * ∑ i, q i * ((A i j * v j / (r * v i) : ℝ) : ℂ)
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      push_cast
      field_simp [hv0 i, hv0 j]
    _ = _ := by
      rw [hq, Pi.smul_apply, smul_eq_mul]
      field_simp [hv0 j]

private theorem perron_scaled_spectrum_mem_iff (hr : 0 < r) (hv : ∀ i, 0 < v i) (μ : ℂ) :
    μ ∈ spectrum ℂ (A.map Complex.ofReal) ↔ (μ / (r : ℂ)) ∈
      spectrum ℂ ((perron_scaled_matrix A r v).map Complex.ofReal) := by
  have hv0 (i : ι) : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
  rw [mem_matrix_spectrum_iff, mem_matrix_spectrum_iff]
  constructor
  · rintro ⟨x, hx, hAx⟩
    refine ⟨fun i => x i / (v i : ℂ), fun h => hx (funext fun i => ?_),
      (perron_mode_scaling_relation hr hv).mp hAx⟩
    have hxi : x i / (v i : ℂ) = 0 := congrFun h i
    exact (div_eq_zero_iff.mp hxi).resolve_right (hv0 i)
  · rintro ⟨z, hz, hPz⟩
    let x : ι → ℂ := fun i => z i * (v i : ℂ)
    have hx (i : ι) : x i / (v i : ℂ) = z i := mul_div_cancel_right₀ _ (hv0 i)
    refine ⟨x, fun h => hz (funext fun i => ?_), (perron_mode_scaling_relation hr hv).mpr ?_⟩
    · rw [← hx i, congrFun h i, Pi.zero_apply, zero_div]
    · simpa only [hx] using hPz

/-- The common strictly positive eigenvalue is the spectral radius, computed from the actual
complex spectrum (Proposition 34.1). -/
theorem irreducible_perron_spectralRadius (hA : A.IsIrreducible) (o : ι) (hr : 0 < r)
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r := by
  let P := perron_scaled_matrix A r v
  have hP := perron_scaled_irreducible hA hr hv
  have hS := perron_scaled_irreducible_stochastic hA hr hv hAv
  have hrs : (r : ℂ) / (r : ℂ) = 1 := div_self (Complex.ofReal_ne_zero.mpr hr.ne')
  have hm : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [perron_scaled_spectrum_mem_iff hr hv, hrs]
    exact ((stochastic_peripheral_spectrum hP o hS 1).1.mpr (one_pow _)).1
  refine ⟨hm, ?_⟩
  unfold spectralRadius
  refine le_antisymm (iSup₂_le fun z hz => ?_) ?_
  · have hb := (stochastic_peripheral_spectrum hP o hS (z / (r : ℂ))).2
      ((perron_scaled_spectrum_mem_iff hr hv z).mp hz)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le] at hb
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using (div_le_iff₀ hr).mp hb)
  · have hr_eq : ENNReal.ofReal r = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact le_iSup₂_of_le (r : ℂ) hm hr_eq.le

/-- Positive left and right Perron vectors exist at the exact complex spectral radius. -/
theorem irreducible_perron_vectors (hA : A.IsIrreducible) (o : ι) :
    ∃ r > (0 : ℝ), ∃ v w : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      A *ᵥ v = r • v ∧ w ᵥ* A = r • w ∧ w ⬝ᵥ v = 1 ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r := by
  letI : Nonempty ι := ⟨o⟩
  obtain ⟨r, hr, v, w, hv, hw, hAv, hwA, hpair⟩ := exists_irreducible_normalized_perron_pair hA
  exact ⟨r, hr, v, w, hv, hw, hAv, hwA, hpair, (irreducible_perron_spectralRadius hA o hr hv hAv).2⟩

/-- The complex peripheral spectrum of the original irreducible matrix consists of the scaled
period roots, each with algebraic multiplicity one (Theorem 34.3). -/
theorem irreducible_peripheral_spectrum (hA : A.IsIrreducible) (o : ι) (hr : 0 < r)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w)
    (hpair : w ⬝ᵥ v = 1) (μ : ℂ) :
    (μ ∈ spectrum ℂ (A.map Complex.ofReal) ∧ ‖μ‖ = r ↔
      ∃ j : ℕ, j < periodAt A o ∧ μ = (r : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j / (periodAt A o : ℂ)))) ∧
      ((μ / (r : ℂ)) ^ periodAt A o = 1 → (A.map Complex.ofReal).charpoly.rootMultiplicity μ = 1) ∧
      (μ ∈ spectrum ℂ (A.map Complex.ofReal) → ‖μ‖ ≤ r) := by
  let P := perron_scaled_matrix A r v
  let π := fun i => w i * v i
  let hP := perron_scaled_irreducible hA hr hv
  have hS := perron_scaled_irreducible_stochastic hA hr hv hAv
  have hstat := perron_stationary_products hr hv hw hwA hpair
  let a := μ / (r : ℂ)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnorm : ‖a‖ = ‖μ‖ / r := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hμexpr : μ = (r : ℂ) * a := by dsimp [a]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [perron_scaled_spectrum_mem_iff hr hv, show ‖μ‖ = r ↔ ‖a‖ = 1 by
      rw [hnorm, div_eq_iff hr.ne', one_mul], (stochastic_peripheral_spectrum hP o hS a).1,
      perron_scaled_periodAt hr hv, pow_period_eq_one_iff_exp _ (periodAt_pos hA o)]
    constructor
    · rintro ⟨j, hj, ha⟩
      exact ⟨j, hj, hμexpr.trans (congrArg (fun z => (r : ℂ) * z) ha)⟩
    · rintro ⟨j, hj, ha⟩
      refine ⟨j, hj, ?_⟩
      exact (mul_right_inj' hr0).mp (hμexpr.symm.trans ha)
  · intro ha
    have hp : periodAt P o = periodAt A o := perron_scaled_periodAt hr hv o
    have ha' : a ^ periodAt P o = 1 := by rw [hp]; exact ha
    let z := peripheralMode hP o a
    let q : ι → ℂ := fun i => (π i : ℂ) / z i
    let x : ι → ℂ := fun i => z i * (v i : ℂ)
    let y : ι → ℂ := fun i => q i / (v i : ℂ)
    have hv0 (i : ι) : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
    have hxz (i : ι) : x i / (v i : ℂ) = z i := mul_div_cancel_right₀ _ (hv0 i)
    have hx : x ≠ 0 := by
      intro h
      have hn : x o ≠ 0 := mul_ne_zero (by simp [z]) (hv0 o)
      exact hn (congrFun h o)
    have he : A.map Complex.ofReal *ᵥ x = μ • x := (perron_mode_scaling_relation hr hv).mpr
      (by simpa only [hxz] using peripheralMode_eigen hP o hS ha')
    have hdual := peripheralMode_dual hP o ha' hstat.2.2 hstat.2.1
    have hy : y ᵥ* A.map Complex.ofReal = μ • y := perron_dual_scaling_relation hr hv hdual.1
    have hq : y ⬝ᵥ x = 1 := by
      calc
        _ = q ⬝ᵥ z := by
          apply sum_congr rfl
          intro i _
          dsimp [x, y]
          field_simp [hv0 i]
        _ = 1 := hdual.2
    apply rootMultiplicity_eq_one_of_dual_eigenline hx he hy (by rw [hq]; exact one_ne_zero)
    intro u hu
    by_cases hu0 : u = 0
    · exact ⟨0, by rw [hu0, zero_smul]⟩
    have hu' : (fun i => u i / (v i : ℂ)) ≠ 0 := fun h => hu0 (funext fun i =>
      (div_eq_zero_iff.mp (congrFun h i)).resolve_right (hv0 i))
    obtain ⟨c, hc⟩ := (unit_eigenvalue_root_and_eigenline hP o hS hu'
      (Complex.norm_eq_one_of_pow_eq_one ha' (periodAt_pos hP o).ne')
      ((perron_mode_scaling_relation hr hv).mp hu)).2
    refine ⟨c, funext fun i => ?_⟩
    have hi := (div_eq_iff (hv0 i)).mp (congrFun hc i)
    change u i = c * (z i * (v i : ℂ))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hi
  · intro hm
    have hb := (stochastic_peripheral_spectrum hP o hS a).2 ((perron_scaled_spectrum_mem_iff hr hv μ).mp hm)
    rw [hnorm] at hb
    simpa only [one_mul] using (div_le_iff₀ hr).mp hb

private theorem conjugation_pow {R : Type*} [Ring R] (U B V : R) (hUV : U * V = 1)
    (hVU : V * U = 1) (k : ℕ) : (U * B * V) ^ k = U * B ^ k * V := by
  induction k with
  | zero => simp [hUV]
  | succ k ih =>
    rw [pow_succ, ih]
    calc
      _ = U * B ^ k * (V * U) * B * V := by noncomm_ring
      _ = _ := by simp only [hVU, mul_one, pow_succ, mul_assoc]

/-- Each normalized original power is obtained by undoing the Perron diagonal conjugation. -/
theorem original_power_eq_scaled_entry (hv : ∀ i, 0 < v i) (k : ℕ) (i j : ι) :
    (r⁻¹ ^ k • A ^ k) i j = (v i / v j) * ((perron_scaled_matrix A r v) ^ k) i j := by
  obtain ⟨hp, hUV, hVU⟩ := perron_scaled_matrix_conjugation A r hv
  have h := conjugation_pow (Matrix.diagonal fun i => (v i)⁻¹) (r⁻¹ • A) (Matrix.diagonal v) hUV hVU k
  rw [← hp, smul_pow] at h
  have he := congrFun (congrFun h i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  rw [he]
  field_simp [(hv i).ne', (hv j).ne']

/-- The actual normalized powers of the original matrix converge along every residue to the
prescribed rank-one weights on the allowed class pair (Theorem 34.5). -/
theorem tendsto_irreducible_normalized_cyclic_power (hA : A.IsIrreducible) (o : ι) (hr : 0 < r)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w)
    (hpair : w ⬝ᵥ v = 1) (s : ℕ) (i j : ι) :
    Tendsto (fun k : ℕ => (r⁻¹ ^ (k * periodAt A o + s) • A ^ (k * periodAt A o + s)) i j) atTop
      (𝓝 (if classOf hA o j = classOf hA o i + (s : ZMod (periodAt A o))
        then (periodAt A o : ℝ) * v i * w j else 0)) := by
  let hP := perron_scaled_irreducible hA hr hv
  have hS := perron_scaled_irreducible_stochastic hA hr hv hAv
  have hπ := perron_stationary_products hr hv hw hwA hpair
  have hlim := (tendsto_periodic_stochastic_powers hP o hS hπ.2.2 hπ.2.1 s i j).const_mul (v i / v j)
  have hfun : (fun k : ℕ => (r⁻¹ ^ (k * periodAt A o + s) • A ^ (k * periodAt A o + s)) i j) =
      fun k => (v i / v j) * ((perron_scaled_matrix A r v) ^
        (k * periodAt (perron_scaled_matrix A r v) o + s)) i j := by
    funext k
    rw [perron_scaled_periodAt hr hv, original_power_eq_scaled_entry hv]
  rw [hfun]
  have hc := perron_scaled_class_step hA hr hv o i j s
  by_cases h : classOf hA o j = classOf hA o i + (s : ZMod (periodAt A o))
  · rw [if_pos h]
    rw [if_pos (hc.mpr h)] at hlim
    convert hlim using 2
    rw [perron_scaled_periodAt hr hv]
    field_simp [(hv j).ne']
  · rw [if_neg h]
    rw [if_neg (fun hs => h (hc.mp hs)), mul_zero] at hlim
    exact hlim

end MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

namespace MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

open Finset Matrix Polynomial Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

private theorem periodAt_eq_of_diag_power (hA : A.IsIrreducible) (o : ι) {d : ℕ} (hd : 0 < d)
    (hpos : 0 < (A ^ d) o o) (hdiv : ∀ k > 0, 0 < (A ^ k) o o → d ∣ k) : periodAt A o = d := by
  apply Nat.dvd_antisymm
  · apply Nat.setGcd_dvd_of_mem (s := returnLengths A o)
    exact ⟨hd, (Matrix.pow_apply_pos_iff_nonempty_path hA.nonneg d o o).mp hpos⟩
  · apply Nat.dvd_setGcd_iff.mpr
    rintro k ⟨hk, hp⟩
    exact hdiv k hk ((Matrix.pow_apply_pos_iff_nonempty_path hA.nonneg k o o).mpr hp)

private theorem pow_eq_scaled_mod_pow {R : Type*} [Monoid R] (a : R)
    (d k : ℕ) : a ^ k = (a ^ d) ^ (k / d) * a ^ (k % d) := by
  nth_rw 1 [← Nat.mod_add_div k d, Nat.add_comm, pow_add, pow_mul]

private theorem pow_eq_smul_mod_pow {d : ℕ} {b : ℝ} (h : A ^ d = b • 1) (k : ℕ) :
    A ^ k = b ^ (k / d) • A ^ (k % d) := by
  rw [pow_eq_scaled_mod_pow A d k, h, smul_pow, one_pow, smul_mul_assoc, one_mul]

private theorem periodAt_eq_of_power_scalar (hA : A.IsIrreducible) (o : ι) {d : ℕ} (hd : 0 < d)
    {b : ℝ} (hb : 0 < b) (h : A ^ d = b • 1) (hlocal : ∀ k, 0 < k → k < d → (A ^ k) o o = 0) :
    periodAt A o = d := by
  apply periodAt_eq_of_diag_power hA o hd (by rw [h]; simpa using hb)
  intro k _ hpos
  rw [pow_eq_smul_mod_pow h k] at hpos
  by_cases hr : k % d = 0
  · exact Nat.dvd_of_mod_eq_zero hr
  · simp [hlocal _ (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hd)] at hpos

private theorem scaled_pow_const_residue {d : ℕ} {r : ℝ} (hr : r ≠ 0) (hA : A ^ d = r ^ d • 1)
    (k s : ℕ) : ((r⁻¹ • A) ^ (k * d + s)) = r⁻¹ ^ s • A ^ s := by
  have hnorm : (r⁻¹ • A) ^ d = 1 := by
    rw [smul_pow, hA, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr), one_smul]
  rw [pow_add, Nat.mul_comm k d, pow_mul, hnorm, one_pow, one_mul, smul_pow]

private theorem spectralRadius_of_norm_eq {B : Matrix ι ι ℂ} {r : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ B) (he : ∀ μ ∈ spectrum ℂ B, ‖μ‖ = r) :
    spectralRadius ℂ B = ENNReal.ofReal r := by
  unfold spectralRadius
  refine le_antisymm (iSup₂_le fun μ hμ => ?_) (le_iSup₂_of_le z hz ?_)
  · rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, he μ hμ]
  · rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, he z hz]

noncomputable def twoCycle : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 3, 0]

theorem twoCycle_sq : twoCycle ^ 2 = (6 : ℝ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, twoCycle, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem twoCycle_irreducible : twoCycle.IsIrreducible := by
  have hn (i j : Fin 2) : 0 ≤ twoCycle i j := by fin_cases i <;> fin_cases j <;> norm_num [twoCycle]
  apply (Matrix.isIrreducible_iff_exists_pow_pos hn).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by decide, by norm_num [twoCycle_sq]⟩
  · exact ⟨1, by decide, by norm_num [twoCycle]⟩
  · exact ⟨1, by decide, by norm_num [twoCycle]⟩
  · exact ⟨2, by decide, by norm_num [twoCycle_sq]⟩

theorem twoCycle_period (o : Fin 2) : periodAt twoCycle o = 2 := by
  apply periodAt_eq_of_power_scalar twoCycle_irreducible o (by decide) (by norm_num) twoCycle_sq
  intro k hk hkd
  have hk1 : k = 1 := by omega
  subst k
  fin_cases o <;> norm_num [twoCycle]

theorem twoCycle_charpoly : (twoCycle.map Complex.ofReal).charpoly = X ^ 2 - C (6 : ℂ) := by
  rw [Matrix.charpoly_fin_two]
  norm_num [twoCycle, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

/-- The exact two-cycle exercise, with spectrum, radius and both actual normalized powers. -/
theorem exercise01_twoCycle :
    twoCycle.IsIrreducible ∧ (∀ o, periodAt twoCycle o = 2) ∧
    (∀ μ : ℂ, μ ∈ spectrum ℂ (twoCycle.map Complex.ofReal) ↔
      μ = (Real.sqrt 6 : ℂ) ∨ μ = -(Real.sqrt 6 : ℂ)) ∧
    spectralRadius ℂ (twoCycle.map Complex.ofReal) = ENNReal.ofReal (Real.sqrt 6) ∧
    (∀ k : ℕ, ((Real.sqrt 6)⁻¹ • twoCycle) ^ (k * 2) = 1 ∧
      ((Real.sqrt 6)⁻¹ • twoCycle) ^ (k * 2 + 1) = (Real.sqrt 6)⁻¹ • twoCycle) := by
  let r := Real.sqrt 6
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hsq : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqc : (r : ℂ) ^ 2 = 6 := by exact_mod_cast hsq
  have hmem (μ : ℂ) : μ ∈ spectrum ℂ (twoCycle.map Complex.ofReal) ↔
      μ = (r : ℂ) ∨ μ = -(r : ℂ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, twoCycle_charpoly, Polynomial.IsRoot.def]
    simp only [eval_sub, eval_pow, eval_X, eval_C, ← hsqc, sq_eq_sq_iff_eq_or_eq_neg, sub_eq_zero]
  refine ⟨twoCycle_irreducible, twoCycle_period, hmem, ?_, ?_⟩
  · apply spectralRadius_of_norm_eq ((hmem _).mpr (Or.inl rfl))
    intro μ hμ
    change ‖μ‖ = r
    rcases (hmem μ).mp hμ with rfl | rfl <;> simp [Real.norm_of_nonneg hr.le]
  · intro k
    have h : twoCycle ^ 2 = r ^ 2 • 1 := by rw [hsq, twoCycle_sq]
    exact ⟨by simpa only [add_zero, pow_zero, one_smul] using scaled_pow_const_residue hr.ne' h k 0,
      by simpa only [pow_one] using scaled_pow_const_residue hr.ne' h k 1⟩

noncomputable def oneLoop : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 0]

theorem oneLoop_sq : oneLoop ^ 2 = !![7, 2; 3, 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, oneLoop, Matrix.mul_apply, Fin.sum_univ_two]

/-- The self-loop example has period one, a strictly positive square and eigenvalues 3 and −2. -/
theorem exercise02_oneLoop : oneLoop.IsPrimitive ∧ (∀ o, periodAt oneLoop o = 1) ∧
    (oneLoop.map Complex.ofReal).charpoly = (X - C (3 : ℂ)) * (X - C (-2 : ℂ)) ∧
    (∀ μ : ℂ, μ ∈ spectrum ℂ (oneLoop.map Complex.ofReal) ↔ μ = 3 ∨ μ = -2) := by
  have hprim : oneLoop.IsPrimitive := ⟨by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [oneLoop],
    ⟨2, by decide, by
      intro i j
      rw [oneLoop_sq]
      fin_cases i <;> fin_cases j <;> norm_num⟩⟩
  have hpoly : (oneLoop.map Complex.ofReal).charpoly = (X - C (3 : ℂ)) * (X - C (-2 : ℂ)) := by
    rw [Matrix.charpoly_fin_two]
    norm_num [oneLoop, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    simp only [map_ofNat]
    ring
  refine ⟨hprim, fun o => (isPrimitive_iff_periodAt_eq_one hprim.isIrreducible o).mp hprim, hpoly, ?_⟩
  intro μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hpoly, Polynomial.IsRoot.def]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]

private theorem vec3_apply_last {R : Type*} (a b c : R) : (![a, b, c] : Fin 3 → R) 2 = c := rfl

noncomputable def threeCycle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 0; 0, 0, 3; 4, 0, 0]

noncomputable def threeCycleSquare : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 6; 12, 0, 0; 0, 8, 0]

theorem threeCycle_sq : threeCycle ^ 2 = threeCycleSquare := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, threeCycle, threeCycleSquare, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    norm_num [vec3_apply_last]

theorem threeCycle_cube : threeCycle ^ 3 = (24 : ℝ) • 1 := by
  change threeCycle ^ (2 + 1) = _
  rw [pow_succ, threeCycle_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [threeCycle, threeCycleSquare, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> norm_num [vec3_apply_last]

theorem threeCycle_irreducible : threeCycle.IsIrreducible := by
  have hn (i j : Fin 3) : 0 ≤ threeCycle i j := by fin_cases i <;> fin_cases j <;> norm_num [threeCycle]
  apply (Matrix.isIrreducible_iff_exists_pow_pos hn).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨3, by decide, by norm_num [threeCycle_cube]⟩
  · exact ⟨1, by decide, by norm_num [threeCycle]⟩
  · exact ⟨2, by decide, by norm_num [threeCycle_sq, threeCycleSquare]⟩
  · exact ⟨2, by decide, by norm_num [threeCycle_sq, threeCycleSquare]⟩
  · exact ⟨3, by decide, by norm_num [threeCycle_cube]⟩
  · exact ⟨1, by decide, by norm_num [threeCycle]⟩
  · exact ⟨1, by decide, by norm_num [threeCycle]⟩
  · exact ⟨2, by decide, by norm_num [threeCycle_sq, threeCycleSquare]⟩
  · exact ⟨3, by decide, by norm_num [threeCycle_cube]⟩

theorem threeCycle_period (o : Fin 3) : periodAt threeCycle o = 3 := by
  apply periodAt_eq_of_power_scalar threeCycle_irreducible o (by decide) (by norm_num) threeCycle_cube
  intro k hk hkd
  interval_cases k
  · simp only [pow_one]
    fin_cases o <;> norm_num [threeCycle]
  · rw [threeCycle_sq]
    fin_cases o <;> norm_num [threeCycleSquare]

theorem threeCycle_charpoly : (threeCycle.map Complex.ofReal).charpoly = X ^ 3 - C (24 : ℂ) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.map_apply, threeCycle,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [map_ofNat, Fin.ext_iff]
  ring

noncomputable def threeCycleRadius : ℝ := (24 : ℝ) ^ (1 / 3 : ℝ)

theorem threeCycleRadius_cube : threeCycleRadius ^ 3 = 24 := by
  change ((24 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 24
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]
  norm_num

/-- The three-cycle exercise gives all three complex eigenvalues and exact residue-class powers. -/
theorem exercise03_threeCycle :
    threeCycle.IsIrreducible ∧ (∀ o, periodAt threeCycle o = 3) ∧
    (∀ μ : ℂ, μ ∈ spectrum ℂ (threeCycle.map Complex.ofReal) ↔ ∃ j : ℕ, j < 3 ∧
      μ = (threeCycleRadius : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j / (3 : ℂ)))) ∧
    spectralRadius ℂ (threeCycle.map Complex.ofReal) = ENNReal.ofReal threeCycleRadius ∧
    (∀ k : ℕ, (threeCycleRadius⁻¹ • threeCycle) ^ (k * 3) = 1 ∧
      (threeCycleRadius⁻¹ • threeCycle) ^ (k * 3 + 1) = threeCycleRadius⁻¹ • threeCycle ∧
      (threeCycleRadius⁻¹ • threeCycle) ^ (k * 3 + 2) = threeCycleRadius⁻¹ ^ 2 • threeCycleSquare) := by
  have hr : 0 < threeCycleRadius := by unfold threeCycleRadius; positivity
  have hrc : (threeCycleRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hc : (threeCycleRadius : ℂ) ^ 3 = 24 := by exact_mod_cast threeCycleRadius_cube
  have hmem (μ : ℂ) : μ ∈ spectrum ℂ (threeCycle.map Complex.ofReal) ↔
      (μ / (threeCycleRadius : ℂ)) ^ 3 = 1 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, threeCycle_charpoly, Polynomial.IsRoot.def]
    simp only [eval_sub, eval_pow, eval_X, eval_C, div_pow, sub_eq_zero, hc]
    rw [div_eq_iff (by norm_num : (24 : ℂ) ≠ 0), one_mul]
  refine ⟨threeCycle_irreducible, threeCycle_period, ?_, ?_, ?_⟩
  · intro μ
    rw [hmem, pow_period_eq_one_iff_exp 3 (by decide)]
    simp only [div_eq_iff hrc, Nat.cast_ofNat, mul_comm (threeCycleRadius : ℂ)]
  · apply spectralRadius_of_norm_eq ((hmem _).mpr (by rw [div_self hrc, one_pow]))
    intro μ hμ
    have h := Complex.norm_eq_one_of_pow_eq_one ((hmem μ).mp hμ) (by decide : (3 : ℕ) ≠ 0)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_eq_iff hr.ne', one_mul] at h
    exact h
  · intro k
    have h : threeCycle ^ 3 = threeCycleRadius ^ 3 • 1 := by rw [threeCycleRadius_cube, threeCycle_cube]
    exact ⟨by simpa only [add_zero, pow_zero, one_smul] using scaled_pow_const_residue hr.ne' h k 0,
      by simpa only [pow_one] using scaled_pow_const_residue hr.ne' h k 1,
      by simpa only [threeCycle_sq] using scaled_pow_const_residue hr.ne' h k 2⟩

end MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

namespace MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

open Matrix Polynomial Filter Topology Finset

section WholeSequence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℝ} {r : ℝ} {v w : ι → ℝ}

private theorem tendsto_residue_atTop {d : ℕ} (hd : 0 < d) (s : ℕ) :
    Tendsto (fun k : ℕ => k * d + s) atTop atTop := by
  refine tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨n, fun k hk => ?_⟩
  have h : k ≤ k * d := by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left k hd)
  omega

/-- The whole normalized power sequence converges exactly in period one. A nonzero period
larger than one gives distinct diagonal limits for residues zero and one. -/
theorem normalized_powers_converge_iff_period_one (hA : A.IsIrreducible) (o : ι) (hr : 0 < r)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w)
    (hpair : w ⬝ᵥ v = 1) :
    (∃ L : Matrix ι ι ℝ, Tendsto (fun k : ℕ => r⁻¹ ^ k • A ^ k) atTop (𝓝 L)) ↔
      periodAt A o = 1 := by
  let d := periodAt A o
  have hd : 0 < d := periodAt_pos hA o
  constructor
  · rintro ⟨L, hL⟩
    by_contra hne
    have h00 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL o) o
    have hseq (s : ℕ) := h00.comp (tendsto_residue_atTop hd s)
    have hcyclic (s : ℕ) := tendsto_irreducible_normalized_cyclic_power hA o hr hv hw hAv hwA hpair s o o
    have hzero : L o o = (d : ℝ) * v o * w o :=
      tendsto_nhds_unique (hseq 0) (by simpa only [Nat.cast_zero, add_zero, if_pos rfl] using hcyclic 0)
    have hno : classOf hA o o ≠ classOf hA o o + (1 : ZMod d) := by
      rw [classOf_self, zero_add, ne_comm]
      exact fun h0 => hne (ZMod.one_eq_zero_iff.mp h0)
    have hone : L o o = 0 := tendsto_nhds_unique (hseq 1)
      (by simpa only [Nat.cast_one, if_neg hno] using hcyclic 1)
    have hpos : 0 < (d : ℝ) * v o * w o := mul_pos (mul_pos (Nat.cast_pos.mpr hd) (hv o)) (hw o)
    rw [← hzero, hone] at hpos
    exact (lt_irrefl 0) hpos
  · intro h
    refine ⟨Matrix.vecMulVec v w, tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_⟩
    letI : Subsingleton (ZMod d) := ZMod.subsingleton_iff.mpr h
    have he : classOf hA o j = classOf hA o i := Subsingleton.elim _ _
    simpa only [h, mul_one, add_zero, Nat.cast_zero, Nat.cast_one, if_pos he, one_mul,
      Matrix.vecMulVec_apply] using tendsto_irreducible_normalized_cyclic_power hA o hr hv hw hAv hwA hpair 0 i j

end WholeSequence

private theorem vec4_apply_two {R : Type*} (a b c d : R) : (![a, b, c, d] : Fin 4 → R) 2 = c := rfl

private theorem vec4_apply_three {R : Type*} (a b c d : R) : (![a, b, c, d] : Fin 4 → R) 3 = d := rfl

noncomputable def bipartiteFour : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1/2, 1/2; 0, 0, 1/2, 1/2; 1/2, 1/2, 0, 0; 1/2, 1/2, 0, 0]

noncomputable def bipartiteFourSquare : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 0, 0; 1/2, 1/2, 0, 0; 0, 0, 1/2, 1/2; 0, 0, 1/2, 1/2]

theorem bipartiteFour_sq : bipartiteFour ^ 2 = bipartiteFourSquare := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, bipartiteFour, bipartiteFourSquare, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num [vec4_apply_two, vec4_apply_three]

theorem bipartiteFour_cube : bipartiteFour ^ 3 = bipartiteFour := by
  change bipartiteFour ^ (2 + 1) = bipartiteFour
  rw [pow_succ, bipartiteFour_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [bipartiteFour, bipartiteFourSquare, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num [vec4_apply_two, vec4_apply_three]

theorem bipartiteFour_odd (k : ℕ) : bipartiteFour ^ (k * 2 + 1) = bipartiteFour := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * 2 + 1 = 2 + (k * 2 + 1) by omega, pow_add, ih]
    exact (pow_succ bipartiteFour 2).symm.trans bipartiteFour_cube

theorem bipartiteFour_even (k : ℕ) (hk : 0 < k) : bipartiteFour ^ (k * 2) = bipartiteFourSquare := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [show (m + 1) * 2 = m * 2 + 1 + 1 by omega, pow_succ, bipartiteFour_odd, ← pow_two, bipartiteFour_sq]

theorem bipartiteFour_rowStochastic : bipartiteFour ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [bipartiteFour]
  · intro i
    fin_cases i <;> norm_num [bipartiteFour, Fin.sum_univ_four, vec4_apply_two, vec4_apply_three]

theorem bipartiteFour_irreducible : bipartiteFour.IsIrreducible := by
  apply (Matrix.isIrreducible_iff_exists_pow_pos fun i j =>
    Matrix.nonneg_of_mem_rowStochastic bipartiteFour_rowStochastic).mpr
  intro i j
  by_cases h : 0 < bipartiteFour i j
  · exact ⟨1, by decide, by simpa only [pow_one] using h⟩
  · refine ⟨2, by decide, ?_⟩
    rw [bipartiteFour_sq]
    fin_cases i <;> fin_cases j <;>
      (norm_num [bipartiteFour] at h <;> norm_num [bipartiteFourSquare])

theorem bipartiteFour_period (o : Fin 4) : periodAt bipartiteFour o = 2 := by
  have hdiag : 0 < (bipartiteFour ^ 2) o o := by
    rw [bipartiteFour_sq]
    fin_cases o <;> norm_num [bipartiteFourSquare]
  apply periodAt_eq_of_diag_power bipartiteFour_irreducible o (by decide) hdiag
  intro k _ h
  by_cases hd : k % 2 = 0
  · exact Nat.dvd_of_mod_eq_zero hd
  · have hk : k = k / 2 * 2 + 1 := by omega
    nth_rw 1 [hk] at h
    rw [bipartiteFour_odd] at h
    fin_cases o <;> norm_num [bipartiteFour] at h

theorem bipartiteFour_stationary : (fun _ : Fin 4 => (1/4 : ℝ)) ᵥ* bipartiteFour = fun _ => 1/4 := by
  funext j
  fin_cases j <;>
    simp only [Matrix.vecMul, dotProduct, bipartiteFour, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] <;> norm_num

/-- The two-by-two blocks in the four-state example give the stated powers. The entries
of these actual matrices agree with the stationary class formula in Theorem 34.5. -/
theorem exercise04_four_stochastic (o : Fin 4) :
    bipartiteFour ∈ Matrix.rowStochastic ℝ (Fin 4) ∧ bipartiteFour.IsIrreducible ∧
    periodAt bipartiteFour o = 2 ∧
    (∀ k > 0, bipartiteFour ^ (k * 2) = bipartiteFourSquare) ∧
    (∀ k : ℕ, bipartiteFour ^ (k * 2 + 1) = bipartiteFour) ∧
    (∀ i j, bipartiteFourSquare i j =
      if classOf bipartiteFour_irreducible o j = classOf bipartiteFour_irreducible o i then 1/2 else 0) ∧
    (∀ i j, bipartiteFour i j =
      if classOf bipartiteFour_irreducible o j = classOf bipartiteFour_irreducible o i + 1 then 1/2 else 0) := by
  refine ⟨bipartiteFour_rowStochastic, bipartiteFour_irreducible, bipartiteFour_period o,
    bipartiteFour_even, bipartiteFour_odd, ?_, ?_⟩
  all_goals
    have hsum : ∑ _ : Fin 4, (1/4 : ℝ) = 1 := by norm_num
    have hclass (s : ℕ) := tendsto_periodic_stochastic_powers bipartiteFour_irreducible o
      bipartiteFour_rowStochastic bipartiteFour_stationary hsum s
  · intro i j
    have hconst : Tendsto (fun k : ℕ => (bipartiteFour ^ (k * 2)) i j) atTop
        (𝓝 (bipartiteFourSquare i j)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk using
        congrFun (congrFun (bipartiteFour_even k (by omega)).symm i) j
    have h : Tendsto (fun k : ℕ => (bipartiteFour ^ (k * 2)) i j) atTop
        (𝓝 (if classOf bipartiteFour_irreducible o j = classOf bipartiteFour_irreducible o i
          then 1/2 else 0)) := by
      have hval : (periodAt bipartiteFour o : ℝ) * (1/4) = 1/2 := by rw [bipartiteFour_period]; norm_num
      have harg : (fun k : ℕ => (bipartiteFour ^ (k * periodAt bipartiteFour o + 0)) i j) =
          fun k => (bipartiteFour ^ (k * 2)) i j := by simp only [bipartiteFour_period, add_zero]
      have hl := hclass 0 i j
      rw [harg] at hl
      simpa only [Nat.cast_zero, add_zero, hval] using hl
    exact tendsto_nhds_unique hconst h
  · intro i j
    have hconst : Tendsto (fun k : ℕ => (bipartiteFour ^ (k * 2 + 1)) i j) atTop
        (𝓝 (bipartiteFour i j)) := by simpa only [bipartiteFour_odd] using tendsto_const_nhds
    have h : Tendsto (fun k : ℕ => (bipartiteFour ^ (k * 2 + 1)) i j) atTop
        (𝓝 (if classOf bipartiteFour_irreducible o j = classOf bipartiteFour_irreducible o i + 1
          then 1/2 else 0)) := by
      have hval : (periodAt bipartiteFour o : ℝ) * (1/4) = 1/2 := by rw [bipartiteFour_period]; norm_num
      have harg : (fun k : ℕ => (bipartiteFour ^ (k * periodAt bipartiteFour o + 1)) i j) =
          fun k => (bipartiteFour ^ (k * 2 + 1)) i j := by simp only [bipartiteFour_period]
      simpa only [harg, Nat.cast_one, hval] using hclass 1 i j
    exact tendsto_nhds_unique hconst h

noncomputable def reducibleDiagonal : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]

noncomputable def swapTwo : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swapTwo_sq : swapTwo ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, swapTwo, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem swapTwo_irreducible : swapTwo.IsIrreducible := by
  have hn (i j : Fin 2) : 0 ≤ swapTwo i j := by fin_cases i <;> fin_cases j <;> norm_num [swapTwo]
  apply (Matrix.isIrreducible_iff_exists_pow_pos hn).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by decide, by norm_num [swapTwo_sq]⟩
  · exact ⟨1, by decide, by norm_num [swapTwo]⟩
  · exact ⟨1, by decide, by norm_num [swapTwo]⟩
  · exact ⟨2, by decide, by norm_num [swapTwo_sq]⟩

/-- The diagonal example has no strictly positive Perron vector, while the swap is
irreducible of period two and never has a strictly positive power. -/
theorem exercise05_reducible_and_nonprimitive :
    (∀ i j, 0 ≤ reducibleDiagonal i j) ∧ ¬ reducibleDiagonal.IsIrreducible ∧
    spectralRadius ℂ (reducibleDiagonal.map Complex.ofReal) = 2 ∧
    (∀ v : Fin 2 → ℝ, reducibleDiagonal *ᵥ v = (2 : ℝ) • v → v 1 = 0) ∧
    swapTwo.IsIrreducible ∧ (∀ o, periodAt swapTwo o = 2) ∧ ¬ swapTwo.IsPrimitive ∧
    (∀ k : ℕ, swapTwo ^ (k * 2) = 1 ∧ swapTwo ^ (k * 2 + 1) = swapTwo) := by
  have hn (i j : Fin 2) : 0 ≤ reducibleDiagonal i j := by
    fin_cases i <;> fin_cases j <;> norm_num [reducibleDiagonal, Matrix.diagonal_apply]
  have hswap (o : Fin 2) : periodAt swapTwo o = 2 := by
    apply periodAt_eq_of_power_scalar swapTwo_irreducible o (by decide) (show 0 < (1 : ℝ) by norm_num)
      (by simpa only [one_smul] using swapTwo_sq)
    intro k hk hkd
    have hk1 : k = 1 := by omega
    subst k
    fin_cases o <;> norm_num [swapTwo]
  refine ⟨hn, ?_, ?_, ?_, swapTwo_irreducible, hswap, ?_, ?_⟩
  · intro h
    obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hn).mp h 0 1
    simp [reducibleDiagonal, Matrix.diagonal_pow] at hk
  · have hm (μ : ℂ) : μ ∈ spectrum ℂ (reducibleDiagonal.map Complex.ofReal) ↔ μ = 2 ∨ μ = 1 := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two, Polynomial.IsRoot.def]
      norm_num [reducibleDiagonal, Matrix.trace, Matrix.det_fin_two, Matrix.diagonal_apply, Fin.sum_univ_two]
      have hfactor : μ ^ 2 - 3 * μ + 2 = (μ - 2) * (μ - 1) := by ring
      rw [hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    unfold spectralRadius
    refine le_antisymm (iSup₂_le fun μ hμ => ?_) (le_iSup₂_of_le (2 : ℂ) ((hm _).mpr (Or.inl rfl)) ?_)
    · rcases (hm μ).mp hμ with rfl | rfl <;> norm_num [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
    · norm_num [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  · intro v hv
    have h1 := congrFun hv 1
    rw [reducibleDiagonal, Matrix.mulVec_diagonal] at h1
    change (1 : ℝ) * v 1 = 2 * v 1 at h1
    linarith
  · intro h
    have he := (isPrimitive_iff_periodAt_eq_one swapTwo_irreducible 0).mp h
    rw [hswap] at he
    contradiction
  · intro k
    rw [Nat.mul_comm k 2, pow_add, pow_mul, swapTwo_sq, one_pow, one_mul, pow_one]
    simp only [and_self]

end MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

namespace MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices

open Matrix Quiver Filter Topology Polynomial
open scoped ENNReal NNReal

/-- For at least two vertices the positive-length definition agrees with strong connectivity
of the positive-entry quiver. -/
theorem irreducible_iff_stronglyConnected {ι : Type*} [Nontrivial ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : A.IsIrreducible ↔ @Quiver.IsStronglyConnected ι A.toQuiver := by
  letI : Quiver ι := A.toQuiver
  refine ⟨fun h => h.connected.isStronglyConnected, fun h => ⟨hA, ?_⟩⟩
  intro i j
  by_cases hij : i = j
  · subst j
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨p⟩ := h i j
    obtain ⟨q⟩ := h j i
    have hp : 0 < p.length := Nat.pos_of_ne_zero (fun hz => hj (Path.eq_of_length_zero p hz).symm)
    exact ⟨p.comp q, by rw [Path.length_comp]; omega⟩
  · obtain ⟨p⟩ := h i j
    exact ⟨p, Nat.pos_of_ne_zero (fun hz => hij (Path.eq_of_length_zero p hz))⟩

/-- On a singleton the extra positive-return condition excludes exactly the zero matrix. -/
theorem irreducible_fin_one_iff (A : Matrix (Fin 1) (Fin 1) ℝ) : A.IsIrreducible ↔ 0 < A 0 0 := by
  letI : Quiver (Fin 1) := A.toQuiver
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨p, hp⟩ := h.connected 0 0
    cases p with
    | nil => simp at hp
    | @cons j _ p e => simpa only [Subsingleton.elim j 0] using e.down
  · intro h
    have hp (i j : Fin 1) : 0 < A i j := by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h
    refine ⟨fun i j => (hp i j).le, fun i j => ?_⟩
    have hj : j = i := Subsingleton.elim _ _
    subst j
    let e : i ⟶ i := PLift.up (hp i i)
    exact ⟨e.toPath, by simp⟩

/-- The two residue subsequences are exactly constant and have distinct limits. -/
theorem exercise01_twoCycle_limits :
    Tendsto (fun k : ℕ => ((Real.sqrt 6)⁻¹ • twoCycle) ^ (k * 2)) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => ((Real.sqrt 6)⁻¹ • twoCycle) ^ (k * 2 + 1)) atTop
      (𝓝 ((Real.sqrt 6)⁻¹ • twoCycle)) ∧
    ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      Tendsto (fun k : ℕ => ((Real.sqrt 6)⁻¹ • twoCycle) ^ k) atTop (𝓝 L) := by
  have he := exercise01_twoCycle.2.2.2.2
  have h0 : Tendsto (fun k : ℕ => ((Real.sqrt 6)⁻¹ • twoCycle) ^ (k * 2)) atTop (𝓝 1) := by
    simpa only [fun k => (he k).1] using tendsto_const_nhds
  have h1 : Tendsto (fun k : ℕ => ((Real.sqrt 6)⁻¹ • twoCycle) ^ (k * 2 + 1)) atTop
      (𝓝 ((Real.sqrt 6)⁻¹ • twoCycle)) := by simpa only [fun k => (he k).2] using tendsto_const_nhds
  refine ⟨h0, h1, ?_⟩
  rintro ⟨L, hL⟩
  have hL0 : L = 1 := tendsto_nhds_unique (hL.comp (tendsto_residue_atTop (by decide : 0 < 2) 0))
    (by simpa only [add_zero] using h0)
  have hL1 : L = (Real.sqrt 6)⁻¹ • twoCycle := tendsto_nhds_unique
    (hL.comp (tendsto_residue_atTop (by decide : 0 < 2) 1)) h1
  have heq := congrFun (congrFun (hL0.symm.trans hL1) 0) 0
  norm_num [twoCycle] at heq

/-- The self-loop example has a strictly dominant eigenvalue 3. -/
theorem exercise02_oneLoop_radius : spectralRadius ℂ (oneLoop.map Complex.ofReal) = 3 ∧
    ∀ μ ∈ spectrum ℂ (oneLoop.map Complex.ofReal), μ ≠ 3 → ‖μ‖ < 3 := by
  have hspec := exercise02_oneLoop.2.2.2
  refine ⟨?_, ?_⟩
  · unfold spectralRadius
    refine le_antisymm (iSup₂_le fun μ hμ => ?_) (le_iSup₂_of_le (3 : ℂ) ((hspec _).mpr (Or.inl rfl)) ?_)
    · rcases (hspec μ).mp hμ with rfl | rfl <;> norm_num [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
    · norm_num [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  · intro μ hm hne
    obtain rfl := ((hspec μ).mp hm).resolve_left hne
    norm_num

/-- The three exact residue sequences have the limits obtained from the computed powers. -/
theorem exercise03_threeCycle_limits :
    Tendsto (fun k : ℕ => (threeCycleRadius⁻¹ • threeCycle) ^ (k * 3)) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => (threeCycleRadius⁻¹ • threeCycle) ^ (k * 3 + 1)) atTop
      (𝓝 (threeCycleRadius⁻¹ • threeCycle)) ∧
    Tendsto (fun k : ℕ => (threeCycleRadius⁻¹ • threeCycle) ^ (k * 3 + 2)) atTop
      (𝓝 (threeCycleRadius⁻¹ ^ 2 • threeCycleSquare)) := by
  have he := exercise03_threeCycle.2.2.2.2
  exact ⟨by simpa only [fun k => (he k).1] using tendsto_const_nhds,
    by simpa only [fun k => (he k).2.1] using tendsto_const_nhds,
    by simpa only [fun k => (he k).2.2] using tendsto_const_nhds⟩

/-- There are two vertices in each of the two cyclic classes of the four-state example. -/
theorem exercise04_four_stochastic_classes (o i j : Fin 4) :
    classOf bipartiteFour_irreducible o j = classOf bipartiteFour_irreducible o i ↔
      (i.val < 2 ↔ j.val < 2) := by
  have hm := (exercise04_four_stochastic o).2.2.2.2.2.1 i j
  have h : 0 < bipartiteFourSquare i j ↔
      classOf bipartiteFour_irreducible o j = classOf bipartiteFour_irreducible o i := by
    rw [hm]
    split_ifs <;> simp_all
  rw [← h]
  fin_cases i <;> fin_cases j <;> norm_num [bipartiteFourSquare]

end MathLibrary.LinearAlgebra.PeriodicNonnegativeMatrices
