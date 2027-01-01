import MathLibrary.ApproximationTheory.RankOneLatticeDual
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Probability.Distributions.Uniform
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
noncomputable section

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
abbrev lPrimeGenerator (p d : ℕ) := {z : Fin d → ZMod p // z≠0}

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
def lPrimeLift {p d : ℕ} (z : Fin d → ZMod p) : lFrequency d :=
  fun i => ((z i).val : ℤ)

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_lift_mod {p : ℕ} [Fact p.Prime] {d : ℕ} (z : Fin d → ZMod p) (i : Fin d) :
    (lPrimeLift z i : ZMod p)=z i := by
  rw [lPrimeLift,Int.cast_natCast,ZMod.natCast_val,ZMod.cast_id]

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_generator_nonempty {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) :
    Nonempty (lPrimeGenerator p d) := by
  let i : Fin d := ⟨0,hd⟩
  refine ⟨⟨Pi.single i (1:ZMod p),?_⟩⟩
  intro h
  have H:=congrFun h i
  exact one_ne_zero (by simpa only [Pi.single_eq_same,Pi.zero_apply] using H)

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_generator_card (p d : ℕ) [Fact p.Prime] :
    Fintype.card (lPrimeGenerator p d)=p^d-1 := by
  unfold lPrimeGenerator
  rw [Fintype.card_subtype_compl (fun z : Fin d → ZMod p=>z=0),Fintype.card_subtype_eq,
    Fintype.card_fun,Fintype.card_fin,ZMod.card]

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_generator_gcd {p : ℕ} [hp : Fact p.Prime] {d : ℕ} (z : lPrimeGenerator p d) :
    lGeneratorGCD p (lPrimeLift z.val)=1 := by
  rcases (Nat.dvd_prime hp.out).mp (l_gcd_dvd_N p (lPrimeLift z.val)) with h|h
  · exact h
  · exfalso
    apply z.property
    funext i
    have H:=l_gcd_dvd_coord p (lPrimeLift z.val) i
    rw [h,←ZMod.intCast_zmod_eq_zero_iff_dvd,l_prime_lift_mod] at H
    exact H

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_distinct_nodes {p : ℕ} [hp : Fact p.Prime] {d : ℕ} (z : lPrimeGenerator p d)
    (θ : lTorus d) : (lDistinctNodes p (lPrimeLift z.val) θ).card=p :=
  l_distinct_node_card hp.out.pos (lPrimeLift z.val) θ (l_prime_generator_gcd z)

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
def lPrimeDot (p : ℕ) [Fact p.Prime] {d : ℕ} (k : lFrequency d) :
    (Fin d → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun z := ∑ i,(k i : ZMod p)*z i
  map_add' x y := by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a z := by
    simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_dot_apply {p : ℕ} [Fact p.Prime] {d : ℕ} (k : lFrequency d) (z : Fin d → ZMod p) :
    lPrimeDot p k z=∑ i,(k i : ZMod p)*z i := rfl

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_collision_iff {p : ℕ} [Fact p.Prime] {d : ℕ} (k : lFrequency d) (z : Fin d → ZMod p) :
    k∈lDual p (lPrimeLift z) ↔ lPrimeDot p k z=0 := by
  rw [l_dual_iff,←ZMod.intCast_zmod_eq_zero_iff_dvd,lDot,l_prime_dot_apply]
  push_cast
  simp_rw [l_prime_lift_mod]

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_divisible_zero {p : ℕ} [Fact p.Prime] {d : ℕ} (k : lFrequency d)
    (hk : ∀ i,(p:ℤ)∣k i) (z : Fin d → ZMod p) : lPrimeDot p k z=0 := by
  rw [l_prime_dot_apply]
  have H (i : Fin d) : (k i:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hk i)
  simp [H]

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_dot_surjective {p : ℕ} [Fact p.Prime] {d : ℕ} (k : lFrequency d)
    (hk : ¬∀ i,(p:ℤ)∣k i) : Function.Surjective (lPrimeDot p k) := by
  push Not at hk
  obtain ⟨i,hi⟩:=hk
  have hn : (k i:ZMod p)≠0:=fun H=>hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H)
  intro y
  refine ⟨Pi.single i (y/(k i:ZMod p)),?_⟩
  rw [l_prime_dot_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,div_eq_mul_inv,mul_left_comm,mul_inv_cancel₀ hn,mul_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,mul_zero]
  · simp

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_kernel_card {p : ℕ} [Fact p.Prime] {d : ℕ} (k : lFrequency d)
    (hk : ¬∀ i,(p:ℤ)∣k i) :
    Nat.card (LinearMap.ker (lPrimeDot p k))=p^(d-1) := by
  let L := lPrimeDot p k
  have htop : LinearMap.range L=⊤ := LinearMap.range_eq_top.mpr (l_prime_dot_surjective k hk)
  have hdim := L.finrank_range_add_finrank_ker
  rw [htop,finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at hdim
  have hker : Module.finrank (ZMod p) (LinearMap.ker L)=d-1 := by omega
  letI : Fintype (LinearMap.ker L) := Fintype.ofFinite _
  change Nat.card (LinearMap.ker L)=p^(d-1)
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card,hker]

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
def lPrimeCollisionEvent {p : ℕ} [Fact p.Prime] {d : ℕ} (k : lFrequency d) :
    Set (lPrimeGenerator p d) := {z | k∈lDual p (lPrimeLift z.val)}

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_event_card_divisible {p : ℕ} [Fact p.Prime] {d : ℕ} (k : lFrequency d)
    (hk : ∀ i,(p:ℤ)∣k i) :
    Fintype.card (lPrimeCollisionEvent k : Set (lPrimeGenerator p d))=p^d-1 := by
  have he : lPrimeCollisionEvent (p:=p) k=Set.univ := by
    ext z
    simp only [lPrimeCollisionEvent,Set.mem_setOf_eq,Set.mem_univ,iff_true]
    exact (l_prime_collision_iff k z.val).mpr (l_prime_divisible_zero k hk z.val)
  calc
    Fintype.card (lPrimeCollisionEvent k : Set (lPrimeGenerator p d)) =
      Nat.card (lPrimeCollisionEvent k : Set (lPrimeGenerator p d)) := Nat.card_eq_fintype_card.symm
    _ = Nat.card (lPrimeGenerator p d) :=
      Nat.card_congr ((Equiv.setCongr he).trans (Equiv.Set.univ _))
    _ = Fintype.card (lPrimeGenerator p d) := Nat.card_eq_fintype_card
    _ = p^d-1 := l_prime_generator_card p d

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
def lPrimeEventKerEquiv {p : ℕ} [Fact p.Prime] {d : ℕ} (k : lFrequency d) :
    (lPrimeCollisionEvent k : Set (lPrimeGenerator p d)) ≃
      {z : LinearMap.ker (lPrimeDot p k) // z≠0} where
  toFun z := ⟨⟨z.val.val,LinearMap.mem_ker.mpr ((l_prime_collision_iff k z.val.val).mp z.property)⟩,
    fun h=>z.val.property (congrArg Subtype.val h)⟩
  invFun z := ⟨⟨z.val.val,fun h=>z.property (Subtype.ext h)⟩,
    (l_prime_collision_iff k z.val.val).mpr (LinearMap.mem_ker.mp z.val.property)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_event_card_nondivisible {p : ℕ} [Fact p.Prime] {d : ℕ} (k : lFrequency d)
    (hk : ¬∀ i,(p:ℤ)∣k i) :
    Fintype.card (lPrimeCollisionEvent k : Set (lPrimeGenerator p d))=p^(d-1)-1 := by
  let K := LinearMap.ker (lPrimeDot p k)
  letI : Fintype K := Fintype.ofFinite _
  have H : Fintype.card K=p^(d-1) := (Nat.card_eq_fintype_card (α:=K)).symm.trans (l_prime_kernel_card k hk)
  rw [Fintype.card_congr (lPrimeEventKerEquiv k),Fintype.card_subtype_compl (fun z : K => z=0),
    Fintype.card_subtype_eq,H]

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
def lPrimeGeneratorPMF {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) : PMF (lPrimeGenerator p d) := by
  letI : Nonempty (lPrimeGenerator p d) := l_prime_generator_nonempty hd
  exact PMF.uniformOfFintype _

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
def lPrimeCollisionProbability {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0<d) (k : lFrequency d) : ℝ :=
  ((lPrimeGeneratorPMF (p:=p) hd).toOuterMeasure (lPrimeCollisionEvent k)).toReal

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
def lPrimeQ (p d : ℕ) : ℝ := ((p:ℝ)^(d-1)-1)/((p:ℝ)^d-1)

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_q_den_pos {p : ℕ} [hp : Fact p.Prime] {d : ℕ} (hd : 0<d) : 0<(p:ℝ)^d-1 := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hx : 1≤(p:ℝ)^(d-1):=one_le_pow₀ hp1.le
  have he : (p:ℝ)^d=(p:ℝ)^(d-1)*p := by
    conv_lhs => rw [show d=d-1+1 by omega,pow_succ]
  rw [he]
  nlinarith

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_collision_probability {p : ℕ} [hp : Fact p.Prime] {d : ℕ} (hd : 0<d) (k : lFrequency d) :
    lPrimeCollisionProbability (p:=p) hd k=if ∀ i,(p:ℤ)∣k i then 1 else lPrimeQ p d := by
  letI : Nonempty (lPrimeGenerator p d) := l_prime_generator_nonempty hd
  rw [lPrimeCollisionProbability,lPrimeGeneratorPMF,PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,l_prime_generator_card]
  have hbase : 0<p:=hp.out.pos
  have hN : 1≤p^d := by have H:=pow_pos hbase d; omega
  have hM : 1≤p^(d-1) := by have H:=pow_pos hbase (d-1); omega
  by_cases hk : ∀ i,(p:ℤ)∣k i
  · rw [if_pos hk,l_prime_event_card_divisible k hk,Nat.cast_sub hN,Nat.cast_pow,Nat.cast_one]
    exact div_self (l_prime_q_den_pos (p:=p) hd).ne'
  · rw [if_neg hk,l_prime_event_card_nondivisible k hk,Nat.cast_sub hN,Nat.cast_sub hM,Nat.cast_pow,Nat.cast_pow,Nat.cast_one,lPrimeQ]

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_q_lt_inv {p : ℕ} [hp : Fact p.Prime] {d : ℕ} (hd : 0<d) :
    lPrimeQ p d<1/(p:ℝ) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hpos := l_prime_q_den_pos (p:=p) hd
  have he : (p:ℝ)^d=(p:ℝ)^(d-1)*p := by
    conv_lhs => rw [show d=d-1+1 by omega,pow_succ]
  unfold lPrimeQ
  apply (div_lt_div_iff₀ hpos (by linarith)).mpr
  rw [he]
  nlinarith

/-- Math Workspace anchor: h-bde7bdd6eb517752 -/
theorem l_prime_q_one_dim (p : ℕ) : lPrimeQ p 1=0 := by
  simp [lPrimeQ]

end
end MathLibrary.ApproximationTheory.PrimeLatticeCollision
