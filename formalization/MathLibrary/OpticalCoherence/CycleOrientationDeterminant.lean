import MathLibrary.OpticalCoherence.CycleDeterminantContributions
import Mathlib.GroupTheory.Perm.Cycle.Factors

open Matrix Equiv Finset
open scoped ComplexConjugate BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem cycle_signed_factors_product (K : Matrix ι ι ℂ) (σ : Equiv.Perm ι) :
    cycleSignedMatrixProduct K σ =
      ∏ c ∈ σ.cycleFactorsFinset, cycleSignedMatrixProduct K c := by
  obtain ⟨l, hn, he⟩ := σ.cycleFactorsFinset.exists_list_nodup_eq
  have h := (Equiv.Perm.cycleFactorsFinset_eq_list_toFinset hn).mp he.symm
  calc
    _ = (l.map (cycleSignedMatrixProduct K)).prod := by
      rw [← h.2.2,cycle_signed_disjoint_list K l h.2.1]
    _ = _ := by rw [← he,List.prod_toFinset _ hn]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
def reverseCycleFactor (σ c : Equiv.Perm ι) : Equiv.Perm ι :=
  (σ * c⁻¹) * c⁻¹

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem cycle_complement_disjoint (σ c : Equiv.Perm ι)
    (hc : c ∈ σ.cycleFactorsFinset) :
    (σ*c⁻¹).Disjoint c⁻¹ := by
  have h := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  exact h.mono le_rfl (by simp)

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem cycle_complement_factors (σ c : Equiv.Perm ι)
    (hc : c ∈ σ.cycleFactorsFinset) :
    (σ*c⁻¹).cycleFactorsFinset = σ.cycleFactorsFinset.erase c := by
  let q := σ*c⁻¹
  have hD : q.Disjoint c := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have hC : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hEq : σ.cycleFactorsFinset = q.cycleFactorsFinset ∪ {c} := by
    have he : q*c=σ := by simp [q]
    rw [← he,hD.cycleFactorsFinset_mul_eq_union,hC.cycleFactorsFinset_eq_singleton]
  have hn : c ∉ q.cycleFactorsFinset := by
    have hds := hD.disjoint_cycleFactorsFinset
    rw [hC.cycleFactorsFinset_eq_singleton] at hds
    exact fun hm => Finset.disjoint_left.mp hds hm (Finset.mem_singleton_self c)
  change q.cycleFactorsFinset = _
  rw [hEq,Finset.union_singleton,Finset.erase_insert hn]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem reversed_cycle_factors (σ c : Equiv.Perm ι)
    (hc : c ∈ σ.cycleFactorsFinset) :
    (reverseCycleFactor σ c).cycleFactorsFinset =
      insert c⁻¹ (σ.cycleFactorsFinset.erase c) := by
  have hC : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  rw [reverseCycleFactor, (cycle_complement_disjoint σ c hc).cycleFactorsFinset_mul_eq_union,
    hC.inv.cycleFactorsFinset_eq_singleton, cycle_complement_factors σ c hc, Finset.union_singleton]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem reversed_cycle_support (σ c : Equiv.Perm ι)
    (hc : c ∈ σ.cycleFactorsFinset) :
    (reverseCycleFactor σ c).support = σ.support := by
  have hD := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have he : (σ*c⁻¹)*c=σ := by simp
  rw [reverseCycleFactor, (cycle_complement_disjoint σ c hc).support_mul, Equiv.Perm.support_inv,
    ← hD.support_mul,he]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem cycle_orientations_unique (σ c : Equiv.Perm ι)
    (hc : c ∈ σ.cycleFactorsFinset) (hn : c⁻¹ ≠ c) :
    c⁻¹ ∉ σ.cycleFactorsFinset := by
  intro hi
  have hD := σ.cycleFactorsFinset_pairwise_disjoint hi hc hn
  have h := hD.disjoint_support
  rw [Equiv.Perm.support_inv,disjoint_self] at h
  exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support.ne_empty h

omit [Fintype ι] [DecidableEq ι] in
/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem reverse_cycle_factor_involutive (σ c : Equiv.Perm ι) :
    reverseCycleFactor (reverseCycleFactor σ c) c⁻¹ = σ := by
  unfold reverseCycleFactor
  group

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
def flipOrientation (c σ : Equiv.Perm ι) : Equiv.Perm ι :=
  if c ∈ σ.cycleFactorsFinset then reverseCycleFactor σ c
  else if c⁻¹ ∈ σ.cycleFactorsFinset then reverseCycleFactor σ c⁻¹
  else σ

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem flip_orientation_involutive (c : Equiv.Perm ι) :
    Function.Involutive (flipOrientation c) := by
  intro σ
  by_cases hc : c ∈ σ.cycleFactorsFinset
  · have hs : flipOrientation c σ = reverseCycleFactor σ c := by simp [flipOrientation,hc]
    rw [hs]
    have hf := reversed_cycle_factors σ c hc
    by_cases he : c⁻¹ = c
    · have hfix : reverseCycleFactor σ c = σ := by
        unfold reverseCycleFactor
        calc
          _ = (σ*c⁻¹)*c := congrArg ((σ*c⁻¹)*·) he
          _ = _ := by simp
      rw [hfix,hs,hfix]
    · have hm : c ∉ (reverseCycleFactor σ c).cycleFactorsFinset := by
        rw [hf]
        simp [Ne.symm he]
      have hi : c⁻¹ ∈ (reverseCycleFactor σ c).cycleFactorsFinset := by rw [hf];simp
      rw [flipOrientation,if_neg hm,if_pos hi,reverse_cycle_factor_involutive]
  · by_cases hi : c⁻¹ ∈ σ.cycleFactorsFinset
    · have hs : flipOrientation c σ = reverseCycleFactor σ c⁻¹ := by simp [flipOrientation,hc,hi]
      rw [hs]
      have hf := reversed_cycle_factors σ c⁻¹ hi
      have hm : c ∈ (reverseCycleFactor σ c⁻¹).cycleFactorsFinset := by rw [hf];simp
      rw [flipOrientation,if_pos hm]
      simpa using reverse_cycle_factor_involutive σ c⁻¹
    · have hs : flipOrientation c σ = σ := by simp [flipOrientation,hc,hi]
      rw [hs,hs]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
def unorientedCycle (c : Equiv.Perm ι) : Finset (Equiv.Perm ι) := {c,c⁻¹}

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
@[simp] theorem unoriented_cycle_inv (c : Equiv.Perm ι) :
    unorientedCycle c⁻¹ = unorientedCycle c := by
  ext q
  simp [unorientedCycle,or_comm]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem unoriented_cycle_eq_iff (c d : Equiv.Perm ι) :
    unorientedCycle d = unorientedCycle c ↔ d=c ∨ d=c⁻¹ := by
  constructor
  · intro h
    have hd : d ∈ unorientedCycle d := by simp [unorientedCycle]
    rw [h] at hd
    simpa [unorientedCycle] using hd
  · rintro (rfl|rfl)
    · rfl
    · exact unoriented_cycle_inv c

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem orientation_erase_no_inverse (σ c : Equiv.Perm ι)
    (hc : c ∈ σ.cycleFactorsFinset) : c⁻¹ ∉ σ.cycleFactorsFinset.erase c := by
  intro h
  exact cycle_orientations_unique σ c hc (Finset.mem_erase.mp h).1 (Finset.mem_erase.mp h).2

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem orientation_erase_class_ne (σ c : Equiv.Perm ι)
    (hc : c ∈ σ.cycleFactorsFinset) (d : Equiv.Perm ι)
    (hd : d ∈ σ.cycleFactorsFinset.erase c) : unorientedCycle d ≠ unorientedCycle c := by
  intro h
  rcases (unoriented_cycle_eq_iff c d).mp h with rfl|rfl
  · exact (Finset.mem_erase.mp hd).1 rfl
  · exact orientation_erase_no_inverse σ c hc hd

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
def meanCycleContribution (K : Matrix ι ι ℂ) (c : Equiv.Perm ι) : ℂ :=
  (cycleSignedMatrixProduct K c + cycleSignedMatrixProduct K c⁻¹)/2

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
@[simp] theorem mean_cycle_inv (K : Matrix ι ι ℂ) (c : Equiv.Perm ι) :
    meanCycleContribution K c⁻¹ = meanCycleContribution K c := by
  simp [meanCycleContribution,add_comm]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
def selectedCycleContribution (K : Matrix ι ι ℂ)
    (S : Finset (Finset (Equiv.Perm ι))) (c : Equiv.Perm ι) : ℂ :=
  if unorientedCycle c ∈ S then meanCycleContribution K c else cycleSignedMatrixProduct K c

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
def orientationDetTerm (K : Matrix ι ι ℂ)
    (S : Finset (Finset (Equiv.Perm ι))) (σ : Equiv.Perm ι) : ℂ :=
  (∏ i ∈ σ.supportᶜ, K i i) * ∏ c ∈ σ.cycleFactorsFinset, selectedCycleContribution K S c

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem orientation_det_term_empty (K : Matrix ι ι ℂ) (σ : Equiv.Perm ι) :
    orientationDetTerm K ∅ σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, K (σ i) i := by
  rw [orientationDetTerm]
  simp only [selectedCycleContribution, Finset.notMem_empty, if_false]
  rw [← cycle_signed_factors_product K σ, mul_comm, ← cycle_matrix_det_term K σ]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem selected_cycle_insert_other (K : Matrix ι ι ℂ)
    (S : Finset (Finset (Equiv.Perm ι))) (c d : Equiv.Perm ι)
    (h : unorientedCycle d ≠ unorientedCycle c) :
    selectedCycleContribution K (insert (unorientedCycle c) S) d =
      selectedCycleContribution K S d := by
  simp [selectedCycleContribution, Finset.mem_insert, h]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem orientation_det_step_member (K : Matrix ι ι ℂ)
    (S : Finset (Finset (Equiv.Perm ι))) (σ c : Equiv.Perm ι)
    (hc : c ∈ σ.cycleFactorsFinset) (hs : unorientedCycle c ∉ S) :
    orientationDetTerm K (insert (unorientedCycle c) S) σ =
      (orientationDetTerm K S σ + orientationDetTerm K S (reverseCycleFactor σ c))/2 := by
  let P := ∏ d ∈ σ.cycleFactorsFinset.erase c, selectedCycleContribution K S d
  have hp : (∏ d ∈ σ.cycleFactorsFinset.erase c, selectedCycleContribution K (insert (unorientedCycle c) S) d) = P := by
    apply Finset.prod_congr rfl
    intro d hd
    exact selected_cycle_insert_other K S c d (orientation_erase_class_ne σ c hc d hd)
  have h1 : (∏ d ∈ σ.cycleFactorsFinset, selectedCycleContribution K S d) =
      cycleSignedMatrixProduct K c * P := by
    rw [← Finset.mul_prod_erase _ _ hc]
    simp [selectedCycleContribution,hs,P]
  have h2 : (∏ d ∈ σ.cycleFactorsFinset, selectedCycleContribution K (insert (unorientedCycle c) S) d) =
      meanCycleContribution K c * P := by
    rw [← Finset.mul_prod_erase _ _ hc,hp]
    simp [selectedCycleContribution]
  have h3 : (∏ d ∈ (reverseCycleFactor σ c).cycleFactorsFinset, selectedCycleContribution K S d) =
      cycleSignedMatrixProduct K c⁻¹ * P := by
    rw [reversed_cycle_factors σ c hc, Finset.prod_insert (orientation_erase_no_inverse σ c hc)]
    simp [selectedCycleContribution,hs,P]
  rw [orientationDetTerm,orientationDetTerm,orientationDetTerm,
    reversed_cycle_support σ c hc,h1,h2,h3,meanCycleContribution]
  ring

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem orientation_det_step (K : Matrix ι ι ℂ)
    (S : Finset (Finset (Equiv.Perm ι))) (σ c : Equiv.Perm ι)
    (hs : unorientedCycle c ∉ S) :
    orientationDetTerm K (insert (unorientedCycle c) S) σ =
      (orientationDetTerm K S σ + orientationDetTerm K S (flipOrientation c σ))/2 := by
  by_cases hc : c ∈ σ.cycleFactorsFinset
  · rw [flipOrientation,if_pos hc]
    exact orientation_det_step_member K S σ c hc hs
  · rw [flipOrientation,if_neg hc]
    by_cases hi : c⁻¹ ∈ σ.cycleFactorsFinset
    · rw [if_pos hi]
      simpa using orientation_det_step_member K S σ c⁻¹ hi (by simpa using hs)
    · rw [if_neg hi]
      have hp : orientationDetTerm K (insert (unorientedCycle c) S) σ =
          orientationDetTerm K S σ := by
        unfold orientationDetTerm
        congr 1
        apply Finset.prod_congr rfl
        intro d hd
        apply selected_cycle_insert_other K S c d
        intro h
        rcases (unoriented_cycle_eq_iff c d).mp h with rfl|rfl
        · contradiction
        · contradiction
      rw [hp]
      ring

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem orientation_det_sum_insert (K : Matrix ι ι ℂ)
    (S : Finset (Finset (Equiv.Perm ι))) (c : Equiv.Perm ι)
    (hs : unorientedCycle c ∉ S) :
    (∑ σ : Equiv.Perm ι, orientationDetTerm K (insert (unorientedCycle c) S) σ) =
      ∑ σ : Equiv.Perm ι, orientationDetTerm K S σ := by
  simp_rw [orientation_det_step K S _ c hs]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  let e : Equiv.Perm (Equiv.Perm ι) :=
    ⟨flipOrientation c,flipOrientation c,flip_orientation_involutive c,flip_orientation_involutive c⟩
  have he : (∑ σ : Equiv.Perm ι, orientationDetTerm K S (flipOrientation c σ)) =
      ∑ σ : Equiv.Perm ι, orientationDetTerm K S σ := Equiv.sum_comp e (orientationDetTerm K S)
  rw [he]
  ring

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem orientation_det_sum (K : Matrix ι ι ℂ)
    (S : Finset (Finset (Equiv.Perm ι))) :
    (∑ σ : Equiv.Perm ι, orientationDetTerm K S σ) = K.det := by
  induction S using Finset.induction_on with
  | empty => simp_rw [orientation_det_term_empty,Matrix.det_apply']
  | @insert C S hnot ih =>
    by_cases he : ∃ c : Equiv.Perm ι, C = unorientedCycle c
    · obtain ⟨c,rfl⟩ := he
      rw [orientation_det_sum_insert K S c hnot,ih]
    · rw [← ih]
      apply Finset.sum_congr rfl
      intro σ hσ
      unfold orientationDetTerm
      congr 1
      apply Finset.prod_congr rfl
      intro d hd
      simp [selectedCycleContribution,Finset.mem_insert,show unorientedCycle d ≠ C from fun h => he ⟨d,h.symm⟩]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem cycle_mean_det_formula (K : Matrix ι ι ℂ) :
    K.det = ∑ σ : Equiv.Perm ι,
      (∏ i ∈ σ.supportᶜ, K i i) *
        ∏ c ∈ σ.cycleFactorsFinset, meanCycleContribution K c := by
  rw [← orientation_det_sum K (Finset.univ : Finset (Finset (Equiv.Perm ι)))]
  simp [orientationDetTerm,selectedCycleContribution]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem cycle_mean_eq_of_invariants (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian)
    (hnorm : ∀ i j, ‖K i j‖ = ‖Q i j‖)
    (hcycle : ∀ c : Equiv.Perm ι, c.IsCycle → 3 ≤ c.support.card →
      (∀ i ∈ c.support, K (c i) i ≠ 0) →
      (cycleMatrixProduct K c).re = (cycleMatrixProduct Q c).re)
    (c : Equiv.Perm ι) (hc : c.IsCycle) :
    meanCycleContribution K c = meanCycleContribution Q c := by
  have h2 : 2 ≤ c.support.card := Equiv.Perm.two_le_card_support_of_ne_one hc.ne_one
  by_cases hm : 3 ≤ c.support.card
  · have hRe : (cycleMatrixProduct K c).re = (cycleMatrixProduct Q c).re := by
      by_cases hz : ∀ i ∈ c.support, K (c i) i ≠ 0
      · exact hcycle c hc hm hz
      · simp only [not_forall,not_not] at hz
        obtain ⟨i,hi,hz⟩ := hz
        have hq : Q (c i) i = 0 := by
          apply norm_eq_zero.mp
          rw [← hnorm, hz,norm_zero]
        have hK0 : cycleMatrixProduct K c = 0 := Finset.prod_eq_zero hi hz
        have hQ0 : cycleMatrixProduct Q c = 0 := Finset.prod_eq_zero hi hq
        rw [hK0,hQ0]
    rw [meanCycleContribution,meanCycleContribution,cycle_long_pair_contribution K hK c hc hm,
      cycle_long_pair_contribution Q hQ c hc hm,hRe]
  · have hc2 : c.support.card = 2 := by omega
    obtain ⟨i,j,hij,rfl⟩ := Equiv.Perm.card_support_eq_two.mp hc2
    simp only [meanCycleContribution,Equiv.Perm.inv_def,Equiv.symm_swap]
    rw [cycle_swap_signed_contribution K hK i j hij,
      cycle_swap_signed_contribution Q hQ i j hij,hnorm]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem hermitian_det_eq_of_cycle_invariants (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian)
    (hdiag : ∀ i, K i i = Q i i)
    (hnorm : ∀ i j, ‖K i j‖ = ‖Q i j‖)
    (hcycle : ∀ c : Equiv.Perm ι, c.IsCycle → 3 ≤ c.support.card →
      (∀ i ∈ c.support, K (c i) i ≠ 0) →
      (cycleMatrixProduct K c).re = (cycleMatrixProduct Q c).re) :
    K.det = Q.det := by
  rw [cycle_mean_det_formula K,cycle_mean_det_formula Q]
  apply Finset.sum_congr rfl
  intro σ hσ
  congr 1
  · exact Finset.prod_congr rfl fun i _ => hdiag i
  · apply Finset.prod_congr rfl
    intro c hc
    exact cycle_mean_eq_of_invariants K Q hK hQ hnorm hcycle c
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem cycle_matrix_product_subtype (K : Matrix ι ι ℂ) (A : Finset ι)
    (c : Equiv.Perm {i : ι // i∈A}) :
    letI : Fintype {i : ι // i∈A} := Subtype.fintype _
    cycleMatrixProduct (Matrix.toSquareBlockProp K (fun i => i∈A)) c =
      cycleMatrixProduct K (Equiv.Perm.ofSubtype c) := by
  letI : Fintype {i : ι // i∈A} := Subtype.fintype _
  change (∏ i ∈ c.support, K (c i).val i.val) = cycleMatrixProduct K (Equiv.Perm.ofSubtype c)
  unfold cycleMatrixProduct
  rw [Equiv.Perm.support_ofSubtype,Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i hi
  change K (c i).val i.val = K ((Equiv.Perm.ofSubtype c) i.val) i.val
  rw [Equiv.Perm.ofSubtype_apply_of_mem c i.prop]

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem hermitian_principal_minors_eq_of_cycle_invariants (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian)
    (hdiag : ∀ i, K i i = Q i i)
    (hnorm : ∀ i j, ‖K i j‖ = ‖Q i j‖)
    (hcycle : ∀ c : Equiv.Perm ι, c.IsCycle → 3 ≤ c.support.card →
      (∀ i ∈ c.support, K (c i) i ≠ 0) →
      (cycleMatrixProduct K c).re = (cycleMatrixProduct Q c).re)
    (A : Finset ι) : principalMinor K A = principalMinor Q A := by
  letI : Fintype {i : ι // i∈A} := Subtype.fintype _
  let M := Matrix.toSquareBlockProp K (fun i => i∈A)
  let N := Matrix.toSquareBlockProp Q (fun i => i∈A)
  change M.det = N.det
  have hM : M.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    exact hK.apply i.val j.val
  have hN : N.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    exact hQ.apply i.val j.val
  apply hermitian_det_eq_of_cycle_invariants M N hM hN
    (fun i => hdiag i.val) (fun i j => hnorm i.val j.val)
  intro c hc hm hne
  let d : Equiv.Perm ι := Equiv.Perm.ofSubtype c
  have hd : d.IsCycle := by
    exact Equiv.Perm.IsCycle.extendDomain (Equiv.refl _) hc
  have hcard : d.support.card = c.support.card := by
    simp [d,Equiv.Perm.support_ofSubtype]
  have hp : ∀ i ∈ d.support, K (d i) i ≠ 0 := by
    intro i hi
    obtain ⟨ha,hc'⟩ := (Equiv.Perm.mem_support_ofSubtype i c).mp hi
    rw [show d i = (c ⟨i,ha⟩).val from Equiv.Perm.ofSubtype_apply_of_mem c ha]
    exact hne ⟨i,ha⟩ hc'
  change (cycleMatrixProduct (Matrix.toSquareBlockProp K (fun i => i∈A)) c).re =
    (cycleMatrixProduct (Matrix.toSquareBlockProp Q (fun i => i∈A)) c).re
  rw [cycle_matrix_product_subtype K A c, cycle_matrix_product_subtype Q A c]
  exact hcycle d hd (hcard.symm ▸ hm) hp

/-- Math Workspace anchor: h-1afb53af9df921e3。真实置换循环反演平均与全部主子式充分条件。 -/
theorem all_principal_minors_from_diagonal_edges_and_cycle_real_parts
    (K Q : Matrix ι ι ℂ) (hK : K.IsHermitian) (hQ : Q.IsHermitian)
    (hdiag : ∀ i, K i i = Q i i)
    (hedge : ∀ i j, i≠j → ‖K i j‖ = ‖Q i j‖)
    (hcycle : ∀ c : Equiv.Perm ι, c.IsCycle → 3 ≤ c.support.card →
      (∀ i ∈ c.support, (coherenceSupportGraph K hK).Adj (c i) i) →
      (cycleMatrixProduct K c).re = (cycleMatrixProduct Q c).re) :
    ∀ A : Finset ι, principalMinor K A = principalMinor Q A := by
  have hnorm : ∀ i j, ‖K i j‖ = ‖Q i j‖ := by
    intro i j
    by_cases h : i=j
    · subst j
      rw [hdiag]
    · exact hedge i j h
  apply hermitian_principal_minors_eq_of_cycle_invariants K Q hK hQ hdiag hnorm
  intro c hc hm hp
  apply hcycle c hc hm
  intro i hi
  exact ⟨Equiv.Perm.mem_support.mp hi,hp i hi⟩

end MathLibrary.OpticalCoherence
