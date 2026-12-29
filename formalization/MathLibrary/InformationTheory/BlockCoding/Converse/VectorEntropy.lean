import MathLibrary.InformationTheory.BlockCoding.Converse.Model
import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.UniversalBound.Bounds
import MathLibrary.InformationTheory.ObservedKernel
import MathLibrary.InformationTheory.MaximumEntropy

/-!
# Coordinate entropy estimates for the finite-block converse
-/

open scoped BigOperators ENNReal

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β θ : Type*} [Fintype α] [Fintype β] [Fintype θ] {n : ℕ}

/-- Every coordinate of the independent block has exactly its stated source law. -/
theorem iidLaw_map_eval (p : PMF α) (i : Fin n) : (iidLaw p n).map (fun w => w i) = p := by
  classical
  apply PMF.ext
  intro a
  rw [PMF.map_apply, tsum_fintype]
  let m (j : Fin n) (b : α) : ℝ≥0∞ := if j = i then (if a = b then p b else 0) else p b
  have hp : ∑ b, p b = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  have hterm (w : Fin n → α) : (if a = w i then iidLaw p n w else 0) = ∏ j, m j (w j) := by
    calc
      _ = ∏ j, p (w j) * (if j = i then (if a = w j then 1 else 0) else 1) := by
        rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', iidLaw_mass]
        by_cases h : a = w i <;> simp [h]
      _ = _ := by
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases h : j = i
        · subst j
          by_cases ha : a = w i <;> simp [m, ha]
        · simp [m, h]
  have hsum (j : Fin n) : (∑ b, m j b) = if j = i then p a else 1 := by
    by_cases h : j = i <;> simp [m, h, hp]
  simp_rw [hterm]
  rw [← Fintype.prod_sum m]
  simp_rw [hsum]
  rw [Fintype.prod_ite_eq']

/-- Finite joint entropy is at most the sum of the coordinate entropies. -/
theorem vector_entropy_le_coordinates (P : PMF (Fin n → α)) :
    entropy P ≤ ∑ i, entropy (P.map (fun w => w i)) := by
  induction n with
  | zero =>
    have h := (entropy_support_upper_bounds P).1.trans (entropy_support_upper_bounds P).2
    simpa [Fintype.card_fun] using h
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n + 1) => α)).symm
    let Q := P.map e
    have hf : Q.map Prod.fst = P.map (fun w => w 0) := by
      change (P.map e).map Prod.fst = _
      rw [PMF.map_comp]
      rfl
    have hs : Q.map Prod.snd = P.map (fun w j => w j.succ) := by
      change (P.map e).map Prod.snd = _
      rw [PMF.map_comp]
      rfl
    have hQ := mutualInformation_nonneg Q
    rw [mutualInformation_entropy_identity, show entropy Q = entropy P from entropy_map_equiv e P,
      hf, hs] at hQ
    have htail := ih (Q.map Prod.snd)
    rw [hs] at htail
    simp only [PMF.map_comp, Function.comp_def] at htail
    rw [Fin.sum_univ_succ]
    linarith

private theorem conditional_projection_formula (J : PMF (θ × α)) (f : α → β) :
    conditionalEntropy (J.map fun a => (a.1, f a.2)) =
      ∑ y, if hy : J.map Prod.fst y ≠ 0 then
        (J.map Prod.fst y).toReal * entropy ((conditionalRow J y hy).map f) else 0 := by
  let K := J.map fun a => (a.1, f a.2)
  have hf : K.map Prod.fst = J.map Prod.fst := PMF.map_comp _ _ _
  unfold conditionalEntropy
  refine Finset.sum_congr rfl fun y _ => ?_
  change (if hy : K.map Prod.fst y ≠ 0 then
    (K.map Prod.fst y).toReal * entropy (conditionalRow K y hy) else 0) = _
  by_cases hy : J.map Prod.fst y ≠ 0
  · have hk : K.map Prod.fst y ≠ 0 := by rwa [hf]
    rw [dif_pos hk, dif_pos hy, conditionalRow_map_second J f y hy, hf]
  · have hk : ¬K.map Prod.fst y ≠ 0 := by rwa [hf]
    rw [dif_neg hk, dif_neg hy]

/-- Vector conditional entropy is at most the sum of the coordinate entropies
conditioned on the same observation. -/
theorem conditional_vector_entropy_le_coordinates (J : PMF (θ × (Fin n → α))) :
    conditionalEntropy J ≤ ∑ i, conditionalEntropy (J.map fun z => (z.1, z.2 i)) := by
  have hproj (i : Fin n) := conditional_projection_formula J (fun w : Fin n → α => w i)
  simp_rw [hproj]
  rw [Finset.sum_comm]
  unfold conditionalEntropy
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : J.map Prod.fst y ≠ 0
  · simp only [dif_pos hy, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (vector_entropy_le_coordinates (conditionalRow J y hy))
      ENNReal.toReal_nonneg
  · simp only [dif_neg hy, Finset.sum_const_zero, le_refl]

/-- Coarsening an observed value can only increase conditional entropy. -/
theorem conditionalEntropy_le_coarsening (J : PMF (θ × α)) (f : θ → β) :
    conditionalEntropy J ≤ conditionalEntropy (J.map fun z => (f z.1, z.2)) := by
  let K := J.map fun z => (f z.1, z.2)
  let P := appendObservedKernel J (fun y => PMF.pure (f y))
  have hM : FiniteMarkov P := appendObservedKernel_markov _ _
  have hf : P.map (fun a => (a.2.1, a.1)) = J.map Prod.swap := by
    calc
      _ = (P.map fun a => (a.1, a.2.1)).map Prod.swap :=
        (PMF.map_comp (fun a => (a.1, a.2.1)) P Prod.swap).symm
      _ = _ := by rw [show (P.map fun a => (a.1, a.2.1)) = J from appendObservedKernel_pair _ _]
  have hg : P.map (fun a => (a.2.1, a.2.2)) = K.map Prod.swap := by
    simp only [P, appendObservedKernel, PMF.map_bind, PMF.pure_map, K, PMF.map_comp]
    rfl
  have h := (finite_markov_data_processing P hM).1
  rw [hf, hg, mutualInformation_swap, mutualInformation_swap,
    (mutualInformation_conditional_entropy K).2, (mutualInformation_conditional_entropy J).2] at h
  have hs : K.map Prod.snd = J.map Prod.snd := PMF.map_comp _ _ _
  rw [hs] at h
  linarith

theorem conditional_block_entropy_le_coordinate_pairs (J : PMF ((Fin n → α) × (Fin n → β))) :
    conditionalEntropy (J.map Prod.swap) ≤
      ∑ i, conditionalEntropy ((coordinateJoint J i).map Prod.swap) := by
  refine (conditional_vector_entropy_le_coordinates (J.map Prod.swap)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := conditionalEntropy_le_coarsening ((J.map Prod.swap).map fun z => (z.1, z.2 i)) (fun w => w i)
  simpa only [PMF.map_comp, Function.comp_def, coordinateJoint, Prod.swap_prod_mk] using hi

omit [Fintype β] in
theorem coordinateJoint_input_iid (p : PMF α) (J : PMF ((Fin n → α) × (Fin n → β)))
    (hJ : J.map Prod.fst = iidLaw p n) (i : Fin n) :
    (coordinateJoint J i).map Prod.fst = p := by
  unfold coordinateJoint
  rw [PMF.map_comp]
  change J.map ((fun w : Fin n → α => w i) ∘ Prod.fst) = p
  rw [← PMF.map_comp, hJ, iidLaw_map_eval]

/-- Independence is required only for the input marginal. Reproductions may
depend on all input coordinates and on one another. -/
theorem iid_joint_information_ge_coordinates (p : PMF α) (J : PMF ((Fin n → α) × (Fin n → β)))
    (hJ : J.map Prod.fst = iidLaw p n) :
    (∑ i, mutualInformation (coordinateJoint J i)) ≤ mutualInformation J := by
  have hcond := conditional_block_entropy_le_coordinate_pairs J
  calc
    _ = ∑ i, (entropy p - conditionalEntropy ((coordinateJoint J i).map Prod.swap)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(mutualInformation_conditional_entropy _).1, coordinateJoint_input_iid p J hJ]
    _ = (n : ℝ) * entropy p - ∑ i, conditionalEntropy ((coordinateJoint J i).map Prod.swap) := by
      rw [Finset.sum_sub_distrib]
      simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) * entropy p - conditionalEntropy (J.map Prod.swap) := sub_le_sub_left hcond _
    _ = _ := by
      rw [(mutualInformation_conditional_entropy J).1, hJ, iid_entropy_eq_mul]

end

end MathLibrary.InformationTheory.BlockCoding
