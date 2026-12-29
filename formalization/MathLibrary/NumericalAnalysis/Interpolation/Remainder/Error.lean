import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-! # The Lagrange interpolation remainder on the interval of the nodes and target -/

open Finset Polynomial Set

namespace MathLibrary.NumericalAnalysis.Interpolation

noncomputable section

/-- Math Workspace anchor: h-39e509b4a27009b0
The successive derivatives on the interior, each with a continuous endpoint extension.
Only the orders up to `m` are constrained. -/
structure ClosedIntervalDerivatives (f : ℝ → ℝ) (d : ℕ → ℝ → ℝ) (m : ℕ) (a b : ℝ) : Prop where
  value : d 0 = f
  continuous : ∀ k ≤ m, ContinuousOn (d k) (Icc a b)
  next : ∀ k < m, ∀ t ∈ Ioo a b, HasDerivAt (d k) (d (k + 1) t) t

/-- The nodes and the evaluation point, including each real number only once. -/
def nodes_with_target {ι : Type*} [Fintype ι] (nodes : ι → ℝ) (x : ℝ) : Finset ℝ :=
  insert x (Finset.univ.image nodes)

def interpolation_hull_lower {ι : Type*} [Fintype ι] (nodes : ι → ℝ) (x : ℝ) : ℝ :=
  (nodes_with_target nodes x).min' (insert_nonempty _ _)

def interpolation_hull_upper {ι : Type*} [Fintype ι] (nodes : ι → ℝ) (x : ℝ) : ℝ :=
  (nodes_with_target nodes x).max' (insert_nonempty _ _)

private theorem nodes_with_target_subset {ι : Type*} [Fintype ι] {nodes : ι → ℝ} {a b x : ℝ}
    (nodes_inside : ∀ i, nodes i ∈ Icc a b) (inside : x ∈ Icc a b) :
    ∀ y ∈ nodes_with_target nodes x, y ∈ Icc a b := by
  intro y member
  rcases mem_insert.mp member with rfl | at_node
  · exact inside
  · obtain ⟨i, _, rfl⟩ := mem_image.mp at_node
    exact nodes_inside i

/-- The closed interval spanned by the nodes and the evaluation point lies in the input interval. -/
theorem interpolation_hull_subset {ι : Type*} [Fintype ι] {nodes : ι → ℝ} {a b x : ℝ}
    (nodes_inside : ∀ i, nodes i ∈ Icc a b) (inside : x ∈ Icc a b) :
    Icc (interpolation_hull_lower nodes x) (interpolation_hull_upper nodes x) ⊆ Icc a b :=
  Icc_subset_Icc
    (nodes_with_target_subset nodes_inside inside _ (min'_mem _ _)).1
    (nodes_with_target_subset nodes_inside inside _ (max'_mem _ _)).2

/-- Repeated Rolle: from `m+1` ordered zeros there is a zero of derivative order `m`.
For a positive order this zero is strictly between the original extremal zeros. -/
private theorem repeated_rolle {m : ℕ} {g : ℕ → ℝ → ℝ} {a b : ℝ}
    (continuous : ∀ k ≤ m, ContinuousOn (g k) (Icc a b))
    (derivative : ∀ k < m, ∀ t ∈ Ioo a b, HasDerivAt (g k) (g (k + 1) t) t)
    (z : Fin (m + 1) → ℝ) (ordered : StrictMono z) (contained : ∀ i, z i ∈ Icc a b)
    (vanishes : ∀ i, g 0 (z i) = 0) :
    ∃ ξ ∈ Icc (z 0) (z (Fin.last m)), g m ξ = 0 ∧
      (0 < m → ξ ∈ Ioo (z 0) (z (Fin.last m))) := by
  induction m generalizing g with
  | zero =>
    refine ⟨z 0, ⟨le_rfl, le_rfl⟩, vanishes 0, ?_⟩
    omega
  | succ m ih =>
    have adjacent (i : Fin (m + 1)) :
        ∃ t ∈ Ioo (z i.castSucc) (z i.succ), g 1 t = 0 := by
      have left := (contained i.castSucc).1
      have right := (contained i.succ).2
      apply exists_hasDerivAt_eq_zero (ordered i.castSucc_lt_succ)
        ((continuous 0 (by omega)).mono (Icc_subset_Icc left right))
        ((vanishes i.castSucc).trans (vanishes i.succ).symm)
      intro t ht
      exact derivative 0 (by omega) t ⟨left.trans_lt ht.1, ht.2.trans_le right⟩
    choose r separated roots using adjacent
    have r_ordered : StrictMono r := by
      intro i j hij
      have adjacent_order : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact Nat.succ_le_of_lt hij
      exact ((separated i).2.trans_le (ordered.monotone adjacent_order)).trans (separated j).1
    have r_inside_hull (i : Fin (m + 1)) : r i ∈ Ioo (z 0) (z (Fin.last (m + 1))) :=
      ⟨(ordered.monotone (Fin.zero_le _)).trans_lt (separated i).1,
        (separated i).2.trans_le (ordered.monotone (Fin.le_last _))⟩
    have r_inside : ∀ i, r i ∈ Icc a b := fun i =>
      ⟨(contained 0).1.trans (r_inside_hull i).1.le,
        (r_inside_hull i).2.le.trans (contained (Fin.last (m + 1))).2⟩
    obtain ⟨ξ, bounds, vanish, _⟩ := ih (g := fun k => g (k + 1))
      (fun k hk => continuous (k + 1) (by omega))
      (fun k hk t ht => derivative (k + 1) (by omega) t ht) r r_ordered r_inside roots
    have interior : ξ ∈ Ioo (z 0) (z (Fin.last (m + 1))) :=
      ⟨(r_inside_hull 0).1.trans_le bounds.1,
        bounds.2.trans_lt (r_inside_hull (Fin.last m)).2⟩
    exact ⟨ξ, Ioo_subset_Icc_self interior, vanish, fun _ => interior⟩

/-- Math Workspace anchor: h-39e509b4a27009b0
The actual signed error vanishes at all nodes of any interpolating polynomial. -/
theorem lagrange_error_at_node {ι : Type*} {f : ℝ → ℝ} {p : ℝ[X]} {nodes : ι → ℝ}
    (samples : ∀ i, p.eval (nodes i) = f (nodes i)) (i : ι) :
    f (nodes i) - p.eval (nodes i) = 0 := sub_eq_zero.mpr (samples i).symm

/-- Math Workspace anchor: h-39e509b4a27009b0
The signed Lagrange remainder for arbitrary degree, with a witness strictly inside the
interval spanned by the nodes and the non-node evaluation point. -/
theorem lagrange_remainder {n : ℕ} {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b x : ℝ}
    {nodes : Fin (n + 1) → ℝ} {p : ℝ[X]}
    (distinct : Function.Injective nodes) (nodes_inside : ∀ i, nodes i ∈ Icc a b)
    (smooth : ClosedIntervalDerivatives f d (n + 1) a b) (degree : p.natDegree ≤ n)
    (samples : ∀ i, p.eval (nodes i) = f (nodes i)) (inside : x ∈ Icc a b)
    (off_nodes : ∀ i, x ≠ nodes i) :
    ∃ ξ ∈ Ioo (interpolation_hull_lower nodes x) (interpolation_hull_upper nodes x),
      f x - p.eval x = d (n + 1) ξ / ((n + 1).factorial : ℝ) * ∏ i, (x - nodes i) := by
  let omega_poly := Lagrange.nodal univ nodes
  let K := (f x - p.eval x) / omega_poly.eval x
  let g := fun k t => d k t - (derivative^[k] p).eval t - K * (derivative^[k] omega_poly).eval t
  have product_ne : omega_poly.eval x ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (fun i _ => off_nodes i)
  have K_eq : K * omega_poly.eval x = f x - p.eval x := div_mul_cancel₀ _ product_ne
  have card_nodes : (Finset.univ.image nodes).card = n + 1 := by
    rw [Finset.card_image_of_injective _ distinct, card_univ, Fintype.card_fin]
  have no_target : x ∉ Finset.univ.image nodes := by
    intro at_node
    obtain ⟨i, _, eq⟩ := mem_image.mp at_node
    exact off_nodes i eq.symm
  let support := nodes_with_target nodes x
  have card_support : support.card = (n + 1) + 1 := by
    change (insert x (Finset.univ.image nodes)).card = _
    rw [card_insert_of_notMem no_target, card_nodes]
  let ordered_points := support.orderEmbOfFin card_support
  have g_zeros (t : ℝ) (ht : t ∈ support) : g 0 t = 0 := by
    simp only [g, Function.iterate_zero_apply, smooth.value]
    rcases mem_insert.mp ht with rfl | ht
    · rw [K_eq, sub_self]
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      rw [samples i, show omega_poly.eval (nodes i) = 0 from Lagrange.eval_nodal_at_node hi]
      simp
  have g_continuous (k : ℕ) (hk : k ≤ n + 1) : ContinuousOn (g k) (Icc a b) :=
    ((smooth.continuous k hk).sub (derivative^[k] p).continuousOn).sub
      (continuousOn_const.mul (derivative^[k] omega_poly).continuousOn)
  have g_derivative (k : ℕ) (hk : k < n + 1) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (g k) (g (k + 1) t) t := by
    simpa only [g, Function.iterate_succ_apply'] using
      ((smooth.next k hk t ht).sub ((derivative^[k] p).hasDerivAt t)).sub
        (((derivative^[k] omega_poly).hasDerivAt t).const_mul K)
  have points_member (i : Fin (n + 1 + 1)) : ordered_points i ∈ support :=
    orderEmbOfFin_mem support card_support i
  obtain ⟨ξ, _, high_zero, high_interior⟩ := repeated_rolle g_continuous g_derivative ordered_points
    ordered_points.strictMono (fun i => nodes_with_target_subset nodes_inside inside _ (points_member i))
    (fun i => g_zeros _ (points_member i))
  have first : ordered_points 0 = interpolation_hull_lower nodes x :=
    orderEmbOfFin_zero card_support (by omega)
  have last : ordered_points (Fin.last (n + 1)) = interpolation_hull_upper nodes x :=
    orderEmbOfFin_last card_support (by omega)
  have witness := high_interior (by omega)
  rw [first, last] at witness
  have p_derivative : derivative^[n + 1] p = 0 :=
    iterate_derivative_eq_zero (by omega)
  have nodal_product : omega_poly = ∏ t ∈ Finset.univ.image nodes, (X - C t) := by
    rw [Finset.prod_image distinct.injOn]
    rfl
  have omega_derivative : (derivative^[n + 1] omega_poly).eval ξ = ((n + 1).factorial : ℝ) := by
    rw [nodal_product, iterate_derivative_prod_X_sub_C (by rw [card_nodes]), card_nodes]
    simp
  have equation : d (n + 1) ξ - K * ((n + 1).factorial : ℝ) = 0 := by
    simpa only [g, p_derivative, eval_zero, sub_zero, omega_derivative] using high_zero
  have fac_ne : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have K_value : K = d (n + 1) ξ / ((n + 1).factorial : ℝ) :=
    (eq_div_iff fac_ne).2 (sub_eq_zero.mp equation).symm
  refine ⟨ξ, witness, ?_⟩
  rw [← K_eq, K_value, show omega_poly.eval x = ∏ i, (x - nodes i) from Lagrange.eval_nodal]

/-- Math Workspace anchor: h-acc6f633164dd972
For a fixed target, the derivative bound is needed only on the hull of the target
and the interpolation nodes. -/
theorem lagrange_error_bound_on_hull {n : ℕ} {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b x M : ℝ}
    {nodes : Fin (n + 1) → ℝ} {p : ℝ[X]}
    (distinct : Function.Injective nodes) (nodes_inside : ∀ i, nodes i ∈ Icc a b)
    (smooth : ClosedIntervalDerivatives f d (n + 1) a b) (degree : p.natDegree ≤ n)
    (samples : ∀ i, p.eval (nodes i) = f (nodes i)) (inside : x ∈ Icc a b)
    (bound : ∀ t ∈ Icc (interpolation_hull_lower nodes x) (interpolation_hull_upper nodes x),
      |d (n + 1) t| ≤ M) :
    |f x - p.eval x| ≤ M / ((n + 1).factorial : ℝ) * ∏ i, |x - nodes i| := by
  by_cases at_node : ∃ i, x = nodes i
  · obtain ⟨i, rfl⟩ := at_node
    have zero_product : (∏ j, |nodes i - nodes j|) = 0 := by
      exact prod_eq_zero (mem_univ i) (by simp)
    rw [lagrange_error_at_node samples i, abs_zero, zero_product, mul_zero]
  · have off_nodes (i : Fin (n + 1)) : x ≠ nodes i := fun eq => at_node ⟨i, eq⟩
    obtain ⟨ξ, hξ, error⟩ := lagrange_remainder distinct nodes_inside smooth degree samples inside off_nodes
    have fac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + 1)
    rw [error, abs_mul, abs_div, abs_of_pos fac_pos, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (bound ξ (Ioo_subset_Icc_self hξ)) fac_pos.le)
      (prod_nonneg fun _ _ => abs_nonneg _)

/-- Math Workspace anchor: h-acc6f633164dd972
A uniform bound on the textbook interval controls the absolute interpolation error. -/
theorem lagrange_error_bound {n : ℕ} {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b x M : ℝ}
    {nodes : Fin (n + 1) → ℝ} {p : ℝ[X]}
    (distinct : Function.Injective nodes) (nodes_inside : ∀ i, nodes i ∈ Icc a b)
    (smooth : ClosedIntervalDerivatives f d (n + 1) a b) (degree : p.natDegree ≤ n)
    (samples : ∀ i, p.eval (nodes i) = f (nodes i)) (inside : x ∈ Icc a b)
    (bound : ∀ t ∈ Icc a b, |d (n + 1) t| ≤ M) :
    |f x - p.eval x| ≤ M / ((n + 1).factorial : ℝ) * ∏ i, |x - nodes i| :=
  lagrange_error_bound_on_hull distinct nodes_inside smooth degree samples inside
    fun t ht => bound t (interpolation_hull_subset nodes_inside inside ht)

/-- Math Workspace anchor: h-acc6f633164dd972
The absolute derivative bound may be chosen as an attained maximum. -/
theorem lagrange_derivative_maximum {m : ℕ} {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b : ℝ}
    (ordered : a ≤ b) (smooth : ClosedIntervalDerivatives f d m a b) :
    ∃ y ∈ Icc a b, ∀ t ∈ Icc a b, |d m t| ≤ |d m y| := by
  obtain ⟨y, hy, maximal⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ordered)
    (smooth.continuous m le_rfl).abs
  exact ⟨y, hy, isMaxOn_iff.mp maximal⟩

end

end MathLibrary.NumericalAnalysis.Interpolation
