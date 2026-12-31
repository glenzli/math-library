import MathLibrary.OpticalCoherence.InterferometerSpanningForest

open SimpleGraph
open scoped ComplexConjugate Sym2

noncomputable section
namespace MathLibrary.OpticalCoherence

private def squarePathEdges : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}

private def squareRingEdges : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

/-- The observed four-station ring and its three-edge spanning path. -/
def opticalSquareRing : SimpleGraph (Fin 4) := fromEdgeSet (↑squareRingEdges)

def opticalSquarePath : SimpleGraph (Fin 4) := fromEdgeSet (↑squarePathEdges)

private theorem squarePath_edgeSet : opticalSquarePath.edgeSet = ↑squarePathEdges := by
  rw [opticalSquarePath, edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_diff, Finset.mem_coe, Sym2.mem_diagSet]
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  simp only [squarePathEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> decide

private theorem squareRing_edgeSet : opticalSquareRing.edgeSet = ↑squareRingEdges := by
  rw [opticalSquareRing, edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_diff, Finset.mem_coe, Sym2.mem_diagSet]
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  simp only [squareRingEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

/-- Math Workspace anchor: h-fedd60917158ac84.
Math Workspace anchor: h-3f689d0a7f5a144a.
The observed graph has exactly one chord outside the spanning path and contains no triangle. -/
theorem opticalSquareRing_structure :
    opticalSquarePath.IsTree ∧ opticalSquarePath ≤ opticalSquareRing ∧
      opticalSquareRing.edgeSet \ opticalSquarePath.edgeSet = {s(3, 0)} ∧
      (∀ a b c : Fin 4, ¬(opticalSquareRing.Adj a b ∧ opticalSquareRing.Adj b c ∧ opticalSquareRing.Adj c a)) := by
  have h₀₁ : opticalSquarePath.Adj 0 1 := by
    change s(0, 1) ∈ squarePathEdges ∧ (0 : Fin 4) ≠ 1
    decide
  have h₁₂ : opticalSquarePath.Adj 1 2 := by
    change s(1, 2) ∈ squarePathEdges ∧ (1 : Fin 4) ≠ 2
    decide
  have h₂₃ : opticalSquarePath.Adj 2 3 := by
    change s(2, 3) ∈ squarePathEdges ∧ (2 : Fin 4) ≠ 3
    decide
  let p₁ : opticalSquarePath.Walk 0 1 := .cons h₀₁ .nil
  let p₂ : opticalSquarePath.Walk 0 2 := p₁.concat h₁₂
  let p₃ : opticalSquarePath.Walk 0 3 := p₂.concat h₂₃
  have hRoot (a : Fin 4) : opticalSquarePath.Reachable 0 a := by
    fin_cases a
    · exact ⟨.nil⟩
    · exact ⟨p₁⟩
    · exact ⟨p₂⟩
    · exact ⟨p₃⟩
  have hConnected : opticalSquarePath.Connected := by
    rw [connected_iff_exists_forall_reachable]
    exact ⟨0, hRoot⟩
  refine ⟨isTree_iff_connected_and_card.mpr ⟨hConnected, ?_⟩, ?_, ?_, ?_⟩
  · rw [squarePath_edgeSet, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    decide
  · rw [← edgeSet_subset_edgeSet, squarePath_edgeSet, squareRing_edgeSet, Finset.coe_subset]
    decide
  · rw [squareRing_edgeSet, squarePath_edgeSet, ← Finset.coe_sdiff]
    have h : squareRingEdges \ squarePathEdges = {s(3, 0)} := by decide
    rw [h, Finset.coe_singleton]
  · intro a b c
    change ¬((s(a, b) ∈ squareRingEdges ∧ a ≠ b) ∧
      (s(b, c) ∈ squareRingEdges ∧ b ≠ c) ∧ (s(c, a) ∈ squareRingEdges ∧ c ≠ a))
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Math Workspace anchor: h-fedd60917158ac84.
Math Workspace anchor: h-3f689d0a7f5a144a.
Normalizing the three path edges leaves exactly the original unit closure on the fourth edge. -/
theorem opticalSquareRing_gauge (η : Fin 4 → Fin 4 → ℂ)
    (h₀₁ : ‖η 0 1‖ = 1) (h₁₂ : ‖η 1 2‖ = 1) (h₂₃ : ‖η 2 3‖ = 1) :
    ∃ d : Fin 4 → ℂ, (∀ i, ‖d i‖ = 1) ∧
      treeEdgeGauge d η 0 1 = 1 ∧ treeEdgeGauge d η 1 2 = 1 ∧
      treeEdgeGauge d η 2 3 = 1 ∧ treeEdgeGauge d η 3 0 = η 0 1 * η 1 2 * η 2 3 * η 3 0 := by
  let a := η 0 1
  let b := η 1 2
  let c := η 2 3
  let d : Fin 4 → ℂ := ![1, conj a, conj a * conj b, conj a * conj b * conj c]
  have ha : a * conj a = 1 :=
    (tree_gauge_unit_products (fun _ : Unit => a) (fun _ => h₀₁) ()).1
  have hb : b * conj b = 1 :=
    (tree_gauge_unit_products (fun _ : Unit => b) (fun _ => h₁₂) ()).1
  have hc : c * conj c = 1 :=
    (tree_gauge_unit_products (fun _ : Unit => c) (fun _ => h₂₃) ()).1
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · have hn₀ : ‖d (0 : Fin 4)‖ = 1 := norm_one
    have hn₁ : ‖d (1 : Fin 4)‖ = 1 := (Complex.norm_conj a).trans h₀₁
    have hn₂ : ‖d (2 : Fin 4)‖ = 1 := by
      change ‖conj a * conj b‖ = _
      simp only [norm_mul, Complex.norm_conj, a, b, h₀₁, h₁₂, mul_one]
    have hn₃ : ‖d (3 : Fin 4)‖ = 1 := by
      change ‖conj a * conj b * conj c‖ = _
      simp only [norm_mul, Complex.norm_conj, a, b, c, h₀₁, h₁₂, h₂₃, mul_one]
    intro i
    fin_cases i
    · exact hn₀
    · exact hn₁
    · exact hn₂
    · exact hn₃
  · change conj (1 : ℂ) * a * conj a = _
    rw [map_one, one_mul, ha]
  · change conj (conj a) * b * (conj a * conj b) = _
    rw [starRingEnd_self_apply]
    calc
      _ = (a * conj a) * (b * conj b) := by ring
      _ = _ := by rw [ha, hb, mul_one]
  · change conj (conj a * conj b) * c * (conj a * conj b * conj c) = _
    simp only [map_mul, starRingEnd_self_apply]
    calc
      _ = (a * conj a) * (b * conj b) * (c * conj c) := by ring
      _ = _ := by rw [ha, hb, hc, mul_one, mul_one]
  · change conj (conj a * conj b * conj c) * η 3 0 * 1 = _
    simp only [map_mul, starRingEnd_self_apply, mul_one, a, b, c]

/-- The product around an oriented optical triangle. -/
def opticalTriangleProduct {V : Type*} (A : V → V → ℂ) (i j k : V) : ℂ :=
  A i j * A j k * A k i

/-- Math Workspace anchor: h-30f2faf807c8adab.
Math Workspace anchor: h-53144f5c88a15885.
The product of three root triangle products includes the squared magnitudes
of the three cancelled radial edges when the edges are not normalized. -/
theorem opticalRootTriangles_product {V : Type*} (A : V → V → ℂ) (r i j k : V)
    (hi : A i r = conj (A r i)) (hj : A j r = conj (A r j)) (hk : A k r = conj (A r k)) :
    opticalTriangleProduct A r i j * opticalTriangleProduct A r j k * opticalTriangleProduct A r k i =
      ((‖A r i‖ ^ 2 * ‖A r j‖ ^ 2 * ‖A r k‖ ^ 2 : ℝ) : ℂ) * opticalTriangleProduct A i j k := by
  simp only [opticalTriangleProduct, hi, hj, hk]
  calc
    _ = (A r i * conj (A r i)) * (A r j * conj (A r j)) * (A r k * conj (A r k)) *
        (A i j * A j k * A k i) := by ring
    _ = _ := by simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

/-- Math Workspace anchor: h-30f2faf807c8adab.
Math Workspace anchor: h-53144f5c88a15885.
For unit phases the three root triangles determine both the complex product
and the angle modulo a turn of a triangle away from the root. -/
theorem opticalRootTriangles_unit_product_and_angle {V : Type*} (A : V → V → ℂ) (r i j k : V)
    (hU : ∀ u v, u ≠ v → ‖A u v‖ = 1) (hR : ∀ u v, u ≠ v → A v u = conj (A u v))
    (hi : r ≠ i) (hj : r ≠ j) (hk : r ≠ k) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    opticalTriangleProduct A r i j * opticalTriangleProduct A r j k * opticalTriangleProduct A r k i =
      opticalTriangleProduct A i j k ∧
    (Complex.arg (opticalTriangleProduct A i j k) : Real.Angle) =
      (Complex.arg (opticalTriangleProduct A r i j) : Real.Angle) +
      (Complex.arg (opticalTriangleProduct A r j k) : Real.Angle) +
      (Complex.arg (opticalTriangleProduct A r k i) : Real.Angle) := by
  have hp : opticalTriangleProduct A r i j * opticalTriangleProduct A r j k * opticalTriangleProduct A r k i =
      opticalTriangleProduct A i j k := by
    rw [opticalRootTriangles_product A r i j k (hR r i hi) (hR r j hj) (hR r k hk)]
    simp only [hU r i hi, hU r j hj, hU r k hk, one_pow, mul_one, Complex.ofReal_one, one_mul]
  have hn (u v : V) (h : u ≠ v) : A u v ≠ 0 := norm_ne_zero_iff.mp (by rw [hU u v h]; exact one_ne_zero)
  have h₁ := mul_ne_zero (mul_ne_zero (hn r i hi) (hn i j hij)) (hn j r hj.symm)
  have h₂ := mul_ne_zero (mul_ne_zero (hn r j hj) (hn j k hjk)) (hn k r hk.symm)
  have h₃ := mul_ne_zero (mul_ne_zero (hn r k hk) (hn k i hki)) (hn i r hi.symm)
  refine ⟨hp, ?_⟩
  rw [← hp]
  have ha := Complex.arg_mul_coe_angle
    (x := opticalTriangleProduct A r i j * opticalTriangleProduct A r j k)
    (y := opticalTriangleProduct A r k i) (mul_ne_zero h₁ h₂) h₃
  have hb := Complex.arg_mul_coe_angle (x := opticalTriangleProduct A r i j)
    (y := opticalTriangleProduct A r j k) h₁ h₂
  exact ha.trans (congrArg (· + (Complex.arg (opticalTriangleProduct A r k i) : Real.Angle)) hb)

private theorem opticalTriangleProduct_reverse {V : Type*} (A : V → V → ℂ) (r i j : V)
    (hR : ∀ u v, u ≠ v → A v u = conj (A u v)) (hi : r ≠ i) (hj : r ≠ j) (hij : i ≠ j) :
    opticalTriangleProduct A r j i = conj (opticalTriangleProduct A r i j) := by
  simp only [opticalTriangleProduct, hR r i hi, hR r j hj, hR i j hij, map_mul, starRingEnd_self_apply]
  ring

/-- Math Workspace anchor: h-30f2faf807c8adab.
Math Workspace anchor: h-53144f5c88a15885.
On the complete observation graph, one root-triangle product per unordered
pair of other stations determines the phases up to station factors. -/
theorem opticalRootTriangles_determine_gauge {V : Type*} [LinearOrder V]
    (η η' : V → V → ℂ) (r : V)
    (hη : ∀ u v, u ≠ v → ‖η u v‖ = 1) (hη' : ∀ u v, u ≠ v → ‖η' u v‖ = 1)
    (hrη : ∀ u v, u ≠ v → η v u = conj (η u v)) (hrη' : ∀ u v, u ≠ v → η' v u = conj (η' u v))
    (hT : ∀ i j, i < j → r ≠ i → r ≠ j → opticalTriangleProduct η r i j = opticalTriangleProduct η' r i j) :
    opticalGraphPhaseGauge (⊤ : SimpleGraph V) η η' := by
  classical
  let d (i : V) := if i = r then 1 else η' r i * conj (η r i)
  have hd (i : V) : ‖d i‖ = 1 := by
    by_cases hi : i = r
    · simp [d, hi]
    · simp only [d, if_neg hi, norm_mul, Complex.norm_conj, hη r i (Ne.symm hi), hη' r i (Ne.symm hi), mul_one]
  have hAgree (i j : V) (hi : r ≠ i) (hj : r ≠ j) (hij : i ≠ j) :
      opticalTriangleProduct η r i j = opticalTriangleProduct η' r i j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hT i j h hi hj
    · rw [opticalTriangleProduct_reverse η r j i hrη hj hi h.ne,
        opticalTriangleProduct_reverse η' r j i hrη' hj hi h.ne, hT j i h hj hi]
  have hu (i : V) (hi : r ≠ i) : η r i * conj (η r i) = 1 :=
    (tree_gauge_unit_products (fun _ : Unit => η r i) (fun _ => hη r i hi) ()).1
  have hu' (i : V) (hi : r ≠ i) : conj (η' r i) * η' r i = 1 :=
    (tree_gauge_unit_products (fun _ : Unit => η' r i) (fun _ => hη' r i hi) ()).2
  have hRoot (i : V) (hi : r ≠ i) : treeEdgeGauge d η r i = η' r i := by
    simp only [treeEdgeGauge, d, if_pos rfl, if_neg hi.symm, map_one, one_mul]
    calc
      _ = η' r i * (η r i * conj (η r i)) := by ring
      _ = _ := by rw [hu i hi, mul_one]
  refine ⟨d, hd, ?_⟩
  intro i j h
  have hij := (⊤ : SimpleGraph V).ne_of_adj h
  by_cases hi : r = i
  · subst i
    exact (hRoot j hij).symm
  by_cases hj : r = j
  · subst j
    rw [hrη' r i hi, ← hRoot i hi, treeEdgeGauge, treeEdgeGauge, hrη r i hi,
      map_mul, map_mul, starRingEnd_self_apply]
    ring
  have hCmp := hAgree i j hi hj hij
  simp only [opticalTriangleProduct, hrη r j hj, hrη' r j hj] at hCmp
  calc
    η' i j = conj (η' r i) * (η' r i * η' i j * conj (η' r j)) * η' r j := by
      calc
        _ = (conj (η' r i) * η' r i) * η' i j * (conj (η' r j) * η' r j) := by
          rw [hu' i hi, hu' j hj, one_mul, mul_one]
        _ = _ := by ring
    _ = conj (η' r i) * (η r i * η i j * conj (η r j)) * η' r j := by rw [hCmp]
    _ = treeEdgeGauge d η i j := by
      simp only [treeEdgeGauge, d, if_neg (Ne.symm hi), if_neg (Ne.symm hj), map_mul, starRingEnd_self_apply]
      ring

/-- Math Workspace anchor: h-30f2faf807c8adab.
Math Workspace anchor: h-53144f5c88a15885.
The collection of root checks is indexed by the two-element subsets of all other stations. -/
theorem opticalRootTriangles_count {n : ℕ} (r : Fin n) :
    ((Finset.univ.erase r).powersetCard 2).card = (n - 1).choose 2 ∧
      ((Finset.univ.erase r).powersetCard 2).card = (n - 1) * (n - 2) / 2 := by
  have hCount : ((Finset.univ.erase r).powersetCard 2).card = (n - 1).choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
  exact ⟨hCount, hCount.trans (by rw [Nat.choose_two_right, Nat.sub_sub])⟩

end MathLibrary.OpticalCoherence
