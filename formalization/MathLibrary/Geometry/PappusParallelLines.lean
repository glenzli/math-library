import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

namespace MathLibrary.Geometry

open Module Submodule

noncomputable section

variable {F : Type*} [Field F]

/-- The line from `[a:0:1]` to `[b:1:1]`, as a homogeneous linear equation. -/
def pappusCrossLine (a b : F) : (Fin 3 → F) →ₗ[F] F where
  toFun u := u 0 - a * u 2 - (b - a) * u 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem pappus_cross_line_span (a b : F) :
    LinearMap.ker (pappusCrossLine a b) =
      Submodule.span F ({![a, 0, 1], ![b, 1, 1]} : Set (Fin 3 → F)) := by
  ext u
  rw [LinearMap.mem_ker, Submodule.mem_span_pair]
  change u 0 - a * u 2 - (b - a) * u 1 = 0 ↔ _
  constructor
  · intro h
    refine ⟨u 2 - u 1, u 1, ?_⟩
    funext i
    fin_cases i <;> simp [smul_eq_mul]
    · linear_combination -h
  · rintro ⟨c, d, rfl⟩
    simp [smul_eq_mul]
    ring

private def pappusPointData (a b : Fin 3 → F) (i : Fin 3) : Fin 3 → F :=
  ![a i * b i, a i, a i + b i]

/-- The coordinate representative of the cross intersection for indices `i,j`. -/
def pappusCrossPoint (a b : Fin 3 → F) (i j : Fin 3) : Fin 3 → F :=
  pappusPointData a b j - pappusPointData a b i

theorem pappus_cross_point_coordinates (a b : Fin 3 → F) (i j : Fin 3) :
    pappusCrossPoint a b i j =
      ![a j * b j - a i * b i, a j - a i, (a j - a i) + (b j - b i)] := by
  funext k
  fin_cases k <;> simp [pappusCrossPoint, pappusPointData]
  ring

theorem pappus_cross_point_nonzero (a b : Fin 3 → F) {i j : Fin 3} (h : a i ≠ a j) :
    pappusCrossPoint a b i j ≠ 0 := by
  intro hz
  have hy := congrFun hz 1
  exact h (sub_eq_zero.mp (by simpa [pappusCrossPoint, pappusPointData] using hy)).symm

theorem pappus_cross_point_on_lines (a b : Fin 3 → F) (i j : Fin 3) :
    pappusCrossLine (a i) (b j) (pappusCrossPoint a b i j) = 0 ∧
      pappusCrossLine (a j) (b i) (pappusCrossPoint a b i j) = 0 := by
  rw [pappus_cross_point_coordinates]
  constructor <;> simp [pappusCrossLine] <;> ring

/-- The common space of the two cross lines is the span of the specified representative. -/
theorem pappus_cross_intersection (a b : Fin 3 → F) {i j : Fin 3} (h : a i ≠ a j) :
    LinearMap.ker (pappusCrossLine (a i) (b j)) ⊓ LinearMap.ker (pappusCrossLine (a j) (b i)) =
      Submodule.span F ({pappusCrossPoint a b i j} : Set (Fin 3 → F)) := by
  ext u
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h₁ : u 0 - a i * u 2 - (b j - a i) * u 1 = 0 := hu.1
    have h₂ : u 0 - a j * u 2 - (b i - a j) * u 1 = 0 := hu.2
    have hdelta : a j - a i ≠ 0 := sub_ne_zero.mpr h.symm
    refine ⟨u 1 / (a j - a i), ?_⟩
    rw [pappus_cross_point_coordinates]
    funext k
    fin_cases k <;> simp [smul_eq_mul] <;> field_simp [hdelta]
    · linear_combination a i * h₂ - a j * h₁
    · linear_combination h₂ - h₁
  · rintro ⟨c, rfl⟩
    obtain ⟨h₁, h₂⟩ := pappus_cross_point_on_lines a b i j
    simp [map_smul, h₁, h₂]

/-- Algebraic collinearity in the chart with the base lines at heights zero and one. -/
theorem pappus_cross_add (a b : Fin 3 → F) (i j k : Fin 3) :
    pappusCrossPoint a b i k = pappusCrossPoint a b i j + pappusCrossPoint a b j k := by
  unfold pappusCrossPoint
  abel

private theorem pappus_cross_points_not_proportional (a b : Fin 3 → F) {i j k : Fin 3}
    (ha : a i ≠ a k) (hb : b j ≠ b k) :
    pappusCrossPoint a b i k ∉ Submodule.span F ({pappusCrossPoint a b i j} : Set (Fin 3 → F)) := by
  intro hm
  let p := pappusCrossPoint a b i k
  have hm : p ∈ Submodule.span F ({pappusCrossPoint a b i j} : Set (Fin 3 → F)) := hm
  obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp hm
  have h₁ : pappusCrossLine (a i) (b j) p = 0 := by
    rw [← he, map_smul, (pappus_cross_point_on_lines a b i j).1, smul_zero]
  have h₂ := (pappus_cross_point_on_lines a b i k).1
  change p 0 - a i * p 2 - (b j - a i) * p 1 = 0 at h₁
  change p 0 - a i * p 2 - (b k - a i) * p 1 = 0 at h₂
  have h : (b j - b k) * p 1 = 0 := by linear_combination h₂ - h₁
  have hy : p 1 ≠ 0 := by simpa [p, pappusCrossPoint, pappusPointData] using sub_ne_zero.mpr ha.symm
  exact (mul_ne_zero (sub_ne_zero.mpr hb) hy) h

private theorem pappus_pair_rank (x y : Fin 3 → F) (hx : x ≠ 0)
    (hy : y ∉ Submodule.span F ({x} : Set (Fin 3 → F))) :
    finrank F (Submodule.span F ({x, y} : Set (Fin 3 → F))) = 2 := by
  classical
  let s : Finset (Fin 3 → F) := {x, y}
  have hne : x ≠ y := by intro h; exact hy (Submodule.subset_span (by simp [← h]))
  have hs : (↑s : Set (Fin 3 → F)) = {x, y} := by simp only [s, Finset.coe_insert, Finset.coe_singleton]
  have independent : LinearIndepOn F id (↑s : Set (Fin 3 → F)) := by
    rw [hs]
    exact linearIndepOn_id_pair hx fun c hc => hy (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  have rank := finrank_span_finset_eq_card independent
  rw [hs] at rank
  simpa [s, hne] using rank

/-- The parallel-base Pappus diagram has a unique two-dimensional cross-point span. -/
theorem pappus_parallel_collinearity (a b : Fin 3 → F) (ha : Function.Injective a)
    (hb : Function.Injective b) :
    ∃! line : Submodule F (Fin 3 → F), finrank F line = 2 ∧
      pappusCrossPoint a b 0 1 ∈ line ∧ pappusCrossPoint a b 1 2 ∈ line ∧
      pappusCrossPoint a b 0 2 ∈ line := by
  classical
  let x := pappusCrossPoint a b 0 1
  let y := pappusCrossPoint a b 0 2
  let line : Submodule F (Fin 3 → F) := Submodule.span F ({x, y} : Set (Fin 3 → F))
  have hx : x ≠ 0 := pappus_cross_point_nonzero a b (ha.ne (by decide))
  have hy : y ∉ Submodule.span F ({x} : Set (Fin 3 → F)) :=
    pappus_cross_points_not_proportional a b (ha.ne (by decide)) (hb.ne (by decide))
  have hrank : finrank F line = 2 := pappus_pair_rank x y hx hy
  have hxLine : x ∈ line := Submodule.subset_span (by simp)
  have hyLine : y ∈ line := Submodule.subset_span (by simp)
  have hz : pappusCrossPoint a b 1 2 = y - x := by
    change pappusCrossPoint a b 1 2 = pappusCrossPoint a b 0 2 - pappusCrossPoint a b 0 1
    rw [pappus_cross_add a b 0 1 2]
    abel
  refine ⟨line, ⟨hrank, hxLine, hz ▸ line.sub_mem hyLine hxLine, hyLine⟩, ?_⟩
  rintro other ⟨hother, hxo, _, hyo⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hxo, Set.singleton_subset_iff.mpr hyo⟩)
  · rw [hother, hrank]

private def rationalPappusLower : Fin 3 → ℚ := ![0, 1, 3]

private def rationalPappusUpper : Fin 3 → ℚ := ![2, -1, 4]

/-- The three homogeneous intersections in Exercise 18.3. -/
theorem pappus_rational_example_points :
    pappusCrossPoint rationalPappusLower rationalPappusUpper 0 1 = ![-1, 1, -2] ∧
    pappusCrossPoint rationalPappusLower rationalPappusUpper 0 2 = ![12, 3, 5] ∧
    pappusCrossPoint rationalPappusLower rationalPappusUpper 1 2 = ![13, 2, 7] := by
  constructor
  · rw [pappus_cross_point_coordinates]
    norm_num [rationalPappusLower, rationalPappusUpper]
  constructor <;> rw [pappus_cross_point_coordinates] <;>
    norm_num [rationalPappusLower, rationalPappusUpper, Matrix.cons_val_two]

/-- The rational example's line equation and one direct substitution into the original cross lines. -/
theorem pappus_rational_example_axis :
    (∀ i j : Fin 3,
      let p := pappusCrossPoint rationalPappusLower rationalPappusUpper i j
      11 * p 0 - 19 * p 1 - 15 * p 2 = 0) ∧
      pappusCrossLine (0 : ℚ) (-1) ![-1, 1, -2] = 0 ∧
      pappusCrossLine (1 : ℚ) 2 ![-1, 1, -2] = 0 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pappus_cross_point_coordinates, rationalPappusLower, rationalPappusUpper, Matrix.cons_val_two]
  · norm_num [pappusCrossLine, Matrix.cons_val_two]

/-- The direction at infinity when upper coordinates are the reflected lower coordinates. -/
def pappusReflectionDirection (a : Fin 3 → F) (k : F) (i j : Fin 3) : Fin 3 → F :=
  ![k - a i - a j, 1, 0]

theorem pappus_reflection_at_infinity (a : Fin 3 → F) (k : F) (i j : Fin 3) :
    pappusCrossPoint a (fun z => k - a z) i j = (a j - a i) • pappusReflectionDirection a k i j := by
  rw [pappus_cross_point_coordinates]
  funext x
  fin_cases x <;> simp [pappusReflectionDirection, smul_eq_mul]
  ring

private theorem pappus_different_first_coordinate (a b : F) (h : a ≠ b) :
    (![b, 1, 0] : Fin 3 → F) ∉ Submodule.span F ({![a, 1, 0]} : Set (Fin 3 → F)) := by
  intro hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have h₁ := congrFun hc 1
  have h₂ := congrFun hc 0
  have hc : c = 1 := by simpa [smul_eq_mul] using h₁
  apply h
  simpa [smul_eq_mul, hc] using h₂

/-- The three directions in Exercise 18.4 are pairwise different as projective points. -/
theorem pappus_reflection_directions_distinct (a : Fin 3 → F) (k : F) (ha : Function.Injective a) :
    pappusReflectionDirection a k 0 2 ∉ Submodule.span F {pappusReflectionDirection a k 0 1} ∧
    pappusReflectionDirection a k 1 2 ∉ Submodule.span F {pappusReflectionDirection a k 0 1} ∧
    pappusReflectionDirection a k 1 2 ∉ Submodule.span F {pappusReflectionDirection a k 0 2} := by
  have h₁₂ : a 1 ≠ a 2 := ha.ne (by decide)
  have h₀₂ : a 0 ≠ a 2 := ha.ne (by decide)
  have h₀₁ : a 0 ≠ a 1 := ha.ne (by decide)
  refine ⟨pappus_different_first_coordinate _ _ ?_, pappus_different_first_coordinate _ _ ?_,
    pappus_different_first_coordinate _ _ ?_⟩
  · intro h
    apply h₁₂
    linear_combination -h
  · intro h
    apply h₀₂
    linear_combination -h
  · intro h
    apply h₀₁
    linear_combination -h

/-- For the reflected input of Exercise 18.4 the unique axis is the line at infinity. -/
theorem pappus_reflection_axis_at_infinity (a : Fin 3 → F) (k : F) (ha : Function.Injective a)
    (line : Submodule F (Fin 3 → F)) (hrank : finrank F line = 2)
    (h₀₁ : pappusCrossPoint a (fun i => k - a i) 0 1 ∈ line)
    (h₁₂ : pappusCrossPoint a (fun i => k - a i) 1 2 ∈ line)
    (h₀₂ : pappusCrossPoint a (fun i => k - a i) 0 2 ∈ line) :
    line = LinearMap.ker (LinearMap.proj (2 : Fin 3)) := by
  let b : Fin 3 → F := fun i => k - a i
  have hb : Function.Injective b := by
    intro i j h
    apply ha
    change k - a i = k - a j at h
    linear_combination -h
  let horizon := LinearMap.ker (LinearMap.proj (2 : Fin 3) : (Fin 3 → F) →ₗ[F] F)
  have projection_nonzero : (LinearMap.proj (2 : Fin 3) : (Fin 3 → F) →ₗ[F] F) ≠ 0 := by
    intro h
    have hvalue := DFunLike.congr_fun h (![0, 0, 1] : Fin 3 → F)
    simp [Matrix.cons_val_two] at hvalue
  have horizon_rank : finrank F horizon = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero projection_nonzero
    change finrank F horizon + 1 = finrank F (Fin 3 → F) at h
    simpa using h
  have at_infinity (i j : Fin 3) : pappusCrossPoint a b i j ∈ horizon := by
    rw [pappus_reflection_at_infinity a k]
    apply Submodule.smul_mem
    exact LinearMap.mem_ker.mpr rfl
  obtain ⟨uniqueLine, _, unique⟩ := pappus_parallel_collinearity a b ha hb
  exact (unique line ⟨hrank, h₀₁, h₁₂, h₀₂⟩).trans
    (unique horizon ⟨horizon_rank, at_infinity 0 1, at_infinity 1 2, at_infinity 0 2⟩).symm

private def parallelChartChange : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) where
  toFun v := ![v 0, v 2, v 1 + v 2]
  invFun v := ![v 0, v 2 - v 1, v 1]
  left_inv v := by funext i; fin_cases i <;> simp [Matrix.cons_val_two]
  right_inv v := by funext i; fin_cases i <;> simp [Matrix.cons_val_two]
  map_add' v w := by funext i; fin_cases i <;> simp [Matrix.cons_val_two, add_add_add_comm]
  map_smul' c v := by funext i; fin_cases i <;> simp [Matrix.cons_val_two, smul_eq_mul, mul_add]

private theorem affine_x_coordinate_injective (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (v : Fin 3 → Fin 3 → F) (a c : Fin 3 → F) (height : F) (hc : ∀ i, c i ≠ 0)
    (hv : ∀ i, e (v i) = c i • ![a i, height, 1])
    (hdistinct : ∀ i j, i ≠ j → v j ∉ Submodule.span F ({v i} : Set (Fin 3 → F))) :
    Function.Injective a := by
  intro i j h
  by_contra hij
  apply hdistinct i j hij
  refine Submodule.mem_span_singleton.mpr ⟨c j / c i, e.injective ?_⟩
  rw [map_smul, hv i, hv j, h, smul_smul, div_mul_cancel₀ _ (hc i)]

/-- Choose homogeneous coordinates sending two distinct projective lines to the
parallel affine lines at heights zero and one, with all the given marks finite. -/
theorem pappus_choose_parallel_chart (L M : Submodule F (Fin 3 → F))
    (hL : finrank F L = 2) (hM : finrank F M = 2) (different : L ≠ M)
    (A B : Fin 3 → Fin 3 → F) (leftOn : ∀ i, A i ∈ L) (rightOn : ∀ i, B i ∈ M)
    (leftOff : ∀ i, A i ∉ M) (rightOff : ∀ i, B i ∉ L)
    (leftDistinct : ∀ i j, i ≠ j → A j ∉ Submodule.span F ({A i} : Set (Fin 3 → F)))
    (rightDistinct : ∀ i j, i ≠ j → B j ∉ Submodule.span F ({B i} : Set (Fin 3 → F))) :
    ∃ (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (a b c d : Fin 3 → F),
      (∀ i, c i ≠ 0 ∧ e (A i) = c i • ![a i, 0, 1]) ∧
        (∀ i, d i ≠ 0 ∧ e (B i) = d i • ![b i, 1, 1]) ∧
        Function.Injective a ∧ Function.Injective b := by
  classical
  have dim : finrank F (Fin 3 → F) = 3 := by simp
  have hsup : L ⊔ M = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, dim]
    by_contra h
    have hle : finrank F (L ⊔ M : Submodule F (Fin 3 → F)) ≤ 2 :=
      Nat.le_of_lt_succ (lt_of_not_ge h)
    have hl : L = L ⊔ M := Submodule.eq_of_le_of_finrank_le le_sup_left (hL ▸ hle)
    have hm : M = L ⊔ M := Submodule.eq_of_le_of_finrank_le le_sup_right (hM ▸ hle)
    exact different (hl.trans hm.symm)
  have rInf := Submodule.finrank_sup_add_finrank_inf_eq L M
  rw [hsup, finrank_top, dim, hL, hM] at rInf
  have hInf : L ⊓ M ≠ ⊥ := by intro h; rw [h, finrank_bot] at rInf; omega
  obtain ⟨p, hp, hpn⟩ := (L ⊓ M).ne_bot_iff.mp hInf
  have ⟨hpL, hpM⟩ := Submodule.mem_inf.mp hp
  have leftSpan : Submodule.span F ({p, A 0} : Set (Fin 3 → F)) = L := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hpL, Set.singleton_subset_iff.mpr (leftOn 0)⟩)
    · rw [hL, pappus_pair_rank p (A 0) hpn]
      intro h
      exact leftOff 0 ((Submodule.span_singleton_le_iff_mem p M).mpr hpM h)
  have rightSpan : Submodule.span F ({p, B 0} : Set (Fin 3 → F)) = M := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hpM, Set.singleton_subset_iff.mpr (rightOn 0)⟩)
    · rw [hM, pappus_pair_rank p (B 0) hpn]
      intro h
      exact rightOff 0 ((Submodule.span_singleton_le_iff_mem p L).mpr hpL h)
  let points : Fin 3 → Fin 3 → F := ![p, A 0, B 0]
  have spans : ⊤ ≤ Submodule.span F (Set.range points) := by
    rw [← hsup]
    apply sup_le
    · rw [← leftSpan]
      exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨Submodule.subset_span ⟨0, rfl⟩, Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨1, rfl⟩)⟩)
    · rw [← rightSpan]
      exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨Submodule.subset_span ⟨0, rfl⟩, Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨2, rfl⟩)⟩)
  let basis := basisOfTopLeSpanOfCardEqFinrank points spans (by simp)
  have basis_eq : ∀ i, basis i = points i := fun i => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) i
  let e := basis.equivFun.trans parallelChartChange
  have e_p : e p = ![1, 0, 0] := by
    have h : basis 0 = p := basis_eq 0
    rw [← h]
    simp [e, parallelChartChange]
  have e_A : e (A 0) = ![0, 0, 1] := by
    have h : basis 1 = A 0 := basis_eq 1
    rw [← h]
    simp [e, parallelChartChange]
  have e_B : e (B 0) = ![0, 1, 1] := by
    have h : basis 2 = B 0 := basis_eq 2
    rw [← h]
    simp [e, parallelChartChange]
  have normalizedLeft (i : Fin 3) : ∃ a c : F, c ≠ 0 ∧ e (A i) = c • ![a, 0, 1] := by
    obtain ⟨u, c, hc⟩ := Submodule.mem_span_pair.mp (leftSpan ▸ leftOn i)
    have hcn : c ≠ 0 := by
      intro hz
      apply leftOff i
      rw [← hc, hz, zero_smul, add_zero]
      exact M.smul_mem _ hpM
    refine ⟨u / c, c, hcn, ?_⟩
    rw [← hc, map_add, map_smul, map_smul, e_p, e_A]
    funext j
    fin_cases j <;> simp [Matrix.cons_val_two, smul_eq_mul, mul_div_cancel₀ _ hcn]
  have normalizedRight (i : Fin 3) : ∃ b d : F, d ≠ 0 ∧ e (B i) = d • ![b, 1, 1] := by
    obtain ⟨u, c, hc⟩ := Submodule.mem_span_pair.mp (rightSpan ▸ rightOn i)
    have hcn : c ≠ 0 := by
      intro hz
      apply rightOff i
      rw [← hc, hz, zero_smul, add_zero]
      exact L.smul_mem _ hpL
    refine ⟨u / c, c, hcn, ?_⟩
    rw [← hc, map_add, map_smul, map_smul, e_p, e_B]
    funext j
    fin_cases j <;> simp [Matrix.cons_val_two, smul_eq_mul, mul_div_cancel₀ _ hcn]
  choose a c hc hca using normalizedLeft
  choose b d hd hdb using normalizedRight
  exact ⟨e, a, b, c, d, fun i => ⟨hc i, hca i⟩, fun i => ⟨hd i, hdb i⟩,
    affine_x_coordinate_injective e A a c 0 hc hca leftDistinct,
    affine_x_coordinate_injective e B b d 1 hd hdb rightDistinct⟩

private theorem pappus_scaled_pair_span (x y : Fin 3 → F) {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) :
    Submodule.span F ({c • x, d • y} : Set (Fin 3 → F)) = Submodule.span F {x, y} := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr
      ⟨Submodule.smul_mem _ c (Submodule.subset_span (by simp)),
        Set.singleton_subset_iff.mpr (Submodule.smul_mem _ d (Submodule.subset_span (by simp)))⟩)
  · apply Submodule.span_le.mpr
    apply Set.insert_subset_iff.mpr
    have hx : c • x ∈ Submodule.span F ({c • x, d • y} : Set (Fin 3 → F)) :=
      Submodule.subset_span (by simp)
    have hy : d • y ∈ Submodule.span F ({c • x, d • y} : Set (Fin 3 → F)) :=
      Submodule.subset_span (by simp)
    refine ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
    · simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hx
    · simpa [smul_smul, inv_mul_cancel₀ hd] using Submodule.smul_mem _ d⁻¹ hy

/-- Pappus for two arbitrary coordinate-projective lines over a field. Each
cross pair meets at a nonzero representative, and the three representatives
lie on a unique projective line. -/
theorem pappus_projective_collinearity (L M : Submodule F (Fin 3 → F))
    (hL : finrank F L = 2) (hM : finrank F M = 2) (different : L ≠ M)
    (A B : Fin 3 → Fin 3 → F) (leftOn : ∀ i, A i ∈ L) (rightOn : ∀ i, B i ∈ M)
    (leftOff : ∀ i, A i ∉ M) (rightOff : ∀ i, B i ∉ L)
    (leftDistinct : ∀ i j, i ≠ j → A j ∉ Submodule.span F ({A i} : Set (Fin 3 → F)))
    (rightDistinct : ∀ i j, i ≠ j → B j ∉ Submodule.span F ({B i} : Set (Fin 3 → F))) :
    ∃ r : Fin 3 → Fin 3 → Fin 3 → F,
      (∀ i j, i ≠ j → r i j ≠ 0 ∧
        Submodule.span F ({A i, B j} : Set (Fin 3 → F)) ⊓ Submodule.span F {A j, B i} =
          Submodule.span F ({r i j} : Set (Fin 3 → F))) ∧
      ∃! line : Submodule F (Fin 3 → F),
        finrank F line = 2 ∧ r 0 1 ∈ line ∧ r 1 2 ∈ line ∧ r 0 2 ∈ line := by
  obtain ⟨e, a, b, c, d, hA, hB, ha, hb⟩ :=
    pappus_choose_parallel_chart L M hL hM different A B leftOn rightOn leftOff rightOff leftDistinct rightDistinct
  let r (i j : Fin 3) := e.symm (pappusCrossPoint a b i j)
  have mapped_side (i j : Fin 3) :
      (Submodule.span F ({A i, B j} : Set (Fin 3 → F))).map e.toLinearMap =
        LinearMap.ker (pappusCrossLine (a i) (b j)) := by
    rw [Submodule.map_span, Set.image_pair, LinearEquiv.coe_coe, (hA i).2, (hB j).2,
      pappus_scaled_pair_span _ _ (hA i).1 (hB j).1, pappus_cross_line_span]
  refine ⟨r, ?_, ?_⟩
  · intro i j hij
    refine ⟨?_, ?_⟩
    · simpa [r] using e.symm.injective.ne (pappus_cross_point_nonzero a b (ha.ne hij))
    · apply Submodule.map_injective_of_injective e.injective
      rw [Submodule.map_inf _ e.injective, mapped_side, mapped_side, pappus_cross_intersection a b (ha.ne hij),
        Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
      simp [r]
  · obtain ⟨s, ⟨rk, h₀₁, h₁₂, h₀₂⟩, unique⟩ := pappus_parallel_collinearity a b ha hb
    let line := s.map e.symm.toLinearMap
    refine ⟨line, ⟨by rwa [LinearEquiv.finrank_map_eq], ⟨_, h₀₁, rfl⟩, ⟨_, h₁₂, rfl⟩, ⟨_, h₀₂, rfl⟩⟩, ?_⟩
    rintro other ⟨ro, ho₀₁, ho₁₂, ho₀₂⟩
    have ht (i j : Fin 3) (hm : r i j ∈ other) :
        pappusCrossPoint a b i j ∈ other.map e.toLinearMap :=
      ⟨r i j, hm, e.apply_symm_apply _⟩
    have hs := unique (other.map e.toLinearMap) ⟨by rwa [LinearEquiv.finrank_map_eq],
      ht 0 1 ho₀₁, ht 1 2 ho₁₂, ht 0 2 ho₀₂⟩
    apply Submodule.map_injective_of_injective e.injective
    change other.map e.toLinearMap = (s.map e.symm.toLinearMap).map e.toLinearMap
    rw [hs, ← Submodule.map_comp, e.comp_symm, Submodule.map_id]

end
end MathLibrary.Geometry
