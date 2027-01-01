import Mathlib.Analysis.Convex.Strict.Extreme

set_option autoImplicit false
noncomputable section
open Set
namespace MathLibrary.FunctionalAnalysis

/-- The actual real coordinate cube, as a product of closed intervals. -/
def cubeExtremeBox (r : ℕ) : Set (Fin r → ℝ) :=
  Set.univ.pi (fun _ : Fin r => Set.Icc (-1 : ℝ) 1)

theorem cubeExtremeBox_mem {r : ℕ} (x : Fin r → ℝ) :
    x ∈ cubeExtremeBox r ↔ ∀ k, -1 ≤ x k ∧ x k ≤ 1 := by
  exact Set.mem_univ_pi

theorem cubeExtremeBox_convex (r : ℕ) : Convex ℝ (cubeExtremeBox r) := by
  unfold cubeExtremeBox
  exact convex_pi (fun _ _ => convex_Icc _ _)

/-- Mathlib's extreme point of a product is coordinatewise extreme; its
interval theorem supplies precisely the two endpoints.
Math Workspace anchor: h-d3ad7ffaf7c784e0 -/
theorem cubeExtremeBox_vertices {r : ℕ} (x : Fin r → ℝ) :
    x ∈ (cubeExtremeBox r).extremePoints ℝ ↔
      ∀ k, x k = -1 ∨ x k = 1 := by
  rw [cubeExtremeBox, extremePoints_pi, Set.mem_univ_pi]
  simp only [Set.extremePoints_Icc (by norm_num : (-1 : ℝ) ≤ 1),
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Points satisfying the exact equalities at the two chosen coordinates. -/
def cubeExtremeFace {r : ℕ} (i j : Fin r) : Set (Fin r → ℝ) :=
  {x | x ∈ cubeExtremeBox r ∧ x i = 1 ∧ x j = -1}

theorem cubeExtremeFace_max_value {r : ℕ} (i j : Fin r) (x : Fin r → ℝ)
    (hx : x ∈ cubeExtremeBox r) :
    x i - x j ≤ 2 := by
  have h := (cubeExtremeBox_mem x).mp hx
  linarith [(h i).2, (h j).1]

theorem cubeExtremeFace_eq_maximizers {r : ℕ} (i j : Fin r) (x : Fin r → ℝ)
    (hx : x ∈ cubeExtremeBox r) :
    x i - x j = 2 ↔ x ∈ cubeExtremeFace i j := by
  have h := (cubeExtremeBox_mem x).mp hx
  constructor
  · intro he
    exact ⟨hx, by linarith [(h i).2, (h j).1], by linarith [(h i).2, (h j).1]⟩
  · rintro ⟨_, hi, hj⟩
    rw [hi,hj]
    norm_num

def cubeExtremeFace_witness {r : ℕ} (i : Fin r) : Fin r → ℝ :=
  fun k => if k = i then 1 else -1

theorem cubeExtremeFace_nonempty {r : ℕ} (i j : Fin r) (hij : i ≠ j) :
    (cubeExtremeFace i j).Nonempty := by
  refine ⟨cubeExtremeFace_witness i, ?_, ?_, ?_⟩
  · apply (cubeExtremeBox_mem _).mpr
    intro k
    unfold cubeExtremeFace_witness
    split <;> norm_num
  · simp [cubeExtremeFace_witness]
  · simp [cubeExtremeFace_witness, hij.symm]

theorem cubeExtremeFace_attained {r : ℕ} (i j : Fin r) (hij : i ≠ j) :
    IsGreatest ((fun x : Fin r → ℝ => x i - x j) '' cubeExtremeBox r) 2 := by
  constructor
  · obtain ⟨x,hx⟩ := cubeExtremeFace_nonempty i j hij
    exact ⟨x,hx.1,(cubeExtremeFace_eq_maximizers i j x hx.1).mpr hx⟩
  · rintro y ⟨x,hx,rfl⟩
    exact cubeExtremeFace_max_value i j x hx

theorem cubeExtremeFace_convex {r : ℕ} (i j : Fin r) :
    Convex ℝ (cubeExtremeFace i j) := by
  intro a ha b hb s t hs ht hst
  refine ⟨cubeExtremeBox_convex r ha.1 hb.1 hs ht hst, ?_, ?_⟩
  · change s*a i + t*b i = 1
    rw [ha.2.1,hb.2.1,mul_one,mul_one]
    exact hst
  · change s*a j + t*b j = -1
    rw [ha.2.2,hb.2.2]
    linarith

/-- A positive affine combination attaining the upper endpoint forces both
endpoints to be the upper endpoint. -/
theorem cubeExtreme_upper_endpoint {a b s t : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hs : 0 < s) (ht : 0 < t) (hst : s+t=1) (he : s*a+t*b=1) :
    a = 1 ∧ b = 1 := by
  have z1 := mul_nonneg hs.le (sub_nonneg.mpr ha)
  have z2 := mul_nonneg ht.le (sub_nonneg.mpr hb)
  have hz : s*(1-a) + t*(1-b) = 0 := by linarith
  have h1 : s*(1-a)=0 := by linarith
  have h2 : t*(1-b)=0 := by linarith
  have ha0 := (mul_eq_zero.mp h1).resolve_left hs.ne'
  have hb0 := (mul_eq_zero.mp h2).resolve_left ht.ne'
  exact ⟨by linarith, by linarith⟩

theorem cubeExtreme_lower_endpoint {a b s t : ℝ} (ha : -1 ≤ a) (hb : -1 ≤ b)
    (hs : 0 < s) (ht : 0 < t) (hst : s+t=1) (he : s*a+t*b= -1) :
    a = -1 ∧ b = -1 := by
  have h := cubeExtreme_upper_endpoint (a:= -a) (b:= -b)
    (by linarith) (by linarith) hs ht hst (by linarith)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A convex nonempty face of the cube in the exact native extreme-subset
sense; this is the open-segment endpoint property.
Math Workspace anchor: h-1badc0b027240950 -/
theorem cubeExtremeFace_isExtreme {r : ℕ} (i j : Fin r) :
    IsExtreme ℝ (cubeExtremeBox r) (cubeExtremeFace i j) := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  intro a ha b hb z hz hzab
  obtain ⟨s,t,hs,ht,hst,hab⟩ := hzab
  have ha' := (cubeExtremeBox_mem a).mp ha
  have hb' := (cubeExtremeBox_mem b).mp hb
  have hi := congrFun hab i
  have hj := congrFun hab j
  change s*a i + t*b i = z i at hi
  change s*a j + t*b j = z j at hj
  rw [hz.2.1] at hi
  rw [hz.2.2] at hj
  exact ⟨ha, (cubeExtreme_upper_endpoint (ha' i).2 (hb' i).2 hs ht hst hi).1,
    (cubeExtreme_lower_endpoint (ha' j).1 (hb' j).1 hs ht hst hj).1⟩

theorem cubeExtremeFace_vertices {r : ℕ} (i j : Fin r) (x : Fin r → ℝ) :
    x ∈ (cubeExtremeFace i j).extremePoints ℝ ↔
      x i = 1 ∧ x j = -1 ∧ ∀ k, x k = -1 ∨ x k = 1 := by
  rw [(cubeExtremeFace_isExtreme i j).extremePoints_eq, Set.mem_inter_iff, cubeExtremeBox_vertices]
  constructor
  · rintro ⟨⟨_,hi,hj⟩,hv⟩
    exact ⟨hi,hj,hv⟩
  · rintro ⟨hi,hj,hv⟩
    refine ⟨⟨(cubeExtremeBox_mem x).mpr ?_,hi,hj⟩,hv⟩
    intro k
    rcases hv k with h|h <;> rw [h] <;> norm_num

/-- First and second coordinates are the particular original exercise;
the parameter n+2 ranges over exactly the dimensions r≥2.
Math Workspace anchor: h-d3ad7ffaf7c784e0 -/
theorem cubeExtremeFirstTwo_face (n : ℕ) :
    IsGreatest ((fun x : Fin (n+2) → ℝ => x 0 - x 1) '' cubeExtremeBox (n+2)) 2 ∧
    Convex ℝ (cubeExtremeFace (0 : Fin (n+2)) 1) ∧
    (cubeExtremeFace (0 : Fin (n+2)) 1).Nonempty ∧
    IsExtreme ℝ (cubeExtremeBox (n+2)) (cubeExtremeFace (0 : Fin (n+2)) 1) := by
  have h : (0 : Fin (n+2)) ≠ 1 := Fin.zero_ne_one
  exact ⟨cubeExtremeFace_attained 0 1 h, cubeExtremeFace_convex 0 1,
    cubeExtremeFace_nonempty 0 1 h, cubeExtremeFace_isExtreme 0 1⟩

/-- At dimension two the face contains exactly the point (1,-1). -/
theorem cubeExtremeFace_two_singleton :
    cubeExtremeFace (0 : Fin 2) 1 = {cubeExtremeFace_witness (0 : Fin 2)} := by
  ext x
  constructor
  · rintro ⟨_,h0,h1⟩
    apply Set.mem_singleton_iff.mpr
    funext k
    fin_cases k
    · simpa [cubeExtremeFace_witness] using h0
    · simpa [cubeExtremeFace_witness] using h1
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst x
    refine ⟨(cubeExtremeBox_mem _).mpr ?_, ?_, ?_⟩
    · intro k
      unfold cubeExtremeFace_witness
      split <;> norm_num
    · simp [cubeExtremeFace_witness]
    · simp [cubeExtremeFace_witness]

end MathLibrary.FunctionalAnalysis
