import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open MeasureTheory Set
open scoped ENNReal

private def bandA : Set ℝ := Ioo (-19/10) (-11/10)
private def bandB : Set ℝ := Ioo (-9/10) (-1/10)
private def bandC : Set ℝ := Ioo (1/10) (9/10)
private def bandD : Set ℝ := Ioo (11/10) (19/10)

/-- Four disjoint open intervals centered at the four cited half-integers,
each of length four fifths. Their product is the sixteen squares.
Math Workspace anchor: h-de0358c453a3e6b8 -/
def halfIntegerBands : Set ℝ := bandA ∪ bandB ∪ bandC ∪ bandD

/-- The sixteen source squares together with the small origin square.
Math Workspace anchor: h-de0358c453a3e6b8 -/
def nonconvexLatticeRegion : Set (ℝ×ℝ) :=
  halfIntegerBands ×ˢ halfIntegerBands ∪
    Ioo (-1/20:ℝ) (1/20) ×ˢ Ioo (-1/20:ℝ) (1/20)

private theorem bands_open : IsOpen halfIntegerBands :=
  ((isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo).union isOpen_Ioo

private theorem bands_symmetric {t : ℝ} (ht : t∈halfIntegerBands) :
    -t∈halfIntegerBands := by
  simp only [halfIntegerBands,bandA,bandB,bandC,bandD,mem_union,mem_Ioo] at ht ⊢
  rcases ht with ((h|h)|h)|h
  · exact Or.inr ⟨by linarith [h.2],by linarith [h.1]⟩
  · exact Or.inl (Or.inr ⟨by linarith [h.2],by linarith [h.1]⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨by linarith [h.2],by linarith [h.1]⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨by linarith [h.2],by linarith [h.1]⟩))

private theorem bands_bounded {t : ℝ} (ht : t∈halfIntegerBands) :
    -2≤t ∧ t≤2 := by
  simp only [halfIntegerBands,bandA,bandB,bandC,bandD,mem_union,mem_Ioo] at ht
  rcases ht with ((h|h)|h)|h <;> constructor <;> linarith [h.1,h.2]

/-- Actual disjoint interval volume sum 16/5, hence the true Lebesgue
area of the sixteen-square product is 256/25.
Math Workspace anchor: h-de0358c453a3e6b8 -/
theorem nonconvex_lattice_squares_area :
    volume halfIntegerBands = ENNReal.ofReal (16/5) ∧
    volume (halfIntegerBands ×ˢ halfIntegerBands) = ENNReal.ofReal (256/25) := by
  have dAB : Disjoint bandA bandB := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [bandA,bandB,mem_Ioo] at hx hy
    linarith [hx.2,hy.1]
  have dABC : Disjoint (bandA∪bandB) bandC := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [bandA,bandB,bandC,mem_union,mem_Ioo] at hx hy
    rcases hx with hx|hx <;> linarith [hx.2,hy.1]
  have dABCD : Disjoint (bandA∪bandB∪bandC) bandD := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [bandA,bandB,bandC,bandD,mem_union,mem_Ioo] at hx hy
    rcases hx with (hx|hx)|hx <;> linarith [hx.2,hy.1]
  have hA : volume bandA=ENNReal.ofReal (4/5) := by
    rw [bandA,Real.volume_Ioo]
    congr 1
    norm_num
  have hB : volume bandB=ENNReal.ofReal (4/5) := by
    rw [bandB,Real.volume_Ioo]
    congr 1
    norm_num
  have hC : volume bandC=ENNReal.ofReal (4/5) := by
    rw [bandC,Real.volume_Ioo]
    congr 1
    norm_num
  have hD : volume bandD=ENNReal.ofReal (4/5) := by
    rw [bandD,Real.volume_Ioo]
    congr 1
    norm_num
  have hb : volume halfIntegerBands = ENNReal.ofReal (16/5) := by
    unfold halfIntegerBands
    rw [measure_union dABCD (show MeasurableSet bandD from measurableSet_Ioo),
      measure_union dABC (show MeasurableSet bandC from measurableSet_Ioo),
      measure_union dAB (show MeasurableSet bandB from measurableSet_Ioo),hA,hB,hC,hD]
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ)≤4/5) (by norm_num : (0:ℝ)≤4/5)]
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ)≤4/5+4/5) (by norm_num : (0:ℝ)≤4/5)]
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ)≤4/5+4/5+4/5) (by norm_num : (0:ℝ)≤4/5)]
    congr 1
    norm_num
  refine ⟨hb,?_⟩
  rw [Measure.volume_eq_prod,Measure.prod_prod,hb,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16/5)]
  congr 1
  norm_num

private theorem bands_no_integer (k : ℤ) : (k:ℝ)∉halfIntegerBands := by
  intro h
  simp only [halfIntegerBands,bandA,bandB,bandC,bandD,mem_union,mem_Ioo] at h
  rcases h with ((h|h)|h)|h
  · have h1 : (-19:ℝ)<10*(k:ℝ) := by linarith [h.1]
    have h2 : 10*(k:ℝ)< -11 := by linarith [h.2]
    have h1' : (-19:ℤ)<10*k := by exact_mod_cast h1
    have h2' : 10*k< -11 := by exact_mod_cast h2
    omega
  · have h1 : (-9:ℝ)<10*(k:ℝ) := by linarith [h.1]
    have h2 : 10*(k:ℝ)< -1 := by linarith [h.2]
    have h1' : (-9:ℤ)<10*k := by exact_mod_cast h1
    have h2' : 10*k< -1 := by exact_mod_cast h2
    omega
  · have h1 : (1:ℝ)<10*(k:ℝ) := by linarith [h.1]
    have h2 : 10*(k:ℝ)<9 := by linarith [h.2]
    have h1' : (1:ℤ)<10*k := by exact_mod_cast h1
    have h2' : 10*k<9 := by exact_mod_cast h2
    omega
  · have h1 : (11:ℝ)<10*(k:ℝ) := by linarith [h.1]
    have h2 : 10*(k:ℝ)<19 := by linarith [h.2]
    have h1' : (11:ℤ)<10*k := by exact_mod_cast h1
    have h2' : 10*k<19 := by exact_mod_cast h2
    omega

private theorem small_interval_integer_zero (k : ℤ)
    (hk : (k:ℝ)∈Ioo (-1/20:ℝ) (1/20)) : k=0 := by
  have h1 : (-1:ℝ)<(k:ℝ) := by linarith [hk.1]
  have h2 : (k:ℝ)<1 := by linarith [hk.2]
  have h1' : (-1:ℤ)<k := by exact_mod_cast h1
  have h2' : k<1 := by exact_mod_cast h2
  omega

/-- The literal source set is open, bounded, centrally symmetric, contains
zero, and has actual Lebesgue volume strictly larger than four.
Math Workspace anchor: h-de0358c453a3e6b8 -/
theorem nonconvex_lattice_region_properties :
    IsOpen nonconvexLatticeRegion ∧ Bornology.IsBounded nonconvexLatticeRegion ∧
      (∀ p∈nonconvexLatticeRegion, -p∈nonconvexLatticeRegion) ∧
      (0:ℝ×ℝ)∈nonconvexLatticeRegion ∧ (4:ℝ≥0∞)<volume nonconvexLatticeRegion := by
  refine ⟨(bands_open.prod bands_open).union (isOpen_Ioo.prod isOpen_Ioo),?_,?_,?_,?_⟩
  · have hb : Bornology.IsBounded (Icc (-2:ℝ) 2) := Metric.isBounded_Icc _ _
    refine (hb.prod hb).subset ?_
    rintro ⟨x,y⟩ (h|h)
    · have hx := bands_bounded h.1
      have hy := bands_bounded h.2
      exact ⟨hx,hy⟩
    · exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,
        ⟨by linarith [h.2.1],by linarith [h.2.2]⟩⟩
  · rintro ⟨x,y⟩ (h|h)
    · exact Or.inl ⟨bands_symmetric h.1,bands_symmetric h.2⟩
    · change (-x,-y) ∈ nonconvexLatticeRegion
      exact Or.inr ⟨⟨by change -1/20 < -x; linarith [h.1.2],by change -x < 1/20; linarith [h.1.1]⟩,
        ⟨by change -1/20 < -y; linarith [h.2.2],by change -y < 1/20; linarith [h.2.1]⟩⟩
  · exact Or.inr ⟨⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩
  · calc
      (4:ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      _ < ENNReal.ofReal (256/25) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      _ = volume (halfIntegerBands ×ˢ halfIntegerBands) := nonconvex_lattice_squares_area.2.symm
      _ ≤ volume nonconvexLatticeRegion := measure_mono subset_union_left

/-- Actual lattice membership forces both integer coordinates zero; the
explicit midpoint of two points in the region is not in it.
Math Workspace anchor: h-de0358c453a3e6b8 -/
theorem nonconvex_lattice_region_obstruction :
    (∀ m n : ℤ, ((m:ℝ),(n:ℝ))∈nonconvexLatticeRegion → m=0 ∧ n=0) ∧
    ¬Convex ℝ nonconvexLatticeRegion := by
  constructor
  · intro m n h
    rcases h with h|h
    · exact False.elim (bands_no_integer m h.1)
    · exact ⟨small_interval_integer_zero m h.1,small_interval_integer_zero n h.2⟩
  · intro hc
    let p : ℝ×ℝ := (3/2,1/2)
    let q : ℝ×ℝ := (-3/2,1/2)
    have hp : p∈nonconvexLatticeRegion := by norm_num [p,nonconvexLatticeRegion,halfIntegerBands,bandA,bandB,bandC,bandD]
    have hq : q∈nonconvexLatticeRegion := by norm_num [q,nonconvexLatticeRegion,halfIntegerBands,bandA,bandB,bandC,bandD]
    have hm := hc hp hq (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)+1/2=1)
    have he : (1/2:ℝ) • p + (1/2:ℝ) • q = ((0:ℝ),1/2) := by
      apply Prod.ext <;> norm_num [p,q]
    rw [he] at hm
    norm_num [nonconvexLatticeRegion,halfIntegerBands,bandA,bandB,bandC,bandD] at hm

end MathLibrary.ClassicalNumberTheory
