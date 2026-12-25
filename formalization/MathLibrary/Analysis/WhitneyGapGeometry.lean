import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Rat.Encodable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Complementary gaps of a compact subset of the real line

Each gap has two endpoints in the compact set and no points of the set
between them. Distinct gaps are disjoint, so a rational point identifies
one gap among the countably many possible gaps.
-/

namespace MathLibrary.Analysis.Whitney

open Set
open scoped Topology

/-- A bounded open gap with both endpoints in the given set. -/
@[ext] structure Gap (E : Set ℝ) where
  left : ℝ
  right : ℝ
  left_mem : left ∈ E
  right_mem : right ∈ E
  left_lt_right : left < right
  disjoint : Disjoint (Ioo left right) E

/-- Gaps with a common interior point have the same two endpoints. -/
theorem Gap.eq_of_mem_inter {E : Set ℝ} {g h : Gap E} {x : ℝ}
    (hg : x ∈ Ioo g.left g.right) (hh : x ∈ Ioo h.left h.right) : g = h := by
  ext
  · apply le_antisymm
    · exact le_of_not_gt fun hlt => Set.disjoint_left.mp h.disjoint
        ⟨hlt, hg.1.trans hh.2⟩ g.left_mem
    · exact le_of_not_gt fun hlt => Set.disjoint_left.mp g.disjoint
        ⟨hlt, hh.1.trans hg.2⟩ h.left_mem
  · apply le_antisymm
    · exact le_of_not_gt fun hlt => Set.disjoint_left.mp g.disjoint
        ⟨hg.1.trans hh.2, hlt⟩ h.right_mem
    · exact le_of_not_gt fun hlt => Set.disjoint_left.mp h.disjoint
        ⟨hh.1.trans hg.2, hlt⟩ g.right_mem

/-- A subset of the line has at most countably many disjoint bounded gaps. -/
theorem countable_gap (E : Set ℝ) : Countable (Gap E) := by
  have hr (g : Gap E) : ∃ r : ℚ, (r : ℝ) ∈ Ioo g.left g.right := exists_rat_btwn g.left_lt_right
  choose q hq using hr
  refine Function.Injective.countable (f := q) ?_
  intro g h heq
  exact Gap.eq_of_mem_inter (hq g) (heq ▸ hq h)

/-- A point strictly between two members of a compact set, and outside that
set, is inside a unique bounded gap. -/
theorem exists_gap {E : Set ℝ} (hE : IsCompact E) {a b x : ℝ} (ha : a ∈ E) (hb : b ∈ E)
    (hax : a < x) (hxb : x < b) (hx : x ∉ E) : ∃! g : Gap E, x ∈ Ioo g.left g.right := by
  obtain ⟨l, hl, hlmax⟩ := (hE.inter_right isClosed_Iic).exists_isGreatest
    (show (E ∩ Iic x).Nonempty from ⟨a, ha, hax.le⟩)
  obtain ⟨r, hr, hrmin⟩ := (hE.inter_right isClosed_Ici).exists_isLeast
    (show (E ∩ Ici x).Nonempty from ⟨b, hb, hxb.le⟩)
  have hlx : l < x := lt_of_le_of_ne hl.2 (fun h => hx (h ▸ hl.1))
  have hxr : x < r := lt_of_le_of_ne hr.2 (fun h => hx (h.symm ▸ hr.1))
  have hd : Disjoint (Ioo l r) E := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hyE
    rcases le_total y x with hyx | hxy
    · exact hy.1.not_ge (hlmax ⟨hyE, hyx⟩)
    · exact hy.2.not_ge (hrmin ⟨hyE, hxy⟩)
  let g : Gap E := ⟨l, r, hl.1, hr.1, hlx.trans hxr, hd⟩
  exact ⟨g, ⟨hlx, hxr⟩, fun h hh => h.eq_of_mem_inter hh ⟨hlx, hxr⟩⟩

/-- Between the extreme points of a compact set, its complement is the
union of all the bounded gaps. -/
theorem Icc_diff_eq_iUnion_gap {E : Set ℝ} (hE : IsCompact E) {a b : ℝ}
    (ha : IsLeast E a) (hb : IsGreatest E b) :
    Icc a b \ E = ⋃ g : Gap E, Ioo g.left g.right := by
  ext x
  constructor
  · intro hx
    have hax : a < x := lt_of_le_of_ne hx.1.1 (fun h => hx.2 (h ▸ ha.1))
    have hxb : x < b := lt_of_le_of_ne hx.1.2 (fun h => hx.2 (h.symm ▸ hb.1))
    obtain ⟨g, h, _⟩ := exists_gap hE ha.1 hb.1 hax hxb hx.2
    exact mem_iUnion.mpr ⟨g, h⟩
  · intro hx
    obtain ⟨g, hg⟩ := mem_iUnion.mp hx
    exact ⟨⟨(ha.2 g.left_mem).trans hg.1.le, hg.2.le.trans (hb.2 g.right_mem)⟩,
      Set.disjoint_left.mp g.disjoint hg⟩

/-- A single specified value and slope are realized by the corresponding line. -/
theorem exists_singleton_affine_jet (x y g : ℝ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ F x = y ∧ HasDerivAt F g x := by
  let F : ℝ → ℝ := fun t => y + (t - x) * g
  refine ⟨F, contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const), by simp [F], ?_⟩
  simpa [F] using (((hasDerivAt_id x).sub_const x).mul_const g).const_add y

end MathLibrary.Analysis.Whitney
