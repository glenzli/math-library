import MathLibrary.ComplexAnalysis.RoucheThreeDisks
import Mathlib.Data.Set.Card.Arithmetic

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Function Classical
open scoped Topology BigOperators ENat
noncomputable section

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
def diskCubicMap (z : ℂ) : ℂ := z^3*(2+z)

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
def diskCubicFiber (w : ℂ) : Set ℂ := {z∈ball (0:ℂ) 1 | diskCubicMap z=w}

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
def diskCubicShift (w z : ℂ) : ℂ := diskCubicMap z-w

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_entire : Differentiable ℂ diskCubicMap := by unfold diskCubicMap; fun_prop

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_zero_iff (z : ℂ) :
    diskCubicMap z=0 ↔ z=0 ∨ z= -2 := by
  unfold diskCubicMap
  rw [mul_eq_zero,pow_eq_zero_iff (by decide : (3:ℕ)≠0)]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (by linear_combination h)
  · rintro (rfl|rfl) <;> simp

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_origin_order : analyticOrderAt diskCubicMap 0=3 := by
  apply (diskCubicMap_entire.analyticAt 0).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun z=>2+z,by fun_prop,by norm_num,?_⟩
  filter_upwards [] with z
  simp [diskCubicMap,smul_eq_mul]

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_boundary_bound {z : ℂ} (hz : z∈sphere (0:ℂ) 1) : 1≤‖diskCubicMap z‖ := by
  have hn : ‖z‖=1 := by simpa [dist_zero_right] using mem_sphere.mp hz
  have hh := norm_sub_norm_le (2:ℂ) (-z)
  rw [Complex.norm_two,norm_neg,hn,sub_neg_eq_add] at hh
  rw [diskCubicMap,norm_mul,norm_pow,hn,one_pow,one_mul]
  linarith

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_deriv (z : ℂ) : deriv diskCubicMap z=z^2*(6+4*z) := by
  unfold diskCubicMap
  have hh := ((hasDerivAt_id z).pow 3).mul ((hasDerivAt_id z).const_add (2:ℂ))
  convert hh.deriv using 1
  simp [id_eq]
  ring

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_zero_fiber :
    diskCubicFiber 0={0} ∧ actualDiskOrderSum diskCubicMap 1=3 := by
  classical
  have hset : diskCubicFiber 0={0} := by
    ext z
    constructor
    · rintro ⟨hz,hz0⟩
      rcases (diskCubicMap_zero_iff z).mp hz0 with he|he
      · exact mem_singleton_iff.mpr he
      · subst z
        norm_num [mem_ball_zero_iff] at hz
    · intro hz
      have he : z=0 := mem_singleton_iff.mp hz
      subst z
      exact ⟨mem_ball_self one_pos,by simp [diskCubicMap]⟩
  refine ⟨hset,?_⟩
  unfold actualDiskOrderSum
  have hsup : (fun z : ℂ=>if ‖z‖<1 ∧ diskCubicMap z=0 then (analyticOrderNatAt diskCubicMap z:ℤ) else 0).support⊆({0}:Finset ℂ) := by
    intro z hz
    by_contra hnot
    apply hz
    change (if ‖z‖<1 ∧ diskCubicMap z=0 then (analyticOrderNatAt diskCubicMap z:ℤ) else 0)=0
    rw [if_neg]
    intro he
    have hz' : z∈diskCubicFiber 0 := ⟨mem_ball_zero_iff.mpr he.1,he.2⟩
    rw [hset] at hz'
    exact hnot (by simpa using hz')
  rw [finsum_eq_sum_of_support_subset _ hsup]
  have hfinite : analyticOrderAt diskCubicMap 0≠⊤ := by rw [diskCubicMap_origin_order]; simp
  have hn := Nat.cast_analyticOrderNatAt hfinite
  rw [diskCubicMap_origin_order] at hn
  have hn' : analyticOrderNatAt diskCubicMap 0=3 := by exact_mod_cast hn
  simp [diskCubicMap,hn']

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_fiber_count {w : ℂ} (hw : ‖w‖<1) :
    (∀ z∈sphere (0:ℂ) 1, diskCubicMap z≠w) ∧ (diskCubicFiber w).Finite ∧
    (∑ᶠ z, if z∈diskCubicFiber w then (analyticOrderNatAt (diskCubicShift w) z:ℤ) else 0)=3 := by
  let g : ℂ→ℂ := fun _=> -w
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hs : ∀ z∈sphere (0:ℂ) 1, ‖g z‖<‖diskCubicMap z‖ := by
    intro z hz
    change ‖-w‖<_
    rw [norm_neg]
    exact hw.trans_le (diskCubicMap_boundary_bound hz)
  obtain ⟨hbound,_,hfin,hcnt⟩ := rouche_disk_actual_zero_count isOpen_univ
    diskCubicMap_entire.differentiableOn hg.differentiableOn zero_lt_one (subset_univ _) hs
  have he : diskCubicMap+g=diskCubicShift w := by funext z; simp [g,diskCubicShift,Pi.add_apply,sub_eq_add_neg]
  rw [he] at hbound hfin hcnt
  have hzero : ∀ z, diskCubicShift w z=0 ↔ diskCubicMap z=w := fun z=>sub_eq_zero
  refine ⟨fun z hz hh => (hbound z hz).2 ((hzero z).mpr hh),?_,?_⟩
  · simpa [diskCubicFiber,hzero] using hfin
  · have hh := diskCubicMap_zero_fiber.2
    unfold actualDiskOrderSum at hh
    simp only [← mem_ball_zero_iff] at hh
    refine (finsum_congr (g:=fun z=>if z∈ball (0:ℂ) 1 ∧ diskCubicShift w z=0 then (analyticOrderNatAt (diskCubicShift w) z:ℤ) else 0) ?_).trans (hcnt.trans hh)
    intro z
    change (if z∈diskCubicFiber w then (analyticOrderNatAt (diskCubicShift w) z:ℤ) else 0) = (if z∈ball (0:ℂ) 1 ∧ diskCubicShift w z=0 then (analyticOrderNatAt (diskCubicShift w) z:ℤ) else 0)
    have he : z∈diskCubicFiber w ↔ z∈ball (0:ℂ) 1 ∧ diskCubicShift w z=0 := by simp [diskCubicFiber,hzero]
    by_cases hz : z∈diskCubicFiber w
    · rw [if_pos hz,if_pos (he.mp hz)]
    · rw [if_neg hz,if_neg (mt he.mpr hz)]

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_nonzero_fiber_simple {w z : ℂ} (hw : w≠0) (hz : z∈diskCubicFiber w) :
    analyticOrderAt (diskCubicShift w) z=1 := by
  have hz0 : z≠0 := by
    intro he
    have h := hz.2
    rw [he] at h
    simp [diskCubicMap] at h
    exact hw h.symm
  have hnorm : ‖z‖<1 := mem_ball_zero_iff.mp hz.1
  have hother : 6+4*z≠0 := by
    intro he
    have he' : z= -(3/2) := by linear_combination (1/4:ℂ)*he
    rw [he'] at hnorm
    norm_num [norm_div,Complex.norm_ofNat] at hnorm
  have hshift : Differentiable ℂ (diskCubicShift w) := diskCubicMap_entire.sub_const _
  have hd : deriv (diskCubicShift w) z=deriv diskCubicMap z :=
    ((diskCubicMap_entire z).hasDerivAt.sub_const w).deriv
  refine (hshift.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_eq_zero.mpr hz.2) ?_
  rw [hd,diskCubicMap_deriv]
  exact mul_ne_zero (pow_ne_zero _ hz0) hother

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_three_distinct_iff {w : ℂ} (hw : ‖w‖<1) :
    (diskCubicFiber w).ncard=3 ↔ w≠0 := by
  classical
  constructor
  · intro h hw0
    subst w
    rw [diskCubicMap_zero_fiber.1] at h
    simp at h
  · intro hw0
    obtain ⟨_,hfin,hcount⟩ := diskCubicMap_fiber_count hw
    let S := hfin.toFinset
    have hsup : (fun z : ℂ=>if z∈diskCubicFiber w then (analyticOrderNatAt (diskCubicShift w) z:ℤ) else 0).support⊆S := by
      intro z hz
      apply (Set.Finite.mem_toFinset hfin).mpr
      by_contra hn
      apply hz
      change (if z∈diskCubicFiber w then (analyticOrderNatAt (diskCubicShift w) z:ℤ) else 0)=0
      simp [hn]
    rw [finsum_eq_sum_of_support_subset _ hsup] at hcount
    have he (z : ℂ) (hz : z∈S) : (if z∈diskCubicFiber w then (analyticOrderNatAt (diskCubicShift w) z:ℤ) else 0)=1 := by
      have hz' := (Set.Finite.mem_toFinset hfin).mp hz
      rw [if_pos hz']
      have ho := diskCubicMap_nonzero_fiber_simple hw0 hz'
      have hfinite : analyticOrderAt (diskCubicShift w) z≠⊤ := by rw [ho]; simp
      have hn := Nat.cast_analyticOrderNatAt hfinite
      rw [ho] at hn
      exact_mod_cast hn
    have hsum := Finset.sum_congr (rfl : S=S) he
    rw [hcount] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hh : S.card=3 := by exact_mod_cast hsum.symm
    simpa [S,Set.ncard_eq_toFinset_card _ hfin] using hh

/-- Math Workspace anchor: h-ff24fa72176a3392 -/
theorem diskCubicMap_boundary_example :
    ‖(-1:ℂ)‖=1 ∧ (-1:ℂ)∈sphere (0:ℂ) 1 ∧ diskCubicMap (-1)= -1 := by
  norm_num [mem_sphere,dist_zero_right,diskCubicMap]

end
end MathLibrary.ComplexAnalysis
