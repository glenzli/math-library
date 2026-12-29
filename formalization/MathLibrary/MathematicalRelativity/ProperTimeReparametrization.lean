import MathLibrary.MathematicalRelativity.ProperTimeRestriction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Interval.Set.Image
import Mathlib.Order.Interval.Set.Monotone

/-! # Positive piecewise changes of parameter preserve proper time -/

namespace MathLibrary.MathematicalRelativity

open Function MeasureTheory Set
open scoped BigOperators Interval Topology

noncomputable section

private theorem append_timelike {γ : ℝ → MinkowskiPlane} {a m b : ℝ}
    (hl : IsPiecewiseFutureTimelike γ a m) (hr : IsPiecewiseFutureTimelike γ m b) :
    IsPiecewiseFutureTimelike γ a b := by
  obtain ⟨ham, hcl, ⟨p⟩⟩ := hl
  obtain ⟨hmb, hcr, ⟨q⟩⟩ := hr
  have hC : ContinuousOn γ (Icc a b) := by
    simpa only [Icc_union_Icc_eq_Icc ham.le hmb.le] using
      hcl.union_of_isClosed hcr isClosed_Icc isClosed_Icc
  let point (i : ℕ) := if i ≤ p.size then p.point i else q.point (i - p.size)
  have hleft (i : ℕ) (hi : i ≤ p.size) : point i = p.point i := if_pos hi
  have hright (i : ℕ) (hi : p.size ≤ i) : point i = q.point (i - p.size) := by
    rcases hi.eq_or_lt with he | hlt
    · subst i
      simp [point, p.last, q.first]
    · exact if_neg (not_le_of_gt hlt)
  have hpiece (i : ℕ) (hi : i < p.size + q.size) :
      point i < point (i + 1) ∧
      ContDiffOn ℝ 1 γ (Icc (point i) (point (i + 1))) ∧
      ∀ s ∈ Ioo (point i) (point (i + 1)),
        IsFutureTimelike (derivWithin γ (Icc (point i) (point (i + 1))) s) := by
    by_cases h : i < p.size
    · rw [hleft i h.le, hleft (i + 1) (Nat.succ_le_of_lt h)]
      exact ⟨p.ordered i h, p.smooth i h, p.future i h⟩
    · have hge : p.size ≤ i := Nat.le_of_not_gt h
      have hindex : i - p.size < q.size := by omega
      have hnext : i + 1 - p.size = i - p.size + 1 := by omega
      rw [hright i hge, hright (i + 1) (by omega), hnext]
      exact ⟨q.ordered _ hindex, q.smooth _ hindex, q.future _ hindex⟩
  exact ⟨ham.trans hmb, hC, ⟨{
    size := p.size + q.size
    point := point
    first := (hleft 0 (Nat.zero_le _)).trans p.first
    last := by
      simpa only [Nat.add_sub_cancel_left, q.last] using
        hright (p.size + q.size) (Nat.le_add_right p.size q.size)
    ordered := fun i hi => (hpiece i hi).1
    smooth := fun i hi => (hpiece i hi).2.1
    future := fun i hi => (hpiece i hi).2.2
  }⟩⟩

private theorem density_integrable_subinterval {γ : ℝ → MinkowskiPlane} {a b l u : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) (hl : a ≤ l) (hlu : l < u) (hu : u ≤ b) :
    IntervalIntegrable (fun s => properTimeDensity (deriv γ s)) volume l u := by
  obtain ⟨p⟩ := (hγ.restrict hl hlu hu).2.2
  exact intervalIntegrable_properTimeDensity p

private theorem positive_scale_isFutureTimelike {r : ℝ} {v : MinkowskiPlane}
    (hr : 0 < r) (hv : IsFutureTimelike v) : IsFutureTimelike (r • v) := by
  change |r * v.2| < r * v.1
  rw [abs_mul, abs_of_pos hr]
  exact mul_lt_mul_of_pos_left hv hr

private theorem properTimeDensity_smul_nonneg (v : MinkowskiPlane) {r : ℝ} (hr : 0 ≤ r) :
    properTimeDensity (r • v) = r * properTimeDensity v := by
  simp only [properTimeDensity, quadraticForm_apply]
  change Real.sqrt ((r * v.1) ^ 2 - (r * v.2) ^ 2) = r * Real.sqrt (v.1 ^ 2 - v.2 ^ 2)
  rw [show (r * v.1) ^ 2 - (r * v.2) ^ 2 = r ^ 2 * (v.1 ^ 2 - v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

private theorem partition_point_bounds {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (p : TimelikePartition γ a b) {i : ℕ} (hi : i ≤ p.size) : p.point i ∈ Icc a b := by
  have hm : MonotoneOn p.point (Iic p.size) :=
    (strictMonoOn_Iic_of_lt_succ p.ordered).monotoneOn
  have hleft : p.point 0 ≤ p.point i := hm (mem_Iic.mpr (Nat.zero_le _)) hi (Nat.zero_le _)
  have hright : p.point i ≤ p.point p.size := hm hi (mem_Iic.mpr (le_refl _)) hi
  simpa only [mem_Icc, p.first, p.last] using And.intro hleft hright

private theorem lifted_partition {φ : ℝ → ℝ} {c d : ℝ} {n : ℕ} {u : ℕ → ℝ}
    (hcd : c < d) (hφ : ContinuousOn φ (Icc c d)) (hfirst : u 0 = c) (hlast : u n = d)
    (hord : ∀ i < n, u i < u (i + 1))
    (hsmooth : ∀ i < n, ContDiffOn ℝ 1 φ (Icc (u i) (u (i + 1))))
    (hpos : ∀ i < n, ∀ s ∈ Ioo (u i) (u (i + 1)), 0 < deriv φ s) :
    IsPiecewiseFutureTimelike (fun s => (φ s, 0)) c d := by
  refine ⟨hcd, hφ.prodMk continuousOn_const, ⟨{
    size := n
    point := u
    first := hfirst
    last := hlast
    ordered := hord
    smooth := fun i hi => (hsmooth i hi).prodMk contDiffOn_const
    future := ?_
  }⟩⟩
  intro i hi s hs
  have hd : HasDerivAt φ (deriv φ s) s :=
    (((hsmooth i hi).differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
  have hpair := (hd.prodMk (hasDerivAt_const s (0 : ℝ))).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (hord i hi) s (Ioo_subset_Icc_self hs))
  rw [hpair]
  simpa [IsFutureTimelike] using hpos i hi s hs

private theorem reparametrize_smooth_segment {γ : ℝ → MinkowskiPlane} {φ : ℝ → ℝ}
    {a b c d : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) (hγC : ContDiffOn ℝ 1 γ (Icc a b))
    (hγfuture : ∀ s ∈ Ioo a b, IsFutureTimelike (derivWithin γ (Icc a b) s))
    (hφ : IsPiecewiseFutureTimelike (fun s => (φ s, 0)) c d)
    (ha : φ c = a) (hb : φ d = b) :
    IsPiecewiseFutureTimelike (γ ∘ φ) c d ∧ properTime (γ ∘ φ) c d = properTime γ a b := by
  obtain ⟨q⟩ := hφ.2.2
  have hmono : StrictMonoOn φ (Icc c d) := coordinateTime_strictMonoOn hφ
  have hφC : ContinuousOn φ (Icc c d) := hφ.2.1.fst
  have hφmaps : MapsTo φ (Icc c d) (Icc a b) := by
    simpa only [ha, hb] using hmono.monotoneOn.mapsTo_Icc
  have hφmapsOpen : MapsTo φ (Ioo c d) (Ioo a b) := by
    simpa only [ha, hb] using hmono.mapsTo_Ioo
  have hinc (i : ℕ) (hi : i < q.size) :
      Icc (q.point i) (q.point (i + 1)) ⊆ Icc c d :=
    Icc_subset_Icc (partition_point_bounds q hi.le).1
      (partition_point_bounds q (Nat.succ_le_of_lt hi)).2
  have hincOpen (i : ℕ) (hi : i < q.size) :
      Ioo (q.point i) (q.point (i + 1)) ⊆ Ioo c d :=
    Ioo_subset_Ioo (partition_point_bounds q hi.le).1
      (partition_point_bounds q (Nat.succ_le_of_lt hi)).2
  have hφder (i : ℕ) (hi : i < q.size) {s : ℝ} (hs : s ∈ Ioo (q.point i) (q.point (i + 1))) :
      HasDerivAt φ (deriv φ s) s ∧ 0 < deriv φ s := by
    let w := derivWithin (fun r => ((φ r, 0) : MinkowskiPlane))
      (Icc (q.point i) (q.point (i + 1))) s
    have hdiff := (q.smooth i hi).differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)
    have hwd : HasDerivAt (fun r => ((φ r, 0) : MinkowskiPlane)) w s :=
      hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hd : HasDerivAt φ w.1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hwd
    have hfuture : |w.2| < w.1 := q.future i hi s hs
    rw [hd.deriv]
    exact ⟨hd, (abs_nonneg _).trans_lt hfuture⟩
  have hvelocity (i : ℕ) (hi : i < q.size) {s : ℝ}
      (hs : s ∈ Ioo (q.point i) (q.point (i + 1))) :
      HasDerivAt (γ ∘ φ) (deriv φ s • deriv γ (φ s)) s ∧
      IsFutureTimelike (deriv γ (φ s)) := by
    have hs' := hφmapsOpen (hincOpen i hi hs)
    have hn := Icc_mem_nhds hs'.1 hs'.2
    have hγd : HasDerivAt γ (deriv γ (φ s)) (φ s) :=
      ((hγC.differentiableOn one_ne_zero _ (Ioo_subset_Icc_self hs')).differentiableAt
        hn).hasDerivAt
    refine ⟨hγd.scomp s (hφder i hi hs).1, ?_⟩
    simpa only [derivWithin_of_mem_nhds hn] using hγfuture _ hs'
  let composed : TimelikePartition (γ ∘ φ) c d := {
    size := q.size
    point := q.point
    first := q.first
    last := q.last
    ordered := q.ordered
    smooth := fun i hi => hγC.comp (q.smooth i hi).fst (fun _ hs => hφmaps (hinc i hi hs))
    future := by
      intro i hi s hs
      rw [(hvelocity i hi hs).1.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (q.ordered i hi) s (Ioo_subset_Icc_self hs))]
      exact positive_scale_isFutureTimelike (hφder i hi hs).2 (hvelocity i hi hs).2
  }
  have hcomp : IsPiecewiseFutureTimelike (γ ∘ φ) c d :=
    ⟨hφ.1, hγC.continuousOn.comp hφC hφmaps, ⟨composed⟩⟩
  let g := fun s => properTimeDensity (deriv γ s)
  let G := fun s => properTimeDensity (deriv (γ ∘ φ) s)
  have hsegment (i : ℕ) (hi : i < q.size) :
      (∫ s in (q.point i)..(q.point (i + 1)), G s) =
        ∫ s in (φ (q.point i))..(φ (q.point (i + 1))), g s := by
    let l := q.point i
    let u := q.point (i + 1)
    have hlu : l < u := q.ordered i hi
    have hderiv {s : ℝ} (hs : s ∈ Ioo l u) : HasDerivAt φ (deriv φ s) s ∧ 0 < deriv φ s :=
      hφder i hi hs
    have hc : ContinuousOn φ (uIcc l u) := by
      rw [uIcc_of_le hlu.le]
      exact hφC.mono (hinc i hi)
    have hderiv' {s : ℝ} (hs : s ∈ Ioo (min l u) (max l u)) :
        HasDerivAt φ (deriv φ s) s ∧ 0 ≤ deriv φ s := by
      have hs' : s ∈ Ioo l u := by rwa [min_eq_left hlu.le, max_eq_right hlu.le] at hs
      exact ⟨(hderiv hs').1, (hderiv hs').2.le⟩
    have heq : G =ᵐ[volume.restrict (uIoc l u)] fun s => g (φ s) * deriv φ s := by
      rw [uIoc_of_le hlu.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      change properTimeDensity (deriv (γ ∘ φ) s) = properTimeDensity (deriv γ (φ s)) * deriv φ s
      rw [(hvelocity i hi hs).1.deriv, properTimeDensity_smul_nonneg _ (hderiv hs).2.le, mul_comm]
    exact (intervalIntegral.integral_congr_ae_restrict heq).trans
      (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hc
        (fun _ hs => (hderiv' hs).1) (fun _ hs => (hderiv' hs).2))
  have hGint (i : ℕ) (hi : i < q.size) : IntervalIntegrable G volume (q.point i) (q.point (i + 1)) :=
    density_integrable_subinterval hcomp (partition_point_bounds q hi.le).1 (q.ordered i hi)
      (partition_point_bounds q (Nat.succ_le_of_lt hi)).2
  have hgInt (i : ℕ) (hi : i < q.size) :
      IntervalIntegrable g volume (φ (q.point i)) (φ (q.point (i + 1))) := by
    have hl := partition_point_bounds q hi.le
    have hu := partition_point_bounds q (Nat.succ_le_of_lt hi)
    exact density_integrable_subinterval hγ (hφmaps hl).1
      (hmono hl hu (q.ordered i hi)) (hφmaps hu).2
  refine ⟨hcomp, ?_⟩
  calc
    properTime (γ ∘ φ) c d = ∑ i ∈ Finset.range q.size, ∫ s in (q.point i)..(q.point (i + 1)), G s := by
      simpa only [properTime, G, q.first, q.last] using
        (intervalIntegral.sum_integral_adjacent_intervals hGint).symm
    _ = ∑ i ∈ Finset.range q.size, ∫ s in (φ (q.point i))..(φ (q.point (i + 1))), g s :=
      Finset.sum_congr rfl fun i hi => hsegment i (Finset.mem_range.mp hi)
    _ = properTime γ a b := by
      simpa only [properTime, g, q.first, q.last, ha, hb] using
        intervalIntegral.sum_integral_adjacent_intervals (a := fun i => φ (q.point i)) hgInt

/-- Every continuous strictly increasing bijection with a finite piecewise (C^1)
partition and strictly positive interior derivatives preserves admissibility and proper time.
No positivity condition is imposed at partition endpoints.
Math Workspace anchor: h-9aaa490b5e650987 -/
theorem properTime_reparametrization {γ : ℝ → MinkowskiPlane} {φ : ℝ → ℝ} {a b c d : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b) (hcd : c < d)
    (hC : ContinuousOn φ (Icc c d)) (hm : StrictMonoOn φ (Icc c d))
    (hb : BijOn φ (Icc c d) (Icc a b))
    {n : ℕ} {u : ℕ → ℝ} (hfirst : u 0 = c) (hlast : u n = d)
    (hord : ∀ i < n, u i < u (i + 1))
    (hsmooth : ∀ i < n, ContDiffOn ℝ 1 φ (Icc (u i) (u (i + 1))))
    (hpos : ∀ i < n, ∀ s ∈ Ioo (u i) (u (i + 1)), 0 < deriv φ s) :
    IsPiecewiseFutureTimelike (γ ∘ φ) c d ∧ properTime (γ ∘ φ) c d = properTime γ a b := by
  have hφ := lifted_partition hcd hC hfirst hlast hord hsmooth hpos
  have hc : c ∈ Icc c d := left_mem_Icc.mpr hcd.le
  have hd : d ∈ Icc c d := right_mem_Icc.mpr hcd.le
  have hφc : φ c = a := by
    obtain ⟨s, hs, he⟩ := hb.surjOn (left_mem_Icc.mpr hγ.1.le)
    exact le_antisymm ((hm.monotoneOn hc hs hs.1).trans_eq he) (hb.mapsTo hc).1
  have hφd : φ d = b := by
    obtain ⟨s, hs, he⟩ := hb.surjOn (right_mem_Icc.mpr hγ.1.le)
    exact le_antisymm (hb.mapsTo hd).2 (he.symm.trans_le (hm.monotoneOn hs hd hs.2))
  obtain ⟨p⟩ := hγ.2.2
  let v := fun i => invFunOn φ (Icc c d) (p.point i)
  have hvin (i : ℕ) (hi : i ≤ p.size) : v i ∈ Icc c d :=
    invFunOn_mem (hb.surjOn (partition_point_bounds p hi))
  have hvEq (i : ℕ) (hi : i ≤ p.size) : φ (v i) = p.point i :=
    hb.surjOn.rightInvOn_invFunOn (partition_point_bounds p hi)
  have hvfirst : v 0 = c :=
    hb.injOn (hvin 0 (Nat.zero_le _)) hc ((hvEq 0 (Nat.zero_le _)).trans (p.first.trans hφc.symm))
  have hvlast : v p.size = d :=
    hb.injOn (hvin p.size le_rfl) hd ((hvEq p.size le_rfl).trans (p.last.trans hφd.symm))
  have hvlt (i : ℕ) (hi : i < p.size) : v i < v (i + 1) := by
    apply (hm.lt_iff_lt (hvin i hi.le) (hvin (i + 1) (Nat.succ_le_of_lt hi))).mp
    rw [hvEq i hi.le, hvEq (i + 1) (Nat.succ_le_of_lt hi)]
    exact p.ordered i hi
  have hstep (i : ℕ) (hi : i < p.size) :
      IsPiecewiseFutureTimelike (γ ∘ φ) (v i) (v (i + 1)) ∧
      properTime (γ ∘ φ) (v i) (v (i + 1)) = properTime γ (p.point i) (p.point (i + 1)) := by
    have hseq := Nat.succ_le_of_lt hi
    have hγi := hγ.restrict (partition_point_bounds p hi.le).1 (p.ordered i hi)
      (partition_point_bounds p hseq).2
    have hφi := hφ.restrict (hvin i hi.le).1 (hvlt i hi) (hvin (i + 1) hseq).2
    exact reparametrize_smooth_segment hγi (p.smooth i hi) (p.future i hi) hφi
      (hvEq i hi.le) (hvEq (i + 1) hseq)
  have hprefix (i : ℕ) (hi : i < p.size) : IsPiecewiseFutureTimelike (γ ∘ φ) (v 0) (v (i + 1)) := by
    induction i with
    | zero => exact (hstep 0 hi).1
    | succ i ih => exact append_timelike (ih (Nat.lt_of_succ_lt hi)) (hstep (i + 1) hi).1
  have hpNonzero : p.size ≠ 0 := by
    intro he
    have hlast := p.last
    rw [he, p.first] at hlast
    exact hγ.1.ne hlast
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpNonzero
  have hcomp : IsPiecewiseFutureTimelike (γ ∘ φ) c d := by
    have hvFollow : v (k + 1) = d := (congrArg v hk.symm).trans hvlast
    simpa only [hvfirst, hvFollow] using hprefix k (by omega)
  have hInt (i : ℕ) (hi : i < p.size) :
      IntervalIntegrable (fun s => properTimeDensity (deriv (γ ∘ φ) s)) volume (v i) (v (i + 1)) := by
    obtain ⟨q⟩ := (hstep i hi).1.2.2
    exact intervalIntegrable_properTimeDensity q
  have hBaseInt (i : ℕ) (hi : i < p.size) :
      IntervalIntegrable (fun s => properTimeDensity (deriv γ s)) volume (p.point i) (p.point (i + 1)) :=
    density_integrable_subinterval hγ (partition_point_bounds p hi.le).1 (p.ordered i hi)
      (partition_point_bounds p (Nat.succ_le_of_lt hi)).2
  refine ⟨hcomp, ?_⟩
  calc
    properTime (γ ∘ φ) c d = ∑ i ∈ Finset.range p.size, properTime (γ ∘ φ) (v i) (v (i + 1)) := by
      simpa only [properTime, hvfirst, hvlast] using
        (intervalIntegral.sum_integral_adjacent_intervals hInt).symm
    _ = ∑ i ∈ Finset.range p.size, properTime γ (p.point i) (p.point (i + 1)) :=
      Finset.sum_congr rfl fun i hi => (hstep i (Finset.mem_range.mp hi)).2
    _ = properTime γ a b := by
      simpa only [properTime, p.first, p.last] using
        intervalIntegral.sum_integral_adjacent_intervals hBaseInt

end

end MathLibrary.MathematicalRelativity
