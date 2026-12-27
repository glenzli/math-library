import MathLibrary.Topology.LengthSpaceMidpoints
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Proper abstract metric length spaces are geodesic

No application-specific structure is used: all curves are in arbitrary
metric spaces and the proof uses only compactness and distance identities.
-/

open Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MathLibrary.Topology.ProperLengthGeodesic

open CurveArclength LengthSpaceMidpoints BoundedContinuousFunction

variable {X : Type*} [MetricSpace X]

local notation "U" => Set.Icc (0:ℝ) 1
private def u0 : U := ⟨0,by norm_num⟩
private def u1 : U := ⟨1,by norm_num⟩

private theorem normalized_curve (hX : IsLengthSpace X) (x y : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : U →ᵇ X, f u0 = x ∧ f u1 = y ∧
      ∀ p q : U, dist (f p) (f q) ≤ (dist x y + ε) * dist p q := by
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  obtain ⟨γ, hc, hx, hy, hlen⟩ := hX x y ε hε
  have hf : BoundedVariationOn γ U := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen
  let L := (eVariationOn γ U).toReal
  let s := variationOnFromTo γ U 0
  let α := naturalParameterization γ U 0
  obtain ⟨hs, _, _, _, hfactor, hlip, _, _⟩ := cumulative_and_arclength h01 hf hc
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLbound : L ≤ dist x y + ε := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ dist x y + ε)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
  have hs0 : s 0 = 0 := variationOnFromTo.self _ _ _
  have hs1 : s 1 = L := hs 1 ⟨h01,le_rfl⟩
  have hαx : α 0 = x := by
    have h : α (s 0) = γ 0 := hfactor ⟨le_rfl,h01⟩
    rwa [hs0,hx] at h
  have hαy : α L = y := by
    have h : α (s 1) = γ 1 := hfactor ⟨h01,le_rfl⟩
    rwa [hs1,hy] at h
  let g (t : U) := α (L * (t:ℝ))
  have hm (t : U) : L * (t:ℝ) ∈ Icc 0 L :=
    ⟨mul_nonneg hL t.property.1, mul_le_of_le_one_right hL t.property.2⟩
  have hlip' : LipschitzOnWith 1 α (Icc 0 L) := hlip
  have hdist (p q : U) : dist (g p) (g q) ≤ (dist x y + ε) * dist p q := by
    have h := hlip'.dist_le_mul _ (hm p) _ (hm q)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hL] at h
    exact h.trans (mul_le_mul_of_nonneg_right hLbound (abs_nonneg _))
  have hLip : LipschitzWith (Real.toNNReal (dist x y + ε)) g := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ dist x y + ε)] using hdist p q
  let f : U →ᵇ X := BoundedContinuousFunction.mkOfCompact ⟨g, hLip.continuous⟩
  refine ⟨f, ?_, ?_, hdist⟩
  · change α (L * 0) = x
    simpa using hαx
  · change α (L * 1) = y
    simpa using hαy

/-- Math Workspace anchor: h-1544d326ca80a88f
The normalized actual unit-interval curve has distance exactly D|s-t|,
obtained through compactness of a bounded equicontinuous sequence. -/
theorem normalized_geodesic [ProperSpace X] (hX : IsLengthSpace X) (x y : X) :
    ∃ f : U → X, f u0 = x ∧ f u1 = y ∧
      ∀ p q : U, dist (f p) (f q) = dist x y * dist p q := by
  classical
  let D := dist x y
  have hD : 0 ≤ D := dist_nonneg
  have hpos (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
  choose f hfx hfy hdist using fun n : ℕ => normalized_curve hX x y (hpos n)
  have hsmall (n : ℕ) : (1:ℝ) / ((n:ℝ)+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hLip (n : ℕ) : LipschitzWith (Real.toNNReal (D+1)) (f n : U → X) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ D+1)]
    exact (hdist n p q).trans (mul_le_mul_of_nonneg_right (by linarith [hsmall n]) dist_nonneg)
  let A : Set (U →ᵇ X) := range f
  have hball (g : U →ᵇ X) (p : U) (hg : g ∈ A) : g p ∈ closedBall x (D+1) := by
    obtain ⟨n,rfl⟩ := hg
    rw [mem_closedBall, dist_comm, ← hfx n]
    have hh := (hLip n).dist_le_mul u0 p
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ D+1)] at hh
    have hd : dist u0 p ≤ 1 := by
      change dist (0:ℝ) (p:ℝ) ≤ 1
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg p.property.1]
      exact p.property.2
    exact hh.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (mul_one _))
  have hequi : Equicontinuous ((↑) : A → U → X) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ (Real.toNNReal (D+1))
    intro g
    obtain ⟨n,hn⟩ := g.property
    rw [← hn]
    exact hLip n
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) A hball hequi
  obtain ⟨g, _, k, hk, hconv⟩ := hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hp (p : U) : Tendsto (fun n => f (k n) p) atTop (𝓝 (g p)) :=
    (BoundedContinuousFunction.lipschitz_eval_const p).continuous.continuousAt.tendsto.comp hconv
  have hg0 : g u0 = x := tendsto_nhds_unique (hp u0)
    (tendsto_const_nhds.congr fun n => (hfx (k n)).symm)
  have hg1 : g u1 = y := tendsto_nhds_unique (hp u1)
    (tendsto_const_nhds.congr fun n => (hfy (k n)).symm)
  have hlim (p q : U) : dist (g p) (g q) ≤ D * dist p q := by
    have ht : Tendsto (fun n : ℕ => D + 1 / ((k n : ℝ)+1)) atTop (𝓝 D) := by
      have hc : Tendsto (fun _ : ℕ => D) atTop (𝓝 D) := tendsto_const_nhds
      have he : Tendsto (fun n : ℕ => 1 / ((k n : ℝ)+1)) atTop (𝓝 (0:ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop
      simpa only [add_zero] using hc.add he
    exact le_of_tendsto_of_tendsto' ((hp p).dist (hp q)) (ht.mul tendsto_const_nhds)
      (fun n => hdist (k n) p q)
  refine ⟨g, hg0, hg1, ?_⟩
  intro p q
  wlog hpq : (p:ℝ) ≤ q generalizing p q
  · rw [dist_comm p q, dist_comm (g p) (g q)]
    exact this q p (le_of_not_ge hpq)
  have h0 := hlim u0 p
  have h1 := hlim q u1
  have ht : dist x y ≤ dist x (g p) + (dist (g p) (g q) + dist (g q) y) :=
    (dist_triangle x (g p) y).trans (add_le_add_right (dist_triangle (g p) (g q) y) _)
  rw [hg0] at h0
  rw [hg1] at h1
  change dist x (g p) ≤ D * dist (0:ℝ) (p:ℝ) at h0
  change dist (g q) y ≤ D * dist (q:ℝ) (1:ℝ) at h1
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg p.property.1] at h0
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr q.property.2), neg_sub] at h1
  apply le_antisymm (hlim p q)
  change D * dist (p:ℝ) (q:ℝ) ≤ dist (g p) (g q)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub]
  change D ≤ _ at ht
  linarith

/-- Math Workspace anchor: h-1544d326ca80a88f
An arbitrary pair in a proper length space admits an actual isometric
interval parametrization with the prescribed endpoints. -/
theorem exists_geodesic [ProperSpace X] (hX : IsLengthSpace X) (x y : X) :
    ∃ α : Icc 0 (dist x y) → X,
      α ⟨0,le_rfl,dist_nonneg⟩ = x ∧ α ⟨dist x y,dist_nonneg,le_rfl⟩ = y ∧
      ∀ p q, dist (α p) (α q) = dist (p:ℝ) (q:ℝ) := by
  let D := dist x y
  by_cases hz : D = 0
  · have hxy : x = y := dist_eq_zero.mp hz
    refine ⟨fun _ => x, rfl, hxy, ?_⟩
    intro p q
    have hz' : dist x y = 0 := hz
    have hp : (p:ℝ) = 0 := le_antisymm (by simpa only [hz'] using p.property.2) p.property.1
    have hq : (q:ℝ) = 0 := le_antisymm (by simpa only [hz'] using q.property.2) q.property.1
    simp [hp,hq]
  · have hD : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
    obtain ⟨f,hf0,hf1,hf⟩ := normalized_geodesic hX x y
    let h (t : Icc 0 D) : U :=
      ⟨(t:ℝ)/D, div_nonneg t.property.1 hD.le, (div_le_one hD).mpr t.property.2⟩
    refine ⟨f ∘ h, ?_, ?_, ?_⟩
    · have he : h ⟨0,le_rfl,hD.le⟩ = u0 := by apply Subtype.ext; simp [h,u0]
      exact (congrArg f he).trans hf0
    · have he : h ⟨D,hD.le,le_rfl⟩ = u1 := by apply Subtype.ext; simp [h,u1,hz]
      exact (congrArg f he).trans hf1
    · intro p q
      have he := hf (h p) (h q)
      change dist (f (h p)) (f (h q)) = D * dist ((p:ℝ)/D) ((q:ℝ)/D) at he
      change dist (f (h p)) (f (h q)) = dist (p:ℝ) (q:ℝ)
      rw [he, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hD]
      field_simp

end MathLibrary.Topology.ProperLengthGeodesic
