import MathLibrary.AnalyticCombinatorics.BoundedDyckSineSpectrum
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter
open scoped Classical Topology
noncomputable section

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSineCount_pos (h n : ℕ) (hh:1≤h) :
    0<(boundedDyckCount n h:ℝ) := by
  rw [boundedDyckSine_main_remainder n h hh]
  have hW:=wallSineWeight_pos h 0
  have hB:=wallSineBase_first_pos h hh
  have hR : 0≤∑ j∈wallSineInnerModes h,wallSineWeight h j*(wallSineBase h j)^n:=by
    apply Finset.sum_nonneg
    intro j _
    have hj:=wallSineWeight_pos h j
    unfold wallSineBase
    positivity
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hW) (pow_pos hB _)) hR

/-- True normalized count converges to one, using the previously
verified quantitative fixed-height spectral error. Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_normalized_limit (h : ℕ) (hh:1≤h) :
    Tendsto (fun n : ℕ=>(boundedDyckCount n h:ℝ)/
      ((2*wallSineWeight h 0)*(wallSineBase h 0)^n)) atTop (𝓝 1) := by
  obtain ⟨ρ,C,hρ0,hρ1,_,herr⟩:=boundedDyckSine_relative_error h hh
  apply tendsto_iff_dist_tendsto_zero.2
  have ht : Tendsto (fun n : ℕ=>C*ρ^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
  apply squeeze_zero (fun n=>dist_nonneg) _ ht
  intro n
  rw [Real.dist_eq]
  exact herr n

/-- Actual ratio of successive bounded-path counts, with a true
fixed-height limit rather than a conclusion about a model sequence. Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_ratio_limit (h : ℕ) (hh:2≤h) :
    Tendsto (fun n : ℕ=>(boundedDyckCount (n+1) h:ℝ)/(boundedDyckCount n h:ℝ))
      atTop (𝓝 (4*Real.cos (Real.pi/((h:ℝ)+2))^2)) := by
  let W:=2*wallSineWeight h 0
  let B:=wallSineBase h 0
  let f:ℕ→ℝ:=fun n=>(boundedDyckCount n h:ℝ)/(W*B^n)
  have hb : 0<B:=wallSineBase_first_pos h (by omega)
  have hw : 0<W:=by unfold W; have hk:=wallSineWeight_pos h 0; positivity
  have hf : Tendsto f atTop (𝓝 1):=boundedDyckSine_normalized_limit h (by omega)
  have hs : Tendsto (fun n=>f (n+1)) atTop (𝓝 1):=hf.comp (tendsto_add_atTop_nat 1)
  have he : (fun n : ℕ=>(boundedDyckCount (n+1) h:ℝ)/(boundedDyckCount n h:ℝ))=
      (fun n=>B*f (n+1)/f n):=by
    funext n
    have hd:=boundedDyckSineCount_pos h n (by omega)
    unfold f
    rw [pow_succ]
    field_simp
  rw [he,←wallSine_base_factor h]
  change Tendsto (fun n : ℕ=>B*f (n+1)/f n) atTop (𝓝 B)
  simpa using ((tendsto_const_nhds (x:=B)).mul hs).div hf (one_ne_zero' ℝ)

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h2_base_first :
    wallSineBase 2 0=2 := by
  rw [wallSine_base_factor]
  norm_num [Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h2_base_middle :
    wallSineBase 2 (1:Fin 3)=0 := by
  have he : wallSineTheta 2 (1:Fin 3)=Real.pi/2:=by unfold wallSineTheta; norm_num; ring
  unfold wallSineBase wallSineEigenvalue
  rw [he,Real.cos_pi_div_two]
  norm_num

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h2_base_last :
    wallSineBase 2 (Fin.last 2)=2 := by rw [wallSineBase_last,boundedDyckSine_h2_base_first]

/-- At h=2 the middle eigenvalue vanishes, with zero to a positive
power, and the remaining two terms have the common base two. Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h2_middle_contribution (n : ℕ) (hn:1≤n) :
    wallSineWeight 2 (1:Fin 3)*(wallSineBase 2 (1:Fin 3))^n=0 := by
  rw [boundedDyckSine_h2_base_middle,zero_pow (by omega),mul_zero]

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h2_ratio_exact (n : ℕ) (hn:1≤n) :
    (boundedDyckCount (n+1) 2:ℝ)/(boundedDyckCount n 2:ℝ)=2 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [boundedDyckCount_two_cap (n+1),boundedDyckCount_two_cap n]
    simp only [Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    field_simp
    push_cast
    rfl

/-- The correct two squared endpoint eigenvalues at height three. Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h3_base_first :
    wallSineBase 3 0=(3+Real.sqrt 5)/2 := by
  rw [wallSine_base_factor]
  norm_num [Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h3_cos_middle :
    Real.cos (2*Real.pi/5)=(Real.sqrt 5-1)/4 := by
  rw [show 2*Real.pi/5=2*(Real.pi/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h3_base_middle_one :
    wallSineBase 3 (1:Fin 4)=(3-Real.sqrt 5)/2 := by
  have he : wallSineTheta 3 (1:Fin 4)=2*Real.pi/5:=by unfold wallSineTheta; norm_num; ring
  unfold wallSineBase wallSineEigenvalue
  rw [he,boundedDyckSine_h3_cos_middle]
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h3_base_middle_two :
    wallSineBase 3 (2:Fin 4)=(3-Real.sqrt 5)/2 := by
  have he : wallSineTheta 3 (2:Fin 4)=Real.pi-2*Real.pi/5:=by unfold wallSineTheta; norm_num; ring
  unfold wallSineBase wallSineEigenvalue
  rw [he,Real.cos_pi_sub,boundedDyckSine_h3_cos_middle]
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h3_base_last :
    wallSineBase 3 (Fin.last 3)=(3+Real.sqrt 5)/2 := by
  rw [wallSineBase_last,boundedDyckSine_h3_base_first]

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h3_inner_modes :
    wallSineInnerModes 3=({(1:Fin 4),2}:Finset (Fin 4)) := by
  ext j
  rw [wallSineInnerModes_mem]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h0,h3⟩
    have hv0:j.val≠0:=fun h=>h0 (Fin.ext h)
    have hv3:j.val≠3:=fun h=>h3 (Fin.ext h)
    have hv:j.val=1 ∨ j.val=2:=by omega
    rcases hv with h|h
    · exact .inl (Fin.ext h)
    · exact .inr (Fin.ext h)
  · rintro (rfl|rfl) <;> decide

/-- Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h3_decay_ratio :
    0<(3-Real.sqrt 5)/(3+Real.sqrt 5) ∧
      (3-Real.sqrt 5)/(3+Real.sqrt 5)<1 := by
  have hp : 0<Real.sqrt 5:=Real.sqrt_pos.2 (by norm_num)
  have hsq:=Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have hs : Real.sqrt 5<3:=by nlinarith
  have hden : 0<3+Real.sqrt 5:=by positivity
  exact ⟨div_pos (by linarith) hden,(div_lt_one hden).2 (by linarith)⟩

/-- At height three the other two actual modes give exactly a
positive constant times the nth power of the source ratio. Math Workspace anchor: h-bef7b8bd0549816b -/
theorem boundedDyckSine_h3_exact_relative_error :
    ∃ C:ℝ,0<C ∧ ∀ n:ℕ,
      |(boundedDyckCount n 3:ℝ)/
        ((2*wallSineWeight 3 0)*(wallSineBase 3 0)^n)-1|=
      C*((3-Real.sqrt 5)/(3+Real.sqrt 5))^n := by
  let W:=2*wallSineWeight 3 0
  let B:=wallSineBase 3 0
  let b:ℝ:=(3-Real.sqrt 5)/2
  let K:=wallSineWeight 3 (1:Fin 4)+wallSineWeight 3 (2:Fin 4)
  have hW : 0<W:=by unfold W; have h:=wallSineWeight_pos 3 0; positivity
  have hB : 0<B:=wallSineBase_first_pos 3 (by norm_num)
  have hb : 0≤b:=by unfold b; rw [←boundedDyckSine_h3_base_middle_one]; unfold wallSineBase; positivity
  have hK : 0<K:=add_pos (wallSineWeight_pos 3 _) (wallSineWeight_pos 3 _)
  have hratio : b/B=(3-Real.sqrt 5)/(3+Real.sqrt 5):=by
    unfold b B
    rw [boundedDyckSine_h3_base_first]
    have hden : (3:ℝ)+Real.sqrt 5≠0:=by positivity
    field_simp
  refine ⟨K/W,div_pos hK hW,?_⟩
  intro n
  have he:=boundedDyckSine_main_remainder n 3 (by norm_num)
  rw [boundedDyckSine_h3_inner_modes,Finset.sum_insert (by decide),Finset.sum_singleton,
    boundedDyckSine_h3_base_middle_one,boundedDyckSine_h3_base_middle_two] at he
  have hD : (boundedDyckCount n 3:ℝ)=W*B^n+K*b^n:=by
    unfold W B K b
    rw [he]
    ring
  have hg : 0<W*B^n:=by positivity
  change |(boundedDyckCount n 3:ℝ)/(W*B^n)-1|=K/W*((3-Real.sqrt 5)/(3+Real.sqrt 5))^n
  have hx : (boundedDyckCount n 3:ℝ)/(W*B^n)-1=K*b^n/(W*B^n):=by
    rw [hD]
    field_simp
    ring
  rw [hx,abs_of_nonneg (by positivity)]
  calc
    _ = K/W*(b/B)^n := by
      rw [div_pow b B n]
      exact (div_mul_div_comm K W (b^n) (B^n)).symm
    _ = _ := by rw [hratio]

end
end MathLibrary.AnalyticCombinatorics
