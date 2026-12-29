import MathLibrary.NetworkFlow.CostCertificates
import MathLibrary.NetworkFlow.IncidenceUnimodularity
import Mathlib.Analysis.Convex.Extreme

namespace MathLibrary.NetworkFlow.Network.IntegerConstraintExample

/-- The vertices p and q are false and true; each arc is indexed by its tail.

Math Workspace anchor: h-d81ea61403bc4148 -/
def twoArcNetwork : Network Bool Bool where
  tail := id
  head := Bool.not

private theorem divergence_false (f : Bool → ℝ) :
    twoArcNetwork.divergence f false = f false - f true := by
  simp [twoArcNetwork, divergence, outflow, inflow]

private theorem divergence_true (f : Bool → ℝ) :
    twoArcNetwork.divergence f true = f true - f false := by
  simp [twoArcNetwork, divergence, outflow, inflow]

/-- The two-arc flow polytope after imposing the additional integer inequality.

Math Workspace anchor: h-d81ea61403bc4148 -/
def feasible (f : Bool → ℝ) : Prop :=
  twoArcNetwork.FeasibleDemandFlow (fun _ => 0) (fun _ => 1) (fun _ => 0) f ∧
    f false + f true ≤ 1

/-- The full feasible real interval, with both arc values equal.

Math Workspace anchor: h-d81ea61403bc4148 -/
theorem feasible_iff (f : Bool → ℝ) :
    feasible f ↔ f false = f true ∧ 0 ≤ f false ∧ f false ≤ 1 / 2 := by
  constructor
  · intro ⟨⟨hb, hd⟩, hsum⟩
    have heq : f false = f true := sub_eq_zero.mp (divergence_false f ▸ hd false)
    exact ⟨heq, (hb false).1, by linarith⟩
  · intro ⟨heq, h0, hhalf⟩
    refine ⟨⟨?_, ?_⟩, by linarith⟩
    · intro e
      cases e <;> constructor <;> linarith
    · intro v
      cases v <;> simp [divergence_false, divergence_true, heq]

/-- The greatest real value of the p-to-q flow is one half, attained on both arcs.

Math Workspace anchor: h-d81ea61403bc4148 -/
theorem real_maximum :
    IsGreatest {x : ℝ | ∃ f : Bool → ℝ, feasible f ∧ f false = x} (1 / 2) := by
  refine ⟨⟨fun _ => 1 / 2, (feasible_iff _).2 ⟨rfl, by norm_num, le_rfl⟩, rfl⟩, ?_⟩
  rintro x ⟨f, hf, rfl⟩
  exact ((feasible_iff f).1 hf).2.2

/-- The additional inequality leaves the all-zero flow as the only integer flow.

Math Workspace anchor: h-d81ea61403bc4148 -/
theorem integer_feasible_iff (f : Bool → ℤ) :
    feasible (fun e => (f e : ℝ)) ↔ f = 0 := by
  constructor
  · intro hf
    obtain ⟨heq, h0, hhi⟩ := (feasible_iff _).1 hf
    have hne : f false < 1 := by
      exact_mod_cast (show (f false : ℝ) < 1 by linarith)
    have hlo : 0 ≤ f false := by exact_mod_cast h0
    have heq' : f false = f true := by exact_mod_cast heq
    funext e
    cases e <;> change f _ = 0 <;> omega
  · rintro rfl
    apply (feasible_iff _).2
    norm_num

/-- The greatest p-to-q value subject to integer arc values is zero.

Math Workspace anchor: h-d81ea61403bc4148 -/
theorem integer_maximum :
    IsGreatest {x : ℤ | ∃ f : Bool → ℤ, feasible (fun e => (f e : ℝ)) ∧ f false = x} 0 := by
  refine ⟨⟨0, (integer_feasible_iff 0).2 rfl, rfl⟩, ?_⟩
  rintro x ⟨f, hf, rfl⟩
  rw [(integer_feasible_iff f).1 hf]
  exact le_rfl

/-- The one-half endpoint is a vertex in the actual space of two-arc flows.

Math Workspace anchor: h-d81ea61403bc4148 -/
theorem half_flow_is_extreme :
    (fun _ : Bool => (1 / 2 : ℝ)) ∈ {f | feasible f}.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨(feasible_iff _).2 ⟨rfl, by norm_num, le_rfl⟩, ?_⟩
  intro f hf g hg hsegment
  obtain ⟨a, b, ha, hb, hab, hf_g⟩ := hsegment
  obtain ⟨hf_eq, _, hf_max⟩ := (feasible_iff f).1 hf
  obtain ⟨_, _, hg_max⟩ := (feasible_iff g).1 hg
  have havg : a * f false + b * g false = 1 / 2 := congrFun hf_g false
  have hprod_nonneg : 0 ≤ b * (1 / 2 - g false) := mul_nonneg hb.le (sub_nonneg.mpr hg_max)
  have hf_half : f false = 1 / 2 := by
    by_contra hne
    have hprod_pos := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hf_max hne))
    nlinarith
  funext e
  cases e
  · exact hf_half
  · exact hf_eq.symm.trans hf_half

/-- All coefficients of the network bounds and the added sum row, in integer coordinates.

Math Workspace anchor: h-d81ea61403bc4148 -/
def extendedMatrix : Matrix (((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) ⊕ Unit) Bool ℤ :=
  Matrix.fromRows twoArcNetwork.boundedIncidenceMatrix (fun _ _ => 1)

/-- Choose the positive divergence row at p and the new sum row.

Math Workspace anchor: h-d81ea61403bc4148 -/
def tightRows : Matrix (Fin 2) (Fin 2) ℤ :=
  extendedMatrix.submatrix ![Sum.inl (Sum.inl (Sum.inl false)), Sum.inr ()] ![false, true]

/-- Math Workspace anchor: h-d81ea61403bc4148 -/
theorem tightRows_entries : tightRows = !![1, -1; 1, 1] := by decide

/-- Both chosen inequalities are tight at the one-half flow.

Math Workspace anchor: h-d81ea61403bc4148 -/
theorem half_flow_tight :
    twoArcNetwork.divergence (fun _ => 1 / 2) false = 0 ∧
      (1 / 2 : ℝ) + 1 / 2 = 1 := by
  norm_num [divergence_false]

/-- This actual minor has determinant two.

Math Workspace anchor: h-d81ea61403bc4148 -/
theorem tightRows_det : tightRows.det = 2 := by
  norm_num [tightRows_entries, Matrix.det_fin_two]

/-- Math Workspace anchor: h-d81ea61403bc4148 -/
theorem extendedMatrix_not_isTotallyUnimodular : ¬extendedMatrix.IsTotallyUnimodular := by
  intro h
  obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff _).mp h 2
    ![Sum.inl (Sum.inl (Sum.inl false)), Sum.inr ()] ![false, true]
  change (s : ℤ) = tightRows.det at hs
  rw [tightRows_det] at hs
  cases s <;> norm_num at hs

end MathLibrary.NetworkFlow.Network.IntegerConstraintExample
