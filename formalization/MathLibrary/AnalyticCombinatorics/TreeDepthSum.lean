import MathLibrary.AnalyticCombinatorics.TreeDistanceTwoPairs

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries
open scoped Classical
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-cc106c8dde645893 -/
@[implicit_reducible, local instance] noncomputable def depthPointedFintype (n : ℕ) : Fintype (DoublyPointedTree (Fin n)) := by
  unfold DoublyPointedTree RootedLabelledTree
  infer_instance

/-- Math Workspace anchor: h-cc106c8dde645893 -/
def pointedDepth {V : Type} (t : DoublyPointedTree V) : ℕ :=
  actualTreeDistance t.1.1 t.1.2 t.2

/-- Math Workspace anchor: h-cc106c8dde645893 -/
def totalPointedDepth (n : ℕ) : ℕ :=
  ∑ t : DoublyPointedTree (Fin n), pointedDepth t

/-- Math Workspace anchor: h-cc106c8dde645893 -/
def totalPointedDepthEGF : PowerSeries ℚ := countEGF totalPointedDepth

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem pointedDepth_weight_partition (n : ℕ) (t : DoublyPointedTree (Fin n)) :
    pointedDepth t=∑ d∈range (n+1),d*(if pointedDepth t=d then 1 else 0) := by
  have h := actualTreeDistance_le n t.1.1 t.1.2 t.2
  change pointedDepth t≤n-1 at h
  rw [Finset.sum_eq_single (pointedDepth t)]
  · simp
  · intro d hd hne
    simp [hne.symm]
  · intro hbad
    exact False.elim (hbad (mem_range.mpr (by omega)))

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem totalPointedDepth_partition (n : ℕ) :
    totalPointedDepth n=∑ d∈range (n+1),d*Nat.card (DoublyPointedDistance (Fin n) d) := by
  unfold totalPointedDepth
  conv_lhs => arg 2; ext t; rw [pointedDepth_weight_partition n t]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [←mul_sum,sum_boole]
  congr 1
  letI : Fintype (DoublyPointedDistance (Fin n) d) := by
    unfold DoublyPointedDistance
    infer_instance
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun t : DoublyPointedTree (Fin n) => pointedDepth t=d)).symm

/-- Math Workspace anchor: h-cc106c8dde645893 -/
def markedDepthDerivative : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.derivative (PowerSeries ℚ) markedTreeDistanceSeries


set_option backward.isDefEq.respectTransparency false in
/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem markedDepthDerivative_rational :
    (1-PowerSeries.X*PowerSeries.C rootedTreeEGF)^2*markedDepthDerivative =
      PowerSeries.C (rootedTreeEGF^2) := by
  let D := PowerSeries.derivative (PowerSeries ℚ)
  have h : D ((1-PowerSeries.X*PowerSeries.C rootedTreeEGF)*markedTreeDistanceSeries)
      = D (PowerSeries.C rootedTreeEGF) := congrArg D markedTreeDistanceSeries_geometric
  dsimp only [D] at h
  simp only [Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,
    PowerSeries.derivative_X,PowerSeries.derivative_C] at h
  change (1-PowerSeries.X*PowerSeries.C rootedTreeEGF)*PowerSeries.derivative (PowerSeries ℚ) markedTreeDistanceSeries +
    markedTreeDistanceSeries*(0-(PowerSeries.X*0+PowerSeries.C rootedTreeEGF*1))=0 at h
  simp only [mul_zero,zero_add,mul_one,zero_sub] at h
  have h' : (1-PowerSeries.X*PowerSeries.C rootedTreeEGF)*markedDepthDerivative =
      PowerSeries.C rootedTreeEGF*markedTreeDistanceSeries := by
    unfold markedDepthDerivative
    linear_combination h
  calc
    _ = (1-PowerSeries.X*PowerSeries.C rootedTreeEGF)*
        ((1-PowerSeries.X*PowerSeries.C rootedTreeEGF)*markedDepthDerivative) := by ring
    _ = PowerSeries.C rootedTreeEGF*((1-PowerSeries.X*PowerSeries.C rootedTreeEGF)*markedTreeDistanceSeries) := by rw [h']; ring
    _ = _ := by rw [markedTreeDistanceSeries_geometric,←map_mul,pow_two]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem markedDepthDerivative_coeff (d n : ℕ) :
    coeff n (coeff d markedDepthDerivative)=((d+1:ℕ):ℚ)*coeff n (rootedTreeEGF^(d+2)) := by
  rw [markedDepthDerivative,PowerSeries.coeff_derivative,markedTreeDistanceSeries,coeff_mk]
  have he : ((d:PowerSeries ℚ)+1)=PowerSeries.C ((d+1:ℕ):ℚ) := by
    push_cast
    simp
  rw [he,coeff_mul_C]
  ring

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem markedDepthDerivative_finite (d n : ℕ) (h : n≤d) :
    coeff n (coeff d markedDepthDerivative)=0 := by
  rw [markedDepthDerivative_coeff,show coeff n (rootedTreeEGF^(d+2))=0 from egf_pow_coeff_zero rootedTreeClass rootedTreeClass_zero (by omega : n<d+2)]
  ring

/-- Math Workspace anchor: h-cc106c8dde645893 -/
def markedDepthAtOne : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ∑ d∈range n, coeff n (coeff d markedDepthDerivative))

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem markedDepthAtOne_coeff (n : ℕ) :
    coeff n markedDepthAtOne=∑ d∈range n, ((d+1:ℕ):ℚ)*coeff n (rootedTreeEGF^(d+2)) := by
  simp_rw [markedDepthAtOne,coeff_mk,markedDepthDerivative_coeff]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem totalPointedDepthEGF_coeff (n : ℕ) :
    coeff n totalPointedDepthEGF=∑ d∈range (n+1), (d:ℚ)*coeff n (rootedTreeEGF^(d+1)) := by
  rw [totalPointedDepthEGF,countEGF_coeff,totalPointedDepth_partition,Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro d hd
  rw [Nat.cast_mul,mul_div_assoc,distancePointed_egf_coeff]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem totalPointedDepthEGF_derivative_at_one :
    totalPointedDepthEGF=markedDepthAtOne := by
  apply PowerSeries.ext
  intro n
  rw [totalPointedDepthEGF_coeff,markedDepthAtOne_coeff,sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
def depthOuterSeries : PowerSeries ℚ :=
  PowerSeries.X^2 * PowerSeries.derivative ℚ geometricOuter

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem depthOuterSeries_coeff (k : ℕ) :
    coeff k depthOuterSeries = ((k-1:ℕ):ℚ) := by
  rw [depthOuterSeries,coeff_X_pow_mul']
  split
  · rw [PowerSeries.coeff_derivative,geometricOuter,coeff_mk,one_mul]
    push_cast [Nat.cast_sub (by omega : 2≤k),Nat.cast_sub (by omega : 1≤k)]
    ring
  · have hk : k-1=0 := by omega
    rw [hk,Nat.cast_zero]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem depthOuterSeries_subst :
    depthOuterSeries.subst rootedTreeEGF = markedDepthAtOne := by
  have hs : PowerSeries.HasSubst rootedTreeEGF :=
    PowerSeries.HasSubst.of_constantCoeff_zero rootedTreeEGF_constant
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_subst' hs,markedDepthAtOne_coeff]
  simp_rw [depthOuterSeries_coeff,smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset (s:=range (n+2)) _ (by
    intro k hk
    simp only [Finset.mem_coe,Finset.mem_range]
    by_contra h
    exact hk (by dsimp only; rw [show coeff n (rootedTreeEGF^k)=0 from egf_pow_coeff_zero rootedTreeClass rootedTreeClass_zero (by omega : n<k),mul_zero]))]
  rw [sum_range_succ',sum_range_succ']
  norm_num

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem geometricOuter_derivative_identity :
    (1-PowerSeries.X)^2*PowerSeries.derivative ℚ geometricOuter=1 := by
  have h := congrArg (PowerSeries.derivative ℚ) geometricOuter_inv_identity
  rw [Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,PowerSeries.derivative_X,
    zero_sub,smul_eq_mul,smul_eq_mul] at h
  have h' : (1-PowerSeries.X)*PowerSeries.derivative ℚ geometricOuter=geometricOuter := by
    linear_combination h
  calc
    _ = (1-PowerSeries.X)*((1-PowerSeries.X)*PowerSeries.derivative ℚ geometricOuter) := by ring
    _ = _ := by rw [h',mul_comm,geometricOuter_inv_identity]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem depthOuterSeries_identity :
    (1-PowerSeries.X)^2*depthOuterSeries=PowerSeries.X^2 := by
  unfold depthOuterSeries
  calc
    _ = PowerSeries.X^2*((1-PowerSeries.X)^2*PowerSeries.derivative ℚ geometricOuter) := by ring
    _ = _ := by rw [geometricOuter_derivative_identity,mul_one]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem totalPointedDepthEGF_closed :
    totalPointedDepthEGF=rootedTreeEGF^2*(1-rootedTreeEGF)⁻¹^2 := by
  have hs : PowerSeries.HasSubst rootedTreeEGF :=
    PowerSeries.HasSubst.of_constantCoeff_zero rootedTreeEGF_constant
  let S : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := PowerSeries.substAlgHom hs
  have h := congrArg S depthOuterSeries_identity
  simp only [map_mul,map_sub,map_one,map_pow] at h
  rw [show S PowerSeries.X=rootedTreeEGF from PowerSeries.substAlgHom_X hs] at h
  have he : S depthOuterSeries=totalPointedDepthEGF := by
    dsimp only [S]
    rw [PowerSeries.coe_substAlgHom,depthOuterSeries_subst,totalPointedDepthEGF_derivative_at_one]
  rw [he] at h
  have hcn : (1-rootedTreeEGF).constantCoeff≠0 := by simp [rootedTreeEGF_constant]
  have hi := PowerSeries.mul_inv_cancel (1-rootedTreeEGF) hcn
  calc
    totalPointedDepthEGF=totalPointedDepthEGF*((1-rootedTreeEGF)*(1-rootedTreeEGF)⁻¹)^2 := by rw [hi,one_pow,mul_one]
    _ = ((1-rootedTreeEGF)^2*totalPointedDepthEGF)*(1-rootedTreeEGF)⁻¹^2 := by ring
    _ = _ := by rw [h]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem rootedTree_initial_four_coeff :
    coeff 1 rootedTreeEGF=1 ∧ coeff 2 rootedTreeEGF=1 ∧
      coeff 3 rootedTreeEGF=3/2 ∧ coeff 4 rootedTreeEGF=8/3 := by
  have h (n : ℕ) (hn : 1≤n) := rootedPathPower_coeff n 1 (by omega) (by omega) hn
  simp only [pow_one] at h
  rw [h 1 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega)]
  norm_num [Nat.factorial]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem pointedDepth_four_coeff_contributions :
    coeff 4 (rootedTreeEGF^2)=4 ∧
      2*coeff 4 (rootedTreeEGF^3)=6 ∧
      3*coeff 4 (rootedTreeEGF^4)=3 := by
  rw [rootedPathPower_coeff 4 2 (by omega) (by omega) (by omega),
    rootedPathPower_coeff 4 3 (by omega) (by omega) (by omega),
    rootedPathPower_coeff 4 4 (by omega) (by omega) (by omega)]
  norm_num [Nat.factorial]

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem totalPointedDepthEGF_four : coeff 4 totalPointedDepthEGF=13 := by
  obtain ⟨h2,h3,h4⟩ := pointedDepth_four_coeff_contributions
  have h5 : coeff 4 (rootedTreeEGF^5)=0 :=
    egf_pow_coeff_zero rootedTreeClass rootedTreeClass_zero (by omega)
  rw [totalPointedDepthEGF_derivative_at_one,markedDepthAtOne_coeff]
  norm_num [sum_range_succ,h2,h5]
  linarith

/-- Math Workspace anchor: h-cc106c8dde645893 -/
theorem totalPointedDepth_four : totalPointedDepth 4=312 := by
  have h := totalPointedDepthEGF_four
  rw [totalPointedDepthEGF,countEGF_coeff] at h
  norm_num [Nat.factorial] at h
  exact_mod_cast (show (totalPointedDepth 4:ℚ)=312 by linarith)

end
end MathLibrary.AnalyticCombinatorics
