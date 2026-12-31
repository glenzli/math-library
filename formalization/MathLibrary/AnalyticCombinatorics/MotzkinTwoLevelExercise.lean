import MathLibrary.AnalyticCombinatorics.MotzkinJFraction

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries MotzkinStep
open scoped BigOperators
noncomputable section

/-- The two-level denominator of the actual finite J fraction. Math Workspace anchor: h-1be7c4c90c0b546e -/
def motzkinTwoLevelDenom {R:Type*} [CommRing R] (a b:ℕ→R) : PowerSeries R :=
  (1-C (a 0)*X)*(1-C (a 1)*X)-C (b 1)*X^2

/-- Exact numerator over the two-level polynomial denominator, using the
formal inverse whose constant term is one. Math Workspace anchor: h-1be7c4c90c0b546e -/
theorem motzkinJTwoLevel_rational {R:Type*} [CommRing R] (a b:ℕ→R) :
    motzkinJFinite a b 0 1 =
      (1-C (a 1)*X)*PowerSeries.invOfUnit (motzkinTwoLevelDenom a b) 1 := by
  let P:PowerSeries R:=1-C (a 0)*X
  let Q:PowerSeries R:=1-C (a 1)*X
  let B:PowerSeries R:=C (b 1)*X^2
  let D:PowerSeries R:=motzkinTwoLevelDenom a b
  let L:PowerSeries R:=P-B*PowerSeries.invOfUnit Q 1
  have hQ:PowerSeries.constantCoeff Q=(1:Rˣ):=by simp [Q]
  have hD:PowerSeries.constantCoeff D=(1:Rˣ):=by simp [D,motzkinTwoLevelDenom]
  have hL:PowerSeries.constantCoeff L=(1:Rˣ):=by simp [L,P,B]
  have hQL:PowerSeries.invOfUnit Q 1*Q=1:=PowerSeries.invOfUnit_mul Q 1 hQ
  have hLD:L*Q=D:=by
    change (P-B*PowerSeries.invOfUnit Q 1)*Q=P*Q-B
    rw [sub_mul,mul_assoc,hQL,mul_one]
  change PowerSeries.invOfUnit L 1=Q*PowerSeries.invOfUnit D 1
  calc
    _ = PowerSeries.invOfUnit L 1*(D*PowerSeries.invOfUnit D 1) := by
      rw [PowerSeries.mul_invOfUnit D 1 hD,mul_one]
    _ = (PowerSeries.invOfUnit L 1*L)*Q*PowerSeries.invOfUnit D 1 := by
      rw [←hLD]
      ac_rfl
    _ = _:=by rw [PowerSeries.invOfUnit_mul L 1 hL,one_mul]

/-- The finite fraction covers precisely the actual real combinatorial
words staying in the two levels zero and one. Math Workspace anchor: h-1be7c4c90c0b546e -/
theorem motzkinJTwoLevel_actual {R:Type*} [CommRing R] (a b:ℕ→R) (n:ℕ) :
    PowerSeries.coeff n (motzkinJFinite a b 0 1)=
      ∑ w∈(motzkinExcursions n).filter (fun w=>motzkinPeak 0 w≤1),
        motzkinWordWeight a b 0 w := by
  rw [motzkinJFinite_coeff]
  congr 1
  apply Finset.filter_congr
  intro w _
  omega

/-- Math Workspace anchor: h-1be7c4c90c0b546e -/
theorem motzkinJTwoLevel_first_three {R:Type*} [CommRing R]
    (a b:ℕ→R) (n:ℕ) (hn:n<4) :
    PowerSeries.coeff n (motzkinJFinite a b 0 1)=
      PowerSeries.coeff n (motzkinSeries a b 0) :=
  motzkinJFinite_stable a b 1 n (by omega)

/-- The removed length-four paths are exactly UUDD; their weights are
summed with no hypothesis that b₁ or b₂ is nonzero. Math Workspace anchor: h-1be7c4c90c0b546e -/
theorem motzkinJTwoLevel_four_error {R:Type*} [CommRing R] (a b:ℕ→R) :
    PowerSeries.coeff 4 (motzkinSeries a b 0)-
      PowerSeries.coeff 4 (motzkinJFinite a b 0 1)=b 1*b 2 := by
  rw [motzkinSeries_coeff,motzkinJFinite_coeff]
  unfold motzkinMoment
  have hf:=Finset.sum_filter_add_sum_filter_not (motzkinExcursions 4)
    (fun w=>motzkinPeak 0 w<2) (fun w=>motzkinWordWeight a b 0 w)
  have hbad: (∑ w∈(motzkinExcursions 4).filter (fun w=>¬motzkinPeak 0 w<2),
    motzkinWordWeight a b 0 w)=b 1*b 2:=by
    simpa only [not_lt,Nat.zero_add] using motzkinPeak_two_four_weight a b 0
  change (∑ w∈motzkinExcursions 4,motzkinWordWeight a b 0 w)-
    (∑ w∈(motzkinExcursions 4).filter (fun w=>motzkinPeak 0 w<2),
      motzkinWordWeight a b 0 w)=b 1*b 2
  rw [←hf,hbad,add_sub_cancel_left]

/-- Exact first possible error: coefficients zero through degree three;
degree four is b₁b₂, with actual nonzero leading term only when that
coefficient is nonzero. Math Workspace anchor: h-1be7c4c90c0b546e -/
theorem motzkinJTwoLevel_error_coeffs {R:Type*} [CommRing R] (a b:ℕ→R) :
    (∀ n<4,PowerSeries.coeff n (motzkinSeries a b 0-motzkinJFinite a b 0 1)=0) ∧
      PowerSeries.coeff 4 (motzkinSeries a b 0-motzkinJFinite a b 0 1)=b 1*b 2 := by
  constructor
  · intro n hn
    rw [map_sub,motzkinJTwoLevel_first_three a b n hn,sub_self]
  · rw [map_sub,motzkinJTwoLevel_four_error]

/-- Math Workspace anchor: h-1be7c4c90c0b546e -/
theorem motzkinJTwoLevel_error_nonzero_iff {R:Type*} [CommRing R] (a b:ℕ→R) :
    PowerSeries.coeff 4 (motzkinSeries a b 0-motzkinJFinite a b 0 1)≠0 ↔ b 1*b 2≠0 := by
  rw [(motzkinJTwoLevel_error_coeffs a b).2]

end
end MathLibrary.AnalyticCombinatorics
