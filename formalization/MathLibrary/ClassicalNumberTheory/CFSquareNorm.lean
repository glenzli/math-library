import MathLibrary.ClassicalNumberTheory.PeriodicCFQuadratic

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

/-- Actual continuants and previous pair are integral, including the initial
previous pair (1,0), with the exact two coefficient comparisons from the tail.
Math Workspace anchor: h-f58f4b3f8a50d8ef -/
theorem sqrt_cf_integer_coefficient_relations (D : ℕ) (hD : ¬IsSquare D) (n : ℕ) :
    let g := GenContFract.of (Real.sqrt (D:ℝ))
    let P := (sqrtCFState D (n+1)).1
    let Q := (sqrtCFState D (n+1)).2
    ∃ p q r s : ℤ, g.nums n=(p:ℝ) ∧ g.dens n=(q:ℝ) ∧
      g.contsAux n=⟨(r:ℝ),(s:ℝ)⟩ ∧ 0<q ∧
      (D:ℤ)*q=P*p+Q*r ∧ p=P*q+Q*s := by
  dsimp only
  let α := Real.sqrt (D:ℝ)
  let g := GenContFract.of α
  let P := (sqrtCFState D (n+1)).1
  let Q := (sqrtCFState D (n+1)).2
  let t := cfCompleteQuotient α (n+1)
  have hi : Irrational α := irrational_sqrt_natCast_iff.mpr hD
  obtain ⟨p,q,hp,hq,_,hqpos,_⟩ := cf_convergent_in_lowest_terms hi n
  have hprev : ∃ r s : ℤ, g.contsAux n=⟨(r:ℝ),(s:ℝ)⟩ := by
    cases n with
    | zero => exact ⟨1,0,by simp [g,zeroth_contAux_eq_one_zero]⟩
    | succ k =>
      obtain ⟨r,s,hr,hs,_,_,_⟩ := cf_convergent_in_lowest_terms hi k
      refine ⟨r,s,?_⟩
      rw [←hr,←hs,num_eq_conts_a,den_eq_conts_b,nth_cont_eq_succ_nth_contAux]
  obtain ⟨r,s,hrs⟩ := hprev
  obtain ⟨hQ,_,ht⟩ := sqrtCFState_exact D hD (n+1)
  have hQr : (Q:ℝ)≠0 := by exact_mod_cast hQ
  have hquot : (Q:ℝ)*t=α+(P:ℝ) := by
    change t=(α+(P:ℝ))/(Q:ℝ) at ht
    rw [ht]
    field_simp
  have htail := cf_tail_value hi n
  change α=(g.nums n*t+(g.contsAux n).a)/(g.dens n*t+(g.contsAux n).b) at htail
  rw [hp,hq,hrs] at htail
  change α=((p:ℝ)*t+(r:ℝ))/((q:ℝ)*t+(s:ℝ)) at htail
  have hden : (q:ℝ)*t+(s:ℝ)≠0 := by
    intro hz
    rw [hz,div_zero] at htail
    exact hi.ne_zero htail
  have hcross := (eq_div_iff hden).mp htail
  have hsquare : α^2=(D:ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have hlinear : (((q*P+s*Q-p:ℤ):ℝ))*α+(((q*(D:ℤ)-p*P-r*Q:ℤ):ℝ))=0 := by
    push_cast
    linear_combination (Q:ℝ)*hcross-(α*(q:ℝ)-(p:ℝ))*hquot-(q:ℝ)*hsquare
  obtain ⟨h1,h2⟩ := irrational_no_integer_linear α hi (q*P+s*Q-p) (q*(D:ℤ)-p*P-r*Q) hlinear
  refine ⟨p,q,r,s,hp,hq,hrs,hqpos,?_,?_⟩
  · linear_combination h2
  · linear_combination -h1

/-- Exact integer identity (20.1) for the actual square-root convergent and
the actual integer state at the next positive index.
Math Workspace anchor: h-f58f4b3f8a50d8ef -/
theorem sqrt_cf_convergent_square_norm (D : ℕ) (hD : ¬IsSquare D) (n : ℕ) :
    let g := GenContFract.of (Real.sqrt (D:ℝ))
    ∃ p q : ℤ, g.nums n=(p:ℝ) ∧ g.dens n=(q:ℝ) ∧ 0<q ∧
      p^2-(D:ℤ)*q^2=(-1:ℤ)^(n+1)*(sqrtCFState D (n+1)).2 := by
  dsimp only
  obtain ⟨p,q,r,s,hp,hq,hrs,hqpos,h1,h2⟩ := sqrt_cf_integer_coefficient_relations D hD n
  have hi : Irrational (Real.sqrt (D:ℝ)) := irrational_sqrt_natCast_iff.mpr hD
  have hd := cf_current_previous_determinant hi n
  dsimp only at hd
  rw [hp,hq,hrs] at hd
  change (p:ℝ)*(s:ℝ)-(r:ℝ)*(q:ℝ)=(-1:ℝ)^(n+1) at hd
  have hdint : p*s-r*q=(-1:ℤ)^(n+1) := by exact_mod_cast hd
  refine ⟨p,q,hp,hq,hqpos,?_⟩
  linear_combination p*h2-q*h1+(sqrtCFState D (n+1)).2*hdint

end MathLibrary.ClassicalNumberTheory
