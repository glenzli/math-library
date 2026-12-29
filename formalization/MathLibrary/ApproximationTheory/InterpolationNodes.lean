import MathLibrary.ApproximationTheory.LagrangeStability
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Quantitative interpolation-node stability
All constants refer to the actual Lebesgue function and actual interpolation
operators of the previous chapter. -/
namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter
open scoped BigOperators Topology
noncomputable section

private abbrev I (a b : ℝ) := Set.Icc a b

private def naturalNodes (n : ℕ) (j : Fin (n+1)) : ℝ := j.val

private theorem naturalNodes_inj (n : ℕ) : Function.Injective (naturalNodes n) := by
  intro i j h
  unfold naturalNodes at h
  exact Fin.ext (by exact_mod_cast h)

private def naturalIntervalNodes (n : ℕ) (j : Fin (n+1)) : I 0 (n:ℝ) :=
  ⟨naturalNodes n j,by
    unfold naturalNodes
    constructor
    · positivity
    · exact_mod_cast (show j.val≤n by omega)⟩

private theorem naturalIntervalNodes_inj (n : ℕ) : Function.Injective (naturalIntervalNodes n) := by
  intro i j h
  exact naturalNodes_inj n (congrArg Subtype.val h)

private theorem abs_nodal_eval_half (n : ℕ) :
    |(Lagrange.nodal Finset.univ (naturalNodes n)).eval (1/2)| =
    ((n.factorial:ℝ)/2)*∏ k∈Finset.range n, (1-1/(2*((k:ℝ)+1))) := by
  rw [Lagrange.eval_nodal,Finset.abs_prod]
  change ∏ j : Fin (n+1), |(1/2:ℝ)-(j.val:ℝ)|=_
  rw [Fin.prod_univ_eq_prod_range (fun k => |(1/2:ℝ)-(k:ℝ)|) (n+1),Finset.prod_range_succ']
  simp only [Nat.cast_zero,sub_zero,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  have h (k : ℕ) : |(1/2:ℝ)-((k+1:ℕ):ℝ)|=
      ((k:ℝ)+1)*(1-1/(2*((k:ℝ)+1))) := by
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) k])]
    field_simp
    ring
  simp_rw [h,Finset.prod_mul_distrib]
  have hp : ∏ k∈Finset.range n, ((k:ℝ)+1) = (n.factorial:ℝ) := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  rw [hp]
  ring

private theorem product_half_lower (n : ℕ) :
    1/(n+1:ℝ)≤∏ k∈Finset.range n, (1-1/(2*((k:ℝ)+1))) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have h : ((n:ℝ)+1)/(n+2)≤1-1/(2*((n:ℝ)+1)) := by
      have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
      field_simp
      nlinarith
    have hnon : 0≤1-1/(2*((n:ℝ)+1)) := (by positivity : 0≤((n:ℝ)+1)/(n+2)).trans h
    calc
      _ = (1/(n+1:ℝ))*(((n:ℝ)+1)/(n+2)) := by push_cast; field_simp; ring
      _ ≤ (1/(n+1:ℝ))*(1-1/(2*((n:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hnon

private theorem nodal_half_lower (n : ℕ) :
    (n.factorial:ℝ)/(2*(n+1))≤|(Lagrange.nodal Finset.univ (naturalNodes n)).eval (1/2)| := by
  rw [abs_nodal_eval_half]
  calc
    _ = ((n.factorial:ℝ)/2)*(1/(n+1:ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (product_half_lower n) (by positivity)

/-- The actual denominator product at an integer node has factorial
magnitude. It includes both endpoint cases. -/
private theorem natural_nodal_derivative_abs (n : ℕ) (j : Fin (n+1)) :
    |(Lagrange.nodal Finset.univ (naturalNodes n)).derivative.eval (naturalNodes n j)| =
      (j.val.factorial:ℝ)*((n-j.val).factorial:ℝ) := by
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),Lagrange.eval_nodal,Finset.abs_prod]
  let F : ℕ → ℝ := fun k => if k=j.val then 1 else |(j.val:ℝ)-(k:ℝ)|
  have hF : F j.val=1 := by simp [F]
  have he : ∏ i ∈ Finset.univ.erase j, |naturalNodes n j-naturalNodes n i|=
      ∏ k∈Finset.range (n+1), F k := by
    calc
      _ = ∏ i∈Finset.univ.erase j,F i.val := by
        apply Finset.prod_congr rfl
        intro i hi
        have hh : i.val≠j.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [F,hh,naturalNodes]
      _ = ∏ i : Fin (n+1),F i.val := by
        have hp := Finset.prod_erase_mul Finset.univ (fun i : Fin (n+1) => F i.val) (Finset.mem_univ j)
        change (∏ i∈Finset.univ.erase j,F i.val)*F j.val=∏ i : Fin (n+1),F i.val at hp
        rwa [hF,mul_one] at hp
      _ = _ := Fin.prod_univ_eq_prod_range F (n+1)
  rw [he]
  have hjn : j.val≤n := by omega
  conv_lhs => rw [show n+1=j.val+(n-j.val+1) by omega,Finset.prod_range_add]
  congr 1
  · calc
      _ = ∏ k∈Finset.range j.val, ((j.val-k:ℕ):ℝ) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkj := Finset.mem_range.mp hk
        have hR : (k:ℝ)≤(j.val:ℝ) := by exact_mod_cast hkj.le
        unfold F
        rw [if_neg (ne_of_lt hkj),abs_of_nonneg (sub_nonneg.mpr hR),Nat.cast_sub hkj.le]
      _ = ∏ k∈Finset.range j.val, (((j.val-1-k)+1:ℕ):ℝ) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hh := Finset.mem_range.mp hk
        congr 1
        omega
      _ = ∏ k∈Finset.range j.val, ((k+1:ℕ):ℝ) :=
        Finset.prod_range_reflect (fun k => ((k+1:ℕ):ℝ)) _
      _ = _ := by rw [← Finset.prod_natCast,Finset.prod_range_add_one_eq_factorial]
  · rw [Finset.prod_range_succ']
    change (∏ k∈Finset.range (n-j.val),F (j.val+(k+1)))*F j.val=_
    rw [hF,mul_one]
    calc
      _ = ∏ k∈Finset.range (n-j.val), ((k+1:ℕ):ℝ) := by
        apply Finset.prod_congr rfl
        intro k _
        unfold F
        rw [if_neg (by omega),abs_of_nonpos (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])]
        push_cast
        ring
      _ = _ := by rw [← Finset.prod_natCast,Finset.prod_range_add_one_eq_factorial]

private theorem half_not_node (n : ℕ) (j : Fin (n+1)) : (1/2:ℝ)≠naturalNodes n j := by
  unfold naturalNodes
  intro h
  rcases Nat.eq_zero_or_pos j.val with hz|hp
  · rw [hz] at h; norm_num at h
  · have hh : (1:ℝ)≤(j.val:ℝ) := by exact_mod_cast hp
    linarith

private theorem natural_basis_half (n : ℕ) (hn : 0<n) (j : Fin (n+1)) :
    ((n.choose j.val:ℕ):ℝ)/(2*(n:ℝ)*(n+1))≤
      |(Lagrange.basis Finset.univ (naturalNodes n) j).eval (1/2)| := by
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ j) (half_not_node n j),
      Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j),abs_mul,abs_mul,abs_inv,abs_inv,
      natural_nodal_derivative_abs]
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hj : (j.val:ℝ)≤n := by exact_mod_cast (show j.val≤n by omega)
  have hdist : |(1/2:ℝ)-naturalNodes n j|≤(n:ℝ) := by
    apply abs_le.mpr
    unfold naturalNodes
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j.val]
  have hdist0 : 0 < |(1/2:ℝ)-naturalNodes n j| := abs_pos.mpr (sub_ne_zero.mpr (half_not_node n j))
  have hD : 0<(j.val.factorial:ℝ)*((n-j.val).factorial:ℝ) := by positivity
  have h1 := nodal_half_lower n
  have h2 : (n:ℝ)⁻¹≤|(1/2:ℝ)-naturalNodes n j|⁻¹ :=
    inv_anti₀ hdist0 hdist
  have hchoose : ((n.choose j.val:ℕ):ℝ)*(j.val.factorial:ℝ)*((n-j.val).factorial:ℝ)=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show j.val≤n by omega)
  calc
    _ = ((n.factorial:ℝ)/(2*(n+1)))*(((j.val.factorial:ℝ)*((n-j.val).factorial:ℝ))⁻¹*(n:ℝ)⁻¹) := by
      field_simp
      nlinarith
    _ ≤ |(Lagrange.nodal Finset.univ (naturalNodes n)).eval (1/2)| *
        (((j.val.factorial:ℝ)*((n-j.val).factorial:ℝ))⁻¹*(n:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (by positivity)) (abs_nonneg _)

/-- Exact integer-interval lower bound, by evaluating the actual Lebesgue function
at the midpoint of its first cell. -/
theorem natural_nodes_lower (n : ℕ) (hn : 0<n) :
    (2:ℝ)^(n-1)/(n*(n+1))≤lebesgueConstant (naturalNodes n) 0 n := by
  have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  let t : I 0 (n:ℝ) := ⟨1/2,by constructor <;> linarith⟩
  have h := lebesgue_pointwise (naturalNodes n) t
  have hsum : ∑ j : Fin (n+1), ((n.choose j.val:ℕ):ℝ)/(2*(n:ℝ)*(n+1)) ≤
      lebesgueFunction (naturalNodes n) t := by
    change _≤∑ j, |(Lagrange.basis Finset.univ (naturalNodes n) j).eval (1/2)|
    exact Finset.sum_le_sum (fun j _ => natural_basis_half n hn j)
  have he : ∑ j : Fin (n+1), ((n.choose j.val:ℕ):ℝ)/(2*(n:ℝ)*(n+1)) =
      (2:ℝ)^(n-1)/(n*(n+1)) := by
    rw [← Finset.sum_div,Fin.sum_univ_eq_sum_range (fun k => ((n.choose k:ℕ):ℝ)) (n+1),← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    have hp : (2:ℝ)^n=2^(n-1)*2 := by conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    rw [hp]
    field_simp
  exact (he ▸ hsum).trans h

/-- The actual equally spaced nodes, including both endpoints when n≥1. -/
def equispacedNodes (a b : ℝ) (n : ℕ) (j : Fin (n+1)) : ℝ :=
  ((b-a)/n)*(j.val:ℝ)+a

private theorem equispacedNodes_mem (a b : ℝ) (hab : a<b) (n : ℕ) (hn : 0<n)
    (j : Fin (n+1)) : equispacedNodes a b n j∈I a b := by
  unfold equispacedNodes
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hk : 0<(b-a)/(n:ℝ) := div_pos (sub_pos.mpr hab) hnR
  have hj : (j.val:ℝ)≤n := by exact_mod_cast (show j.val≤n by omega)
  have he : (b-a)/(n:ℝ)*n=b-a := div_mul_cancel₀ _ (by positivity)
  constructor
  · linarith [mul_nonneg hk.le (Nat.cast_nonneg (α:=ℝ) j.val)]
  · linarith [mul_le_mul_of_nonneg_left hj hk.le]

private def equispacedIntervalNodes (a b : ℝ) (hab : a<b) (n : ℕ) (hn : 0<n)
    (j : Fin (n+1)) : I a b := ⟨equispacedNodes a b n j,equispacedNodes_mem a b hab n hn j⟩

private theorem equispaced_inj (a b : ℝ) (hab : a<b) (n : ℕ) (hn : 0<n) :
    Function.Injective (equispacedIntervalNodes a b hab n hn) := by
  intro i j h
  have hh := congrArg Subtype.val h
  change (b-a)/(n:ℝ)*(i.val:ℝ)+a=(b-a)/(n:ℝ)*(j.val:ℝ)+a at hh
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have he : (i.val:ℝ)=(j.val:ℝ) := mul_left_cancel₀ (div_pos (sub_pos.mpr hab) hnR).ne' (by linarith)
  exact Fin.ext (by exact_mod_cast he)

/-- Math Workspace anchor: h-ce30c129b44b72f8
Actual equispaced endpoint nodes in every nondegenerate interval have the
source's full exponential quantitative lower bound. -/
theorem equispaced_lebesgue_lower (a b : ℝ) (hab : a<b) (n : ℕ) (hn : 0<n) :
    (2:ℝ)^(n-1)/(n*(n+1))≤lebesgueConstant (equispacedNodes a b n) a b := by
  let k := (b-a)/(n:ℝ)
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hk : 0<k := div_pos (sub_pos.mpr hab) hnR
  have he : k*(n:ℝ)+a=b := by dsimp [k]; rw [div_mul_cancel₀ _ (by positivity)]; ring
  have hh := (affine_interpolation_invariance (a:=0) (b:=(n:ℝ)) (by positivity)
    (naturalIntervalNodes n) (k:=k) hk.ne' a 0 0 (by intro t; rfl)).1
  change lebesgueConstant (naturalNodes n) 0 n =
      lebesgueConstant (equispacedNodes a b n) (min (k*0+a) (k*n+a)) (max (k*0+a) (k*n+a)) at hh
  rw [mul_zero,zero_add,he,min_eq_left hab.le,max_eq_right hab.le] at hh
  rw [← hh]
  exact natural_nodes_lower n hn


/-- All positive degrees of the actual equally spaced interpolation operators,
indexed by k=n−1. -/
def equispacedOperator (a b : ℝ) (hab : a<b) (k : ℕ) :
    C(I a b,ℝ) →L[ℝ] C(I a b,ℝ) :=
  lagrangeOperator (equispacedIntervalNodes a b hab (k+1) (by omega))

private theorem equispaced_operator_lower (a b : ℝ) (hab : a<b) (k : ℕ) :
    (2:ℝ)^k/((k+1:ℝ)*(k+2))≤‖equispacedOperator a b hab k‖ := by
  have hh := (lebesgue_exact_operator_norm hab
    (equispacedIntervalNodes a b hab (k+1) (by omega))
    (equispaced_inj a b hab (k+1) (by omega))).2.2.1
  change ‖equispacedOperator a b hab k‖=lebesgueConstant (equispacedNodes a b (k+1)) a b at hh
  rw [hh]
  have h := equispaced_lebesgue_lower a b hab (k+1) (by omega)
  push_cast at h
  norm_num [Nat.add_sub_cancel,add_assoc] at h
  exact h

private theorem equispaced_operator_unbounded (a b : ℝ) (hab : a<b) :
    ∀ C : ℝ, ∃ k : ℕ, C<‖equispacedOperator a b hab k‖ := by
  intro C
  let D := max C 1
  have hD : 0<D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC : C≤D := le_max_left _ _
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : 1<(2:ℝ))
  have hEv : ∀ᶠ m : ℕ in atTop, (m:ℝ)^2/2^m<1/(4*D) :=
    hlim.eventually_lt_const (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEv
  let m := max N 1
  have hm : 1≤m := Nat.le_max_right _ _
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hmPos : 0<(m:ℝ) := by linarith
  have hmul := hN m (Nat.le_max_left _ _)
  have hh : (4*D)*((m:ℝ)^2)<(2:ℝ)^m := by
    have h := (div_lt_div_iff₀ (by positivity : 0<(2:ℝ)^m) (by positivity : 0<4*D)).mp hmul
    linarith
  have hpow : (2:ℝ)^m=(2:ℝ)^(m-1)*2 := by
    conv_lhs => rw [show m=m-1+1 by omega,pow_succ]
  have hDen : 0<(m:ℝ)*((m:ℝ)+1) := by positivity
  have hsmall : D<(2:ℝ)^(m-1)/((m:ℝ)*((m:ℝ)+1)) := by
    apply (lt_div_iff₀ hDen).mpr
    have hsq : (m:ℝ)*((m:ℝ)+1)≤2*(m:ℝ)^2 := by nlinarith [mul_nonneg hmPos.le (sub_nonneg.mpr hmR)]
    have hDsq := mul_le_mul_of_nonneg_left hsq hD.le
    rw [hpow] at hh
    linarith
  have hK : ((m-1:ℕ):ℝ)+1=(m:ℝ) := by rw [Nat.cast_sub hm]; norm_num
  have hOp := equispaced_operator_lower a b hab (m-1)
  have hK2 : ((m-1:ℕ):ℝ)+2=(m:ℝ)+1 := by linarith
  rw [hK,hK2] at hOp
  exact ⟨m-1,(hC.trans_lt hsmall).trans_le hOp⟩

/-- Math Workspace anchor: h-c6e18d7e5d48f420
One continuous function has unbounded actual equally spaced interpolation
norms, not merely a family of data vectors varying with degree. -/
theorem equispaced_divergent_function (a b : ℝ) (hab : a<b) :
    ∃ f : C(I a b,ℝ), ∀ C : ℝ, ∃ k : ℕ, C<‖equispacedOperator a b hab k f‖ := by
  by_contra! h
  obtain ⟨C,hC⟩ := banach_steinhaus (g:=equispacedOperator a b hab) h
  obtain ⟨k,hk⟩ := equispaced_operator_unbounded a b hab C
  exact (not_lt_of_ge (hC k)) hk

private theorem equispaced_reproduces (a b : ℝ) (hab : a<b) (p : ℝ[X]) (k : ℕ)
    (hp : p.natDegree≤k+1) :
    equispacedOperator a b hab k (p.toContinuousMapOn (Icc a b))=p.toContinuousMapOn (Icc a b) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (k+1+1))).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self (k+1))
  have hinj : Function.Injective (equispacedNodes a b (k+1)) := by
    intro i j h
    exact equispaced_inj a b hab (k+1) (by omega) (Subtype.ext h)
  have he := Lagrange.eq_interpolate (s:=Finset.univ) hinj.injOn hdeg
  ext t
  change (Lagrange.interpolate Finset.univ (equispacedNodes a b (k+1))
      (fun j => p.eval (equispacedNodes a b (k+1) j))).eval t.val=p.eval t.val
  rw [← he]

/-- Math Workspace anchor: h-690a602bc08d241a
Both the continuous targets with unbounded interpolation norms and those
whose actual equally spaced interpolation converges uniformly are dense. -/
theorem equispaced_divergence_convergence_dense (a b : ℝ) (hab : a<b) :
    Dense {f : C(I a b,ℝ) | ∀ C : ℝ, ∃ k : ℕ,C<‖equispacedOperator a b hab k f‖} ∧
    Dense {f : C(I a b,ℝ) | Tendsto (fun k : ℕ => equispacedOperator a b hab k f) atTop (𝓝 f)} := by
  constructor
  · obtain ⟨g,hg⟩ := equispaced_divergent_function a b hab
    rw [Metric.dense_iff]
    intro f ε hε
    by_cases hf : ∀ C : ℝ, ∃ k : ℕ, C<‖equispacedOperator a b hab k f‖
    · exact ⟨f,Metric.mem_ball_self hε,hf⟩
    · push Not at hf
      obtain ⟨B,hB⟩ := hf
      let c := ε/(2*(‖g‖+1))
      have hc : 0<c := by dsimp [c]; positivity
      have hclose : c*‖g‖<ε := by
        unfold c
        rw [div_mul_eq_mul_div]
        apply (div_lt_iff₀ (by positivity : 0<2*(‖g‖+1))).mpr
        nlinarith [norm_nonneg g]
      refine ⟨f+c•g,?_,?_⟩
      · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
        exact hclose
      · intro C
        obtain ⟨k,hk⟩ := hg ((C+B)/c)
        have hkg : C+B<c*‖equispacedOperator a b hab k g‖ := by
          have hh := (div_lt_iff₀ hc).mp hk
          linarith
        have htri := norm_add_le (equispacedOperator a b hab k (f+c•g))
          (-equispacedOperator a b hab k f)
        rw [show equispacedOperator a b hab k (f+c•g)+ -equispacedOperator a b hab k f=
            c•equispacedOperator a b hab k g by rw [map_add,map_smul]; abel,
          norm_smul,Real.norm_eq_abs,abs_of_pos hc,norm_neg] at htri
        exact ⟨k,by linarith [hB k]⟩
  · rw [Metric.dense_iff]
    intro f ε hε
    have hlim := (best_error_tendsto a b f).2
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
    obtain ⟨p,hp,hval,_⟩ := best_polynomial a b N f
    let q := p.toContinuousMapOn (Icc a b)
    refine ⟨q,?_,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev]
      exact hval.trans_lt (hN N le_rfl)
    · apply tendsto_const_nhds.congr'
      apply eventually_atTop.mpr
      refine ⟨N,fun k hk => ?_⟩
      exact (equispaced_reproduces a b hab p k (hp.trans (by omega))).symm


/-- Math Workspace anchor: h-e9ce09b94fdee0ff
The actual Lebesgue function at one half for nodes 0,1,2,3,
and comparison with the universal exponential lower bound. -/
theorem equispaced_four_node_value :
    lebesgueFunction (naturalNodes 3) (⟨1/2,by constructor <;> norm_num⟩ : I 0 3)=13/8 ∧
    13/8≤lebesgueConstant (naturalNodes 3) 0 3 ∧
    (2:ℝ)^(3-1)/(3*(3+1))<13/8 := by
  let t : I 0 3 := ⟨1/2,by constructor <;> norm_num⟩
  have hW : |(Lagrange.nodal Finset.univ (naturalNodes 3)).eval (1/2)|=15/16 := by
    rw [abs_nodal_eval_half]
    norm_num [Finset.prod_range_succ,Nat.factorial]
  have hBasis (j : Fin 4) : |(Lagrange.basis Finset.univ (naturalNodes 3) j).eval (1/2)| =
      (15/16:ℝ)*(((j.val.factorial:ℝ)*((3-j.val).factorial:ℝ))⁻¹ *
        |(1/2:ℝ)-naturalNodes 3 j|⁻¹) := by
    rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ j) (half_not_node _ j),
      Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j),abs_mul,abs_mul,abs_inv,abs_inv,
      natural_nodal_derivative_abs,hW]
  have hL : lebesgueFunction (naturalNodes 3) t=13/8 := by
    change ∑ j : Fin 4, |(Lagrange.basis Finset.univ (naturalNodes 3) j).eval (1/2)|=_
    simp_rw [hBasis]
    rw [Fin.sum_univ_succ,Fin.sum_univ_three]
    norm_num [naturalNodes,Nat.factorial]
  refine ⟨hL,?_,by norm_num⟩
  rw [← hL]
  exact lebesgue_pointwise (naturalNodes 3) t


/-- The n+1 actual Chebyshev root angles and their projected nodes. -/
def chebRootAngle (n : ℕ) (j : Fin (n+1)) : ℝ :=
  ((j.val:ℝ)+1/2)*Real.pi/(n+1:ℝ)

def chebRootNodes (n : ℕ) (j : Fin (n+1)) : ℝ := Real.cos (chebRootAngle n j)

private theorem chebRootAngle_pos (n : ℕ) (j : Fin (n+1)) : 0<chebRootAngle n j := by
  unfold chebRootAngle
  positivity

private theorem chebRootAngle_lt_pi (n : ℕ) (j : Fin (n+1)) : chebRootAngle n j<Real.pi := by
  have hj : (j.val:ℝ)≤(n:ℝ) := by exact_mod_cast (show j.val≤n by omega)
  unfold chebRootAngle
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [Real.pi_pos]

private theorem chebRootNodes_inj (n : ℕ) : Function.Injective (chebRootNodes n) := by
  intro i j h
  have he := Real.strictAntiOn_cos.injOn
    ⟨(chebRootAngle_pos n i).le,(chebRootAngle_lt_pi n i).le⟩
    ⟨(chebRootAngle_pos n j).le,(chebRootAngle_lt_pi n j).le⟩ h
  unfold chebRootAngle at he
  have hh : (i.val:ℝ)=(j.val:ℝ) := by
    field_simp at he
    linarith
  exact Fin.ext (by exact_mod_cast hh)

private def chebRootIntervalNodes (n : ℕ) (j : Fin (n+1)) : I (-1) 1 :=
  ⟨chebRootNodes n j,Real.neg_one_le_cos _,Real.cos_le_one _⟩

private theorem chebRoot_sin_pos (n : ℕ) (j : Fin (n+1)) : 0<Real.sin (chebRootAngle n j) :=
  Real.sin_pos_of_pos_of_lt_pi (chebRootAngle_pos n j) (chebRootAngle_lt_pi n j)

private theorem chebRoot_phase (n : ℕ) (j : Fin (n+1)) :
    ((n:ℝ)+1)*chebRootAngle n j=(j.val:ℝ)*Real.pi+Real.pi/2 := by
  unfold chebRootAngle
  field_simp

private theorem chebRoot_cos_zero (n : ℕ) (j : Fin (n+1)) :
    Real.cos ((n+1:ℝ)*chebRootAngle n j)=0 := by
  rw [chebRoot_phase,Real.cos_add_pi_div_two,Real.sin_nat_mul_pi,neg_zero]

private theorem chebRoot_sin_phase (n : ℕ) (j : Fin (n+1)) :
    Real.sin ((n+1:ℝ)*chebRootAngle n j)=(-1:ℝ)^j.val := by
  rw [chebRoot_phase,Real.sin_add_pi_div_two,Real.cos_nat_mul_pi]

private theorem chebRoot_T_zero (n : ℕ) (j : Fin (n+1)) :
    (Polynomial.Chebyshev.T ℝ (n+1:ℕ)).eval (chebRootNodes n j)=0 := by
  unfold chebRootNodes
  rw [Polynomial.Chebyshev.T_real_cos]
  push_cast
  exact chebRoot_cos_zero n j

/-- The actual Chebyshev polynomial, rather than a substitute with the
same approximate zeros, equals 2^n times the nodal product. -/
theorem chebRoot_T_eq_nodal (n : ℕ) :
    Polynomial.Chebyshev.T ℝ (n+1:ℕ)=Polynomial.C ((2:ℝ)^n)*
      Lagrange.nodal Finset.univ (chebRootNodes n) := by
  have hdeg : (Polynomial.Chebyshev.T ℝ (n+1:ℕ)).degree=(n+1:ℕ) := by
    rw [Polynomial.Chebyshev.degree_T]
    change ((Int.natAbs ((n:ℤ)+1):ℕ):WithBot ℕ)=(n+1:ℕ)
    congr 1
  have hlead : (Polynomial.Chebyshev.T ℝ (n+1:ℕ)).leadingCoeff=(2:ℝ)^n := by
    rw [Polynomial.Chebyshev.leadingCoeff_T]
    congr 1
  apply Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ (chebRootNodes_inj n).injOn
  · rw [hdeg,Finset.card_univ,Fintype.card_fin]
  · rw [hdeg,degree_mul,degree_C (by positivity),zero_add,Lagrange.degree_nodal,Finset.card_univ,Fintype.card_fin]
  · rw [hlead,leadingCoeff_mul,leadingCoeff_C,Lagrange.nodal_monic.leadingCoeff,mul_one]
  · intro j hj
    rw [chebRoot_T_zero,eval_mul,Lagrange.eval_nodal_at_node hj,mul_zero]

private theorem chebRoot_deriv_mul_sin (n : ℕ) (j : Fin (n+1)) :
    (Polynomial.Chebyshev.T ℝ (n+1:ℕ)).derivative.eval (chebRootNodes n j)*
      Real.sin (chebRootAngle n j)=(n+1:ℝ)*(-1:ℝ)^j.val := by
  unfold chebRootNodes
  rw [Polynomial.Chebyshev.T_derivative_eq_U,eval_mul]
  simp only [eval_intCast]
  rw [mul_assoc,Polynomial.Chebyshev.U_real_cos]
  push_cast
  rw [show (n:ℝ)+1-1+1=n+1 by ring,chebRoot_sin_phase]

private theorem chebRoot_deriv_abs (n : ℕ) (j : Fin (n+1)) :
    |(Polynomial.Chebyshev.T ℝ (n+1:ℕ)).derivative.eval (chebRootNodes n j)| =
      (n+1:ℝ)/Real.sin (chebRootAngle n j) := by
  have hh := congrArg abs (chebRoot_deriv_mul_sin n j)
  rw [abs_mul,abs_of_pos (chebRoot_sin_pos n j),abs_mul,abs_of_pos (by positivity : 0<(n+1:ℝ)),
    abs_pow,abs_neg,abs_one,one_pow,mul_one] at hh
  exact (eq_div_iff (chebRoot_sin_pos n j).ne').mpr hh

/-- Math Workspace anchor: h-9bce1e5b1f3efa82
The actual barycentric weights at the Chebyshev root nodes are a common
nonzero multiple of the signed sine weights, with the exact multiple. -/
theorem chebRoot_barycentric_weights (n : ℕ) (j : Fin (n+1)) :
    Lagrange.nodalWeight Finset.univ (chebRootNodes n) j=
      ((2:ℝ)^n/(n+1:ℝ))*((-1:ℝ)^j.val*Real.sin (chebRootAngle n j)) := by
  have hT := congrArg derivative (chebRoot_T_eq_nodal n)
  rw [derivative_mul,derivative_C,zero_mul,zero_add] at hT
  have hTj := congrArg (fun p : ℝ[X] => p.eval (chebRootNodes n j)) hT
  simp only [eval_mul,eval_C] at hTj
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j)]
  have hh := chebRoot_deriv_mul_sin n j
  rw [hTj] at hh
  have hW : (Lagrange.nodal Finset.univ (chebRootNodes n)).derivative.eval (chebRootNodes n j)≠0 := by
    intro hz
    rw [hz,mul_zero,zero_mul] at hh
    exact (mul_ne_zero (by positivity : (n+1:ℝ)≠0) (pow_ne_zero _ (by norm_num))) hh.symm
  have hsign : ((-1:ℝ)^j.val)^2=1 := by rw [← pow_mul, mul_comm,pow_mul]; norm_num
  field_simp [hW]
  nlinarith [congrArg (fun r : ℝ => r*((-1:ℝ)^j.val)) hh,congrArg (fun r : ℝ => r*(n+1:ℝ)) hsign]

/-- The actual interpolation values computed with the signed sine weights,
including nonvanishing of their barycentric denominator. -/
theorem chebRoot_sine_barycentric (n : ℕ) (y : Fin (n+1) → ℝ) (t : ℝ)
    (ht : ∀ j,t≠chebRootNodes n j) :
    (∑ j,((-1:ℝ)^j.val*Real.sin (chebRootAngle n j))/(t-chebRootNodes n j))≠0 ∧
    (Lagrange.interpolate Finset.univ (chebRootNodes n) y).eval t=
      (∑ j,((-1:ℝ)^j.val*Real.sin (chebRootAngle n j))*y j/(t-chebRootNodes n j))/
        (∑ j,((-1:ℝ)^j.val*Real.sin (chebRootAngle n j))/(t-chebRootNodes n j)) := by
  let c := (n+1:ℝ)/(2:ℝ)^n
  have hc : c≠0 := by dsimp [c]; positivity
  have h := barycentric_common_scale (chebRootNodes n) (chebRootNodes_inj n) y t c hc ht
  dsimp only at h
  have hw (j : Fin (n+1)) : c*Lagrange.nodalWeight Finset.univ (chebRootNodes n) j=
      (-1:ℝ)^j.val*Real.sin (chebRootAngle n j) := by
    rw [chebRoot_barycentric_weights]
    dsimp [c]
    field_simp
  simp_rw [hw] at h
  exact h

/-- The source's exact non-nodal cardinal polynomial absolute-value formula. -/
theorem chebRoot_basis_formula (n : ℕ) (θ : ℝ) (j : Fin (n+1))
    (h : Real.cos θ≠chebRootNodes n j) :
    |(Lagrange.basis Finset.univ (chebRootNodes n) j).eval (Real.cos θ)| =
      |Real.cos ((n+1:ℝ)*θ)| *Real.sin (chebRootAngle n j)/
      ((n+1:ℝ)*|Real.cos θ-Real.cos (chebRootAngle n j)|) := by
  have hTe := congrArg (fun p : ℝ[X] => p.eval (Real.cos θ)) (chebRoot_T_eq_nodal n)
  simp only [eval_mul,eval_C,Polynomial.Chebyshev.T_real_cos] at hTe
  push_cast at hTe
  have hTe' := congrArg abs hTe
  rw [abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^n)] at hTe'
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ j) h,chebRoot_barycentric_weights]
  simp only [abs_mul,abs_div,abs_inv,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [abs_of_pos (by norm_num : 0<(2:ℝ)),abs_of_pos (by positivity : 0<(n+1:ℝ)),
    abs_of_pos (chebRoot_sin_pos n j),hTe']
  change _ = _/((n+1:ℝ)*|Real.cos θ-chebRootNodes n j|)
  field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr h)]


/-- Real harmonic numbers in the source's convention, including H₀=0. -/
def nodeHarmonic (m : ℕ) : ℝ := ∑ k∈Finset.range m, ((k:ℝ)+1)⁻¹

private theorem nodeHarmonic_nonneg (m : ℕ) : 0≤nodeHarmonic m :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem nodeHarmonic_mono {m n : ℕ} (h : m≤n) : nodeHarmonic m≤nodeHarmonic n :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h)) (fun _ _ _ => by positivity)

private theorem nodeHarmonic_eq (m : ℕ) : nodeHarmonic m=(harmonic m:ℝ) := by
  unfold nodeHarmonic harmonic
  push_cast
  rfl

private theorem angular_denominator_bound (u v : ℝ) (hu : u∈Icc 0 Real.pi)
    (hv : v∈Ioo 0 Real.pi) :
    Real.sin v*|u-v|≤Real.pi*|Real.cos u-Real.cos v| := by
  have hvh : (v/2)∈Icc 0 (Real.pi/2) := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hm : (u+v)/2∈Icc 0 Real.pi := ⟨by linarith [hu.1,hv.1],by linarith [hu.2,hv.2]⟩
  have hsm : 0≤Real.sin ((u+v)/2) := Real.sin_nonneg_of_nonneg_of_le_pi hm.1 hm.2
  have hsv : Real.sin v≤2*Real.sin ((u+v)/2) := by
    have hs : 0≤Real.sin (v/2) := Real.sin_nonneg_of_nonneg_of_le_pi hvh.1 (by linarith [hvh.2,Real.pi_pos])
    have hc : 0≤Real.cos (v/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hvh.1,Real.pi_pos],hvh.2⟩
    have he : Real.sin v=2*Real.sin (v/2)*Real.cos (v/2) := by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    rw [he]
    by_cases h : (u+v)/2≤Real.pi/2
    · have h' := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2)≤v/2 by linarith [Real.pi_pos,hvh.1]) h
        (show v/2≤(u+v)/2 by linarith [hu.1])
      nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (v/2)) hs]
    · have h' := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2)≤Real.pi/2-v/2 by linarith [hvh.2,Real.pi_pos])
        (show Real.pi-(u+v)/2≤Real.pi/2 by linarith)
        (show Real.pi/2-v/2≤Real.pi-(u+v)/2 by linarith [hu.2])
      rw [Real.sin_pi_div_two_sub,Real.sin_pi_sub] at h'
      nlinarith [mul_le_mul_of_nonneg_right (Real.sin_le_one (v/2)) hc]
  have hd : |(u-v)/2|≤Real.pi/2 := by
    rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
    apply (div_le_div_iff_of_pos_right (by norm_num : 0<(2:ℝ))).mpr
    exact abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩
  have hsin := Real.mul_abs_le_abs_sin hd
  rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))] at hsin
  have hsin' : |u-v|≤Real.pi*|Real.sin ((u-v)/2)| := by
    have hh : |u-v|/Real.pi≤|Real.sin ((u-v)/2)| := by
      convert hsin using 1
      ring
    exact (div_le_iff₀ Real.pi_pos).mp hh |>.trans_eq (by ring)
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : 0<(2:ℝ)),abs_of_nonneg hsm]
  calc
    _ ≤ (2*Real.sin ((u+v)/2))*|u-v| := mul_le_mul_of_nonneg_right hsv (abs_nonneg _)
    _ ≤ (2*Real.sin ((u+v)/2))*(Real.pi*|Real.sin ((u-v)/2)|) :=
      mul_le_mul_of_nonneg_left hsin' (by positivity)
    _ = _ := by ring

private theorem chebRoot_basis_le_pi (n : ℕ) (θ : ℝ) (hθ : θ∈Icc 0 Real.pi)
    (j : Fin (n+1)) (h : Real.cos θ≠chebRootNodes n j) :
    |(Lagrange.basis Finset.univ (chebRootNodes n) j).eval (Real.cos θ)|≤Real.pi := by
  rw [chebRoot_basis_formula n θ j h]
  apply (div_le_iff₀ (mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr h)))).mpr
  have hc := Real.abs_cos_sub_cos_le ((n+1:ℝ)*θ) ((n+1:ℝ)*chebRootAngle n j)
  rw [chebRoot_cos_zero,sub_zero,← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<n+1)] at hc
  have hg := angular_denominator_bound θ (chebRootAngle n j) hθ
    ⟨chebRootAngle_pos n j,chebRootAngle_lt_pi n j⟩
  have hc' := mul_le_mul_of_nonneg_right hc (chebRoot_sin_pos n j).le
  have hg' := mul_le_mul_of_nonneg_left hg (show (0:ℝ)≤n+1 by positivity)
  calc
    _ ≤ (n+1:ℝ)*|θ-chebRootAngle n j| *Real.sin (chebRootAngle n j) := hc'
    _ = (n+1:ℝ)*(Real.sin (chebRootAngle n j)*|θ-chebRootAngle n j|) := by ring
    _ ≤ (n+1:ℝ)*(Real.pi*|Real.cos θ-Real.cos (chebRootAngle n j)|) := hg'
    _ = _ := by unfold chebRootNodes; ring

private theorem chebRoot_basis_angle_bound (n : ℕ) (θ : ℝ) (hθ : θ∈Icc 0 Real.pi)
    (j : Fin (n+1)) (h : Real.cos θ≠chebRootNodes n j) :
    |(Lagrange.basis Finset.univ (chebRootNodes n) j).eval (Real.cos θ)|≤
      Real.pi/((n+1:ℝ)*|θ-chebRootAngle n j|) := by
  have hd : 0 < |θ-chebRootAngle n j| := by
    apply abs_pos.mpr
    exact sub_ne_zero.mpr (fun e => h (congrArg Real.cos e))
  have hc : 0 < |Real.cos θ-chebRootNodes n j| := abs_pos.mpr (sub_ne_zero.mpr h)
  rw [chebRoot_basis_formula n θ j h]
  apply (div_le_div_iff₀ (mul_pos (by positivity) hc) (mul_pos (by positivity) hd)).mpr
  have hg := angular_denominator_bound θ (chebRootAngle n j) hθ
    ⟨chebRootAngle_pos n j,chebRootAngle_lt_pi n j⟩
  have hc' : |Real.cos ((n+1:ℝ)*θ)| *Real.sin (chebRootAngle n j)≤Real.sin (chebRootAngle n j) :=
    (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (chebRoot_sin_pos n j).le).trans_eq (one_mul _)
  have hh := mul_le_mul_of_nonneg_right hc' (show 0≤(n+1:ℝ)*|θ-chebRootAngle n j| by positivity)
  have hg' := mul_le_mul_of_nonneg_left hg (show (0:ℝ)≤n+1 by positivity)
  change _≤Real.pi*((n+1:ℝ)*|Real.cos θ-Real.cos (chebRootAngle n j)|)
  linarith [show Real.sin (chebRootAngle n j)*((n+1:ℝ)*|θ-chebRootAngle n j|)=
      (n+1:ℝ)*(Real.sin (chebRootAngle n j)*|θ-chebRootAngle n j|) by ring,
    show Real.pi*((n+1:ℝ)*|Real.cos θ-Real.cos (chebRootAngle n j)|)=
      (n+1:ℝ)*(Real.pi*|Real.cos θ-Real.cos (chebRootAngle n j)|) by ring]

private theorem scaled_angle_distance (n : ℕ) (θ : ℝ) (j : Fin (n+1)) :
    (n+1:ℝ)*|θ-chebRootAngle n j|=
      Real.pi*|θ*(n+1:ℝ)/Real.pi-((j.val:ℝ)+1/2)| := by
  calc
    _ = |(n+1:ℝ)*(θ-chebRootAngle n j)| := by rw [abs_mul,abs_of_pos (by positivity : 0<(n+1:ℝ))]
    _ = |Real.pi*(θ*(n+1:ℝ)/Real.pi-((j.val:ℝ)+1/2))| := by
      congr 1
      unfold chebRootAngle
      field_simp [Real.pi_ne_zero]
    _ = _ := by rw [abs_mul,abs_of_pos Real.pi_pos]

private theorem nearest_grid_point (n : ℕ) (x : ℝ) (hx : 0≤x) (hxN : x≤(n+1:ℝ)) :
    ∃ m : Fin (n+1), |x-((m.val:ℝ)+1/2)|≤1/2 := by
  let m := min ⌊x⌋₊ n
  have hm : m≤n := min_le_right _ _
  refine ⟨⟨m,by omega⟩,?_⟩
  change |x-((m:ℝ)+1/2)|≤1/2
  apply abs_le.mpr
  have hfloor := Nat.floor_le hx
  have hfloor2 := Nat.lt_floor_add_one x
  rcases le_total ⌊x⌋₊ n with h|h
  · dsimp [m]
    rw [min_eq_left h]
    constructor <;> linarith
  · dsimp [m]
    rw [min_eq_right h]
    have h' : (n:ℝ)≤(⌊x⌋₊:ℝ) := by exact_mod_cast h
    constructor <;> linarith

private theorem chebRoot_basis_far_bound (n : ℕ) (θ : ℝ) (hθ : θ∈Icc 0 Real.pi)
    (m j : Fin (n+1))
    (hm : |θ*(n+1:ℝ)/Real.pi-((m.val:ℝ)+1/2)|≤1/2) (hjm : j≠m)
    (h : Real.cos θ≠chebRootNodes n j) :
    |(Lagrange.basis Finset.univ (chebRootNodes n) j).eval (Real.cos θ)|≤
      2/|(j.val:ℝ)-(m.val:ℝ)| := by
  let x := θ*(n+1:ℝ)/Real.pi
  let d := |(j.val:ℝ)-(m.val:ℝ)|
  have hd : 1≤d := by
    change 1≤|(j.val:ℝ)-(m.val:ℝ)|
    rcases lt_or_gt_of_ne (show j.val≠m.val from fun e => hjm (Fin.ext e)) with hl|hr
    · have hh : (j.val:ℝ)+1≤m.val := by exact_mod_cast hl
      rw [abs_of_nonpos (by linarith : (j.val:ℝ)-(m.val:ℝ)≤0)]
      linarith
    · have hh : (m.val:ℝ)+1≤j.val := by exact_mod_cast hr
      rw [abs_of_nonneg (by linarith : 0≤(j.val:ℝ)-(m.val:ℝ))]
      linarith
  have htriangle := abs_sub_le ((j.val:ℝ)+1/2) x ((m.val:ℝ)+1/2)
  rw [show (j.val:ℝ)+1/2-((m.val:ℝ)+1/2)=(j.val:ℝ)-(m.val:ℝ) by ring,abs_sub_comm ((j.val:ℝ)+1/2) x] at htriangle
  have hlow : d/2≤|x-((j.val:ℝ)+1/2)| := by
    change |x-((m.val:ℝ)+1/2)|≤1/2 at hm
    change d≤|x-((j.val:ℝ)+1/2)|+|x-((m.val:ℝ)+1/2)| at htriangle
    linarith
  have hc := chebRoot_basis_angle_bound n θ hθ j h
  rw [scaled_angle_distance] at hc
  have hxpos : 0 < |x-((j.val:ℝ)+1/2)| := by linarith
  apply hc.trans
  change Real.pi/(Real.pi*|x-((j.val:ℝ)+1/2)|)≤2/d
  rw [show Real.pi/(Real.pi*|x-((j.val:ℝ)+1/2)|)=1/|x-((j.val:ℝ)+1/2)| by field_simp]
  exact (div_le_div_iff₀ hxpos (by linarith : 0<d)).mpr (by linarith)

private def offset (m k : ℕ) : ℝ := if k=m then 0 else 2/|(k:ℝ)-(m:ℝ)|

private theorem offset_sum (m n : ℕ) (hm : m≤n) :
    ∑ k∈Finset.range (n+1),offset m k=2*(nodeHarmonic m+nodeHarmonic (n-m)) := by
  rw [show n+1=m+(n-m+1) by omega,Finset.sum_range_add]
  have h₁ : ∑ k∈Finset.range m,offset m k=2*nodeHarmonic m := by
    calc
      _ = ∑ k∈Finset.range m,2/((m-k:ℕ):ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hR : (k:ℝ)≤(m:ℝ) := by exact_mod_cast hk'.le
        unfold offset
        rw [if_neg (ne_of_lt hk'),abs_of_nonpos (sub_nonpos.mpr hR),Nat.cast_sub hk'.le]
        ring
      _ = ∑ k∈Finset.range m,2/(((m-1-k)+1:ℕ):ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hh := Finset.mem_range.mp hk
        congr 2
        omega
      _ = ∑ k∈Finset.range m,2/((k+1:ℕ):ℝ) :=
        Finset.sum_range_reflect (fun k => 2/((k+1:ℕ):ℝ)) _
      _ = _ := by unfold nodeHarmonic; rw [Finset.mul_sum]; push_cast; simp_rw [div_eq_mul_inv]
  have h₂ : ∑ k∈Finset.range (n-m+1),offset m (m+k)=2*nodeHarmonic (n-m) := by
    rw [Finset.sum_range_succ']
    change (∑ k∈Finset.range (n-m),offset m (m+(k+1)))+offset m m=_
    rw [show offset m m=0 by simp [offset],add_zero]
    unfold nodeHarmonic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold offset
    rw [if_neg (by omega),abs_of_nonneg (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])]
    push_cast
    rw [show (m:ℝ)+(k+1)-m=(k:ℝ)+1 by ring,div_eq_mul_inv]
  rw [h₁,h₂]
  ring

private theorem chebRoot_lebesgue_upper (n : ℕ) (t : I (-1) 1) :
    lebesgueFunction (chebRootNodes n) t≤Real.pi+4*nodeHarmonic n := by
  by_cases hnode : ∃ j,t.val=chebRootNodes n j
  · obtain ⟨j,hj⟩ := hnode
    change ∑ k, |(Lagrange.basis Finset.univ (chebRootNodes n) k).eval t.val|≤_
    rw [hj,← Finset.add_sum_erase _ _ (Finset.mem_univ j),Lagrange.eval_basis_self
      (chebRootNodes_inj n).injOn (Finset.mem_univ j),abs_one]
    have hz : ∑ k∈Finset.univ.erase j, |(Lagrange.basis Finset.univ (chebRootNodes n) k).eval (chebRootNodes n j)|=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hk).1 (Finset.mem_univ j),abs_zero]
    rw [hz,add_zero]
    linarith [Real.pi_gt_three,nodeHarmonic_nonneg n]
  · push Not at hnode
    let θ := Real.arccos t.val
    have hθ : θ∈Icc 0 Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
    have ht : Real.cos θ=t.val := Real.cos_arccos t.property.1 t.property.2
    let x := θ*(n+1:ℝ)/Real.pi
    have hx : 0≤x := div_nonneg (mul_nonneg hθ.1 (by positivity)) Real.pi_pos.le
    have hxN : x≤(n+1:ℝ) := by
      apply (div_le_iff₀ Real.pi_pos).mpr
      exact mul_le_mul_of_nonneg_right hθ.2 (by positivity) |>.trans_eq (by ring)
    obtain ⟨m,hm⟩ := nearest_grid_point n x hx hxN
    change ∑ j, |(Lagrange.basis Finset.univ (chebRootNodes n) j).eval t.val|≤_
    rw [← ht]
    have hcost (j : Fin (n+1)) :
        |(Lagrange.basis Finset.univ (chebRootNodes n) j).eval (Real.cos θ)|≤
        (if j=m then Real.pi else 0)+offset m.val j.val := by
      by_cases he : j=m
      · subst j
        simpa [offset] using chebRoot_basis_le_pi n θ hθ m (fun he => hnode m (ht.symm.trans he))
      · have hh : j.val≠m.val := fun e => he (Fin.ext e)
        simpa [he,offset,hh] using chebRoot_basis_far_bound n θ hθ m j hm he (fun e => hnode j (ht.symm.trans e))
    calc
      _ ≤ ∑ j : Fin (n+1),((if j=m then Real.pi else 0)+offset m.val j.val) :=
        Finset.sum_le_sum (fun j _ => hcost j)
      _ = Real.pi+2*(nodeHarmonic m.val+nodeHarmonic (n-m.val)) := by
        rw [Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range (offset m.val) (n+1),offset_sum _ _ (by omega)]
        simp
      _ ≤ _ := by
        have hm' : m.val≤n := by omega
        linarith [nodeHarmonic_mono hm',nodeHarmonic_mono (Nat.sub_le n m.val)]


private theorem chebRoot_endpoint_value (n : ℕ) (j : Fin (n+1)) :
    |(Lagrange.basis Finset.univ (chebRootNodes n) j).eval 1|=
      Real.cos (chebRootAngle n j/2)/((n+1:ℝ)*Real.sin (chebRootAngle n j/2)) := by
  let v := chebRootAngle n j
  have hv : v∈Ioo 0 Real.pi := ⟨chebRootAngle_pos n j,chebRootAngle_lt_pi n j⟩
  have hcos : Real.cos v<1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by rfl) hv.2.le hv.1
  have h0 : Real.cos 0≠chebRootNodes n j := by
    change Real.cos 0≠Real.cos v
    rw [Real.cos_zero]
    exact hcos.ne'
  have h := chebRoot_basis_formula n 0 j h0
  simp only [Real.cos_zero,mul_zero,abs_one,one_mul] at h
  rw [h]
  change Real.sin v/((n+1:ℝ)*|1-Real.cos v|)=Real.cos (v/2)/((n+1:ℝ)*Real.sin (v/2))
  have hs : 0<Real.sin (v/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hv.1]) (by linarith [hv.2,Real.pi_pos])
  have hsin : Real.sin v=2*Real.sin (v/2)*Real.cos (v/2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hc : 1-Real.cos v=2*Real.sin (v/2)^2 := by
    have he := Real.cos_two_mul_eq_one_sub (v/2)
    rw [show 2*(v/2)=v by ring] at he
    linarith
  rw [abs_of_pos (sub_pos.mpr hcos),hc,hsin]
  field_simp [hs.ne']

private theorem chebRoot_endpoint_lower (n : ℕ) (j : Fin (n+1)) (hj : j.val≤n/2) :
    Real.sqrt 2/Real.pi*((j.val:ℝ)+1)⁻¹≤
      |(Lagrange.basis Finset.univ (chebRootNodes n) j).eval 1| := by
  rw [chebRoot_endpoint_value]
  let v := chebRootAngle n j
  have hv : 0<v := chebRootAngle_pos n j
  have hvh : v≤Real.pi/2 := by
    have hNat : 2*j.val≤n := by omega
    have hR : 2*(j.val:ℝ)≤n := by exact_mod_cast hNat
    unfold v chebRootAngle
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos]
  have hcos : Real.sqrt 2/2≤Real.cos (v/2) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hv]) (by linarith [Real.pi_pos]) (by linarith)
  have hs : 0<Real.sin (v/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hv]) (by linarith [hvh,Real.pi_pos])
  have hs' : Real.sin (v/2)≤v/2 := (le_abs_self _).trans (by
    simpa [abs_of_pos (by linarith : 0<v/2)] using (Real.abs_sin_le_abs (x:=v/2)))
  have hN : (0:ℝ)<n+1 := by positivity
  have hN' : (n+1:ℝ)*v=((j.val:ℝ)+1/2)*Real.pi := by unfold v chebRootAngle; field_simp
  have hmid : Real.sqrt 2/((n+1:ℝ)*v)≤
      Real.cos (v/2)/((n+1:ℝ)*Real.sin (v/2)) := by
    apply (div_le_div_iff₀ (mul_pos hN hv) (mul_pos hN hs)).mpr
    have h₁ := mul_le_mul_of_nonneg_left hs' (show 0≤Real.sqrt 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hcos hv.le
    have h₃ : Real.sqrt 2*Real.sin (v/2)≤Real.cos (v/2)*v := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h₃ hN.le]
  apply _root_.le_trans _ hmid
  rw [hN']
  have hpos : 0<((j.val:ℝ)+1/2)*Real.pi := by positivity
  have hpos' : 0<((j.val:ℝ)+1)*Real.pi := by positivity
  calc
    _ = Real.sqrt 2/(((j.val:ℝ)+1)*Real.pi) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpos (by nlinarith [Real.pi_pos])

private theorem chebRoot_lebesgue_lower (n : ℕ) :
    Real.sqrt 2/Real.pi*nodeHarmonic (n/2+1)≤lebesgueConstant (chebRootNodes n) (-1) 1 := by
  let t : I (-1) 1 := ⟨1,by norm_num,le_rfl⟩
  have h := lebesgue_pointwise (chebRootNodes n) t
  have hh : ∑ j : Fin (n+1), (if j.val≤n/2 then Real.sqrt 2/Real.pi*((j.val:ℝ)+1)⁻¹ else 0) ≤
      lebesgueFunction (chebRootNodes n) t := by
    change _≤∑ j, |(Lagrange.basis Finset.univ (chebRootNodes n) j).eval 1|
    apply Finset.sum_le_sum
    intro j _
    split
    · exact chebRoot_endpoint_lower n j ‹_›
    · exact abs_nonneg _
  have he : ∑ j : Fin (n+1), (if j.val≤n/2 then Real.sqrt 2/Real.pi*((j.val:ℝ)+1)⁻¹ else 0)=
      Real.sqrt 2/Real.pi*nodeHarmonic (n/2+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i≤n/2 then Real.sqrt 2/Real.pi*((i:ℝ)+1)⁻¹ else 0) (n+1),
      ← Finset.sum_filter]
    have hset : (Finset.range (n+1)).filter (fun i => i≤n/2)=Finset.range (n/2+1) := by
      ext i
      simp
      omega
    rw [hset,← Finset.mul_sum]
    rfl
  exact (he ▸ hh).trans h

/-- Math Workspace anchor: h-6f3707c02e002fd9
Exact two-sided harmonic bounds for the actual Chebyshev-root Lebesgue
constant, valid even for the one-node case. -/
theorem chebRoot_lebesgue_bounds (n : ℕ) :
    Real.sqrt 2/Real.pi*nodeHarmonic (n/2+1)≤lebesgueConstant (chebRootNodes n) (-1) 1 ∧
    lebesgueConstant (chebRootNodes n) (-1) 1≤Real.pi+4*nodeHarmonic n := by
  refine ⟨chebRoot_lebesgue_lower n,?_⟩
  obtain ⟨t,ht⟩ := lebesgue_max_attained (a:=(-1)) (b:=1) (by norm_num) (chebRootNodes n)
  rw [← ht]
  exact chebRoot_lebesgue_upper n t

/-- The harmonic bounds give actual logarithmic growth, with constants
independent of the node count. -/
theorem chebRoot_lebesgue_log :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ,
      c*Real.log (n+2:ℝ)≤lebesgueConstant (chebRootNodes n) (-1) 1 ∧
      lebesgueConstant (chebRootNodes n) (-1) 1≤C*Real.log (n+2:ℝ) := by
  let L := Real.log 2
  have hL : 0<L := Real.log_pos (by norm_num)
  refine ⟨Real.sqrt 2/(2*Real.pi),4+(Real.pi+4)/L,by positivity,by positivity,?_⟩
  intro n
  obtain ⟨hl,hu⟩ := chebRoot_lebesgue_bounds n
  have hlog : L≤Real.log (n+2:ℝ) := Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hHlower : Real.log ((n/2:ℕ)+2:ℝ)≤nodeHarmonic (n/2+1) := by
    rw [nodeHarmonic_eq]
    simpa [Nat.cast_add,add_assoc] using log_add_one_le_harmonic (n/2+1)
  have hN : (n:ℝ)+2≤((n/2:ℕ):ℝ)+((n/2:ℕ):ℝ)+4 := by exact_mod_cast (show n+2≤n/2+n/2+4 by omega)
  have hN2 : (n:ℝ)+2≤(((n/2:ℕ):ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) (n/2)]
  have hl2 := Real.log_le_log (by positivity : (0:ℝ)<n+2) hN2
  rw [Real.log_pow] at hl2
  have hl3 : Real.log (n+2:ℝ)/2≤nodeHarmonic (n/2+1) := by linarith
  have hlow : (Real.sqrt 2/(2*Real.pi))*Real.log (n+2:ℝ)≤
      (Real.sqrt 2/Real.pi)*nodeHarmonic (n/2+1) := by
    calc
      _ = (Real.sqrt 2/Real.pi)*(Real.log (n+2:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl3 (by positivity)
  refine ⟨hlow.trans hl,hu.trans ?_⟩
  have hHupper : nodeHarmonic n≤1+Real.log (n+2:ℝ) := by
    by_cases hn : n=0
    · subst n
      unfold nodeHarmonic
      simp
      linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
    · rw [nodeHarmonic_eq]
      have hn' : 0<n := Nat.pos_of_ne_zero hn
      have h := Real.log_le_log (by exact_mod_cast hn') (by linarith : (n:ℝ)≤n+2)
      linarith [harmonic_le_one_add_log n]
  have hh : Real.pi+4≤((Real.pi+4)/L)*Real.log (n+2:ℝ) := by
    calc
      _ = ((Real.pi+4)/L)*L := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  nlinarith


private theorem chebRoot_lebesgue_at_node (n : ℕ) (j : Fin (n+1)) :
    lebesgueFunction (chebRootNodes n) (chebRootIntervalNodes n j)=1 := by
  change ∑ k, |(Lagrange.basis Finset.univ (chebRootNodes n) k).eval (chebRootNodes n j)|=_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),Lagrange.eval_basis_self
    (chebRootNodes_inj n).injOn (Finset.mem_univ j),abs_one]
  have hzero : ∑ k∈Finset.univ.erase j, |(Lagrange.basis Finset.univ (chebRootNodes n) k).eval (chebRootNodes n j)|=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hk).1 (Finset.mem_univ j),abs_zero]
  rw [hzero,add_zero]

/-- Math Workspace anchor: h-28bb9016ecacf17a
Three actual Chebyshev root nodes have endpoint Lebesgue value 5/3,
while at every node the value is exactly one. -/
theorem chebRoot_three_endpoint_value :
    lebesgueFunction (chebRootNodes 2) (⟨1,by norm_num,le_rfl⟩ : I (-1) 1)=5/3 ∧
    ∀ j : Fin 3, lebesgueFunction (chebRootNodes 2) (chebRootIntervalNodes 2 j)=1 := by
  constructor
  · change ∑ j : Fin 3, |(Lagrange.basis Finset.univ (chebRootNodes 2) j).eval 1|=_
    have h (j : Fin 3) : |(Lagrange.basis Finset.univ (chebRootNodes 2) j).eval 1|=
        Real.sin (chebRootAngle 2 j)/(3*(1-Real.cos (chebRootAngle 2 j))) := by
      have hc : Real.cos (chebRootAngle 2 j)<1 := by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by rfl)
          (chebRootAngle_lt_pi 2 j).le (chebRootAngle_pos 2 j)
      have h' := chebRoot_basis_formula 2 0 j (by
        rw [Real.cos_zero]; exact hc.ne')
      simp only [Real.cos_zero,mul_zero,abs_one,one_mul] at h'
      rw [abs_of_pos (sub_pos.mpr hc)] at h'
      norm_num at h'
      exact h'
    simp_rw [h]
    rw [Fin.sum_univ_three]
    have h0 : chebRootAngle 2 0=Real.pi/6 := by unfold chebRootAngle; norm_num; ring
    have h1 : chebRootAngle 2 1=Real.pi/2 := by unfold chebRootAngle; norm_num; ring
    have h2 : chebRootAngle 2 2=Real.pi-Real.pi/6 := by
      unfold chebRootAngle
      norm_num
      ring
    rw [h0,h1,h2,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_pi_div_six,Real.cos_pi_div_six,
      Real.sin_pi_div_two,Real.cos_pi_div_two]
    have hsq : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
    have hpos : 0<Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
    have hlt : Real.sqrt 3<2 := by nlinarith
    have ha : (1/2:ℝ)/(3*(1-Real.sqrt 3/2))=(2+Real.sqrt 3)/3 := by
      apply (div_eq_iff (by linarith : 3*(1-Real.sqrt 3/2)≠0)).mpr
      nlinarith
    have hb : (1/2:ℝ)/(3*(1- - (Real.sqrt 3/2)))=(2-Real.sqrt 3)/3 := by
      apply (div_eq_iff (by linarith : 3*(1- - (Real.sqrt 3/2))≠0)).mpr
      nlinarith
    rw [ha,hb]
    ring
  · exact chebRoot_lebesgue_at_node 2


/-- The actual Chebyshev interpolation operator for n+1 root nodes. -/
def chebRootOperator (n : ℕ) : C(I (-1) 1,ℝ) →L[ℝ] C(I (-1) 1,ℝ) :=
  lagrangeOperator (chebRootIntervalNodes n)

private def chebNoisy (n : ℕ) (f : C(I (-1) 1,ℝ)) (δ : Fin (n+1) → ℝ) : C(I (-1) 1,ℝ) :=
  lagrangeData (chebRootNodes n) (lagrangeSample (chebRootIntervalNodes n) f+δ)

private theorem chebRootIntervalNodes_inj (n : ℕ) : Function.Injective (chebRootIntervalNodes n) := by
  intro i j h
  exact chebRootNodes_inj n (congrArg Subtype.val h)

private theorem cheb_noisy_zero (n : ℕ) (f : C(I (-1) 1,ℝ)) :
    chebNoisy n f 0=chebRootOperator n f := by
  unfold chebNoisy
  rw [add_zero]
  rfl

theorem chebRoot_noise_log_bound :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,∀ f : C(I (-1) 1,ℝ),∀ δ : Fin (n+1) → ℝ,
      ‖f-chebNoisy n f δ‖≤C*Real.log (n+2:ℝ)*(best_error (-1) 1 n f+‖δ‖) := by
  obtain ⟨_,D,_,hD,hΛ⟩ := chebRoot_lebesgue_log
  let L := Real.log 2
  have hL : 0<L := Real.log_pos (by norm_num)
  refine ⟨D+1/L,by positivity,?_⟩
  intro n f δ
  have h := lagrange_data_error (a:=(-1)) (b:=1) (by norm_num)
      (chebRootIntervalNodes n) (chebRootIntervalNodes_inj n) f δ
  change ‖f-chebNoisy n f δ‖≤(1+lebesgueConstant (chebRootNodes n) (-1) 1)*best_error (-1) 1 n f+
    lebesgueConstant (chebRootNodes n) (-1) 1*‖δ‖ at h
  have hlog : L≤Real.log (n+2:ℝ) := Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have h1 : 1≤(1/L)*Real.log (n+2:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hlog (by positivity : 0≤1/L)
    rwa [div_mul_cancel₀ _ hL.ne'] at hh
  have h₂ := (hΛ n).2
  have hE := (best_error_bounds (-1) 1 n f).1
  have hD' : 1+lebesgueConstant (chebRootNodes n) (-1) 1≤(D+1/L)*Real.log (n+2:ℝ) := by linarith
  have hCδ : lebesgueConstant (chebRootNodes n) (-1) 1≤(D+1/L)*Real.log (n+2:ℝ) := by linarith
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hD' hE,
    mul_le_mul_of_nonneg_right hCδ (norm_nonneg δ)])

/-- Math Workspace anchor: h-7c1daa88cc5a17f0
Any eventual n^−α best-approximation bound gives the source's eventual
n^−α log(n+1) uniform interpolation bound on the actual Chebyshev nodes. -/
theorem chebRoot_interpolation_rate (f : C(I (-1) 1,ℝ)) (α A : ℝ) (_hα : 0<α) (_hA : 0≤A)
    (N₀ : ℕ) (hE : ∀ n≥N₀,best_error (-1) 1 n f≤A*(n+1:ℝ)^(-α)) :
    ∃ C : ℝ,0<C ∧ ∀ n≥N₀,‖f-chebRootOperator n f‖≤
      C*A*(n+1:ℝ)^(-α)*Real.log (n+2:ℝ) := by
  obtain ⟨C,hC,hnoise⟩ := chebRoot_noise_log_bound
  refine ⟨C,hC,?_⟩
  intro n hn
  have h := hnoise n f 0
  rw [cheb_noisy_zero,norm_zero,add_zero] at h
  have hlog : 0≤Real.log (n+2:ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  exact h.trans (by
    calc
      _ ≤ C*Real.log (n+2:ℝ)*(A*(n+1:ℝ)^(-α)) :=
        mul_le_mul_of_nonneg_left (hE n hn) (by positivity)
      _ = _ := by ring)

private theorem log_geom_zero {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    Tendsto (fun n : ℕ => Real.log (n+2:ℝ)*r^(n+1)) atTop (𝓝 0) := by
  have hh := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (show |r|<1 by rwa [abs_of_pos hr0])).comp (tendsto_add_atTop_nat 1)
  have hp : Tendsto (fun n : ℕ => (n+1:ℝ)*r^(n+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def,pow_one,Nat.cast_add,Nat.cast_one] using hh
  apply squeeze_zero (fun n => mul_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])) (by positivity)) _ hp
  intro n
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := Real.log_le_sub_one_of_pos (by positivity : 0<(n+2:ℝ))
  linarith

/-- Math Workspace anchor: h-93b9ca10de4494ce
Geometric best-approximation rates survive Chebyshev interpolation:
vanishing logarithmically weighted perturbations give uniform convergence;
without noise every strictly smaller geometric rate remains valid. -/
theorem chebRoot_noisy_geometric (f : C(I (-1) 1,ℝ)) (ρ A : ℝ)
    (hρ : 1<ρ) (hA : 0≤A)
    (hE : ∀ n : ℕ,best_error (-1) 1 n f≤A*(ρ⁻¹)^(n+1))
    (δ : (n : ℕ) → Fin (n+1) → ℝ)
    (hδ : Tendsto (fun n : ℕ => ‖δ n‖*Real.log (n+2:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => chebNoisy n f (δ n)) atTop (𝓝 f) ∧
    (∀ ρ' : ℝ,1<ρ' → ρ'<ρ → ∃ C : ℝ,0≤C ∧ ∃ n₀ : ℕ,∀ n≥n₀,
      ‖f-chebRootOperator n f‖≤C*(ρ'⁻¹)^(n+1)) := by
  obtain ⟨D,hD,hnoise⟩ := chebRoot_noise_log_bound
  have hρ0 : 0<ρ := lt_trans zero_lt_one hρ
  have hρi : 0<ρ⁻¹ := inv_pos.mpr hρ0
  have hρi1 : ρ⁻¹<1 := (inv_lt_one₀ hρ0).mpr hρ
  have hgeom := log_geom_zero hρi hρi1
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hg1 : Tendsto (fun n : ℕ => A*(Real.log (n+2:ℝ)*(ρ⁻¹)^(n+1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hgeom
    have hg2 : Tendsto (fun n : ℕ => Real.log (n+2:ℝ)*‖δ n‖) atTop (𝓝 0) := by
      simpa [mul_comm] using hδ
    have hg3 := hg1.add hg2
    have hb : Tendsto (fun n : ℕ => D*(A*(Real.log (n+2:ℝ)*(ρ⁻¹)^(n+1))+Real.log (n+2:ℝ)*‖δ n‖)) atTop (𝓝 0) := by
      simpa only [add_zero,mul_zero] using tendsto_const_nhds.mul hg3
    apply squeeze_zero (fun n => norm_nonneg _) _ hb
    intro n
    rw [norm_sub_rev]
    have hlog : 0≤Real.log (n+2:ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    calc
      _ ≤ D*Real.log (n+2:ℝ)*(best_error (-1) 1 n f+‖δ n‖) := hnoise n f (δ n)
      _ ≤ D*Real.log (n+2:ℝ)*(A*(ρ⁻¹)^(n+1)+‖δ n‖) :=
        mul_le_mul_of_nonneg_left (by linarith [hE n]) (by positivity)
      _ = _ := by ring
  · intro ρ' hρ' hlt
    have hρ'0 : 0<ρ' := lt_trans zero_lt_one hρ'
    have hr : 0<ρ'/ρ := div_pos hρ'0 hρ0
    have hr1 : ρ'/ρ<1 := (div_lt_one hρ0).mpr hlt
    have hratio := log_geom_zero hr hr1
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hratio.eventually_lt_const (by norm_num : (0:ℝ)<1))
    refine ⟨D*A,mul_nonneg hD.le hA,n₀,?_⟩
    intro n hn
    have h := hnoise n f 0
    rw [cheb_noisy_zero,norm_zero,add_zero] at h
    have hlog : 0≤Real.log (n+2:ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have he : (ρ⁻¹)^(n+1)= (ρ'/ρ)^(n+1)*(ρ'⁻¹)^(n+1) := by
      rw [← mul_pow]
      congr 1
      field_simp [hρ'0.ne',hρ0.ne']
    calc
      _ ≤ D*Real.log (n+2:ℝ)*(A*(ρ⁻¹)^(n+1)) := h.trans
        (mul_le_mul_of_nonneg_left (hE n) (by positivity))
      _ = (D*A)*(Real.log (n+2:ℝ)*(ρ'/ρ)^(n+1))*(ρ'⁻¹)^(n+1) := by rw [he]; ring
      _ ≤ (D*A)*1*(ρ'⁻¹)^(n+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn₀ n hn).le (by positivity)) (by positivity)
      _ = _ := by rw [mul_one]

end
end MathLibrary.ApproximationTheory
