import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import MathLibrary.ApproximationTheory.Alternation

/-! # Jackson's continuity modulus and quantitative approximation -/

namespace MathLibrary.ApproximationTheory
open Set Filter Metric Polynomial
open scoped Topology
noncomputable section

abbrev JacksonInterval := Set.Icc (-1:ℝ) 1

private def modulusPairs (r : ℝ) : Set (JacksonInterval × JacksonInterval) :=
  {p | |p.1.val-p.2.val|≤r}

private def oscillationValues (f : C(JacksonInterval,ℝ)) (r : ℝ) : Set ℝ :=
  (fun p : JacksonInterval × JacksonInterval => |f p.1-f p.2|) '' modulusPairs r

/-- The actual continuity modulus on the closed unit interval, as the supremum
of all function-value differences with distance at most the argument. -/
def jacksonModulus (f : C(JacksonInterval,ℝ)) (r : ℝ) : ℝ :=
  sSup (oscillationValues f r)

private def Jzero : JacksonInterval := ⟨0,by norm_num,by norm_num⟩

private theorem values_nonempty (f : C(JacksonInterval,ℝ)) {r : ℝ} (hr : 0≤r) :
    (oscillationValues f r).Nonempty :=
  ⟨0,⟨(Jzero,Jzero),by simpa [modulusPairs] using hr,by simp⟩⟩

private theorem values_bdd (f : C(JacksonInterval,ℝ)) (r : ℝ) :
    BddAbove (oscillationValues f r) := by
  refine ⟨2*‖f‖,?_⟩
  rintro z ⟨⟨x,y⟩,hm,rfl⟩
  have hx : |f x|≤‖f‖ := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
  have hy : |f y|≤‖f‖ := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f y
  calc
    _ ≤ |f x|+|f y| := abs_sub _ _
    _ ≤ 2*‖f‖ := by linarith

private theorem modulus_bound (f : C(JacksonInterval,ℝ)) {r : ℝ} (x y : JacksonInterval)
    (hxy : |x.val-y.val|≤r) : |f x-f y|≤jacksonModulus f r :=
  le_csSup (values_bdd f r) ⟨(x,y),hxy,rfl⟩

private theorem modulus_nonneg (f : C(JacksonInterval,ℝ)) {r : ℝ} (hr : 0≤r) :
    0≤jacksonModulus f r := by simpa using modulus_bound f Jzero Jzero (by simpa using hr)

/-- Math Workspace anchor: h-b34d56a869d6eb03
For nonnegative radii the supremum is an attained maximum over the actual
compact pair set, including radius zero. -/
theorem jackson_modulus_attained (f : C(JacksonInterval,ℝ)) {r : ℝ} (hr : 0≤r) :
    ∃ x y : JacksonInterval, |x.val-y.val|≤r ∧ jacksonModulus f r = |f x-f y| ∧
      ∀ u v : JacksonInterval, |u.val-v.val|≤r → |f u-f v|≤jacksonModulus f r := by
  have hc : IsCompact (modulusPairs r) := by
    apply IsClosed.isCompact
    apply isClosed_le
    · fun_prop
    · exact continuous_const
  have hn : (modulusPairs r).Nonempty := ⟨(Jzero,Jzero),by simpa [modulusPairs] using hr⟩
  obtain ⟨⟨x,y⟩,hm,hmax⟩ := hc.exists_isMaxOn hn
      (f:=fun p => |f p.1-f p.2|) (by fun_prop)
  refine ⟨x,y,hm,le_antisymm ?_ (modulus_bound f x y hm),fun u v => modulus_bound f u v⟩
  apply csSup_le (values_nonempty f hr)
  rintro z ⟨⟨u,v⟩,hv,rfl⟩
  exact hmax hv

/-- Math Workspace anchor: h-b34d56a869d6eb03
Monotonicity, zero radius, small-radius convergence and true Lipschitz bound. -/
theorem jackson_modulus_properties (f : C(JacksonInterval,ℝ)) :
    (∀ r s : ℝ, 0≤r → r≤s → jacksonModulus f r≤jacksonModulus f s) ∧
    jacksonModulus f 0=0 ∧
    Tendsto (jacksonModulus f) (𝓝[Set.Ici 0] 0) (𝓝 0) ∧
    (∀ L : ℝ, 0≤L → (∀ x y : JacksonInterval, |f x-f y|≤L*|x.val-y.val|) →
      ∀ r≥0, jacksonModulus f r≤L*r) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r s hr hrs
    obtain ⟨x,y,hxy,hval,_⟩ := jackson_modulus_attained f hr
    rw [hval]
    exact modulus_bound f x y (hxy.trans hrs)
  · obtain ⟨x,y,hxy,hval,_⟩ := jackson_modulus_attained f (le_rfl : (0:ℝ)≤0)
    have he : x=y := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hxy (abs_nonneg _))))
    simpa [he] using hval
  · apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
    refine ⟨δ,hδ,?_⟩
    intro r hr hd
    change 0≤r at hr
    change |r-0|<δ at hd
    rw [sub_zero,abs_of_nonneg hr] at hd
    obtain ⟨x,y,hxy,he,_⟩ := jackson_modulus_attained f hr
    have hdist : dist x y <δ := by simpa [Subtype.dist_eq,Real.dist_eq] using hxy.trans_lt hd
    have hlt := huc hdist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (modulus_nonneg f hr),he]
    exact hlt
  · intro L hL hlip r hr
    obtain ⟨x,y,hxy,hval,_⟩ := jackson_modulus_attained f hr
    rw [hval]
    exact (hlip x y).trans (mul_le_mul_of_nonneg_left hxy hL)

private theorem oscillation_nat_steps (f : C(JacksonInterval,ℝ)) {δ : ℝ} (hδ : 0<δ)
    (k : ℕ) (x y : JacksonInterval) (hxy : |x.val-y.val|≤(k:ℝ)*δ) :
    |f x-f y|≤(k:ℝ)*jacksonModulus f δ := by
  induction k generalizing x y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hxy ⊢
    have he : x=y := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hxy (abs_nonneg _))))
    simp [he]
  | succ k ih =>
    let t : ℝ := (k:ℝ)/(k+1)
    have ht0 : 0≤t := by dsimp [t]; positivity
    have ht1 : t≤1 := (div_le_one (by positivity : (0:ℝ)<k+1)).mpr (by linarith)
    let zval : ℝ := (1-t)*x.val+t*y.val
    have hzx : -1≤zval := by
      have h1 := mul_le_mul_of_nonneg_left x.property.1 (sub_nonneg.mpr ht1)
      have h2 := mul_le_mul_of_nonneg_left y.property.1 ht0
      dsimp [zval]
      nlinarith
    have hzy : zval≤1 := by
      have h1 := mul_le_mul_of_nonneg_left x.property.2 (sub_nonneg.mpr ht1)
      have h2 := mul_le_mul_of_nonneg_left y.property.2 ht0
      dsimp [zval]
      nlinarith
    let z : JacksonInterval := ⟨zval,hzx,hzy⟩
    have h1 : |x.val-z.val|≤(k:ℝ)*δ := by
      change |x.val-zval|≤_
      have he : x.val-zval=t*(x.val-y.val) := by dsimp [zval]; ring
      rw [he,abs_mul,abs_of_nonneg ht0]
      calc
        _ ≤ t*((k+1:ℝ)*δ) := by
          apply mul_le_mul_of_nonneg_left _ ht0
          simpa [Nat.cast_succ] using hxy
        _ = _ := by dsimp [t]; field_simp
    have h2 : |z.val-y.val|≤δ := by
      change |zval-y.val|≤_
      have he : zval-y.val=(1-t)*(x.val-y.val) := by dsimp [zval]; ring
      rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht1)]
      calc
        _ ≤ (1-t)*((k+1:ℝ)*δ) := by
          apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht1)
          simpa [Nat.cast_succ] using hxy
        _ = δ := by dsimp [t]; field_simp; ring
    calc
      _ ≤ |f x-f z|+|f z-f y| := abs_sub_le _ _ _
      _ ≤ (k:ℝ)*jacksonModulus f δ+jacksonModulus f δ :=
        add_le_add (ih x z h1) (modulus_bound f z y h2)
      _ = _ := by push_cast; ring

/-- Math Workspace anchor: h-ad040ee035bfe238
Exact ceiling subdivision of arbitrarily long spans and its linear bound,
including the zero-radius boundary. -/
theorem jackson_modulus_subdivision (f : C(JacksonInterval,ℝ)) {δ r : ℝ}
    (hδ : 0<δ) (hr : 0≤r) :
    jacksonModulus f r ≤ (⌈r/δ⌉₊:ℝ)*jacksonModulus f δ ∧
    (⌈r/δ⌉₊:ℝ)*jacksonModulus f δ≤(1+r/δ)*jacksonModulus f δ := by
  obtain ⟨x,y,hxy,hval,_⟩ := jackson_modulus_attained f hr
  have hceil : r≤(⌈r/δ⌉₊:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  refine ⟨?_,?_⟩
  · rw [hval]
    exact oscillation_nat_steps f hδ _ x y (hxy.trans hceil)
  · apply mul_le_mul_of_nonneg_right _ (modulus_nonneg f hδ.le)
    linarith [Nat.ceil_lt_add_one (div_nonneg hr hδ.le)]


/-- Grid radius for n+2 alternating nodes. -/
def jacksonRadius (n : ℕ) : ℝ := 1/(n+1:ℝ)

private theorem radius_pos (n : ℕ) : 0<jacksonRadius n := by unfold jacksonRadius; positivity

private def jacksonGrid (n : ℕ) (i : Fin (n+2)) : JacksonInterval :=
  ⟨-1+2*jacksonRadius n*i.val,by
      have h : 0≤2*jacksonRadius n*(i.val:ℝ) := mul_nonneg (by linarith [radius_pos n]) (Nat.cast_nonneg _)
      linarith,
    by
      have hi : (i.val:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show i.val≤n+1 by omega)
      have h := mul_le_mul_of_nonneg_left hi (show 0≤2*jacksonRadius n by linarith [radius_pos n])
      have he : 2*jacksonRadius n*((n:ℝ)+1)=2 := by unfold jacksonRadius; field_simp
      linarith⟩

private theorem grid_strict (n : ℕ) : StrictMono (fun i : Fin (n+2) => (jacksonGrid n i).val) := by
  intro i j hij
  have hv : (i.val:ℝ)<j.val := by exact_mod_cast hij
  have h := mul_lt_mul_of_pos_left hv (show 0<2*jacksonRadius n by linarith [radius_pos n])
  change -1+2*jacksonRadius n*i.val < -1+2*jacksonRadius n*j.val
  linarith

private def evenGrid (n : ℕ) : Set ℝ :=
  {x | ∃ i : Fin (n+2), i.val%2=0 ∧ x=(jacksonGrid n i).val}

private theorem evenGrid_nonempty (n : ℕ) : (evenGrid n).Nonempty :=
  ⟨(jacksonGrid n 0).val,0,by simp,rfl⟩

/-- A genuine Lipschitz sawtooth, written as capped distance to the even nodes.
The clipping also fixes the endpoint behavior, with no assumptions about untested points. -/
def jacksonSawValue (n : ℕ) (x : ℝ) : ℝ :=
  max (-jacksonRadius n) (jacksonRadius n - Metric.infDist x (evenGrid n))

private theorem saw_lip (n : ℕ) : LipschitzWith 1 (jacksonSawValue n) := by
  have h1 := LipschitzWith.const (-jacksonRadius n) (α:=ℝ)
  have h2 := (LipschitzWith.const (jacksonRadius n) (α:=ℝ)).sub (Metric.lipschitz_infDist_pt (evenGrid n))
  simpa [jacksonSawValue] using h1.max h2

def jacksonSaw (n : ℕ) : C(JacksonInterval,ℝ) :=
  ⟨fun x => jacksonSawValue n x.val,(saw_lip n).continuous.comp continuous_subtype_val⟩

private theorem saw_bound (n : ℕ) (x : ℝ) : |jacksonSawValue n x|≤jacksonRadius n := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith [radius_pos n]) (by
    linarith [Metric.infDist_nonneg (x:=x) (s:=evenGrid n)])⟩

private theorem saw_even (n : ℕ) (i : Fin (n+2)) (hi : i.val%2=0) :
    jacksonSaw n (jacksonGrid n i)=jacksonRadius n := by
  change max (-jacksonRadius n) (jacksonRadius n-Metric.infDist (jacksonGrid n i).val (evenGrid n))=_
  rw [Metric.infDist_zero_of_mem (show (jacksonGrid n i).val∈evenGrid n from ⟨i,hi,rfl⟩),sub_zero]
  exact max_eq_right (by linarith [radius_pos n])

private theorem saw_odd (n : ℕ) (i : Fin (n+2)) (hi : i.val%2=1) :
    jacksonSaw n (jacksonGrid n i)= -jacksonRadius n := by
  have hd : 2*jacksonRadius n ≤ Metric.infDist (jacksonGrid n i).val (evenGrid n) := by
    apply (Metric.le_infDist (evenGrid_nonempty n)).mpr
    rintro z ⟨j,hj,rfl⟩
    have hnum : 1≤|(i.val:ℝ)-j.val| := by
      have hne : i.val≠j.val := by omega
      rcases lt_or_gt_of_ne hne with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
        have hcast : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        have hcast : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
        linarith
    rw [Real.dist_eq]
    change 2*jacksonRadius n ≤ |(-1+2*jacksonRadius n*i.val)-(-1+2*jacksonRadius n*j.val)|
    rw [show (-1+2*jacksonRadius n*(i.val:ℝ))-(-1+2*jacksonRadius n*(j.val:ℝ)) =
      2*jacksonRadius n*((i.val:ℝ)-j.val) by ring,abs_mul,
      abs_of_pos (show 0<2*jacksonRadius n by linarith [radius_pos n])]
    simpa using mul_le_mul_of_nonneg_left hnum (show 0≤2*jacksonRadius n by linarith [radius_pos n])
  change max (-jacksonRadius n) (jacksonRadius n-Metric.infDist (jacksonGrid n i).val (evenGrid n))=_
  exact max_eq_left (by linarith)

private theorem saw_extrema (n : ℕ) (i : Fin (n+2)) :
    jacksonSaw n (jacksonGrid n i)=(-1:ℝ)^i.val*jacksonRadius n := by
  by_cases hi : i.val%2=0
  · rw [saw_even n i hi,Even.neg_one_pow (Nat.even_iff.mpr hi),one_mul]
  · have ho : i.val%2=1 := by omega
    rw [saw_odd n i ho,Odd.neg_one_pow (Nat.odd_iff.mpr ho),neg_one_mul]

private theorem saw_norm (n : ℕ) : ‖jacksonSaw n‖=jacksonRadius n := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (radius_pos n).le).mpr
    intro x
    exact saw_bound n x.val
  · have he := ContinuousMap.norm_coe_le_norm (jacksonSaw n) (jacksonGrid n 0)
    rw [saw_even n 0 (by simp),Real.norm_eq_abs,abs_of_pos (radius_pos n)] at he
    exact he

/-- Math Workspace anchor: h-05b78507c156a9cb
The exact Lipschitz lower witness: the explicit continuous 1-Lipschitz
sawtooth has true best error 1/(n+1), attained uniquely by the zero polynomial. -/
theorem jackson_lipschitz_lower_witness (n : ℕ) :
    (∀ x y : JacksonInterval, |jacksonSaw n x-jacksonSaw n y|≤|x.val-y.val|) ∧
    best_error (-1) 1 n (jacksonSaw n)=jacksonRadius n ∧
    ∀ p : ℝ[X], p.natDegree≤n →
      jacksonRadius n ≤ intervalError (jacksonSaw n) p ∧
      (intervalError (jacksonSaw n) p=jacksonRadius n ↔ p=0) := by
  have hzero : intervalError (jacksonSaw n) 0=jacksonRadius n := by
    have hh : (0:ℝ[X]).toContinuousMapOn (Set.Icc (-1:ℝ) 1)=0 := by ext x; simp
    rw [intervalError,hh,sub_zero,saw_norm]
  have halt : HasPolynomialAlternation n (jacksonSaw n) 0 := by
    refine ⟨by change 0 < intervalError _ _; rw [hzero]; exact radius_pos _,jacksonGrid n,grid_strict n,1,Or.inl rfl,?_⟩
    intro i
    change jacksonSaw n (jacksonGrid n i)-(0:ℝ[X]).eval _ =
      1*(-1:ℝ)^i.val*intervalError (jacksonSaw n) 0
    simp only [eval_zero,sub_zero,one_mul,hzero]
    exact saw_extrema n i
  have hmin (p : ℝ[X]) (hp : p.natDegree≤n) :
      jacksonRadius n ≤ intervalError (jacksonSaw n) p ∧
      (intervalError (jacksonSaw n) p=jacksonRadius n ↔ p=0) := by
    simpa only [hzero] using polynomial_alternation_sufficient_unique (jacksonSaw n) 0 (by simp) halt p hp
  refine ⟨?_,?_,hmin⟩
  · intro x y
    simpa [jacksonSaw,Real.dist_eq] using (saw_lip n).dist_le_mul x.val y.val
  · obtain ⟨p,hp,hval,hbest⟩ := best_polynomial (-1) 1 n (jacksonSaw n)
    change intervalError (jacksonSaw n) p=best_error (-1) 1 n (jacksonSaw n) at hval
    have hle : intervalError (jacksonSaw n) p ≤ intervalError (jacksonSaw n) 0 := hbest 0 (by simp)
    rw [← hval]
    rw [hzero] at hle
    exact le_antisymm hle (hmin p hp).1


/-- The scaled sawtooth for the Hölder unit class. -/
def holderSaw (n : ℕ) (α : ℝ) : C(JacksonInterval,ℝ) :=
  ((2*jacksonRadius n)^α/(2*jacksonRadius n)) • jacksonSaw n

/-- Math Workspace anchor: h-57f2dfe6f5ca8b2f
Exact lower witness for the Hölder unit class, with the global Hölder
condition on every pair (not just adjacent nodes). -/
theorem jackson_holder_lower_witness (n : ℕ) (α : ℝ) (hα0 : 0<α) (hα1 : α≤1) :
    (∀ x y : JacksonInterval, |holderSaw n α x-holderSaw n α y|≤|x.val-y.val|^α) ∧
    best_error (-1) 1 n (holderSaw n α)=(2*jacksonRadius n)^α/2 ∧
    ∀ p : ℝ[X], p.natDegree≤n →
      (2*jacksonRadius n)^α/2 ≤ intervalError (holderSaw n α) p ∧
      (intervalError (holderSaw n α) p=(2*jacksonRadius n)^α/2 ↔ p=0) := by
  let a := jacksonRadius n
  let b := (2*a)^α/2
  let scale := (2*a)^α/(2*a)
  have ha : 0<a := radius_pos n
  have hscale : 0<scale := div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
  have hb : 0<b := div_pos (Real.rpow_pos_of_pos (by linarith) _) (by norm_num)
  have hscalea : scale*a=b := by dsimp [scale,b]; field_simp
  have hval (x : JacksonInterval) : holderSaw n α x = scale*jacksonSaw n x := rfl
  have hzero : intervalError (holderSaw n α) 0=b := by
    have hh : (0:ℝ[X]).toContinuousMapOn (Set.Icc (-1:ℝ) 1)=0 := by ext x; simp
    rw [intervalError,hh,sub_zero]
    change ‖scale • jacksonSaw n‖=b
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hscale,saw_norm]
    exact hscalea
  have halt : HasPolynomialAlternation n (holderSaw n α) 0 := by
    refine ⟨by change 0 < intervalError _ _; rw [hzero]; exact hb,
      jacksonGrid n,grid_strict n,1,Or.inl rfl,?_⟩
    intro i
    change holderSaw n α (jacksonGrid n i)-(0:ℝ[X]).eval _ =
      1*(-1:ℝ)^i.val*intervalError (holderSaw n α) 0
    rw [eval_zero,sub_zero,one_mul,hzero,hval,saw_extrema]
    change scale*((-1:ℝ)^i.val*a)=(-1:ℝ)^i.val*b
    rw [← hscalea]
    ring
  have hmin (p : ℝ[X]) (hp : p.natDegree≤n) :
      b ≤ intervalError (holderSaw n α) p ∧
      (intervalError (holderSaw n α) p=b ↔ p=0) := by
    simpa only [hzero] using polynomial_alternation_sufficient_unique (holderSaw n α) 0 (by simp) halt p hp
  refine ⟨?_,?_,hmin⟩
  · intro x y
    let d := |x.val-y.val|
    have hd : 0≤d := abs_nonneg _
    rw [hval,hval,← mul_sub,abs_mul,abs_of_pos hscale]
    have hL : |jacksonSaw n x-jacksonSaw n y|≤d := (jackson_lipschitz_lower_witness n).1 x y
    have hB : |jacksonSaw n x-jacksonSaw n y|≤2*a := by
      exact (abs_sub _ _).trans (by
        have Hx := saw_bound n x.val
        have Hy := saw_bound n y.val
        change |jacksonSaw n x|≤a at Hx
        change |jacksonSaw n y|≤a at Hy
        linarith)
    change scale*|jacksonSaw n x-jacksonSaw n y|≤d^α
    by_cases hsmall : d≤2*a
    · have hfrac : d/(2*a)≤1 := (div_le_one (by linarith)).mpr hsmall
      have hpow : d/(2*a) ≤ (d/(2*a))^α := by
        conv_lhs => rw [← Real.rpow_one (d/(2*a))]
        apply Real.rpow_le_rpow_of_exponent_ge_of_imp (div_nonneg hd (by linarith)) hfrac hα1
        norm_num
      calc
        _ ≤ scale*d := mul_le_mul_of_nonneg_left hL hscale.le
        _ = (d/(2*a))*(2*a)^α := by dsimp [scale]; ring
        _ ≤ (d/(2*a))^α*(2*a)^α := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by linarith) _)
        _ = d^α := by rw [Real.div_rpow hd (by linarith)]; field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0<2*a) α)]
    · calc
        _ ≤ scale*(2*a) := mul_le_mul_of_nonneg_left hB hscale.le
        _ = (2*a)^α := by dsimp [scale]; field_simp
        _ ≤ d^α := Real.rpow_le_rpow (by linarith) (le_of_not_ge hsmall) hα0.le
  · obtain ⟨p,hp,hval,hbest⟩ := best_polynomial (-1) 1 n (holderSaw n α)
    change intervalError (holderSaw n α) p=best_error (-1) 1 n (holderSaw n α) at hval
    change best_error (-1) 1 n (holderSaw n α)=b
    rw [← hval]
    have hle : intervalError (holderSaw n α) p ≤ intervalError (holderSaw n α) 0 := hbest 0 (by simp)
    rw [hzero] at hle
    exact le_antisymm hle (hmin p hp).1


open scoped BigOperators

/-- The actual finite exponential sum S_m. The equivalent geometric power
representation is used to prove the two pointwise bounds. -/
def jacksonS (m : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, Complex.exp (Complex.I*(t:ℂ)) ^ j

private theorem jacksonS_exp_sum (m : ℕ) (t : ℝ) :
    jacksonS m t = ∑ j ∈ Finset.range m, Complex.exp ((j:ℂ)*Complex.I*(t:ℂ)) := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (j:ℂ)*Complex.I*(t:ℂ)=(j:ℂ)*(Complex.I*(t:ℂ)) by ring,Complex.exp_nat_mul]

private theorem jacksonS_at_zero (m : ℕ) : jacksonS m 0 = m := by
  simp [jacksonS]

private theorem jacksonS_continuous (m : ℕ) : Continuous (jacksonS m) := by
  unfold jacksonS
  fun_prop

/-- The two actual pointwise kernel numerator estimates used in the textbook. -/
theorem jacksonS_pointwise_bounds (m : ℕ) (t : ℝ) :
    ‖jacksonS m t‖≤m ∧ (0 < |t| → |t| ≤ Real.pi → ‖jacksonS m t‖≤Real.pi/|t|) := by
  constructor
  · calc
      _ ≤ ∑ j ∈ Finset.range m, ‖Complex.exp (Complex.I*(t:ℂ)) ^ j‖ := norm_sum_le _ _
      _ = m := by simp [norm_pow,Complex.norm_exp_I_mul_ofReal]
  · intro ht hπ
    let z := Complex.exp (Complex.I*(t:ℂ))
    have hz : ‖z‖=1 := Complex.norm_exp_I_mul_ofReal t
    have geom : jacksonS m t*(z-1)=z^m-1 := geom_sum_mul z m
    have hnum : ‖z^m-1‖ ≤ 2 := by
      calc
        _ ≤ ‖z^m‖+‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [hz,norm_pow]; norm_num
    have hs : 0≤|t|/2 := by positivity
    have hsp : |t|/2≤Real.pi/2 := by linarith
    have hsin := Real.mul_le_sin hs hsp
    have hden : 2*|t|/Real.pi ≤ ‖z-1‖ := by
      change _ ≤ ‖Complex.exp (Complex.I*(t:ℂ))-1‖
      rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),
        Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [abs_div]; norm_num; linarith : |t/2|≤Real.pi),
        abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      convert mul_le_mul_of_nonneg_left hsin (by norm_num : 0≤(2:ℝ)) using 1; ring
    have hprod : ‖jacksonS m t‖*‖z-1‖≤2 := by rw [← norm_mul,geom]; exact hnum
    have hbound := (mul_le_mul_of_nonneg_left hden (norm_nonneg (jacksonS m t))).trans hprod
    apply (le_div_iff₀ ht).mpr
    have hcalc : ‖jacksonS m t‖*(2*|t|/Real.pi)=
        (2*(‖jacksonS m t‖*|t|))/Real.pi := by ring
    rw [hcalc,div_le_iff₀ Real.pi_pos] at hbound
    linarith


private theorem jacksonS_cross (m : ℕ) (t : ℝ) :
    (jacksonS m t * (starRingEnd ℂ) (Complex.exp ((m:ℂ)*Complex.I*(t:ℂ)))).re =
      ∑ j ∈ Finset.range m, Real.cos ((j+1:ℝ)*t) := by
  rw [jacksonS_exp_sum,Finset.sum_mul,Complex.re_sum,← Finset.sum_range_reflect (fun j : ℕ => Real.cos ((j+1:ℝ)*t)) m]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j<m := Finset.mem_range.mp hj
  have hconj : (starRingEnd ℂ) (Complex.exp ((m:ℂ)*Complex.I*(t:ℂ))) =
      Complex.exp (-(m:ℂ)*Complex.I*(t:ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [mul_neg,neg_mul]
  rw [hconj,← Complex.exp_add]
  have he : (j:ℂ)*Complex.I*(t:ℂ)+(-(m:ℂ))*Complex.I*(t:ℂ) =
      (((j:ℝ)-(m:ℝ))*t:ℝ) * Complex.I := by
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_re,← Real.cos_neg]
  congr 1
  have hh : ((m-1-j:ℕ):ℝ) = (m:ℝ)-1-j := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    norm_num
  rw [hh]
  ring

/-- A finite, exact cosine expansion for the squared magnitude of S_m. -/
theorem jacksonS_squared_cosine (m : ℕ) (t : ℝ) :
    ‖jacksonS m t‖^2 = m + 2 * ∑ j ∈ Finset.range m, ((m:ℝ)-(j+1))*Real.cos ((j+1:ℝ)*t) := by
  induction m with
  | zero => simp [jacksonS]
  | succ m ih =>
    have hs : jacksonS (m+1) t=jacksonS m t+Complex.exp ((m:ℂ)*Complex.I*(t:ℂ)) := by
      rw [jacksonS_exp_sum,Finset.sum_range_succ,← jacksonS_exp_sum]
    rw [hs,← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,jacksonS_cross,ih]
    have hnorm : ‖Complex.exp ((m:ℂ)*Complex.I*(t:ℂ))‖=1 := by
      convert Complex.norm_exp_ofReal_mul_I ((m:ℝ)*t) using 1
      push_cast
      ring_nf
    rw [hnorm,one_pow,Finset.sum_range_succ]
    push_cast
    have hsum :
        (∑ j ∈ Finset.range m, (((m:ℝ)+1)-(j+1))*Real.cos ((j+1:ℝ)*t)) =
        (∑ j ∈ Finset.range m, ((m:ℝ)-(j+1))*Real.cos ((j+1:ℝ)*t))+
        ∑ j ∈ Finset.range m, Real.cos ((j+1:ℝ)*t) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum]
    ring


open MeasureTheory
open scoped Interval

private theorem int_cos_int (k : ℤ) :
    (∫ t in -Real.pi..Real.pi, Real.cos ((k:ℝ)*t)) =
      if k=0 then 2*Real.pi else 0 := by
  by_cases hk : k=0
  · subst k
    simp
    ring
  · have hkR : (k:ℝ)≠0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left _ hkR,integral_cos]
    have h1 : Real.sin ((k:ℝ)*Real.pi)=0 := Real.sin_int_mul_pi k
    have h2 : Real.sin ((k:ℝ)*(-Real.pi))=0 := by
      rw [mul_neg,Real.sin_neg,h1,neg_zero]
    simp [h1,hk]

private theorem int_cos_nat (k : ℕ) (hk : 0<k) :
    (∫ t in -Real.pi..Real.pi, Real.cos ((k:ℝ)*t))=0 := by
  have h := int_cos_int (k:ℤ)
  rw [if_neg (by exact_mod_cast ne_of_gt hk)] at h
  exact_mod_cast h

private theorem int_cos_product (j k : ℕ) (hj : 0<j) (hk : 0<k) :
    (∫ t in -Real.pi..Real.pi, Real.cos ((j:ℝ)*t)*Real.cos ((k:ℝ)*t)) =
      if j=k then Real.pi else 0 := by
  have hf : (fun t : ℝ => Real.cos ((j:ℝ)*t)*Real.cos ((k:ℝ)*t)) =
      fun t : ℝ => (1/2:ℝ)*(Real.cos (((j:ℤ)-(k:ℤ):ℤ)*t)+Real.cos (((j+k:ℕ):ℝ)*t)) := by
    funext t
    push_cast
    rw [sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    ring
  rw [hf,intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by
    apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [int_cos_int,int_cos_nat _ (by omega)]
  split_ifs with he1 he2 he3
  · ring
  · exact (he2 (by omega)).elim
  · exact (he1 (by omega)).elim
  · ring

private def cosWeight (m j : ℕ) : ℝ := (m:ℝ)-(j+1)

private def cosineWeightedSum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, cosWeight m j * Real.cos ((j+1:ℝ)*t)

private theorem cosineWeightedSum_cont (m : ℕ) : Continuous (cosineWeightedSum m) := by
  unfold cosineWeightedSum
  fun_prop

private theorem int_weighted_sum (m : ℕ) :
    (∫ t in -Real.pi..Real.pi, cosineWeightedSum m t)=0 := by
  unfold cosineWeightedSum
  rw [intervalIntegral.integral_finset_sum (fun j hj => by apply Continuous.intervalIntegrable; fun_prop)]
  apply Finset.sum_eq_zero
  intro j hj
  rw [intervalIntegral.integral_const_mul]
  have he : (∫ t in -Real.pi..Real.pi, Real.cos ((j+1:ℝ)*t))=0 := by
    simpa [Nat.cast_succ] using int_cos_nat (j+1) (by omega)
  rw [he,mul_zero]

private theorem int_weighted_square (m : ℕ) :
    (∫ t in -Real.pi..Real.pi, cosineWeightedSum m t*cosineWeightedSum m t) =
      Real.pi * ∑ j ∈ Finset.range m, (cosWeight m j)^2 := by
  have eqfun : (fun t => cosineWeightedSum m t*cosineWeightedSum m t) =
      fun t => ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        (cosWeight m j*cosWeight m k)*(Real.cos ((j+1:ℝ)*t)*Real.cos ((k+1:ℝ)*t)) := by
    funext t
    unfold cosineWeightedSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [eqfun,intervalIntegral.integral_finset_sum (fun j hj => by
    apply Continuous.intervalIntegrable; fun_prop),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_finset_sum (fun k hk => by apply Continuous.intervalIntegrable; fun_prop)]
  have hI (k : ℕ) : (∫ t in -Real.pi..Real.pi,
      (cosWeight m j*cosWeight m k)*(Real.cos ((j+1:ℝ)*t)*Real.cos ((k+1:ℝ)*t))) =
        (cosWeight m j*cosWeight m k)*(if j=k then Real.pi else 0) := by
    rw [intervalIntegral.integral_const_mul]
    have he := int_cos_product (j+1) (k+1) (by omega) (by omega)
    simp only [Nat.cast_succ,Nat.succ.injEq] at he
    rw [he]
  simp_rw [hI]
  rw [Finset.sum_eq_single j]
  · simp; ring
  · intro k hk hne
    simp [Ne.symm hne]
  · intro h
    exact (h hj).elim

private theorem sum_squares_range (m : ℕ) :
    6*(∑ j ∈ Finset.range m, (j:ℝ)^2) = (m:ℝ)*((m:ℝ)-1)*(2*(m:ℝ)-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

private theorem sum_weights_square (m : ℕ) :
    6*(∑ j ∈ Finset.range m, (cosWeight m j)^2) = (m:ℝ)*((m:ℝ)-1)*(2*(m:ℝ)-1) := by
  have hsum : (∑ j ∈ Finset.range m, (cosWeight m j)^2) = ∑ j ∈ Finset.range m, (j:ℝ)^2 := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => (j:ℝ)^2) m]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := Finset.mem_range.mp hj
    unfold cosWeight
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    congr 1
    norm_num
    ring
  rw [hsum,sum_squares_range]

/-- The actual normalizing integral, with the textbook's factor 1/(2π). -/
def jacksonZ (m : ℕ) : ℝ :=
  (∫ t in -Real.pi..Real.pi, ‖jacksonS m t‖^4)/(2*Real.pi)

/-- The exact normalization follows by integrating the genuine cosine
expansion, with integer-frequency orthogonality. -/
theorem jacksonZ_exact (m : ℕ) : jacksonZ m=(2*(m:ℝ)^3+m)/3 := by
  let c := cosineWeightedSum m
  have hc : Continuous c := cosineWeightedSum_cont m
  have heq : (fun t => ‖jacksonS m t‖^4) =
      fun t => (m:ℝ)^2 + 4*(m:ℝ)*c t + 4*(c t*c t) := by
    funext t
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,jacksonS_squared_cosine]
    change ((m:ℝ)+2*c t)^2=_
    ring
  unfold jacksonZ
  rw [heq,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change ((Real.pi-(-Real.pi))*(m:ℝ)^2+
    (4*(m:ℝ))*(∫ t in -Real.pi..Real.pi, cosineWeightedSum m t)+
    4*(∫ t in -Real.pi..Real.pi, cosineWeightedSum m t*cosineWeightedSum m t))/(2*Real.pi)=_
  rw [int_weighted_sum,int_weighted_square]
  have hss := sum_weights_square m
  apply (div_eq_iff (by positivity : (2*Real.pi)≠0)).mpr
  rw [show (∑ j ∈ Finset.range m, (cosWeight m j)^2) =
    (m:ℝ)*((m:ℝ)-1)*(2*(m:ℝ)-1)/6 by linarith]
  ring


/-- The actual normalized Jackson kernel. -/
def jacksonJ (m : ℕ) (t : ℝ) : ℝ := ‖jacksonS m t‖^4/jacksonZ m

private theorem Z_pos {m : ℕ} (hm : 0<m) : 0<jacksonZ m := by
  rw [jacksonZ_exact]
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  positivity

private theorem Z_lower (m : ℕ) : (2:ℝ)/3*(m:ℝ)^3 ≤ jacksonZ m := by
  rw [jacksonZ_exact]
  have hmr : 0≤(m:ℝ) := Nat.cast_nonneg _
  linarith

private theorem jacksonJ_cont (m : ℕ) : Continuous (jacksonJ m) := by
  unfold jacksonJ
  have hS := jacksonS_continuous m
  fun_prop

private theorem jacksonS_fourth_even (m : ℕ) (t : ℝ) :
    ‖jacksonS m (-t)‖^4=‖jacksonS m t‖^4 := by
  have h : ‖jacksonS m (-t)‖^2=‖jacksonS m t‖^2 := by
    simp only [jacksonS_squared_cosine,mul_neg,Real.cos_neg]
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,h]

private theorem int_S_fourth_weighted_even (m : ℕ) :
    (∫ t in -Real.pi..Real.pi, |t| *‖jacksonS m t‖^4) =
      2*(∫ t in 0..Real.pi, t*‖jacksonS m t‖^4) := by
  let F (t : ℝ) := |t| *‖jacksonS m t‖^4
  have hcont : Continuous F := by
    dsimp [F]
    have h := jacksonS_continuous m
    fun_prop
  have hEven (t : ℝ) : F (-t)=F t := by simp [F,jacksonS_fourth_even]
  have H : (∫ t in -Real.pi..0,F t)=(∫ t in 0..Real.pi,F t) := by
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) F
    simp only [neg_zero] at h
    simpa only [hEven] using h.symm
  have Hpos : (∫ t in 0..Real.pi,F t)=(∫ t in 0..Real.pi,t*‖jacksonS m t‖^4) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    simp [F,abs_of_nonneg ht.1]
  change (∫ t in -Real.pi..Real.pi,F t)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ 0)
    (hcont.intervalIntegrable 0 _),H,Hpos]
  ring

private theorem int_S_fourth_half_bound {m : ℕ} (hm : 0<m) :
    (∫ t in 0..Real.pi, t*‖jacksonS m t‖^4) ≤ Real.pi^2 * (m:ℝ)^2 := by
  let τ := Real.pi/(m:ℝ)
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have hτ : 0<τ := div_pos Real.pi_pos hmR
  have hτπ : τ≤Real.pi := div_le_self Real.pi_pos.le hm1
  let F (t : ℝ) := t*‖jacksonS m t‖^4
  have hF : Continuous F := by
    dsimp [F]; have hS := jacksonS_continuous m; fun_prop
  have hsmall :
      (∫ t in 0..τ,F t)≤(∫ t in 0..τ, (m:ℝ)^4*t) := by
    apply intervalIntegral.integral_mono_on hτ.le (hF.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    dsimp [F]
    rw [mul_comm ((m:ℝ)^4)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (jacksonS_pointwise_bounds m t).1 _) ht.1
  have hlarge :
      (∫ t in τ..Real.pi,F t)≤(∫ t in τ..Real.pi, Real.pi^4*t^(-3:ℤ)) := by
    have hc : ContinuousOn (fun t : ℝ => t^(-3:ℤ)) [[τ,Real.pi]] := by
      apply ContinuousOn.zpow₀ continuousOn_id
      intro t ht
      rw [Set.uIcc_of_le hτπ] at ht
      exact Or.inl (ne_of_gt (hτ.trans_le ht.1))
    apply intervalIntegral.integral_mono_on hτπ (hF.intervalIntegrable _ _)
      ((continuousOn_const.mul hc).intervalIntegrable)
    intro t ht
    have htp : 0<t := hτ.trans_le ht.1
    have hnorm := (jacksonS_pointwise_bounds m t).2 (abs_pos.mpr htp.ne') (by simpa [abs_of_pos htp] using ht.2)
    rw [abs_of_pos htp] at hnorm
    dsimp [F]
    calc
      _ ≤ t*(Real.pi/t)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hnorm _) htp.le
      _ = _ := by rw [zpow_neg]; field_simp
  rw [show (∫ t in 0..Real.pi,t*‖jacksonS m t‖^4)=(∫ t in 0..Real.pi,F t) by rfl,
    ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ τ) (hF.intervalIntegrable τ _)]
  apply le_trans (add_le_add hsmall hlarge)
  rw [intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const_mul]
  have hpowint : (∫ t in τ..Real.pi,t^(-3:ℤ))=(τ^(-2:ℤ)-Real.pi^(-2:ℤ))/2 := by
    rw [integral_zpow (Or.inr ⟨by norm_num,by
      rw [Set.uIcc_of_le hτπ]
      intro he
      exact (not_le_of_gt hτ) he.1⟩)]
    norm_num
    ring
  rw [hpowint]
  norm_num [zpow_neg,zpow_natCast]
  dsimp [τ]
  have hformula : (m:ℝ)^4*(Real.pi/(m:ℝ))^2/2 +
    Real.pi^4 * (((Real.pi/(m:ℝ))^2)⁻¹ - (Real.pi^2)⁻¹)/2 =
      Real.pi^2 * ((m:ℝ)^2-1/2) := by
    field_simp; ring
  have hmEq : (m:ℝ)^4*((Real.pi/(m:ℝ))^2/2) +
    Real.pi^4 * ((((Real.pi/(m:ℝ))^2)⁻¹-(Real.pi^2)⁻¹)/2) =
      Real.pi^2*((m:ℝ)^2-1/2) := by
    calc
      _ = (m:ℝ)^4*(Real.pi/(m:ℝ))^2/2 + Real.pi^4 * (((Real.pi/(m:ℝ))^2)⁻¹ - (Real.pi^2)⁻¹)/2 := by ring
      _ = _ := hformula
  change (m:ℝ)^4*((Real.pi/(m:ℝ))^2/2) +
    Real.pi^4 * ((((Real.pi/(m:ℝ))^2)⁻¹-(Real.pi^2)⁻¹)/2) ≤ Real.pi^2*(m:ℝ)^2
  apply le_trans hmEq.le
  nlinarith [sq_nonneg Real.pi]

/-- Normalization and first absolute moment for the true Jackson kernel. -/
theorem jacksonJ_calibration {m : ℕ} (hm : 0<m) :
    jacksonZ m=(2*(m:ℝ)^3+m)/3 ∧
    (∀ t, 0≤jacksonJ m t) ∧
    (∀ t, jacksonJ m (-t)=jacksonJ m t) ∧
    (∫ t in -Real.pi..Real.pi, jacksonJ m t)/(2*Real.pi)=1 ∧
    (∫ t in -Real.pi..Real.pi, |t| *jacksonJ m t)/(2*Real.pi)≤3*Real.pi/(2*(m:ℝ)) := by
  have hZ := Z_pos hm
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  refine ⟨jacksonZ_exact _,fun t => div_nonneg (by positivity) hZ.le,
    fun t => by simp [jacksonJ,jacksonS_fourth_even],?_,?_⟩
  · unfold jacksonJ
    rw [intervalIntegral.integral_div,div_right_comm,← jacksonZ]
    exact div_self hZ.ne'
  · have hnum : (∫ t in -Real.pi..Real.pi, |t| *‖jacksonS m t‖^4)/(2*Real.pi) ≤
        Real.pi*(m:ℝ)^2 := by
      rw [int_S_fourth_weighted_even]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [int_S_fourth_half_bound hm,Real.pi_pos]
    have heq : (fun t => |t| *jacksonJ m t) = fun t => (|t| *‖jacksonS m t‖^4)/jacksonZ m := by
      funext t; unfold jacksonJ; ring
    rw [heq,intervalIntegral.integral_div,div_right_comm]
    apply le_trans ((div_le_div_iff_of_pos_right hZ).mpr hnum)
    apply (div_le_div_iff₀ hZ (by positivity)).mpr
    have hbound := mul_le_mul_of_nonneg_left (Z_lower m) (show 0≤3*Real.pi by positivity)
    nlinarith


/-- The zero-frequency coefficient and the actual positive-frequency
coefficients of |S_m|². -/
def jacksonCosCoeff (m k : ℕ) : ℝ := if k=0 then m else 2*((m:ℝ)-k)

private theorem jacksonS_squared_range {m : ℕ} (hm : 0<m) (t : ℝ) :
    ‖jacksonS m t‖^2 =
      ∑ k ∈ Finset.range m, jacksonCosCoeff m k*Real.cos ((k:ℝ)*t) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [jacksonS_squared_cosine,Finset.sum_range_succ,Finset.sum_range_succ']
  simp only [Nat.cast_succ,jacksonCosCoeff,Nat.succ_ne_zero,if_false,if_true,Nat.cast_zero,zero_mul,Real.cos_zero,mul_one,sub_self,zero_mul,add_zero]
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  ring

private def jacksonDiff (i j : ℕ) : ℕ := (i-j)+(j-i)

private theorem diff_le_max (i j : ℕ) : jacksonDiff i j≤max i j := by
  unfold jacksonDiff
  omega

private theorem cos_mul_formula (i j : ℕ) (t : ℝ) :
    Real.cos ((i:ℝ)*t)*Real.cos ((j:ℝ)*t)=
      (Real.cos ((i+j:ℕ)*t)+Real.cos ((jacksonDiff i j:ℝ)*t))/2 := by
  have he : Real.cos ((jacksonDiff i j:ℝ)*t)=Real.cos (((i:ℝ)-j)*t) := by
    by_cases h : j ≤ i
    · have hh : jacksonDiff i j=i-j := by unfold jacksonDiff; omega
      rw [hh,Nat.cast_sub h]
    · have hh : jacksonDiff i j=j-i := by unfold jacksonDiff; omega
      rw [hh,Nat.cast_sub (by omega),← Real.cos_neg]
      congr 1
      ring
  rw [he,Nat.cast_add,add_mul,sub_mul,Real.cos_add,Real.cos_sub]
  ring

/-- Product weights for the exact finite cosine representation of J_m. -/
def jacksonWeight (m i j : ℕ) : ℝ :=
  (jacksonCosCoeff m i*jacksonCosCoeff m j)/(2*jacksonZ m)

/-- Math Workspace anchor: h-4693b1756ea742ac
The actual Jackson kernel is the indicated explicit finite sum of cosines.
The maximum frequency is at most 2m−2, and its normalization, positivity,
evenness and first absolute moment have all been proved for this same kernel. -/
theorem jackson_kernel_degree_moment {m : ℕ} (hm : 0<m) :
    (∀ t : ℝ, jacksonJ m t =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        jacksonWeight m i j *
          (Real.cos ((i+j:ℕ)*t)+Real.cos ((jacksonDiff i j:ℝ)*t))) ∧
    (∀ i∈Finset.range m, ∀ j∈Finset.range m,
      i+j≤2*m-2 ∧ jacksonDiff i j≤2*m-2) ∧
    jacksonZ m=(2*(m:ℝ)^3+m)/3 ∧
    (∀ t, 0≤jacksonJ m t) ∧
    (∀ t, jacksonJ m (-t)=jacksonJ m t) ∧
    (∫ t in -Real.pi..Real.pi, jacksonJ m t)/(2*Real.pi)=1 ∧
    (∫ t in -Real.pi..Real.pi, |t| * jacksonJ m t)/(2*Real.pi)≤3*Real.pi/(2*(m:ℝ)) := by
  refine ⟨?_,?_,jacksonJ_calibration hm⟩
  · intro t
    unfold jacksonJ
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,jacksonS_squared_range hm,pow_two,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show jacksonCosCoeff m i*Real.cos ((i:ℝ)*t)*(jacksonCosCoeff m j*Real.cos ((j:ℝ)*t)) =
      jacksonCosCoeff m i*jacksonCosCoeff m j*(Real.cos ((i:ℝ)*t)*Real.cos ((j:ℝ)*t)) by ring,
      cos_mul_formula]
    unfold jacksonWeight
    ring
  · intro i hi j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hdiff := diff_le_max i j
    constructor <;> omega


private def cosinePoint (t : ℝ) : JacksonInterval :=
  ⟨Real.cos t,Real.neg_one_le_cos t,Real.cos_le_one t⟩

/-- The actual continuous even periodic lift of the target. -/
def jacksonLift (f : C(JacksonInterval,ℝ)) (t : ℝ) : ℝ := f (cosinePoint t)

private theorem lift_cont (f : C(JacksonInterval,ℝ)) : Continuous (jacksonLift f) :=
  f.continuous.comp (Real.continuous_cos.subtype_mk _)

private theorem lift_even (f : C(JacksonInterval,ℝ)) (t : ℝ) :
    jacksonLift f (-t)=jacksonLift f t := by
  unfold jacksonLift
  congr 1
  exact Subtype.ext (Real.cos_neg t)

private theorem lift_periodic (f : C(JacksonInterval,ℝ)) :
    Function.Periodic (jacksonLift f) (2*Real.pi) := by
  intro t
  unfold jacksonLift
  congr 1
  exact Subtype.ext (Real.cos_add_two_pi t)

private theorem cos_freq_periodic (k : ℕ) (t : ℝ) :
    Real.cos ((k:ℝ)*(t+2*Real.pi))=Real.cos ((k:ℝ)*t) := by
  rw [mul_add,Real.cos_add_nat_mul_two_pi]

theorem jacksonJ_periodic {m : ℕ} (hm : 0<m) :
    Function.Periodic (jacksonJ m) (2*Real.pi) := by
  intro t
  simp only [(jackson_kernel_degree_moment hm).1,cos_freq_periodic]

/-- The actual convolution (with normalized integration over [-π,π]). -/
def jacksonQ (m : ℕ) (f : C(JacksonInterval,ℝ)) (θ : ℝ) : ℝ :=
  (∫ t in -Real.pi..Real.pi, jacksonLift f (θ-t)*jacksonJ m t)/(2*Real.pi)

/-- Genuine pointwise error of the textbook's Jackson convolution, controlled
by the full continuity modulus and the exact concrete normalized kernel. -/
theorem jacksonQ_direct_bound {m : ℕ} (hm : 0<m) (f : C(JacksonInterval,ℝ)) (θ : ℝ) :
    |jacksonQ m f θ-jacksonLift f θ|≤(1+3*Real.pi/2)*jacksonModulus f (1/(m:ℝ)) := by
  let M : ℝ := m
  have hM : 0<M := by dsimp [M]; exact_mod_cast hm
  let δ := 1/M
  have hδ : 0<δ := by dsimp [δ]; positivity
  let ω := jacksonModulus f δ
  have hω : 0≤ω := modulus_nonneg f hδ.le
  let g := jacksonLift f
  let J := jacksonJ m
  have hg : Continuous g := lift_cont f
  have hJ : Continuous J := jacksonJ_cont m
  have hJnonneg (t) : 0≤J t := (jacksonJ_calibration hm).2.1 t
  have hmass : (∫ t in -Real.pi..Real.pi,J t)/(2*Real.pi)=1 := (jacksonJ_calibration hm).2.2.2.1
  have hmomt : (∫ t in -Real.pi..Real.pi, |t| * J t)/(2*Real.pi)≤3*Real.pi/(2*M) :=
    (jacksonJ_calibration hm).2.2.2.2
  have hmass' : (∫ t in -Real.pi..Real.pi,J t)=2*Real.pi := by
    exact (div_eq_iff (by positivity : (2*Real.pi)≠0)).mp hmass |>.trans (by ring)
  have hbound (t : ℝ) : |g (θ-t)-g θ|≤(1+M * |t|)*ω := by
    have hcos : |Real.cos (θ-t)-Real.cos θ|≤|t| := by
      have h := Real.lipschitzWith_cos.dist_le_mul (θ-t) θ
      rw [Real.dist_eq,Real.dist_eq] at h
      simpa only [NNReal.coe_one,one_mul,sub_sub_cancel_left,abs_neg] using h
    have h1 := modulus_bound f (cosinePoint (θ-t)) (cosinePoint θ) hcos
    have h2 := (jackson_modulus_subdivision f hδ (abs_nonneg t)).1.trans
      (jackson_modulus_subdivision f hδ (abs_nonneg t)).2
    have he : |t|/δ=M * |t| := by dsimp [δ]; field_simp
    rw [he] at h2
    exact h1.trans h2
  have hdiff : jacksonQ m f θ-g θ =
        (∫ t in -Real.pi..Real.pi,(g (θ-t)-g θ)*J t)/(2*Real.pi) := by
    unfold jacksonQ
    change (∫ t in -Real.pi..Real.pi, g (θ-t)*J t)/(2*Real.pi)-g θ=_
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
       (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul,hmass']
    field_simp
  have hI :
      (∫ t in -Real.pi..Real.pi, |(g (θ-t)-g θ)*J t|)≤
      ∫ t in -Real.pi..Real.pi,(1+M * |t|)*ω*J t := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    rw [abs_mul,abs_of_nonneg (hJnonneg t)]
    exact mul_le_mul_of_nonneg_right (hbound t) (hJnonneg t)
  have hintegral :
      (∫ t in -Real.pi..Real.pi,(1+M * |t|)*ω*J t)/(2*Real.pi) =
      ω*(1+M*((∫ t in -Real.pi..Real.pi, |t| * J t)/(2*Real.pi))) := by
    rw [show (fun t : ℝ => (1+M * |t|)*ω*J t)=
      (fun t : ℝ => ω*J t+(ω*M)*(|t| * J t)) by funext t; ring]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hmass']
    field_simp
  rw [show jacksonLift f θ=g θ from rfl,hdiff,abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
  apply le_trans ((div_le_div_iff_of_pos_right (by positivity : 0<2*Real.pi)).mpr
    ((intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans hI))
  rw [hintegral]
  change ω*(1+M*((∫ t in -Real.pi..Real.pi, |t| * J t)/(2*Real.pi))) ≤ (1+3*Real.pi/2)*ω
  have hmul := mul_le_mul_of_nonneg_left hmomt hM.le
  have he : M*(3*Real.pi/(2*M))=3*Real.pi/2 := by field_simp
  rw [he] at hmul
  nlinarith [mul_le_mul_of_nonneg_left hmul hω]


private theorem jacksonQ_shift {m : ℕ} (hm : 0<m) (f : C(JacksonInterval,ℝ)) (θ : ℝ) :
    jacksonQ m f θ = (∫ s in -Real.pi..Real.pi, jacksonLift f s*jacksonJ m (θ-s))/(2*Real.pi) := by
  let H (s : ℝ) := jacksonLift f s*jacksonJ m (θ-s)
  have hper : Function.Periodic H (2*Real.pi) := by
    intro s
    have hJ := jacksonJ_periodic hm ((θ-s)-2*Real.pi)
    change jacksonJ m (((θ-s)-2*Real.pi)+2*Real.pi)=jacksonJ m ((θ-s)-2*Real.pi) at hJ
    rw [sub_add_cancel] at hJ
    unfold H
    rw [lift_periodic f s,show θ-(s+2*Real.pi)=(θ-s)-2*Real.pi by ring,← hJ]
  have hchange := intervalIntegral.integral_comp_sub_left (a:= -Real.pi) (b:=Real.pi) H θ
  have hshift := hper.intervalIntegral_add_eq (θ-Real.pi) (-Real.pi)
  rw [show θ-Real.pi+2*Real.pi=θ-(-Real.pi) by ring,show -Real.pi+2*Real.pi=Real.pi by ring] at hshift
  unfold jacksonQ
  change (∫ t in -Real.pi..Real.pi,jacksonLift f (θ-t)*jacksonJ m t)/(2*Real.pi) =
    (∫ s in -Real.pi..Real.pi,H s)/(2*Real.pi)
  congr 1
  calc
    _ = ∫ t in -Real.pi..Real.pi,H (θ-t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp [H,sub_sub_cancel]
    _ = _ := hchange.trans hshift

private def cosineIntegral (f : C(JacksonInterval,ℝ)) (k : ℕ) : ℝ :=
  (∫ s in -Real.pi..Real.pi, jacksonLift f s*Real.cos ((k:ℝ)*s))/(2*Real.pi)

private theorem odd_sine_integral_zero (f : C(JacksonInterval,ℝ)) (k : ℕ) :
    (∫ s in -Real.pi..Real.pi, jacksonLift f s*Real.sin ((k:ℝ)*s))=0 := by
  let h (s : ℝ) := jacksonLift f s*Real.sin ((k:ℝ)*s)
  have he : ∀ s, h (-s)= -h s := by
    intro s
    simp [h,lift_even,mul_neg,Real.sin_neg]
  have hneg := intervalIntegral.integral_comp_neg (a:= -Real.pi) (b:=Real.pi) h
  simp only [neg_neg,he,intervalIntegral.integral_neg] at hneg
  change (∫ s in -Real.pi..Real.pi,h s)=0
  linarith

private theorem cosine_integral_shift (f : C(JacksonInterval,ℝ)) (k : ℕ) (θ : ℝ) :
    (∫ s in -Real.pi..Real.pi, jacksonLift f s*Real.cos ((k:ℝ)*(θ-s)))/(2*Real.pi) =
      cosineIntegral f k * Real.cos ((k:ℝ)*θ) := by
  have hg := lift_cont f
  have hfun : (fun s => jacksonLift f s*Real.cos ((k:ℝ)*(θ-s))) =
    fun s => Real.cos ((k:ℝ)*θ)*(jacksonLift f s*Real.cos ((k:ℝ)*s))+
      Real.sin ((k:ℝ)*θ)*(jacksonLift f s*Real.sin ((k:ℝ)*s)) := by
    funext s
    rw [mul_sub,Real.cos_sub]
    ring
  rw [hfun,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    odd_sine_integral_zero,mul_zero,add_zero]
  unfold cosineIntegral
  ring

private def jacksonBasis (f : C(JacksonInterval,ℝ)) (k : ℕ) : ℝ[X] :=
  Polynomial.C (cosineIntegral f k)*Polynomial.Chebyshev.T ℝ (k:ℤ)

/-- The genuine degree-constrained Jackson approximant, constructed from
the actual convolution's finite cosine terms and the Chebyshev polynomials. -/
def jacksonP (m : ℕ) (f : C(JacksonInterval,ℝ)) : ℝ[X] :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
    Polynomial.C (jacksonWeight m i j)*(jacksonBasis f (i+j)+jacksonBasis f (jacksonDiff i j))

private theorem basis_degree (f : C(JacksonInterval,ℝ)) (k : ℕ) :
    (jacksonBasis f k).natDegree≤k := by
  unfold jacksonBasis
  apply (natDegree_C_mul_le _ _).trans
  rw [Polynomial.Chebyshev.natDegree_T]
  simp

private theorem jacksonP_degree {m : ℕ} (hm : 0<m) (f : C(JacksonInterval,ℝ)) :
    (jacksonP m f).natDegree≤2*m-2 := by
  unfold jacksonP
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact (basis_degree f _).trans ((jackson_kernel_degree_moment hm).2.1 i hi j hj).1
  · exact (basis_degree f _).trans ((jackson_kernel_degree_moment hm).2.1 i hi j hj).2

private theorem basis_eval (f : C(JacksonInterval,ℝ)) (k : ℕ) (θ : ℝ) :
    (jacksonBasis f k).eval (Real.cos θ)=cosineIntegral f k*Real.cos ((k:ℝ)*θ) := by
  simp [jacksonBasis,Polynomial.Chebyshev.T_real_cos]

/-- Exact identity between the finite polynomial and the original
convolution, not an appeal to convergence of a Fourier series. -/
theorem jacksonP_eval_Q {m : ℕ} (hm : 0<m) (f : C(JacksonInterval,ℝ)) (θ : ℝ) :
    (jacksonP m f).eval (Real.cos θ)=jacksonQ m f θ := by
  have hg := lift_cont f
  rw [jacksonQ_shift hm]
  unfold jacksonP
  simp only [eval_finset_sum,eval_mul,eval_C,eval_add,basis_eval]
  have hfun : (fun s : ℝ => jacksonLift f s*jacksonJ m (θ-s)) =
    fun s => ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      jacksonWeight m i j*(jacksonLift f s*Real.cos (((i+j:ℕ):ℝ)*(θ-s))+
        jacksonLift f s*Real.cos ((jacksonDiff i j:ℝ)*(θ-s))) := by
    funext s
    rw [(jackson_kernel_degree_moment hm).1,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hfun,intervalIntegral.integral_finset_sum (fun i hi => by apply Continuous.intervalIntegrable; fun_prop),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finset_sum (fun j hj => by apply Continuous.intervalIntegrable; fun_prop),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),mul_div_assoc,add_div,
    cosine_integral_shift,cosine_integral_shift]


/-- The uniquely determined finite polynomial representing the genuine
Jackson convolution. -/
theorem jacksonP_unique_repr {m : ℕ} (hm : 0<m) (f : C(JacksonInterval,ℝ)) :
    (jacksonP m f).natDegree≤2*m-2 ∧
    (∀ θ, (jacksonP m f).eval (Real.cos θ)=jacksonQ m f θ) ∧
    (∀ p : ℝ[X], (∀ θ, p.eval (Real.cos θ)=jacksonQ m f θ) → p=jacksonP m f) := by
  refine ⟨jacksonP_degree hm f,jacksonP_eval_Q hm f,fun p hp => ?_⟩
  apply eq_of_infinite_eval_eq
  apply (Set.Icc_infinite (by norm_num : (-1:ℝ)<1)).mono
  intro x hx
  have he := hp (Real.arccos x)
  rw [← jacksonP_eval_Q hm f,Real.cos_arccos hx.1 hx.2] at he
  exact he

private theorem jacksonP_direct_bound {m : ℕ} (hm : 0<m) (f : C(JacksonInterval,ℝ)) :
    ‖(jacksonP m f).toContinuousMapOn (Set.Icc (-1:ℝ) 1)-f‖ ≤
      (1+3*Real.pi/2)*jacksonModulus f (1/(m:ℝ)) := by
  have hω : 0≤jacksonModulus f (1/(m:ℝ)) := modulus_nonneg f (by positivity)
  apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) hω)).mpr
  intro x
  have hcos : Real.cos (Real.arccos x.val)=x.val := Real.cos_arccos x.property.1 x.property.2
  have hpoint : cosinePoint (Real.arccos x.val)=x := Subtype.ext hcos
  have hbound := jacksonQ_direct_bound hm f (Real.arccos x.val)
  rw [← jacksonP_eval_Q hm f,show jacksonLift f (Real.arccos x.val)=f x by unfold jacksonLift; rw [hpoint],
    hcos] at hbound
  exact hbound

/-- Math Workspace anchor: h-ee5f177b994ec58b
Jackson's full quantitative theorem, including the actual finite constructed
operator, exact degree and direct error, and the stated bound for the optimum
for every positive degree. The optimum is not assumed equal to the operator. -/
theorem jackson_polynomial_quantitative (f : C(JacksonInterval,ℝ)) :
    (∀ m : ℕ, 0<m → (jacksonP m f).natDegree≤2*m-2 ∧
      ‖(jacksonP m f).toContinuousMapOn (Set.Icc (-1:ℝ) 1)-f‖ ≤
        (1+3*Real.pi/2)*jacksonModulus f (1/(m:ℝ))) ∧
    (∀ n : ℕ, 1≤n → best_error (-1) 1 n f ≤
      (2+3*Real.pi)*jacksonModulus f (1/(n+1:ℝ))) := by
  refine ⟨fun m hm => ⟨jacksonP_degree hm f,jacksonP_direct_bound hm f⟩,?_⟩
  intro n hn
  let m := n/2+1
  have hm : 0<m := by dsimp [m]; omega
  have hdeg : (jacksonP m f).natDegree≤n := (jacksonP_degree hm f).trans (by dsimp [m]; omega)
  let δ : ℝ := 1/(n+1:ℝ)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hsmall : 1/(m:ℝ) ≤ 2*δ := by
    dsimp [δ]
    apply (div_le_iff₀ hmR).mpr
    have hnm : (n:ℝ)+1≤2*(m:ℝ) := by
      exact_mod_cast (show n+1≤2*m by dsimp [m]; omega)
    rw [show 2*(1/((n:ℝ)+1))*(m:ℝ)=(2*(m:ℝ))/((n:ℝ)+1) by ring]
    exact (le_div_iff₀ (show 0<((n:ℝ)+1) by positivity)).mpr (by simpa using hnm)
  have hω0 : 0≤jacksonModulus f δ := modulus_nonneg f hδ.le
  have hω : jacksonModulus f (1/(m:ℝ))≤2*jacksonModulus f δ := by
    have hmono := (jackson_modulus_properties f).1 _ _ (by positivity) hsmall
    have hh := (jackson_modulus_subdivision f hδ (show 0≤2*δ by positivity)).1
    have he : 2*δ/δ=2 := by field_simp
    rw [he,show ⌈(2:ℝ)⌉₊=2 by norm_num] at hh
    exact hmono.trans hh
  obtain ⟨p,hp,hval,hbest⟩ := best_polynomial (-1) 1 n f
  rw [← hval]
  calc
    _ ≤ ‖f-(jacksonP m f).toContinuousMapOn (Set.Icc (-1:ℝ) 1)‖ := hbest _ hdeg
    _ = ‖(jacksonP m f).toContinuousMapOn (Set.Icc (-1:ℝ) 1)-f‖ := norm_sub_rev _ _
    _ ≤ (1+3*Real.pi/2)*jacksonModulus f (1/(m:ℝ)) := jacksonP_direct_bound hm f
    _ ≤ (2+3*Real.pi)*jacksonModulus f δ := by
      have hh := mul_le_mul_of_nonneg_left hω (show 0≤1+3*Real.pi/2 by positivity)
      linarith


private theorem unit_rpow_neg (x α : ℝ) (hx : 0≤x) :
    (1/x)^α=x^(-α) := by
  rw [Real.div_rpow (by norm_num : (0:ℝ)≤1) hx,Real.one_rpow,Real.rpow_neg hx,one_div]

/-- Hölder upper bound for each member of the class, from the genuine
quantitative Jackson construction. -/
theorem jackson_holder_upper (f : C(JacksonInterval,ℝ)) (H α : ℝ)
    (hH : 0≤ H) (hα : 0<α)
    (hh : ∀ x y : JacksonInterval, |f x-f y|≤|x.val-y.val|^α*H)
    (n : ℕ) (hn : 1≤n) :
    best_error (-1) 1 n f≤ (2+3*Real.pi)*H*((n:ℝ)+1)^(-α) := by
  let δ : ℝ := 1/(n+1:ℝ)
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨x,y,hxy,hval,_⟩ := jackson_modulus_attained f hδ.le
  have hb : jacksonModulus f δ≤ H*δ^α := by
    rw [hval]
    calc
      _ ≤ |x.val-y.val|^α*H := hh x y
      _ ≤ δ^α*H := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hxy hα.le) hH
      _ = _ := mul_comm _ _
  refine ((jackson_polynomial_quantitative f).2 n hn).trans ?_
  calc
    _ ≤ (2+3*Real.pi)*(H*δ^α) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by dsimp [δ]; rw [unit_rpow_neg _ _ (by positivity)]; ring

def jacksonAbsTarget : C(JacksonInterval,ℝ) :=
  ⟨fun x => |x.val|,continuous_abs.comp continuous_subtype_val⟩

/-- Math Workspace anchor: h-36b2c00323c6e352
The exact stated Jackson upper rate for the cusp and the general Hölder
class. No individual lower bound or optimality of the constructed operator
is claimed. -/
theorem jackson_cusp_holder_rates :
    (∀ n : ℕ, 1≤n → best_error (-1) 1 n jacksonAbsTarget ≤ (2+3*Real.pi)/(n+1:ℝ)) ∧
    (∀ f : C(JacksonInterval,ℝ), ∀ H α : ℝ, 0≤ H → 0<α → α≤1 →
      (∀ x y : JacksonInterval, |f x-f y|≤ H*|x.val-y.val|^α) →
      ∀ n : ℕ, 1≤n → best_error (-1) 1 n f≤ (2+3*Real.pi)*H*((n:ℝ)+1)^(-α)) := by
  refine ⟨?_,fun f H α hH hα _ hh n hn => jackson_holder_upper f H α hH hα (fun x y => by
    rw [mul_comm]; exact hh x y) n hn⟩
  intro n hn
  have hh (x y : JacksonInterval) : |jacksonAbsTarget x-jacksonAbsTarget y|≤|x.val-y.val|^(1:ℝ)*1 := by
    rw [Real.rpow_one,mul_one]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have h := jackson_holder_upper jacksonAbsTarget 1 1 (by norm_num) (by norm_num) hh n hn
  rw [Real.rpow_neg (by positivity),Real.rpow_one,mul_one,← div_eq_mul_inv] at h
  exact h

/-- The actual supremum of optimum errors over the Hölder unit class. -/
def jacksonWorst (n : ℕ) (α : ℝ) : ℝ :=
  sSup {r | ∃ f : C(JacksonInterval,ℝ),
    (∀ x y : JacksonInterval, |f x-f y|≤|x.val-y.val|^α) ∧
    r=best_error (-1) 1 n f}

/-- Math Workspace anchor: h-57f2dfe6f5ca8b2f
Exact lower witness and uniform upper bound for the supremum of best
errors over the Hölder unit class; includes the exponent-1 case. -/
theorem jackson_holder_worst_bounds (n : ℕ) (hn : 1≤n) (α : ℝ) (hα0 : 0<α) (hα1 : α≤1) :
    (2*jacksonRadius n)^α/2 ≤ jacksonWorst n α ∧
    jacksonWorst n α ≤ (2+3*Real.pi)*((n:ℝ)+1)^(-α) ∧
    (2*jacksonRadius n)^α/2 = 2^(α-1)*((n:ℝ)+1)^(-α) := by
  let L := {r : ℝ | ∃ f : C(JacksonInterval,ℝ),
    (∀ x y : JacksonInterval, |f x-f y|≤|x.val-y.val|^α) ∧
    r=best_error (-1) 1 n f}
  obtain ⟨hHolder,hval,_⟩ := jackson_holder_lower_witness n α hα0 hα1
  have hl : (2*jacksonRadius n)^α/2 ∈ L := ⟨holderSaw n α,hHolder,hval.symm⟩
  have hup (r : ℝ) (hr : r∈L) : r≤ (2+3*Real.pi)*((n:ℝ)+1)^(-α) := by
    obtain ⟨f,hf,rfl⟩ := hr
    simpa using jackson_holder_upper f 1 α (by norm_num) hα0 (fun x y => by simpa using hf x y) n hn
  change (2*jacksonRadius n)^α/2≤ sSup L ∧ sSup L≤_ ∧ _
  refine ⟨le_csSup ⟨_,hup⟩ hl,csSup_le ⟨_,hl⟩ hup,?_⟩
  unfold jacksonRadius
  rw [Real.mul_rpow (by norm_num) (by positivity),unit_rpow_neg _ _ (by positivity),
    Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
  ring

/-- Math Workspace anchor: h-05b78507c156a9cb
Together with the explicit lower witness, the actual supremum over the
Lipschitz unit class lies between 1/(n+1) and (2+3π)/(n+1). -/
theorem jackson_lipschitz_worst_bounds (n : ℕ) (hn : 1≤n) :
    jacksonRadius n ≤ jacksonWorst n 1 ∧
    jacksonWorst n 1 ≤ (2+3*Real.pi)/(n+1:ℝ) ∧
    jacksonWorst n 1 = sSup {r : ℝ | ∃ f : C(JacksonInterval,ℝ),
      (∀ x y : JacksonInterval, |f x-f y|≤|x.val-y.val|) ∧
      r=best_error (-1) 1 n f} := by
  obtain ⟨hlo,hhi,_⟩ := jackson_holder_worst_bounds n hn 1 (by norm_num) (by norm_num)
  rw [Real.rpow_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at hlo
  rw [Real.rpow_neg (by positivity),Real.rpow_one,← div_eq_mul_inv] at hhi
  exact ⟨hlo,hhi,by simp [jacksonWorst,Real.rpow_one]⟩


theorem holderSaw_one (n : ℕ) : holderSaw n 1 = jacksonSaw n := by
  have h : (2*jacksonRadius n:ℝ) ≠ 0 := by linarith [radius_pos n]
  simp [holderSaw,Real.rpow_one,div_self h]

end
end MathLibrary.ApproximationTheory
