import MathLibrary.MathematicalEconomics.ExchangeEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function

open Set Filter
open scoped Topology
namespace MathLibrary.MathematicalEconomics

def Feasible (w a b : Bundle) : Prop :=
  Nonnegative a ∧ Nonnegative b ∧ a+b=w

def InteriorAllocation (a b : Bundle) : Prop :=
  0<a.1 ∧ 0<a.2 ∧ 0<b.1 ∧ 0<b.2

def ParetoImprovement (uA uB : Bundle → ℝ) (w a b a' b' : Bundle) : Prop :=
  Feasible w a b ∧ Feasible w a' b' ∧ uA a≤uA a' ∧ uB b≤uB b' ∧
    (uA a<uA a' ∨ uB b<uB b')

def ParetoEfficient (uA uB : Bundle → ℝ) (w a b : Bundle) : Prop :=
  Feasible w a b ∧ ¬ ∃ a' b', ParetoImprovement uA uB w a b a' b'

def orthant : Set Bundle := {z | Nonnegative z}

noncomputable def marginal_x (du : Bundle →L[ℝ] ℝ) : ℝ := du (1,0)

noncomputable def marginal_y (du : Bundle →L[ℝ] ℝ) : ℝ := du (0,1)

noncomputable def mrs (du : Bundle →L[ℝ] ℝ) : ℝ :=
  marginal_x du / marginal_y du

theorem differential_coordinates (du : Bundle →L[ℝ] ℝ) (v : Bundle) :
    du v = marginal_x du * v.1 + marginal_y du * v.2 := by
  have hv : v = v.1 • ((1,0):Bundle) + v.2 • ((0,1):Bundle) := by
    ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  simp [marginal_x,marginal_y,smul_eq_mul,mul_comm]

theorem interior_orthant_nhds (z : Bundle) (hx : 0<z.1) (hy : 0<z.2) :
    orthant ∈ 𝓝 z := by
  have h₁ : ∀ᶠ x : Bundle in 𝓝 z, 0<x.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds hx)
  have h₂ : ∀ᶠ x : Bundle in 𝓝 z, 0<x.2 := continuous_snd.continuousAt.eventually (lt_mem_nhds hy)
  filter_upwards [h₁,h₂] with x h₁' h₂'
  exact ⟨h₁'.le,h₂'.le⟩

theorem along_deriv {u : Bundle → ℝ} {z v : Bundle} {du : Bundle →L[ℝ] ℝ}
    (h : HasFDerivAt u du z) :
    HasDerivAt (fun t : ℝ => u (z+t • v)) (du v) 0 := by
  have hb : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  exact h.comp_hasDerivAt_of_eq 0 hb (by simp)

theorem eventually_improves_on_line {u : Bundle → ℝ} {z v : Bundle}
    {du : Bundle →L[ℝ] ℝ} (h : HasFDerivAt u du z) (hpos : 0<du v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, u z < u (z+t • v) := by
  have hd := (along_deriv (v:=v) h).tendsto_slope_zero_right
  have hsign := hd.eventually (lt_mem_nhds hpos)
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  filter_upwards [hsign,htp] with t hs ht
  change 0<t⁻¹ • (u (z+(0+t) • v)-u (z+(0:ℝ) • v)) at hs
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul] at hs
  have h' := (mul_pos_iff_of_pos_left (inv_pos.mpr ht)).mp hs
  linarith

theorem feasible_small_transfer (w a b : Bundle) (r t : ℝ)
    (h : Feasible w a b) (hi : InteriorAllocation a b)
    (hr : 0<r) (ht : 0<t) (htb : t<min (a.2/r) b.1) :
    Feasible w (a+t • ((1,-r):Bundle)) (b+t • ((-1,r):Bundle)) := by
  have ⟨ha₁,ha₂,hb₁,hb₂⟩ := hi
  have hta : t*r<a.2 := (lt_div_iff₀ hr).mp (lt_min_iff.mp htb).1
  have htb' := (lt_min_iff.mp htb).2
  obtain ⟨_,_,hW⟩ := h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · change 0≤a.1+t*1
    linarith
  · change 0≤a.2+t*(-r)
    nlinarith
  · change 0≤b.1+t*(-1)
    linarith
  · change 0≤b.2+t*r
    nlinarith [mul_pos ht hr]
  · apply Prod.ext
    · have H := congrArg Prod.fst hW
      change a.1+t*1+(b.1+t*(-1))=w.1
      change a.1+b.1=w.1 at H
      linarith
    · have H := congrArg Prod.snd hW
      change a.2+t*(-r)+(b.2+t*r)=w.2
      change a.2+b.2=w.2 at H
      linarith

theorem swap_feasible {w a b : Bundle} (h : Feasible w a b) : Feasible w b a :=
  ⟨h.2.1, h.1, by rw [add_comm]; exact h.2.2⟩

theorem mrs_order_improves (uA uB : Bundle → ℝ) (w a b : Bundle)
    (duA duB : Bundle →L[ℝ] ℝ) (h : Feasible w a b) (hi : InteriorAllocation a b)
    (hdA : HasFDerivWithinAt uA duA orthant a) (hdB : HasFDerivWithinAt uB duB orthant b)
    (_hxA : 0<marginal_x duA) (hyA : 0<marginal_y duA)
    (hxB : 0<marginal_x duB) (hyB : 0<marginal_y duB)
    (hm : mrs duB < mrs duA) :
    ∃ a' b', Feasible w a' b' ∧ uA a<uA a' ∧ uB b<uB b' := by
  have ⟨ha₁,ha₂,hb₁,hb₂⟩ := hi
  let r := (mrs duA+mrs duB)/2
  have hrB : mrs duB<r := by dsimp [r]; linarith
  have hrA : r<mrs duA := by dsimp [r]; linarith
  have hr : 0<r := (div_pos hxB hyB).trans hrB
  have hApos : 0<duA (1,-r) := by
    rw [differential_coordinates]
    change 0<marginal_x duA*1+marginal_y duA*(-r)
    have h := (lt_div_iff₀ hyA).mp hrA
    change r*marginal_y duA<marginal_x duA at h
    nlinarith
  have hBpos : 0<duB (-1,r) := by
    rw [differential_coordinates]
    change 0<marginal_x duB*(-1)+marginal_y duB*r
    have h := (div_lt_iff₀ hyB).mp hrB
    change marginal_x duB<r*marginal_y duB at h
    nlinarith
  have evA := eventually_improves_on_line (hdA.hasFDerivAt (interior_orthant_nhds _ ha₁ ha₂)) hApos
  have evB := eventually_improves_on_line (hdB.hasFDerivAt (interior_orthant_nhds _ hb₁ hb₂)) hBpos
  have evT : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (min (a.2/r) b.1) :=
    Ioo_mem_nhdsGT (lt_min (div_pos ha₂ hr) hb₁)
  obtain ⟨t,hA,hB,ht⟩ := (evA.and (evB.and evT)).exists
  exact ⟨a+t • ((1,-r):Bundle), b+t • ((-1,r):Bundle),
    feasible_small_transfer w a b r t h hi hr ht.1 ht.2, hA, hB⟩

/-- Math Workspace anchor: h-ce820054231fcbe6 内点可微效用边际替代率相等的必要性。 -/
theorem interior_pareto_necessary (uA uB : Bundle → ℝ) (w a b : Bundle)
    (_hWx : 0<w.1) (_hWy : 0<w.2) (duA duB : Bundle →L[ℝ] ℝ)
    (h : Feasible w a b) (hi : InteriorAllocation a b)
    (hdA : HasFDerivWithinAt uA duA orthant a) (hdB : HasFDerivWithinAt uB duB orthant b)
    (hxA : 0<marginal_x duA) (hyA : 0<marginal_y duA)
    (hxB : 0<marginal_x duB) (hyB : 0<marginal_y duB) :
    (mrs duA ≠ mrs duB → ∃ a' b', Feasible w a' b' ∧ uA a<uA a' ∧ uB b<uB b') ∧
    (ParetoEfficient uA uB w a b → mrs duA=mrs duB) := by
  have improve (hn : mrs duA ≠ mrs duB) :
      ∃ a' b', Feasible w a' b' ∧ uA a<uA a' ∧ uB b<uB b' := by
    rcases lt_or_gt_of_ne hn with hl|hg
    · have hi' : InteriorAllocation b a := ⟨hi.2.2.1,hi.2.2.2,hi.1,hi.2.1⟩
      obtain ⟨b',a',hf,hb,ha⟩ := mrs_order_improves uB uA w b a duB duA
        (swap_feasible h) hi' hdB hdA hxB hyB hxA hyA hl
      exact ⟨a',b',swap_feasible hf,ha,hb⟩
    · exact mrs_order_improves uA uB w a b duA duB h hi hdA hdB hxA hyA hxB hyB hg
  refine ⟨improve,?_⟩
  intro hp
  by_contra hn
  obtain ⟨a',b',h',hA,hB⟩ := improve hn
  exact hp.2 ⟨a',b',h,h',hA.le,hB.le,Or.inl hA⟩

theorem concave_support_bound (u : Bundle → ℝ) (z w : Bundle)
    (du : Bundle →L[ℝ] ℝ) (hconc : ConcaveOn ℝ orthant u)
    (hz₁ : 0<z.1) (hz₂ : 0<z.2) (hw : Nonnegative w)
    (hd : HasFDerivWithinAt u du orthant z) :
    u w-u z ≤ du (w-z) := by
  have hz : z ∈ orthant := ⟨hz₁.le,hz₂.le⟩
  have hw' : w ∈ orthant := hw
  have hderiv : HasFDerivAt u du z := hd.hasFDerivAt (interior_orthant_nhds z hz₁ hz₂)
  have hlim := (along_deriv (v:=w-z) hderiv).tendsto_slope_zero_right
  apply ge_of_tendsto hlim
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t∈Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [ev] with t ht
  have ht₀ : 0<t := ht.1
  have ht₁ : t<1 := ht.2
  have hc := hconc.2 hz hw' (sub_nonneg.mpr ht₁.le) ht₀.le (show (1-t)+t=1 by ring)
  have hv : z+t • (w-z)=(1-t) • z+t • w := by
    apply Prod.ext <;> simp <;> ring
  change u w-u z ≤ t⁻¹ • (u (z+(0+t) • (w-z))-u (z+(0:ℝ) • (w-z)))
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul]
  rw [hv]
  have hlin : t*(u w-u z) ≤ u ((1-t) • z+t • w)-u z := by
    simp only [smul_eq_mul] at hc
    linarith
  rw [←div_eq_inv_mul,le_div_iff₀ ht₀]
  simpa [mul_comm] using hlin

/-- Math Workspace anchor: h-d107c7646afd4ca4 凹效用的内点充分条件，也证明必要条件与充分条件的等价。 -/
theorem interior_pareto_concave (uA uB : Bundle → ℝ) (w a b : Bundle)
    (hWx : 0<w.1) (hWy : 0<w.2) (duA duB : Bundle →L[ℝ] ℝ)
    (h : Feasible w a b) (hi : InteriorAllocation a b)
    (hcA : ConcaveOn ℝ orthant uA) (hcB : ConcaveOn ℝ orthant uB)
    (hdA : HasFDerivWithinAt uA duA orthant a) (hdB : HasFDerivWithinAt uB duB orthant b)
    (hxA : 0<marginal_x duA) (hyA : 0<marginal_y duA)
    (hxB : 0<marginal_x duB) (hyB : 0<marginal_y duB) :
    ParetoEfficient uA uB w a b ↔ mrs duA=mrs duB := by
  refine ⟨(interior_pareto_necessary _ _ _ _ _ hWx hWy _ _ h hi hdA hdB hxA hyA hxB hyB).2,?_⟩
  intro hm
  refine ⟨h,?_⟩
  rintro ⟨a',b',_,h',hiA,hiB,hs⟩
  have hA := concave_support_bound uA a a' duA hcA hi.1 hi.2.1 h'.1 hdA
  have hB := concave_support_bound uB b b' duB hcB hi.2.2.1 hi.2.2.2 h'.2.1 hdB
  have hdx : b'.1-b.1=-(a'.1-a.1) := by
    have h₁ := congrArg Prod.fst h.2.2; have h₂ := congrArg Prod.fst h'.2.2
    change a.1+b.1=w.1 at h₁
    change a'.1+b'.1=w.1 at h₂
    linarith
  have hdy : b'.2-b.2=-(a'.2-a.2) := by
    have h₁ := congrArg Prod.snd h.2.2; have h₂ := congrArg Prod.snd h'.2.2
    change a.2+b.2=w.2 at h₁
    change a'.2+b'.2=w.2 at h₂
    linarith
  rw [differential_coordinates] at hA hB
  change uA a'-uA a ≤ marginal_x duA*(a'.1-a.1)+marginal_y duA*(a'.2-a.2) at hA
  change uB b'-uB b ≤ marginal_x duB*(b'.1-b.1)+marginal_y duB*(b'.2-b.2) at hB
  have hA' : (uA a'-uA a)/marginal_y duA ≤ mrs duA*(a'.1-a.1)+(a'.2-a.2) := by
    apply (div_le_iff₀ hyA).mpr
    have he : (mrs duA*(a'.1-a.1)+(a'.2-a.2))*marginal_y duA=
      marginal_x duA*(a'.1-a.1)+marginal_y duA*(a'.2-a.2) := by
      unfold mrs; field_simp
    rw [he]; exact hA
  have hB' : (uB b'-uB b)/marginal_y duB ≤ mrs duB*(b'.1-b.1)+(b'.2-b.2) := by
    apply (div_le_iff₀ hyB).mpr
    have he : (mrs duB*(b'.1-b.1)+(b'.2-b.2))*marginal_y duB=
      marginal_x duB*(b'.1-b.1)+marginal_y duB*(b'.2-b.2) := by
      unfold mrs; field_simp
    rw [he]; exact hB
  rw [←hm,hdx,hdy] at hB'
  have hpA := div_nonneg (sub_nonneg.mpr hiA) hyA.le
  have hpB := div_nonneg (sub_nonneg.mpr hiB) hyB.le
  rcases hs with hs|hs
  · have hpos := div_pos (sub_pos.mpr hs) hyA
    linarith
  · have hpos := div_pos (sub_pos.mpr hs) hyB
    linarith


def three_a (i : Fin 3) : Bundle :=
  if i=0 then (2,2) else if i=1 then (1,3) else (3,2)

def three_b (i : Fin 3) : Bundle :=
  if i=0 then (4,2) else if i=1 then (5,1) else (3,2)

/-- Math Workspace anchor: h-fabc6a49945cdd0e 三个实际配置的全部比较及严格改善。 -/
theorem three_allocations_exercise :
    let uA := linear_utility 1 1
    let uB := linear_utility 2 1
    (∀ i : Fin 3, Feasible (6,4) (three_a i) (three_b i)) ∧
    uA (three_a 0)=4 ∧ uB (three_b 0)=10 ∧
    uA (three_a 1)=4 ∧ uB (three_b 1)=11 ∧
    uA (three_a 2)=5 ∧ uB (three_b 2)=8 ∧
    (∀ i j : Fin 3,
      ParetoImprovement uA uB (6,4) (three_a i) (three_b i) (three_a j) (three_b j) ↔
        i=0 ∧ j=1) ∧
    Feasible (6,4) (1/2,15/4) (11/2,1/4) ∧
    uA (1/2,15/4)=17/4 ∧ uB (11/2,1/4)=45/4 ∧
    uA (three_a 1)<uA (1/2,15/4) ∧ uB (three_b 1)<uB (11/2,1/4) := by
  intro uA uB
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [three_a,three_b,Feasible,Nonnegative,Prod.mk_add_mk]
  · norm_num [three_a,uA,linear_utility]
  · norm_num [three_b,uB,linear_utility]
  · norm_num [three_a,uA,linear_utility]
  · norm_num [three_b,uB,linear_utility]
  · norm_num [three_a,uA,linear_utility,show (2:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 1 by decide]
  · norm_num [three_b,uB,linear_utility,show (2:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 1 by decide]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ParetoImprovement,Feasible,Nonnegative,three_a,three_b,uA,uB,
        linear_utility,Prod.mk_add_mk]
  · norm_num [Feasible,Nonnegative,Prod.mk_add_mk]
  · norm_num [uA,linear_utility]
  · norm_num [uB,linear_utility]
  · norm_num [three_a,uA,linear_utility]
  · norm_num [three_b,uB,linear_utility]

def bilateral_uA (z : Bundle) : ℝ := (1+z.1)*z.2

def bilateral_uB (z : Bundle) : ℝ := z.1*(1+z.2)

theorem affine_derivative (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a*t+b) a 0 := by
  simpa using (((hasDerivAt_id (0:ℝ)).const_mul a)).add_const b

theorem bilateral_axis_derivatives :
    HasDerivAt (fun t : ℝ => bilateral_uA (1+t,6)) 6 0 ∧
    HasDerivAt (fun t : ℝ => bilateral_uA (1,6+t)) 2 0 ∧
    HasDerivAt (fun t : ℝ => bilateral_uB (9+t,2)) 3 0 ∧
    HasDerivAt (fun t : ℝ => bilateral_uB (9,2+t)) 9 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · convert affine_derivative 6 12 using 1
    ext t; simp [bilateral_uA]; ring
  · convert affine_derivative 2 12 using 1
    ext t; simp [bilateral_uA]; ring
  · convert affine_derivative 3 27 using 1
    ext t; simp [bilateral_uB]; ring
  · convert affine_derivative 9 27 using 1
    ext t; simp [bilateral_uB]; ring

/-- Math Workspace anchor: h-d1c6b303136f0ded 固定交换比例的全部可行改进与端点。 -/
theorem bilateral_trade_exercise :
    (deriv (fun t : ℝ => bilateral_uA (1+t,6)) 0 /
      deriv (fun t : ℝ => bilateral_uA (1,6+t)) 0 = 3) ∧
    (deriv (fun t : ℝ => bilateral_uB (9+t,2)) 0 /
      deriv (fun t : ℝ => bilateral_uB (9,2+t)) 0 = 1/3) ∧
    (∀ t : ℝ, 0<t →
      (Feasible (10,8) (1+t,6-t) (9-t,2+t) ↔ t≤6) ∧
      bilateral_uA (1+t,6-t)-bilateral_uA (1,6)=t*(4-t) ∧
      bilateral_uB (9-t,2+t)-bilateral_uB (9,2)=t*(6-t) ∧
      (t<4 ↔
          (bilateral_uA (1,6)<bilateral_uA (1+t,6-t) ∧
            bilateral_uB (9,2)<bilateral_uB (9-t,2+t))) ∧
      (ParetoImprovement bilateral_uA bilateral_uB (10,8) (1,6) (9,2)
        (1+t,6-t) (9-t,2+t) ↔ t≤4)) ∧
    bilateral_uA (5,2)=bilateral_uA (1,6) ∧
    bilateral_uB (5,6)-bilateral_uB (9,2)=8 := by
  obtain ⟨ha₁,ha₂,hb₁,hb₂⟩ := bilateral_axis_derivatives
  refine ⟨by rw [ha₁.deriv,ha₂.deriv]; norm_num,
    by rw [hb₁.deriv,hb₂.deriv]; norm_num,?_,
    by norm_num [bilateral_uA], by norm_num [bilateral_uB]⟩
  intro t ht
  have hf : Feasible (10,8) (1+t,6-t) (9-t,2+t) ↔ t≤6 := by
    constructor
    · intro h
      exact sub_nonneg.mp h.1.2
    · intro h
      refine ⟨⟨by dsimp; linarith,sub_nonneg.mpr h⟩,
        ⟨by dsimp; linarith,by dsimp; linarith⟩,?_⟩
      apply Prod.ext <;> simp <;> ring
  have hA : bilateral_uA (1+t,6-t)-bilateral_uA (1,6)=t*(4-t) := by
    simp [bilateral_uA]; ring
  have hB : bilateral_uB (9-t,2+t)-bilateral_uB (9,2)=t*(6-t) := by
    simp [bilateral_uB]; ring
  refine ⟨hf,hA,hB,?_,?_⟩
  · constructor
    · intro h
      have hA' := mul_pos ht (sub_pos.mpr h)
      have hB' := mul_pos ht (sub_pos.mpr (show t<6 by linarith))
      exact ⟨by linarith,by linarith⟩
    · intro h
      have hpos : 0<t*(4-t) := by linarith [h.1]
      exact sub_pos.mp ((mul_pos_iff_of_pos_left ht).mp hpos)
  · constructor
    · intro h
      have hA' : 0≤t*(4-t) := by linarith [h.2.2.1]
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left ht).mp hA')
    · intro h
      have hfeasible : Feasible (10,8) (1,6) (9,2) := by
        norm_num [Feasible,Nonnegative,Prod.mk_add_mk]
      have hA' := mul_nonneg ht.le (sub_nonneg.mpr h)
      have hB' := mul_pos ht (sub_pos.mpr (show t<6 by linarith))
      exact ⟨hfeasible,hf.mpr (by linarith),by linarith,by linarith,Or.inr (by linarith)⟩

def capped_utility (z : Bundle) : ℝ := z.1+min z.2 2

theorem saturated_line_feasible_iff (a b : Bundle) :
    Feasible (0,5) a b ↔ ∃ s : ℝ, 0≤s ∧ s≤5 ∧ a=(0,s) ∧ b=(0,5-s) := by
  constructor
  · rintro ⟨⟨ha₁,ha₂⟩,⟨hb₁,hb₂⟩,h⟩
    have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
    change a.1+b.1=0 at hx
    change a.2+b.2=5 at hy
    exact ⟨a.2,ha₂,by linarith,Prod.ext (by dsimp; linarith) rfl,
      Prod.ext (by dsimp; linarith) (by dsimp; linarith)⟩
  · rintro ⟨s,hs₀,hs₅,rfl,rfl⟩
    refine ⟨⟨le_rfl,hs₀⟩,⟨le_rfl,sub_nonneg.mpr hs₅⟩,?_⟩
    apply Prod.ext <;> simp

theorem saturated_line_efficiency (s : ℝ) (hs₀ : 0≤s) (hs₅ : s≤5) :
    ParetoEfficient capped_utility (linear_utility 1 1) (0,5) (0,s) (0,5-s) ↔ s≤2 := by
  have hf : Feasible (0,5) (0,s) (0,5-s) :=
    (saturated_line_feasible_iff _ _).mpr ⟨s,hs₀,hs₅,rfl,rfl⟩
  constructor
  · intro hp
    by_contra! h
    apply hp.2
    refine ⟨(0,2),(0,3),hf, by norm_num [Feasible,Nonnegative,Prod.mk_add_mk],?_,?_,?_⟩
    · simp [capped_utility,min_eq_right h.le]
    · simp [linear_utility]; linarith
    · right
      simp [linear_utility]; linarith
  · intro hs₂
    refine ⟨hf,?_⟩
    rintro ⟨a',b',_,h',hA,hB,hstrict⟩
    obtain ⟨s',hs'₀,hs'₅,rfl,rfl⟩ := (saturated_line_feasible_iff _ _).mp h'
    have hle : s'≤s := by
      simp [linear_utility] at hB
      linarith
    have hle' : s≤s' := by
      simp [capped_utility,min_eq_left hs₂,min_eq_left (hle.trans hs₂)] at hA
      exact hA
    obtain rfl := le_antisymm hle' hle
    exact hstrict.elim (lt_irrefl _) (lt_irrefl _)

/-- Math Workspace anchor: h-74322ddc5e875521 零总量退化线段的完整帕累托有效性。 -/
theorem capped_total_line_exercise (a b : Bundle) :
    (Feasible (0,5) a b ↔ ∃ s : ℝ, 0≤s ∧ s≤5 ∧ a=(0,s) ∧ b=(0,5-s)) ∧
    (ParetoEfficient capped_utility (linear_utility 1 1) (0,5) a b ↔
      ∃ s : ℝ, 0≤s ∧ s≤2 ∧ a=(0,s) ∧ b=(0,5-s)) ∧
    (Feasible (0,5) a b → ¬ InteriorAllocation a b) := by
  refine ⟨saturated_line_feasible_iff _ _,?_,?_⟩
  · constructor
    · intro hp
      obtain ⟨s,hs₀,hs₅,rfl,rfl⟩ := (saturated_line_feasible_iff _ _).mp hp.1
      exact ⟨s,hs₀,(saturated_line_efficiency s hs₀ hs₅).mp hp,rfl,rfl⟩
    · rintro ⟨s,hs₀,hs₂,rfl,rfl⟩
      exact (saturated_line_efficiency _ hs₀ (by linarith)).mpr hs₂
  · intro hf hi
    obtain ⟨s,_,_,rfl,rfl⟩ := (saturated_line_feasible_iff _ _).mp hf
    exact (lt_irrefl _ hi.1)

end MathLibrary.MathematicalEconomics
