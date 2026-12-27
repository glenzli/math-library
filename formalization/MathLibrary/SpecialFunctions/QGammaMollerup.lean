import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace MathLibrary.SpecialFunctions
open Filter Set
open scoped Topology

noncomputable def q_bracket (q x : ℝ) : ℝ := (1 - q ^ x) / (1 - q)

private theorem q_bracket_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < q_bracket q x := by
  exact div_pos (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx)) (sub_pos.mpr hq1)

private theorem log_q_bracket_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℝ) :
    Tendsto (fun n : ℕ => Real.log (q_bracket q ((n : ℝ)+c))) atTop
      (𝓝 (Real.log (1/(1-q)))) := by
  have hp : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hpow : Tendsto (fun n : ℕ => q^((n : ℝ)+c)) atTop (𝓝 0) := by
    simpa [Real.rpow_add hq0, Real.rpow_natCast] using hp.mul_const (q^c)
  have hbr : Tendsto (fun n : ℕ => q_bracket q ((n : ℝ)+c)) atTop
        (𝓝 (1/(1-q))) := by
    simpa [q_bracket] using (hpow.const_sub 1).div_const (1-q)
  exact (Real.continuousAt_log (ne_of_gt (one_div_pos.mpr (sub_pos.mpr hq1)))).tendsto.comp hbr

/-- Two functions with the same additive step relation have a periodic difference on the
positive ray. -/
private theorem shift_diff {f g d : ℝ → ℝ}
    (hf : ∀ y > 0, f (y+1)=f y+d y) (hg : ∀ y > 0, g (y+1)=g y+d y)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    f (x+n)-g (x+n) = f x-g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : x + (↑(n+1) : ℝ)=x+n+1 := by push_cast; ring
    have pos : 0<x+(n:ℝ) := by positivity
    rw [eq, hf _ pos, hg _ pos]
    linarith

private theorem secant_bounds {f d : ℝ → ℝ} (hfconv : ConvexOn ℝ (Ioi 0) f)
    (hf : ∀ y > 0, f (y+1)=f y+d y) {a x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    x*d (a-1) ≤ f (a+x)-f a ∧ f (a+x)-f a ≤ x*d (a+x) := by
  have hleft : 0<a-1 := by linarith
  have hright : 0<a+x+1 := by linarith
  have hx2 : 0<a+x := by linarith
  have hl := hfconv.slope_mono_adjacent (x:=a-1) (y:=a) (z:=a+x)
    hleft hx2 (by linarith) (by linarith)
  have hu := hfconv.slope_mono_adjacent (x:=a) (y:=a+x) (z:=a+x+1)
    (by linarith : 0<a) hright (by linarith) (by linarith)
  have hfl := hf (a-1) hleft
  rw [sub_add_cancel] at hfl
  have hfu := hf (a+x) hx2
  have hlo : d (a-1) ≤ (f (a+x)-f a)/x := by
    rw [show a-(a-1)=1 by ring, show a+x-a=x by ring, div_one] at hl
    linarith
  have hup : (f (a+x)-f a)/x ≤ d (a+x) := by
    rw [show a+x-a=x by ring, show a+x+1-(a+x)=1 by ring, div_one] at hu
    linarith
  constructor
  · have he := (le_div_iff₀ hx).mp hlo
    linarith [mul_comm (d (a-1)) x]
  · have he := (div_le_iff₀ hx).mp hup
    linarith [mul_comm (d (a+x)) x]

private theorem convex_log_step_unique {f g d : ℝ → ℝ} {L : ℝ}
    (hfconv : ConvexOn ℝ (Ioi 0) f) (hgconv : ConvexOn ℝ (Ioi 0) g)
    (hf1 : f 1 = g 1)
    (hf : ∀ y > 0, f (y+1)=f y+d y) (hg : ∀ y > 0, g (y+1)=g y+d y)
    (hlim : ∀ c : ℝ, Tendsto (fun n : ℕ => d ((n : ℝ)+c)) atTop (𝓝 L))
    {x : ℝ} (hx : 0 < x) : f x = g x := by
  have h0 : ∀ n : ℕ, f ((n : ℝ)+2)=g ((n : ℝ)+2) := by
    intro n
    have h := shift_diff hf hg (show (0:ℝ)<1 by norm_num) (n+1)
    rw [hf1, sub_self, sub_eq_zero] at h
    rw [show 1 + (↑(n+1):ℝ) = (n:ℝ)+2 by push_cast; ring] at h
    exact h
  have hshift : ∀ n : ℕ, f ((n : ℝ)+2+x)-g ((n : ℝ)+2+x)=f x-g x := by
    intro n
    have h := shift_diff hf hg hx (n+2)
    rw [show x + (↑(n+2):ℝ) = (n:ℝ)+2+x by push_cast; ring] at h
    exact h
  have hb : ∀ n : ℕ,
      f x-g x ≤ x*(d ((n : ℝ)+2+x)-d ((n : ℝ)+1)) ∧
      g x-f x ≤ x*(d ((n : ℝ)+2+x)-d ((n : ℝ)+1)) := by
    intro n
    have ha : 1<(n:ℝ)+2 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]
    have ⟨fl,fu⟩ := secant_bounds hfconv hf ha hx
    have ⟨gl,gu⟩ := secant_bounds hgconv hg ha hx
    have eq : (n:ℝ)+2-1=(n:ℝ)+1 := by ring
    rw [eq] at fl gl
    constructor <;> nlinarith [h0 n,hshift n]
  have hu : Tendsto (fun n : ℕ => d ((n:ℝ)+2+x)) atTop (𝓝 L) := by
    simpa only [add_assoc] using hlim (2+x)
  have hv : Tendsto (fun n : ℕ => x*(d ((n:ℝ)+2+x)-d ((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (hu.sub (hlim 1)).const_mul x
  have hle : f x-g x ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hv
    (Filter.Eventually.of_forall fun n => (hb n).1)
  have hge : g x-f x ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hv
    (Filter.Eventually.of_forall fun n => (hb n).2)
  linarith

private theorem log_step {q : ℝ} (hq0 : 0<q) (hq1 : q<1) {F : ℝ → ℝ}
    (hpos : ∀ y>0, 0<F y)
    (hrec : ∀ y>0, F (y+1)=q_bracket q y*F y) :
    ∀ y>0, Real.log (F (y+1))=Real.log (F y)+Real.log (q_bracket q y) := by
  intro y hy
  rw [hrec y hy, Real.log_mul (ne_of_gt (q_bracket_pos hq0 hq1 hy)) (ne_of_gt (hpos y hy)),
    add_comm]

/-- Math Workspace anchor: h-e509f75f8cfa08c6. Two-sided logarithmic secant bound on the q-Gamma unit interval. -/
theorem q_gamma_log_secant_squeeze (q : ℝ) (hq0 : 0<q) (hq1 : q<1) (F : ℝ → ℝ)
    (hFpos : ∀ y>0, 0<F y)
    (hFconv : ConvexOn ℝ (Ioi 0) (fun y => Real.log (F y)))
    (hFrec : ∀ y>0, F (y+1)=q_bracket q y*F y)
    (n : ℕ) (hn : 2 ≤ n) {x : ℝ} (hx : 0<x) (hx1 : x ≤ 1) :
    Real.log (F n) + x*Real.log (q_bracket q ((n:ℝ)-1)) ≤ Real.log (F ((n:ℝ)+x)) ∧
    Real.log (F ((n:ℝ)+x)) ≤ Real.log (F n) + x*Real.log (q_bracket q n) := by
  have hN : 1 < (n : ℝ) := by exact_mod_cast (show 1<n by omega)
  have hs := log_step hq0 hq1 hFpos hFrec
  have ⟨hlo,_⟩ := secant_bounds hFconv hs hN hx
  have hnpos : (n:ℝ) ∈ Ioi 0 := by change 0 < (n:ℝ); linarith
  have hn1pos : (n:ℝ)+1 ∈ Ioi 0 := by change 0 < (n:ℝ)+1; linarith
  have hup := hFconv.2 hnpos hn1pos (show 0 ≤ 1-x by linarith) hx.le (by ring)
  simp only [smul_eq_mul] at hup
  rw [show (1-x)*(n:ℝ)+x*((n:ℝ)+1)=(n:ℝ)+x by ring, hs _ (by linarith)] at hup
  constructor <;> nlinarith

/-- Math Workspace anchor: h-e55d89245c2f0a3d. Uniqueness on the positive real ray of normalized, positive, log-convex q-step solutions. -/
theorem q_gamma_log_convex_unique (q : ℝ) (hq0 : 0<q) (hq1 : q<1) (F G : ℝ → ℝ)
    (hFpos : ∀ y>0, 0<F y) (hGpos : ∀ y>0, 0<G y)
    (hFone : F 1=1) (hGone : G 1=1)
    (hFconv : ConvexOn ℝ (Ioi 0) (fun y => Real.log (F y)))
    (hGconv : ConvexOn ℝ (Ioi 0) (fun y => Real.log (G y)))
    (hFrec : ∀ y>0, F (y+1)=q_bracket q y*F y)
    (hGrec : ∀ y>0, G (y+1)=q_bracket q y*G y)
    {x : ℝ} (hx : 0<x) : F x = G x := by
  have fstep := log_step hq0 hq1 hFpos hFrec
  have gstep := log_step hq0 hq1 hGpos hGrec
  have hlogs : Real.log (F x) = Real.log (G x) :=
    convex_log_step_unique hFconv hGconv (by simp [hFone,hGone]) fstep gstep
      (log_q_bracket_tendsto hq0 hq1) hx
  exact Real.log_injOn_pos (hFpos x hx) (hGpos x hx) hlogs
end MathLibrary.SpecialFunctions
