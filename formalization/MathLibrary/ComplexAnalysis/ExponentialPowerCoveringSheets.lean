import MathLibrary.ComplexAnalysis.HolomorphicLogarithmAndRoots
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology

/-- Math Workspace anchor: h-9fabf5d143f69f9c -/
noncomputable def exponentialDiskBranch (L : ℂ→ℂ) (k : ℤ) (z : ℂ) : ℂ :=
  L z+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)

/-- Math Workspace anchor: h-9fabf5d143f69f9c -/
noncomputable def powerDiskRoot (m : ℕ) (L : ℂ→ℂ) (z : ℂ) : ℂ := exp (L z/(m:ℂ))

/-- Math Workspace anchor: h-9fabf5d143f69f9c -/
noncomputable def powerDiskBranch (m : ℕ) (L : ℂ→ℂ) (j : Fin m) (z : ℂ) : ℂ :=
  exp (2*(Real.pi:ℂ)*Complex.I/(m:ℂ))^j.val * powerDiskRoot m L z

/-- Math Workspace anchor: h-9fabf5d143f69f9c -/
theorem punctured_disk_holomorphic_log {c : ℂ} {r : ℝ} (hr : 0<r)
    (hB : ball c r⊆({0}ᶜ : Set ℂ)) :
    ∃ L : ℂ→ℂ,DifferentiableOn ℂ L (ball c r) ∧ ∀ z∈ball c r,exp (L z)=z := by
  exact simply_connected_holomorphic_logarithm isOpen_ball
    (convex_complex_domain_simply_connected (convex_ball c r) ⟨c,mem_ball_self hr⟩)
    differentiableOn_id (fun z hz=>hB hz)

private theorem disk_branch_properties {c:ℂ} {r:ℝ} (hr : 0<r) {f g:ℂ→ℂ}
    (hf : DifferentiableOn ℂ f (g '' ball c r))
    (hg : DifferentiableOn ℂ g (ball c r)) (hinv : ∀ z∈ball c r,f (g z)=z) :
    IsOpen (g '' ball c r) ∧ (g '' ball c r).Nonempty ∧
    BiholomorphicBetween f g (g '' ball c r) (ball c r) := by
  have hconn := (convex_ball c r).isConnected ⟨c,mem_ball_self hr⟩
  have hgi : InjOn g (ball c r) := by
    intro x hx y hy he
    have h := congrArg f he
    rwa [hinv x hx,hinv y hy] at h
  have hnon : ¬∃ a : ℂ,EqOn g (fun _=>a) (ball c r) := by
    rintro ⟨a,ha⟩
    let w := c+((r/2:ℝ):ℂ)
    have hw : w∈ball c r := by
      rw [mem_ball_iff_norm]
      change ‖c+((r/2:ℝ):ℂ)-c‖<r
      rw [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
      linarith
    have hc : c∈ball c r := mem_ball_self hr
    have hcw := hgi hc hw ((ha hc).trans (ha hw).symm)
    have hzero : ((r/2:ℝ):ℂ)=0 := by change c=c+((r/2:ℝ):ℂ) at hcw; linear_combination -hcw
    exact (ofReal_ne_zero.mpr (half_pos hr).ne') hzero
  have hgo := holomorphic_open_mapping_connected isOpen_ball hconn hg hnon
    (ball c r) subset_rfl isOpen_ball
  have hmap : MapsTo g (ball c r) (g '' ball c r) := fun x hx=>mem_image_of_mem g hx
  have hfmap : MapsTo f (g '' ball c r) (ball c r) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hinv z hz]; exact hz
  have hi : InvOn g f (g '' ball c r) (ball c r) := by
    constructor
    · rintro _ ⟨z,hz,rfl⟩
      rw [hinv z hz]
    · exact hinv
  exact ⟨hgo,⟨g c,mem_image_of_mem g (mem_ball_self hr)⟩,hi.bijOn hfmap hmap,hmap,hi,hf,hg⟩

/-- Math Workspace anchor: h-9fabf5d143f69f9c -/
theorem exponential_disk_branches {c : ℂ} {r : ℝ} (hr : 0<r) {L : ℂ→ℂ}
    (hLd : DifferentiableOn ℂ L (ball c r)) (hLe : ∀ z∈ball c r,exp (L z)=z) :
    (∀ k : ℤ, IsOpen (exponentialDiskBranch L k '' ball c r) ∧
      (exponentialDiskBranch L k '' ball c r).Nonempty ∧
      BiholomorphicBetween exp (exponentialDiskBranch L k) (exponentialDiskBranch L k '' ball c r) (ball c r)) ∧
    ∀ w∈exp ⁻¹' ball c r,∃! k : ℤ,w∈exponentialDiskBranch L k '' ball c r := by
  have hinv (k : ℤ) (z : ℂ) (hz : z∈ball c r) : exp (exponentialDiskBranch L k z)=z := by
    rw [exponentialDiskBranch,exp_add,hLe z hz,exp_int_mul_two_pi_mul_I,mul_one]
  refine ⟨fun k=>disk_branch_properties hr differentiable_exp.differentiableOn (hLd.add_const _) (hinv k),?_⟩
  intro w hw
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp ((hLe (exp w) hw).symm)
  refine ⟨k,⟨exp w,hw,hk.symm⟩,?_⟩
  intro j hj
  obtain ⟨z,hz,he⟩ := hj
  have hz' : z=exp w := (hinv j z hz).symm.trans (congrArg exp he)
  subst z
  have h : (j:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    have h₁ : L (exp w)+(j:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=w := he
    linear_combination h₁-hk.symm
  have hn : (2*(Real.pi:ℂ)*Complex.I)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact_mod_cast (mul_right_cancel₀ hn h)

private theorem power_root_inv {m : ℕ} (hm : m≠0) {L : ℂ→ℂ} {z : ℂ}
    (hz : exp (L z)=z) : powerDiskRoot m L z^m=z := by
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm
  rw [powerDiskRoot,←exp_nat_mul,mul_div_cancel₀ _ hmC,hz]

/-- Math Workspace anchor: h-9fabf5d143f69f9c -/
theorem power_disk_branches {m : ℕ} (hm : 2≤m) {c : ℂ} {r : ℝ} (hr : 0<r)
    {L : ℂ→ℂ} (hLd : DifferentiableOn ℂ L (ball c r)) (hLe : ∀ z∈ball c r,exp (L z)=z) :
    (∀ j : Fin m, IsOpen (powerDiskBranch m L j '' ball c r) ∧
      (powerDiskBranch m L j '' ball c r).Nonempty ∧
      BiholomorphicBetween (fun w : ℂ=>w^m) (powerDiskBranch m L j)
        (powerDiskBranch m L j '' ball c r) (ball c r)) ∧
    ∀ w∈(fun w : ℂ=>w^m) ⁻¹' ball c r,∃! j : Fin m,w∈powerDiskBranch m L j '' ball c r := by
  have hm0 : m≠0 := by omega
  letI : NeZero m := ⟨hm0⟩
  let ω := exp (2*(Real.pi:ℂ)*Complex.I/(m:ℂ))
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm0
  have hinv (j : Fin m) (z : ℂ) (hz : z∈ball c r) : (powerDiskBranch m L j z)^m=z := by
    change (ω^j.val*powerDiskRoot m L z)^m=z
    rw [mul_pow,pow_right_comm ω,hω.pow_eq_one,one_pow,one_mul,power_root_inv hm0 (hLe z hz)]
  have hD (j:Fin m) : DifferentiableOn ℂ (powerDiskBranch m L j) (ball c r) :=
    (differentiable_exp.comp_differentiableOn (hLd.div_const _)).const_mul _
  refine ⟨fun j=>disk_branch_properties hr (differentiable_id.fun_pow m).differentiableOn (hD j) (hinv j),?_⟩
  intro w hw
  let z := w^m
  have hR : powerDiskRoot m L z≠0 := exp_ne_zero _
  have hwr : (w/powerDiskRoot m L z)^m=1 := by
    rw [div_pow,power_root_inv hm0 (hLe z hw)]
    exact div_self (by change z≠0; rw [←power_root_inv hm0 (hLe z hw)]; exact pow_ne_zero _ hR)
  obtain ⟨j,hj,he⟩ := hω.eq_pow_of_pow_eq_one hwr
  have hej : powerDiskBranch m L ⟨j,hj⟩ z=w := by
    change ω^j*powerDiskRoot m L z=w
    rw [he,div_mul_cancel₀ _ hR]
  refine ⟨⟨j,hj⟩,⟨z,hw,hej⟩,?_⟩
  intro l hl
  obtain ⟨z',hz',he'⟩ := hl
  have hzz : z'=z := (hinv l z' hz').symm.trans (congrArg (fun w : ℂ=>w^m) he')
  subst z'
  have hh : ω^l.val*powerDiskRoot m L z=ω^j*powerDiskRoot m L z := he'.trans hej.symm
  exact Fin.ext (hω.pow_inj l.isLt hj (mul_right_cancel₀ hR hh))

/-- Math Workspace anchor: h-9fabf5d143f69f9c -/
theorem exponential_and_power_coverings (m : ℕ) (hm : 2≤m) :
    IsCoveringMap (fun w : ℂ=> (⟨exp w,exp_ne_zero w⟩ : {z : ℂ // z≠0})) ∧
    IsCoveringMap (fun w : {z : ℂ // z≠0}=> (⟨(w:ℂ)^m,pow_ne_zero m w.property⟩ : {z : ℂ // z≠0})) ∧
    Differentiable ℂ exp ∧ Differentiable ℂ (fun w : ℂ=>w^m) := by
  have hmC : (m:ℂ)≠0 := by exact_mod_cast (show m≠0 by omega)
  exact ⟨Complex.isCoveringMap_exp,isCoveringMap_npow m hmC,differentiable_exp,differentiable_id.fun_pow m⟩

/-- Math Workspace anchor: h-9fabf5d143f69f9c -/
theorem punctured_coverings_surjective (m : ℕ) (hm : 2≤m) :
    Function.Surjective (fun w : ℂ=> (⟨exp w,exp_ne_zero w⟩ : {z : ℂ // z≠0})) ∧
    Function.Surjective (fun w : {z : ℂ // z≠0}=> (⟨(w:ℂ)^m,pow_ne_zero m w.property⟩ : {z : ℂ // z≠0})) := by
  constructor
  · intro y
    exact ⟨log y,Subtype.ext (exp_log y.property)⟩
  · intro y
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (y:ℂ) (n:=m) (by omega)
    have hn : w≠0 := by
      intro he
      subst w
      rw [zero_pow (by omega : m≠0)] at hw
      exact y.property hw.symm
    exact ⟨⟨w,hn⟩,Subtype.ext hw⟩

/-- Math Workspace anchor: h-9fabf5d143f69f9c -/
theorem power_not_covering_at_zero (m : ℕ) (hm : 2≤m) :
    ¬ IsCoveringMap (fun w : ℂ=>w^m) := by
  intro h
  let ω := exp (2*(Real.pi:ℂ)*Complex.I/(m:ℂ))
  have hp : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m (by omega)
  have hω : ω≠1 := by
    intro he
    have hh := (hp.pow_eq_one_iff_dvd 1).mp (by simp [he])
    have hle := Nat.le_of_dvd zero_lt_one hh
    omega
  have hmC : (m:ℂ)≠0 := by exact_mod_cast (show m≠0 by omega)
  have hnorm : ‖ω‖=1 := by
    dsimp [ω]
    rw [norm_exp,show (m:ℂ)=((m:ℝ):ℂ) by norm_num,div_ofReal_re]
    simp [mul_re,mul_im]
  obtain ⟨U,ho,h0,hi⟩ := h.isLocalHomeomorph.isLocallyInjective 0
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  let a : ℂ := ((r/2:ℝ):ℂ)
  have ha0 : a≠0 := ofReal_ne_zero.mpr (half_pos hr).ne'
  have ha : a∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff]
    change ‖((r/2:ℝ):ℂ)‖<r
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    linarith
  have hb : ω*a∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,hnorm,one_mul]
    exact mem_ball_zero_iff.mp ha
  have he : (ω*a)^m=a^m := by rw [mul_pow,hp.pow_eq_one,one_mul]
  have hh := hi (hball hb) (hball ha) he
  exact hω (mul_right_cancel₀ ha0 (hh.trans (one_mul a).symm))

end MathLibrary.ComplexAnalysis
