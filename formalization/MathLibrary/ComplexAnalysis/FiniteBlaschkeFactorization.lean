import MathLibrary.ComplexAnalysis.DiskMobiusSchwarzPick
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.BigOperators.Ring.List

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Function Filter
open scoped Topology ComplexConjugate ENat Classical

noncomputable section

def finiteBlaschkeProduct (as : List ℂ) (z : ℂ) : ℂ :=
  (as.map (fun a => diskMobius a z)).prod

def blaschkeFactorOut (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  (1-conj a*z)*dslope f a z

private theorem diskMemNhd {a : ℂ} (ha : a ∈ unitDiskSet) : unitDiskSet ∈ 𝓝 a :=
  isOpen_ball.mem_nhds ha

private theorem blaschke_disk_zero : (0:ℂ) ∈ unitDiskSet := mem_ball_self zero_lt_one

private theorem phi_eq_zero_iff_disk {a z : ℂ} (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet) :
    diskMobius a z=0 ↔ z=a := by
  rw [diskMobius,div_eq_zero_iff]
  simp [diskMobius_den_ne ha hz,sub_eq_zero]

/-- Math Workspace anchor: h-68ef76aa41e73461 -/
theorem blaschkeFactor_order {a z : ℂ} (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet) :
    analyticOrderAt (diskMobius a) z = if z=a then 1 else 0 := by
  have hd := (diskMobius_differentiable ha).analyticAt (diskMemNhd hz)
  by_cases h : z=a
  · subst z
    rw [if_pos rfl]
    apply hd.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (diskMobius_center a)
    rw [(diskMobius_deriv_center ha).deriv]
    have hpos : 0 < 1-‖a‖^2 := by
      apply sub_pos.mpr
      simpa only [one_pow] using
        (sq_lt_sq₀ (norm_nonneg a) (zero_le_one : (0:ℝ)≤1)).mpr (mem_ball_zero_iff.mp ha)
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
  · rw [if_neg h]
    exact hd.analyticOrderAt_eq_zero.mpr ((phi_eq_zero_iff_disk ha hz).not.mpr h)

private theorem closedDisk_map_of_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDiskSet)
    (hm : ∀ z ∈ unitDiskSet, ‖f z‖≤1) {a : ℂ} (ha : a ∈ unitDiskSet) (h0 : f a=0) :
    MapsTo f unitDiskSet unitDiskSet := by
  intro z hz
  apply mem_ball_zero_iff.mpr
  by_contra! h
  have he : ‖f z‖=1 := le_antisymm (hm z hz) h
  have hmax : IsMaxOn (norm ∘ f) unitDiskSet z :=
    isMaxOn_iff.mpr (fun w hw => by simpa [he] using hm w hw)
  have hconst := holomorphic_const_of_local_maximum isOpen_ball ((convex_ball (0:ℂ) 1).isConnected ⟨a,ha⟩)
    hz hf (hmax.isLocalMax (diskMemNhd hz))
  have heq : f a = f z := hconst ha
  rw [h0] at heq
  rw [← heq,norm_zero] at he
  norm_num at he

/-- Math Workspace anchor: h-68ef76aa41e73461 -/
theorem blaschkeFactorOut_data {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDiskSet)
    (hm : ∀ z ∈ unitDiskSet, ‖f z‖≤1) {a : ℂ} (ha : a ∈ unitDiskSet) (h0 : f a=0) :
    DifferentiableOn ℂ (blaschkeFactorOut f a) unitDiskSet ∧
    (∀ z ∈ unitDiskSet, ‖blaschkeFactorOut f a z‖≤1) ∧
    EqOn f (fun z => diskMobius a z * blaschkeFactorOut f a z) unitDiskSet := by
  let g := blaschkeFactorOut f a
  have hd : Differentiable ℂ (fun z : ℂ => 1-conj a*z) := by fun_prop
  have hg : DifferentiableOn ℂ g unitDiskSet :=
    hd.differentiableOn.mul ((differentiableOn_dslope (diskMemNhd ha)).mpr hf)
  have hfactor : EqOn f (fun z => diskMobius a z*g z) unitDiskSet := by
    intro z hz
    have eq : (z-a)*dslope f a z=f z := by
      simpa only [smul_eq_mul,h0,sub_zero] using sub_smul_dslope f a z
    change f z = (z-a)/(1-conj a*z)*((1-conj a*z)*dslope f a z)
    rw [← mul_assoc,div_mul_cancel₀ _ (diskMobius_den_ne ha hz),eq]
  have hopen := closedDisk_map_of_zero hf hm ha h0
  have hbound := (diskSchwarzPick_bounds hf hopen ha).1
  have hn (z : ℂ) (hz : z ∈ unitDiskSet) (hne : z≠a) : ‖g z‖≤1 := by
    have h := hbound z hz
    rw [h0,show diskMobius 0 (f z)=f z by simp [diskMobius],hfactor hz,norm_mul] at h
    have hp : 0<‖diskMobius a z‖ := norm_pos_iff.mpr ((phi_eq_zero_iff_disk ha hz).not.mpr hne)
    exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_one] using h)
  refine ⟨hg,?_,hfactor⟩
  intro z hz
  rcases eq_or_ne z a with rfl | hne
  · have hcont : ContinuousAt (norm ∘ g) z :=
      (hg.differentiableAt (diskMemNhd hz)).continuousAt.norm
    haveI : NeBot (𝓝[≠] z) := inferInstance
    have hlim : Tendsto (norm ∘ g) (𝓝[≠] z) (𝓝 ‖g z‖) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (diskMemNhd hz)] with w hne hw
    exact hn w hw hne
  · exact hn z hz hne

private theorem blaschkeFactorOut_order {f : ℂ → ℂ}
    {a : ℂ} (ha : a ∈ unitDiskSet)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g unitDiskSet)
    (heq : EqOn f (fun z => diskMobius a z*g z) unitDiskSet)
    {b : ℂ} (hb : b ∈ unitDiskSet) :
    analyticOrderAt f b = (if b=a then 1 else 0)+analyticOrderAt g b := by
  have he : f =ᶠ[𝓝 b] (diskMobius a)*g := by
    filter_upwards [diskMemNhd hb] with z hz
    exact heq hz
  rw [analyticOrderAt_congr he,
    analyticOrderAt_mul ((diskMobius_differentiable ha).analyticAt (diskMemNhd hb))
      (hg.analyticAt (diskMemNhd hb)),blaschkeFactor_order ha hb]

/-- Math Workspace anchor: h-68ef76aa41e73461
The remaining factor is holomorphic and bounded by one, with actual multiplicity accounting
for repeated entries of the input list, including analytically infinite order. -/
theorem finiteBlaschke_factorization (as : List ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDiskSet) (hm : ∀ z ∈ unitDiskSet, ‖f z‖≤1)
    (ha : ∀ a∈as, a∈unitDiskSet)
    (ho : ∀ b∈unitDiskSet, (as.count b : ℕ∞)≤analyticOrderAt f b) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g unitDiskSet ∧
      (∀ z∈unitDiskSet, ‖g z‖≤1) ∧ EqOn f (fun z => finiteBlaschkeProduct as z*g z) unitDiskSet := by
  induction as generalizing f with
  | nil =>
    exact ⟨f,hf,hm,fun _ _ => by simp [finiteBlaschkeProduct]⟩
  | cons a as ih =>
    have ha' := ha a (List.mem_cons_self)
    have hora := ho a ha'
    have hc : (1:ℕ∞) ≤ ((a::as).count a : ℕ∞) := by
      exact_mod_cast (by simp [List.count_cons_self] : 1 ≤ (a::as).count a)
    have hne : analyticOrderAt f a ≠ 0 := by
      intro h
      have := hc.trans hora
      rw [h] at this
      norm_num at this
    have h0 := (hf.analyticAt (diskMemNhd ha')).analyticOrderAt_ne_zero.mp hne
    let g := blaschkeFactorOut f a
    obtain ⟨hg,hgm,heq⟩ := blaschkeFactorOut_data hf hm ha' h0
    have htail : ∀ b∈unitDiskSet, (as.count b:ℕ∞) ≤ analyticOrderAt g b := by
      intro b hb
      have h := ho b hb
      rw [blaschkeFactorOut_order ha' hg heq hb] at h
      by_cases hba : b=a
      · subst b
        rw [if_pos rfl,List.count_cons_self,Nat.cast_add,Nat.cast_one] at h
        exact (ENat.add_le_add_iff_left (by simp : (1:ℕ∞) ≠ ⊤)).mp (by simpa only [add_comm] using h)
      · rw [if_neg hba,zero_add,List.count_cons_of_ne (Ne.symm hba)] at h
        exact h
    obtain ⟨k,hkd,hkm,hkeq⟩ := ih hg hgm (fun b hb => ha b (List.mem_cons_of_mem a hb)) htail
    refine ⟨k,hkd,hkm,?_⟩
    intro z hz
    rw [heq hz]
    change diskMobius a z * blaschkeFactorOut f a z = finiteBlaschkeProduct (a::as) z * k z
    rw [hkeq hz]
    simp [finiteBlaschkeProduct,mul_assoc]

/-- Math Workspace anchor: h-68ef76aa41e73461 -/
theorem finiteBlaschke_bound (as : List ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDiskSet) (hm : MapsTo f unitDiskSet unitDiskSet)
    (ha : ∀ a∈as, a∈unitDiskSet)
    (ho : ∀ b∈unitDiskSet, (as.count b:ℕ∞)≤analyticOrderAt f b) :
    ∀ z∈unitDiskSet, ‖f z‖≤(as.map (fun a => ‖diskMobius a z‖)).prod := by
  obtain ⟨g,_,hg,heq⟩ := finiteBlaschke_factorization as hf
    (fun z hz => (mem_ball_zero_iff.mp (hm hz)).le) ha ho
  intro z hz
  rw [heq hz,norm_mul]
  calc
    _ ≤ ‖finiteBlaschkeProduct as z‖*1 := mul_le_mul_of_nonneg_left (hg z hz) (norm_nonneg _)
    _ = _ := by simp [finiteBlaschkeProduct,List.norm_prod,List.map_map,Function.comp_def]

private theorem finiteBlaschke_ne_zero {as : List ℂ} {z : ℂ}
    (hz : z ∈ unitDiskSet) (hz' : z∉as) (ha : ∀ a∈as, a∈unitDiskSet) :
    finiteBlaschkeProduct as z ≠ 0 := by
  unfold finiteBlaschkeProduct
  apply List.prod_ne_zero
  intro h
  obtain ⟨a,hm,heq⟩ := List.mem_map.mp h
  apply hz'
  rwa [(phi_eq_zero_iff_disk (ha a hm) hz).mp heq]

/-- Math Workspace anchor: h-68ef76aa41e73461 -/
theorem finiteBlaschke_rigidity (as : List ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDiskSet) (hm : MapsTo f unitDiskSet unitDiskSet)
    (ha : ∀ a∈as, a∈unitDiskSet)
    (ho : ∀ b∈unitDiskSet, (as.count b:ℕ∞)≤analyticOrderAt f b)
    {z : ℂ} (hz : z ∈ unitDiskSet) (hne : z ∉ as)
    (he : ‖f z‖=(as.map (fun a => ‖diskMobius a z‖)).prod) :
    ∃ l : ℂ, ‖l‖=1 ∧ EqOn f (fun w => l*finiteBlaschkeProduct as w) unitDiskSet := by
  obtain ⟨g,hgd,hg,heq⟩ := finiteBlaschke_factorization as hf
    (fun w hw => (mem_ball_zero_iff.mp (hm hw)).le) ha ho
  have he' : ‖f z‖=‖finiteBlaschkeProduct as z‖ := by
    simpa [finiteBlaschkeProduct,List.norm_prod,List.map_map,Function.comp_def] using he
  rw [heq hz,norm_mul] at he'
  have hl : ‖g z‖=1 :=
    mul_left_cancel₀ (norm_ne_zero_iff.mpr (finiteBlaschke_ne_zero hz hne ha)) (by simpa using he')
  have hmax : IsMaxOn (norm ∘ g) unitDiskSet z :=
    isMaxOn_iff.mpr (fun w hw => by simpa [hl] using hg w hw)
  have hconst := holomorphic_const_of_local_maximum isOpen_ball
    ((convex_ball (0:ℂ) 1).isConnected ⟨z,hz⟩) hz hgd (hmax.isLocalMax (diskMemNhd hz))
  refine ⟨g z,hl,fun w hw => ?_⟩
  rw [heq hw]
  change finiteBlaschkeProduct as w * g w = g z * finiteBlaschkeProduct as w
  rw [hconst hw,mul_comm]

/-- Math Workspace anchor: h-68ef76aa41e73461 -/
theorem finiteBlaschke_rotation_equalities {as : List ℂ} {f : ℂ → ℂ} {l : ℂ}
    (hl : ‖l‖=1) (h : EqOn f (fun z => l*finiteBlaschkeProduct as z) unitDiskSet) :
    ∀ z∈unitDiskSet, ‖f z‖=(as.map (fun a => ‖diskMobius a z‖)).prod := by
  intro z hz
  rw [h hz,norm_mul,hl,one_mul]
  simp [finiteBlaschkeProduct,List.norm_prod,List.map_map,Function.comp_def]

private theorem finiteBlaschke_replicate_zero (m : ℕ) (z : ℂ) :
    finiteBlaschkeProduct (List.replicate m 0) z=z^m := by
  simp [finiteBlaschkeProduct,List.map_replicate,List.prod_replicate,diskMobius]

/-- Math Workspace anchor: h-68ef76aa41e73461 -/
theorem finiteBlaschke_higher_derivative {f : ℂ → ℂ} (m : ℕ)
    (hf : DifferentiableOn ℂ f unitDiskSet) (hm : MapsTo f unitDiskSet unitDiskSet)
    (ho : (m:ℕ∞)≤analyticOrderAt f 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g unitDiskSet ∧ (∀ z∈unitDiskSet, ‖g z‖≤1) ∧
      EqOn f (fun z => z^m*g z) unitDiskSet ∧
      iteratedDeriv m f 0=(m.factorial:ℂ)*g 0 ∧
      ‖iteratedDeriv m f 0‖≤m.factorial := by
  have hmem : ∀ a∈List.replicate m (0:ℂ), a∈unitDiskSet := by
    intro a ha
    have he := List.mem_replicate.mp ha
    simpa [he.2] using blaschke_disk_zero
  have hcount : ∀ b∈unitDiskSet, ((List.replicate m (0:ℂ)).count b:ℕ∞)≤analyticOrderAt f b := by
    intro b hb
    by_cases h : b=0
    · subst b; simpa using ho
    · simp [List.count_replicate,Ne.symm h]
  obtain ⟨g,hgd,hg,heq⟩ := finiteBlaschke_factorization (List.replicate m 0) hf
    (fun z hz => (mem_ball_zero_iff.mp (hm hz)).le) hmem hcount
  have heq' : EqOn f (fun z => z^m*g z) unitDiskSet := by
    intro z hz
    simpa [finiteBlaschke_replicate_zero] using heq hz
  have he : f =ᶠ[𝓝 (0:ℂ)] fun z => z^m*g z := by
    filter_upwards [diskMemNhd blaschke_disk_zero] with z hz
    exact heq' hz
  have hder : iteratedDeriv m f 0=(m.factorial:ℂ)*g 0 := by
    rw [he.iteratedDeriv_eq m,
      iteratedDeriv_fun_mul (f := fun z : ℂ => z^m) (g := g)
        (by fun_prop) ((hgd.analyticAt (diskMemNhd blaschke_disk_zero)).contDiffAt)]
    rw [Finset.sum_eq_single m]
    · rw [iteratedDeriv_fun_pow_zero,if_pos rfl]
      simp
    · intro i hi hne
      rw [iteratedDeriv_fun_pow_zero,if_neg hne]
      simp
    · exact fun h => False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  refine ⟨g,hgd,hg,heq',hder,?_⟩
  rw [hder,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (m.factorial:ℝ)*1 := mul_le_mul_of_nonneg_left (hg 0 blaschke_disk_zero) (Nat.cast_nonneg _)
    _ = _ := mul_one _

end
end MathLibrary.ComplexAnalysis
