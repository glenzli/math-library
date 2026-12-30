import MathLibrary.ComplexAnalysis.DiskMobiusSchwarzPick

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Function Filter
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-09ae854904056c1b -/
def upperHalfPlaneDomain : Set ℂ := {z | 0 < z.im}

/-- Math Workspace anchor: h-09ae854904056c1b -/
def cayleyDisk (z : ℂ) : ℂ := (z-I)/(z+I)

/-- Math Workspace anchor: h-09ae854904056c1b -/
def inverseCayleyDisk (w : ℂ) : ℂ := I*(1+w)/(1-w)

private theorem half_im {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) : 0 < z.im := hz

private theorem half_open : IsOpen upperHalfPlaneDomain := isOpen_lt continuous_const Complex.continuous_im

private theorem half_den {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) : z+I ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp at h'
  linarith [half_im hz]

private theorem cayley_inv_den {w : ℂ} (hw : w ∈ unitDiskSet) : 1-w ≠ 0 := by
  intro h
  have he : w=1 := by linear_combination -h
  have hh := mem_ball_zero_iff.mp hw
  rw [he,norm_one] at hh
  exact (lt_irrefl _ hh)

private theorem cayley_disk_pos {w : ℂ} (hw : w ∈ unitDiskSet) : 0 < 1-‖w‖^2 := by
  have h := (sq_lt_sq₀ (norm_nonneg w) (zero_le_one : (0:ℝ)≤1)).mpr (mem_ball_zero_iff.mp hw)
  exact sub_pos.mpr (by simpa only [one_pow] using h)

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem cayleyDisk_modulus {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    1-‖cayleyDisk z‖^2 = 4*z.im/‖z+I‖^2 := by
  have hne : ‖z+I‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (half_den hz))
  have hsq : ‖z+I‖^2-‖z-I‖^2=4*z.im := by
    simp only [Complex.sq_norm,normSq_apply,add_re,add_im,sub_re,sub_im,I_re,I_im]
    ring
  rw [cayleyDisk,norm_div,div_pow,← hsq,sub_div,div_self hne]

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem inverseCayleyDisk_im {w : ℂ} (hw : w ∈ unitDiskSet) :
    (inverseCayleyDisk w).im = (1-‖w‖^2)/‖1-w‖^2 := by
  have hne := (normSq_pos.mpr (cayley_inv_den hw)).ne'
  rw [inverseCayleyDisk,div_im,Complex.sq_norm,Complex.sq_norm]
  simp only [I_mul_re,I_mul_im,add_re,add_im,sub_re,sub_im,one_re,one_im]
  rw [normSq_apply w]
  field_simp [hne]
  ring

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem cayleyDisk_maps : MapsTo cayleyDisk upperHalfPlaneDomain unitDiskSet := by
  intro z hz
  have h : 0 < 1-‖cayleyDisk z‖^2 := by
    rw [cayleyDisk_modulus hz]
    exact div_pos (mul_pos (by norm_num) (half_im hz))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (half_den hz)))
  apply mem_ball_zero_iff.mpr
  apply (sq_lt_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1)).mp
  linarith

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem inverseCayleyDisk_maps : MapsTo inverseCayleyDisk unitDiskSet upperHalfPlaneDomain := by
  intro w hw
  change 0 < (inverseCayleyDisk w).im
  rw [inverseCayleyDisk_im hw]
  exact div_pos (cayley_disk_pos hw) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (cayley_inv_den hw)))

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem cayleyDisk_differentiable : DifferentiableOn ℂ cayleyDisk upperHalfPlaneDomain := by
  unfold cayleyDisk
  have hnum : Differentiable ℂ (fun z : ℂ => z-I) := by fun_prop
  have hden : Differentiable ℂ (fun z : ℂ => z+I) := by fun_prop
  exact hnum.differentiableOn.div hden.differentiableOn fun z hz => half_den hz

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem inverseCayleyDisk_differentiable : DifferentiableOn ℂ inverseCayleyDisk unitDiskSet := by
  unfold inverseCayleyDisk
  have hnum : Differentiable ℂ (fun w : ℂ => I*(1+w)) := by fun_prop
  have hden : Differentiable ℂ (fun w : ℂ => 1-w) := by fun_prop
  exact hnum.differentiableOn.div hden.differentiableOn fun w hw => cayley_inv_den hw

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem inverseCayleyDisk_cayleyDisk {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    inverseCayleyDisk (cayleyDisk z)=z := by
  have hd := half_den hz
  have hn := cayley_inv_den (cayleyDisk_maps hz)
  unfold cayleyDisk at hn
  unfold inverseCayleyDisk cayleyDisk
  apply (div_eq_iff hn).mpr
  field_simp [hd]
  ring

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem cayleyDisk_inverseCayleyDisk {w : ℂ} (hw : w ∈ unitDiskSet) :
    cayleyDisk (inverseCayleyDisk w)=w := by
  have hd := cayley_inv_den hw
  have hn := half_den (inverseCayleyDisk_maps hw)
  unfold inverseCayleyDisk at hn
  unfold cayleyDisk inverseCayleyDisk
  apply (div_eq_iff hn).mpr
  field_simp [hd]
  ring

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem cayleyDisk_hasDerivAt {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    HasDerivAt cayleyDisk (2*I/(z+I)^2) z := by
  have h := ((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I) (half_den hz)
  convert h using 1
  simp only [id_eq]
  ring

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem cayleyDisk_deriv_norm {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    ‖deriv cayleyDisk z‖ = 2/‖z+I‖^2 := by
  rw [(cayleyDisk_hasDerivAt hz).deriv,norm_div,norm_mul,norm_pow,norm_I,mul_one]
  norm_num

private def PlaneAuto (s : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f s ∧ MapsTo f s s ∧
    ∃ g, DifferentiableOn ℂ g s ∧ MapsTo g s s ∧ LeftInvOn g f s ∧ RightInvOn g f s

/-- Math Workspace anchor: h-09ae854904056c1b -/
def IsUpperHalfPlaneAutomorphism (f : ℂ → ℂ) : Prop := PlaneAuto upperHalfPlaneDomain f

private theorem plane_auto_congr {s : Set ℂ} {f g : ℂ → ℂ} (h : PlaneAuto s f)
    (he : EqOn f g s) : PlaneAuto s g := by
  rcases h with ⟨hd,hm,k,hkd,hkm,hkl,hkr⟩
  have hgm : MapsTo g s s := fun x hx => he hx ▸ hm hx
  refine ⟨hd.congr (fun x hx => (he hx).symm),hgm,k,hkd,hkm,?_,?_⟩
  · intro x hx; rw [← he hx]; exact hkl hx
  · intro x hx; rw [← he (hkm hx)]; exact hkr hx

private theorem plane_auto_conjugate {s t : Set ℂ} {T S f : ℂ → ℂ}
    (hTd : DifferentiableOn ℂ T s) (hTm : MapsTo T s t)
    (hSd : DifferentiableOn ℂ S t) (hSm : MapsTo S t s)
    (hST : LeftInvOn S T s) (hTS : LeftInvOn T S t)
    (hf : PlaneAuto s f) : PlaneAuto t (T ∘ f ∘ S) := by
  rcases hf with ⟨hfd,hfm,g,hgd,hgm,hgl,hgr⟩
  refine ⟨hTd.comp (hfd.comp hSd hSm) (hfm.comp hSm),hTm.comp (hfm.comp hSm),
    T ∘ g ∘ S,hTd.comp (hgd.comp hSd hSm) (hgm.comp hSm),hTm.comp (hgm.comp hSm),?_,?_⟩
  · intro x hx
    change T (g (S (T (f (S x)))))=x
    rw [hST (hfm (hSm hx)),hgl (hSm hx),hTS hx]
  · intro x hx
    change T (f (S (T (g (S x)))))=x
    rw [hST (hgm (hSm hx)),hgr (hSm hx),hTS hx]

/-- Math Workspace anchor: h-09ae854904056c1b -/
def halfPlaneNormalize (F : ℂ → ℂ) : ℂ → ℂ := cayleyDisk ∘ F ∘ inverseCayleyDisk

private theorem halfPlaneNormalize_data {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneDomain)
    (hm : MapsTo F upperHalfPlaneDomain upperHalfPlaneDomain) :
    DifferentiableOn ℂ (halfPlaneNormalize F) unitDiskSet ∧ MapsTo (halfPlaneNormalize F) unitDiskSet unitDiskSet :=
  ⟨cayleyDisk_differentiable.comp (hF.comp inverseCayleyDisk_differentiable inverseCayleyDisk_maps)
    (hm.comp inverseCayleyDisk_maps),cayleyDisk_maps.comp (hm.comp inverseCayleyDisk_maps)⟩

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem halfPlaneNormalize_auto_iff {F : ℂ → ℂ}
    (hm : MapsTo F upperHalfPlaneDomain upperHalfPlaneDomain) :
    IsDiskAutomorphism (halfPlaneNormalize F) ↔ IsUpperHalfPlaneAutomorphism F := by
  let hST : LeftInvOn inverseCayleyDisk cayleyDisk upperHalfPlaneDomain :=
    fun _ hz => inverseCayleyDisk_cayleyDisk hz
  let hTS : LeftInvOn cayleyDisk inverseCayleyDisk unitDiskSet :=
    fun _ hz => cayleyDisk_inverseCayleyDisk hz
  constructor
  · intro h
    have hh : PlaneAuto unitDiskSet (halfPlaneNormalize F) := h
    have h' := plane_auto_conjugate inverseCayleyDisk_differentiable inverseCayleyDisk_maps
      cayleyDisk_differentiable cayleyDisk_maps hTS hST hh
    change PlaneAuto upperHalfPlaneDomain F
    apply plane_auto_congr h'
    intro z hz
    change inverseCayleyDisk (cayleyDisk (F (inverseCayleyDisk (cayleyDisk z)))) = F z
    rw [inverseCayleyDisk_cayleyDisk hz,inverseCayleyDisk_cayleyDisk (hm hz)]
  · intro h
    exact plane_auto_conjugate cayleyDisk_differentiable cayleyDisk_maps
      inverseCayleyDisk_differentiable inverseCayleyDisk_maps hST hTS h

private theorem halfPlaneNormalize_deriv_product {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneDomain)
    (hm : MapsTo F upperHalfPlaneDomain upperHalfPlaneDomain) {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    ‖deriv (halfPlaneNormalize F) (cayleyDisk z)‖ * (2/‖z+I‖^2) =
      (2/‖F z+I‖^2)*‖deriv F z‖ := by
  let G := halfPlaneNormalize F
  have hG := (halfPlaneNormalize_data hF hm).1
  have hdT := cayleyDisk_hasDerivAt hz
  have hdT' := cayleyDisk_hasDerivAt (hm hz)
  have hdF := (hF.differentiableAt (half_open.mem_nhds hz)).hasDerivAt
  have hdG := (hG.differentiableAt (isOpen_ball.mem_nhds (cayleyDisk_maps hz))).hasDerivAt
  have h1 := hdG.comp z hdT
  have h2 := hdT'.comp z hdF
  have he : G ∘ cayleyDisk =ᶠ[𝓝 z] cayleyDisk ∘ F := by
    filter_upwards [half_open.mem_nhds hz] with x hx
    change cayleyDisk (F (inverseCayleyDisk (cayleyDisk x))) = cayleyDisk (F x)
    rw [inverseCayleyDisk_cayleyDisk hx]
  have hc := he.deriv_eq
  rw [h1.deriv,h2.deriv] at hc
  have hn := congrArg norm hc
  rw [norm_mul,norm_mul,← hdT.deriv,← hdT'.deriv,cayleyDisk_deriv_norm hz,cayleyDisk_deriv_norm (hm hz)] at hn
  exact hn

private theorem halfPlaneNormalize_ratio {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneDomain)
    (hm : MapsTo F upperHalfPlaneDomain upperHalfPlaneDomain) {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    ‖deriv (halfPlaneNormalize F) (cayleyDisk z)‖/(1-‖halfPlaneNormalize F (cayleyDisk z)‖^2) =
      (‖deriv F z‖/(F z).im)*(‖z+I‖^2/4) := by
  have h := halfPlaneNormalize_deriv_product hF hm hz
  have he : halfPlaneNormalize F (cayleyDisk z)=cayleyDisk (F z) := by
    simp [halfPlaneNormalize,inverseCayleyDisk_cayleyDisk hz]
  rw [he,cayleyDisk_modulus (hm hz)]
  have hzN : ‖z+I‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (half_den hz))
  have hfN : ‖F z+I‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (half_den (hm hz)))
  have hfI := (half_im (hm hz)).ne'
  have hcross : ‖deriv (halfPlaneNormalize F) (cayleyDisk z)‖ * ‖F z+I‖^2 =
      ‖deriv F z‖ * ‖z+I‖^2 := by
    field_simp [hzN,hfN] at h
    exact (div_eq_div_iff hzN hfN).mp h
  calc
    _ = (‖deriv (halfPlaneNormalize F) (cayleyDisk z)‖ * ‖F z+I‖^2)/(4*(F z).im) := by
      field_simp [hfN,hfI]
    _ = (‖deriv F z‖ * ‖z+I‖^2)/(4*(F z).im) := by rw [hcross]
    _ = _ := by field_simp [hfI]

private theorem halfPlaneNormalize_domain_ratio {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    1/(1-‖cayleyDisk z‖^2) = (1/z.im)*(‖z+I‖^2/4) := by
  rw [cayleyDisk_modulus hz]
  field_simp [(half_im hz).ne',pow_ne_zero 2 (norm_ne_zero_iff.mpr (half_den hz))]

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem halfPlaneSchwarzPick_bound {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneDomain)
    (hm : MapsTo F upperHalfPlaneDomain upperHalfPlaneDomain) {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    ‖deriv F z‖/(F z).im ≤ 1/z.im := by
  obtain ⟨hd,hmap⟩ := halfPlaneNormalize_data hF hm
  have h := (diskSchwarzPick_bounds hd hmap (cayleyDisk_maps hz)).2
  rw [halfPlaneNormalize_ratio hF hm hz,halfPlaneNormalize_domain_ratio hz] at h
  have hp : 0 < ‖z+I‖^2/4 := div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (half_den hz))) (by norm_num)
  exact (mul_le_mul_iff_left₀ hp).mp h

private theorem halfPlaneSchwarzPick_eq_at_iff {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneDomain)
    (hm : MapsTo F upperHalfPlaneDomain upperHalfPlaneDomain) {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    ‖deriv (halfPlaneNormalize F) (cayleyDisk z)‖/(1-‖halfPlaneNormalize F (cayleyDisk z)‖^2) =
      1/(1-‖cayleyDisk z‖^2) ↔ ‖deriv F z‖/(F z).im = 1/z.im := by
  rw [halfPlaneNormalize_ratio hF hm hz,halfPlaneNormalize_domain_ratio hz]
  have hp : 0 < ‖z+I‖^2/4 := div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (half_den hz))) (by norm_num)
  exact ⟨fun h => le_antisymm ((mul_le_mul_iff_left₀ hp).mp h.le) ((mul_le_mul_iff_left₀ hp).mp h.ge),fun h => by rw [h]⟩

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem halfPlaneSchwarzPick_rigidity {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneDomain)
    (hm : MapsTo F upperHalfPlaneDomain upperHalfPlaneDomain) {z : ℂ} (hz : z ∈ upperHalfPlaneDomain) :
    ‖deriv F z‖/(F z).im = 1/z.im ↔ IsUpperHalfPlaneAutomorphism F := by
  obtain ⟨hd,hmap⟩ := halfPlaneNormalize_data hF hm
  rw [← halfPlaneSchwarzPick_eq_at_iff hF hm hz,← halfPlaneNormalize_auto_iff hm]
  constructor
  · intro he
    exact diskSchwarzPick_rigidity hd hmap (cayleyDisk_maps hz) (Or.inr he)
  · intro hauto
    exact (diskSchwarzPick_auto_equalities hauto (cayleyDisk_maps hz)).2

/-- Math Workspace anchor: h-09ae854904056c1b -/
theorem halfPlaneSchwarzPick_equality_some_iff {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneDomain)
    (hm : MapsTo F upperHalfPlaneDomain upperHalfPlaneDomain) :
    (∃ z ∈ upperHalfPlaneDomain, ‖deriv F z‖/(F z).im = 1/z.im) ↔ IsUpperHalfPlaneAutomorphism F := by
  constructor
  · rintro ⟨z,hz,he⟩; exact (halfPlaneSchwarzPick_rigidity hF hm hz).mp he
  · intro h
    have hi : I ∈ upperHalfPlaneDomain := by change 0 < I.im; norm_num
    exact ⟨I,hi,(halfPlaneSchwarzPick_rigidity hF hm hi).mpr h⟩

end
end MathLibrary.ComplexAnalysis
