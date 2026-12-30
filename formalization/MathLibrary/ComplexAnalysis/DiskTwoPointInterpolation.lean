import MathLibrary.ComplexAnalysis.DiskMobiusSchwarzPick

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Function

noncomputable section

private theorem interp_norm {z : ℂ} (hz : z ∈ unitDiskSet) : ‖z‖ < 1 :=
  mem_ball_zero_iff.mp hz

private theorem interp_neg {z : ℂ} (hz : z ∈ unitDiskSet) : -z ∈ unitDiskSet :=
  mem_ball_zero_iff.mpr (by simpa only [norm_neg] using interp_norm hz)

private theorem interp_zero : (0:ℂ) ∈ unitDiskSet := mem_ball_self zero_lt_one

private theorem interp_half {z : ℂ} (hz : z ∈ unitDiskSet) : z/2 ∈ unitDiskSet := by
  apply mem_ball_zero_iff.mpr
  have h := interp_norm hz
  rw [norm_div]
  norm_num
  linarith

/-- Math Workspace anchor: h-a914d36b363e4415 -/
def DiskInterpolation (a z b w : ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f unitDiskSet ∧ MapsTo f unitDiskSet unitDiskSet ∧ f a=b ∧ f z=w

private theorem interp_mobius_ne {a z : ℂ} (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet)
    (hne : a ≠ z) : diskMobius a z ≠ 0 := by
  intro he
  have hh := diskMobius_inverse ha hz
  rw [he,diskMobius_zero,neg_neg] at hh
  exact hne hh

private def interpLift (a b : ℂ) (H : ℂ → ℂ) : ℂ → ℂ :=
  diskMobius (-b) ∘ H ∘ diskMobius a

private def interpLower (a b : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  diskMobius b ∘ f ∘ diskMobius (-a)

private theorem interp_lift {a z b w : ℂ} (ha : a ∈ unitDiskSet)
    (hb : b ∈ unitDiskSet) (hw : w ∈ unitDiskSet)
    {H : ℂ → ℂ} (h : DiskInterpolation 0 (diskMobius a z) 0 (diskMobius b w) H) :
    DiskInterpolation a z b w (interpLift a b H) := by
  rcases h with ⟨hd,hm,h0,hu⟩
  refine ⟨(diskMobius_differentiable (interp_neg hb)).comp
    (hd.comp (diskMobius_differentiable ha) (diskMobius_maps ha))
    (hm.comp (diskMobius_maps ha)),(diskMobius_maps (interp_neg hb)).comp
    (hm.comp (diskMobius_maps ha)),?_,?_⟩
  · simp [interpLift,diskMobius_center,h0,diskMobius_zero]
  · simp [interpLift,hu,diskMobius_inverse hb hw]

private theorem interp_lower {a z b w : ℂ} (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet)
    (hb : b ∈ unitDiskSet) {f : ℂ → ℂ} (h : DiskInterpolation a z b w f) :
    DiskInterpolation 0 (diskMobius a z) 0 (diskMobius b w) (interpLower a b f) := by
  rcases h with ⟨hd,hm,h0,hu⟩
  refine ⟨(diskMobius_differentiable hb).comp
    (hd.comp (diskMobius_differentiable (interp_neg ha)) (diskMobius_maps (interp_neg ha)))
    (hm.comp (diskMobius_maps (interp_neg ha))),(diskMobius_maps hb).comp
    (hm.comp (diskMobius_maps (interp_neg ha))),?_,?_⟩
  · simp [interpLower,diskMobius_zero,h0,diskMobius_center]
  · simp [interpLower,diskMobius_inverse ha hz,hu]

private theorem interp_lower_lift {a b x : ℂ} (ha : a ∈ unitDiskSet) (hb : b ∈ unitDiskSet)
    (hx : x ∈ unitDiskSet) {H : ℂ → ℂ} (hm : MapsTo H unitDiskSet unitDiskSet) :
    interpLower a b (interpLift a b H) x = H x := by
  change diskMobius b (diskMobius (-b) (H (diskMobius a (diskMobius (-a) x)))) = H x
  rw [show diskMobius a (diskMobius (-a) x) = x by
    simpa only [neg_neg] using diskMobius_inverse (interp_neg ha) hx]
  simpa only [neg_neg] using diskMobius_inverse (interp_neg hb) (hm hx)

private theorem interp_lift_lower {a b x : ℂ} (ha : a ∈ unitDiskSet) (hb : b ∈ unitDiskSet)
    (hx : x ∈ unitDiskSet) {f : ℂ → ℂ} (hm : MapsTo f unitDiskSet unitDiskSet) :
    interpLift a b (interpLower a b f) x = f x := by
  simp [interpLift,interpLower,diskMobius_inverse ha hx,diskMobius_inverse hb (hm hx)]

private theorem interp_linear {u v : ℂ} (hu : u ≠ 0) (hle : ‖v‖ ≤ ‖u‖) :
    DiskInterpolation 0 u 0 v (fun x => (v/u)*x) := by
  have hc : ‖v/u‖ ≤ 1 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hu),one_mul]; exact hle
  refine ⟨(differentiable_id.const_mul (v/u)).differentiableOn,?_,by simp,?_⟩
  · intro x hx
    apply mem_ball_zero_iff.mpr
    rw [norm_mul]
    have hh := mul_le_mul_of_nonneg_right hc (norm_nonneg x)
    linarith [interp_norm hx]
  · field_simp

/-- Math Workspace anchor: h-a914d36b363e4415 -/
theorem diskInterpolation_exists_iff {a z b w : ℂ}
    (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet) (hne : a ≠ z)
    (hb : b ∈ unitDiskSet) (hw : w ∈ unitDiskSet) :
    (∃ f, DiskInterpolation a z b w f) ↔ ‖diskMobius b w‖ ≤ ‖diskMobius a z‖ := by
  constructor
  · rintro ⟨f,hfd,hfm,hfa,hfz⟩
    simpa only [hfa,hfz] using (diskSchwarzPick_bounds hfd hfm ha).1 z hz
  · intro hle
    exact ⟨_,interp_lift ha hb hw (interp_linear (interp_mobius_ne ha hz hne) hle)⟩

private theorem interp_rotation_unique {u v : ℂ} (hu : u ∈ unitDiskSet) (hne : u ≠ 0)
    (he : ‖v‖ = ‖u‖) {H : ℂ → ℂ} (h : DiskInterpolation 0 u 0 v H) :
    EqOn H (fun x => (v/u)*x) unitDiskSet := by
  rcases h with ⟨hd,hm,h0,hv⟩
  obtain ⟨l,_,hl⟩ := schwarz_unit_rigidity hd hm h0
    (Or.inl ⟨u,hu,hne,by rwa [hv]⟩)
  have hlu := hl hu
  change H u = l*u at hlu
  rw [hv] at hlu
  have hcoef : l = v/u := (eq_div_iff hne).mpr hlu.symm
  simpa only [hcoef] using hl

private theorem interp_perturbed {u v : ℂ} (hu : u ∈ unitDiskSet) (hne : u ≠ 0)
    (hlt : ‖v‖ < ‖u‖) :
    ∃ H : ℂ → ℂ, DiskInterpolation 0 u 0 v H ∧ H (u/2) ≠ (v/u)*(u/2) := by
  let c := v/u
  have hc : ‖c‖ < 1 := by
    dsimp [c]; rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr hne),one_mul]; exact hlt
  let e : ℝ := (1-‖c‖)/4
  have hep : 0 < e := by dsimp [e]; linarith
  have hen : (e:ℂ) ≠ 0 := by exact_mod_cast hep.ne'
  have hsmall : ‖c‖+2*e < 1 := by dsimp [e]; linarith
  let H : ℂ → ℂ := fun x => x*(c+(e:ℂ)*(x-u))
  refine ⟨H,⟨(show Differentiable ℂ H by dsimp [H]; fun_prop).differentiableOn,?_,by simp [H],?_⟩,?_⟩
  · intro x hx
    have hx' := interp_norm hx
    have hu' := interp_norm hu
    have hdiff : ‖x-u‖ < 2 := (norm_sub_le x u).trans_lt (by linarith)
    have hbr : ‖c+(e:ℂ)*(x-u)‖ < 1 := by
      calc
        _ ≤ ‖c‖+‖(e:ℂ)*(x-u)‖ := norm_add_le _ _
        _ = ‖c‖+e*‖x-u‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hep]
        _ < ‖c‖+2*e := by nlinarith
        _ < 1 := hsmall
    apply mem_ball_zero_iff.mpr
    change ‖x*(c+(e:ℂ)*(x-u))‖ < 1
    rw [norm_mul]
    have hh := mul_le_mul_of_nonneg_left hbr.le (norm_nonneg x)
    linarith
  · change u*(c+(e:ℂ)*(u-u))=v
    simp only [sub_self,mul_zero,add_zero,c]
    field_simp
  · change (u/2)*(c+(e:ℂ)*(u/2-u)) ≠ c*(u/2)
    intro he
    have he' : (u/2)*(e:ℂ)*(u/2-u)=0 := by linear_combination he
    have hu2 : u/2 ≠ 0 := div_ne_zero hne (by norm_num)
    have hud : u/2-u ≠ 0 := by
      intro hh
      apply hne
      linear_combination -2*hh
    exact (mul_ne_zero (mul_ne_zero hu2 hen) hud) he'

/-- Math Workspace anchor: h-a914d36b363e4415 -/
theorem diskInterpolation_unique_iff {a z b w : ℂ}
    (ha : a ∈ unitDiskSet) (hz : z ∈ unitDiskSet) (hne : a ≠ z)
    (hb : b ∈ unitDiskSet) (hw : w ∈ unitDiskSet) :
    (∃ f, DiskInterpolation a z b w f ∧
      ∀ g, DiskInterpolation a z b w g → EqOn f g unitDiskSet) ↔
        ‖diskMobius b w‖ = ‖diskMobius a z‖ := by
  let u := diskMobius a z
  let v := diskMobius b w
  have hu : u ∈ unitDiskSet := diskMobius_maps ha hz
  have hun : u ≠ 0 := interp_mobius_ne ha hz hne
  constructor
  · rintro ⟨f,hf,hunique⟩
    have hle := (diskInterpolation_exists_iff ha hz hne hb hw).mp ⟨f,hf⟩
    change ‖v‖ ≤ ‖u‖ at hle
    change ‖v‖ = ‖u‖
    by_contra hne'
    have hlt := lt_of_le_of_ne hle hne'
    have hlin := interp_linear hun hle
    obtain ⟨H,hH,hneq⟩ := interp_perturbed hu hun hlt
    have hF := interp_lift ha hb hw hlin
    have hG := interp_lift ha hb hw hH
    have heq : EqOn (interpLift a b (fun x => (v/u)*x)) (interpLift a b H) unitDiskSet :=
      (hunique _ hF).symm.trans (hunique _ hG)
    have hx := interp_half hu
    have hh := congrArg (diskMobius b) (heq (diskMobius_maps (interp_neg ha) hx))
    change interpLower a b (interpLift a b (fun x => (v/u)*x)) (u/2) =
      interpLower a b (interpLift a b H) (u/2) at hh
    rw [interp_lower_lift ha hb hx hlin.2.1,interp_lower_lift ha hb hx hH.2.1] at hh
    exact hneq hh.symm
  · intro he
    change ‖v‖ = ‖u‖ at he
    have hlin := interp_linear hun he.le
    refine ⟨_,interp_lift ha hb hw hlin,?_⟩
    intro g hg x hx
    have hnorm := interp_lower ha hz hb hg
    have hrot := interp_rotation_unique hu hun he hnorm
    change interpLift a b (fun x => (v/u)*x) x = g x
    rw [← interp_lift_lower ha hb hx hg.2.1]
    change diskMobius (-b) ((v/u)*diskMobius a x) =
      diskMobius (-b) (interpLower a b g (diskMobius a x))
    exact congrArg (diskMobius (-b)) (hrot (diskMobius_maps ha hx)).symm

end
end MathLibrary.ComplexAnalysis
