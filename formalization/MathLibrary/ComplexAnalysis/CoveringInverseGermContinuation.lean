import MathLibrary.ComplexAnalysis.AnalyticContinuationHomotopy
import MathLibrary.ComplexAnalysis.HolomorphicLocalInverse
import Mathlib.Topology.Homotopy.Lifting

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-a789507065aceb64 -/
def IsCoveringInverseGerm (X Y : Set ℂ) (p : ℂ→ℂ) (x y : ℂ)
    (g : Germ (𝓝 y) ℂ) : Prop :=
  ∃ V : Set ℂ, ∃ q : ℂ→ℂ, IsOpen V ∧ y∈V ∧ V⊆Y ∧
    DifferentiableOn ℂ q V ∧ MapsTo q V X ∧
    (∀ z∈V,p (q z)=z) ∧ q y=x ∧ g=(q : Germ (𝓝 y) ℂ)

private theorem covering_local_inj {X Y : Set ℂ} {p : ℂ→ℂ}
    (hX : IsOpen X) (hp : MapsTo p X Y)
    (hc : IsCoveringMap (fun x : X => (⟨p x,hp x.property⟩ : Y))) (x : X) :
    ∃ U : Set ℂ, IsOpen U ∧ (x:ℂ)∈U ∧ U⊆X ∧ InjOn p U := by
  obtain ⟨U,hU,hx,hi⟩ := hc.isLocalHomeomorph.isLocallyInjective x
  refine ⟨Subtype.val '' U,hX.isOpenMap_subtype_val U hU,⟨x,hx,rfl⟩,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    exact congrArg Subtype.val (hi hz hw (Subtype.ext he))

private theorem covering_map_deriv_ne {X Y : Set ℂ} {p : ℂ→ℂ}
    (hX : IsOpen X) (hconn : IsConnected X) (hp : MapsTo p X Y)
    (hd : DifferentiableOn ℂ p X)
    (hc : IsCoveringMap (fun x : X => (⟨p x,hp x.property⟩ : Y))) (x : X) :
    deriv p x≠0 := by
  obtain ⟨U,hU,hx,hUX,hi⟩ := covering_local_inj hX hp hc x
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hU x hx
  let w : ℂ := x+((r/2:ℝ):ℂ)
  have hw : w∈ball (x:ℂ) r := by
    rw [mem_ball_iff_norm]
    change ‖(x:ℂ)+((r/2:ℝ):ℂ)-(x:ℂ)‖<r
    rw [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    linarith
  have hnon : ¬∃ c : ℂ,EqOn p (fun _=>c) X := by
    rintro ⟨c,he⟩
    have h := hi hx (hB hw) ((he x.property).trans (he (hUX (hB hw))).symm)
    have hz : ((r/2:ℝ):ℂ)=0 := by change (x:ℂ)=x+((r/2:ℝ):ℂ) at h; linear_combination -h
    exact (ofReal_ne_zero.mpr (half_pos hr).ne') hz
  exact (holomorphic_locally_injective_iff_deriv_ne_zero hX hconn x.property hd hnon).mp ⟨U,hU,hx,hUX,hi⟩

/-- Math Workspace anchor: h-a789507065aceb64 -/
theorem covering_holomorphic_inverse_germ_exists {X Y : Set ℂ} {p : ℂ→ℂ}
    (hX : IsOpen X) (hconn : IsConnected X) (hp : MapsTo p X Y)
    (hd : DifferentiableOn ℂ p X)
    (hc : IsCoveringMap (fun x : X => (⟨p x,hp x.property⟩ : Y))) (x : X) :
    ∃ g : Germ (𝓝 (p x)) ℂ, IsCoveringInverseGerm X Y p x (p x) g := by
  obtain ⟨U,V,q,hU,hV,hx,hpx,hUX,hbij,hmap,hinv,hqd,_⟩ :=
    holomorphic_local_inverse_of_deriv_ne_zero hX x.property hd (covering_map_deriv_ne hX hconn hp hd hc x)
  have hVY : V⊆Y := by
    intro z hz
    rw [←hinv.2 hz]
    exact hp (hUX (hmap hz))
  exact ⟨(q : Germ (𝓝 (p x)) ℂ), V,q,hV,hpx,hVY,hqd,(fun z hz=>hUX (hmap hz)),(fun z hz=>hinv.2 hz),hinv.1 hx,rfl⟩

/-- Math Workspace anchor: h-a789507065aceb64 -/
theorem covering_inverse_germ_unique {X Y : Set ℂ} {p : ℂ→ℂ}
    (hX : IsOpen X) (hp : MapsTo p X Y)
    (hc : IsCoveringMap (fun x : X => (⟨p x,hp x.property⟩ : Y)))
    {x y : ℂ} (hx : x∈X) {g h : Germ (𝓝 y) ℂ}
    (hg : IsCoveringInverseGerm X Y p x y g) (hh : IsCoveringInverseGerm X Y p x y h) : g=h := by
  obtain ⟨V,q,hV,hy,hVY,hqd,hqX,hqinv,hqx,rfl⟩ := hg
  obtain ⟨W,u,hW,hyW,hWY,hud,huX,huinv,hux,rfl⟩ := hh
  obtain ⟨U,hU,hxU,hUX,hi⟩ := covering_local_inj hX hp hc ⟨x,hx⟩
  have hq := (hqd.differentiableAt (hV.mem_nhds hy)).continuousAt
  have hu := (hud.differentiableAt (hW.mem_nhds hyW)).continuousAt
  apply Germ.coe_eq.mpr
  filter_upwards [hV.mem_nhds hy,hW.mem_nhds hyW,
    hq.eventually_mem (hU.mem_nhds (hqx.symm ▸ hxU)),
    hu.eventually_mem (hU.mem_nhds (hux.symm ▸ hxU))] with z hz hzW hqz huz
  exact hi hqz huz ((hqinv z hz).trans (huinv z hzW).symm)

private theorem inverse_germ_transport {X Y : Set ℂ} {p : ℂ→ℂ} {x y z : ℂ}
    {g : Germ (𝓝 y) ℂ} (e : y=z) :
    IsCoveringInverseGerm X Y p x y g ↔
    IsCoveringInverseGerm X Y p x z (transportComplexGerm e g) := by subst z; rfl

/-- Math Workspace anchor: h-a789507065aceb64 -/
theorem covering_inverse_germ_continuation {X Y : Set ℂ} {p : ℂ→ℂ}
    (hX : IsOpen X) (hconn : IsConnected X) (hp : MapsTo p X Y)
    (hd : DifferentiableOn ℂ p X)
    (hc : IsCoveringMap (fun x : X => (⟨p x,hp x.property⟩ : Y)))
    {γ : I→ℂ} (hγ : Continuous γ) (hγY : ∀ t, γ t∈Y)
    {x₀ : X} (hx₀ : p x₀=γ 0) {g₀ : Germ (𝓝 (γ 0)) ℂ}
    (hg₀ : IsCoveringInverseGerm X Y p x₀ (γ 0) g₀) :
    ∃ Γ : I→X, ∃ G : ∀ t:I,Germ (𝓝 (γ t)) ℂ,
      Continuous Γ ∧ Γ 0=x₀ ∧ (∀ t,p (Γ t)=γ t) ∧
      IsAnalyticContinuationAlong Y γ g₀ G ∧
      ∀ t, IsCoveringInverseGerm X Y p (Γ t) (γ t) (G t) := by
  let η : C(I,Y) := ⟨fun t=>⟨γ t,hγY t⟩,hγ.subtype_mk _⟩
  obtain ⟨Γ,hΓ,hΓ0⟩ := hc.exists_path_lifts η x₀ (Subtype.ext hx₀.symm)
  have hΓp : ∀ t,p (Γ t)=γ t := fun t=>congrArg Subtype.val (congrFun hΓ t)
  have hex (t:I) : ∃ g : Germ (𝓝 (γ t)) ℂ, IsCoveringInverseGerm X Y p (Γ t) (γ t) g := by
    obtain ⟨g,hg⟩ := covering_holomorphic_inverse_germ_exists hX hconn hp hd hc (Γ t)
    exact ⟨transportComplexGerm (hΓp t) g,(inverse_germ_transport (hΓp t)).mp hg⟩
  choose G hG using hex
  have hstart : G 0=g₀ := covering_inverse_germ_unique hX hp hc x₀.property
    (by simpa only [hΓ0] using hG 0) hg₀
  refine ⟨Γ, G,Γ.continuous,hΓ0,hΓp,⟨hγ,fun t _=>hγY t,hstart,?_⟩,hG⟩
  intro t
  obtain ⟨V,q,hV,htV,hVY,hqd,hqX,hqinv,hqt,hrep⟩ := hG t
  obtain ⟨U,hU,htU,hUX,hi⟩ := covering_local_inj hX hp hc (Γ t)
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hV (γ t) htV
  let B := ball (γ t) r
  have htB : γ t∈B := mem_ball_self hr
  have hq : ContinuousAt q (γ t) := (hqd.differentiableAt (hV.mem_nhds htV)).continuousAt
  have hΓc : Continuous (fun t:I=>(Γ t:ℂ)) := continuous_subtype_val.comp Γ.continuous
  let J : Set I := {s | γ s∈B ∧ q (γ s)∈U ∧ (Γ s:ℂ)∈U}
  have hJ : J∈𝓝 t := (hγ.continuousAt.eventually_mem (isOpen_ball.mem_nhds htB)).and
    (((hq.comp hγ.continuousAt).eventually_mem (hU.mem_nhds (show (q ∘ γ) t∈U by change q (γ t)∈U; rw [hqt]; exact htU))).and
     (hΓc.continuousAt.eventually_mem (hU.mem_nhds htU)))
  obtain ⟨K,hK,hKo,htK⟩ := _root_.mem_nhds_iff.mp hJ
  refine ⟨γ t,r,q,K,hr,hB.trans hVY,hqd.mono hB,hKo,htK,fun s hs=>(hK hs).1,?_⟩
  intro s hs
  have hsJ := hK hs
  have hsV : γ s∈V := hB hsJ.1
  have he : q (γ s)=(Γ s:ℂ) := hi hsJ.2.1 hsJ.2.2 ((hqinv (γ s) hsV).trans (hΓp s).symm)
  exact covering_inverse_germ_unique hX hp hc (Γ s).property (hG s)
    ⟨V,q,hV,hsV,hVY,hqd,hqX,hqinv,he,rfl⟩

/-- Math Workspace anchor: h-a789507065aceb64 -/
theorem covering_inverse_germ_homotopy {X Y : Set ℂ} {p : ℂ→ℂ}
    (hX : IsOpen X) (hconn : IsConnected X) (hp : MapsTo p X Y)
    (hd : DifferentiableOn ℂ p X)
    (hc : IsCoveringMap (fun x : X => (⟨p x,hp x.property⟩ : Y)))
    {a b : ℂ} {H : I×I→ℂ} (hH : Continuous H)
    (hHY : ∀ u,H u∈Y) (ha : ∀ s:I,H (s,0)=a) (hb : ∀ s:I,H (s,1)=b)
    {x₀ : X} (hx₀ : p x₀=a) {g₀ : Germ (𝓝 a) ℂ}
    (hg₀ : IsCoveringInverseGerm X Y p x₀ a g₀) :
    ∃ Γ : I→I→X, ∃ G : ∀ s t:I,Germ (𝓝 (H (s,t))) ℂ,
      (∀ s, Continuous (Γ s) ∧ Γ s 0=x₀ ∧ (∀ t,p (Γ s t)=H (s,t)) ∧
        IsAnalyticContinuationAlong Y (fun t=>H (s,t))
          (transportComplexGerm (ha s).symm g₀) (G s) ∧
        ∀ t, IsCoveringInverseGerm X Y p (Γ s t) (H (s,t)) (G s t)) ∧
      ∀ s t : I, transportComplexGerm (hb s) (G s 1)=transportComplexGerm (hb t) (G t 1) := by
  have hex (s:I) := covering_inverse_germ_continuation hX hconn hp hd hc
    (γ:=fun t=>H (s,t)) (hH.comp (continuous_const.prodMk continuous_id))
    (fun t=>hHY (s,t)) (hx₀.trans (ha s).symm) ((inverse_germ_transport (ha s).symm).mp hg₀)
  choose Γ G hG using hex
  exact ⟨Γ,G,hG,analytic_continuation_fixed_endpoint_homotopy hH ha hb (fun s=>(hG s).2.2.2.1)⟩

end MathLibrary.ComplexAnalysis
