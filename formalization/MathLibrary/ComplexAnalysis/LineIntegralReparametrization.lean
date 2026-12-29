import MathLibrary.ComplexAnalysis.LineIntegralPaths
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Strictly monotone piecewise `C¹` changes of parameter -/

namespace MathLibrary.ComplexAnalysis

open Filter MeasureTheory Set intervalIntegral
open scoped BigOperators

private def subdivisionCuts {γ : ℝ → ℂ} {a b : ℝ} (p : C1CurveSubdivision γ a b) : Set ℝ :=
  p.node '' Iic p.count

private theorem node_mem_interval {γ : ℝ → ℂ} {a b : ℝ} (p : C1CurveSubdivision γ a b)
    {i : ℕ} (hi : i ≤ p.count) : p.node i ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · simpa only [p.start] using p.increasing.monotoneOn (Nat.zero_le p.count) hi (Nat.zero_le i)
  · simpa only [p.finish] using p.increasing.monotoneOn hi (mem_Iic.mpr le_rfl) hi

private theorem subdivisionCuts_subset {γ : ℝ → ℂ} {a b : ℝ} (p : C1CurveSubdivision γ a b) :
    subdivisionCuts p ⊆ Icc a b :=
  fun _ ⟨_, hi, heq⟩ => heq ▸ node_mem_interval p hi

private theorem piece_containing {γ : ℝ → ℂ} {a b x y : ℝ} (p : C1CurveSubdivision γ a b)
    (hx : a ≤ x) (hy : y ≤ b) (hxy : x < y)
    (hcuts : ∀ z ∈ subdivisionCuts p, z ∉ Ioo x y) :
    ∃ k < p.count, Icc x y ⊆ Icc (p.node k) (p.node (k + 1)) := by
  classical
  have hit : ∃ j : ℕ, j ≤ p.count ∧ y ≤ p.node j := ⟨p.count, le_rfl, by simpa only [p.finish] using hy⟩
  have hj := Nat.find_spec hit
  have hjpos : 0 < Nat.find hit := by
    by_contra! hz
    have heq : Nat.find hit = 0 := by omega
    have hya := hj.2
    rw [heq, p.start] at hya
    exact (hx.trans_lt hxy).not_ge hya
  let k := Nat.find hit - 1
  have hk₁ : k + 1 = Nat.find hit := by omega
  have hk : k < p.count := by omega
  have hky : p.node k < y := by
    apply lt_of_not_ge
    intro h
    exact (Nat.find_min hit (show k < Nat.find hit by omega)) ⟨hk.le, h⟩
  have hleft : p.node k ≤ x :=
    le_of_not_gt (fun h => hcuts _ (mem_image_of_mem p.node hk.le) ⟨h, hky⟩)
  rw [← hk₁] at hj
  exact ⟨k, hk, fun _ ht => ⟨hleft.trans ht.1, ht.2.trans hj.2⟩⟩

private theorem sorted_subdivision_cuts {S : Set ℝ} {a b : ℝ}
    (hS : S.Finite) (hsub : S ⊆ Icc a b) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ (n : ℕ) (ts : ℕ → ℝ), ts 0 = a ∧ ts n = b ∧ StrictMonoOn ts (Iic n) ∧ ts '' Iic n = S := by
  classical
  let C := hS.toFinset
  have hcard : 0 < C.card := Finset.card_pos.mpr ⟨a, hS.mem_toFinset.mpr ha⟩
  let n := C.card - 1
  have hsucc : C.card = n + 1 := by omega
  let e := C.orderIsoOfFin hsucc
  let ts (i : ℕ) : ℝ := (e ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩).1
  have heq (i : ℕ) (hi : i ≤ n) : ts i = (e ⟨i, Nat.lt_succ_of_le hi⟩).1 := by
    simp only [ts, min_eq_left hi]
  have hmono : StrictMonoOn ts (Iic n) := by
    intro i hi j hj hij
    rw [heq i hi, heq j hj]
    exact e.strictMono hij
  have him : ts '' Iic n = S := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [heq i hi]
      exact hS.mem_toFinset.mp (e ⟨i, Nat.lt_succ_of_le hi⟩).2
    · intro hx
      let cx : C := ⟨x, hS.mem_toFinset.mpr hx⟩
      let i := e.symm cx
      have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
      refine ⟨i, hi, ?_⟩
      rw [heq i hi]
      exact congrArg Subtype.val (e.apply_symm_apply cx)
  obtain ⟨i, hi, hei⟩ := (show a ∈ ts '' Iic n by rw [him]; exact ha)
  obtain ⟨j, hj, hej⟩ := (show b ∈ ts '' Iic n by rw [him]; exact hb)
  have h₀ : ts 0 ∈ Icc a b := hsub (him ▸ mem_image_of_mem ts (Nat.zero_le n))
  have hn : ts n ∈ Icc a b := hsub (him ▸ mem_image_of_mem ts (mem_Iic.mpr le_rfl))
  have hm₁ := hmono.monotoneOn (Nat.zero_le n) hi (Nat.zero_le i)
  have hm₂ := hmono.monotoneOn hj (mem_Iic.mpr le_rfl) hj
  exact ⟨n, ts, le_antisymm (hei ▸ hm₁) h₀.1, le_antisymm hn.2 (hej ▸ hm₂), hmono, him⟩

private theorem no_cut_between_adjacent_nodes {n : ℕ} {ts : ℕ → ℝ} (hmono : StrictMonoOn ts (Iic n))
    {k : ℕ} (hk : k < n) : ∀ x ∈ ts '' Iic n, x ∉ Ioo (ts k) (ts (k + 1)) := by
  rintro x ⟨i, hi, rfl⟩ hx
  have h₁ := (hmono.lt_iff_lt hk.le hi).mp hx.1
  have h₂ := (hmono.lt_iff_lt hi (Nat.succ_le_of_lt hk)).mp hx.2
  omega

private theorem image_Icc_of_oriented {φ : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hc : ContinuousOn φ (Icc u v)) (ho : MonotoneOn φ (Icc u v) ∨ AntitoneOn φ (Icc u v)) :
    φ '' Icc u v = uIcc (φ u) (φ v) := by
  have hu := left_mem_Icc.mpr huv
  have hv := right_mem_Icc.mpr huv
  refine Subset.antisymm ?_ (hc.surjOn_uIcc hu hv)
  rintro _ ⟨t, ht, rfl⟩
  rcases ho with h | h
  · exact mem_uIcc_of_le (h hu ht ht.1) (h ht hv ht.2)
  · exact mem_uIcc_of_ge (h ht hv ht.2) (h hu ht ht.1)

private theorem exists_reparam_subdivision {γ : ℝ → ℂ} {φ : ℝ → ℝ} {a b c d : ℝ}
    (p : C1CurveSubdivision γ a b) (q : C1CurveSubdivision (fun t => (φ t : ℂ)) c d)
    (hmap : MapsTo φ (Icc c d) (Icc a b))
    (hdir : StrictMonoOn φ (Icc c d) ∨ StrictAntiOn φ (Icc c d)) :
    ∃ w : C1CurveSubdivision (γ ∘ φ) c d, ∀ k < w.count,
      ContDiffOn ℝ 1 φ (Icc (w.node k) (w.node (k + 1))) ∧
      ∃ j < p.count, uIcc (φ (w.node k)) (φ (w.node (k + 1))) ⊆ Icc (p.node j) (p.node (j + 1)) := by
  let S := subdivisionCuts q ∪ (Icc c d ∩ φ ⁻¹' subdivisionCuts p)
  have hpre : (Icc c d ∩ φ ⁻¹' subdivisionCuts p).Finite := by
    refine Finite.of_finite_image (((finite_Iic p.count).image p.node).subset ?_)
      ((hdir.elim StrictMonoOn.injOn StrictAntiOn.injOn).mono inter_subset_left)
    rintro _ ⟨t, ht, rfl⟩
    exact ht.2
  have hS : S.Finite := ((finite_Iic q.count).image q.node).union hpre
  have hScd : S ⊆ Icc c d := union_subset (subdivisionCuts_subset q) inter_subset_left
  have hc : c ∈ S := Or.inl ⟨0, Nat.zero_le _, q.start⟩
  have hd : d ∈ S := Or.inl ⟨q.count, mem_Iic.mpr le_rfl, q.finish⟩
  obtain ⟨n, ts, hstart, hfinish, hmono, him⟩ := sorted_subdivision_cuts hS hScd hc hd
  have hφc : ContinuousOn φ (Icc c d) := Complex.reCLM.continuous.comp_continuousOn q.continuous
  have hw (k : ℕ) (hk : k < n) :
      ContDiffOn ℝ 1 φ (Icc (ts k) (ts (k + 1))) ∧
      ∃ j < p.count, uIcc (φ (ts k)) (φ (ts (k + 1))) ⊆ Icc (p.node j) (p.node (j + 1)) := by
    have hleft : ts k ∈ Icc c d := hScd (him ▸ mem_image_of_mem ts hk.le)
    have hright : ts (k + 1) ∈ Icc c d := hScd (him ▸ mem_image_of_mem ts (Nat.succ_le_of_lt hk))
    have hlt := hmono hk.le (Nat.succ_le_of_lt hk) (Nat.lt_succ_self k)
    have hgap : ∀ x ∈ S, x ∉ Ioo (ts k) (ts (k + 1)) := him ▸ no_cut_between_adjacent_nodes hmono hk
    obtain ⟨j, hj, hjsub⟩ := piece_containing q hleft.1 hright.2 hlt fun x hx => hgap x (Or.inl hx)
    have hsmooth : ContDiffOn ℝ 1 φ (Icc (ts k) (ts (k + 1))) :=
      Complex.reCLM.contDiff.comp_contDiffOn ((q.smooth j hj).mono hjsub)
    have hne : φ (ts k) ≠ φ (ts (k + 1)) :=
      fun heq => hlt.ne (hdir.elim StrictMonoOn.injOn StrictAntiOn.injOn hleft hright heq)
    refine ⟨hsmooth, piece_containing p (le_min (hmap hleft).1 (hmap hright).1)
        (max_le (hmap hleft).2 (hmap hright).2) (min_lt_max.mpr hne) ?_⟩
    intro x hx hxinner
    have hsub : Icc (ts k) (ts (k + 1)) ⊆ Icc c d := Icc_subset_Icc hleft.1 hright.2
    have himage := image_Icc_of_oriented hlt.le (hφc.mono hsub)
      (hdir.imp (fun h => h.monotoneOn.mono hsub) (fun h => h.antitoneOn.mono hsub))
    obtain ⟨t, ht, htφ⟩ := (show x ∈ φ '' Icc (ts k) (ts (k + 1)) by
      rw [himage]
      exact Ioo_subset_Icc_self hxinner)
    have hto : t ∈ Ioo (ts k) (ts (k + 1)) := by
      refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
      · intro h
        have he : φ (ts k) = x := by rw [h, htφ]
        rw [he] at hxinner
        rcases le_total x (φ (ts (k + 1))) with h' | h'
        · exact (lt_irrefl x) (by simpa only [min_eq_left h'] using hxinner.1)
        · exact (lt_irrefl x) (by simpa only [max_eq_left h'] using hxinner.2)
      · intro h
        have he : φ (ts (k + 1)) = x := by rw [← h, htφ]
        rw [he] at hxinner
        rcases le_total x (φ (ts k)) with h' | h'
        · exact (lt_irrefl x) (by simpa only [min_eq_right h'] using hxinner.1)
        · exact (lt_irrefl x) (by simpa only [max_eq_right h'] using hxinner.2)
    apply hgap t (Or.inr ⟨hsub ht, ?_⟩) hto
    change φ t ∈ subdivisionCuts p
    rwa [htφ]
  refine ⟨{
    count := n
    node := ts
    start := hstart
    finish := hfinish
    increasing := hmono
    continuous := p.continuous.comp hφc hmap
    smooth := ?_
  }, hw⟩
  intro k hk
  obtain ⟨hφ, j, hj, hsub⟩ := hw k hk
  have hlt := hmono hk.le (Nat.succ_le_of_lt hk) (Nat.lt_succ_self k)
  have hleft : ts k ∈ Icc c d := hScd (him ▸ mem_image_of_mem ts hk.le)
  have hright : ts (k + 1) ∈ Icc c d := hScd (him ▸ mem_image_of_mem ts (Nat.succ_le_of_lt hk))
  have hglob := Icc_subset_Icc hleft.1 hright.2
  have himage := image_Icc_of_oriented hlt.le hφ.continuousOn
    (hdir.imp (fun h => h.monotoneOn.mono hglob) (fun h => h.antitoneOn.mono hglob))
  refine (p.smooth j hj).comp hφ ?_
  exact fun t ht => hsub (himage ▸ mem_image_of_mem φ ht)

private theorem velocity_eq_on_subinterval_ae {γ : ℝ → ℂ} {u v l r : ℝ}
    (hsub : uIcc u v ⊆ Icc l r) :
    deriv γ =ᵐ[volume.restrict (uIoc u v)] derivWithin γ (Icc l r) := by
  have hlo := (hsub (show min u v ∈ uIcc u v from ⟨le_rfl, min_le_max⟩)).1
  have hhi := (hsub (show max u v ∈ uIcc u v from ⟨min_le_max, le_rfl⟩)).2
  change deriv γ =ᵐ[volume.restrict (Ioc (min u v) (max u v))] derivWithin γ (Icc l r)
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds (hlo.trans_lt ht.1) (ht.2.trans_le hhi))).symm

private theorem intervalIntegral_velocity_subst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → ℂ} {φ : ℝ → ℝ} {u v l r : ℝ} (G : ℝ → ℂ → E)
    (huv : u < v) (hφ : ContDiffOn ℝ 1 φ (Icc u v))
    (hsub : uIcc (φ u) (φ v) ⊆ Icc l r)
    (hmap : MapsTo φ (Icc u v) (Icc l r))
    (hG : ContinuousOn (fun s => G s (derivWithin γ (Icc l r) s)) (Icc l r)) :
    (∫ t in u..v, derivWithin φ (Icc u v) t • G (φ t) (derivWithin γ (Icc l r) (φ t))) =
      ∫ s in φ u..φ v, G s (deriv γ s) := by
  have hder : ∀ x ∈ Ioo (min u v) (max u v), HasDerivWithinAt φ (derivWithin φ (Icc u v) x) (Ioi x) x := by
    intro x hx
    rw [min_eq_left huv.le, max_eq_right huv.le] at hx
    have hx' := (hφ.differentiableOn_one x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    exact (hx'.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  have hφc : ContinuousOn φ (uIcc u v) := by simpa only [uIcc_of_le huv.le] using hφ.continuousOn
  have hφ' : ContinuousOn (derivWithin φ (Icc u v)) (uIcc u v) := by
    simpa only [uIcc_of_le huv.le] using hφ.continuousOn_derivWithin (uniqueDiffOn_Icc huv) le_rfl
  calc
    _ = ∫ s in φ u..φ v, G s (derivWithin γ (Icc l r) s) :=
      integral_deriv_smul_comp'' hφc hder hφ' (hG.mono (by
        rw [uIcc_of_le huv.le]
        exact hmap.image_subset))
    _ = _ := integral_congr_ae_restrict
      ((velocity_eq_on_subinterval_ae hsub).mono fun s hs => (congrArg (G s) hs).symm)

private theorem piecewise_reparam_endpoints {φ : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hφ : BijOn φ (Icc c d) (Icc a b)) :
    (StrictMonoOn φ (Icc c d) → φ c = a ∧ φ d = b) ∧
    (StrictAntiOn φ (Icc c d) → φ c = b ∧ φ d = a) := by
  have hc := left_mem_Icc.mpr hcd.le
  have hd := right_mem_Icc.mpr hcd.le
  obtain ⟨x, hx, hxa⟩ := hφ.2.2 (left_mem_Icc.mpr hab.le)
  obtain ⟨y, hy, hyb⟩ := hφ.2.2 (right_mem_Icc.mpr hab.le)
  constructor
  · intro hincr
    have hlo := hincr.monotoneOn hc hx hx.1
    have hhi := hincr.monotoneOn hy hd hy.2
    exact ⟨le_antisymm (hxa ▸ hlo) (hφ.1 hc).1, le_antisymm (hφ.1 hd).2 (hyb ▸ hhi)⟩
  · intro hdecr
    have hhi := hdecr.antitoneOn hc hy hy.1
    have hlo := hdecr.antitoneOn hx hd hx.2
    exact ⟨le_antisymm (hφ.1 hc).2 (hyb ▸ hhi), le_antisymm (hxa ▸ hlo) (hφ.1 hd).1⟩

private theorem norm_real_smul_complex (r : ℝ) (z : ℂ) : ‖r • z‖ = |r| * ‖z‖ := by
  change ‖(r : ℂ) * z‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Math Workspace anchor: h-3398c4aa5ac34a9a
Oriented change of parameter for a strictly monotone piecewise `C¹` bijection. -/
theorem complexLineIntegral_reparam {γ : ℝ → ℂ} {φ : ℝ → ℝ} {a b c d : ℝ}
    (hγ : IsPiecewiseC1CurveOn γ a b) (hφ : IsPiecewiseC1CurveOn (fun t => (φ t : ℂ)) c d)
    (hbij : BijOn φ (Icc c d) (Icc a b)) (hdir : StrictMonoOn φ (Icc c d) ∨ StrictAntiOn φ (Icc c d))
    {f : ℂ → ℂ} (hf : ContinuousOn f (complexCurveTrace γ a b)) :
    IsPiecewiseC1CurveOn (γ ∘ φ) c d ∧ complexCurveLength (γ ∘ φ) c d = complexCurveLength γ a b ∧
      (StrictMonoOn φ (Icc c d) → complexLineIntegral f (γ ∘ φ) c d = complexLineIntegral f γ a b) ∧
      (StrictAntiOn φ (Icc c d) → complexLineIntegral f (γ ∘ φ) c d = -complexLineIntegral f γ a b) := by
  obtain ⟨hab, ⟨p⟩⟩ := hγ
  obtain ⟨hcd, ⟨q⟩⟩ := hφ
  obtain ⟨w, hw⟩ := exists_reparam_subdivision p q hbij.1 hdir
  have htr : complexCurveTrace (γ ∘ φ) c d ⊆ complexCurveTrace γ a b := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem γ (hbij.1 ht)
  have hfc : ContinuousOn (f ∘ γ) (Icc a b) := hf.comp p.continuous (mapsTo_image _ _)
  have hpieces (k : ℕ) (hk : k < w.count) :
      (∫ t in w.node k..w.node (k + 1),
        f ((γ ∘ φ) t) * derivWithin (γ ∘ φ) (Icc (w.node k) (w.node (k + 1))) t) =
        (∫ s in φ (w.node k)..φ (w.node (k + 1)), f (γ s) * deriv γ s) ∧
      ((StrictMonoOn φ (Icc c d) →
        (∫ t in w.node k..w.node (k + 1), ‖derivWithin (γ ∘ φ) (Icc (w.node k) (w.node (k + 1))) t‖) =
          ∫ s in φ (w.node k)..φ (w.node (k + 1)), ‖deriv γ s‖) ∧
       (StrictAntiOn φ (Icc c d) →
        (∫ t in w.node k..w.node (k + 1), ‖derivWithin (γ ∘ φ) (Icc (w.node k) (w.node (k + 1))) t‖) =
          -(∫ s in φ (w.node k)..φ (w.node (k + 1)), ‖deriv γ s‖))) := by
    obtain ⟨hφk, j, hj, hsub⟩ := hw k hk
    let u := w.node k
    let v := w.node (k + 1)
    let l := p.node j
    let r := p.node (j + 1)
    have huv : u < v := w.increasing hk.le (Nat.succ_le_of_lt hk) (Nat.lt_succ_self k)
    have hlr : l < r := p.increasing hj.le (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j)
    have hglob : Icc u v ⊆ Icc c d :=
      Icc_subset_Icc (node_mem_interval w hk.le).1 (node_mem_interval w (Nat.succ_le_of_lt hk)).2
    have hloc : MapsTo φ (Icc u v) (Icc l r) := by
      have him := image_Icc_of_oriented huv.le hφk.continuousOn
        (hdir.imp (fun h => h.monotoneOn.mono hglob) (fun h => h.antitoneOn.mono hglob))
      exact fun t ht => hsub (him ▸ mem_image_of_mem φ ht)
    have hmem {t : ℝ} (ht : t ∈ uIcc (w.node k) (w.node (k + 1))) : t ∈ Icc u v := by
      change t ∈ uIcc u v at ht
      rwa [uIcc_of_le huv.le] at ht
    have hD (t : ℝ) (ht : t ∈ Icc u v) :
        derivWithin (γ ∘ φ) (Icc u v) t = derivWithin φ (Icc u v) t • derivWithin γ (Icc l r) (φ t) :=
      (((p.smooth j hj).differentiableOn_one _ (hloc ht)).hasDerivWithinAt.scomp t
        (hφk.differentiableOn_one t ht).hasDerivWithinAt hloc).derivWithin (uniqueDiffOn_Icc huv t ht)
    have hvel := (p.smooth j hj).continuousOn_derivWithin (uniqueDiffOn_Icc hlr) le_rfl
    have hfc' := hfc.mono <|
      Icc_subset_Icc (node_mem_interval p hj.le).1 (node_mem_interval p (Nat.succ_le_of_lt hj)).2
    have hsubline := intervalIntegral_velocity_subst (fun s z => f (γ s) * z) huv hφk hsub hloc (hfc'.mul hvel)
    have hsublen := intervalIntegral_velocity_subst (fun _ z => ‖z‖) huv hφk hsub hloc hvel.norm
    refine ⟨?_, ?_, ?_⟩
    · refine Eq.trans (integral_congr fun t ht => ?_) hsubline
      change f (γ (φ t)) * derivWithin (γ ∘ φ) (Icc u v) t =
        derivWithin φ (Icc u v) t • (f (γ (φ t)) * derivWithin γ (Icc l r) (φ t))
      rw [hD t (hmem ht)]
      change f (γ (φ t)) * (↑(derivWithin φ (Icc u v) t) * derivWithin γ (Icc l r) (φ t)) =
        ↑(derivWithin φ (Icc u v) t) * (f (γ (φ t)) * derivWithin γ (Icc l r) (φ t))
      exact mul_left_comm _ _ _
    · intro hinc
      refine Eq.trans (integral_congr fun t ht => ?_) hsublen
      change ‖derivWithin (γ ∘ φ) (Icc u v) t‖ =
        derivWithin φ (Icc u v) t • ‖derivWithin γ (Icc l r) (φ t)‖
      have hsign := (hinc.monotoneOn.mono hglob).derivWithin_nonneg (x := t)
      rw [hD t (hmem ht), norm_real_smul_complex, abs_of_nonneg hsign,
        smul_eq_mul]
    · intro hdec
      rw [← hsublen, ← intervalIntegral.integral_neg]
      apply integral_congr
      intro t ht
      change ‖derivWithin (γ ∘ φ) (Icc u v) t‖ =
        -(derivWithin φ (Icc u v) t • ‖derivWithin γ (Icc l r) (φ t)‖)
      have hsign := (hdec.antitoneOn.mono hglob).derivWithin_nonpos (x := t)
      rw [hD t (hmem ht), norm_real_smul_complex, abs_of_nonpos hsign,
        smul_eq_mul, neg_mul]
  have hout (k : ℕ) (hk : k < w.count) :
      uIcc (φ (w.node k)) (φ (w.node (k + 1))) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]
    have hm₁ := hbij.1 (node_mem_interval w hk.le)
    have hm₂ := hbij.1 (node_mem_interval w (Nat.succ_le_of_lt hk))
    exact Icc_subset_Icc (le_min hm₁.1 hm₂.1) (max_le hm₁.2 hm₂.2)
  have hsum_line := sum_integral_adjacent_intervals (a := φ ∘ w.node)
    (fun k hk => (complexLineIntegral_subdivision p hf).1.mono_set (hout k hk))
  have hsum_len := sum_integral_adjacent_intervals (a := φ ∘ w.node)
    (fun k hk => (complexCurveLength_subdivision p).1.mono_set (hout k hk))
  simp only [Function.comp_apply, w.start, w.finish] at hsum_line hsum_len
  have hline : complexLineIntegral f (γ ∘ φ) c d = ∫ s in φ c..φ d, f (γ s) * deriv γ s := by
    rw [(complexLineIntegral_subdivision w (hf.mono htr)).2, ← hsum_line]
    exact Finset.sum_congr rfl fun k hk => (hpieces k (Finset.mem_range.mp hk)).1
  obtain ⟨he_inc, he_dec⟩ := piecewise_reparam_endpoints hab hcd hbij
  refine ⟨⟨hcd, ⟨w⟩⟩, ?_, ?_, ?_⟩
  · rw [(complexCurveLength_subdivision w).2]
    rcases hdir with hi | hd
    · obtain ⟨hc, hd⟩ := he_inc hi
      rw [complexCurveLength, ← hc, ← hd, ← hsum_len]
      exact Finset.sum_congr rfl fun k hk => (hpieces k (Finset.mem_range.mp hk)).2.1 hi
    · obtain ⟨hc, he⟩ := he_dec hd
      calc
        _ = ∑ k ∈ Finset.range w.count, -(∫ s in φ (w.node k)..φ (w.node (k + 1)), ‖deriv γ s‖) :=
          Finset.sum_congr rfl fun k hk => (hpieces k (Finset.mem_range.mp hk)).2.2 hd
        _ = -(∫ t in φ c..φ d, ‖deriv γ t‖) := by rw [Finset.sum_neg_distrib, hsum_len]
        _ = complexCurveLength γ a b := by
          rw [hc, he, complexCurveLength, intervalIntegral.integral_symm a b, neg_neg]
  · intro hi
    obtain ⟨hc, hd⟩ := he_inc hi
    rw [hline, hc, hd, complexLineIntegral]
  · intro hd
    obtain ⟨hc, he⟩ := he_dec hd
    rw [hline, hc, he, complexLineIntegral, integral_symm]

/-- Math Workspace anchor: h-3398c4aa5ac34a9a -/
theorem complexLineIntegral_reverse_parameter {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPiecewiseC1CurveOn γ a b) {f : ℂ → ℂ} (hf : ContinuousOn f (complexCurveTrace γ a b)) :
    complexLineIntegral f (fun t => γ (a + b - t)) a b = -complexLineIntegral f γ a b := by
  let φ (t : ℝ) := a + b - t
  have hanti : StrictAntiOn φ (Icc a b) := fun _ _ _ _ h => sub_lt_sub_left h _
  have hmap : MapsTo φ (Icc a b) (Icc a b) := by
    intro t ht
    exact ⟨by dsimp [φ]; linarith [ht.2], by dsimp [φ]; linarith [ht.1]⟩
  have hbij : BijOn φ (Icc a b) (Icc a b) := by
    refine ⟨hmap, hanti.injOn, ?_⟩
    intro t ht
    exact ⟨φ t, hmap ht, by dsimp [φ]; ring⟩
  have hφR : ContDiff ℝ 1 φ := by dsimp [φ]; fun_prop
  have hφ : ContDiff ℝ 1 (fun t => (φ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hφR
  exact (complexLineIntegral_reparam hγ (isPiecewiseC1CurveOn_of_contDiffOn hγ.1 hφ.contDiffOn)
    hbij (Or.inr hanti) hf).2.2.2 hanti

/-- Concatenate after the parameters have been translated to share the joint time `b`. -/
noncomputable def complexCurveJoin (γ δ : ℝ → ℂ) (b : ℝ) : ℝ → ℂ := (Iic b).piecewise γ δ

private theorem eq_interval_integrands_ae {γ δ : ℝ → ℂ} {a b : ℝ} {E : Type*} (G : ℂ → ℂ → E)
    (hab : a ≤ b) (h : EqOn γ δ (Icc a b)) :
    (fun t => G (γ t) (deriv γ t)) =ᵐ[volume.restrict (uIoc a b)] fun t => G (δ t) (deriv δ t) := by
  rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hnear : γ =ᶠ[nhds t] δ := (show ∀ᶠ s in nhds t, s ∈ Icc a b from Icc_mem_nhds ht.1 ht.2).mono h
  simp only [h (Ioo_subset_Icc_self ht), hnear.deriv_eq]

/-- Math Workspace anchor: h-3398c4aa5ac34a9a -/
theorem complexCurveJoin_add {γ δ : ℝ → ℂ} {a b c : ℝ}
    (hγ : IsPiecewiseC1CurveOn γ a b) (hδ : IsPiecewiseC1CurveOn δ b c) (hjoin : γ b = δ b)
    {f : ℂ → ℂ} (hfγ : ContinuousOn f (complexCurveTrace γ a b))
    (hfδ : ContinuousOn f (complexCurveTrace δ b c)) :
    IsPiecewiseC1CurveOn (complexCurveJoin γ δ b) a c ∧
      complexCurveLength (complexCurveJoin γ δ b) a c = complexCurveLength γ a b + complexCurveLength δ b c ∧
      complexLineIntegral f (complexCurveJoin γ δ b) a c = complexLineIntegral f γ a b + complexLineIntegral f δ b c := by
  obtain ⟨hab, ⟨p⟩⟩ := hγ
  obtain ⟨hbc, ⟨q⟩⟩ := hδ
  let τ := complexCurveJoin γ δ b
  have hleft : EqOn τ γ (Icc a b) := fun t ht => piecewise_eq_of_mem (s := Iic b) _ _ ht.2
  have hright : EqOn τ δ (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hlt
    · subst t
      rw [hleft (right_mem_Icc.mpr hab.le), hjoin]
    · exact piecewise_eq_of_notMem (s := Iic b) _ _ (not_le.mpr hlt)
  have hcont := (p.continuous.congr hleft).union_of_isClosed (q.continuous.congr hright) isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc hab.le hbc.le] at hcont
  let S := subdivisionCuts p ∪ subdivisionCuts q
  have hS : S.Finite := ((finite_Iic p.count).image p.node).union ((finite_Iic q.count).image q.node)
  have hsub : S ⊆ Icc a c := union_subset
    ((subdivisionCuts_subset p).trans (Icc_subset_Icc_right hbc.le))
    ((subdivisionCuts_subset q).trans (Icc_subset_Icc_left hab.le))
  have ha : a ∈ S := Or.inl ⟨0, Nat.zero_le _, p.start⟩
  have hb : b ∈ S := Or.inl ⟨p.count, mem_Iic.mpr le_rfl, p.finish⟩
  have hc : c ∈ S := Or.inr ⟨q.count, mem_Iic.mpr le_rfl, q.finish⟩
  obtain ⟨n, ts, hstart, hfinish, hmono, him⟩ := sorted_subdivision_cuts hS hsub ha hc
  have hsmooth (k : ℕ) (hk : k < n) : ContDiffOn ℝ 1 τ (Icc (ts k) (ts (k + 1))) := by
    have hu : ts k ∈ Icc a c := hsub (him ▸ mem_image_of_mem ts hk.le)
    have hv : ts (k + 1) ∈ Icc a c := hsub (him ▸ mem_image_of_mem ts (Nat.succ_le_of_lt hk))
    have huv := hmono hk.le (Nat.succ_le_of_lt hk) (Nat.lt_succ_self k)
    have hgap : ∀ t ∈ S, t ∉ Ioo (ts k) (ts (k + 1)) := him ▸ no_cut_between_adjacent_nodes hmono hk
    by_cases hside : ts (k + 1) ≤ b
    · obtain ⟨j, hj, hjsub⟩ := piece_containing p hu.1 hside huv fun t ht => hgap t (Or.inl ht)
      exact ((p.smooth j hj).mono hjsub).congr (hleft.mono (Icc_subset_Icc hu.1 hside))
    · have hside' : b ≤ ts k := le_of_not_gt fun h => hgap b hb ⟨h, lt_of_not_ge hside⟩
      obtain ⟨j, hj, hjsub⟩ := piece_containing q hside' hv.2 huv fun t ht => hgap t (Or.inr ht)
      exact ((q.smooth j hj).mono hjsub).congr (hright.mono (Icc_subset_Icc hside' hv.2))
  have hadd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℂ → ℂ → E)
      (h₁ : IntervalIntegrable (fun t => G (γ t) (deriv γ t)) volume a b)
      (h₂ : IntervalIntegrable (fun t => G (δ t) (deriv δ t)) volume b c) :
      (∫ t in a..c, G (τ t) (deriv τ t)) =
        (∫ t in a..b, G (γ t) (deriv γ t)) + (∫ t in b..c, G (δ t) (deriv δ t)) := by
    have h₁' := eq_interval_integrands_ae G hab.le hleft
    have h₂' := eq_interval_integrands_ae G hbc.le hright
    rw [← integral_add_adjacent_intervals (h₁.congr_ae h₁'.symm) (h₂.congr_ae h₂'.symm),
      integral_congr_ae_restrict h₁', integral_congr_ae_restrict h₂']
  exact ⟨⟨hab.trans hbc, ⟨⟨n, ts, hstart, hfinish, hmono, hcont, hsmooth⟩⟩⟩,
    hadd (fun _ v => ‖v‖) (complexCurveLength_subdivision p).1 (complexCurveLength_subdivision q).1,
    hadd (fun z v => f z * v) (complexLineIntegral_subdivision p hfγ).1 (complexLineIntegral_subdivision q hfδ).1⟩

end MathLibrary.ComplexAnalysis
