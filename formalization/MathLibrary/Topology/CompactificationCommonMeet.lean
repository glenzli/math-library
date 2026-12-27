import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.ContinuousMap.Basic
import MathLibrary.Topology.CompactificationDiagonalJoin
import MathLibrary.Topology.LocallyCompactDenseOpen

/-!
# The common extendible readings infimum of compactifications
-/

open Set Filter Topology TopologicalSpace Function
open MathLibrary.Topology.CompactificationDiagonalJoin
open MathLibrary.Topology.LocallyCompactDenseOpen

namespace MathLibrary.Topology.CompactificationCommonMeet

/-- A unit-interval reading that admits a continuous extension over j. -/
def Extendible {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    (j : X → K) (f : C(X, unitInterval)) : Prop :=
  ∃ g : C(K, unitInterval), ∀ x, g (j x) = f x

variable {X I : Type*} {K : I → Type*}
    [TopologicalSpace X] [∀ i, TopologicalSpace (K i)]

/-- The actual common family of extendible readings, not a selected subfamily. -/
abbrev CommonReads (j : ∀ i, X → K i) :=
  {f : C(X, unitInterval) // ∀ i, Extendible (j i) f}

/-- The actual evaluation map of all common readings. -/
def meetEval (j : ∀ i, X → K i) (x : X) : CommonReads j → unitInterval :=
  fun f => f.val x

/-- The closure of the actual common evaluation image. -/
abbrev MeetSpace (j : ∀ i, X → K i) := ↥(closure (range (meetEval j)))

/-- The canonical evaluation map to the closure. -/
def meetUnit (j : ∀ i, X → K i) (x : X) : MeetSpace j :=
  ⟨meetEval j x, subset_closure (mem_range_self x)⟩

private theorem collapse_onePoint {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {e : A → B} (he : IsOpenEmbedding e) :
    Comparison (fun x : A => (x : OnePoint A)) e := by
  classical
  let p (z : B) : OnePoint A :=
    if h : z ∈ range e then (h.choose : OnePoint A) else OnePoint.infty
  have hp (x : A) : p (e x) = (x : OnePoint A) := by
    dsimp [p]
    rw [dif_pos (mem_range_self x)]
    exact congrArg (fun a : A => (a : OnePoint A))
      (he.injective (mem_range_self (f := e) x).choose_spec)
  have hpre (s : Set (OnePoint A)) (hs : OnePoint.infty ∉ s) :
      p ⁻¹' s = e '' ((fun x : A => (x : OnePoint A)) ⁻¹' s) := by
    ext z
    constructor
    · intro hz
      by_cases h : z ∈ range e
      · obtain ⟨x, rfl⟩ := h
        exact ⟨x, by simpa only [mem_preimage, hp] using hz, rfl⟩
      · exfalso
        apply hs
        change p z ∈ s at hz
        simpa only [p, dif_neg h] using hz
    · rintro ⟨x, hx, rfl⟩
      change p (e x) ∈ s
      rwa [hp]
  refine ⟨p, continuous_def.mpr ?_, hp⟩
  intro s hs
  by_cases h : OnePoint.infty ∈ s
  · rw [← isClosed_compl_iff, ← preimage_compl, hpre sᶜ (not_not_intro h)]
    have hc := (OnePoint.isOpen_iff_of_mem' h).mp hs
    exact (hc.1.image he.continuous).isClosed
  · rw [hpre s h]
    exact he.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem h).mp hs)

private theorem common_separates_open [LocallyCompactSpace X] [T2Space X]
    [∀ i, T2Space (K i)] {j : ∀ i, X → K i}
    (hj : ∀ i, IsDenseEmbedding (j i)) (x : X) (U : Set X)
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ f : CommonReads j, f.val x = 0 ∧ EqOn f.val 1 Uᶜ := by
  let c : X → OnePoint X := fun y => ↑y
  have hc : IsOpen (c '' U) := OnePoint.isOpenMap_coe U hU
  obtain ⟨b, hb, hzero, hone⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen (c x) (c '' U) hc ⟨x,hx,rfl⟩
  let f : C(X, unitInterval) := ⟨b ∘ c, hb.comp OnePoint.continuous_coe⟩
  have hf (i : I) : Extendible (j i) f := by
    obtain ⟨p, hp, he⟩ := collapse_onePoint (locallyCompact_dense_isOpenEmbedding (hj i))
    exact ⟨⟨b ∘ p, hb.comp hp⟩, fun y => congrArg b (he y)⟩
  refine ⟨⟨f,hf⟩,hzero,?_⟩
  intro y hy
  apply hone
  rintro ⟨z,hz,he⟩
  exact hy ((OnePoint.coe_injective he) ▸ hz)

private theorem denseRange_meetUnit (j : ∀ i, X → K i) : DenseRange (meetUnit j) := by
  let h : range (meetEval j) ⊆ closure (range (meetEval j)) := subset_closure
  have hd : DenseRange (Set.inclusion h) := (denseRange_inclusion_iff h).mpr subset_rfl
  exact hd.comp Set.rangeFactorization_surjective.denseRange (continuous_inclusion h)

/-- Math Workspace anchor: h-3282539e03fde0d7
The closure of the common extendible readings is a compact Hausdorff
compactification, including the original topology rather than merely
an injective continuous image. -/
theorem meet_compactification [LocallyCompactSpace X] [T2Space X]
    [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)]
    {j : ∀ i, X → K i} (hj : ∀ i, IsDenseEmbedding (j i)) :
    CompactSpace (MeetSpace j) ∧ T2Space (MeetSpace j) ∧ IsDenseEmbedding (meetUnit j) := by
  refine ⟨isCompact_iff_compactSpace.mp isClosed_closure.isCompact, inferInstance, ?_⟩
  have hc : Continuous (meetUnit j) :=
    (continuous_pi fun f : CommonReads j => f.val.continuous).subtype_mk _
  have hi : Injective (meetUnit j) := by
    intro x y he
    by_contra hxy
    obtain ⟨f, hzero, hone⟩ :=
      common_separates_open hj x {y}ᶜ isClosed_singleton.isOpen_compl hxy
    have h1 : f.val y = 1 := hone (by simp)
    have h := congrArg (fun z : MeetSpace j => z.val f) he
    change f.val x = f.val y at h
    rw [hzero,h1] at h
    exact zero_ne_one h
  refine IsDenseEmbedding.mk' _ hc (denseRange_meetUnit j) hi ?_
  intro x s hs
  obtain ⟨U,hUs,hU,hx⟩ := mem_nhds_iff.mp hs
  obtain ⟨f,hzero,hone⟩ := common_separates_open hj x U hU hx
  let V : Set (MeetSpace j) := {z | (z.val f : ℝ) < 1/2}
  have hV : IsOpen V := isOpen_lt
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_subtype_val))
    continuous_const
  have hxV : meetUnit j x ∈ V := by
    change (f.val x : ℝ) < 1/2
    rw [hzero]
    norm_num
  refine ⟨V,hV.mem_nhds hxV,?_⟩
  intro y hy
  apply hUs
  by_contra hn
  change (f.val y : ℝ) < 1/2 at hy
  rw [hone hn] at hy
  norm_num at hy

/-- Math Workspace anchor: h-3282539e03fde0d7
Every member of the family maps continuously to the actual common
evaluation closure, preserving the original points. -/
theorem meet_lower_bound {j : ∀ i, X → K i} (hj : ∀ i, IsDenseEmbedding (j i)) (i : I) :
    Comparison (meetUnit j) (j i) := by
  classical
  let cs (f : CommonReads j) : C(K i, unitInterval) := (f.property i).choose
  have hcs (f : CommonReads j) (x : X) : cs f (j i x) = f.val x :=
    (f.property i).choose_spec x
  obtain ⟨q,hq,_⟩ := diagonalJoin_lift (hj i).dense
    (j := fun f : CommonReads j => (f.val : X → unitInterval))
    (fun f => cs f) (fun f => (cs f).continuous) hcs
  exact ⟨q,hq.1,hq.2.1⟩

/-- Math Workspace anchor: h-3282539e03fde0d7
The extendible readings of the actual meet are exactly the common
extendible readings of all the compactifications. -/
theorem meet_extendible_iff {j : ∀ i, X → K i} (hj : ∀ i, IsDenseEmbedding (j i))
    (f : C(X, unitInterval)) : Extendible (meetUnit j) f ↔ ∀ i, Extendible (j i) f := by
  constructor
  · rintro ⟨g,hg⟩ i
    obtain ⟨p,hp,he⟩ := meet_lower_bound hj i
    exact ⟨g.comp ⟨p,hp⟩, fun x => by change g (p (j i x)) = f x; rw [he,hg]⟩
  · intro hf
    let c : CommonReads j := ⟨f,hf⟩
    exact ⟨⟨fun z => z.val c, (continuous_apply c).comp continuous_subtype_val⟩, fun _ => rfl⟩

private theorem unit_eval_closed {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    IsClosedEmbedding (fun y : Y => fun g : C(Y, unitInterval) => g y) := by
  apply Continuous.isClosedEmbedding (continuous_pi fun g : C(Y, unitInterval) => g.continuous)
  intro a b hab
  by_contra h
  obtain ⟨g,hc,h0,h1⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen a {b}ᶜ isClosed_singleton.isOpen_compl h
  let G : C(Y,unitInterval) := ⟨g,hc⟩
  have he := congrFun hab G
  change g a = g b at he
  rw [h0,h1 (by simp)] at he
  exact zero_ne_one he

/-- Math Workspace anchor: h-3282539e03fde0d7
The actual common evaluation closure is the greatest lower bound:
every common lower compactification is dominated by it. -/
theorem meet_isGlb {j : ∀ i, X → K i}
    (hj : ∀ i, IsDenseEmbedding (j i)) :
    (∀ i, Comparison (meetUnit j) (j i)) ∧
      ∀ {L : Type*} [TopologicalSpace L] [CompactSpace L] [T2Space L] {k : X → L},
        IsDenseEmbedding k → (∀ i, Comparison k (j i)) → Comparison k (meetUnit j) := by
  refine ⟨meet_lower_bound hj,?_⟩
  intro L _ _ _ k hk h
  classical
  let e (y : L) (g : C(L,unitInterval)) : unitInterval := g y
  have he : IsClosedEmbedding e := unit_eval_closed
  let F (g : C(L,unitInterval)) : CommonReads j :=
    ⟨g.comp ⟨k,hk.continuous⟩, by
      intro i
      obtain ⟨p,hp,hi⟩ := h i
      exact ⟨g.comp ⟨p,hp⟩,fun x => by change g (p (j i x)) = g (k x); rw [hi]⟩⟩
  let P (z : MeetSpace j) (g : C(L,unitInterval)) : unitInterval := z.val (F g)
  have hP : Continuous P := continuous_pi fun g => (continuous_apply (F g)).comp continuous_subtype_val
  have hPk (x : X) : P (meetUnit j x) = e (k x) := rfl
  have hsub : range (meetUnit j) ⊆ P ⁻¹' range e := by
    rintro _ ⟨x,rfl⟩
    exact ⟨k x,(hPk x).symm⟩
  have hmem (z : MeetSpace j) : P z ∈ range e := by
    have ht := closure_minimal hsub (he.isClosed_range.preimage hP)
    rw [(denseRange_meetUnit j).closure_range] at ht
    exact ht (mem_univ z)
  let Q (z : MeetSpace j) : range e := ⟨P z,hmem z⟩
  let H := he.isEmbedding.toHomeomorph
  refine ⟨H.symm ∘ Q, H.symm.continuous.comp (hP.subtype_mk hmem), ?_⟩
  intro x
  change H.symm (Q (meetUnit j x)) = k x
  have hh : Q (meetUnit j x) = H (k x) := Subtype.ext (hPk x)
  rw [hh,H.symm_apply_apply]

end MathLibrary.Topology.CompactificationCommonMeet
