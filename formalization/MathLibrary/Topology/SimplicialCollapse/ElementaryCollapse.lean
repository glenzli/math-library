import MathLibrary.Topology.SimplicialCollapse.Barycentric
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Homotopy.Basic

/-!
# Elementary simplicial collapse

The ambient barycentric realization of a finite abstract complex is the finite union of its
face simplices. A free pair removes a facet and a nonempty codimension-one face lying in
that facet alone. The barycentric trajectory glues to the identity on the retained complex.
-/

namespace MathLibrary.Topology.SimplicialCollapse

open Finset Set
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V]

/-- The realization in a common ambient barycentric coordinate space. The empty face has no
realization, so the complex is represented by its nonempty faces. -/
def realization (K : PreAbstractSimplicialComplex V) : Set (V → ℝ) :=
  ⋃ s ∈ K.faces, face_simplex s

private theorem face_simplex_subset_realization {K : PreAbstractSimplicialComplex V}
    {s : Finset V} (hs : s ∈ K.faces) : face_simplex s ⊆ realization K :=
  fun _ hx => Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩

theorem is_closed_realization (K : PreAbstractSimplicialComplex V) : IsClosed (realization K) :=
  K.faces.toFinite.isClosed_biUnion (fun s _ => is_closed_face_simplex s)

/-- The support of the positive coordinates of a barycentric point. -/
def positive_support (x : V → ℝ) : Finset V :=
  Finset.univ.filter (fun w => 0 < x w)

private theorem mem_positive_support {x : V → ℝ} {w : V} :
    w ∈ positive_support x ↔ 0 < x w := by
  simp [positive_support]

private theorem positive_support_nonempty {x : V → ℝ} (hx : x ∈ stdSimplex ℝ V) :
    (positive_support x).Nonempty := by
  by_contra h
  have hzero : ∀ w, x w = 0 := fun w =>
    le_antisymm (le_of_not_gt fun hpos => h ⟨w, mem_positive_support.mpr hpos⟩) (hx.1 w)
  have hsum := hx.2
  simp [hzero] at hsum

private theorem positive_support_subset {s : Finset V} {x : V → ℝ}
    (hx : x ∈ face_simplex s) : positive_support x ⊆ s := by
  intro w hw
  by_contra h
  exact (mem_positive_support.mp hw).ne' (hx.2 w h)

/-- The union of closed face simplices is exactly the set defined by the positive-support
criterion for geometric realization. -/
theorem mem_realization_iff {K : PreAbstractSimplicialComplex V} {x : V → ℝ} :
    x ∈ realization K ↔ x ∈ stdSimplex ℝ V ∧ positive_support x ∈ K.faces := by
  constructor
  · intro hx
    obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨hx.1, (K.isRelLowerSet_faces hs).2 (positive_support_subset hx)
      (positive_support_nonempty hx.1)⟩
  · rintro ⟨hx, hK⟩
    exact face_simplex_subset_realization hK ⟨hx, fun w hw =>
      le_antisymm (le_of_not_gt fun h => hw (mem_positive_support.mpr h)) (hx.1 w)⟩

theorem realization_mono {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L) :
    realization K ⊆ realization L :=
  fun _ hx => mem_realization_iff.mpr ⟨(mem_realization_iff.mp hx).1,
    hKL (mem_realization_iff.mp hx).2⟩

variable {K : PreAbstractSimplicialComplex V} {σ τ : Finset V}

/-- A nonempty codimension-one face contained in exactly one facet. -/
structure FreePair (K : PreAbstractSimplicialComplex V) (σ τ : Finset V) : Prop where
  nonempty : τ.Nonempty
  proper : τ ⊂ σ
  codim_one : σ.card = τ.card + 1
  maximal : Maximal (· ∈ K.faces) σ
  unique_facet : ∀ {s}, Maximal (· ∈ K.faces) s → τ ⊆ s → s = σ

theorem FreePair.cofaces (h : FreePair K σ τ) {s : Finset V}
    (hs : s ∈ K.faces) (hτs : τ ⊆ s) : s = τ ∨ s = σ := by
  obtain ⟨m, hsm, hm⟩ := K.faces.toFinite.exists_le_maximal hs
  have hsσ : s ⊆ σ := h.unique_facet hm (hτs.trans hsm) ▸ hsm
  by_cases he : s = τ
  · exact Or.inl he
  · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hτs, Ne.symm he⟩)
    exact Or.inr (Finset.eq_of_subset_of_card_le hsσ (h.codim_one ▸ hlt))

/-- The remaining faces form a subcomplex after removal of the free pair. -/
def delete_pair (h : FreePair K σ τ) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ K.faces ∧ s ≠ τ ∧ s ≠ σ}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨(K.isRelLowerSet_faces hs.1).1, ?_⟩
    intro t hts ht
    refine ⟨(K.isRelLowerSet_faces hs.1).2 hts ht, ?_, ?_⟩
    · rintro rfl
      exact (h.cofaces hs.1 hts).elim hs.2.1 hs.2.2
    · rintro rfl
      exact (h.cofaces hs.1 ((Finset.ssubset_iff_subset_ne.mp h.proper).1.trans hts)).elim
        hs.2.1 hs.2.2

theorem delete_pair_le (h : FreePair K σ τ) : delete_pair h ≤ K := fun _ hs => hs.1

theorem realization_eq_union (h : FreePair K σ τ) :
    realization K = face_simplex σ ∪ realization (delete_pair h) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp hx
    by_cases hσ : s = σ
    · exact Or.inl (hσ ▸ hx)
    by_cases hτ : s = τ
    · exact Or.inl (face_simplex_mono (Finset.ssubset_iff_subset_ne.mp h.proper).1 (hτ ▸ hx))
    exact Or.inr (face_simplex_subset_realization (K := delete_pair h) ⟨hs, hτ, hσ⟩ hx)
  · rintro (hx | hx)
    · exact face_simplex_subset_realization h.maximal.prop hx
    · exact realization_mono (delete_pair_le h) hx

theorem mem_delete_pair_realization_iff (h : FreePair K σ τ) {x : V → ℝ}
    (hx : x ∈ face_simplex σ) :
    x ∈ realization (delete_pair h) ↔ face_min h.nonempty x = 0 := by
  rw [face_min_eq_zero_iff h.nonempty hx.1.1]
  constructor
  · intro hxL
    obtain ⟨_, hs⟩ := mem_realization_iff.mp hxL
    have hno : ¬ τ ⊆ positive_support x := fun hsub =>
      (h.cofaces hs.1 hsub).elim hs.2.1 hs.2.2
    by_contra! hnone
    apply hno
    intro w hw
    exact mem_positive_support.mpr (lt_of_le_of_ne (hx.1.1 w) (hnone w hw).symm)
  · rintro ⟨w, hwτ, hwzero⟩
    have hno : ¬ τ ⊆ positive_support x := fun hsub =>
      (mem_positive_support.mp (hsub hwτ)).ne' hwzero
    have hxK := face_simplex_subset_realization h.maximal.prop hx
    refine mem_realization_iff.mpr ⟨hx.1, (mem_realization_iff.mp hxK).2, ?_, ?_⟩
    · intro he
      exact hno (he ▸ Finset.Subset.refl τ)
    · intro he
      exact hno (he ▸ (Finset.ssubset_iff_subset_ne.mp h.proper).1)

variable [DecidableEq V]

omit [Fintype V] in
theorem FreePair.exists_unique_apex (h : FreePair K σ τ) :
    ∃! v : V, v ∉ τ ∧ insert v τ = σ := by
  have hsub := (Finset.ssubset_iff_subset_ne.mp h.proper).1
  obtain ⟨v, hvσ, hvτ⟩ := (Finset.ssubset_iff_of_subset hsub).mp h.proper
  have hins : insert v τ = σ := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hvσ, hsub⟩)
    rw [Finset.card_insert_of_notMem hvτ, h.codim_one]
  refine ⟨v, ⟨hvτ, hins⟩, ?_⟩
  intro w hw
  have hwσ : w ∈ σ := hw.2 ▸ Finset.mem_insert_self w τ
  have hwi : w ∈ insert v τ := hins ▸ hwσ
  exact (Finset.mem_insert.mp hwi).resolve_right hw.1

/-- Elementary simplicial collapse by the barycentric trajectory. The continuous retraction
and the homotopy relative to the retained realization are both constructed from the free pair.

Math Workspace anchor: h-269bbfad6a971ec5 有限单纯复形的初等塌缩。 -/
theorem elementary_collapse (h : FreePair K σ τ) :
    ∃ r : C(realization K, realization (delete_pair h)),
      (∀ y : realization (delete_pair h),
        r (ContinuousMap.inclusion (realization_mono (delete_pair_le h)) y) = y) ∧
      ∃ H : ContinuousMap.HomotopyRel (ContinuousMap.id _)
        ((ContinuousMap.inclusion (realization_mono (delete_pair_le h))).comp r)
        {x : realization K | x.val ∈ realization (delete_pair h)},
        ∃ v : V, v ∉ τ ∧ insert v τ = σ ∧
          ∀ (t : unitInterval) (x : realization K), x.val ∈ face_simplex σ →
            (H (t, x)).val = trajectory h.nonempty v (t : ℝ) x.val := by
  classical
  obtain ⟨v, ⟨hv, hvσ⟩, _⟩ := h.exists_unique_apex
  let A : Set (unitInterval × (V → ℝ)) := Prod.snd ⁻¹' face_simplex σ
  let B : Set (unitInterval × (V → ℝ)) := Prod.snd ⁻¹' realization (delete_pair h)
  let f := A.piecewise (fun p => trajectory h.nonempty v (p.1 : ℝ) p.2) Prod.snd
  have hA : ∀ p ∈ A, f p = trajectory h.nonempty v (p.1 : ℝ) p.2 :=
    fun _ hp => Set.piecewise_eq_of_mem _ _ _ hp
  have hB : ∀ p ∈ B, f p = p.2 := by
    intro p hp
    by_cases ha : p ∈ A
    · rw [hA p ha]
      exact trajectory_of_face_min_eq_zero h.nonempty v (p.1 : ℝ)
        ((mem_delete_pair_realization_iff h ha).mp hp)
    · exact Set.piecewise_eq_of_notMem _ _ _ ha
  have hf : ContinuousOn f (A ∪ B) :=
    ((continuous_trajectory h.nonempty v).continuousOn.congr hA).union_of_isClosed
      (continuous_snd.continuousOn.congr hB)
      ((is_closed_face_simplex σ).preimage continuous_snd)
      ((is_closed_realization (delete_pair h)).preimage continuous_snd)
  let i : unitInterval × realization K → unitInterval × (V → ℝ) :=
    fun p => (p.1, p.2.val)
  have hi : ∀ p, i p ∈ A ∪ B := by
    intro p
    exact (congrArg (fun S : Set (V → ℝ) => p.2.val ∈ S) (realization_eq_union h)).mp p.2.property
  have hfi : Continuous (fun p => f (i p)) :=
    hf.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) hi
  have hstay : ∀ p, f (i p) ∈ realization K := by
    intro p
    rcases hi p with ha | hb
    · rw [hA _ ha]
      apply face_simplex_subset_realization h.maximal.prop
      have hx : (i p).2 ∈ face_simplex (insert v τ) := by
        rw [hvσ]
        exact ha
      have hface := trajectory_mem_face_simplex h.nonempty hv hx p.1
      exact (congrArg (fun s => trajectory h.nonempty v (p.1 : ℝ) p.2.val ∈ face_simplex s)
        hvσ).mp hface
    · rw [hB _ hb]
      exact p.2.property
  have hlast : ∀ x : realization K, f (1, x.val) ∈ realization (delete_pair h) := by
    intro x
    rcases hi (1, x) with ha | hb
    · rw [hA _ ha]
      have hx : x.val ∈ face_simplex (insert v τ) := hvσ ▸ ha
      have hface := trajectory_mem_face_simplex h.nonempty hv hx (1 : unitInterval)
      have hzero := trajectory_one_has_zero h.nonempty hv x.val
      apply (mem_delete_pair_realization_iff h (hvσ ▸ hface)).mpr
      exact (face_min_eq_zero_iff h.nonempty hface.1.1).mpr hzero
    · simpa only [hB (1, x.val) hb] using hb
  let r : C(realization K, realization (delete_pair h)) :=
    ⟨fun x => ⟨f (1, x.val), hlast x⟩,
      (hfi.comp (continuous_const.prodMk continuous_id)).subtype_mk hlast⟩
  let H : ContinuousMap.HomotopyRel (ContinuousMap.id _)
      ((ContinuousMap.inclusion (realization_mono (delete_pair_le h))).comp r)
      {x : realization K | x.val ∈ realization (delete_pair h)} :=
    { toFun := fun p => ⟨f (i p), hstay p⟩
      continuous_toFun := hfi.subtype_mk hstay
      map_zero_left := by
        intro x
        apply Subtype.ext
        rcases hi (0, x) with ha | hb
        · exact (hA _ ha).trans (trajectory_zero h.nonempty v x.val)
        · exact hB _ hb
      map_one_left := fun _ => rfl
      prop' := by
        intro t x hx
        exact Subtype.ext (hB (t, x.val) hx) }
  exact ⟨r, fun y => Subtype.ext (hB (1, y.val) y.property),
    H, v, hv, hvσ, fun t x hx => hA (t, x.val) hx⟩

end

end MathLibrary.Topology.SimplicialCollapse
