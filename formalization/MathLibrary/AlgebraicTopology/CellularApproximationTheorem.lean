import MathLibrary.AlgebraicTopology.CWCellRemoval
import MathLibrary.AlgebraicTopology.DyadicHomotopies

namespace MathLibrary.AlgebraicTopology.CellularApproximation

open Set Topology unitInterval
open RelCWComplex (Subcomplex cell map openCell skeleton skeletonLT)
open DiskCellAttachment (Boundary)
open DiskCylinderRetraction (Disk)
open CWHomotopyExtension (stage NewCell characteristic extend_stage_cell_homotopies)

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]

private abbrev CellularOn (A : Subcomplex (univ : Set X)) (f : C(X, Y)) : Prop :=
  ∀ n : ℕ, MapsTo f ((A : Set X) ∩ (skeleton (univ : Set X) (n : ℕ∞) : Set X))
    (skeleton (univ : Set Y) (n : ℕ∞) : Set Y)

private abbrev StageMap (A : Subcomplex (univ : Set X)) (f : C(X, Y)) (n : ℕ) :=
  {g : C(X, Y) // (∀ x ∈ (A : Set X), g x = f x) ∧
    ∀ m : ℕ, m < n → MapsTo g (skeleton (univ : Set X) (m : ℕ∞) : Set X)
      (skeleton (univ : Set Y) (m : ℕ∞) : Set Y)}

private theorem lower_skeleton (n : ℕ) (g : C(X, Y))
    (hg : ∀ m : ℕ, m < n → MapsTo g (skeleton (univ : Set X) (m : ℕ∞) : Set X)
      (skeleton (univ : Set Y) (m : ℕ∞) : Set Y)) :
    MapsTo g (skeletonLT (univ : Set X) (n : ℕ∞) : Set X)
      (skeleton (univ : Set Y) (n : ℕ∞) : Set Y) := by
  intro x hx
  obtain ⟨m, hm, i, hi⟩ := CWComplex.mem_skeletonLT_iff.mp hx
  exact RelCWComplex.skeleton_mono hm.le
    (hg m (ENat.coe_lt_coe.mp hm) (RelCWComplex.openCell_subset_skeleton m i hi))

private theorem homotope_cell (A : Subcomplex (univ : Set X)) (f : C(X, Y)) (n : ℕ)
    (g : StageMap A f n) (i : NewCell A n) :
    ∃ H : C(Disk (Fin n → ℝ) × I, Y),
      (∀ d : Disk (Fin n → ℝ), H (d, 0) = g.val (map n i.val d)) ∧
      (∀ (b : Boundary (Fin n → ℝ)) (t : I),
        H (inclusion Metric.sphere_subset_closedBall b, t) = g.val (map n i.val b)) ∧
      ∀ d : Disk (Fin n → ℝ), H (d, 1) ∈ skeleton (univ : Set Y) (n : ℕ∞) := by
  let dMap := characteristic (univ : Set X) n i.val
  let q : C(Disk (Fin n → ℝ), (univ : Set Y)) :=
    ⟨fun d => ⟨g.val (dMap d : X), mem_univ _⟩,
      (g.val.continuous.comp (continuous_subtype_val.comp dMap.continuous)).subtype_mk _⟩
  let boundary : Set (Disk (Fin n → ℝ)) := Subtype.val ⁻¹' Metric.sphere 0 1
  have hb : ∀ d ∈ boundary, (q d : Y) ∈ skeleton (univ : Set Y) (n : ℕ∞) := by
    intro d hd
    apply lower_skeleton n g.val g.property.2
    exact RelCWComplex.cellFrontier_subset_skeletonLT n i.val ⟨d, hd, rfl⟩
  obtain ⟨q', hq', himage⟩ := CWCellRemoval.compact_source_into_skeleton
    (Metric.closedBall (0 : Fin n → ℝ) 1) (isCompact_closedBall _ _) n
    (by rw [Module.finrank_fin_fun]) q boundary hb
  let K := hq'.some
  refine ⟨⟨fun p => (K (p.2, p.1) : Y),
    continuous_subtype_val.comp (K.continuous.comp (continuous_snd.prodMk continuous_fst))⟩,
    ?_, ?_, ?_⟩
  · intro d
    exact congrArg Subtype.val (K.apply_zero d)
  · intro b t
    exact congrArg Subtype.val (K.eq_fst t b.property)
  · intro d
    change (K (1, d) : Y) ∈ skeleton (univ : Set Y) (n : ℕ∞)
    rw [K.apply_one]
    exact himage d

private theorem advance (A : Subcomplex (univ : Set X)) (f : C(X, Y)) (hA : CellularOn A f)
    (n : ℕ) (g : StageMap A f n) :
    ∃ g' : StageMap A f (n + 1), Nonempty (g.val.HomotopyRel g'.val (stage A n : Set X)) := by
  choose w hw₀ hwb hwend using homotope_cell A f n g
  obtain ⟨H, h₀, hfixed, hcell⟩ := extend_stage_cell_homotopies A n g.val w hw₀ hwb
  let g' : C(X, Y) := ⟨fun x => H (x, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hagree (x : X) (hx : x ∈ (A : Set X)) : g' x = f x :=
    (hfixed x (Or.inl hx) 1).trans (g.property.1 x hx)
  have hprev (m : ℕ) (hm : m < n) : MapsTo g'
      (skeleton (univ : Set X) (m : ℕ∞) : Set X) (skeleton (univ : Set Y) (m : ℕ∞) : Set Y) := by
    intro x hx
    obtain ⟨k, hk, i, hi⟩ := CWComplex.exists_mem_openCell_of_mem_skeleton.mp hx
    have hx' : x ∈ skeletonLT (univ : Set X) (n : ℕ∞) :=
      CWComplex.mem_skeletonLT_iff.mpr ⟨k, hk.trans_lt (ENat.coe_lt_coe.mpr hm), i, hi⟩
    change H (x, 1) ∈ skeleton (univ : Set Y) (m : ℕ∞)
    rw [hfixed x (Or.inr hx') 1]
    exact g.property.2 m hm hx
  have hnew : MapsTo g' (skeleton (univ : Set X) (n : ℕ∞) : Set X)
      (skeleton (univ : Set Y) (n : ℕ∞) : Set Y) := by
    intro x hx
    obtain ⟨k, hk, i, hi⟩ := CWComplex.exists_mem_openCell_of_mem_skeleton.mp hx
    rcases lt_or_eq_of_le (ENat.coe_le_coe.mp hk) with hkn | hkn
    · exact RelCWComplex.skeleton_mono (ENat.coe_le_coe.mpr hkn.le)
        (hprev k hkn (RelCWComplex.openCell_subset_skeleton k i hi))
    · subst k
      by_cases hiA : i ∈ A.I n
      · have hxA : x ∈ (A : Set X) := RelCWComplex.Subcomplex.openCell_subset_of_mem A hiA hi
        change g' x ∈ skeleton (univ : Set Y) (n : ℕ∞)
        rw [hagree x hxA]
        exact hA n ⟨hxA, hx⟩
      · obtain ⟨d, hd, rfl⟩ := hi
        let z : Disk (Fin n → ℝ) := ⟨d, Metric.ball_subset_closedBall hd⟩
        change H (map n i z, 1) ∈ skeleton (univ : Set Y) (n : ℕ∞)
        rw [hcell ⟨i, hiA⟩ z 1]
        exact hwend ⟨i, hiA⟩ z
  have hstage : ∀ m : ℕ, m < n + 1 → MapsTo g'
      (skeleton (univ : Set X) (m : ℕ∞) : Set X) (skeleton (univ : Set Y) (m : ℕ∞) : Set Y) := by
    intro m hm
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hmn | rfl
    · exact hprev m hmn
    · exact hnew
  exact ⟨⟨g', hagree, hstage⟩, ⟨{
    toContinuousMap := ⟨fun p => H (p.2, p.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
    map_zero_left := h₀
    map_one_left := fun _ => rfl
    prop' := fun t x hx => hfixed x hx t }⟩⟩

private def stages (A : Subcomplex (univ : Set X)) (f : C(X, Y)) (hA : CellularOn A f) :
    (n : ℕ) → StageMap A f n
  | 0 => ⟨f, (fun _ _ => rfl), fun m hm => (Nat.not_lt_zero m hm).elim⟩
  | n + 1 => (advance A f hA n (stages A f hA n)).choose

/-- Math Workspace anchor: h-0de09fa1d3038cb0. A map that is cellular on a subcomplex
admits a cellular approximation by a homotopy fixed on that subcomplex. -/
theorem cellular_approximation (A : Subcomplex (univ : Set X)) (f : C(X, Y))
    (hA : ∀ n : ℕ, MapsTo f (skeleton (A : Set X) (n : ℕ∞) : Set X)
      (skeleton (univ : Set Y) (n : ℕ∞) : Set Y)) :
    ∃ g : C(X, Y), Nonempty (f.HomotopyRel g (A : Set X)) ∧ IsCellular g := by
  have hOn : CellularOn A f := fun n => by
    simpa only [CWCellRemoval.subcomplex_skeleton_eq_inter] using hA n
  let fN (n : ℕ) : C(X, Y) := (stages A f hOn n).val
  let HN (n : ℕ) : (fN n).HomotopyRel (fN (n + 1)) (stage A n : Set X) :=
    (advance A f hOn n (stages A f hOn n)).choose_spec.some
  obtain ⟨G, h₀, hfix, hend, _⟩ := DyadicHomotopies.glue_on_skeleta (A : Set X) fN
    (fun n => (HN n).toHomotopy) (fun n _ hx t => (HN n).eq_fst t hx)
  let g : C(X, Y) := ⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let K : f.HomotopyRel g (A : Set X) := {
    toContinuousMap := G
    map_zero_left := h₀
    map_one_left := fun _ => rfl
    prop' := fun t x hx => hfix x hx t }
  refine ⟨g, ⟨K⟩, ?_⟩
  intro n x hx
  have hx' : x ∈ skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) := by
    simpa only [RelCWComplex.skeleton, Nat.cast_add, Nat.cast_one] using hx
  change g x ∈ skeleton (univ : Set Y) (n : ℕ∞)
  rw [show g x = fN (n + 1) x from hend (n + 1) x hx']
  exact (stages A f hOn (n + 1)).property.2 n (Nat.lt_succ_self n) hx

end

end MathLibrary.AlgebraicTopology.CellularApproximation
