import MathLibrary.Probability.BranchingProcesses.CriticalPrefixBias

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- The actual finite set of vertices whose offspring counts are needed
to determine the observed ordered prefix through depth l. -/
def prefix_ancestors (l : ℕ) (x : Label → ℕ) : Finset Label :=
  (Finset.range l).biUnion (fun j => generation_labels j x)

theorem mem_prefix_ancestors (l : ℕ) (x : Label → ℕ) (v : Label) :
    v∈prefix_ancestors l x ↔ v.length<l ∧ label_present v x := by
  simp only [prefix_ancestors,Finset.mem_biUnion,Finset.mem_range,mem_generation_labels]
  exact ⟨fun ⟨j,hj,he,hv⟩ => ⟨he ▸ hj,hv⟩,fun ⟨hl,hv⟩ => ⟨v.length,hl,rfl,hv⟩⟩

/-- Presence of a descendant is exactly presence of its ancestor and
presence inside the actual descendant-label subtree. -/
theorem label_present_append (u v : Label) (x : Label → ℕ) :
    label_present (u++v) x ↔
      label_present u x ∧ label_present v (fun w => x (u++w)) := by
  induction u generalizing x with
  | nil => simp [label_present]
  | cons i u ih =>
    simp only [List.cons_append,label_present,ih,child_family]
    exact and_assoc.symm

theorem label_present_take {w : Label} {x : Label → ℕ} (hw : label_present w x) (n : ℕ) :
    label_present (w.take n) x := by
  have h := (label_present_append (w.take n) (w.drop n) x).mp
    (show label_present (w.take n++w.drop n) x from by rwa [List.take_append_drop])
  exact h.1

/-- The observed prefix is equivalent to presence of all labels of
length at most l. -/
theorem observed_prefix_eq_iff (l : ℕ) (x y : Label → ℕ) :
    observed_prefix l x = observed_prefix l y ↔
      ∀ v : Label, v.length≤l → (label_present v x ↔ label_present v y) := by
  constructor
  · intro h v hv
    let j : Fin (l+1) := ⟨v.length,by omega⟩
    let w : LevelLabel j.val := ⟨v,rfl⟩
    have h' : typed_frontier j.val x = typed_frontier j.val y := congrFun h j
    have he : w∈typed_frontier j.val x ↔ w∈typed_frontier j.val y := by rw [h']
    simpa [typed_frontier,Finset.mem_subtype,mem_generation_labels,w,j] using he
  · intro h
    funext j
    ext w
    have he := h w.val (by have := j.isLt; rw [w.2]; omega)
    simpa [observed_prefix,typed_frontier,Finset.mem_subtype,mem_generation_labels,w.2] using he

/-- The exact cylinder of an observed prefix is obtained by fixing the
offspring counts of every actually present strict ancestor and no
unobserved/absent label. -/
theorem observed_prefix_eq_iff_ancestor_counts (l : ℕ) (x y : Label → ℕ) :
    observed_prefix l x = observed_prefix l y ↔
      ∀ v∈prefix_ancestors l x,y v=x v := by
  constructor
  · intro h v hv
    obtain ⟨hl,hp⟩ := (mem_prefix_ancestors l x v).mp hv
    have hxy := (observed_prefix_eq_iff l x y).mp h
    have hpy := (hxy v (by omega)).mp hp
    by_contra hd
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · have hx : label_present (v++[y v]) x :=
        (label_present_append_child _ _ _).mpr ⟨hp,hlt⟩
      have hy := (hxy (v++[y v]) (by simp; omega)).mp hx
      exact (Nat.lt_irrefl _) ((label_present_append_child _ _ _).mp hy).2
    · have hy : label_present (v++[x v]) y :=
        (label_present_append_child _ _ _).mpr ⟨hpy,hgt⟩
      have hx := (hxy (v++[x v]) (by simp; omega)).mpr hy
      exact (Nat.lt_irrefl _) ((label_present_append_child _ _ _).mp hx).2
  · intro h
    apply (observed_prefix_eq_iff l x y).mpr
    intro v hv
    induction v using List.reverseRecOn with
    | nil => simp [label_present]
    | append_singleton v i ih =>
      have hv' : v.length<l := by simp at hv; omega
      have hprev := ih (by omega)
      rw [label_present_append_child,label_present_append_child]
      constructor
      · rintro ⟨hp,hi⟩
        refine ⟨hprev.mp hp,?_⟩
        rwa [h v ((mem_prefix_ancestors l x v).mpr ⟨hv',hp⟩)]
      · rintro ⟨hp,hi⟩
        have hp' := hprev.mpr hp
        rw [h v ((mem_prefix_ancestors l x v).mpr ⟨hv',hp'⟩)] at hi
        exact ⟨hp',hi⟩

/-- The ordinary independent-label tree generates precisely the
product of its observed strict-ancestor offspring probabilities. -/
theorem original_prefix_mass (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (l : ℕ) (x : Label → ℕ) :
    (infinitePi (fun _ : Label => ν)) {y | observed_prefix l y=observed_prefix l x} =
      ∏ v ∈ prefix_ancestors l x,ν {x v} := by
  have he : {y | observed_prefix l y=observed_prefix l x} =
      (↑(prefix_ancestors l x) : Set Label).pi (fun v => {x v}) := by
    ext y
    rw [Set.mem_setOf_eq,eq_comm,observed_prefix_eq_iff_ancestor_counts]
    simp
  rw [he,infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]

/-- A marked offspring draw consists of k children and a valid marked
child index j<k, indexed from zero. -/
abbrev SpinePick := {z : ℕ × ℕ // z.2<z.1}

private def spinePickEquiv : (Σ k : ℕ, Fin k) ≃ SpinePick where
  toFun z := ⟨(z.1,z.2.val),z.2.2⟩
  invFun z := ⟨z.val.1,⟨z.val.2,z.2⟩⟩
  left_inv := by rintro ⟨k,j⟩; rfl
  right_inv := by rintro ⟨⟨k,j⟩,h⟩; rfl

/-- Actual size-biased offspring count and uniform mark jointly have
mass p_k at every legal marked pair (k,j). The total mass is the
critical mean, hence one. -/
noncomputable def spine_pick_pmf (ν : Measure ℕ) (hmean : offspring_mean ν=1) : PMF SpinePick :=
  ⟨fun z => ν {z.val.1},by
    have hs : (∑' z : SpinePick,ν {z.val.1})=1 := by
      rw [← spinePickEquiv.tsum_eq (fun z => ν {z.val.1})]
      change (∑' z : (Σ k : ℕ,Fin k),ν {z.1}) = 1
      rw [ENNReal.tsum_sigma (fun k (_ : Fin k) => ν {k})]
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact hmean
    exact hs ▸ ENNReal.summable.hasSum⟩

noncomputable def spine_pick_measure (ν : Measure ℕ) (hmean : offspring_mean ν=1) : Measure SpinePick :=
  (spine_pick_pmf ν hmean).toMeasure

instance spine_pick_probability (ν : Measure ℕ) (hmean : offspring_mean ν=1) :
    IsProbabilityMeasure (spine_pick_measure ν hmean) := PMF.toMeasure.isProbabilityMeasure _

theorem spine_pick_mass (ν : Measure ℕ) (hmean : offspring_mean ν=1) (z : SpinePick) :
    spine_pick_measure ν hmean {z} = ν {z.val.1} := by
  rw [spine_pick_measure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

/-- Successive independent marks build a genuine infinite spine. -/
def marked_spine_label (S : ℕ → SpinePick) : ℕ → Label
  | 0 => []
  | n+1 => marked_spine_label S n ++ [(S n).val.2]

theorem marked_spine_length (S : ℕ → SpinePick) (n : ℕ) :
    (marked_spine_label S n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [marked_spine_label,ih]

theorem marked_spine_take (S : ℕ → SpinePick) (n j : ℕ) (hj : j≤n) :
    (marked_spine_label S n).take j=marked_spine_label S j := by
  induction n with
  | zero =>
    have hj0 : j=0 := Nat.le_zero.mp hj
    rw [hj0]
    rfl
  | succ n ih =>
    by_cases h : j=n+1
    · subst j
      exact List.take_of_length_le (by rw [marked_spine_length])
    · have hj' : j≤n := by omega
      rw [marked_spine_label,List.take_append,marked_spine_length,Nat.sub_eq_zero_of_le hj']
      simp [ih hj']

/-- The marked tree uses the spine pick offspring count at the one marked
vertex of each depth; all other labels use the independent original
offspring family. -/
def marked_spine_family (S : ℕ → SpinePick) (O : Label → ℕ) (v : Label) : ℕ :=
  if v=marked_spine_label S v.length then (S v.length).val.1 else O v

theorem marked_spine_present (S : ℕ → SpinePick) (O : Label → ℕ) (n : ℕ) :
    label_present (marked_spine_label S n) (marked_spine_family S O) := by
  induction n with
  | zero => simp [marked_spine_label,label_present]
  | succ n ih =>
    rw [marked_spine_label,label_present_append_child]
    refine ⟨ih,?_⟩
    simpa [marked_spine_family,marked_spine_length] using (S n).2

/-- Count coordinate really has the size-biased distribution k p_k. -/
theorem spine_pick_count_mass (ν : Measure ℕ) (hmean : offspring_mean ν=1) (k : ℕ) :
    spine_pick_measure ν hmean {z | z.val.1=k} = (k:ℝ≥0∞)*ν {k} := by
  let e : Fin k ↪ SpinePick :=
    ⟨fun j => ⟨(k,j.val),j.2⟩,fun i j h => Fin.ext (congrArg (fun z : SpinePick => z.val.2) h)⟩
  let F := (Finset.univ : Finset (Fin k)).map e
  have he : {z : SpinePick | z.val.1=k} = (↑F : Set SpinePick) := by
    ext z
    simp only [Set.mem_setOf_eq,Finset.mem_coe, F,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro hz
      refine ⟨⟨z.val.2,?_⟩,?_⟩
      · rw [← hz]; exact z.2
      · apply Subtype.ext
        exact Prod.ext hz.symm rfl
    · rintro ⟨j,rfl⟩
      rfl
  rw [he,spine_pick_measure,PMF.toMeasure_apply_finset,Finset.sum_map]
  change (∑ j : Fin k,ν {k}) = _
  simp

/-- For a positive-mass marked count k, the chosen child index is
uniform. In particular the actual measure construction implements
size-biased draw followed by uniform legal choice, not a postulated
prefix density. -/
theorem spine_pick_uniform (ν : Measure ℕ) [IsProbabilityMeasure ν] (hmean : offspring_mean ν=1)
    (z : SpinePick) (hpos : ν {z.val.1} ≠ 0) :
    (ProbabilityTheory.cond (spine_pick_measure ν hmean)
        {y | y.val.1=z.val.1}).real {z} = 1/(z.val.1:ℝ) := by
  have he : {y : SpinePick | y.val.1=z.val.1} ∩ {z} = {z} := by
    ext y
    simp
  rw [Measure.real,ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet,he,
    spine_pick_count_mass,spine_pick_mass,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  have hz : (0:ℝ)<z.val.1 := by exact_mod_cast (show 0<z.val.1 from Nat.zero_lt_of_lt z.2)
  have hν : (ν {z.val.1}).toReal ≠ 0 :=
    (ENNReal.toReal_ne_zero).mpr ⟨hpos,measure_ne_top _ _⟩
  field_simp [hz.ne',hν]

/-- Endpoint coordinates characterise the entire finite chosen
child-index sequence through depth l. -/
theorem marked_spine_endpoint_iff (S : ℕ → SpinePick) (l : ℕ) (w : Label)
    (hw : w.length=l) :
    marked_spine_label S l=w ↔ ∀ i<l,(S i).val.2=w[i]! := by
  constructor
  · intro h i hi
    have hi' : i<w.length := by rwa [hw]
    have h0 := marked_spine_take S l i (by omega)
    have h1 := marked_spine_take S l (i+1) (by omega)
    rw [h] at h0 h1
    rw [List.take_succ_eq_append_getElem hi',marked_spine_label,← h0] at h1
    have he := List.append_cancel_left h1
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi']
    exact (List.cons.inj he).1.symm
  · intro h
    have hp : ∀ n≤l, marked_spine_label S n=w.take n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn' : n<w.length := by omega
        rw [marked_spine_label,ih (by omega),List.take_succ_eq_append_getElem hn']
        congr 2
        rw [h n (by omega),List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hn']
        rfl
    rw [hp l (le_refl _),← hw,List.take_length]

/-- Ancestors along the specified endpoint path at all strict depths. -/
def marked_path_ancestors (l : ℕ) (w : Label) : Finset Label :=
  (Finset.range l).image (fun i => w.take i)

theorem marked_path_ancestors_subset (l : ℕ) (x : Label → ℕ) (w : Label)
    (hw : w∈generation_labels l x) : marked_path_ancestors l w ⊆ prefix_ancestors l x := by
  obtain ⟨hlen,hp⟩ := (mem_generation_labels l x w).mp hw
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  have hi' := Finset.mem_range.mp hi
  apply (mem_prefix_ancestors l x _).mpr
  exact ⟨by rw [List.length_take,hlen,min_eq_left hi'.le]; exact hi',
    label_present_take hp i⟩

theorem marked_path_ancestor_injective (l : ℕ) (w : Label) (hw : w.length=l) :
    Set.InjOn (fun i => w.take i) (↑(Finset.range l):Set ℕ) := by
  intro i hi j hj h
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have he := congrArg List.length h
  simp only [List.length_take,hw,min_eq_left hi'.le,min_eq_left hj'.le] at he
  exact he

theorem marked_path_next_valid (l : ℕ) (x : Label → ℕ) (w : Label)
    (hw : w∈generation_labels l x) (i : ℕ) (hi : i<l) :
    w[i]! < x (w.take i) := by
  obtain ⟨hlen,hp⟩ := (mem_generation_labels l x w).mp hw
  have hi' : i<w.length := by omega
  have h := label_present_take hp (i+1)
  rw [List.take_succ_eq_append_getElem hi',label_present_append_child] at h
  rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi']
  exact h.2

/-- Finite coordinate equations for the spine picks up to a specified
endpoint. Outside the finite range the constraints are irrelevant. -/
def spine_pick_constraint (x : Label → ℕ) (w : Label) (i : ℕ) : Set SpinePick :=
  {z | z.val=(x (w.take i),w[i]!)}

def spine_pick_prefix_event (l : ℕ) (x : Label → ℕ) (w : Label) : Set (ℕ → SpinePick) :=
  (↑(Finset.range l):Set ℕ).pi (spine_pick_constraint x w)

def spine_offpath_prefix_event (l : ℕ) (x : Label → ℕ) (w : Label) : Set (Label → ℕ) :=
  (↑((prefix_ancestors l x).filter (fun v => v∉marked_path_ancestors l w)):Set Label).pi
    (fun v => {x v})

/-- Marked observed-prefix cylinder factors exactly as a spine-pick
cylinder and an ordinary off-path independent-label cylinder, for a
realizable observed prefix and valid endpoint. -/
theorem marked_prefix_endpoint_event (l : ℕ) (x : Label → ℕ) (w : Label)
    (hw : w∈generation_labels l x) :
    {z : (ℕ → SpinePick) × (Label → ℕ) |
      observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x ∧
      marked_spine_label z.1 l=w} =
      spine_pick_prefix_event l x w ×ˢ spine_offpath_prefix_event l x w := by
  obtain ⟨hlen,hp⟩ := (mem_generation_labels l x w).mp hw
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_prod]
  constructor
  · rintro ⟨hshape,hend⟩
    have hcounts := (observed_prefix_eq_iff_ancestor_counts l x (marked_spine_family z.1 z.2)).mp hshape.symm
    have hmarks := (marked_spine_endpoint_iff z.1 l w hlen).mp hend
    refine ⟨?_,?_⟩
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      have htake : marked_spine_label z.1 i=w.take i := by
        simpa [hend] using (marked_spine_take z.1 l i hi'.le).symm
      have hlen' : (w.take i).length=i := by simp [List.length_take,hlen,min_eq_left hi'.le]
      have hanc : w.take i∈prefix_ancestors l x :=
        marked_path_ancestors_subset l x w hw (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
      have hc := hcounts (w.take i) hanc
      change (z.1 i).val=(x (w.take i),w[i]!)
      apply Prod.ext
      · simpa [marked_spine_family,hlen',htake.symm,marked_spine_length] using hc
      · exact hmarks i hi'
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hdepth := ((mem_prefix_ancestors l x v).mp hv'.1).1
      have he : v≠marked_spine_label z.1 v.length := by
        intro hh
        have htake := (marked_spine_take z.1 l v.length hdepth.le).symm
        rw [hend] at htake
        exact hv'.2 (Finset.mem_image.mpr ⟨v.length,Finset.mem_range.mpr hdepth,htake.symm.trans hh.symm⟩)
      have hc := hcounts v hv'.1
      simpa [marked_spine_family,he] using hc
  · rintro ⟨hmarks,hO⟩
    have hmark (i : ℕ) (hi : i<l) :
        (z.1 i).val=(x (w.take i),w[i]!) := hmarks i (Finset.mem_range.mpr hi)
    have hend := (marked_spine_endpoint_iff z.1 l w hlen).mpr
      (fun i hi => congrArg Prod.snd (hmark i hi))
    refine ⟨?_,hend⟩
    symm
    apply (observed_prefix_eq_iff_ancestor_counts l x _).mpr
    intro v hv
    have hdepth := ((mem_prefix_ancestors l x v).mp hv).1
    by_cases hpath : v∈marked_path_ancestors l w
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hpath
      have hi' := Finset.mem_range.mp hi
      have htake := marked_spine_take z.1 l i hi'.le
      rw [hend] at htake
      have hlen' : (w.take i).length=i := by simp [List.length_take,hlen,min_eq_left hi'.le]
      simpa [marked_spine_family,hlen',htake,marked_spine_length] using congrArg Prod.fst (hmark i hi')
    · have he : v≠marked_spine_label z.1 v.length := by
        intro hh
        have htake := marked_spine_take z.1 l v.length hdepth.le
        rw [hend] at htake
        exact hpath (Finset.mem_image.mpr ⟨v.length,Finset.mem_range.mpr hdepth,htake.trans hh.symm⟩)
      have hOrd : z.2 v=x v := hO v (Finset.mem_filter.mpr ⟨hv,hpath⟩)
      simp [marked_spine_family,he,hOrd]

/-- Canonical actual probability space: independent size-biased marked
picks at each depth and an independent complete original-label family. -/
noncomputable def marked_spine_space (ν : Measure ℕ) (hmean : offspring_mean ν=1) :
    Measure ((ℕ → SpinePick) × (Label → ℕ)) :=
  (infinitePi (fun _ : ℕ => spine_pick_measure ν hmean)).prod
    (infinitePi (fun _ : Label => ν))

instance marked_spine_space_probability (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) : IsProbabilityMeasure (marked_spine_space ν hmean) := by
  unfold marked_spine_space
  infer_instance

theorem marked_spine_picks_and_original_independent (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hmean : offspring_mean ν=1) :
    IndepFun Prod.fst Prod.snd (marked_spine_space ν hmean) := by
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

theorem measurableSet_marked_spine_endpoint (l : ℕ) (w : Label) :
    MeasurableSet {S : ℕ → SpinePick | marked_spine_label S l=w} := by
  by_cases hw : w.length=l
  · have he : {S : ℕ → SpinePick | marked_spine_label S l=w} =
        ⋂ i ∈ Finset.range l, (fun S : ℕ → SpinePick => S i) ⁻¹'
          {z : SpinePick | z.val.2=w[i]!} := by
      ext S
      rw [Set.mem_setOf_eq,marked_spine_endpoint_iff S l w hw]
      simp
    rw [he]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro _
    exact (Set.to_countable _).measurableSet.preimage (measurable_pi_apply _)
  · have he : {S : ℕ → SpinePick | marked_spine_label S l=w}=∅ := by
      ext S
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      intro h
      exact hw (h ▸ marked_spine_length S l)
    rw [he]
    exact MeasurableSet.empty

/-- The actual marked family is a measurable collection of offspring
counts on the product probability space. -/
theorem measurable_marked_spine_family :
    Measurable (fun z : (ℕ → SpinePick) × (Label → ℕ) => marked_spine_family z.1 z.2) := by
  apply measurable_pi_lambda
  intro v
  have htest : MeasurableSet {z : (ℕ → SpinePick) × (Label → ℕ) |
      v=marked_spine_label z.1 v.length} := by
    have he : {z : (ℕ → SpinePick) × (Label → ℕ) | v=marked_spine_label z.1 v.length} =
      Prod.fst ⁻¹' {S | marked_spine_label S v.length=v} := by ext z; exact eq_comm
    rw [he]
    exact (measurableSet_marked_spine_endpoint v.length v).preimage measurable_fst
  unfold marked_spine_family
  apply Measurable.ite htest
  · exact (measurable_of_countable fun p : SpinePick => p.val.1).comp
      ((measurable_pi_apply _).comp measurable_fst)
  · exact (measurable_pi_apply v).comp measurable_snd

theorem spine_pick_prefix_mass (ν : Measure ℕ) (hmean : offspring_mean ν=1)
    (l : ℕ) (x : Label → ℕ) (w : Label) (hw : w∈generation_labels l x) :
    (infinitePi (fun _ : ℕ => spine_pick_measure ν hmean)) (spine_pick_prefix_event l x w) =
      ∏ i ∈ Finset.range l,ν {x (w.take i)} := by
  rw [spine_pick_prefix_event,infinitePi_pi _ (fun _ _ => (Set.to_countable _).measurableSet)]
  apply Finset.prod_congr rfl
  intro i hi
  let p : SpinePick := ⟨(x (w.take i),w[i]!),
    marked_path_next_valid l x w hw i (Finset.mem_range.mp hi)⟩
  have he : spine_pick_constraint x w i = {p} := by
    ext z
    simp only [spine_pick_constraint,Set.mem_setOf_eq,Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [he,spine_pick_mass]

/-- Every valid marked endpoint contributes exactly the original
unmarked prefix probability. This equality is on the actual
infinite marked construction and is derived by a finite cylinder
calculation, not assumed from size-biasing. -/
theorem marked_prefix_endpoint_mass (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (l : ℕ) (x : Label → ℕ) (w : Label)
    (hw : w∈generation_labels l x) :
    marked_spine_space ν hmean {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x
      ∧ marked_spine_label z.1 l=w} =
      (infinitePi (fun _ : Label => ν)) {y | observed_prefix l y=observed_prefix l x} := by
  rw [marked_prefix_endpoint_event l x w hw,marked_spine_space,Measure.prod_prod,
    spine_pick_prefix_mass ν hmean l x w hw,spine_offpath_prefix_event,infinitePi_pi _
      (fun _ _ => measurableSet_singleton _),original_prefix_mass]
  have hi := marked_path_ancestor_injective l w ((mem_generation_labels l x w).mp hw).1
  have hprod : (∏ v ∈ marked_path_ancestors l w,ν {x v}) =
      ∏ i ∈ Finset.range l,ν {x (w.take i)} := by
    rw [marked_path_ancestors,Finset.prod_image hi]
  rw [← hprod]
  have hfilter : (prefix_ancestors l x).filter (fun v => v∈marked_path_ancestors l w) =
      marked_path_ancestors l w := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨marked_path_ancestors_subset l x w hw h,h⟩⟩
  have heq : (∏ v ∈ (prefix_ancestors l x).filter (fun v => v∈marked_path_ancestors l w),ν {x v}) =
      ∏ v ∈ marked_path_ancestors l w,ν {x v} := by rw [hfilter]
  rw [← heq,Finset.prod_filter_mul_prod_filter_not]

/-- Actual marginal prefix probability is the size-bias of the
original prefix mass by its true generation-l population. -/
theorem marked_prefix_mass (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (l : ℕ) (x : Label → ℕ) :
    marked_spine_space ν hmean {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x} =
      (generation_size l x:ℝ≥0∞) *
        (infinitePi (fun _ : Label => ν)) {y | observed_prefix l y=observed_prefix l x} := by
  let E := fun w : Label => {z : (ℕ → SpinePick) × (Label → ℕ) |
    observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x ∧
      marked_spine_label z.1 l=w}
  have he : {z : (ℕ → SpinePick) × (Label → ℕ) |
      observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x} =
      ⋃ w ∈ generation_labels l x,E w := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,E]
    constructor
    · intro h
      refine ⟨marked_spine_label z.1 l,?_,h,rfl⟩
      have h' := (observed_prefix_eq_iff l _ _).mp h
        (marked_spine_label z.1 l) (by rw [marked_spine_length])
      exact (mem_generation_labels l x _).mpr ⟨marked_spine_length _ _,h'.mp (marked_spine_present _ _ _)⟩
    · rintro ⟨w,hw,h,he⟩
      exact h
  have hEd : (↑(generation_labels l x) : Set Label).PairwiseDisjoint E := by
    intro v hv w hw hd
    apply Set.disjoint_left.mpr
    intro z hv' hw'
    exact hd (hv'.2.symm.trans hw'.2)
  have hmE (w : Label) : MeasurableSet (E w) := by
    have h1 : MeasurableSet {z : (ℕ → SpinePick) × (Label → ℕ) |
        observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x} :=
      (measurableSet_observed_prefix l {observed_prefix l x}).preimage measurable_marked_spine_family
    have h2 : MeasurableSet {z : (ℕ → SpinePick) × (Label → ℕ) | marked_spine_label z.1 l=w} :=
      (measurableSet_marked_spine_endpoint l w).preimage measurable_fst
    exact h1.inter h2
  rw [he,measure_biUnion_finset hEd (fun w _ => hmE w)]
  have hsum : (∑ w ∈ generation_labels l x,marked_spine_space ν hmean (E w)) =
      ∑ _w ∈ generation_labels l x,
        (infinitePi (fun _ : Label => ν)) {y | observed_prefix l y=observed_prefix l x} :=
    Finset.sum_congr rfl fun w hw => marked_prefix_endpoint_mass ν hmean l x w hw
  rw [hsum,Finset.sum_const,card_generation_labels,nsmul_eq_mul]

theorem generation_size_eq_of_prefix_eq (l : ℕ) {x y : Label → ℕ}
    (h : observed_prefix l x=observed_prefix l y) :
    generation_size l x=generation_size l y := by
  let j : Fin (l+1) := ⟨l,Nat.lt_succ_self l⟩
  have he : typed_frontier l x=typed_frontier l y := congrFun h j
  rw [← typed_frontier_card,he,typed_frontier_card]

/-- The pointwise prefix marginal equals the actual withDensity size
bias of the original product family. -/
theorem marked_prefix_size_bias_mass (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (l : ℕ) (x : Label → ℕ) :
    marked_spine_space ν hmean {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x} =
      (generation_size_biased_measure (infinitePi (fun _ : Label => ν))
        (fun v y => y v) l) {y | observed_prefix l y=observed_prefix l x} := by
  rw [marked_prefix_mass]
  let A := {y : Label → ℕ | observed_prefix l y=observed_prefix l x}
  have hA : MeasurableSet A := measurableSet_observed_prefix l {observed_prefix l x}
  rw [generation_size_biased_measure,withDensity_apply _ hA,setLIntegral_congr_fun hA
      (g := fun _ => (generation_size l x:ℝ≥0∞)) (fun y hy => by
        congr 1
        exact generation_size_eq_of_prefix_eq l hy),setLIntegral_const]

/-- Forgetting the spine on any event of the full finite observed
ordered prefix gives the actual size-biased probability measure.
Countable disjoint prefix fibres extend the cylinder result to all
prefix events, including unrealizable and zero-size shapes. -/
theorem marked_prefix_size_bias_marginal (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (l : ℕ) (B : Set (ObservedPrefix l)) :
    marked_spine_space ν hmean ((fun z => observed_prefix l (marked_spine_family z.1 z.2)) ⁻¹' B) =
      (generation_size_biased_measure (infinitePi (fun _ : Label => ν))
        (fun v y => y v) l) ((observed_prefix l) ⁻¹' B) := by
  let E := fun T : B => {z : (ℕ → SpinePick) × (Label → ℕ) |
    observed_prefix l (marked_spine_family z.1 z.2)=T.val}
  let F := fun T : B => {y : Label → ℕ | observed_prefix l y=T.val}
  have hE : (fun z => observed_prefix l (marked_spine_family z.1 z.2)) ⁻¹' B = ⋃ T,E T := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,E,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨T,he⟩ => he.symm ▸ T.2⟩
  have hF : observed_prefix l ⁻¹' B = ⋃ T,F T := by
    ext y
    simp only [Set.mem_preimage,Set.mem_iUnion,F,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨T,he⟩ => he.symm ▸ T.2⟩
  have hEd : Pairwise (Function.onFun Disjoint E) := by
    intro T S hTS
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact hTS (Subtype.ext (hz.symm.trans hz'))
  have hFd : Pairwise (Function.onFun Disjoint F) := by
    intro T S hTS
    apply Set.disjoint_left.mpr
    intro y hy hy'
    exact hTS (Subtype.ext (hy.symm.trans hy'))
  have hmE (T : B) : MeasurableSet (E T) :=
    (measurableSet_observed_prefix l {T.val}).preimage measurable_marked_spine_family
  have hmF (T : B) : MeasurableSet (F T) := measurableSet_observed_prefix l {T.val}
  rw [hE,hF,measure_iUnion hEd hmE,measure_iUnion hFd hmF]
  congr 1
  funext T
  by_cases hT : ∃ x : Label → ℕ, observed_prefix l x=T.val
  · obtain ⟨x,hx⟩ := hT
    simpa [E,F,hx] using marked_prefix_size_bias_mass ν hmean l x
  · have hE0 : E T=∅ := by
      ext z
      simp only [E,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      intro hz
      exact hT ⟨marked_spine_family z.1 z.2,hz⟩
    have hF0 : F T=∅ := by
      ext y
      simp only [F,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      intro hy
      exact hT ⟨y,hy⟩
    rw [hE0,hF0,measure_empty,measure_empty]

/-- Given a positive-mass observed prefix shape, every actual
generation-l vertex has conditional endpoint probability 1/Z_l.
The probability is on the genuine infinite marked construction. -/
theorem marked_prefix_endpoint_uniform (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (l : ℕ) (x : Label → ℕ) (w : Label)
    (hw : w∈generation_labels l x)
    (hpos : marked_spine_space ν hmean
      {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x} ≠ 0) :
    (ProbabilityTheory.cond (marked_spine_space ν hmean)
        {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x}).real
      {z | marked_spine_label z.1 l=w} =
        1/(generation_size l x:ℝ) := by
  let A := {z : (ℕ → SpinePick) × (Label → ℕ) |
    observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x}
  have hA : MeasurableSet A :=
    (measurableSet_observed_prefix l {observed_prefix l x}).preimage measurable_marked_spine_family
  have hP := marked_prefix_mass ν hmean l x
  have hE := marked_prefix_endpoint_mass ν hmean l x w hw
  let P := infinitePi (fun _ : Label => ν)
  let M := P {y | observed_prefix l y=observed_prefix l x}
  have hmass : marked_spine_space ν hmean A = (generation_size l x:ℝ≥0∞)*M := hP
  have hM : M≠0 := by
    intro h
    exact hpos (by rw [hmass,h,mul_zero])
  have hMr : M.toReal≠0 := ENNReal.toReal_ne_zero.mpr ⟨hM,measure_ne_top _ _⟩
  have hz : (0:ℝ)<generation_size l x := by
    exact_mod_cast (show 0<generation_size l x from by
      rw [← card_generation_labels]; exact Finset.card_pos.mpr ⟨w,hw⟩)
  rw [Measure.real,ProbabilityTheory.cond_apply hA,hmass]
  change (((generation_size l x:ℝ≥0∞)*M)⁻¹ *
      marked_spine_space ν hmean {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x ∧
        marked_spine_label z.1 l=w}).toReal = _
  rw [hE,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  change ((generation_size l x:ℝ)*M.toReal)⁻¹*M.toReal = _
  field_simp [hz.ne',hMr]

/-- Every given original descendant label family has the original
critical law and becomes empty at some finite depth almost surely. -/
theorem original_descendant_eventual_empty (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) (v : Label) :
    ∀ᵐ y ∂infinitePi (fun _ : Label => ν),
      ∃ n, generation_size n (fun w => y (v++w))=0 := by
  let P := infinitePi (fun _ : Label => ν)
  let X := fun w : Label => fun y : Label → ℕ => y (v++w)
  have hbase : iIndepFun (fun w : Label => fun y : Label → ℕ => y w) P :=
    iIndepFun_infinitePi (P := fun _ : Label => ν) (fun _ => measurable_id)
  have hX : iIndepFun X P :=
    hbase.precomp (show Function.Injective (fun w : Label => v++w) from fun _ _ h => List.append_cancel_left h)
  have hm (w : Label) : Measurable (X w) := measurable_pi_apply _
  have hXlaw (w : Label) : P.map (X w)=ν := infinitePi_map_eval _ _
  let E := branching_empty_event X
  have hmE (n : ℕ) : MeasurableSet (E n) := measurableSet_branching_empty_event X hm n
  have hu := (branching_critical_survival_controls P ν X hm hX hXlaw hmean
    (positive_count_variance_second_moment_finite ν hvar) hvar).2.2
  have hR : Tendsto (fun n => P.real (E n)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds.sub hu (a := (1:ℝ))
    simp only [sub_zero] at h
    refine h.congr ?_
    intro n
    have he := branching_survival_probability_eq P X hm n
    change 1-branching_survival_probability P X n=P.real (E n)
    change branching_survival_probability P X n=1-P.real (E n) at he
    linarith
  have hU := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n,E n))).comp
    (tendsto_measure_iUnion_atTop (branching_empty_event_mono X))
  have hmass : (P (⋃ n,E n)).toReal=1 := tendsto_nhds_unique hU hR
  have hp : P (⋃ n,E n) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _),hmass,ENNReal.ofReal_one]
  have hae : ∀ᵐ y ∂P, y∈⋃ n,E n := (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hmE)).mpr hp
  filter_upwards [hae] with y hy
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  exact ⟨n,hn⟩

/-- Countably many original subtrees become extinct jointly almost
surely, on the actual marked construction with independent ordinary
label stream. -/
theorem all_original_descendants_eventual_empty (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) :
    ∀ᵐ z ∂marked_spine_space ν hmean, ∀ v : Label,
      ∃ n, generation_size n (fun w => z.2 (v++w))=0 := by
  rw [ae_all_iff]
  intro v
  let P := infinitePi (fun _ : Label => ν)
  have hm : (marked_spine_space ν hmean).map Prod.snd = P := by
    unfold marked_spine_space P
    simp
  have he : MeasurableSet {y : Label → ℕ | ∃ n,generation_size n (fun w => y (v++w))=0} := by
    have he : {y : Label → ℕ | ∃ n,generation_size n (fun w => y (v++w))=0} =
      ⋃ n : ℕ,(fun y : Label → ℕ => fun w => y (v++w)) ⁻¹' empty_generation n := by
      ext y
      simp [empty_generation]
    rw [he]
    exact MeasurableSet.iUnion fun n => (measurableSet_empty_generation n).preimage
      (measurable_pi_lambda _ fun w => measurable_pi_apply _)
  rw [← ae_map_iff measurable_snd.aemeasurable he,hm]
  exact original_descendant_eventual_empty ν hmean hvar v

/-- Off the marked spine at some vertex, its entire descendant family
is exactly the original independent-label family; no hypothetical
later return to the marked path is possible. -/
theorem off_spine_descendant_family_eq (S : ℕ → SpinePick) (O : Label → ℕ)
    (v : Label) (hv : v≠marked_spine_label S v.length) :
    (fun w => marked_spine_family S O (v++w))=fun w => O (v++w) := by
  funext w
  have he : v++w ≠ marked_spine_label S (v++w).length := by
    intro h
    apply hv
    have ht := congrArg (List.take v.length) h
    rwa [List.take_left,marked_spine_take _ _ _ (by simp)] at ht
  unfold marked_spine_family
  rw [if_neg he]

/-- An infinite downward path is a sequence of genuinely present
ordered tree labels of successive lengths, with one marked edge
between each adjacent pair. Marking here means specifying a path,
not assigning it any probability. -/
def InfiniteDownPath (x : Label → ℕ) (w : ℕ → Label) : Prop :=
  (∀ n, (w n).length=n ∧ label_present (w n) x) ∧
  ∀ n, ∃ i : ℕ, w (n+1)=w n++[i]

theorem marked_spine_is_infinite_path (S : ℕ → SpinePick) (O : Label → ℕ) :
    InfiniteDownPath (marked_spine_family S O) (marked_spine_label S) :=
  ⟨fun n => ⟨marked_spine_length S n,marked_spine_present S O n⟩,
    fun n => ⟨(S n).val.2,rfl⟩⟩

theorem infinite_path_take {x : Label → ℕ} {w : ℕ → Label}
    (hw : InfiniteDownPath x w) (n j : ℕ) (hj : j≤n) :
    (w n).take j=w j := by
  induction n with
  | zero =>
    have hj' := Nat.le_zero.mp hj
    subst j
    exact List.take_of_length_le (by rw [(hw.1 0).1])
  | succ n ih =>
    by_cases he : j=n+1
    · subst j
      exact List.take_of_length_le (by rw [(hw.1 (n+1)).1])
    · have hj' : j≤n := by omega
      obtain ⟨i,hi⟩ := hw.2 n
      rw [hi,List.take_append,(hw.1 n).1,Nat.sub_eq_zero_of_le hj']
      simp [ih hj']

/-- A deterministic realization in which every original descendant
subtree eventually becomes empty has just the marked infinite path.
A path leaving it would have to stay forever in one finite ordinary
subtree, contradicting actual emptiness of some generation there. -/
theorem marked_spine_unique_path_of_original_extinction
    (S : ℕ → SpinePick) (O : Label → ℕ)
    (hExt : ∀ v : Label, ∃ r, generation_size r (fun w => O (v++w))=0)
    (w : ℕ → Label) (hw : InfiniteDownPath (marked_spine_family S O) w) :
    w=marked_spine_label S := by
  funext n
  by_contra hn
  let v := w n
  have hv : v.length=n := (hw.1 n).1
  have hvne : v≠marked_spine_label S v.length := by rw [hv]; exact hn
  obtain ⟨r,hr⟩ := hExt v
  let t := (w (n+r)).drop n
  have ht : t.length=r := by simp [t,List.length_drop,(hw.1 (n+r)).1]
  have ht' : v++t=w (n+r) := by
    change w n ++ (w (n+r)).drop n = _
    rw [← infinite_path_take hw (n+r) n (by omega),List.take_append_drop]
  have hp : label_present (v++t) (marked_spine_family S O) := by
    rw [ht']
    exact (hw.1 _).2
  have hdesc := ((label_present_append v t (marked_spine_family S O)).mp hp).2
  rw [off_spine_descendant_family_eq S O v hvne] at hdesc
  have hm : t∈generation_labels r (fun w => O (v++w)) :=
    (mem_generation_labels r _ t).mpr ⟨ht,hdesc⟩
  have hpos : 0<generation_size r (fun w => O (v++w)) := by
    rw [← card_generation_labels]
    exact Finset.card_pos.mpr ⟨t,hm⟩
  omega

/-- Almost surely the constructed tree has a unique infinite downward
path, and it is precisely the marked spine. This establishes the final
infinite-path assertion of the textbook theorem. -/
theorem marked_spine_unique_infinite_path (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) :
    ∀ᵐ z ∂marked_spine_space ν hmean,
      ∀ w, InfiniteDownPath (marked_spine_family z.1 z.2) w →
        w=marked_spine_label z.1 := by
  filter_upwards [all_original_descendants_eventual_empty ν hmean hvar] with z hz
  exact marked_spine_unique_path_of_original_extinction z.1 z.2 hz

theorem marked_tree_has_unique_infinite_path (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) :
    ∀ᵐ z ∂marked_spine_space ν hmean, ∃! w,
      InfiniteDownPath (marked_spine_family z.1 z.2) w := by
  filter_upwards [marked_spine_unique_infinite_path ν hmean hvar] with z hz
  exact ⟨marked_spine_label z.1,marked_spine_is_infinite_path z.1 z.2,hz⟩

end MathLibrary.Probability.BranchingProcesses
