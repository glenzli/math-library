import MathLibrary.InformationTheory.FiniteChannelCapacity
import MathLibrary.InformationTheory.DeterministicEntropy

/-! Deterministic finite channels, including output collisions and injective noiseless channels. -/

namespace MathLibrary.InformationTheory

open Set
open scoped BigOperators ENNReal Classical

noncomputable section

variable {α β : Type*}

/-- The channel sends each input to the one value prescribed by the map. -/
def deterministicChannel (f : α → β) (x : α) : PMF β := PMF.pure (f x)

/-- A noiseless channel identifies every input with a distinct deterministic output. -/
def FiniteNoiseless (W : α → PMF β) : Prop :=
  ∃ f : α → β, Function.Injective f ∧ ∀ x, W x (f x) = 1

private theorem noiseless_eq_deterministic {W : α → PMF β} (h : FiniteNoiseless W) :
    ∃ f : α → β, Function.Injective f ∧ W = deterministicChannel f := by
  obtain ⟨f, hf, hw⟩ := h
  refine ⟨f, hf, ?_⟩
  funext x
  apply PMF.ext
  intro y
  by_cases he : y = f x
  · subst y
    rw [hw x, deterministicChannel, PMF.pure_apply_self]
  · rw [deterministicChannel, PMF.pure_apply_of_ne _ _ he]
    apply ((W x).apply_eq_zero_iff y).2
    rw [((W x).apply_eq_one_iff (f x)).1 (hw x)]
    exact he

/-- The output of a deterministic channel is the pushforward of the input law. -/
theorem deterministicChannel_output (p : PMF α) (f : α → β) :
    (channelJoint p (deterministicChannel f)).map Prod.snd = p.map f := by
  rw [channelJoint_snd]
  change p.bind (fun x => PMF.pure (f x)) = p.map f
  exact PMF.bind_pure_comp f p

variable [Fintype α] [Fintype β]

/-- The mutual information of a deterministic channel is its output entropy. -/
theorem deterministicChannel_information (p : PMF α) (f : α → β) :
    mutualInformation (channelJoint p (deterministicChannel f)) = entropy (p.map f) := by
  have hrow (x : α) : entropy (deterministicChannel f x) = 0 :=
    (entropy_eq_zero_iff _).2 ⟨f x, by simp [deterministicChannel]⟩
  rw [channel_mutualInformation_rows, ← channelJoint_snd, deterministicChannel_output]
  simp [hrow]

/-- With an injective deterministic observation all input entropy is transmitted. -/
theorem noiselessChannel_information (W : α → PMF β) (h : FiniteNoiseless W) (p : PMF α) :
    mutualInformation (channelJoint p W) = entropy p := by
  obtain ⟨f, hf, rfl⟩ := noiseless_eq_deterministic h
  rw [deterministicChannel_information]
  exact (entropy_map_le_and_eq_iff p f).2.2 hf.injOn

/-- The noiseless capacity is the logarithm of the full input alphabet and is attained uniquely
by its uniform distribution. -/
theorem noiselessChannel_capacity [Nonempty α] (W : α → PMF β) (h : FiniteNoiseless W) :
    channelCapacity W = Real.logb 2 (Fintype.card α) ∧
      ∀ p : PMF α, mutualInformation (channelJoint p W) = channelCapacity W ↔ p = PMF.uniformOfFintype α := by
  classical
  let u := PMF.uniformOfFintype α
  have hu : entropy u = Real.logb 2 (Fintype.card α) :=
    (entropy_eq_log_alphabet_card_iff u).2 (PMF.uniformOfFintype_apply)
  have hcap : channelCapacity W = Real.logb 2 (Fintype.card α) := by
    rw [channelCapacity_eq_of_maximizer W u]
    · rw [noiselessChannel_information W h, hu]
    · intro p
      rw [noiselessChannel_information W h, noiselessChannel_information W h, hu]
      exact (entropy_support_upper_bounds p).1.trans (entropy_support_upper_bounds p).2
  refine ⟨hcap, fun p => ?_⟩
  rw [noiselessChannel_information W h, hcap, entropy_eq_log_alphabet_card_iff]
  constructor
  · intro hp
    exact PMF.ext fun a => (hp a).trans (PMF.uniformOfFintype_apply a).symm
  · rintro rfl
    exact PMF.uniformOfFintype_apply

private theorem map_eq_self_on_support {A : Type*} (q : PMF A) (g : A → A)
    (h : ∀ a ∈ q.support, g a = a) : q.map g = q := by
  classical
  have he : q.map g = q.map id := by
    apply PMF.ext
    intro a
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ q.support
    · rw [h b hb]
      rfl
    · have hz := (q.apply_eq_zero_iff b).2 hb
      simp [hz]
  exact he.trans (PMF.map_id q)

omit [Fintype β] in
/-- A deterministic map of a finite alphabet has a nonempty image of labels. -/
theorem deterministicImage_nonempty [Nonempty α] (f : α → β) :
    ((Finset.univ : Finset α).image f).Nonempty := Finset.univ_nonempty.image f

omit [Fintype β] in
private theorem deterministicChannel_image_cover (p : PMF α) (f : α → β) :
    (p.map f).support ⊆ ((Finset.univ.image f : Finset β) : Set β) := by
  intro y hy
  have ⟨x, _, he⟩ := (PMF.mem_support_map_iff f p y).mp hy
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, he⟩

omit [Fintype β] in
private theorem uniformImage_lift [Nonempty α] (f : α → β) (g : β → α)
    (hg : ∀ y ∈ (Finset.univ : Finset α).image f, f (g y) = y) :
    let u := PMF.uniformOfFinset (Finset.univ.image f) (deterministicImage_nonempty f)
    (u.map g).map f = u := by
  dsimp only
  rw [PMF.map_comp]
  apply map_eq_self_on_support
  rw [PMF.support_uniformOfFinset]
  exact hg

/-- Capacity is the logarithm of the number of distinct possible outputs. An input achieves it
precisely when its image law is uniform on the actual image. -/
theorem deterministicChannel_capacity [Nonempty α] (f : α → β) :
    let S := Finset.univ.image f
    let u := PMF.uniformOfFinset S (deterministicImage_nonempty f)
    channelCapacity (deterministicChannel f) = Real.logb 2 S.card ∧
      ∀ p : PMF α, mutualInformation (channelJoint p (deterministicChannel f)) =
        channelCapacity (deterministicChannel f) ↔ p.map f = u := by
  classical
  let S := Finset.univ.image f
  let u := PMF.uniformOfFinset S (deterministicImage_nonempty f)
  let g (y : β) : α := if h : ∃ x, f x = y then Classical.choose h else Classical.choice inferInstance
  have hg : ∀ y ∈ S, f (g y) = y := by
    intro y hy
    obtain ⟨x, _, he⟩ := Finset.mem_image.mp hy
    have h : ∃ x, f x = y := ⟨x, he⟩
    dsimp only [g]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let p₀ := u.map g
  have hp₀ : p₀.map f = u := uniformImage_lift f g hg
  have hu (p : PMF α) : entropy (p.map f) = Real.logb 2 S.card ↔ p.map f = u :=
    entropy_eq_log_finset_card_iff _ _ _ (deterministicChannel_image_cover p f)
  have ht : mutualInformation (channelJoint p₀ (deterministicChannel f)) = Real.logb 2 S.card := by
    rw [deterministicChannel_information]
    exact (hu p₀).2 hp₀
  have hc : channelCapacity (deterministicChannel f) = Real.logb 2 S.card := by
    rw [channelCapacity_eq_of_maximizer _ p₀]
    · exact ht
    · intro p
      rw [deterministicChannel_information, ht]
      exact entropy_le_log_finset_card _ _ (deterministicImage_nonempty f)
        (deterministicChannel_image_cover p f)
  exact ⟨hc, fun p => by rw [hc, deterministicChannel_information]; exact hu p⟩

omit [Fintype β] in
/-- The input labels that share the output label `y`. -/
def channelFiber (f : α → β) (y : β) : Finset α := Finset.univ.filter (fun x => y = f x)

omit [Fintype β] in
/-- The mass of a deterministic output is the sum of input masses in its fiber. -/
theorem channelFiber_mass (p : PMF α) (f : α → β) (y : β) :
    (p.map f) y = ∑ x ∈ channelFiber f y, p x := by
  rw [PMF.map_apply, tsum_fintype, channelFiber, Finset.sum_filter]

omit [Fintype β] in
/-- Under the uniform input the output weights are proportional to fiber cardinalities. -/
theorem channelFiber_uniform_mass [Nonempty α] (f : α → β) (y : β) :
    ((PMF.uniformOfFintype α).map f) y = (channelFiber f y).card * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [channelFiber_mass]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]

private theorem uniform_image_iff_constant [Nonempty α] (p : PMF α) (f : α → β) :
    p.map f = PMF.uniformOfFinset (Finset.univ.image f) (deterministicImage_nonempty f) ↔
      ∀ y ∈ Finset.univ.image f, ∀ z ∈ Finset.univ.image f, (p.map f) y = (p.map f) z := by
  let S := Finset.univ.image f
  constructor
  · intro h y hy z hz
    rw [h, PMF.uniformOfFinset_apply_of_mem _ hy, PMF.uniformOfFinset_apply_of_mem _ hz]
  · intro h
    have hzero (y : β) (hy : y ∉ S) : (p.map f) y = 0 :=
      ((p.map f).apply_eq_zero_iff y).2 fun hp => hy (deterministicChannel_image_cover p f hp)
    have ht := (p.map f).tsum_coe
    have hsum : ∑ y ∈ S, (p.map f) y = 1 := by
      classical
      rw [tsum_fintype] at ht
      rw [← ht]
      exact Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hzero y hy
    apply PMF.ext
    intro y
    by_cases hy : y ∈ S
    · rw [PMF.uniformOfFinset_apply_of_mem _ hy]
      apply ENNReal.eq_inv_of_mul_eq_one_left
      calc
        (p.map f) y * (S.card : ℝ≥0∞) = ∑ _ ∈ S, (p.map f) y := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ z ∈ S, (p.map f) z := Finset.sum_congr rfl fun z hz => h y hy z hz
        _ = 1 := hsum
    · rw [PMF.uniformOfFinset_apply_of_notMem _ hy, hzero y hy]

/-- A uniform input is optimal precisely when the fibers over actual outputs have equal size. -/
theorem deterministicChannel_uniform_optimal_iff [Nonempty α] (f : α → β) :
    let S := Finset.univ.image f
    mutualInformation (channelJoint (PMF.uniformOfFintype α) (deterministicChannel f)) =
      channelCapacity (deterministicChannel f) ↔
      ∀ y ∈ S, ∀ z ∈ S, (channelFiber f y).card = (channelFiber f z).card := by
  dsimp only
  rw [(deterministicChannel_capacity f).2, uniform_image_iff_constant]
  have hne : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [channelFiber_uniform_mass,
    ENNReal.mul_left_inj (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_top.mpr hne),
    Nat.cast_inj]

omit [Fintype α] [Fintype β] in
private theorem deterministic_map_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (PMF.map f) := by
  have hm (p : PMF α) (a : α) : (p.map f) (f a) = p a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro x hx
      have hn : f a ≠ f x := fun h => hx (hf h.symm)
      rw [if_neg hn]
  intro p q hpq
  apply PMF.ext
  intro a
  rw [← hm p a, hpq, hm q a]

omit [Fintype β] in
private theorem fiberSection_at [Nonempty α] (f : α → β) (a : α) :
    ∃ g : β → α, g (f a) = a ∧ ∀ y ∈ (Finset.univ : Finset α).image f, f (g y) = y := by
  classical
  let g (y : β) : α := if y = f a then a else
      if h : ∃ x, f x = y then Classical.choose h else a
  refine ⟨g, by simp [g], ?_⟩
  intro y hy
  by_cases h : y = f a
  · subst y
    simp [g]
  · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hy
    have hex : ∃ x, f x = y := ⟨x, hx⟩
    dsimp only [g]
    rw [if_neg h, dif_pos hex]
    exact Classical.choose_spec hex

/-- A deterministic channel has a unique capacity-achieving input iff the channel is injective. -/
theorem deterministicChannel_unique_optimal_iff [Nonempty α] (f : α → β) :
    (∃! p : PMF α, mutualInformation (channelJoint p (deterministicChannel f)) =
      channelCapacity (deterministicChannel f)) ↔ Function.Injective f := by
  let S := Finset.univ.image f
  let u := PMF.uniformOfFinset S (deterministicImage_nonempty f)
  have hc (p : PMF α) : mutualInformation (channelJoint p (deterministicChannel f)) =
      channelCapacity (deterministicChannel f) ↔ p.map f = u := (deterministicChannel_capacity f).2 p
  constructor
  · rintro ⟨p₀, _, hp₀⟩ a b hab
    obtain ⟨g, hga, hg⟩ := fiberSection_at f a
    obtain ⟨k, hkb, hk⟩ := fiberSection_at f b
    have hp : (u.map g).map f = u := uniformImage_lift f g hg
    have hq : (u.map k).map f = u := uniformImage_lift f k hk
    have hpq : u.map g = u.map k := (hp₀ _ ((hc _).2 hp)).trans (hp₀ _ ((hc _).2 hq)).symm
    have hfa : f a ∈ u.support := by
      change f a ∈ (PMF.uniformOfFinset S _).support
      rw [PMF.support_uniformOfFinset]
      exact Finset.mem_image_of_mem f (Finset.mem_univ a)
    have hpa : a ∈ (u.map g).support :=
      (PMF.mem_support_map_iff g u a).2 ⟨f a, hfa, hga⟩
    rw [hpq] at hpa
    obtain ⟨y, hy, he⟩ := (PMF.mem_support_map_iff k u a).1 hpa
    change y ∈ (PMF.uniformOfFinset S _).support at hy
    rw [PMF.support_uniformOfFinset] at hy
    have hfy : f a = y := by rw [← he]; exact hk y hy
    rw [← hfy, hab, hkb] at he
    exact he.symm
  · intro hf
    obtain ⟨p₀, h₀⟩ := channelCapacity_attained (deterministicChannel f)
    refine ⟨p₀, h₀, fun p hp => ?_⟩
    exact deterministic_map_injective hf (((hc p).1 hp).trans ((hc p₀).1 h₀).symm)

/-- If there is only one actual output, every input law is optimal and the capacity is zero. -/
theorem deterministicChannel_single_output [Nonempty α] (f : α → β)
    (h : ((Finset.univ : Finset α).image f).card = 1) :
    channelCapacity (deterministicChannel f) = 0 ∧
      ∀ p : PMF α, mutualInformation (channelJoint p (deterministicChannel f)) = 0 := by
  have hcap := (deterministicChannel_capacity f).1
  rw [h, Nat.cast_one, Real.logb_one] at hcap
  refine ⟨hcap, fun p => ?_⟩
  rw [← hcap, (deterministicChannel_capacity f).2, uniform_image_iff_constant]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
  simp [hy]

end

end MathLibrary.InformationTheory
