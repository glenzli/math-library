import MathLibrary.AnalyticCombinatorics.MappingExactCycleLaw

namespace MathLibrary.AnalyticCombinatorics
open Function Finset SimpleGraph Set
open scoped Classical ENNReal
noncomputable section

/-- Number of genuine weakly connected components of a finite endofunction.
Math Workspace anchor: h-bffd2045e10c2e83 -/
def mappingComponentCount (n : ℕ) (f : Fin n → Fin n) : ℕ :=
  Nat.card (mappingGraph f).ConnectedComponent

/-- The actual number of cycles in a permutation, including singleton
cycles: the undirected components of its directed cycles.
Math Workspace anchor: h-bffd2045e10c2e83 -/
def permutationComponentCount (m : ℕ) (σ : Equiv.Perm (Fin m)) : ℕ :=
  Nat.card (mappingGraph (σ : Fin m → Fin m)).ConnectedComponent

/-- The numbered core's actual original labels.
Math Workspace anchor: h-bffd2045e10c2e83 -/
def mappingCoreLift (n m : ℕ) (f : MappingCyclicEvent n m) (i : Fin m) : Fin n :=
  ((mappingRootNumbering (mappingForestWithK n m f)).symm i).val

/-- Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingCoreLift_periodic (n m : ℕ) (f : MappingCyclicEvent n m) (i : Fin m) :
    mappingCoreLift n m f i ∈ periodicPts f.val := by
  apply (mappingCyclicPoints_mem n f.val _).1
  exact ((mappingRootNumbering (mappingForestWithK n m f)).symm i).property

/-- Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingCoreLift_injective (n m : ℕ) (f : MappingCyclicEvent n m) :
    Injective (mappingCoreLift n m f) := by
  intro i j h
  exact (mappingRootNumbering (mappingForestWithK n m f)).symm.injective (Subtype.ext h)

/-- Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingCoreLift_surj_periodic (n m : ℕ) (f : MappingCyclicEvent n m)
    (x : Fin n) (hx : x∈periodicPts f.val) : ∃ i, mappingCoreLift n m f i=x := by
  have hh : x∈(mappingForestWithK n m f).val.val.2 :=
    (mappingCyclicPoints_mem n f.val x).2 hx
  refine ⟨mappingRootNumbering (mappingForestWithK n m f) ⟨x,hh⟩,?_⟩
  simp [mappingCoreLift]

/-- The transported permutation genuinely acts as the original map.
Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingCoreLift_action (n m : ℕ) (f : MappingCyclicEvent n m) (i : Fin m) :
    mappingCoreLift n m f ((mappingForestPermEncode n m f).2 i) =
      f.val (mappingCoreLift n m f i) := by
  unfold mappingCoreLift
  have h := mappingForestPermEncode_action n m f
    ((mappingRootNumbering (mappingForestWithK n m f)).symm i)
  simpa only [Equiv.apply_symm_apply] using h

/-- Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingCoreLift_iterate (n m : ℕ) (f : MappingCyclicEvent n m) (k : ℕ) (i : Fin m) :
    mappingCoreLift n m f (((mappingForestPermEncode n m f).2 : Fin m → Fin m)^[k] i) =
      f.val^[k] (mappingCoreLift n m f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mappingCoreLift_action, ih]

/-- Weak connectivity on the core is exactly weak connectivity of its
vertices in the full graph; no tree branches create extra connections.
Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingCoreLift_reachable (n m : ℕ) (f : MappingCyclicEvent n m) (i j : Fin m) :
    (mappingGraph ((mappingForestPermEncode n m f).2 : Fin m → Fin m)).Reachable i j ↔
      (mappingGraph f.val).Reachable (mappingCoreLift n m f i) (mappingCoreLift n m f j) := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ hadj ih =>
      apply ih.trans
      rcases hadj.2 with h|h
      · rw [←h, mappingCoreLift_action]
        exact mappingGraph_next f.val _
      · rw [←h, mappingCoreLift_action]
        exact (mappingGraph_next f.val _).symm
  · intro h
    have hp := mappingCoreLift_periodic n m f i
    have hq := mappingCoreLift_periodic n m f j
    have he := (mappingCycle_reachable_iff f.val _ _).1 h
    rw [mappingCycle_periodic f.val hp, mappingCycle_periodic f.val hq] at he
    have hm : mappingCoreLift n m f j ∈ periodicOrbit f.val (mappingCoreLift n m f i) := by
      rw [he]
      exact self_mem_periodicOrbit hq
    obtain ⟨k,hk⟩ := (mem_periodicOrbit_iff hp).1 hm
    have hiter : ((mappingForestPermEncode n m f).2 : Fin m → Fin m)^[k] i=j := by
      apply mappingCoreLift_injective n m f
      rw [mappingCoreLift_iterate,hk]
    rw [←hiter]
    exact mappingGraph_iterate _ _ _

/-- Actual graph-component bijection induced by inclusion of the core.
Math Workspace anchor: h-bffd2045e10c2e83 -/
def mappingCoreComponentEquiv (n m : ℕ) (f : MappingCyclicEvent n m) :
    (mappingGraph ((mappingForestPermEncode n m f).2 : Fin m → Fin m)).ConnectedComponent ≃
      (mappingGraph f.val).ConnectedComponent :=
  Equiv.ofBijective
    (Quot.lift (fun i => (mappingGraph f.val).connectedComponentMk (mappingCoreLift n m f i))
      (fun i j h => SimpleGraph.ConnectedComponent.sound ((mappingCoreLift_reachable n m f i j).1 h)))
    (by
      constructor
      · intro a b h
        induction a using Quot.inductionOn with
        | _ i =>
          induction b using Quot.inductionOn with
          | _ j =>
            exact Quot.sound ((mappingCoreLift_reachable n m f i j).2 (SimpleGraph.ConnectedComponent.exact h))
      · intro a
        induction a using Quot.inductionOn with
        | _ x =>
          obtain ⟨i,hi⟩ := mappingCoreLift_surj_periodic n m f (mappingRoot f.val x) (mappingRoot_periodic f.val x)
          refine ⟨(mappingGraph ((mappingForestPermEncode n m f).2 : Fin m → Fin m)).connectedComponentMk i,?_⟩
          change (mappingGraph f.val).connectedComponentMk (mappingCoreLift n m f i) = _
          rw [hi]
          exact SimpleGraph.ConnectedComponent.sound (mappingGraph_iterate f.val (mappingHeight f.val x) x).symm)

/-- The genuine component count equals the cycle count of the actual
numbered core permutation.
Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingComponentCount_core (n m : ℕ) (f : MappingCyclicEvent n m) :
    mappingComponentCount n f.val = permutationComponentCount m (mappingForestPermEncode n m f).2 :=
  (Nat.card_congr (mappingCoreComponentEquiv n m f)).symm

/-- Transport jointly conditioned functions to forests and permutations
with the prescribed cycle count.
Math Workspace anchor: h-bffd2045e10c2e83 -/
def mappingJointComponentEquiv (n m k : ℕ) :
    {f : MappingCyclicEvent n m // mappingComponentCount n f.val=k} ≃
      RootedForestWithK (Fin n) m × {σ : Equiv.Perm (Fin m) // permutationComponentCount m σ=k} where
  toFun f := ⟨(mappingCyclicEventEquiv n m f.val).1,
    ⟨(mappingCyclicEventEquiv n m f.val).2, (mappingComponentCount_core n m f.val).symm.trans f.property⟩⟩
  invFun q := ⟨(mappingCyclicEventEquiv n m).symm (q.1,q.2.val),by
    rw [mappingComponentCount_core]
    change permutationComponentCount m ((mappingCyclicEventEquiv n m)
      ((mappingCyclicEventEquiv n m).symm (q.1,q.2.val))).2=k
    rw [Equiv.apply_symm_apply]
    exact q.2.property⟩
  left_inv f := by
    apply Subtype.ext
    exact (mappingCyclicEventEquiv n m).symm_apply_apply f.val
  right_inv q := by
    have h := (mappingCyclicEventEquiv n m).apply_symm_apply (q.1,q.2.val)
    apply Prod.ext
    · change ((mappingCyclicEventEquiv n m) ((mappingCyclicEventEquiv n m).symm (q.1,q.2.val))).1=q.1
      exact congrArg Prod.fst h
    · apply Subtype.ext
      change ((mappingCyclicEventEquiv n m) ((mappingCyclicEventEquiv n m).symm (q.1,q.2.val))).2=q.2.val
      exact congrArg Prod.snd h

/-- Both probabilities are genuinely computed on finite uniform samples,
with denominator the actual conditioning event (not the full sample).
Math Workspace anchor: h-bffd2045e10c2e83 -/
def mappingConditionalComponentProbability (n m k : ℕ) : ℝ :=
  (Nat.card {f : MappingCyclicEvent n m // mappingComponentCount n f.val=k}:ℝ) /
    (Nat.card (MappingCyclicEvent n m):ℝ)

/-- Math Workspace anchor: h-bffd2045e10c2e83 -/
def permutationComponentProbability (m k : ℕ) : ℝ :=
  (Nat.card {σ : Equiv.Perm (Fin m) // permutationComponentCount m σ=k}:ℝ) /
    (Nat.card (Equiv.Perm (Fin m)):ℝ)

/-- Actual nonzero conditioning event in the original uniform PMF.
Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingCyclicProbability_pos (n m : ℕ) (hm : 0<m) (hmn : m≤n) :
    0<mappingCyclicProbability n m := by
  rw [mappingCyclicProbability_formula n m hm hmn]
  have hp : 0<n.descFactorial m := Nat.descFactorial_pos.mpr hmn
  have hn : 0<n := hm.trans_le hmn
  positivity

/-- Exact conditional law for every possible integer component count.
Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingConditionalComponent_law (n m k : ℕ) (hm : 0<m) (hmn : m≤n) :
    mappingConditionalComponentProbability n m k = permutationComponentProbability m k := by
  have hpos := mappingCyclicProbability_pos n m hm hmn
  rw [mappingCyclicProbability_card] at hpos
  have hc : mappingCyclicEventCount n m≠0 := by intro h; rw [h,Nat.cast_zero,zero_div] at hpos; exact (lt_irrefl _) hpos
  have hcount := mappingCyclicEventCount_forest n m
  have hforest : rootedForestCount n m≠0 := by intro h; rw [h,zero_mul] at hcount; exact hc hcount
  have hforest' : (Nat.card (RootedForestWithK (Fin n) m):ℝ)≠0 := by
    exact Nat.cast_ne_zero.mpr hforest
  have hperm : (Nat.card (Equiv.Perm (Fin m)):ℝ)≠0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    positivity
  rw [mappingConditionalComponentProbability,permutationComponentProbability,
    Nat.card_congr (mappingJointComponentEquiv n m k),Nat.card_congr (mappingCyclicEventEquiv n m),
    Nat.card_prod,Nat.card_prod,Nat.cast_mul,Nat.cast_mul]
  field_simp

/-- The joint event is the same actual function sample, not an invented
distribution. Its nested subtype is precisely the joint-event subtype.
Math Workspace anchor: h-bffd2045e10c2e83 -/
def mappingJointSubtypeEquiv (n m k : ℕ) :
    {f : MappingCyclicEvent n m // mappingComponentCount n f.val=k} ≃
      {f : Fin n → Fin n // mappingCyclicCount n f=m ∧ mappingComponentCount n f=k} where
  toFun f := ⟨f.val.val, f.val.property, f.property⟩
  invFun f := ⟨⟨f.val,f.property.1⟩,f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The conditional ratio is exactly the conditional probability under the
original uniform function PMF.
Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem mappingConditionalComponent_actual (n m k : ℕ) (hm : 0<m) (hmn : m≤n) :
    mappingConditionalComponentProbability n m k =
      ((mappingUniformPMF n).toOuterMeasure
        {f | mappingCyclicCount n f=m ∧ mappingComponentCount n f=k}).toReal /
      mappingCyclicProbability n m := by
  letI : Nonempty (Fin n → Fin n) := ⟨id⟩
  have hn : 0<n := hm.trans_le hmn
  have hp := mappingCyclicProbability_pos n m hm hmn
  rw [mappingCyclicProbability_card] at hp
  have hc : (mappingCyclicEventCount n m:ℝ)≠0 := by
    intro h
    rw [h,zero_div] at hp
    exact (lt_irrefl _) hp
  rw [mappingConditionalComponentProbability, Nat.card_congr (mappingJointSubtypeEquiv n m k),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    mappingCyclicProbability_card, mappingUniformPMF, PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    mappingSampleSpace_card, Nat.cast_pow]
  change _ / (mappingCyclicEventCount n m:ℝ) = _
  have hn' : (n:ℝ)^n≠0 := by positivity
  field_simp
  exact_mod_cast (Fintype.card_congr (Equiv.refl {f : Fin n → Fin n // mappingCyclicCount n f=m ∧ mappingComponentCount n f=k}))

/-- The other side is the actual uniform permutation PMF.
Math Workspace anchor: h-bffd2045e10c2e83 -/
theorem permutationComponent_actual (m k : ℕ) :
    permutationComponentProbability m k =
      ((PMF.uniformOfFintype (Equiv.Perm (Fin m))).toOuterMeasure
        {σ | permutationComponentCount m σ=k}).toReal := by
  rw [permutationComponentProbability, PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  congr 1

end
end MathLibrary.AnalyticCombinatorics
