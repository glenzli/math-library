import MathLibrary.UniversalAlgebra.CongruenceCounterexamples

namespace MathLibrary.UniversalAlgebra.FiniteChainCongruence

open FirstOrder CongruenceCounterexamples
attribute [local instance] latticeStructure coordinate_structure

local instance (priority := 2000) chainProductStructure (m : ℕ) :
    latticeLanguage.Structure (Fin m → Fin 2) :=
  coordinate_structure (L:=latticeLanguage) (fun _ : Fin m => Fin 2)

variable {n : ℕ}

local notation "Con" n => AlgebraCongruence (interpretedFinitaryOperations latticeLanguage (Fin (n+1)))

/-- Math Workspace anchor: h-5bd46d3707cca928 cutMap. -/
def cutMap (j : Fin n) (x : Fin (n+1)) : Fin 2 :=
  if x.val ≤ j.val then 0 else 1

/-- Math Workspace anchor: h-5bd46d3707cca928 cutMap_monotone. -/
theorem cutMap_monotone (j : Fin n) : Monotone (cutMap j) := by
  intro x y h
  change x.val ≤ y.val at h
  unfold cutMap
  split <;> split <;> simp_all
  all_goals omega

/-- Math Workspace anchor: h-5bd46d3707cca928 monotone_chain_preserves_inf. -/
theorem monotone_chain_preserves_inf {A B : Type*} [LinearOrder A] [LinearOrder B]
    (f : A → B) (hf : Monotone f) (x y : A) : f (x ⊓ y) = f x ⊓ f y := by
  rcases le_total x y with h|h
  · rw [inf_eq_left.mpr h,inf_eq_left.mpr (hf h)]
  · rw [inf_eq_right.mpr h,inf_eq_right.mpr (hf h)]

/-- Math Workspace anchor: h-5bd46d3707cca928 monotone_chain_preserves_sup. -/
theorem monotone_chain_preserves_sup {A B : Type*} [LinearOrder A] [LinearOrder B]
    (f : A → B) (hf : Monotone f) (x y : A) : f (x ⊔ y) = f x ⊔ f y := by
  rcases le_total x y with h|h
  · rw [sup_eq_right.mpr h,sup_eq_right.mpr (hf h)]
  · rw [sup_eq_left.mpr h,sup_eq_left.mpr (hf h)]

/-- Math Workspace anchor: h-5bd46d3707cca928 cutHom. -/
def cutHom (j : Fin n) : Fin (n+1) →[latticeLanguage] Fin 2 where
  toFun := cutMap j
  map_fun' := by
    intro k f x
    cases f with
    | meet => exact monotone_chain_preserves_inf _ (cutMap_monotone j) _ _
    | join => exact monotone_chain_preserves_sup _ (cutMap_monotone j) _ _
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-5bd46d3707cca928 cut_hom_lo. -/
theorem cut_hom_lo (j : Fin n) : cutHom j j.castSucc = 0 := by
  change (if j.val ≤ j.val then 0 else 1) = _
  simp

/-- Math Workspace anchor: h-5bd46d3707cca928 cut_hom_hi. -/
theorem cut_hom_hi (j : Fin n) : cutHom j j.succ = 1 := by
  change (if j.val+1 ≤ j.val then 0 else 1) = _
  simp

/-- Math Workspace anchor: h-5bd46d3707cca928 cut_hom_surjective. -/
theorem cut_hom_surjective (j : Fin n) : Function.Surjective (cutHom j) := by
  intro x
  fin_cases x
  · exact ⟨j.castSucc,cut_hom_lo j⟩
  · exact ⟨j.succ,cut_hom_hi j⟩

/-- Math Workspace anchor: h-5bd46d3707cca928 chain_congruence_convex. -/
theorem chain_congruence_convex (C : Con n) {x y z : Fin (n+1)}
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : C.val.r x z) :
    C.val.r x y ∧ C.val.r y z := by
  have h := C.property.compatible 2
    (Language.Structure.funMap (L:=latticeLanguage) LatticeSymbol.join)
    ⟨LatticeSymbol.join,rfl⟩ ![x,y] ![z,y] (by
      intro i
      fin_cases i
      · exact hxz
      · exact C.val.refl' y)
  change C.val.r (x ⊔ y) (z ⊔ y) at h
  rw [sup_eq_right.mpr hxy,sup_eq_left.mpr hyz] at h
  exact ⟨C.val.trans' hxz (C.val.symm' h),h⟩

/-- Math Workspace anchor: h-5bd46d3707cca928 interval_steps_give_relation. -/
theorem interval_steps_give_relation (C : Setoid (Fin (n+1))) (x y : Fin (n+1)) (hxy : x ≤ y)
    (h : ∀ j : Fin n, x ≤ j.castSucc → j.succ ≤ y → C.r j.castSucc j.succ) :
    C.r x y := by
  have hchain : ∀ k : ℕ, ∀ hk : x.val+k ≤ y.val,
      C.r x ⟨x.val+k,by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact C.refl' x
    | succ k ih =>
      intro hk
      let j : Fin n := ⟨x.val+k,by omega⟩
      have h1 : x ≤ j.castSucc := by
        change x.val ≤ x.val+k
        omega
      have h2 : j.succ ≤ y := by
        change x.val+k+1 ≤ y.val
        omega
      have hi := ih (by omega)
      have hj := h j h1 h2
      exact C.trans' hi hj
  have hx : x.val ≤ y.val := hxy
  have hk : x.val+(y.val-x.val) ≤ y.val := by omega
  have hr := hchain (y.val-x.val) hk
  have he : (⟨x.val+(y.val-x.val),by omega⟩ : Fin (n+1)) = y := by
    apply Fin.ext
    change x.val+(y.val-x.val) = y.val
    omega
  rw [he] at hr
  exact hr

/-- Math Workspace anchor: h-5bd46d3707cca928 mergedCuts. -/
def mergedCuts (C : Con n) : Set (Fin n) := {j | C.val.r j.castSucc j.succ}

/-- Math Workspace anchor: h-5bd46d3707cca928 cutCongruence. -/
def cutCongruence (U : Set (Fin n)) : Con n :=
  sInf (Set.range (fun j : {j : Fin n // j ∉ U} => languageHomKernel (cutHom j.val)))

/-- Math Workspace anchor: h-5bd46d3707cca928 cut_congruence_rel. -/
theorem cut_congruence_rel (U : Set (Fin n)) (x y : Fin (n+1)) :
    (cutCongruence U).val.r x y ↔ ∀ j : Fin n, j ∉ U → cutMap j x = cutMap j y := by
  unfold cutCongruence
  rw [AlgebraCongruence.sInf_rel_iff]
  constructor
  · intro h j hU
    exact h _ ⟨⟨j,hU⟩,rfl⟩
  · intro h C hC
    obtain ⟨j,rfl⟩ := hC
    exact h j.val j.property

/-- Math Workspace anchor: h-5bd46d3707cca928 different_cut_maps_iff. -/
theorem different_cut_maps_iff {j : Fin n} {x y : Fin (n+1)} (hxy : x ≤ y) :
    cutMap j x ≠ cutMap j y ↔ x ≤ j.castSucc ∧ j.succ ≤ y := by
  change x.val≤y.val at hxy
  change (if x.val ≤ j.val then (0:Fin 2) else 1) ≠
    (if y.val ≤ j.val then 0 else 1) ↔ x.val ≤ j.val ∧ j.val+1 ≤ y.val
  split <;> split <;> simp_all
  all_goals omega

/-- Math Workspace anchor: h-5bd46d3707cca928 ConvexClasses. -/
def ConvexClasses (r : Setoid (Fin (n+1))) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → r.r x z → r.r x y ∧ r.r y z

/-- Math Workspace anchor: h-5bd46d3707cca928 convex_setoid_eq_cuts. -/
theorem convex_setoid_eq_cuts (C : Setoid (Fin (n+1))) (hconv : ConvexClasses C) :
    C = (cutCongruence {j | C.r j.castSucc j.succ}).val := by
  ext x y
  have hrel (a b : Fin (n+1)) (hab : a ≤ b) :
      C.r a b ↔ ∀ j : Fin n, j ∉ {j | C.r j.castSucc j.succ} → cutMap j a = cutMap j b := by
    constructor
    · intro hr j hj
      by_contra hne
      have hs := (different_cut_maps_iff hab).1 hne
      have h1 := (hconv a j.castSucc b hs.1 (show j.castSucc ≤ b from le_trans
        (by change j.val ≤ j.val+1; omega) hs.2) hr).2
      have h2 := (hconv j.castSucc j.succ b
        (show j.castSucc ≤ j.succ by change j.val ≤ j.val+1; omega) hs.2 h1).1
      exact hj h2
    · intro h
      apply interval_steps_give_relation C a b hab
      intro j h1 h2
      by_contra hn
      exact ((different_cut_maps_iff hab).2 ⟨h1,h2⟩) (h j hn)
  rw [cut_congruence_rel]
  rcases le_total x y with h|h
  · exact hrel x y h
  · constructor
    · intro hr j hj
      exact ((hrel y x h).1 (C.symm' hr) j hj).symm
    · intro hr
      exact C.symm' ((hrel y x h).2 (fun j hj => (hr j hj).symm))

/-- Math Workspace anchor: h-5bd46d3707cca928 convex_classes_iff_congruence. -/
theorem convex_classes_iff_congruence (r : Setoid (Fin (n+1))) :
    ConvexClasses r ↔ IsLanguageCongruence latticeLanguage r := by
  constructor
  · intro h
    rw [convex_setoid_eq_cuts r h]
    exact (cutCongruence {j | r.r j.castSucc j.succ}).property
  · intro h x y z hxy hyz hxz
    exact chain_congruence_convex (⟨r,h⟩ : Con n) hxy hyz hxz

/-- Math Workspace anchor: h-5bd46d3707cca928 congruence_eq_cut_congruence. -/
theorem congruence_eq_cut_congruence (C : Con n) : C = cutCongruence (mergedCuts C) := by
  apply Subtype.ext
  exact convex_setoid_eq_cuts C.val (fun _ _ _ => chain_congruence_convex C)

/-- Math Workspace anchor: h-5bd46d3707cca928 merged_cuts_cut_congruence. -/
theorem merged_cuts_cut_congruence (U : Set (Fin n)) :
    mergedCuts (cutCongruence U) = U := by
  ext j
  change (cutCongruence U).val.r j.castSucc j.succ ↔ j ∈ U
  rw [cut_congruence_rel]
  constructor
  · intro h
    by_contra hn
    exact ((different_cut_maps_iff (show j.castSucc ≤ j.succ by
      change j.val≤j.val+1; omega)).2 ⟨le_rfl,le_rfl⟩) (h j hn)
  · intro hj k hk
    by_contra hne
    have hh := (different_cut_maps_iff (show j.castSucc ≤ j.succ by change j.val ≤ j.val+1; omega)).1 hne
    have hkj : k = j := by
      apply Fin.ext
      change j.val ≤ k.val ∧ k.val+1 ≤ j.val+1 at hh
      omega
    exact hk (hkj ▸ hj)

/-- Math Workspace anchor: h-5bd46d3707cca928 finiteChainCongruenceCuts. -/
noncomputable def finiteChainCongruenceCuts : (Con n) ≃o Set (Fin n) where
  toFun := mergedCuts
  invFun := cutCongruence
  left_inv C := (congruence_eq_cut_congruence C).symm
  right_inv U := merged_cuts_cut_congruence U
  map_rel_iff' := by
    intro C D
    constructor
    · intro h
      apply (AlgebraCongruence.le_iff _).2
      intro x y hxy
      rw [congruence_eq_cut_congruence D,cut_congruence_rel]
      intro j hj
      have hc := hxy
      rw [congruence_eq_cut_congruence C,cut_congruence_rel] at hc
      exact hc j (fun hj' => hj (h hj'))
    · intro h j hj
      exact (AlgebraCongruence.le_iff _).1 h _ _ hj

/-- Math Workspace anchor: h-5bd46d3707cca928 singleton_cut_congruence_nonzero. -/
theorem singleton_cut_congruence_nonzero (j : Fin n) :
    ⊥ < cutCongruence ({j} : Set (Fin n)) := by
  apply bot_lt_iff_ne_bot.mpr
  intro h
  have hj : j ∈ mergedCuts (cutCongruence ({j} : Set (Fin n))) := by
    rw [merged_cuts_cut_congruence]
    simp
  change (cutCongruence ({j} : Set (Fin n))).val.r j.castSucc j.succ at hj
  rw [h] at hj
  have he := (AlgebraCongruence.bot_rel_iff _ _ _).mp hj
  have hv := congrArg Fin.val he
  change j.val = j.val+1 at hv
  omega

/-- Math Workspace anchor: h-5bd46d3707cca928 distinct_singleton_cut_congruences_meet_bot. -/
theorem distinct_singleton_cut_congruences_meet_bot (i j : Fin n) (hij : i ≠ j) :
    cutCongruence ({i} : Set (Fin n)) ⊓ cutCongruence {j} = ⊥ := by
  apply (finiteChainCongruenceCuts (n:=n)).injective
  rw [OrderIso.map_inf,OrderIso.map_bot]
  change mergedCuts (cutCongruence {i}) ⊓ mergedCuts (cutCongruence {j}) = ∅
  rw [merged_cuts_cut_congruence,merged_cuts_cut_congruence]
  ext k
  simp only [Set.inf_eq_inter,Set.mem_inter_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false]
  constructor
  · rintro ⟨rfl,h⟩
    exact hij h
  · exact False.elim

/-- Math Workspace anchor: h-5bd46d3707cca928 four_chain_not_subdirect_irreducible. -/
theorem four_chain_not_subdirect_irreducible :
    ¬ IsLanguageSubdirectlyIrreducible latticeLanguage (Fin 4) := by
  intro h
  have hL : latticeLanguage.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty Empty)
  obtain ⟨C,hC,hle⟩ := (subdirect_irreducible_iff_has_least_congruence hL).1 h
  have h0 := hle (cutCongruence ({0} : Set (Fin 3))) (singleton_cut_congruence_nonzero (0:Fin 3))
  have h1 := hle (cutCongruence ({1} : Set (Fin 3))) (singleton_cut_congruence_nonzero (1:Fin 3))
  have hb := le_inf h0 h1
  rw [distinct_singleton_cut_congruences_meet_bot (0:Fin 3) 1 (by decide)] at hb
  exact hC.not_ge hb

/-- Math Workspace anchor: h-5bd46d3707cca928 allCutEmbedding. -/
def allCutEmbedding (n : ℕ) : Fin (n+1) →[latticeLanguage] (Fin n → Fin 2) :=
  familyProductHom (fun j => cutHom j)

/-- Math Workspace anchor: h-5bd46d3707cca928 all_cut_embedding_injective. -/
theorem all_cut_embedding_injective (n : ℕ) : Function.Injective (allCutEmbedding n) := by
  intro x y h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · let j : Fin n := ⟨x.val,by have hx := y.isLt; change x.val<y.val at hlt; omega⟩
    have hxy : x ≤ y := hlt.le
    have hh := (different_cut_maps_iff hxy).2 (show x ≤ j.castSucc ∧ j.succ ≤ y from
      ⟨by change x.val ≤ x.val; omega,by change x.val+1 ≤ y.val; change x.val<y.val at hlt; omega⟩)
    exact hh (congrFun h j)
  · let j : Fin n := ⟨y.val,by have hy := x.isLt; change y.val<x.val at hlt; omega⟩
    have hyx : y ≤ x := hlt.le
    have hh := (different_cut_maps_iff hyx).2 (show y ≤ j.castSucc ∧ j.succ ≤ x from
      ⟨by change y.val ≤ y.val; omega,by change y.val+1 ≤ x.val; change y.val<x.val at hlt; omega⟩)
    exact hh (congrFun h.symm j)

/-- Math Workspace anchor: h-5bd46d3707cca928 all_cut_embedding_subdirect. -/
theorem all_cut_embedding_subdirect (n : ℕ) :
    Function.Injective (allCutEmbedding n) ∧
      ∀ j : Fin n, Function.Surjective (productCoordinateHom (allCutEmbedding n) j) :=
  ⟨all_cut_embedding_injective n,fun j => cut_hom_surjective j⟩

/-- Math Workspace anchor: h-5bd46d3707cca928 four_chain_embedding_values. -/
theorem four_chain_embedding_values :
    allCutEmbedding 3 0 = ![0,0,0] ∧
    allCutEmbedding 3 1 = ![1,0,0] ∧
    allCutEmbedding 3 2 = ![1,1,0] ∧
    allCutEmbedding 3 3 = ![1,1,1] := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- Math Workspace anchor: h-5bd46d3707cca928 hom_between_chains_monotone. -/
theorem hom_between_chains_monotone {n m : ℕ}
    (f : Fin (n+1) →[latticeLanguage] Fin (m+1)) : Monotone f := by
  intro x y h
  have he := f.map_fun' LatticeSymbol.meet ![x,y]
  change f (x ⊓ y) = f x ⊓ f y at he
  rw [inf_eq_left.mpr h] at he
  exact inf_eq_left.mp he.symm

/-- Math Workspace anchor: h-5bd46d3707cca928 binary_monotone_differs_at_most_one_cut. -/
theorem binary_monotone_differs_at_most_one_cut {n : ℕ} (f : Fin (n+1) → Fin 2)
    (hf : Monotone f) {i j : Fin n}
    (hi : f i.castSucc ≠ f i.succ) (hj : f j.castSucc ≠ f j.succ) : i = j := by
  have hcut (k : Fin n) (hk : f k.castSucc ≠ f k.succ) :
      (f k.castSucc).val = 0 ∧ (f k.succ).val = 1 := by
    have hl : k.castSucc ≤ k.succ := by change k.val ≤ k.val+1; omega
    have hh := lt_of_le_of_ne (hf hl) hk
    change (f k.castSucc).val < (f k.succ).val at hh
    have h0 := (f k.castSucc).isLt
    have h1 := (f k.succ).isLt
    omega
  have hai := hcut i hi
  have haj := hcut j hj
  rcases lt_trichotomy i j with h|rfl|h
  · have hmid : i.succ ≤ j.castSucc := by
      change i.val+1 ≤ j.val
      change i.val < j.val at h
      omega
    have he := hf hmid
    change (f i.succ).val ≤ (f j.castSucc).val at he
    omega
  · rfl
  · have hmid : j.succ ≤ i.castSucc := by
      change j.val+1 ≤ i.val
      change j.val < i.val at h
      omega
    have he := hf hmid
    change (f j.succ).val ≤ (f i.castSucc).val at he
    omega

/-- Math Workspace anchor: h-5bd46d3707cca928 chain_binary_embedding_lower_bound. -/
theorem chain_binary_embedding_lower_bound {n m : ℕ}
    (f : Fin (n+1) →[latticeLanguage] (Fin m → Fin 2)) (hf : Function.Injective f) :
    n ≤ m := by
  classical
  have hcut : ∀ j : Fin n, ∃ i : Fin m, f j.castSucc i ≠ f j.succ i := by
    intro j
    by_contra! h
    have he := hf (funext h)
    have hv := congrArg Fin.val he
    change j.val = j.val+1 at hv
    omega
  choose pick hpick using hcut
  have hinj : Function.Injective pick := by
    intro i j hij
    let g := productCoordinateHom f (pick i)
    have hg : Monotone g := hom_between_chains_monotone g
    have hi : g i.castSucc ≠ g i.succ := hpick i
    have hj : g j.castSucc ≠ g j.succ := by
      change f j.castSucc (pick i) ≠ f j.succ (pick i)
      rw [hij]
      exact hpick j
    exact binary_monotone_differs_at_most_one_cut g hg hi hj
  simpa using Fintype.card_le_of_injective pick hinj

/-- Math Workspace anchor: h-5bd46d3707cca928 no_four_chain_embedding_two_binary_factors. -/
theorem no_four_chain_embedding_two_binary_factors :
    ¬ ∃ f : Fin 4 →[latticeLanguage] (Fin 2 → Fin 2), Function.Injective f := by
  rintro ⟨f,h⟩
  have h' : 3 ≤ 2 := chain_binary_embedding_lower_bound (n:=3) (m:=2) f h
  omega

end MathLibrary.UniversalAlgebra.FiniteChainCongruence
