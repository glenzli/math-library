import MathLibrary.AnalyticCombinatorics.PruferDegrees
import MathLibrary.AnalyticCombinatorics.RootedForestDegree

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def FixedRootForest {V : Type} (R : Finset V) :=
  {A : RootedForest V // A.val.2 = R}

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def fixedRootForestCount {V : Type} (R : Finset V) : ℕ :=
  Nat.card (FixedRootForest R)

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def rootedForestRelabelForward {U V : Type} (e : U ≃ V) (A : RootedForest U) :
    RootedForest V := by
  let G := A.val.1.comap e.symm
  let φ : G ≃g A.val.1 := SimpleGraph.Iso.comap e.symm A.val.1
  refine ⟨(G,A.val.2.map e.toEmbedding),φ.isAcyclic_iff.mpr A.property.1,?_,?_⟩
  · intro a ha b hb hab
    obtain ⟨a',ha',he⟩ := Finset.mem_map.mp ha
    obtain ⟨b',hb',he'⟩ := Finset.mem_map.mp hb
    have h := A.property.2.1 a' ha' b' hb' (by
      have h' := hab.map φ.toHom
      change A.val.1.Reachable (e.symm a) (e.symm b) at h'
      simpa [←he,←he'] using h')
    simp [←he,←he',h]
  · intro C
    change G.ConnectedComponent at C
    obtain ⟨v,rfl⟩ := C.exists_rep
    obtain ⟨u,hu,h⟩ := A.property.2.2 (A.val.1.connectedComponentMk (e.symm v))
    refine ⟨e u,Finset.mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
    apply (ConnectedComponent.mem_supp_iff _ _).mpr
    apply ConnectedComponent.sound
    have hr := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h)
    have hg := hr.map φ.symm.toHom
    change G.Reachable (e u) (e (e.symm v)) at hg
    simpa using hg

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def rootedForestRelabel {U V : Type} (e : U ≃ V) : RootedForest U ≃ RootedForest V where
  toFun := rootedForestRelabelForward e
  invFun := rootedForestRelabelForward e.symm
  left_inv A := by
    apply Subtype.ext
    apply Prod.ext
    · ext a b
      change A.val.1.Adj (e.symm (e a)) (e.symm (e b)) ↔ _
      simp
    · ext a
      simp [rootedForestRelabelForward]
  right_inv A := by
    apply Subtype.ext
    apply Prod.ext
    · ext a b
      change A.val.1.Adj (e (e.symm a)) (e (e.symm b)) ↔ _
      simp
    · ext a
      simp [rootedForestRelabelForward]

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem rootedForestRelabel_roots {U V : Type} (e : U ≃ V) (A : RootedForest U) :
    (rootedForestRelabel e A).val.2 = A.val.2.map e.toEmbedding := rfl

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def fixedRootForestRelabel {U V : Type} (e : U ≃ V) (R : Finset U) (S : Finset V)
    (h : R.map e.toEmbedding = S) : FixedRootForest R ≃ FixedRootForest S :=
  Equiv.subtypeEquiv (rootedForestRelabel e) (by
    intro A
    rw [rootedForestRelabel_roots,←h,Finset.map_inj])

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem rootSets_same_card_perm {V : Type} [Fintype V] [DecidableEq V]
    (R S : Finset V) (h : R.card=S.card) : ∃ e : V ≃ V, R.map e.toEmbedding=S := by
  let a : R ≃ S := Finset.equivOfCardEq h
  let b : {x : V // x∉R} ≃ {x : V // x∉S} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_coe,h])
  let e := (Equiv.sumCompl (·∈R)).symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl (·∈S)))
  have he (v : V) : v∈R ↔ e v∈S := by
    by_cases hv : v∈R
    · have h' : e v = (a ⟨v,hv⟩).val := by simp [e,Equiv.sumCompl_symm_apply_of_pos hv]
      simp [h',hv,(a ⟨v,hv⟩).property]
    · have h' : e v = (b ⟨v,hv⟩).val := by simp [e,Equiv.sumCompl_symm_apply_of_neg hv]
      simp [h',hv,(b ⟨v,hv⟩).property]
  refine ⟨e,?_⟩
  ext v
  constructor
  · rintro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    exact (he u).mp hu
  · intro hv
    refine Finset.mem_map.mpr ⟨e.symm v,(he _).mpr (by simpa using hv),e.apply_symm_apply v⟩

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem fixedRootForestCount_equal {V : Type} [Fintype V] [DecidableEq V]
    (R S : Finset V) (h : R.card=S.card) :
    fixedRootForestCount R = fixedRootForestCount S := by
  obtain ⟨e,he⟩ := rootSets_same_card_perm R S h
  exact Nat.card_congr (fixedRootForestRelabel e R S he)

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def RootSets (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :=
  ↥((univ : Finset V).powersetCard k)

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def rootSetFiberEquiv {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) :
    RootedForestWithK V k ≃ (Σ R : RootSets V k, FixedRootForest R.val) where
  toFun A := ⟨⟨A.val.val.2,mem_powersetCard.mpr ⟨subset_univ _,by
    rw [←rootedForest_components_card A.val,A.property]⟩⟩,⟨A.val,rfl⟩⟩
  invFun D := ⟨D.2.val,by
    rw [rootedForest_components_card,D.2.property]
    exact (mem_powersetCard.mp D.1.property).2⟩
  left_inv A := rfl
  right_inv := by
    rintro ⟨⟨R,hR⟩,⟨A,hA⟩⟩
    change A.val.2 = R at hA
    subst R
    rfl

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem rootSetFiber_count (n : ℕ) (R : Finset (Fin n)) :
    rootedForestCount n R.card = n.choose R.card * fixedRootForestCount R := by
  classical
  letI : Finite (RootedForest (Fin n)) := by
    unfold RootedForest
    infer_instance
  letI : Fintype (RootedForest (Fin n)) := Fintype.ofFinite _
  letI : Fintype (RootedForestWithK (Fin n) R.card) := by
    unfold RootedForestWithK
    exact Fintype.ofFinite _
  letI : Fintype (RootSets (Fin n) R.card) := inferInstanceAs (Fintype ↥((univ : Finset (Fin n)).powersetCard R.card))
  letI (S : RootSets (Fin n) R.card) : Fintype (FixedRootForest S.val) := by
    unfold FixedRootForest
    exact Fintype.ofFinite _
  unfold rootedForestCount
  rw [Nat.card_congr (rootSetFiberEquiv R.card),Nat.card_eq_fintype_card,Fintype.card_sigma]
  have h (S : RootSets (Fin n) R.card) : Fintype.card (FixedRootForest S.val) = fixedRootForestCount R := by
    rw [←Nat.card_eq_fintype_card]
    exact fixedRootForestCount_equal _ _ (mem_powersetCard.mp S.property).2
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  congr 1
  change Fintype.card ↥((univ : Finset (Fin n)).powersetCard R.card) = _
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def fixedRootAddedTreeEquiv (n : ℕ) (R : Finset (Fin n)) :
    FixedRootForest R ≃
    {G : LabelledTree (Fin (n+1)) //
      rootNeighbors G.val 0 = R.map (finSuccAboveEquiv (0 : Fin (n+1))).toEmbedding} :=
  (fixedRootForestRelabel (finSuccAboveEquiv (0 : Fin (n+1))) R _ rfl).trans
    (Equiv.subtypeEquivOfSubtype (labelledTree_rootForestEquiv (0 : Fin (n+1)))).symm


/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def OccurrenceFunctions (m n k : ℕ) (r : Fin (n+1)) :=
  { f : Fin m → Fin (n+1) // (univ.filter (fun i => f i=r)).card=k }

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem occurrenceData_ext {m n k : ℕ} {r : Fin (n+1)}
    (p q : Σ S : RootSets (Fin m) k, (↥(S.valᶜ : Finset (Fin m)) → AwayFromRoot r))
    (h : p.1=q.1)
    (hf : ∀ (i : Fin m) (hp : i∈(p.1.valᶜ : Finset (Fin m)))
      (hq : i∈(q.1.valᶜ : Finset (Fin m))), (p.2 ⟨i,hp⟩).val=(q.2 ⟨i,hq⟩).val) :
    p=q := by
  rcases p with ⟨S,f⟩
  rcases q with ⟨T,g⟩
  change S=T at h
  subst T
  congr 1
  funext i
  apply Subtype.ext
  exact hf i.val i.property i.property

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def occurrenceFunctionsEquiv (m n k : ℕ) (r : Fin (n+1)) :
    OccurrenceFunctions m n k r ≃
      (Σ S : RootSets (Fin m) k, (↥(S.valᶜ : Finset (Fin m)) → AwayFromRoot r)) :=
  Equiv.ofBijective (fun f => ⟨⟨univ.filter (fun i => f.val i=r),
    mem_powersetCard.mpr ⟨subset_univ _,f.property⟩⟩,fun i => ⟨f.val i.val,by
      have h := i.property
      simpa using h⟩⟩) (by
    constructor
    · intro f g h
      have hs := congrArg Sigma.fst h
      have hS : univ.filter (fun i => f.val i=r) = univ.filter (fun i => g.val i=r) :=
        congrArg Subtype.val hs
      apply Subtype.ext
      funext i
      by_cases hi : f.val i=r
      · have hg : g.val i=r := by
          have hmem : i∈univ.filter (fun i => f.val i=r) := by simp [hi]
          rw [hS] at hmem
          simpa using hmem
        exact hi.trans hg.symm
      · have hif : i∈(univ.filter (fun i => f.val i=r))ᶜ := by simp [hi]
        have hig : i∈(univ.filter (fun i => g.val i=r))ᶜ := by rwa [←hS]
        let hf (j : Fin m) (p : Σ S : RootSets (Fin m) k,
            (↥(S.valᶜ : Finset (Fin m)) → AwayFromRoot r)) :=
          if hj : j∈(p.1.valᶜ : Finset (Fin m)) then (p.2 ⟨j,hj⟩).val else r
        have hh := congrArg (hf i) h
        have hg : g.val i≠r := by simpa using hig
        simpa [hf,hi,hg] using hh
    · rintro ⟨S,g⟩
      let f : Fin m → Fin (n+1) := fun i =>
        if hi : i∈(S.valᶜ : Finset (Fin m)) then (g ⟨i,hi⟩).val else r
      have hS : univ.filter (fun i => f i=r) = S.val := by
        ext i
        simp only [mem_filter,mem_univ,true_and]
        by_cases hi : i∈S.val
        · simp [f,hi]
        · have hh : i∈(S.valᶜ : Finset (Fin m)) := by simpa using hi
          have hne := (g ⟨i,hh⟩).property
          rw [show f i=(g ⟨i,hh⟩).val by simp only [f,dif_pos hh]]
          simp [hne,hi]
      refine ⟨⟨f,by rw [hS]; exact (mem_powersetCard.mp S.property).2⟩,?_⟩
      have hfst : (⟨univ.filter (fun i => f i=r),
          mem_powersetCard.mpr ⟨subset_univ _,by rw [hS]; exact (mem_powersetCard.mp S.property).2⟩⟩ :
          RootSets (Fin m) k)=S := Subtype.ext hS
      apply occurrenceData_ext _ _ hfst
      intro i hp hq
      change f i=(g ⟨i,hq⟩).val
      simp only [f,dif_pos hq])

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem occurrenceFunctions_count (m n k : ℕ) (r : Fin (n+1)) :
    Nat.card (OccurrenceFunctions m n k r) = m.choose k * n^(m-k) := by
  classical
  letI : Fintype (RootSets (Fin m) k) := inferInstanceAs (Fintype ↥((univ : Finset (Fin m)).powersetCard k))
  letI : Fintype (AwayFromRoot r) := inferInstanceAs (Fintype {v : Fin (n+1) // v≠r})
  rw [Nat.card_congr (occurrenceFunctionsEquiv m n k r),Nat.card_eq_fintype_card,Fintype.card_sigma]
  have h (S : RootSets (Fin m) k) : Fintype.card (↥(S.valᶜ : Finset (Fin m)) → AwayFromRoot r) =
      n^(m-k) := by
    rw [Fintype.card_fun,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,
      (mem_powersetCard.mp S.property).2]
    congr 1
    exact (Fintype.card_congr (finSuccAboveEquiv r)).symm.trans (Fintype.card_fin n)
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  congr 1
  change Fintype.card ↥((univ : Finset (Fin m)).powersetCard k) = _
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem rootNeighbors_card_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    (rootNeighbors G r).card = G.degree r := by
  let e : AwayFromRoot r ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have h : (rootNeighbors G r).map e=G.neighborFinset r := by
    ext v
    constructor
    · rintro hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
      exact (mem_neighborFinset G r _).mpr ((mem_rootNeighbors G r u).mp hu)
    · intro hv
      have ha := (mem_neighborFinset G r v).mp hv
      exact Finset.mem_map.mpr ⟨⟨v,ha.ne.symm⟩,(mem_rootNeighbors G r _).mpr ha,rfl⟩
  rw [←card_neighborFinset_eq_degree,←h,card_map]

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem pruferBijection_rootOccurrences (n : ℕ) (hn : 0<n)
    (G : LabelledTree (Fin (n+1))) (r : Fin (n+1)) :
    (univ.filter (fun i => pruferBijection (n+1) (by omega) G i=r)).card =
      G.val.degree r-1 := by
  let v : List.Vector (Fin (n+1)) (n+1-2) :=
    ⟨pruferCode (n+1) (by omega) G,pruferCode_length (n+1) (by omega) G⟩
  rw [←pruferCode_occurrence (n+1) (by omega) G r]
  exact Fin.card_filter_univ_eq_vector_get_eq_count r v

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def RootDegreeAt (n k : ℕ) (r : Fin (n+1)) :=
  {G : LabelledTree (Fin (n+1)) // G.val.degree r = k}

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def rootDegreeOccurrenceEquiv (n k : ℕ) (hn : 0<n) (hk : 0<k) (r : Fin (n+1)) :
    RootDegreeAt n k r ≃ OccurrenceFunctions (n+1-2) n (k-1) r :=
  Equiv.subtypeEquiv (pruferBijection (n+1) (by omega)) (by
    intro G
    rw [pruferBijection_rootOccurrences n hn]
    have hp := prufer_actualDegree_pos (n+1) (by omega) G r
    omega)

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem rootDegreeAt_count (n k : ℕ) (hn : 0<n) (hk : 0<k) (hkn : k≤n)
    (r : Fin (n+1)) :
    Nat.card (RootDegreeAt n k r)= (n-1).choose (k-1)*n^(n-k) := by
  rw [Nat.card_congr (rootDegreeOccurrenceEquiv n k hn hk r),occurrenceFunctions_count]
  rw [show n+1-2=n-1 by omega,show n-1-(k-1)=n-k by omega]

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
def forestKRootDegreeEquiv (n k : ℕ) :
    RootedForestWithK (Fin n) k ≃ RootDegreeAt n k 0 :=
  (Equiv.subtypeEquiv (q:=fun A : RootedForest (AwayFromRoot (0 : Fin (n+1))) =>
    Nat.card A.val.1.ConnectedComponent=k) (rootedForestRelabel (finSuccAboveEquiv (0 : Fin (n+1)))) (by
    intro A
    change Nat.card A.val.1.ConnectedComponent=k ↔
      Nat.card (rootedForestRelabel (finSuccAboveEquiv (0 : Fin (n+1))) A).val.1.ConnectedComponent=k
    rw [rootedForest_components_card,rootedForest_components_card,rootedForestRelabel_roots,card_map])).trans
      ((Equiv.subtypeEquiv (q:=fun A : RootedForest (AwayFromRoot (0 : Fin (n+1))) =>
        Nat.card A.val.1.ConnectedComponent=k) (labelledTree_rootForestEquiv (0 : Fin (n+1))) (by
        intro G
        change G.val.degree 0=k ↔ Nat.card (labelledTree_rootForestEquiv (0 : Fin (n+1)) G).val.1.ConnectedComponent=k
        rw [rootedForest_components_card]
        change G.val.degree 0 = k ↔ (rootNeighbors G.val 0).card=k
        rw [rootNeighbors_card_degree])).symm)

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem rootSetFiber_prufer_total (n k : ℕ) (hk : 0<k) (hkn : k≤n) :
    rootedForestCount n k = (n-1).choose (k-1)*n^(n-k) :=
  (Nat.card_congr (forestKRootDegreeEquiv n k)).trans
    (rootDegreeAt_count n k (hk.trans_le hkn) hk hkn 0)

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem fixedRootForest_exact_division (n : ℕ) (R : Finset (Fin n)) (hR : R.Nonempty) :
    fixedRootForestCount R = ((n-1).choose (R.card-1)*n^(n-R.card))/(n.choose R.card) := by
  have hk : 0<R.card := card_pos.mpr hR
  have hkn : R.card≤n := by simpa using card_le_univ R
  rw [←rootSetFiber_prufer_total n R.card hk hkn,rootSetFiber_count n R,
    Nat.mul_div_cancel_left _ (Nat.choose_pos hkn)]

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem fixedRootForest_formula (n : ℕ) (R : Finset (Fin n)) (hR : R.Nonempty) :
    (fixedRootForestCount R : ℚ) = (R.card:ℚ)/(n:ℚ)*(n:ℚ)^(n-R.card) := by
  have hk : 0<R.card := card_pos.mpr hR
  have hkn : R.card≤n := by simpa using card_le_univ R
  have hc : n.choose R.card≠0 := Nat.ne_of_gt (Nat.choose_pos hkn)
  have hn : 0<n := hk.trans_le hkn
  have he := rootSetFiber_count n R
  rw [rootSetFiber_prufer_total n R.card hk hkn] at he
  have heq : ((n-1).choose (R.card-1):ℚ)*(n:ℚ)^(n-R.card) =
      (n.choose R.card:ℚ)*(fixedRootForestCount R:ℚ) := by exact_mod_cast he
  have hc' : (n:ℚ)*((n-1).choose (R.card-1):ℚ) = (n.choose R.card:ℚ)*(R.card:ℚ) := by
    exact_mod_cast (show n*(n-1).choose (R.card-1)=n.choose R.card*R.card by
      simpa only [show n-1+1=n by omega,show R.card-1+1=R.card by omega] using
        Nat.add_one_mul_choose_eq (n-1) (R.card-1))
  apply mul_left_cancel₀ (show (n.choose R.card:ℚ)≠0 by exact_mod_cast hc)
  rw [←heq]
  apply mul_left_cancel₀ (show (n:ℚ)≠0 by exact_mod_cast (Nat.ne_of_gt hn))
  calc
    _ = ((n:ℚ)*((n-1).choose (R.card-1):ℚ))*(n:ℚ)^(n-R.card) := by ring
    _ = ((n.choose R.card:ℚ)*(R.card:ℚ))*(n:ℚ)^(n-R.card) := by rw [hc']
    _ = _ := by field_simp

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem fixedRootForest_all_roots_empty (n : ℕ) (A : FixedRootForest (univ : Finset (Fin n))) :
    A.val.val.1 = ⊥ := by
  apply le_antisymm _ bot_le
  intro a b hab
  exfalso
  have ha : a∈A.val.val.2 := by rw [A.property]; exact mem_univ _
  have hb : b∈A.val.val.2 := by rw [A.property]; exact mem_univ _
  exact hab.ne (A.val.property.2.1 _ ha _ hb hab.reachable)

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem fixedRootForest_all_roots_count (n : ℕ) (hn : 0<n) :
    fixedRootForestCount (univ : Finset (Fin n)) = 1 := by
  have h := fixedRootForest_formula n (univ : Finset (Fin n)) (by
    rw [←card_pos,card_univ,Fintype.card_fin]; exact hn)
  simp [div_self (show (n:ℚ)≠0 by exact_mod_cast Nat.ne_of_gt hn)] at h
  exact_mod_cast h

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem fixedRootForest_singleton_count :
    fixedRootForestCount (univ : Finset (Fin 1))=1 :=
  fixedRootForest_all_roots_count 1 (by decide)

/-- Math Workspace anchor: h-ff3c568ea2778a27 -/
theorem fixedRootForest_singleton_added_tree (G : LabelledTree (Fin 2)) :
    G.val.Adj 0 1 ∧ pruferCode 2 (by decide) G=[] := by
  have hp := prufer_actualDegree_pos 2 (by decide) G (0 : Fin 2)
  have hne : (G.val.neighborFinset 0).Nonempty := by
    rw [←card_pos,card_neighborFinset_eq_degree]; exact hp
  obtain ⟨x,hx⟩ := hne
  have ha := (mem_neighborFinset G.val 0 x).mp hx
  constructor
  · fin_cases x
    · exact (ha.ne rfl).elim
    · exact ha
  · exact List.length_eq_zero_iff.mp (by simpa using pruferCode_length 2 (by decide) G)

end
end MathLibrary.AnalyticCombinatorics
