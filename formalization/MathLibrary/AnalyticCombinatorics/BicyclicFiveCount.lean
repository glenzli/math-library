import MathLibrary.AnalyticCombinatorics.BicyclicKernelMinimal

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph PowerSeries
open scoped Classical
noncomputable section

/-- Actual five-label, six-edge simple graphs. Math Workspace anchor: h-dcb078e79ed35786 -/
def FiveSixEdgeGraph := {G : SimpleGraph (Fin 5) // Nat.card G.edgeSet=6}

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
def FiveSixEdgeSubset := ↥((⊤ : SimpleGraph (Fin 5)).edgeFinset.powersetCard 6)

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem completeFive_edge_count : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card=10 := by
  rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  decide

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveFromSubset_edges (S : FiveSixEdgeSubset) :
    (fromEdgeSet (↑S.val : Set (Sym2 (Fin 5)))).edgeFinset=S.val := by
  ext e
  rw [mem_edgeFinset,edgeSet_fromEdgeSet]
  simp only [Set.mem_diff,Finset.mem_coe,Sym2.mem_diagSet]
  refine ⟨And.left,fun he=>⟨he,?_⟩⟩
  exact (⊤ : SimpleGraph (Fin 5)).not_isDiag_of_mem_edgeSet
    (mem_edgeFinset.mp ((mem_powersetCard.mp S.prop).1 he))

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
def fiveSixEdgeSubset_equiv : FiveSixEdgeSubset ≃ FiveSixEdgeGraph where
  toFun S := ⟨fromEdgeSet (↑S.val : Set (Sym2 (Fin 5))),by
    rw [Nat.card_eq_fintype_card,←edgeFinset_card,fiveFromSubset_edges]
    exact (mem_powersetCard.mp S.prop).2⟩
  invFun G := ⟨G.val.edgeFinset,mem_powersetCard.mpr ⟨edgeFinset_mono le_top,by
    rw [edgeFinset_card,←Nat.card_eq_fintype_card,G.prop]⟩⟩
  left_inv S := by
    apply Subtype.ext
    ext e
    simp only [Subtype.coe_mk,mem_edgeFinset,edgeSet_fromEdgeSet,Set.mem_diff,Finset.mem_coe,Sym2.mem_diagSet]
    exact ⟨And.left,fun he=>⟨he,(⊤ : SimpleGraph (Fin 5)).not_isDiag_of_mem_edgeSet
      (mem_edgeFinset.mp ((mem_powersetCard.mp S.prop).1 he))⟩⟩
  right_inv G := by
    apply Subtype.ext
    apply edgeFinset_inj.mp
    exact fiveFromSubset_edges _

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveSixEdgeGraph_count : Nat.card FiveSixEdgeGraph=210 := by
  rw [←Nat.card_congr fiveSixEdgeSubset_equiv]
  unfold FiveSixEdgeSubset
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,completeFive_edge_count]
  decide

/-- The actual two sides of a graph cut without crossing edges. The degree
bound on a side follows from inclusion of every neighbor in that side. Math Workspace anchor: h-dcb078e79ed35786 -/
theorem graphCut_degree_bound {V : Type} [Fintype V] (G : SimpleGraph V) (A : Finset V)
    (hcut : ∀ x∈A,∀ y, G.Adj x y→y∈A) (x : V) (hx : x∈A) :
    G.degree x≤A.card-1 := by
  have hsub : G.neighborFinset x⊆A.erase x := by
    intro y hy
    have ha := (mem_neighborFinset G x y).mp hy
    exact mem_erase.mpr ⟨ha.ne.symm,hcut x hx y ha⟩
  rw [←card_neighborFinset_eq_degree,←card_erase_of_mem hx]
  exact card_le_card hsub

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem graphCut_complement_closed {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V)
    (hcut : ∀ x∈A,∀ y, G.Adj x y→y∈A) :
    ∀ x∈Aᶜ,∀ y,G.Adj x y→y∈Aᶜ := by
  intro x hx y hy
  rw [mem_compl] at hx ⊢
  intro hyA
  exact hx (hcut y hyA x hy.symm)

/-- Every nontrivial genuine disconnected cut in a five-vertex six-edge
graph has sizes 1 and 4, using the actual graph degree sum. Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveSixEdgeGraph_cut_sizes (G : FiveSixEdgeGraph) (A : Finset (Fin 5))
    (hcut : ∀ x∈A,∀ y,G.val.Adj x y→y∈A)
    (ha : A.Nonempty) (hb : (Aᶜ).Nonempty) :
    A.card=1 ∨ A.card=4 := by
  have hsum := G.val.sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card,←Nat.card_eq_fintype_card,G.prop] at hsum
  have hA : ∑ x∈A,G.val.degree x≤A.card*(A.card-1) := by
    calc
      _ ≤ ∑ _x∈A,(A.card-1) := sum_le_sum fun x hx => graphCut_degree_bound G.val A hcut x hx
      _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
  have hB : ∑ x∈Aᶜ,G.val.degree x≤(Aᶜ).card*((Aᶜ).card-1) := by
    calc
      _ ≤ ∑ _x∈Aᶜ,((Aᶜ).card-1) :=
        sum_le_sum fun x hx => graphCut_degree_bound G.val Aᶜ
          (graphCut_complement_closed G.val A hcut) x hx
      _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
  have hc : A.card+(Aᶜ).card=5 := by
    rw [card_add_card_compl,Fintype.card_fin]
  have hbound : 12≤A.card*(A.card-1)+(Aᶜ).card*((Aᶜ).card-1) := by
    rw [←sum_add_sum_compl A] at hsum
    omega
  have ha0 := card_pos.mpr ha
  have hb0 := card_pos.mpr hb
  have ha4 : A.card≤4 := by omega
  have hBcard : (Aᶜ).card=5-A.card := by omega
  rw [hBcard] at hbound
  interval_cases hcard : A.card
  · omega
  · norm_num [hcard] at hbound
  · norm_num [hcard] at hbound
  · omega

/-- A disconnected graph of the required size has an actual isolated
label, not merely an upper bound on its number of components. Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveSixEdgeGraph_disconnected_has_isolate (G : FiveSixEdgeGraph)
    (h : ¬G.val.Connected) : ∃ i : Fin 5,∀ j,¬G.val.Adj i j := by
  have hn : ¬G.val.Preconnected := by
    intro hp
    exact h (show G.val.Connected from ⟨hp⟩)
  unfold SimpleGraph.Preconnected at hn
  push Not at hn
  obtain ⟨a,b,hab⟩ := hn
  let A : Finset (Fin 5) := univ.filter (G.val.Reachable a)
  have ha : A.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,Reachable.refl _⟩⟩
  have hb : (Aᶜ).Nonempty := ⟨b,by simp [A,hab]⟩
  have hcut : ∀ x∈A,∀ y,G.val.Adj x y→y∈A := by
    intro x hx y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans hy.reachable⟩
  have hs := fiveSixEdgeGraph_cut_sizes G A hcut ha hb
  have hi (S : Finset (Fin 5)) (hc : S.card=1)
      (hclosed : ∀ x∈S,∀ y,G.val.Adj x y→y∈S) : ∃ i : Fin 5,∀ j,¬G.val.Adj i j := by
    obtain ⟨i,hi⟩ := card_eq_one.mp hc
    have hm : i∈S := by rw [hi]; simp
    have hd := graphCut_degree_bound G.val S hclosed i hm
    rw [hc] at hd
    refine ⟨i,fun j hj=>?_⟩
    have hd' := hj.degree_pos_left
    omega
  rcases hs with h₁|h₄
  · exact hi A h₁ hcut
  · have h₁ : (Aᶜ).card=1 := by rw [card_compl,Fintype.card_fin,h₄]
    exact hi Aᶜ h₁ (graphCut_complement_closed G.val A hcut)

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
def fiveIsolatedGraph (i : Fin 5) : SimpleGraph (Fin 5) where
  Adj a b := a≠b ∧ a≠i ∧ b≠i
  symm _a _b h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveIsolatedGraph_degree_self (i : Fin 5) :
    (fiveIsolatedGraph i).degree i=0 := by
  unfold SimpleGraph.degree
  have h : (fiveIsolatedGraph i).neighborFinset i=∅ := by
    ext x
    simp [mem_neighborFinset,fiveIsolatedGraph]
  rw [h,card_empty]

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveIsolatedGraph_degree_other (i j : Fin 5) (hj : j≠i) :
    (fiveIsolatedGraph i).degree j=3 := by
  have h : (fiveIsolatedGraph i).neighborFinset j=((univ : Finset (Fin 5)).erase j).erase i := by
    ext x
    simp [mem_neighborFinset,fiveIsolatedGraph,hj,ne_comm,and_comm]
  rw [SimpleGraph.degree,h,card_erase_of_mem (by simp [hj.symm]),
    card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveIsolatedGraph_edge_count (i : Fin 5) :
    Nat.card (fiveIsolatedGraph i).edgeSet=6 := by
  have hi := sum_erase_add (s:=(univ : Finset (Fin 5))) (f:=fun j=>(fiveIsolatedGraph i).degree j)
    (mem_univ i)
  dsimp at hi
  rw [fiveIsolatedGraph_degree_self,add_zero] at hi
  have hj : ∑ j∈(univ : Finset (Fin 5)).erase i,(fiveIsolatedGraph i).degree j=∑ _j∈(univ : Finset (Fin 5)).erase i,3 := by
    exact sum_congr rfl fun j hj=>fiveIsolatedGraph_degree_other i j (mem_erase.mp hj).1
  rw [hj,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  have hsum := (fiveIsolatedGraph i).sum_degrees_eq_twice_card_edges
  rw [←hi,edgeFinset_card,←Nat.card_eq_fintype_card] at hsum
  omega

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveIsolatedGraph_disconnected (i : Fin 5) : ¬(fiveIsolatedGraph i).Connected := by
  intro h
  obtain ⟨j,hj⟩ := h.preconnected.exists_adj_of_nontrivial i
  exact hj.2.1 rfl

/-- Once the isolated vertex is known, all six possible remaining edges
must be present, because the actual edge count is already six. Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveSixEdgeGraph_disconnected_eq (G : FiveSixEdgeGraph)
    (h : ¬G.val.Connected) : ∃ i : Fin 5,G.val=fiveIsolatedGraph i := by
  obtain ⟨i,hi⟩ := fiveSixEdgeGraph_disconnected_has_isolate G h
  have hle : G.val≤fiveIsolatedGraph i := by
    intro a b hab
    refine ⟨hab.ne,?_,?_⟩
    · intro ha
      subst a
      exact hi b hab
    · intro hb
      subst b
      exact hi a hab.symm
  have hcard : G.val.edgeFinset.card=(fiveIsolatedGraph i).edgeFinset.card := by
    rw [edgeFinset_card,edgeFinset_card,←Nat.card_eq_fintype_card,
      ←Nat.card_eq_fintype_card,G.prop,fiveIsolatedGraph_edge_count]
  exact ⟨i,edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono hle) hcard.ge)⟩

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
def FiveSixDisconnected := {G : FiveSixEdgeGraph // ¬G.val.Connected}

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
def fiveDisconnected_equiv : Fin 5 ≃ FiveSixDisconnected :=
  Equiv.ofBijective (fun i=>⟨⟨fiveIsolatedGraph i,fiveIsolatedGraph_edge_count i⟩,fiveIsolatedGraph_disconnected i⟩)
    ⟨by
      intro i j hij
      have hg : fiveIsolatedGraph i=fiveIsolatedGraph j :=
        congrArg (fun G : FiveSixDisconnected=>G.val.val) hij
      by_contra hn
      have h0 := fiveIsolatedGraph_degree_self i
      have h3 := fiveIsolatedGraph_degree_other j i hn
      rw [hg,h3] at h0
      omega,by
      intro G
      obtain ⟨i,hi⟩ := fiveSixEdgeGraph_disconnected_eq G.val G.prop
      refine ⟨i,?_⟩
      exact Subtype.ext (Subtype.ext hi.symm)⟩

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveSixDisconnected_count : Nat.card FiveSixDisconnected=5 := by
  rw [←Nat.card_congr fiveDisconnected_equiv,Nat.card_fin]

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
def FiveBicyclicConnected := {G : FiveSixEdgeGraph // G.val.Connected}

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveBicyclicConnected_count : Nat.card FiveBicyclicConnected=205 := by
  classical
  letI : Finite FiveSixEdgeGraph := by unfold FiveSixEdgeGraph; infer_instance
  letI : Fintype FiveSixEdgeGraph := Fintype.ofFinite _
  letI : Fintype {G : FiveSixEdgeGraph // G.val.Connected} := Fintype.ofFinite _
  letI : Fintype {G : FiveSixEdgeGraph // ¬G.val.Connected} := Fintype.ofFinite _
  have h := Fintype.card_subtype_compl (fun G : FiveSixEdgeGraph=>G.val.Connected)
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card] at h
  change Nat.card FiveSixDisconnected=Nat.card FiveSixEdgeGraph-Nat.card FiveBicyclicConnected at h
  rw [fiveSixDisconnected_count,fiveSixEdgeGraph_count] at h
  omega

/-- Literal coefficient formula displayed in section 18.3. This finite
numerical check does not assume the general decomposition theorem. Math Workspace anchor: h-dcb078e79ed35786 -/
def bicyclicTextCoefficient (k : ℕ) : ℚ :=
  if 4≤k then ((k:ℚ)-3)*(5*(k:ℚ)-8)/48 else 0

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem bicyclicTextCoefficient_four : bicyclicTextCoefficient 4=1/4 := by
  norm_num [bicyclicTextCoefficient]

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem bicyclicTextCoefficient_five : bicyclicTextCoefficient 5=17/24 := by
  norm_num [bicyclicTextCoefficient]

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem rootedEGF_five_power_four : coeff 5 (rootedTreeEGF^4)=4 := by
  have hPhi : (PowerSeries.exp ℚ).constantCoeff≠0 := by simp
  have h := lagrange_inversion_powers (PowerSeries.exp ℚ) rootedTreeEGF hPhi
    rootedTreeEGF_constant rootedTreeEGF_equation 5 4 (by decide) (by decide)
  norm_num [PowerSeries.exp_pow_eq_rescale_exp,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,
    Algebra.algebraMap_self,RingHom.id_apply] at h
  exact h

/-- Math Workspace anchor: h-dcb078e79ed35786 -/
theorem rootedEGF_five_power_five : coeff 5 (rootedTreeEGF^5)=1 := by
  have hPhi : (PowerSeries.exp ℚ).constantCoeff≠0 := by simp
  have h := lagrange_inversion_powers (PowerSeries.exp ℚ) rootedTreeEGF hPhi
    rootedTreeEGF_constant rootedTreeEGF_equation 5 5 (by decide) (by decide)
  norm_num [PowerSeries.exp_pow_eq_rescale_exp,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,
    Algebra.algebraMap_self,RingHom.id_apply] at h
  exact h

/-- Independent exact equality of the book's finite coefficient expression
and the genuine connected graph count established above. Math Workspace anchor: h-dcb078e79ed35786 -/
theorem fiveBicyclicConnected_coefficient_check :
    (Nat.card FiveBicyclicConnected:ℚ)=
      (5:ℕ).factorial*(bicyclicTextCoefficient 4*coeff 5 (rootedTreeEGF^4)+
        bicyclicTextCoefficient 5*coeff 5 (rootedTreeEGF^5)) := by
  rw [fiveBicyclicConnected_count,bicyclicTextCoefficient_four,bicyclicTextCoefficient_five,
    rootedEGF_five_power_four,rootedEGF_five_power_five]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
