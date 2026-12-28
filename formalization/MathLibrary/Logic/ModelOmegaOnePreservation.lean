import MathLibrary.Logic.CountableSequenceFusion

namespace MathLibrary.Logic.ModelOmegaOnePreservation
open ZFSet Ordinal
open MathLibrary.Logic.CountableSequenceFusion (OrdinalSequenceGraph)
open MathLibrary.Logic.FiniteFunctionCollapse (NatSet mem_omega_iff)
universe u

/-- True set-valued graph surjection, not ambient cardinality. -/
def ActualOnto (A B f : ZFSet.{u}) : Prop :=
  IsFunc A B f ∧ ∀ b ∈ B, ∃ a ∈ A, ZFSet.pair a b ∈ f

/-- The same graph predicate with all quantifiers explicitly restricted
to the chosen transitive model. -/
def RelOnto (M A B f : ZFSet.{u}) : Prop :=
  (∀ z ∈ M, z ∈ f → ∃ a ∈ M, a ∈ A ∧ ∃ b ∈ M, b ∈ B ∧ z = ZFSet.pair a b) ∧
  (∀ a ∈ M, a ∈ A → ∃ b ∈ M, b ∈ B ∧ ZFSet.pair a b ∈ f ∧
    ∀ y ∈ M, y ∈ B → ZFSet.pair a y ∈ f → y = b) ∧
  (∀ b ∈ M, b ∈ B → ∃ a ∈ M, a ∈ A ∧ ZFSet.pair a b ∈ f)

theorem rel_onto_absolute {M A B f : ZFSet.{u}} (hm : M.IsTransitive)
    (ha : A ∈ M) (hb : B ∈ M) (hf : f ∈ M) :
    RelOnto M A B f ↔ ActualOnto A B f := by
  constructor
  · rintro ⟨hgraph,hfun,honto⟩
    have hsub : f ⊆ prod A B := by
      intro z hz
      obtain ⟨a,haM,haA,b,hbM,hbB,hz'⟩ := hgraph z (hm.mem_trans hz hf) hz
      exact mem_prod.mpr ⟨a,haA,b,hbB,hz'⟩
    refine ⟨⟨hsub,?_⟩,?_⟩
    · intro a haA
      obtain ⟨b,hbM,hbB,hp,hu⟩ := hfun a (hm.mem_trans haA ha) haA
      refine ⟨b,hp,?_⟩
      intro y hy
      have hyB := (pair_mem_prod.mp (hsub hy)).2
      exact hu y (hm.mem_trans hyB hb) hyB hy
    · intro b hbB
      obtain ⟨a,_,haA,hp⟩ := honto b (hm.mem_trans hbB hb) hbB
      exact ⟨a,haA,hp⟩
  · rintro ⟨⟨hsub,hfun⟩,honto⟩
    refine ⟨?_,?_,?_⟩
    · intro z _ hz
      obtain ⟨a,haA,b,hbB,hz'⟩ := mem_prod.mp (hsub hz)
      exact ⟨a,hm.mem_trans haA ha,haA,b,hm.mem_trans hbB hb,hbB,hz'⟩
    · intro a _ haA
      obtain ⟨b,hp,hu⟩ := hfun a haA
      have hbB := (pair_mem_prod.mp (hsub hp)).2
      refine ⟨b,hm.mem_trans hbB hb,hbB,hp,?_⟩
      exact fun y _ _ hy => hu y hy
    · intro b _ hbB
      obtain ⟨a,haA,hp⟩ := honto b hbB
      exact ⟨a,hm.mem_trans haA ha,haA,hp⟩

theorem old_graph_onto_iff_new {M W A B f : ZFSet.{u}}
    (hm : M.IsTransitive) (hw : W.IsTransitive) (hext : M ⊆ W)
    (ha : A ∈ M) (hb : B ∈ M) (hf : f ∈ M) :
    RelOnto M A B f ↔ RelOnto W A B f :=
  (rel_onto_absolute hm ha hb hf).trans
    (rel_onto_absolute hw (hext ha) (hext hb) (hext hf)).symm

/-- The usual countability criterion, using an actual omega-surjection for
a nonempty set and explicitly admitting the empty set. The graph must be
an actual member of the model, so this is not external countability. -/
def CountableIn (M a : ZFSet.{u}) : Prop :=
  a = ∅ ∨ ∃ f ∈ M, RelOnto M ZFSet.omega a f

def NoNewOrdinalSequences (M W : ZFSet.{u}) : Prop :=
  ∀ f ∈ W, OrdinalSequenceGraph f → f ∈ M

theorem omega_surjection_is_ordinal_sequence {a f : ZFSet.{u}}
    (ho : a.IsOrdinal) (hf : ActualOnto ZFSet.omega a f) :
    OrdinalSequenceGraph f := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,hz'⟩ := mem_prod.mp (hf.1.1 hz)
    obtain ⟨n,hn⟩ := (mem_omega_iff x).mp hx
    exact ⟨n,y,by rw [hz',hn],ho.mem hy⟩
  · intro n
    exact hf.1.2 _ ((mem_omega_iff (NatSet n)).mpr ⟨n,rfl⟩)

theorem countability_up {M W a : ZFSet.{u}}
    (hm : M.IsTransitive) (hw : W.IsTransitive) (hext : M ⊆ W)
    (hω : ZFSet.omega ∈ M) (ha : a ∈ M) :
    CountableIn M a → CountableIn W a := by
  rintro (rfl | ⟨f,hf,honto⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨f,hext hf,(old_graph_onto_iff_new hm hw hext hω ha hf).mp honto⟩

theorem countability_down {M W a : ZFSet.{u}}
    (hm : M.IsTransitive) (hw : W.IsTransitive) (hext : M ⊆ W)
    (hω : ZFSet.omega ∈ M) (ha : a ∈ M) (ho : a.IsOrdinal)
    (hno : NoNewOrdinalSequences M W) :
    CountableIn W a → CountableIn M a := by
  rintro (rfl | ⟨f,hf,honto⟩)
  · exact Or.inl rfl
  · have hreal := (rel_onto_absolute hw (hext hω) (hext ha) hf).mp honto
    have hseq := omega_surjection_is_ordinal_sequence ho hreal
    have hfM := hno f hf hseq
    exact Or.inr ⟨f,hfM,(rel_onto_absolute hm hω ha hfM).mpr hreal⟩

/-- A model-relative first uncountable actual ordinal. Its lower segment
is countable in the model and it is not. This is a supplied omega-one of
each model, not an assumption about external cardinality. -/
structure FirstUncountable (M δ : ZFSet.{u}) : Prop where
  old : δ ∈ M
  ordinal : δ.IsOrdinal
  notCountable : ¬ CountableIn M δ
  allEarlier : ∀ a ∈ δ, CountableIn M a

theorem new_omega_one_not_smaller {M W δ ε : ZFSet.{u}}
    (hm : M.IsTransitive) (hw : W.IsTransitive) (hext : M ⊆ W)
    (hω : ZFSet.omega ∈ M) (hδ : FirstUncountable M δ) (hε : FirstUncountable W ε) :
    ε ∉ δ := by
  intro h
  exact hε.notCountable (countability_up hm hw hext hω
    (hm.mem_trans h hδ.old) (hδ.allEarlier _ h))

theorem new_omega_one_not_larger {M W δ ε : ZFSet.{u}}
    (hm : M.IsTransitive) (hw : W.IsTransitive) (hext : M ⊆ W)
    (hω : ZFSet.omega ∈ M) (hδ : FirstUncountable M δ) (hε : FirstUncountable W ε)
    (hno : NoNewOrdinalSequences M W) :
    δ ∉ ε := by
  intro h
  exact hδ.notCountable (countability_down hm hw hext hω hδ.old hδ.ordinal
    hno (hε.allEarlier _ h))

/-- Math Workspace anchor: h-9923c45315f1ded5
Actual bounded graph absoluteness and preservation of the two model-relative
first uncountable ordinals under the original no-new-ordinal-sequence premise. -/
theorem model_omega_one_preservation {M W δ ε : ZFSet.{u}}
    (hm : M.IsTransitive) (hw : W.IsTransitive) (hext : M ⊆ W)
    (hω : ZFSet.omega ∈ M) (hδ : FirstUncountable M δ) (hε : FirstUncountable W ε)
    (hno : NoNewOrdinalSequences M W) :
    (∀ A B f, A ∈ M → B ∈ M → f ∈ M → (RelOnto M A B f ↔ RelOnto W A B f)) ∧
    (∀ a ∈ M, a.IsOrdinal → (CountableIn M a ↔ CountableIn W a)) ∧
    δ ≠ ∅ ∧ ε ≠ ∅ ∧ ε ∉ δ ∧ δ ∉ ε ∧ ε = δ := by
  have hnotSmall := new_omega_one_not_smaller hm hw hext hω hδ hε
  have hnotLarge := new_omega_one_not_larger hm hw hext hω hδ hε hno
  refine ⟨fun _ _ _ ha hb hf => old_graph_onto_iff_new hm hw hext ha hb hf,
    fun _ ha ho => ⟨countability_up hm hw hext hω ha,countability_down hm hw hext hω ha ho hno⟩,
    fun h => hδ.notCountable (Or.inl h),fun h => hε.notCountable (Or.inl h),
    hnotSmall,hnotLarge,?_⟩
  rcases hε.ordinal.mem_trichotomous hδ.ordinal with h | h | h
  · exact False.elim (hnotSmall h)
  · exact h
  · exact False.elim (hnotLarge h)

end MathLibrary.Logic.ModelOmegaOnePreservation
