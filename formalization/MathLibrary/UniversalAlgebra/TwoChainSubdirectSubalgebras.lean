import MathLibrary.UniversalAlgebra.TwoChainMalcevObstruction

namespace MathLibrary.UniversalAlgebra.TwoChainSubdirectSubalgebras

open FirstOrder CongruenceCounterexamples TwoChainMalcevObstruction
attribute [local instance] latticeStructure
local notation "Sq" => Bool × Bool
local notation "d" => ((false,false) : Sq)
local notation "s" => ((false,true) : Sq)
local notation "t" => ((true,false) : Sq)
local notation "u" => ((true,true) : Sq)

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 squareSubalgebra. -/
noncomputable def squareSubalgebra (allowS allowT : Bool) : latticeLanguage.Substructure Sq where
  carrier := {z | z=d ∨ z=u ∨ (allowS = true ∧ z=s) ∨ (allowT = true ∧ z=t)}
  fun_mem := by
    intro n f xs hx
    cases f with
    | meet =>
      change xs 0 ⊓ xs 1 = d ∨ xs 0 ⊓ xs 1 = u ∨
        (allowS = true ∧ xs 0 ⊓ xs 1 = s) ∨ (allowT = true ∧ xs 0 ⊓ xs 1 = t)
      rcases hx 0 with h|h|⟨hs,h⟩|⟨ht,h⟩ <;>
        rcases hx 1 with k|k|⟨hs',k⟩|⟨ht',k⟩ <;>
        rw [h,k] <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl ⟨by assumption,rfl⟩)) |
          exact Or.inr (Or.inr (Or.inr ⟨by assumption,rfl⟩))
    | join =>
      change xs 0 ⊔ xs 1 = d ∨ xs 0 ⊔ xs 1 = u ∨
        (allowS = true ∧ xs 0 ⊔ xs 1 = s) ∨ (allowT = true ∧ xs 0 ⊔ xs 1 = t)
      rcases hx 0 with h|h|⟨hs,h⟩|⟨ht,h⟩ <;>
        rcases hx 1 with k|k|⟨hs',k⟩|⟨ht',k⟩ <;>
        rw [h,k] <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl ⟨by assumption,rfl⟩)) |
          exact Or.inr (Or.inr (Or.inr ⟨by assumption,rfl⟩))

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subalgebra_membership. -/
theorem square_subalgebra_membership (i j : Bool) (z : Sq) :
    z ∈ squareSubalgebra i j ↔ z=d ∨ z=u ∨ (i=true ∧ z=s) ∨ (j=true ∧ z=t) := Iff.rfl

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subalgebra_diagonal. -/
theorem square_subalgebra_diagonal :
    ∀ z : Sq,z ∈ squareSubalgebra false false ↔ z=d ∨ z=u := by
  intro z
  simp [square_subalgebra_membership]

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subalgebra_left_chain. -/
theorem square_subalgebra_left_chain :
    ∀ z : Sq,z ∈ squareSubalgebra true false ↔ z=d ∨ z=s ∨ z=u := by
  intro z
  simp [square_subalgebra_membership,or_comm]

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subalgebra_right_chain. -/
theorem square_subalgebra_right_chain :
    ∀ z : Sq,z ∈ squareSubalgebra false true ↔ z=d ∨ z=t ∨ z=u := by
  intro z
  simp [square_subalgebra_membership,or_comm]

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subalgebra_whole. -/
theorem square_subalgebra_whole : squareSubalgebra true true = ⊤ := by
  ext z
  obtain ⟨x,y⟩ := z
  cases x <;> cases y <;> simp [square_subalgebra_membership]

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 squareFirstRestriction. -/
noncomputable def squareFirstRestriction (S : latticeLanguage.Substructure Sq) : S →[latticeLanguage] Bool :=
  twoChainFirstProjection.comp S.subtype.toHom

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 squareSecondRestriction. -/
noncomputable def squareSecondRestriction (S : latticeLanguage.Substructure Sq) : S →[latticeLanguage] Bool :=
  twoChainSecondProjection.comp S.subtype.toHom

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 SquareSubdirect. -/
def SquareSubdirect (S : latticeLanguage.Substructure Sq) : Prop :=
  Function.Surjective (squareFirstRestriction S) ∧
    Function.Surjective (squareSecondRestriction S)

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 endpoints_imply_subdirect. -/
theorem endpoints_imply_subdirect (S : latticeLanguage.Substructure Sq) (hd : d ∈ S) (hu : u ∈ S) :
    SquareSubdirect S := by
  constructor <;> intro b <;> cases b
  · exact ⟨⟨d,hd⟩,rfl⟩
  · exact ⟨⟨u,hu⟩,rfl⟩
  · exact ⟨⟨d,hd⟩,rfl⟩
  · exact ⟨⟨u,hu⟩,rfl⟩

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subdirect_has_endpoints. -/
theorem square_subdirect_has_endpoints (S : latticeLanguage.Substructure Sq) (h : SquareSubdirect S) :
    d ∈ S ∧ u ∈ S := by
  obtain ⟨hFirst,hSecond⟩ := h
  obtain ⟨⟨⟨x,y⟩,hxy⟩,hx⟩ := hFirst false
  obtain ⟨⟨⟨z,w⟩,hzw⟩,hw⟩ := hSecond false
  change x = false at hx
  change w = false at hw
  subst x; subst w
  have hd : d ∈ S := by
    have hh := S.fun_mem LatticeSymbol.meet ![((false,y) : Sq),(z,false)] (by
      intro i
      fin_cases i
      · exact hxy
      · exact hzw)
    cases y <;> cases z <;> exact hh
  obtain ⟨⟨⟨x,y⟩,hxy⟩,hx⟩ := hFirst true
  obtain ⟨⟨⟨z,w⟩,hzw⟩,hw⟩ := hSecond true
  change x=true at hx
  change w=true at hw
  subst x; subst w
  have hu : u ∈ S := by
    have hh := S.fun_mem LatticeSymbol.join ![((true,y) : Sq),(z,true)] (by
      intro i
      fin_cases i
      · exact hxy
      · exact hzw)
    cases y <;> cases z <;> exact hh
  exact ⟨hd,hu⟩

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subdirect_iff_endpoints. -/
theorem square_subdirect_iff_endpoints (S : latticeLanguage.Substructure Sq) :
    SquareSubdirect S ↔ d ∈ S ∧ u ∈ S :=
  ⟨square_subdirect_has_endpoints S,fun h => endpoints_imply_subdirect S h.1 h.2⟩

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subalgebras_all_subdirect. -/
theorem square_subalgebras_all_subdirect (i j : Bool) : SquareSubdirect (squareSubalgebra i j) :=
  endpoints_imply_subdirect _ ((square_subalgebra_membership i j d).2 (Or.inl rfl))
    ((square_subalgebra_membership i j u).2 (Or.inr (Or.inl rfl)))

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subdirect_classification. -/
theorem square_subdirect_classification (S : latticeLanguage.Substructure Sq) :
    SquareSubdirect S ↔ ∃ i j : Bool,S = squareSubalgebra i j := by
  constructor
  · intro h
    classical
    obtain ⟨hd,hu⟩ := square_subdirect_has_endpoints S h
    refine ⟨decide (s ∈ S),decide (t ∈ S),?_⟩
    ext z
    obtain ⟨x,y⟩ := z
    rw [square_subalgebra_membership]
    cases x <;> cases y
    · simpa using hd
    · simp
    · simp
    · simpa using hu
  · rintro ⟨i,j,rfl⟩
    exact square_subalgebras_all_subdirect i j

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subalgebra_s_membership. -/
theorem square_subalgebra_s_membership (i j : Bool) :
    s ∈ squareSubalgebra i j ↔ i = true := by
  simp [square_subalgebra_membership]

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subalgebra_t_membership. -/
theorem square_subalgebra_t_membership (i j : Bool) :
    t ∈ squareSubalgebra i j ↔ j = true := by
  simp [square_subalgebra_membership]

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_subalgebra_parameters_unique. -/
theorem square_subalgebra_parameters_unique {i j k l : Bool}
    (h : squareSubalgebra i j = squareSubalgebra k l) : i=k ∧ j=l := by
  have hs : i=true ↔ k=true := by
    rw [← square_subalgebra_s_membership i j,← square_subalgebra_s_membership k l,h]
  have ht : j=true ↔ l=true := by
    rw [← square_subalgebra_t_membership i j,← square_subalgebra_t_membership k l,h]
  exact ⟨by cases i <;> cases k <;> simp_all,by cases j <;> cases l <;> simp_all⟩

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 square_left_chain_agrees_previous. -/
theorem square_left_chain_agrees_previous :
    squareSubalgebra true false = threeChainSubalgebra := by
  ext z
  rw [square_subalgebra_left_chain,three_chain_subalgebra_membership]

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 nonSubdirectEmbedding. -/
noncomputable def nonSubdirectEmbedding : Bool ↪[latticeLanguage] Sq where
  toFun x := (x,false)
  inj' := fun _ _ h => congrArg Prod.fst h
  map_fun' := by
    intro n f xs
    cases f <;> rfl
  map_rel' := fun r _ => Empty.elim r

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 non_subdirect_embedding_first_surjective. -/
theorem non_subdirect_embedding_first_surjective :
    Function.Surjective (twoChainFirstProjection.comp nonSubdirectEmbedding.toHom) :=
  fun x => ⟨x,rfl⟩

/-- Math Workspace anchor: h-6df1a5d936d1c8e8 non_subdirect_embedding_second_not_surjective. -/
theorem non_subdirect_embedding_second_not_surjective :
    ¬ Function.Surjective (twoChainSecondProjection.comp nonSubdirectEmbedding.toHom) := by
  intro h
  obtain ⟨x,hx⟩ := h true
  change false=true at hx
  cases hx

end MathLibrary.UniversalAlgebra.TwoChainSubdirectSubalgebras
