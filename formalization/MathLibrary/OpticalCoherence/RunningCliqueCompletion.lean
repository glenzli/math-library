import MathLibrary.OpticalCoherence.SchurInverseQuadratic

open Matrix
open scoped Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section SplitBlockPrecision
variable {S U V : Type*} [Fintype S] [Fintype U] [Fintype V]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueLeftPad (M : Matrix (S ⊕ U) (S ⊕ U) ℂ) :
    Matrix (S ⊕ (U ⊕ V)) (S ⊕ (U ⊕ V)) ℂ :=
  Matrix.of fun i j => match i,j with
    | .inl s,.inl t => M (.inl s) (.inl t)
    | .inl s,.inr (.inl u) => M (.inl s) (.inr u)
    | .inr (.inl u),.inl s => M (.inr u) (.inl s)
    | .inr (.inl u),.inr (.inl v) => M (.inr u) (.inr v)
    | _,_ => 0

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueRightPad (M : Matrix (S ⊕ V) (S ⊕ V) ℂ) :
    Matrix (S ⊕ (U ⊕ V)) (S ⊕ (U ⊕ V)) ℂ :=
  Matrix.of fun i j => match i,j with
    | .inl s,.inl t => M (.inl s) (.inl t)
    | .inl s,.inr (.inr u) => M (.inl s) (.inr u)
    | .inr (.inr u),.inl s => M (.inr u) (.inl s)
    | .inr (.inr u),.inr (.inr v) => M (.inr u) (.inr v)
    | _,_ => 0

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueCommonPad (M : Matrix S S ℂ) :
    Matrix (S ⊕ (U ⊕ V)) (S ⊕ (U ⊕ V)) ℂ :=
  Matrix.of fun i j=>match i,j with
    | .inl s,.inl t=>M s t
    | _,_ => 0

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem schur_center_inverse_actual_embedding (A:Matrix S S ℂ) (B:Matrix S U ℂ)
    (C:Matrix S V ℂ) (D:Matrix U U ℂ) (E:Matrix V V ℂ)
    (hleft:(Matrix.fromBlocks A B Bᴴ D).PosDef)
    (hright:(Matrix.fromBlocks A C Cᴴ E).PosDef) :
    (threeBlockMatrix A B C D E (schurCenter A B C))⁻¹ =
      cliqueLeftPad (Matrix.fromBlocks A B Bᴴ D)⁻¹ +
      cliqueRightPad (Matrix.fromBlocks A C Cᴴ E)⁻¹ -
      cliqueCommonPad A⁻¹ := by
  have hA:=schur_positive_principal A B D hleft
  have hP:=schur_residual_positive A B D hleft
  have hQ:=schur_residual_positive A C E hright
  rw [schur_center_inverse_blocks A B C D E hleft hright,
    schur_inverse_two_blocks A B D hA hP,schur_inverse_two_blocks A C E hA hQ]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [cliqueLeftPad,cliqueRightPad,cliqueCommonPad]
    abel
  · cases j <;> simp [cliqueLeftPad,cliqueRightPad,cliqueCommonPad]
  · cases i <;> simp [cliqueLeftPad,cliqueRightPad,cliqueCommonPad]
  · cases i <;> cases j <;> simp [cliqueLeftPad,cliqueRightPad,cliqueCommonPad]

end SplitBlockPrecision

section FiniteCliqueIndex
variable {ι:Type*} [DecidableEq ι]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
abbrev CliqueVertex (c:Finset ι) := {i:ι // i∈c}

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueInclusion {c u:Finset ι} (h:c⊆u) : CliqueVertex c ↪ CliqueVertex u :=
  ⟨fun i=>⟨i.val,h i.property⟩,fun _ _ he=>Subtype.ext (congrArg (fun z:CliqueVertex u=>z.val) he)⟩

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueSubmatrix {c u:Finset ι} (h:c⊆u)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) :
    Matrix (CliqueVertex c) (CliqueVertex c) ℂ :=
  M.submatrix (cliqueInclusion h) (cliqueInclusion h)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueData (R:Matrix ι ι ℂ) (c:Finset ι) :
    Matrix (CliqueVertex c) (CliqueVertex c) ℂ :=
  R.submatrix Subtype.val Subtype.val

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueZeroExtend (u c:Finset ι) (M:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    Matrix (CliqueVertex u) (CliqueVertex u) ℂ :=
  Matrix.of fun i j=>if hi:i.val∈c then
    if hj:j.val∈c then M ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueUnion (L:List (Finset ι)) : Finset ι :=
  L.foldr (·∪·) ∅

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_union_nil : cliqueUnion ([]:List (Finset ι))=∅ := rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_union_cons (c:Finset ι) (L:List (Finset ι)) :
    cliqueUnion (c::L)=c∪cliqueUnion L := rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_union_snoc (L:List (Finset ι)) (c:Finset ι) :
    cliqueUnion (L++[c])=cliqueUnion L∪c := by
  induction L with
  | nil=>simp [cliqueUnion]
  | cons a L ih=>simp only [List.cons_append,clique_union_cons,ih,Finset.union_assoc]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_contains_into_union (L:List (Finset ι)) (c:Finset ι) (hc:c∈L) :
    c⊆cliqueUnion L := by
  induction L with
  | nil=>simp at hc
  | cons a L ih=>
    rcases List.mem_cons.mp hc with rfl|hc
    · exact Finset.subset_union_left
    · exact (ih hc).trans Finset.subset_union_right

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
abbrev CliqueSep (u c:Finset ι) := CliqueVertex (u∩c)
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
abbrev CliqueOldOnly (u c:Finset ι) := CliqueVertex (u\c)
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
abbrev CliqueNewOnly (u c:Finset ι) := CliqueVertex (c\u)
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
abbrev CliqueJoinIndex (u c:Finset ι) := CliqueSep u c ⊕ (CliqueOldOnly u c ⊕ CliqueNewOnly u c)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueJoinEquiv (u c:Finset ι) : CliqueJoinIndex u c ≃ CliqueVertex (u∪c) where
  toFun i:= match i with
    | .inl s=>⟨s.val,Finset.mem_union_left _ (Finset.mem_inter.mp s.property).1⟩
    | .inr (.inl x)=>⟨x.val,Finset.mem_union_left _ (Finset.mem_sdiff.mp x.property).1⟩
    | .inr (.inr y)=>⟨y.val,Finset.mem_union_right _ (Finset.mem_sdiff.mp y.property).1⟩
  invFun z:=
    if hu:z.val∈u then
      if hc:z.val∈c then .inl ⟨z.val,Finset.mem_inter.mpr ⟨hu,hc⟩⟩
      else .inr (.inl ⟨z.val,Finset.mem_sdiff.mpr ⟨hu,hc⟩⟩)
    else .inr (.inr ⟨z.val,Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp z.property).resolve_left hu,hu⟩⟩)
  left_inv i:=by
    rcases i with s|x|y
    · obtain ⟨hu,hc⟩:=Finset.mem_inter.mp s.property
      simp [hu,hc]
    · obtain ⟨hu,hc⟩:=Finset.mem_sdiff.mp x.property
      simp [hu,hc]
    · obtain ⟨hc,hu⟩:=Finset.mem_sdiff.mp y.property
      simp [hu]
  right_inv z:=by
    by_cases hu:z.val∈u
    · by_cases hc:z.val∈c
      · simp [hu,hc]
      · simp [hu,hc]
    · simp [hu]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueLeftEquiv (u c:Finset ι) : CliqueSep u c ⊕ CliqueOldOnly u c ≃ CliqueVertex u where
  toFun i:=match i with
    | .inl s=>⟨s.val,(Finset.mem_inter.mp s.property).1⟩
    | .inr x=>⟨x.val,(Finset.mem_sdiff.mp x.property).1⟩
  invFun z:=if hc:z.val∈c then .inl ⟨z.val,Finset.mem_inter.mpr ⟨z.property,hc⟩⟩
    else .inr ⟨z.val,Finset.mem_sdiff.mpr ⟨z.property,hc⟩⟩
  left_inv i:=by
    rcases i with s|x
    · simp [(Finset.mem_inter.mp s.property).2]
    · simp [(Finset.mem_sdiff.mp x.property).2]
  right_inv z:=by by_cases h:z.val∈c <;> simp [h]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueRightEquiv (u c:Finset ι) : CliqueSep u c ⊕ CliqueNewOnly u c ≃ CliqueVertex c where
  toFun i:=match i with
    | .inl s=>⟨s.val,(Finset.mem_inter.mp s.property).2⟩
    | .inr y=>⟨y.val,(Finset.mem_sdiff.mp y.property).1⟩
  invFun z:=if hu:z.val∈u then .inl ⟨z.val,Finset.mem_inter.mpr ⟨hu,z.property⟩⟩
    else .inr ⟨z.val,Finset.mem_sdiff.mpr ⟨z.property,hu⟩⟩
  left_inv i:=by
    rcases i with s|y
    · simp [(Finset.mem_inter.mp s.property).1]
    · simp [(Finset.mem_sdiff.mp y.property).2]
  right_inv z:=by by_cases h:z.val∈u <;> simp [h]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueDataFit (R:Matrix ι ι ℂ) (L:List (Finset ι))
    (M:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ) : Prop :=
  ∀ i j, (∃ c∈L,i.val∈c ∧ j.val∈c) → M i j=R i.val j.val

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueDataFitOn (R:Matrix ι ι ℂ) (L:List (Finset ι)) (u:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) : Prop :=
  ∀ i j, (∃ c∈L,i.val∈c ∧ j.val∈c) → M i j=R i.val j.val

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
inductive RunningCliqueList : List (Finset ι) → Prop
  | empty : RunningCliqueList []
  | snoc (L:List (Finset ι)) (c:Finset ι)
      (hL:RunningCliqueList L)
      (hSep:L=[] ∨ ∃ p∈L,c∩cliqueUnion L⊆p)
      (hNew:L=[] ∨ (c\cliqueUnion L).Nonempty) :
      RunningCliqueList (L++[c])

/- The final theorem will use the actual product of clique determinants and
   actual product of separator determinants, and the analogous pair of entry-wise
   embedded inverse sums. The following two list expressions are ordered by the
   original finite clique order. They are not independent spectral surrogates. -/
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueSeparatorListFrom (u:Finset ι) : List (Finset ι) → List (Finset ι)
  | [] => []
  | c::cs => (c∩u)::cliqueSeparatorListFrom (u∪c) cs

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueSeparatorList (L:List (Finset ι)) : List (Finset ι) :=
  match L with
  | []=>[]
  | c::cs=>cliqueSeparatorListFrom c cs

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueDetRatio (R:Matrix ι ι ℂ) (L:List (Finset ι)) : ℂ :=
  (L.map (fun c=>(cliqueData R c).det)).prod /
    ((cliqueSeparatorList L).map (fun c=>(cliqueData R c).det)).prod

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliquePrecisionSum (R:Matrix ι ι ℂ) (L:List (Finset ι)) (u:Finset ι) :
    Matrix (CliqueVertex u) (CliqueVertex u) ℂ :=
  (L.map (fun c=>cliqueZeroExtend u c (cliqueData R c)⁻¹)).sum -
    ((cliqueSeparatorList L).map (fun c=>cliqueZeroExtend u c (cliqueData R c)⁻¹)).sum


/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueJoinLeftIndex (u c:Finset ι) :
    CliqueSep u c ⊕ CliqueOldOnly u c → CliqueJoinIndex u c
  | .inl x => .inl x
  | .inr x => .inr (.inl x)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueJoinRightIndex (u c:Finset ι) :
    CliqueSep u c ⊕ CliqueNewOnly u c → CliqueJoinIndex u c
  | .inl x => .inl x
  | .inr x => .inr (.inr x)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_equiv_left (u c:Finset ι) (i:CliqueSep u c ⊕ CliqueOldOnly u c) :
    cliqueJoinEquiv u c (cliqueJoinLeftIndex u c i) =
      cliqueInclusion (Finset.subset_union_left : u⊆u∪c) (cliqueLeftEquiv u c i) := by
  cases i <;> rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_equiv_right (u c:Finset ι) (i:CliqueSep u c ⊕ CliqueNewOnly u c) :
    cliqueJoinEquiv u c (cliqueJoinRightIndex u c i) =
      cliqueInclusion (Finset.subset_union_right : c⊆u∪c) (cliqueRightEquiv u c i) := by
  cases i <;> rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_equiv_symm_left (u c:Finset ι) (i:CliqueVertex u) :
    (cliqueJoinEquiv u c).symm (cliqueInclusion (Finset.subset_union_left : u⊆u∪c) i) =
      cliqueJoinLeftIndex u c ((cliqueLeftEquiv u c).symm i) := by
  apply (cliqueJoinEquiv u c).injective
  rw [Equiv.apply_symm_apply,clique_join_equiv_left,Equiv.apply_symm_apply]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_equiv_symm_right (u c:Finset ι) (i:CliqueVertex c) :
    (cliqueJoinEquiv u c).symm (cliqueInclusion (Finset.subset_union_right : c⊆u∪c) i) =
      cliqueJoinRightIndex u c ((cliqueRightEquiv u c).symm i) := by
  apply (cliqueJoinEquiv u c).injective
  rw [Equiv.apply_symm_apply,clique_join_equiv_right,Equiv.apply_symm_apply]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_reindex_posdef {I J:Type*} [Fintype I] [Fintype J]
    (M:Matrix I I ℂ) (e:J≃I) : (M.submatrix e e).PosDef↔M.PosDef := by
  constructor
  · intro h
    have hh:=positive_definite_principal _ h e.symm e.symm.injective
    simpa [Matrix.submatrix_submatrix,Function.comp_def] using hh
  · intro h
    exact positive_definite_principal _ h e e.injective

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueOldA (u c:Finset ι) (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) :
    Matrix (CliqueSep u c) (CliqueSep u c) ℂ :=
  M.submatrix (cliqueLeftEquiv u c ∘ Sum.inl) (cliqueLeftEquiv u c ∘ Sum.inl)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueOldB (u c:Finset ι) (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) :
    Matrix (CliqueSep u c) (CliqueOldOnly u c) ℂ :=
  M.submatrix (cliqueLeftEquiv u c ∘ Sum.inl) (cliqueLeftEquiv u c ∘ Sum.inr)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueOldD (u c:Finset ι) (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) :
    Matrix (CliqueOldOnly u c) (CliqueOldOnly u c) ℂ :=
  M.submatrix (cliqueLeftEquiv u c ∘ Sum.inr) (cliqueLeftEquiv u c ∘ Sum.inr)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueNewA (u c:Finset ι) (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    Matrix (CliqueSep u c) (CliqueSep u c) ℂ :=
  N.submatrix (cliqueRightEquiv u c ∘ Sum.inl) (cliqueRightEquiv u c ∘ Sum.inl)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueNewC (u c:Finset ι) (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    Matrix (CliqueSep u c) (CliqueNewOnly u c) ℂ :=
  N.submatrix (cliqueRightEquiv u c ∘ Sum.inl) (cliqueRightEquiv u c ∘ Sum.inr)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueNewE (u c:Finset ι) (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    Matrix (CliqueNewOnly u c) (CliqueNewOnly u c) ℂ :=
  N.submatrix (cliqueRightEquiv u c ∘ Sum.inr) (cliqueRightEquiv u c ∘ Sum.inr)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_oldA_restriction (u c:Finset ι) (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) :
    cliqueOldA u c M=cliqueSubmatrix (Finset.inter_subset_left : u∩c⊆u) M := rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_newA_restriction (u c:Finset ι) (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    cliqueNewA u c N=cliqueSubmatrix (Finset.inter_subset_right : u∩c⊆c) N := rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_left_partition_blocks (u c:Finset ι) (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (hM:M.IsHermitian) :
    M.submatrix (cliqueLeftEquiv u c) (cliqueLeftEquiv u c) =
      Matrix.fromBlocks (cliqueOldA u c M) (cliqueOldB u c M) (cliqueOldB u c M)ᴴ (cliqueOldD u c M) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · rfl
  · exact (hM.apply _ _).symm
  · rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_right_partition_blocks (u c:Finset ι) (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ)
    (hN:N.IsHermitian) :
    N.submatrix (cliqueRightEquiv u c) (cliqueRightEquiv u c) =
      Matrix.fromBlocks (cliqueNewA u c N) (cliqueNewC u c N) (cliqueNewC u c N)ᴴ (cliqueNewE u c N) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · rfl
  · exact (hN.apply _ _).symm
  · rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueJoinBlock (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    Matrix (CliqueJoinIndex u c) (CliqueJoinIndex u c) ℂ :=
  threeBlockMatrix (cliqueOldA u c M) (cliqueOldB u c M) (cliqueNewC u c N)
    (cliqueOldD u c M) (cliqueNewE u c N)
    (schurCenter (cliqueOldA u c M) (cliqueOldB u c M) (cliqueNewC u c N))

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueJoinMatrix (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    Matrix (CliqueVertex (u∪c)) (CliqueVertex (u∪c)) ℂ :=
  (cliqueJoinBlock u c M N).submatrix (cliqueJoinEquiv u c).symm (cliqueJoinEquiv u c).symm

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_block_left (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) (hM:M.IsHermitian) :
    (cliqueJoinBlock u c M N).submatrix (cliqueJoinLeftIndex u c) (cliqueJoinLeftIndex u c) =
      M.submatrix (cliqueLeftEquiv u c) (cliqueLeftEquiv u c) := by
  rw [clique_left_partition_blocks u c M hM]
  ext i j
  cases i <;> cases j <;> rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_block_right (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) (hN:N.IsHermitian)
    (hA:cliqueOldA u c M=cliqueNewA u c N) :
    (cliqueJoinBlock u c M N).submatrix (cliqueJoinRightIndex u c) (cliqueJoinRightIndex u c) =
      N.submatrix (cliqueRightEquiv u c) (cliqueRightEquiv u c) := by
  rw [clique_right_partition_blocks u c N hN]
  unfold cliqueJoinBlock
  rw [hA]
  ext i j
  cases i <;> cases j <;> rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_actual_left (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) (hM:M.IsHermitian) :
    cliqueSubmatrix (Finset.subset_union_left : u⊆u∪c) (cliqueJoinMatrix u c M N)=M := by
  ext i j
  change cliqueJoinBlock u c M N
    ((cliqueJoinEquiv u c).symm (cliqueInclusion Finset.subset_union_left i))
    ((cliqueJoinEquiv u c).symm (cliqueInclusion Finset.subset_union_left j))=M i j
  rw [clique_join_equiv_symm_left,clique_join_equiv_symm_left]
  change ((cliqueJoinBlock u c M N).submatrix (cliqueJoinLeftIndex u c) (cliqueJoinLeftIndex u c))
    ((cliqueLeftEquiv u c).symm i) ((cliqueLeftEquiv u c).symm j)=_
  rw [clique_join_block_left u c M N hM]
  simp [Matrix.submatrix_apply]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_actual_right (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) (hN:N.IsHermitian)
    (hA:cliqueOldA u c M=cliqueNewA u c N) :
    cliqueSubmatrix (Finset.subset_union_right : c⊆u∪c) (cliqueJoinMatrix u c M N)=N := by
  ext i j
  change cliqueJoinBlock u c M N
    ((cliqueJoinEquiv u c).symm (cliqueInclusion Finset.subset_union_right i))
    ((cliqueJoinEquiv u c).symm (cliqueInclusion Finset.subset_union_right j))=N i j
  rw [clique_join_equiv_symm_right,clique_join_equiv_symm_right]
  change ((cliqueJoinBlock u c M N).submatrix (cliqueJoinRightIndex u c) (cliqueJoinRightIndex u c))
    ((cliqueRightEquiv u c).symm i) ((cliqueRightEquiv u c).symm j)=_
  rw [clique_join_block_right u c M N hN hA]
  simp [Matrix.submatrix_apply]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_actual_pd (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) (hM:M.PosDef) (hN:N.PosDef)
    (hA:cliqueOldA u c M=cliqueNewA u c N) :
    (cliqueJoinMatrix u c M N).PosDef := by
  have hl: (M.submatrix (cliqueLeftEquiv u c) (cliqueLeftEquiv u c)).PosDef :=
    (clique_reindex_posdef _ _).mpr hM
  have hr: (N.submatrix (cliqueRightEquiv u c) (cliqueRightEquiv u c)).PosDef :=
    (clique_reindex_posdef _ _).mpr hN
  rw [clique_left_partition_blocks u c M hM.isHermitian] at hl
  rw [clique_right_partition_blocks u c N hN.isHermitian,←hA] at hr
  apply (clique_reindex_posdef _ _).mpr
  exact schur_center_posdef _ _ _ _ _ hl hr

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_actual_det (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) (hM:M.PosDef) (hN:N.PosDef)
    (hA:cliqueOldA u c M=cliqueNewA u c N) :
    (cliqueJoinMatrix u c M N).det=M.det*N.det/(cliqueOldA u c M).det := by
  have hl:(M.submatrix (cliqueLeftEquiv u c) (cliqueLeftEquiv u c)).PosDef:=
    (clique_reindex_posdef _ _).mpr hM
  rw [clique_left_partition_blocks u c M hM.isHermitian] at hl
  unfold cliqueJoinMatrix
  rw [Matrix.det_submatrix_equiv_self]
  unfold cliqueJoinBlock
  have hf:=schur_center_det_formula (cliqueOldA u c M) (cliqueOldB u c M) (cliqueNewC u c N)
    (cliqueOldD u c M) (cliqueNewE u c N) hl
  have hd1: (Matrix.fromBlocks (cliqueOldA u c M) (cliqueOldB u c M) (cliqueOldB u c M)ᴴ
      (cliqueOldD u c M)).det=M.det := by
    rw [←clique_left_partition_blocks u c M hM.isHermitian,Matrix.det_submatrix_equiv_self]
  have hd2: (Matrix.fromBlocks (cliqueOldA u c M) (cliqueNewC u c N) (cliqueNewC u c N)ᴴ
      (cliqueNewE u c N)).det=N.det := by
    rw [hA,←clique_right_partition_blocks u c N hN.isHermitian,Matrix.det_submatrix_equiv_self]
  let dl : DecidableEq (CliqueSep u c ⊕ CliqueOldOnly u c) :=
    @instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _)
  let dr : DecidableEq (CliqueSep u c ⊕ CliqueNewOnly u c) :=
    @instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _)
  have hd1' : @Matrix.det _ dl _ ℂ _ (Matrix.fromBlocks (cliqueOldA u c M) (cliqueOldB u c M)
      (cliqueOldB u c M)ᴴ (cliqueOldD u c M))=M.det :=
    (det_decEq_independent _ _ _).trans hd1
  have hd2' : @Matrix.det _ dr _ ℂ _ (Matrix.fromBlocks (cliqueOldA u c M) (cliqueNewC u c N)
      (cliqueNewC u c N)ᴴ (cliqueNewE u c N))=N.det :=
    (det_decEq_independent _ _ _).trans hd2
  have hdA : @Matrix.det _ (Classical.decEq _) _ ℂ _ (cliqueOldA u c M)=(cliqueOldA u c M).det :=
    det_decEq_independent _ _ _
  calc
    _ = _ := (det_decEq_independent _ _ _).trans hf
    _ = _ := by rw [hd1',hd2',hdA]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_candidate_left_blocks (u c:Finset ι) (Q:Matrix (CliqueVertex (u∪c)) (CliqueVertex (u∪c)) ℂ)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (h:cliqueSubmatrix (Finset.subset_union_left : u⊆u∪c) Q=M) :
    (Q.submatrix (cliqueJoinEquiv u c) (cliqueJoinEquiv u c)).submatrix
      (cliqueJoinLeftIndex u c) (cliqueJoinLeftIndex u c)=M.submatrix (cliqueLeftEquiv u c) (cliqueLeftEquiv u c) := by
  ext i j
  change Q (cliqueJoinEquiv u c (cliqueJoinLeftIndex u c i))
    (cliqueJoinEquiv u c (cliqueJoinLeftIndex u c j))=_
  rw [clique_join_equiv_left,clique_join_equiv_left,←h]
  rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_candidate_right_blocks (u c:Finset ι) (Q:Matrix (CliqueVertex (u∪c)) (CliqueVertex (u∪c)) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ)
    (h:cliqueSubmatrix (Finset.subset_union_right : c⊆u∪c) Q=N) :
    (Q.submatrix (cliqueJoinEquiv u c) (cliqueJoinEquiv u c)).submatrix
      (cliqueJoinRightIndex u c) (cliqueJoinRightIndex u c)=N.submatrix (cliqueRightEquiv u c) (cliqueRightEquiv u c) := by
  ext i j
  change Q (cliqueJoinEquiv u c (cliqueJoinRightIndex u c i))
    (cliqueJoinEquiv u c (cliqueJoinRightIndex u c j))=_
  rw [clique_join_equiv_right,clique_join_equiv_right,←h]
  rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueCandidateCross (u c:Finset ι)
    (Q:Matrix (CliqueVertex (u∪c)) (CliqueVertex (u∪c)) ℂ) :
    Matrix (CliqueOldOnly u c) (CliqueNewOnly u c) ℂ :=
  Q.submatrix (cliqueJoinEquiv u c ∘ Sum.inr ∘ Sum.inl)
    (cliqueJoinEquiv u c ∘ Sum.inr ∘ Sum.inr)

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_candidate_three_blocks (u c:Finset ι) (Q:Matrix (CliqueVertex (u∪c)) (CliqueVertex (u∪c)) ℂ)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ)
    (hQ:Q.IsHermitian) (hM:M.IsHermitian) (hN:N.IsHermitian)
    (hl:cliqueSubmatrix (Finset.subset_union_left : u⊆u∪c) Q=M)
    (hr:cliqueSubmatrix (Finset.subset_union_right : c⊆u∪c) Q=N) :
    Q.submatrix (cliqueJoinEquiv u c) (cliqueJoinEquiv u c)=
      threeBlockMatrix (cliqueOldA u c M) (cliqueOldB u c M) (cliqueNewC u c N)
        (cliqueOldD u c M) (cliqueNewE u c N) (cliqueCandidateCross u c Q) := by
  have hL:=clique_candidate_left_blocks u c Q M hl
  have hR:=clique_candidate_right_blocks u c Q N hr
  rw [clique_left_partition_blocks u c M hM] at hL
  rw [clique_right_partition_blocks u c N hN] at hR
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact congrFun (congrFun hL (.inl i)) (.inl j)
  · rcases j with j|j
    · exact congrFun (congrFun hL (.inl i)) (.inr j)
    · exact congrFun (congrFun hR (.inl i)) (.inr j)
  · rcases i with i|i
    · exact congrFun (congrFun hL (.inr i)) (.inl j)
    · exact congrFun (congrFun hR (.inr i)) (.inl j)
  · rcases i with i|i <;> rcases j with j|j
    · exact congrFun (congrFun hL (.inr i)) (.inr j)
    · rfl
    · exact (hQ.apply _ _).symm
    · exact congrFun (congrFun hR (.inr i)) (.inr j)

set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_actual_maximum (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) (hM:M.PosDef) (hN:N.PosDef)
    (hA:cliqueOldA u c M=cliqueNewA u c N)
    (Q:Matrix (CliqueVertex (u∪c)) (CliqueVertex (u∪c)) ℂ) (hQ:Q.PosSemidef)
    (hl:cliqueSubmatrix (Finset.subset_union_left : u⊆u∪c) Q=M)
    (hr:cliqueSubmatrix (Finset.subset_union_right : c⊆u∪c) Q=N) :
    Q.det.re≤(cliqueJoinMatrix u c M N).det.re ∧
      (Q.det.re=(cliqueJoinMatrix u c M N).det.re ↔ Q=cliqueJoinMatrix u c M N) := by
  have hL:(M.submatrix (cliqueLeftEquiv u c) (cliqueLeftEquiv u c)).PosDef:=
    (clique_reindex_posdef _ _).mpr hM
  have hR:(N.submatrix (cliqueRightEquiv u c) (cliqueRightEquiv u c)).PosDef:=
    (clique_reindex_posdef _ _).mpr hN
  rw [clique_left_partition_blocks u c M hM.isHermitian] at hL
  rw [clique_right_partition_blocks u c N hN.isHermitian,←hA] at hR
  have hB:=clique_candidate_three_blocks u c Q M N hQ.isHermitian hM.isHermitian hN.isHermitian hl hr
  have hP:=(hQ.submatrix (cliqueJoinEquiv u c))
  rw [hB] at hP
  have hm:=schur_maximum_det _ _ _ _ _ hL hR (cliqueCandidateCross u c Q) hP
  have hdet:=congrArg Matrix.det hB
  rw [Matrix.det_submatrix_equiv_self] at hdet
  let dj : DecidableEq (CliqueJoinIndex u c) :=
    @instDecidableEqSum _ _ (Classical.decEq _) (@instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _))
  have hdet' : Q.det=@Matrix.det _ dj _ ℂ _
      (threeBlockMatrix (cliqueOldA u c M) (cliqueOldB u c M) (cliqueNewC u c N)
        (cliqueOldD u c M) (cliqueNewE u c N) (cliqueCandidateCross u c Q)) :=
    hdet.trans (det_decEq_independent _ _ _)
  have hd2:(cliqueJoinMatrix u c M N).det=(cliqueJoinBlock u c M N).det :=
    Matrix.det_submatrix_equiv_self _ _
  have hd2' : (cliqueJoinMatrix u c M N).det=@Matrix.det _ dj _ ℂ _ (cliqueJoinBlock u c M N) :=
    hd2.trans (det_decEq_independent _ _ _)
  unfold cliqueJoinBlock at hd2'
  rw [←hdet',←hd2'] at hm
  refine ⟨hm.1,?_⟩
  constructor
  · intro h
    have hf:=hm.2.mp h
    rw [hf] at hB
    ext i j
    have hv:=congrFun (congrFun hB ((cliqueJoinEquiv u c).symm i)) ((cliqueJoinEquiv u c).symm j)
    simpa [cliqueJoinMatrix,cliqueJoinBlock,Matrix.submatrix_apply] using hv
  · intro h
    rw [h]


set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_pad_old (u c:Finset ι) (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) :
    (cliqueZeroExtend (u∪c) u M).submatrix (cliqueJoinEquiv u c) (cliqueJoinEquiv u c) =
      cliqueLeftPad (M.submatrix (cliqueLeftEquiv u c) (cliqueLeftEquiv u c)) := by
  ext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  all_goals
    have hi:=i.property
    have hj:=j.property
    simp only [Finset.mem_inter,Finset.mem_sdiff] at hi hj
    simp_all [cliqueZeroExtend,cliqueJoinEquiv,cliqueLeftEquiv,cliqueLeftPad,Matrix.submatrix_apply]

set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_pad_new (u c:Finset ι) (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    (cliqueZeroExtend (u∪c) c N).submatrix (cliqueJoinEquiv u c) (cliqueJoinEquiv u c) =
      cliqueRightPad (N.submatrix (cliqueRightEquiv u c) (cliqueRightEquiv u c)) := by
  ext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  all_goals
    have hi:=i.property
    have hj:=j.property
    simp only [Finset.mem_inter,Finset.mem_sdiff] at hi hj
    simp_all [cliqueZeroExtend,cliqueJoinEquiv,cliqueRightEquiv,cliqueRightPad,Matrix.submatrix_apply]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_pad_separator (u c:Finset ι) (A:Matrix (CliqueSep u c) (CliqueSep u c) ℂ) :
    (cliqueZeroExtend (u∪c) (u∩c) A).submatrix (cliqueJoinEquiv u c) (cliqueJoinEquiv u c) =
      cliqueCommonPad A := by
  ext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  all_goals
    have hi:=i.property
    have hj:=j.property
    simp only [Finset.mem_inter,Finset.mem_sdiff] at hi hj
    simp_all [cliqueZeroExtend,cliqueJoinEquiv,cliqueCommonPad,Matrix.submatrix_apply,Finset.mem_inter]

set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_join_actual_inverse (u c:Finset ι)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ)
    (N:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) (hM:M.PosDef) (hN:N.PosDef)
    (hA:cliqueOldA u c M=cliqueNewA u c N) :
    (cliqueJoinMatrix u c M N)⁻¹ =
      cliqueZeroExtend (u∪c) u M⁻¹+cliqueZeroExtend (u∪c) c N⁻¹-
        cliqueZeroExtend (u∪c) (u∩c) (cliqueOldA u c M)⁻¹ := by
  have hl:(M.submatrix (cliqueLeftEquiv u c) (cliqueLeftEquiv u c)).PosDef:=
    (clique_reindex_posdef _ _).mpr hM
  have hr:(N.submatrix (cliqueRightEquiv u c) (cliqueRightEquiv u c)).PosDef:=
    (clique_reindex_posdef _ _).mpr hN
  rw [clique_left_partition_blocks u c M hM.isHermitian] at hl
  rw [clique_right_partition_blocks u c N hN.isHermitian,←hA] at hr
  have hh:=schur_center_inverse_actual_embedding _ _ _ _ _ hl hr
  let dj : DecidableEq (CliqueJoinIndex u c) :=
    @instDecidableEqSum _ _ (Classical.decEq _) (@instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _))
  let dl : DecidableEq (CliqueSep u c ⊕ CliqueOldOnly u c) :=
    @instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _)
  let dr : DecidableEq (CliqueSep u c ⊕ CliqueNewOnly u c) :=
    @instDecidableEqSum _ _ (Classical.decEq _) (Classical.decEq _)
  have hj : @Inv.inv _ (@Matrix.inv _ ℂ _ dj _) (cliqueJoinBlock u c M N) =
      (cliqueJoinBlock u c M N)⁻¹ := matrix_inv_decEq_independent _ _ _
  have hli : @Inv.inv _ (@Matrix.inv _ ℂ _ dl _) (Matrix.fromBlocks (cliqueOldA u c M)
      (cliqueOldB u c M) (cliqueOldB u c M)ᴴ (cliqueOldD u c M)) =
      M⁻¹.submatrix (cliqueLeftEquiv u c) (cliqueLeftEquiv u c) :=
    (matrix_inv_decEq_independent _ _ _).trans (by
      rw [←clique_left_partition_blocks u c M hM.isHermitian,Matrix.inv_submatrix_equiv])
  have hri : @Inv.inv _ (@Matrix.inv _ ℂ _ dr _) (Matrix.fromBlocks (cliqueOldA u c M)
      (cliqueNewC u c N) (cliqueNewC u c N)ᴴ (cliqueNewE u c N)) =
      N⁻¹.submatrix (cliqueRightEquiv u c) (cliqueRightEquiv u c) :=
    (matrix_inv_decEq_independent _ _ _).trans (by
      rw [hA,←clique_right_partition_blocks u c N hN.isHermitian,Matrix.inv_submatrix_equiv])
  have hai : @Inv.inv _ (@Matrix.inv _ ℂ _ (Classical.decEq _) _) (cliqueOldA u c M) =
      (cliqueOldA u c M)⁻¹ := matrix_inv_decEq_independent _ _ _
  have hj' := hj
  unfold cliqueJoinBlock at hj'
  rw [hj',hli,hri,hai,←clique_zero_pad_old,←clique_zero_pad_new,←clique_zero_pad_separator] at hh
  change (cliqueJoinBlock u c M N)⁻¹ = _ at hh
  rw [cliqueJoinMatrix,Matrix.inv_submatrix_equiv,hh]
  ext i j
  simp [Matrix.submatrix_apply]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_submatrix_psd {u c:Finset ι} (h:c⊆u)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) (hM:M.PosSemidef) :
    (cliqueSubmatrix h M).PosSemidef := hM.submatrix _

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_submatrix_pd {u c:Finset ι} (h:c⊆u)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) (hM:M.PosDef) :
    (cliqueSubmatrix h M).PosDef := positive_definite_principal _ hM _ (cliqueInclusion h).injective

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_subdata_eq {u c:Finset ι} (h:c⊆u) (R:Matrix ι ι ℂ) :
    cliqueSubmatrix h (cliqueData R u)=cliqueData R c := rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_submatrix_psd_singular_whole {u c:Finset ι} (h:c⊆u)
    (M:Matrix (CliqueVertex u) (CliqueVertex u) ℂ) (hM:M.PosSemidef)
    (hC:(cliqueSubmatrix h M).det=0) : M.det=0 := by
  by_contra hd
  have hPD : M.PosDef := by
    apply psd_nonzero_det_posdef M hM
    intro hz
    exact hd ((det_decEq_independent M _ _).trans hz)
  exact (ne_of_gt (clique_submatrix_pd h M hPD).det_pos) hC

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_extend_add (u c:Finset ι)
    (A B:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    cliqueZeroExtend u c (A+B)=cliqueZeroExtend u c A+cliqueZeroExtend u c B := by
  ext i j
  by_cases hi:i.val∈c <;> by_cases hj:j.val∈c <;> simp [cliqueZeroExtend,hi,hj]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_extend_sub (u c:Finset ι)
    (A B:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    cliqueZeroExtend u c (A-B)=cliqueZeroExtend u c A-cliqueZeroExtend u c B := by
  ext i j
  by_cases hi:i.val∈c <;> by_cases hj:j.val∈c <;> simp [cliqueZeroExtend,hi,hj]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_extend_zero (u c:Finset ι) :
    cliqueZeroExtend u c (0:Matrix (CliqueVertex c) (CliqueVertex c) ℂ)=0 := by
  ext i j
  simp [cliqueZeroExtend]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_extend_trans (u v c:Finset ι) (hc:c⊆v)
    (A:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) :
    cliqueZeroExtend u v (cliqueZeroExtend v c A)=cliqueZeroExtend u c A := by
  ext i j
  by_cases hi:i.val∈c <;> by_cases hj:j.val∈c <;>
    by_cases hvi:i.val∈v <;> by_cases hvj:j.val∈v <;>
    simp_all [cliqueZeroExtend]
  all_goals first | exact False.elim (hvi (hc hi)) | exact False.elim (hvj (hc hj))

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_extend_list_sum (u c:Finset ι)
    (L:List (Matrix (CliqueVertex c) (CliqueVertex c) ℂ)) :
    cliqueZeroExtend u c L.sum=(L.map (cliqueZeroExtend u c)).sum := by
  induction L with
  | nil=>simp [clique_zero_extend_zero]
  | cons A L ih=>simp [clique_zero_extend_add,ih]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueAllSeparators (L:List (Finset ι)) := cliqueSeparatorListFrom (∅:Finset ι) L

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_separator_from_append (u:Finset ι) (L:List (Finset ι)) (c:Finset ι) :
    cliqueSeparatorListFrom u (L++[c])=
      cliqueSeparatorListFrom u L ++ [c∩(u∪cliqueUnion L)] := by
  induction L generalizing u with
  | nil=>simp [cliqueSeparatorListFrom,cliqueUnion]
  | cons a L ih=>
    simp only [List.cons_append,cliqueSeparatorListFrom,clique_union_cons,ih,Finset.union_assoc]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_all_separators_snoc (L:List (Finset ι)) (c:Finset ι) :
    cliqueAllSeparators (L++[c])=cliqueAllSeparators L++[c∩cliqueUnion L] := by
  simp [cliqueAllSeparators,clique_separator_from_append]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_separator_all_first_empty (c:Finset ι) (L:List (Finset ι)) :
    cliqueAllSeparators (c::L)=∅::cliqueSeparatorList (c::L) := by
  simp [cliqueAllSeparators,cliqueSeparatorList,cliqueSeparatorListFrom]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_sep_from_subset_current (u:Finset ι) (L:List (Finset ι)) (a:Finset ι)
    (ha:a∈cliqueSeparatorListFrom u L) : ∃ c∈L,a⊆c := by
  induction L generalizing u with
  | nil=>simp [cliqueSeparatorListFrom] at ha
  | cons c L ih=>
    simp only [cliqueSeparatorListFrom,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact ⟨c,List.mem_cons_self,_root_.Finset.inter_subset_left⟩
    · obtain ⟨d,hd,hsub⟩:=ih (u∪c) ha
      exact ⟨d,List.mem_cons_of_mem _ hd,hsub⟩

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_separator_in_clique (L:List (Finset ι)) (a:Finset ι)
    (ha:a∈cliqueAllSeparators L) : ∃ c∈L,a⊆c :=
  clique_sep_from_subset_current _ _ _ ha

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueAllDetRatio (R:Matrix ι ι ℂ) (L:List (Finset ι)) : ℂ :=
  (L.map (fun c=>(cliqueData R c).det)).prod /
    ((cliqueAllSeparators L).map (fun c=>(cliqueData R c).det)).prod

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueAllPrecisionSum (R:Matrix ι ι ℂ) (L:List (Finset ι)) (u:Finset ι) :
    Matrix (CliqueVertex u) (CliqueVertex u) ℂ :=
  (L.map (fun c=>cliqueZeroExtend u c (cliqueData R c)⁻¹)).sum -
    ((cliqueAllSeparators L).map (fun c=>cliqueZeroExtend u c (cliqueData R c)⁻¹)).sum

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_empty_data_det (R:Matrix ι ι ℂ) :
    (cliqueData R (∅:Finset ι)).det=1 := by
  haveI : IsEmpty (CliqueVertex (∅:Finset ι)):=⟨fun x=>Finset.notMem_empty _ x.property⟩
  simp

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_empty_zero_embed (R:Matrix ι ι ℂ) (u:Finset ι) :
    cliqueZeroExtend u ∅ (cliqueData R (∅:Finset ι))⁻¹=0 := by
  ext i j
  simp [cliqueZeroExtend]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_det_all_eq_original (R:Matrix ι ι ℂ) (L:List (Finset ι)) :
    cliqueAllDetRatio R L=cliqueDetRatio R L := by
  cases L with
  | nil=>rfl
  | cons c L=>
    unfold cliqueAllDetRatio cliqueDetRatio
    rw [clique_separator_all_first_empty]
    simp [clique_empty_data_det]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_precision_all_eq_original (R:Matrix ι ι ℂ) (L:List (Finset ι)) (u:Finset ι) :
    cliqueAllPrecisionSum R L u=cliquePrecisionSum R L u := by
  cases L with
  | nil=>rfl
  | cons c L=>
    unfold cliqueAllPrecisionSum cliquePrecisionSum
    rw [clique_separator_all_first_empty]
    simp only [List.map_cons,List.sum_cons,clique_empty_zero_embed,zero_add]


/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_det_all_snoc (R:Matrix ι ι ℂ) (L:List (Finset ι)) (c:Finset ι) :
    cliqueAllDetRatio R (L++[c]) =
      cliqueAllDetRatio R L*((cliqueData R c).det/(cliqueData R (cliqueUnion L∩c)).det) := by
  unfold cliqueAllDetRatio
  rw [clique_all_separators_snoc,List.map_append,List.prod_append,List.map_append,List.prod_append]
  rw [Finset.inter_comm c (cliqueUnion L)]
  simp [div_mul_div_comm]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_extend_map_sum (R:Matrix ι ι ℂ) (u v:Finset ι) (L:List (Finset ι))
    (hL:∀ d∈L,d⊆v) :
    cliqueZeroExtend u v ((L.map (fun d=>cliqueZeroExtend v d (cliqueData R d)⁻¹)).sum)=
      (L.map (fun d=>cliqueZeroExtend u d (cliqueData R d)⁻¹)).sum := by
  induction L with
  | nil=>simp [clique_zero_extend_zero]
  | cons a L ih=>
    simp only [List.map_cons,List.sum_cons,clique_zero_extend_add]
    rw [clique_zero_extend_trans u v a (hL a List.mem_cons_self),
      ih (fun d hd=>hL d (List.mem_cons_of_mem _ hd))]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_precision_all_snoc (R:Matrix ι ι ℂ) (L:List (Finset ι)) (c:Finset ι) :
    cliqueAllPrecisionSum R (L++[c]) (cliqueUnion L∪c)=
      cliqueZeroExtend (cliqueUnion L∪c) (cliqueUnion L) (cliqueAllPrecisionSum R L (cliqueUnion L))+
      cliqueZeroExtend (cliqueUnion L∪c) c (cliqueData R c)⁻¹-
      cliqueZeroExtend (cliqueUnion L∪c) (cliqueUnion L∩c) (cliqueData R (cliqueUnion L∩c))⁻¹ := by
  have hc : ∀ a∈L,a⊆cliqueUnion L := fun a ha=>clique_contains_into_union L a ha
  have hs : ∀ a∈cliqueAllSeparators L,a⊆cliqueUnion L := by
    intro a ha
    obtain ⟨d,hd,hs⟩:=clique_separator_in_clique L a ha
    exact hs.trans (hc d hd)
  unfold cliqueAllPrecisionSum
  rw [clique_zero_extend_sub,clique_zero_extend_map_sum R _ _ _ hc,
    clique_zero_extend_map_sum R _ _ _ hs,clique_all_separators_snoc]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [Finset.inter_comm c (cliqueUnion L)]
  abel

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_zero_extend_absent (u c:Finset ι)
    (A:Matrix (CliqueVertex c) (CliqueVertex c) ℂ) (i j:CliqueVertex u)
    (h:¬(i.val∈c ∧ j.val∈c)) :
    cliqueZeroExtend u c A i j=0 := by
  by_cases hi:i.val∈c <;> by_cases hj:j.val∈c <;> simp_all [cliqueZeroExtend]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_sum_off_support (R:Matrix ι ι ℂ) (u:Finset ι) (L:List (Finset ι))
    (i j:CliqueVertex u) (h:∀ d∈L,¬(i.val∈d ∧ j.val∈d)) :
    ((L.map (fun d=>cliqueZeroExtend u d (cliqueData R d)⁻¹)).sum) i j=0 := by
  induction L with
  | nil=>simp
  | cons d L ih=>
    simp only [List.map_cons,List.sum_cons,Matrix.add_apply]
    rw [clique_zero_extend_absent u d _ i j (h d List.mem_cons_self),
      ih (fun c hc=>h c (List.mem_cons_of_mem _ hc)),add_zero]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_precision_all_off_support (R:Matrix ι ι ℂ) (u:Finset ι) (L:List (Finset ι))
    (i j:CliqueVertex u) (h:¬∃ d∈L,i.val∈d ∧ j.val∈d) :
    cliqueAllPrecisionSum R L u i j=0 := by
  have hc:∀ d∈L,¬(i.val∈d ∧ j.val∈d):=fun d hd hmem=>h ⟨d,hd,hmem⟩
  have hs:∀ a∈cliqueAllSeparators L,¬(i.val∈a ∧ j.val∈a) := by
    intro a ha hm
    obtain ⟨d,hd,hsub⟩:=clique_separator_in_clique L a ha
    exact hc d hd ⟨hsub hm.1,hsub hm.2⟩
  unfold cliqueAllPrecisionSum
  rw [Matrix.sub_apply,clique_sum_off_support R u L i j hc,
    clique_sum_off_support R u (cliqueAllSeparators L) i j hs]
  simp

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_prefix_separator_exact (R:Matrix ι ι ℂ) (L:List (Finset ι)) (c:Finset ι)
    (M:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ)
    (hFit:cliqueDataFit R L M)
    (hSep:L=[] ∨ ∃ p∈L,c∩cliqueUnion L⊆p) :
    cliqueOldA (cliqueUnion L) c M=cliqueData R (cliqueUnion L∩c) := by
  ext i j
  change M ⟨i.val,(Finset.mem_inter.mp i.property).1⟩ ⟨j.val,(Finset.mem_inter.mp j.property).1⟩=R i.val j.val
  rcases hSep with hnil|⟨p,hp,hsub⟩
  · subst L
    have he: i.val∈cliqueUnion ([]:List (Finset ι)):=(Finset.mem_inter.mp i.property).1
    exact False.elim (Finset.notMem_empty _ he)
  · exact hFit _ _ ⟨p,hp,hsub (by simpa [Finset.inter_comm] using i.property),
      hsub (by simpa [Finset.inter_comm] using j.property)⟩

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_new_separator_exact (R:Matrix ι ι ℂ) (u c:Finset ι) :
    cliqueNewA u c (cliqueData R c)=cliqueData R (u∩c) := rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_fit_join_actual (R:Matrix ι ι ℂ) (L:List (Finset ι)) (c:Finset ι)
    (M:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ)
    (K:Matrix (CliqueVertex (cliqueUnion L∪c)) (CliqueVertex (cliqueUnion L∪c)) ℂ)
    (hFit:cliqueDataFit R L M)
    (hl:cliqueSubmatrix (Finset.subset_union_left : cliqueUnion L⊆cliqueUnion L∪c) K=M)
    (hr:cliqueSubmatrix (Finset.subset_union_right : c⊆cliqueUnion L∪c) K=cliqueData R c) :
    cliqueDataFitOn R (L++[c]) (cliqueUnion L∪c) K := by
  intro i j h
  obtain ⟨d,hd,hi,hj⟩:=h
  rcases List.mem_append.mp hd with hd|hd
  · have hsub:=clique_contains_into_union L d hd
    let x:CliqueVertex (cliqueUnion L):=⟨i.val,hsub hi⟩
    let y:CliqueVertex (cliqueUnion L):=⟨j.val,hsub hj⟩
    have hx:cliqueInclusion Finset.subset_union_left x=i:=Subtype.ext rfl
    have hy:cliqueInclusion Finset.subset_union_left y=j:=Subtype.ext rfl
    rw [←hx,←hy]
    change cliqueSubmatrix Finset.subset_union_left K x y=_
    rw [hl]
    exact hFit x y ⟨d,hd,hi,hj⟩
  · have he:d=c:=by simpa using hd
    subst d
    let x:CliqueVertex c:=⟨i.val,hi⟩
    let y:CliqueVertex c:=⟨j.val,hj⟩
    have hx:cliqueInclusion Finset.subset_union_right x=i:=Subtype.ext rfl
    have hy:cliqueInclusion Finset.subset_union_right y=j:=Subtype.ext rfl
    rw [←hx,←hy]
    change cliqueSubmatrix Finset.subset_union_right K x y=_
    rw [hr]
    rfl

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_fit_restrict_old (R:Matrix ι ι ℂ) (L:List (Finset ι)) (c:Finset ι)
    (K:Matrix (CliqueVertex (cliqueUnion L∪c)) (CliqueVertex (cliqueUnion L∪c)) ℂ)
    (hFit:cliqueDataFitOn R (L++[c]) (cliqueUnion L∪c) K) :
    cliqueDataFit R L (cliqueSubmatrix (Finset.subset_union_left : cliqueUnion L⊆cliqueUnion L∪c) K) := by
  intro i j h
  obtain ⟨d,hd,hi,hj⟩:=h
  exact hFit _ _ ⟨d,List.mem_append_left _ hd,hi,hj⟩

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_fit_restrict_new (R:Matrix ι ι ℂ) (L:List (Finset ι)) (c:Finset ι)
    (K:Matrix (CliqueVertex (cliqueUnion L∪c)) (CliqueVertex (cliqueUnion L∪c)) ℂ)
    (hFit:cliqueDataFitOn R (L++[c]) (cliqueUnion L∪c) K) :
    cliqueSubmatrix (Finset.subset_union_right : c⊆cliqueUnion L∪c) K=cliqueData R c := by
  ext i j
  exact hFit _ _ ⟨c,List.mem_append_right _ List.mem_cons_self,i.property,j.property⟩

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_positive_det_div_real (a b:ℂ) (ha:0<a) (hb:0<b) :
    0<(a/b).re ∧ (a/b).im=0 := by
  obtain ⟨ha',hai⟩:=Complex.pos_iff.mp ha
  obtain ⟨hb',hbi⟩:=Complex.pos_iff.mp hb
  have hai':a.im=0:=hai.symm
  have hbi':b.im=0:=hbi.symm
  rw [Complex.div_re,Complex.div_im,Complex.normSq_apply,hai',hbi']
  simp only [mul_zero,zero_mul,add_zero,sub_zero,zero_div]
  exact ⟨div_pos (mul_pos ha' hb') (mul_pos hb' hb'),trivial⟩

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def CliqueCompletionSpecification (R:Matrix ι ι ℂ) (L:List (Finset ι))
    (M:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ) : Prop :=
  M.PosDef ∧ cliqueDataFit R L M ∧
  M.det=cliqueAllDetRatio R L ∧ M⁻¹=cliqueAllPrecisionSum R L (cliqueUnion L) ∧
  (∀ Q:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ,
    Q.PosSemidef → cliqueDataFit R L Q →
    Q.det.re≤M.det.re ∧ (Q.det.re=M.det.re ↔ Q=M))

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_completion_nil (R:Matrix ι ι ℂ) :
    ∃ M:Matrix (CliqueVertex (cliqueUnion ([]:List (Finset ι)))) (CliqueVertex (cliqueUnion [])) ℂ,
    CliqueCompletionSpecification R [] M := by
  haveI : IsEmpty (CliqueVertex (cliqueUnion ([]:List (Finset ι)))) :=
    ⟨fun i=>Finset.notMem_empty _ i.property⟩
  refine ⟨1,Matrix.PosDef.one,?_,?_,?_,?_⟩
  · intro i
    exact isEmptyElim i
  · simp [cliqueAllDetRatio,cliqueAllSeparators,cliqueSeparatorListFrom]
  · ext i
    exact isEmptyElim i
  · intro Q hQ hfit
    have he:Q=1:=by ext i;exact isEmptyElim i
    rw [he]
    simp

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_completion_snoc_actual (R:Matrix ι ι ℂ) (L:List (Finset ι)) (c:Finset ι)
    (M:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ)
    (hM:CliqueCompletionSpecification R L M) (hC:(cliqueData R c).PosDef)
    (hSep:L=[] ∨ ∃ p∈L,c∩cliqueUnion L⊆p) :
    ∃ K:Matrix (CliqueVertex (cliqueUnion L∪c)) (CliqueVertex (cliqueUnion L∪c)) ℂ,
      K.PosDef ∧ cliqueDataFitOn R (L++[c]) (cliqueUnion L∪c) K ∧
      K.det=cliqueAllDetRatio R (L++[c]) ∧
      K⁻¹=cliqueAllPrecisionSum R (L++[c]) (cliqueUnion L∪c) ∧
      (∀ Q:Matrix (CliqueVertex (cliqueUnion L∪c)) (CliqueVertex (cliqueUnion L∪c)) ℂ,
        Q.PosSemidef → cliqueDataFitOn R (L++[c]) (cliqueUnion L∪c) Q →
        Q.det.re≤K.det.re ∧ (Q.det.re=K.det.re ↔ Q=K)) := by
  obtain ⟨hMPD,hMFit,hMdet,hMinv,hMmax⟩:=hM
  let u:=cliqueUnion L
  let N:=cliqueData R c
  have hA:=clique_prefix_separator_exact R L c M hMFit hSep
  have hA' : cliqueOldA u c M=cliqueNewA u c N := hA.trans (clique_new_separator_exact R u c).symm
  have hS : (cliqueData R (u∩c)).PosDef := by
    rw [←hA,clique_oldA_restriction]
    exact clique_submatrix_pd _ M hMPD
  let K:=cliqueJoinMatrix u c M N
  have hKPD:K.PosDef:=clique_join_actual_pd u c M N hMPD hC hA'
  have hKl:=clique_join_actual_left u c M N hMPD.isHermitian
  have hKr:=clique_join_actual_right u c M N hC.isHermitian hA'
  have hKd:K.det=M.det*N.det/(cliqueOldA u c M).det := clique_join_actual_det u c M N hMPD hC hA'
  refine ⟨K,hKPD,clique_fit_join_actual R L c M K hMFit hKl hKr,?_,?_,?_⟩
  · rw [hKd,hA,hMdet,clique_det_all_snoc]
    unfold N
    ring
  · change (cliqueJoinMatrix u c M N)⁻¹=_
    rw [clique_join_actual_inverse u c M N hMPD hC hA',hA,hMinv,
      clique_precision_all_snoc]
  · intro Q hQ hQfit
    let P:=cliqueSubmatrix (Finset.subset_union_left : u⊆u∪c) Q
    have hPPSD:P.PosSemidef:=clique_submatrix_psd (Finset.subset_union_left:u⊆u∪c) Q hQ
    have hPfit:=clique_fit_restrict_old R L c Q hQfit
    have hQr : cliqueSubmatrix (Finset.subset_union_right : c⊆u∪c) Q=N:=
      clique_fit_restrict_new R L c Q hQfit
    by_cases hz:P.det=0
    · have hQzero:Q.det=0:=clique_submatrix_psd_singular_whole (Finset.subset_union_left:u⊆u∪c) Q hQ hz
      have hk0:(0:ℝ)<K.det.re:=(Complex.pos_iff.mp hKPD.det_pos).1
      refine ⟨by rw [hQzero,Complex.zero_re];exact hk0.le,?_⟩
      constructor
      · intro he
        rw [hQzero,Complex.zero_re] at he
        exact False.elim (hk0.ne' he.symm)
      · intro he
        rw [he]
    · have hPPD : P.PosDef := by
        apply psd_nonzero_det_posdef P hPPSD
        intro hn
        exact hz ((det_decEq_independent P _ _).trans hn)
      have hPA:=clique_prefix_separator_exact R L c P hPfit hSep
      have hPA':cliqueOldA u c P=cliqueNewA u c N:=hPA.trans (clique_new_separator_exact R u c).symm
      let J:=cliqueJoinMatrix u c P N
      have hStep:=clique_join_actual_maximum u c P N hPPD hC hPA' Q hQ rfl hQr
      have hPrev:=hMmax P hPPSD hPfit
      have hJd:J.det=P.det*N.det/(cliqueOldA u c P).det:=clique_join_actual_det u c P N hPPD hC hPA'
      let a:=N.det/(cliqueData R (u∩c)).det
      obtain ⟨ha,hai⟩:=clique_positive_det_div_real N.det _ hC.det_pos hS.det_pos
      have hKre:K.det.re=M.det.re*a.re := by
        rw [hKd,hA,mul_div_assoc]
        change (M.det*a).re=_
        simp [Complex.mul_re,show a.im=0 from hai]
      have hJre:J.det.re=P.det.re*a.re := by
        rw [hJd,hPA,mul_div_assoc]
        change (P.det*a).re=_
        simp [Complex.mul_re,show a.im=0 from hai]
      have hJle:J.det.re≤K.det.re:=by
        rw [hJre,hKre]
        exact mul_le_mul_of_nonneg_right hPrev.1 ha.le
      refine ⟨hStep.1.trans hJle,?_⟩
      constructor
      · intro he
        have heJ:Q.det.re=J.det.re:=by linarith [hStep.1,hJle]
        have heK:J.det.re=K.det.re:=by linarith [hStep.1,hJle]
        rw [hJre,hKre] at heK
        have heP:P.det.re=M.det.re:=mul_right_cancel₀ (show a.re≠0 from ha.ne') heK
        have hPM:P=M:=hPrev.2.mp heP
        have hQJ:Q=J:=hStep.2.mp heJ
        rw [hQJ]
        change cliqueJoinMatrix u c P N=cliqueJoinMatrix u c M N
        rw [hPM]
      · intro he
        rw [he]

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_completion_running (R:Matrix ι ι ℂ) (L:List (Finset ι))
    (hL:RunningCliqueList L)
    (hPD:∀ c∈L,(cliqueData R c).PosDef) :
    ∃ M:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ,
      CliqueCompletionSpecification R L M := by
  induction hL with
  | empty=>exact clique_completion_nil R
  | snoc L c hL hSep hNew ih=>
    obtain ⟨M,hM⟩:=ih (fun d hd=>hPD d (List.mem_append_left _ hd))
    have hC:=hPD c (List.mem_append_right _ List.mem_cons_self)
    have hh:=clique_completion_snoc_actual R L c M hM hC hSep
    unfold CliqueCompletionSpecification cliqueDataFit
    rw [clique_union_snoc]
    exact hh

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_source_corollary_234 (R:Matrix ι ι ℂ) (L:List (Finset ι))
    (hL:RunningCliqueList L) (hPD:∀ c∈L,(cliqueData R c).PosDef) :
    ∃ M:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ,
      M.PosDef ∧ cliqueDataFit R L M ∧
      M.det=cliqueDetRatio R L ∧ M⁻¹=cliquePrecisionSum R L (cliqueUnion L) ∧
      (∀ Q:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ,
        Q.PosSemidef → cliqueDataFit R L Q →
        Q.det.re≤M.det.re ∧ (Q.det.re=M.det.re ↔ Q=M)) ∧
      (∀ i j:CliqueVertex (cliqueUnion L),
        (¬∃ d∈L,i.val∈d ∧ j.val∈d) → M⁻¹ i j=0) := by
  obtain ⟨M,hM,hFit,hDet,hInv,hOpt⟩:=clique_completion_running R L hL hPD
  refine ⟨M,hM,hFit,hDet.trans (clique_det_all_eq_original R L),
    hInv.trans (clique_precision_all_eq_original R L _),hOpt,?_⟩
  intro i j hi
  rw [hInv]
  exact clique_precision_all_off_support R _ L i j hi


/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
abbrev CliqueLocalFamily (L:List (Finset ι)) :=
  ∀ d:Finset ι, d∈L → Matrix (CliqueVertex d) (CliqueVertex d) ℂ

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def CliqueLocalCompatible (L:List (Finset ι)) (D:CliqueLocalFamily L) : Prop :=
  ∀ (a b:Finset ι) (ha:a∈L) (hb:b∈L) (i j:CliqueVertex a)
    (hi:i.val∈b) (hj:j.val∈b),
    D a ha i j=D b hb ⟨i.val,hi⟩ ⟨j.val,hj⟩

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
def cliqueLocalGlobal (L:List (Finset ι)) (D:CliqueLocalFamily L) : Matrix ι ι ℂ :=
  Matrix.of fun i j=>
    if h:∃ d∈L,i∈d ∧ j∈d then
      D (Classical.choose h) (Classical.choose_spec h).1
        ⟨i,(Classical.choose_spec h).2.1⟩ ⟨j,(Classical.choose_spec h).2.2⟩
    else 0

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_local_global_exact (L:List (Finset ι)) (D:CliqueLocalFamily L)
    (hD:CliqueLocalCompatible L D) (c:Finset ι) (hc:c∈L) :
    cliqueData (cliqueLocalGlobal L D) c=D c hc := by
  ext i j
  let h:∃ d∈L,i.val∈d ∧ j.val∈d := ⟨c,hc,i.property,j.property⟩
  change (if h:∃ d∈L,i.val∈d ∧ j.val∈d then
    D (Classical.choose h) (Classical.choose_spec h).1
      ⟨i.val,(Classical.choose_spec h).2.1⟩ ⟨j.val,(Classical.choose_spec h).2.2⟩
    else 0)=D c hc i j
  rw [dif_pos h]
  exact hD (Classical.choose h) c (Classical.choose_spec h).1 hc
    ⟨i.val,(Classical.choose_spec h).2.1⟩ ⟨j.val,(Classical.choose_spec h).2.2⟩ i.property j.property

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_data_fit_local_equiv (R:Matrix ι ι ℂ) (L:List (Finset ι))
    (M:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ) :
    cliqueDataFit R L M ↔ ∀ c (hc:c∈L),
      cliqueSubmatrix (clique_contains_into_union L c hc) M=cliqueData R c := by
  constructor
  · intro h c hc
    ext i j
    exact h _ _ ⟨c,hc,i.property,j.property⟩
  · intro h i j he
    obtain ⟨c,hc,hi,hj⟩:=he
    have hh:=congrFun (congrFun (h c hc) ⟨i.val,hi⟩) ⟨j.val,hj⟩
    exact hh

/-- Math Workspace anchor: h-39a191cf6840706c。实际有限团块正定唯一最大行列式补全与逆矩阵嵌入公式。 -/
theorem clique_source_corollary_234_local (L:List (Finset ι)) (D:CliqueLocalFamily L)
    (hL:RunningCliqueList L) (hD:CliqueLocalCompatible L D)
    (hPD:∀ c (hc:c∈L),(D c hc).PosDef) :
    let R:=cliqueLocalGlobal L D
    ∃ M:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ,
      M.PosDef ∧ (∀ c (hc:c∈L),cliqueSubmatrix (clique_contains_into_union L c hc) M=D c hc) ∧
      M.det=cliqueDetRatio R L ∧ M⁻¹=cliquePrecisionSum R L (cliqueUnion L) ∧
      (∀ Q:Matrix (CliqueVertex (cliqueUnion L)) (CliqueVertex (cliqueUnion L)) ℂ,
        Q.PosSemidef → (∀ c (hc:c∈L),cliqueSubmatrix (clique_contains_into_union L c hc) Q=D c hc) →
        Q.det.re≤M.det.re ∧ (Q.det.re=M.det.re ↔ Q=M)) ∧
      (∀ i j:CliqueVertex (cliqueUnion L),
        (¬∃ d∈L,i.val∈d ∧ j.val∈d) → M⁻¹ i j=0) := by
  let R:=cliqueLocalGlobal L D
  have hx:∀ c (hc:c∈L),cliqueData R c=D c hc:=clique_local_global_exact L D hD
  obtain ⟨M,hM,hFit,hDet,hInv,hOpt,hZero⟩:=clique_source_corollary_234 R L hL
    (fun c hc=>hx c hc ▸ hPD c hc)
  refine ⟨M,hM,?_,hDet,hInv,?_,hZero⟩
  · intro c hc
    exact ((clique_data_fit_local_equiv R L M).mp hFit c hc).trans (hx c hc)
  · intro Q hQ hQfits
    apply hOpt Q hQ
    apply (clique_data_fit_local_equiv R L Q).mpr
    intro c hc
    exact (hQfits c hc).trans (hx c hc).symm

end FiniteCliqueIndex
end MathLibrary.OpticalCoherence
