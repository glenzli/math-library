import MathLibrary.AnalyticCombinatorics.SmallForestRemainder
import MathLibrary.AnalyticCombinatorics.SmallCycleTotalVariation
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Order

namespace MathLibrary.AnalyticCombinatorics

open Filter Asymptotics Finset SimpleGraph
open scoped Topology BigOperators ENNReal NNReal
noncomputable section

/-- Index j records components of positive size j+1, so that every finitely
supported multiplicity profile represents positive component sizes. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestSizeProfile {V : Type} [DecidableEq V] {S : Finset V}
    (P : Finpartition S) : ℕ →₀ ℕ :=
  ∑ B ∈ P.parts, Finsupp.single (B.card-1) 1

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSizeProfile_apply {V : Type} [DecidableEq V] {S : Finset V}
    (P : Finpartition S) (j : ℕ) :
    forestSizeProfile P j = (P.parts.filter (fun B => B.card=j+1)).card := by
  rw [forestSizeProfile,Finsupp.finset_sum_apply,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro B hB
  have hpos : 0<B.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
  simp only [Finsupp.single_apply]
  have he : B.card-1=j ↔ B.card=j+1 := by omega
  simp only [he]

/-- The actual total number of labels represented by a profile. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestProfileSize (c : ℕ →₀ ℕ) : ℕ :=
  c.sum (fun j k => (j+1)*k)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileSize_zero : forestProfileSize 0=0 := by
  simp [forestProfileSize]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileSize_add (c d : ℕ →₀ ℕ) :
    forestProfileSize (c+d)=forestProfileSize c+forestProfileSize d := by
  unfold forestProfileSize
  exact Finsupp.sum_add_index' (fun j => mul_zero _) (fun j x y => mul_add _ _ _)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileSize_single (j k : ℕ) : forestProfileSize (Finsupp.single j k)=(j+1)*k := by
  simp [forestProfileSize,Finsupp.sum_single_index]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileSize_sum {ι : Type} (F : Finset ι) (f : ι → ℕ →₀ ℕ) :
    forestProfileSize (∑ i ∈ F, f i)=∑ i ∈ F, forestProfileSize (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [forestProfileSize_zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,forestProfileSize_add,ih,Finset.sum_insert hi]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSizeProfile_total {V : Type} [DecidableEq V] {S : Finset V}
    (P : Finpartition S) : forestProfileSize (forestSizeProfile P)=S.card := by
  rw [forestSizeProfile,forestProfileSize_sum,←P.sum_card_parts]
  apply Finset.sum_congr rfl
  intro B hB
  rw [forestProfileSize_single,mul_one]
  have hpos := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
  omega

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSizeProfile_avoid {V : Type} [DecidableEq V] {S B : Finset V}
    (P : Finpartition S) (hB : B∈P.parts) :
    forestSizeProfile P = forestSizeProfile (P.avoid B)+Finsupp.single (B.card-1) 1 := by
  rw [forestSizeProfile,forestSizeProfile,forestPartition_avoid_block P hB,Finset.sum_erase_add _ _ hB]

/-- Arbitrary-subset version of the actual block split, used in the induction
on the number of labels. Unlike a mere total-count transport, this retains
the unchanged local block decorations and size profile. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def profilePartitionRemove {V : Type} [Fintype V] [DecidableEq V] {S : Finset V}
    (B : Finset V) (Q : ForestPartitionOn S) (hB : B∈Q.1.parts) :
    ForestPartitionOn (S\B) :=
  ⟨Q.1.avoid B,fun t => Q.2 ⟨t.val,mem_of_mem_erase
    (by simpa only [forestPartition_avoid_block Q.1 hB] using t.property)⟩⟩

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def profilePartitionExtend {V : Type} [Fintype V] [DecidableEq V] {S B : Finset V}
    (hB : B.Nonempty) (hsub : B⊆S) (P : Finpartition (S\B)) : Finpartition S :=
  P.extend hB.ne_empty Finset.disjoint_sdiff.symm (Finset.sdiff_union_of_subset hsub)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profilePartitionExtend_parts {V : Type} [Fintype V] [DecidableEq V] {S B : Finset V}
    (hB : B.Nonempty) (hsub : B⊆S) (P : Finpartition (S\B)) :
    (profilePartitionExtend hB hsub P).parts=insert B P.parts := rfl

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profilePartitionExtend_not_mem {V : Type} [Fintype V] [DecidableEq V] {S B : Finset V}
    (hB : B.Nonempty) (P : Finpartition (S\B)) : B∉P.parts := by
  intro h
  obtain ⟨x,hx⟩ := hB
  exact (Finset.mem_sdiff.mp (P.le h hx)).2 hx

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def profilePartitionAdd {V : Type} [Fintype V] [DecidableEq V] {S B : Finset V}
    (hB : B.Nonempty) (hsub : B⊆S) (T : LabelledTree ↥B) (Q : ForestPartitionOn (S\B)) :
    ForestPartitionOn S :=
  ⟨profilePartitionExtend hB hsub Q.1,fun t =>
    if he : t.val=B then cast (congrArg (fun X : Finset V => LabelledTree ↥X) he.symm) T
    else Q.2 ⟨t.val,by
      have ht : t.val∈insert B Q.1.parts := by simpa only [profilePartitionExtend_parts] using t.property
      exact (mem_insert.mp ht).resolve_left he⟩⟩

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profilePartitionAdd_member {V : Type} [Fintype V] [DecidableEq V] {S B : Finset V}
    (hB : B.Nonempty) (hsub : B⊆S) (T : LabelledTree ↥B) (Q : ForestPartitionOn (S\B)) :
    B∈(profilePartitionAdd hB hsub T Q).1.parts := by
  simp [profilePartitionAdd,profilePartitionExtend_parts]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profilePartitionAdd_tree {V : Type} [Fintype V] [DecidableEq V] {S B : Finset V}
    (hB : B.Nonempty) (hsub : B⊆S) (T : LabelledTree ↥B) (Q : ForestPartitionOn (S\B)) :
    (profilePartitionAdd hB hsub T Q).2 ⟨B,profilePartitionAdd_member hB hsub T Q⟩=T := by
  simp [profilePartitionAdd]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profilePartitionAdd_other {V : Type} [Fintype V] [DecidableEq V] {S B : Finset V}
    (hB : B.Nonempty) (hsub : B⊆S) (T : LabelledTree ↥B) (Q : ForestPartitionOn (S\B)) (t : Q.1.parts) :
    (profilePartitionAdd hB hsub T Q).2 ⟨t.val,by
      simp [profilePartitionAdd,profilePartitionExtend_parts,t.property]⟩=Q.2 t := by
  have hne : t.val≠B := fun he => profilePartitionExtend_not_mem hB Q.1
    (Eq.mp (congrArg (fun X : Finset V => X∈Q.1.parts) he) t.property)
  simp [profilePartitionAdd,hne]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def profilePartitionValueAt {V : Type} [Fintype V] [DecidableEq V] {S : Finset V}
    (Q : ForestPartitionOn S) (B : Finset V) : Option (LabelledTree ↥B) :=
  if h : B∈Q.1.parts then some (Q.2 ⟨B,h⟩) else none

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profilePartitionValueAt_mem {V : Type} [Fintype V] [DecidableEq V] {S : Finset V}
    (Q : ForestPartitionOn S) (B : Finset V) (hB : B∈Q.1.parts) :
    profilePartitionValueAt Q B = some (Q.2 ⟨B,hB⟩) := by
  simp [profilePartitionValueAt,hB]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profilePartition_eq_of_values {V : Type} [Fintype V] [DecidableEq V] {S : Finset V}
    (P Q : ForestPartitionOn S) (hP : P.1=Q.1)
    (h : ∀ B,profilePartitionValueAt P B=profilePartitionValueAt Q B) : P=Q := by
  rcases P with ⟨p,D⟩
  rcases Q with ⟨q,E⟩
  change p=q at hP
  subst q
  congr 1
  funext t
  have he := h t.val
  rw [profilePartitionValueAt_mem _ _ t.property,profilePartitionValueAt_mem _ _ t.property] at he
  exact Option.some.inj he

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def profilePartition_blockEquiv {V : Type} [Fintype V] [DecidableEq V] {S B : Finset V}
    (hB : B.Nonempty) (hsub : B⊆S) :
    (LabelledTree ↥B × ForestPartitionOn (S\B)) ≃ {Q : ForestPartitionOn S // B∈Q.1.parts} :=
  Equiv.ofBijective (fun D => ⟨profilePartitionAdd hB hsub D.1 D.2,
    profilePartitionAdd_member hB hsub D.1 D.2⟩) (by
    constructor
    · rintro ⟨T,⟨P,D⟩⟩ ⟨U,⟨Q,E⟩⟩ h
      have he := congrArg Subtype.val h
      have hp := congrArg (fun A : ForestPartitionOn S => A.1.parts) he
      change insert B P.parts = insert B Q.parts at hp
      have hpq : P=Q := by
        apply Finpartition.ext
        have hh := congrArg (fun X : Finset (Finset V) => X.erase B) hp
        simpa [erase_insert,erase_eq_of_notMem (profilePartitionExtend_not_mem hB P),
          erase_eq_of_notMem (profilePartitionExtend_not_mem hB Q)] using hh
      subst Q
      have hT := congrArg (fun A : ForestPartitionOn S => profilePartitionValueAt A B) he
      change profilePartitionValueAt (profilePartitionAdd hB hsub T ⟨P,D⟩) B =
        profilePartitionValueAt (profilePartitionAdd hB hsub U ⟨P,E⟩) B at hT
      rw [profilePartitionValueAt_mem _ _ (profilePartitionAdd_member hB hsub T ⟨P,D⟩),
        profilePartitionValueAt_mem _ _ (profilePartitionAdd_member hB hsub U ⟨P,E⟩),
        profilePartitionAdd_tree,profilePartitionAdd_tree] at hT
      have hTU := Option.some.inj hT
      subst U
      have hDE : D=E := by
        funext t
        have hr := congrArg (fun A : ForestPartitionOn S => profilePartitionValueAt A t.val) he
        change profilePartitionValueAt (profilePartitionAdd hB hsub T ⟨P,D⟩) t.val =
          profilePartitionValueAt (profilePartitionAdd hB hsub T ⟨P,E⟩) t.val at hr
        have hmD : t.val∈(profilePartitionAdd hB hsub T ⟨P,D⟩).1.parts := by
          simp [profilePartitionAdd,profilePartitionExtend_parts,t.property]
        have hmE : t.val∈(profilePartitionAdd hB hsub T ⟨P,E⟩).1.parts := by
          simp [profilePartitionAdd,profilePartitionExtend_parts,t.property]
        rw [profilePartitionValueAt_mem _ _ hmD,profilePartitionValueAt_mem _ _ hmE,
          profilePartitionAdd_other hB hsub T ⟨P,D⟩ t,
          profilePartitionAdd_other hB hsub T ⟨P,E⟩ t] at hr
        exact Option.some.inj hr
      subst E
      rfl
    · intro A
      let T := A.val.2 ⟨B,A.property⟩
      let Q := profilePartitionRemove B A.val A.property
      refine ⟨(T,Q),?_⟩
      apply Subtype.ext
      have hp : (profilePartitionAdd hB hsub T Q).1=A.val.1 := by
        apply Finpartition.ext
        change insert B (A.val.1.avoid B).parts=A.val.1.parts
        rw [forestPartition_avoid_block A.val.1 A.property,insert_erase A.property]
      apply profilePartition_eq_of_values _ _ hp
      intro C
      by_cases hs : C∈A.val.1.parts
      · have hs' : C∈(profilePartitionAdd hB hsub T Q).1.parts := by rw [hp]; exact hs
        rw [profilePartitionValueAt_mem _ _ hs',profilePartitionValueAt_mem _ _ hs]
        by_cases hCB : C=B
        · subst C
          rw [profilePartitionAdd_tree]
        · have ht : C∈Q.1.parts := by
            change C∈(A.val.1.avoid B).parts
            rw [forestPartition_avoid_block A.val.1 A.property]
            exact mem_erase.mpr ⟨hCB,hs⟩
          rw [profilePartitionAdd_other hB hsub T Q ⟨C,ht⟩]
          rfl
      · have hs' : C∉(profilePartitionAdd hB hsub T Q).1.parts := by rw [hp]; exact hs
        simp [profilePartitionValueAt,hs,hs'])

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profilePartitionAdd_profile {V : Type} [Fintype V] [DecidableEq V] {S B : Finset V}
    (hB : B.Nonempty) (hsub : B⊆S) (T : LabelledTree ↥B) (Q : ForestPartitionOn (S\B)) :
    forestSizeProfile (profilePartitionAdd hB hsub T Q).1 =
      forestSizeProfile Q.1 + Finsupp.single (B.card-1) 1 := by
  rw [forestSizeProfile,forestSizeProfile,profilePartitionAdd,profilePartitionExtend_parts,
    Finset.sum_insert (profilePartitionExtend_not_mem hB Q.1),add_comm]


/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def ForestProfileFiber {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (c : ℕ →₀ ℕ) :=
  {Q : ForestPartitionOn S // forestSizeProfile Q.1=c}

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
instance forestProfileFiber_finite {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (c : ℕ →₀ ℕ) : Finite (ForestProfileFiber S c) := by
  unfold ForestProfileFiber
  infer_instance

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
noncomputable instance forestProfileFiber_fintype {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (c : ℕ →₀ ℕ) : Fintype (ForestProfileFiber S c) := Fintype.ofFinite _

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestProfileCount {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (c : ℕ →₀ ℕ) : ℕ :=
  Nat.card (ForestProfileFiber S c)

/-- Mark one actual block of size j+1 in a partition of the exact profile. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def ForestProfileMark {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (c : ℕ →₀ ℕ) (j : ℕ) :=
  Σ Q : ForestProfileFiber S c, ↥(Q.val.1.parts.filter (fun B => B.card=j+1))

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileMark_card {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (c : ℕ →₀ ℕ) (j : ℕ) :
    Nat.card (ForestProfileMark S c j)=forestProfileCount S c*c j := by
  classical
  unfold ForestProfileMark forestProfileCount
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  have he (Q : ForestProfileFiber S c) :
      (Q.val.1.parts.filter (fun B => B.card=j+1)).card=c j := by
    rw [←forestSizeProfile_apply,Q.property]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

/-- The same marked structure indexed by its actual marked set of labels. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def ForestProfileMarkedSet {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (c : ℕ →₀ ℕ) (j : ℕ) :=
  Σ B : ↥(S.powersetCard (j+1)), {Q : ForestProfileFiber S c // B.val∈Q.val.1.parts}

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestProfileMarkSetEquiv {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (c : ℕ →₀ ℕ) (j : ℕ) :
    ForestProfileMark S c j ≃ ForestProfileMarkedSet S c j where
  toFun X :=
    ⟨⟨X.2.val,mem_powersetCard.mpr ⟨X.1.val.1.le (mem_filter.mp X.2.property).1,
      (mem_filter.mp X.2.property).2⟩⟩,⟨X.1,(mem_filter.mp X.2.property).1⟩⟩
  invFun X := ⟨X.2.val,⟨X.1.val,mem_filter.mpr ⟨X.2.property,(mem_powersetCard.mp X.1.property).2⟩⟩⟩
  left_inv X := by rcases X with ⟨Q,⟨B,hB⟩⟩; rfl
  right_inv X := by rcases X with ⟨⟨B,hB⟩,⟨Q,hQ⟩⟩; rfl

/-- Actual block removal preserves the residual multiplicity profile, not merely its total size. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestProfileBlockEquiv {V : Type} [Fintype V] [DecidableEq V]
    {S B : Finset V} {j : ℕ} (hsub : B⊆S) (hcard : B.card=j+1) (d : ℕ →₀ ℕ) :
    (LabelledTree ↥B × ForestProfileFiber (S\B) d) ≃
      {Q : ForestProfileFiber S (d+Finsupp.single j 1) // B∈Q.val.1.parts} := by
  have hB : B.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  let e := profilePartition_blockEquiv hB hsub
  exact Equiv.ofBijective (fun X =>
    ⟨⟨profilePartitionAdd hB hsub X.1 X.2.val,by
      rw [profilePartitionAdd_profile,X.2.property,hcard,Nat.add_sub_cancel]⟩,
      profilePartitionAdd_member hB hsub X.1 X.2.val⟩) (by
      constructor
      · intro X Y h
        have hE : e (X.1,X.2.val)=e (Y.1,Y.2.val) := by
          apply Subtype.ext
          exact congrArg (fun Q : {Q : ForestProfileFiber S (d+Finsupp.single j 1) // B∈Q.val.1.parts} => Q.val.val) h
        have hh := e.injective hE
        exact Prod.ext (congrArg (fun Z : LabelledTree ↥B × ForestPartitionOn (S\B) => Z.1) hh)
          (Subtype.ext (congrArg (fun Z : LabelledTree ↥B × ForestPartitionOn (S\B) => Z.2) hh))
      · intro A
        obtain ⟨X,hX⟩ := e.surjective ⟨A.val.val,A.property⟩
        have hQ : profilePartitionAdd hB hsub X.1 X.2=A.val.val := congrArg Subtype.val hX
        have hprof : forestSizeProfile X.2.1=d := by
          have h := congrArg (fun Q : ForestPartitionOn S => forestSizeProfile Q.1) hQ
          change forestSizeProfile (profilePartitionAdd hB hsub X.1 X.2).1 = forestSizeProfile A.val.val.1 at h
          rw [profilePartitionAdd_profile,A.val.property,hcard,Nat.add_sub_cancel] at h
          exact add_right_cancel h
        exact ⟨(X.1,⟨X.2,hprof⟩),Subtype.ext (Subtype.ext hQ)⟩)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def ForestProfileSelectedData {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (j : ℕ) (d : ℕ →₀ ℕ) :=
  Σ B : ↥(S.powersetCard (j+1)), LabelledTree ↥B.val × ForestProfileFiber (S\B.val) d

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestProfileSelectedEquiv {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (j : ℕ) (d : ℕ →₀ ℕ) :
    ForestProfileSelectedData S j d ≃ ForestProfileMark S (d+Finsupp.single j 1) j :=
  (Equiv.sigmaCongrRight (fun B : ↥(S.powersetCard (j+1)) =>
    forestProfileBlockEquiv (mem_powersetCard.mp B.property).1 (mem_powersetCard.mp B.property).2 d)).trans
      (forestProfileMarkSetEquiv S (d+Finsupp.single j 1) j).symm

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfile_mark_recurrence {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (j : ℕ) (d : ℕ →₀ ℕ) :
    forestProfileCount S (d+Finsupp.single j 1)*(d j+1) =
      ∑ B : ↥(S.powersetCard (j+1)), labelledTreeCount (j+1)*forestProfileCount (S\B.val) d := by
  classical
  letI (B : ↥(S.powersetCard (j+1))) : Finite (LabelledTree ↥B.val) := labelledTree_finite _
  have h := Nat.card_congr (forestProfileSelectedEquiv S j d)
  rw [forestProfileMark_card] at h
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h
  rw [←h]
  unfold ForestProfileSelectedData
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro B hB
  rw [Nat.card_prod,forestProfileCount]
  congr 1
  change Nat.card (unrootedTreeClass.obj ↥B.val)=unrootedTreeClass.count (j+1)
  rw [unrootedTreeClass.count_eq,Fintype.card_coe,(mem_powersetCard.mp B.property).2]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestProfileWeight (c : ℕ →₀ ℕ) : ℝ :=
  c.prod (fun j k => criticalUnrootedTreeWeight (j+1)^k/(k.factorial:ℝ))

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileWeight_zero : forestProfileWeight 0=1 := by
  simp [forestProfileWeight]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileWeight_nonneg (c : ℕ →₀ ℕ) : 0≤forestProfileWeight c := by
  unfold forestProfileWeight Finsupp.prod
  exact Finset.prod_nonneg (fun j _ => div_nonneg (pow_nonneg (criticalUnrootedTreeWeight_nonneg _) _) (by positivity))

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileWeight_add_single (d : ℕ →₀ ℕ) (j : ℕ) :
    ((d j+1:ℕ):ℝ)*forestProfileWeight (d+Finsupp.single j 1) =
      criticalUnrootedTreeWeight (j+1)*forestProfileWeight d := by
  let g := fun i k : ℕ => criticalUnrootedTreeWeight (i+1)^k/(k.factorial:ℝ)
  have hg : ∀ i, g i 0=1 := by intro i; simp [g]
  have hd := Finsupp.mul_prod_erase' d j g hg
  have hd' := Finsupp.mul_prod_erase' (d+Finsupp.single j 1) j g hg
  change ((d j+1:ℕ):ℝ)*(d+Finsupp.single j 1).prod g=
    criticalUnrootedTreeWeight (j+1)*d.prod g
  rw [←hd',←hd]
  rw [Finsupp.erase_add,Finsupp.erase_single,add_zero,Finsupp.add_apply,Finsupp.single_eq_same]
  have he : ((d j+1:ℕ):ℝ)*g j (d j+1)=criticalUnrootedTreeWeight (j+1)*g j (d j) := by
    dsimp [g]
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have h1 : ((d j+1:ℕ):ℝ)≠0 := by positivity
    have h2 : ((d j).factorial:ℝ)≠0 := by positivity
    field_simp
  rw [←mul_assoc,he,mul_assoc]

/-- Real critical coefficient of actual tree-decorated partitions of the exact multiplicities. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestProfileScaled {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (c : ℕ →₀ ℕ) : ℝ :=
  (forestProfileCount S c:ℝ)*treeRho^S.card/(S.card.factorial:ℝ)


/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileSize_eq_zero (c : ℕ →₀ ℕ) (h : forestProfileSize c=0) : c=0 := by
  ext j
  by_contra hn
  have hj : j∈c.support := Finsupp.mem_support_iff.mpr hn
  have hh : (j+1)*c j≤forestProfileSize c := by
    unfold forestProfileSize Finsupp.sum
    exact Finset.single_le_sum (f:=fun i => (i+1)*c i) (fun i _ => Nat.zero_le _) hj
  rw [h] at hh
  have hpos : 0<(j+1)*c j := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn)
  omega

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileScaled_empty {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (hs : S.card=0) (c : ℕ →₀ ℕ) (hc : forestProfileSize c=S.card) :
    forestProfileScaled S c=forestProfileWeight c := by
  have hc0 : c=0 := forestProfileSize_eq_zero c (hc.trans hs)
  subst c
  have he : ForestProfileFiber S 0 ≃ ForestPartitionOn S :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun Q =>
      ⟨⟨Q,forestProfileSize_eq_zero _ ((forestSizeProfile_total Q.1).trans hs)⟩,rfl⟩⟩
  have hcount : forestProfileCount S 0=1 := by
    rw [forestProfileCount,Nat.card_congr he,forestPartitionOn_card,hs,smallForest_zero_one_two_counts.1]
  rw [forestProfileScaled,forestProfileWeight_zero,hcount,hs]
  norm_num

/-- Actual profile count, proved by marking a block of a chosen occupied size,
then using induction on the number of labels. The ordinary product measure
factors arise from the finite graph partition count. Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileScaled_eq_weight {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (c : ℕ →₀ ℕ) (hc : forestProfileSize c=S.card) :
    forestProfileScaled S c=forestProfileWeight c := by
  let N := S.card
  have hmain : ∀ n : ℕ, ∀ S : Finset V, S.card=n → ∀ c : ℕ →₀ ℕ, forestProfileSize c=n →
      forestProfileScaled S c=forestProfileWeight c := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS c hc
      by_cases hn : n=0
      · exact forestProfileScaled_empty S (hS.trans hn) c (hc.trans hS.symm)
      · have hcne : c≠0 := by
          rintro rfl
          exact hn (hc.symm.trans forestProfileSize_zero)
        have hsupp : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hcne
        obtain ⟨j,hj⟩ := hsupp
        have hjpos : 0<c j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        let d := c-Finsupp.single j 1
        have hd : d+Finsupp.single j 1=c :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega : 1≤c j))
        have hde : d j+1=c j := by
          have h := congrArg (fun f : ℕ →₀ ℕ => f j) hd
          simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using h
        have hsize : forestProfileSize d+(j+1)=n := by
          rw [←hd,forestProfileSize_add,forestProfileSize_single,mul_one] at hc
          exact hc
        have hjle : j+1≤n := by omega
        have hdlt : forestProfileSize d<n := by omega
        have hfact : (n.choose (j+1):ℝ)*((j+1).factorial:ℝ)*(forestProfileSize d).factorial=(n.factorial:ℝ) := by
          rw [show forestProfileSize d=n-(j+1) by omega]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
        have hρ : treeRho^n=treeRho^(j+1)*treeRho^(forestProfileSize d) := by
          rw [←pow_add,add_comm (j+1),hsize]
        have hcomp (B : ↥(S.powersetCard (j+1))) : (S\B.val).card=forestProfileSize d := by
          obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp B.property
          rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,hS,hcard]
          omega
        have hI (B : ↥(S.powersetCard (j+1))) :
            forestProfileScaled (S\B.val) d=forestProfileWeight d :=
          ih _ hdlt _ (hcomp B) _ rfl
        have hcount (B : ↥(S.powersetCard (j+1))) :
            (forestProfileCount (S\B.val) d:ℝ)*treeRho^(forestProfileSize d) =
            forestProfileWeight d*((forestProfileSize d).factorial:ℝ) := by
          have hh := hI B
          unfold forestProfileScaled at hh
          rw [hcomp B] at hh
          exact (div_eq_iff (by positivity)).mp hh
        have hrec := forestProfile_mark_recurrence S j d
        rw [hd,hde] at hrec
        have hrecR : (forestProfileCount S c:ℝ)*(c j:ℝ) =
            ∑ B : ↥(S.powersetCard (j+1)), (labelledTreeCount (j+1):ℝ)*
              (forestProfileCount (S\B.val) d:ℝ) := by exact_mod_cast hrec
        have hsum : ((c j):ℝ)*forestProfileScaled S c =
            criticalUnrootedTreeWeight (j+1)*forestProfileWeight d := by
          calc
            _ = ((forestProfileCount S c:ℝ)*(c j:ℝ))*treeRho^n/(n.factorial:ℝ) := by
              rw [forestProfileScaled,hS]; ring
            _ = ∑ B : ↥(S.powersetCard (j+1)), (labelledTreeCount (j+1):ℝ)*
                (forestProfileCount (S\B.val) d:ℝ)*treeRho^n/(n.factorial:ℝ) := by
              rw [hrecR,Finset.sum_mul,Finset.sum_div]
            _ = ∑ _B : ↥(S.powersetCard (j+1)), (labelledTreeCount (j+1):ℝ)*
                treeRho^(j+1)*(forestProfileWeight d*((forestProfileSize d).factorial:ℝ))/(n.factorial:ℝ) := by
              apply Finset.sum_congr rfl
              intro B hB
              rw [hρ,show (labelledTreeCount (j+1):ℝ)*(forestProfileCount (S\B.val) d:ℝ)*
                (treeRho^(j+1)*treeRho^(forestProfileSize d)) =
                (labelledTreeCount (j+1):ℝ)*treeRho^(j+1)*
                 ((forestProfileCount (S\B.val) d:ℝ)*treeRho^(forestProfileSize d)) by ring,hcount B]
            _ = _ := by
              rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,Finset.card_powersetCard,hS,
                nsmul_eq_mul,criticalUnrootedTreeWeight_count,←hfact]
              have hh : (n.choose (j+1):ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hjle).ne'
              have h1 : ((j+1).factorial:ℝ)≠0 := by positivity
              have h2 : ((forestProfileSize d).factorial:ℝ)≠0 := by positivity
              field_simp
        have hprod := forestProfileWeight_add_single d j
        rw [hd,hde] at hprod
        exact mul_left_cancel₀ (by exact_mod_cast hjpos.ne' : (c j:ℝ)≠0) (hsum.trans hprod.symm)
  exact hmain N S rfl c hc


/-- Count remaining component sizes after taking away one largest component.
Ties subtract one occurrence of the common maximal size, hence do not affect
this actual size profile. Size j+1 is stored at index j. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestRemainderProfile (n : ℕ) (A : UnrootedLabelledForest (Fin n)) : ℕ →₀ ℕ :=
  forestSizeProfile (forestPartition A.val) - Finsupp.single (forestLargestSize n A-1) 1

/-- Removing any actual largest component gives the same profile, even in a tie. Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestRemainderProfile_any_largest (n : ℕ) (A : UnrootedLabelledForest (Fin n))
    (B : Finset (Fin n)) (hB : B ∈ (forestPartition A.val).parts)
    (hmax : B.card=forestLargestSize n A) :
    forestRemainderProfile n A = forestSizeProfile ((forestPartition A.val).avoid B) := by
  rw [forestRemainderProfile,←hmax,forestSizeProfile_avoid (forestPartition A.val) hB,
    add_tsub_cancel_right]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestRemainderProfile_total (n : ℕ) (A : UnrootedLabelledForest (Fin n)) :
    forestProfileSize (forestRemainderProfile n A)=forestRemainderSize n A := by
  let P := forestPartition A.val
  by_cases hn : n=0
  · have htot : forestProfileSize (forestSizeProfile P)=0 := by
      rw [forestSizeProfile_total,Finset.card_univ,Fintype.card_fin,hn]
    have hprof := forestProfileSize_eq_zero _ htot
    simp [forestRemainderProfile,forestRemainderSize,P,hprof,hn,forestProfileSize_zero]
  · let x : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
    have hPn : P.parts.Nonempty := ⟨P.part x,P.part_mem.mpr (mem_univ _)⟩
    obtain ⟨B,hB,hmax⟩ := Finset.exists_mem_eq_sup P.parts hPn Finset.card
    have he := forestSizeProfile_avoid P hB
    have hM : forestLargestSize n A=B.card := hmax
    change forestProfileSize (forestSizeProfile P - Finsupp.single (forestLargestSize n A-1) 1) = _
    rw [hM,he,add_tsub_cancel_right]
    rw [forestSizeProfile_total,forestRemainderSize,hM,←Finset.compl_eq_univ_sdiff,Finset.card_compl,Fintype.card_fin]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestRemainderProfile_small_block (n s : ℕ) (hns : 2*s<n)
    (X : LargeForestBlockData n s) :
    forestRemainderProfile n (forestRemainder_eventEquiv n s hns X).val =
      forestSizeProfile X.2.2.1 := by
  let B := X.1.val
  have hcard : B.card=n-s := (mem_powersetCard.mp X.1.property).2
  have hB : B.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  let Q := forestPartition_addBlock B hB X.2.1 X.2.2
  have hfun : (forestRemainder_eventEquiv n s hns X).val=unrootedPartition_toForest Q := rfl
  rw [hfun,forestRemainderProfile,forestLargestSize]
  change forestSizeProfile (forestPartition (unrootedPartitionGraph Q.1 Q.2)) -
    Finsupp.single ((forestPartition (unrootedPartitionGraph Q.1 Q.2)).parts.sup Finset.card-1) 1 = _
  rw [unrootedPartitionGraph_partition,forestPartition_large_block_max hns Q.1
    (forestPartition_addBlock_member B hB X.2.1 X.2.2) hcard]
  have hprof : forestSizeProfile Q.1=forestSizeProfile X.2.2.1+Finsupp.single (B.card-1) 1 := by
    unfold Q
    rw [forestSizeProfile,forestSizeProfile,forestPartition_addBlock,forestPartition_extendBlock_parts,
      Finset.sum_insert (forestPartition_extendBlock_not_mem B hB X.2.2.1),add_comm]
  rw [hprof,hcard,add_tsub_cancel_right]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def ForestRemainderProfileEvent (n : ℕ) (c : ℕ →₀ ℕ) :=
  {A : UnrootedLabelledForest (Fin n) // forestRemainderProfile n A=c}

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def ForestRemainderProfileData (n : ℕ) (c : ℕ →₀ ℕ) :=
  Σ B : LargeForestBlock n (forestProfileSize c),
    LabelledTree ↥B.val × ForestProfileFiber ((univ : Finset (Fin n))\B.val) c

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestRemainderProfileEventEquiv (n : ℕ) (c : ℕ →₀ ℕ) (hn : 2*forestProfileSize c<n) :
    ForestRemainderProfileData n c ≃ ForestRemainderProfileEvent n c := by
  let s := forestProfileSize c
  let e := forestRemainder_eventEquiv n s hn
  exact Equiv.ofBijective (fun X =>
    ⟨(e ⟨X.1,X.2.1,X.2.2.val⟩).val,by
      rw [forestRemainderProfile_small_block n s hn]
      exact X.2.2.property⟩) (by
      constructor
      · intro X Y h
        have he : e ⟨X.1,X.2.1,X.2.2.val⟩=e ⟨Y.1,Y.2.1,Y.2.2.val⟩ :=
          Subtype.ext (congrArg (fun A : ForestRemainderProfileEvent n c => A.val) h)
        have hh := e.injective he
        have hB : X.1=Y.1 := congrArg (fun X : LargeForestBlockData n s => X.1) hh
        rcases X with ⟨B,T,Q⟩
        rcases Y with ⟨C,U,R⟩
        change B=C at hB
        subst C
        have hTR : (T,Q.val)=(U,R.val) := by
          exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
        have hT : T=U := congrArg Prod.fst hTR
        have hQ : Q=R := Subtype.ext (congrArg Prod.snd hTR)
        subst U
        subst R
        rfl
      · intro A
        have hsize : forestRemainderSize n A.val=s := by
          rw [←forestRemainderProfile_total,A.property]
        obtain ⟨X,hX⟩ := e.surjective ⟨A.val,hsize⟩
        have hprof : forestSizeProfile X.2.2.1=c := by
          rw [←forestRemainderProfile_small_block n s hn X]
          have hh := congrArg Subtype.val hX
          rw [show (forestRemainder_eventEquiv n s hn X).val=A.val from hh,A.property]
        exact ⟨⟨X.1,X.2.1,⟨X.2.2,hprof⟩⟩,Subtype.ext (congrArg (fun A : LargestForestRemainderEvent n s => A.val) hX)⟩)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestRemainderProfile_count_scaled (n : ℕ) (c : ℕ →₀ ℕ) (hn : 2*forestProfileSize c<n) :
    (Nat.card (ForestRemainderProfileEvent n c):ℝ)*treeRho^n/(n.factorial:ℝ)=
      criticalUnrootedTreeWeight (n-forestProfileSize c)*forestProfileWeight c := by
  classical
  let s := forestProfileSize c
  letI : Fintype (LargeForestBlock n s) := inferInstanceAs
    (Fintype ↥((univ : Finset (Fin n)).powersetCard (n-s)))
  letI (B : LargeForestBlock n s) : Finite (LabelledTree ↥B.val) := labelledTree_finite _
  rw [←Nat.card_congr (forestRemainderProfileEventEquiv n c hn)]
  change (Nat.card (Σ B : LargeForestBlock n s,
    LabelledTree ↥B.val × ForestProfileFiber ((univ : Finset (Fin n))\B.val) c):ℝ)*treeRho^n/(n.factorial:ℝ)=_
  rw [Nat.card_sigma]
  push_cast
  have hcomp (B : LargeForestBlock n s) : ((univ : Finset (Fin n))\B.val).card=s := by
    rw [←Finset.compl_eq_univ_sdiff,Finset.card_compl,Fintype.card_fin,(mem_powersetCard.mp B.property).2]
    omega
  have htree (B : LargeForestBlock n s) : Nat.card (LabelledTree ↥B.val)=labelledTreeCount (n-s) := by
    change Nat.card (unrootedTreeClass.obj ↥B.val)=unrootedTreeClass.count (n-s)
    rw [unrootedTreeClass.count_eq,Fintype.card_coe,(mem_powersetCard.mp B.property).2]
  have hcount (B : LargeForestBlock n s) :
      (forestProfileCount ((univ : Finset (Fin n))\B.val) c:ℝ)*treeRho^s =
        forestProfileWeight c*(s.factorial:ℝ) := by
    have hh := forestProfileScaled_eq_weight ((univ : Finset (Fin n))\B.val) c (hcomp B).symm
    unfold forestProfileScaled at hh
    rw [hcomp B] at hh
    exact (div_eq_iff (by positivity)).mp hh
  have hρ : treeRho^n=treeRho^(n-s)*treeRho^s := by rw [←pow_add,Nat.sub_add_cancel (by omega : s≤n)]
  have hfact : (n.choose (n-s):ℝ)*((n-s).factorial:ℝ)*(s.factorial:ℝ)=(n.factorial:ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n-s≤n by omega)
    rw [show n-(n-s)=s by omega] at h
    exact_mod_cast h
  rw [Finset.sum_mul,Finset.sum_div]
  have he (B : LargeForestBlock n s) :
      (Nat.card (LabelledTree ↥B.val × ForestProfileFiber ((univ : Finset (Fin n))\B.val) c):ℝ)*
        treeRho^n/(n.factorial:ℝ) =
      (labelledTreeCount (n-s):ℝ)*treeRho^(n-s)*(forestProfileWeight c*(s.factorial:ℝ))/(n.factorial:ℝ) := by
    rw [Nat.card_prod,Nat.cast_mul,htree,←forestProfileCount,hρ,
      show (labelledTreeCount (n-s):ℝ)*(forestProfileCount ((univ : Finset (Fin n))\B.val) c:ℝ)*
        (treeRho^(n-s)*treeRho^s) =
        (labelledTreeCount (n-s):ℝ)*treeRho^(n-s)*
          ((forestProfileCount ((univ : Finset (Fin n))\B.val) c:ℝ)*treeRho^s) by ring,hcount B]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,forestLargeBlock_card,
    criticalUnrootedTreeWeight_count,←hfact]
  have hchoose : (n.choose (n-s):ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (by omega : n-s≤n)).ne'
  have h1 : ((n-s).factorial:ℝ)≠0 := by positivity
  have h2 : (s.factorial:ℝ)≠0 := by positivity
  field_simp
  change (labelledTreeCount (n-s):ℝ)*treeRho^(n-s)*forestProfileWeight c*((n-s).factorial:ℝ)=
    forestProfileWeight c*((n-s).factorial:ℝ)*(labelledTreeCount (n-s):ℝ)*treeRho^(n-s)
  ring

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestRemainderProfilePMF (n : ℕ) : PMF (ℕ →₀ ℕ) :=
  (weightedForestGraphPMF n 1 (by norm_num)).map (forestRemainderProfile n)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestRemainderProfilePMF_real_count (n : ℕ) (c : ℕ →₀ ℕ) :
    (forestRemainderProfilePMF n c).toReal =
      (Nat.card (ForestRemainderProfileEvent n c):ℝ)/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ) := by
  classical
  letI : Finite (ForestRemainderProfileEvent n c) := by
    unfold ForestRemainderProfileEvent
    infer_instance
  letI F : Fintype (ForestRemainderProfileEvent n c) := Fintype.ofFinite _
  rw [forestRemainderProfilePMF,PMF.map_apply,tsum_fintype,ENNReal.toReal_sum (by
    intro A hA
    split
    · exact PMF.apply_ne_top _ _
    · simp)]
  simp_rw [apply_ite ENNReal.toReal,ENNReal.toReal_zero,uniformForestGraphPMF_real]
  rw [←Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun A : UnrootedLabelledForest (Fin n) => forestRemainderProfile n A=c)
    (F:=F) _ (fun A => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact eq_comm)]
  change (∑ A : ForestRemainderProfileEvent n c, 1/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ))=_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
  ring

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestRemainderProfilePMF_exact (n : ℕ) (c : ℕ →₀ ℕ) (hn : 2*forestProfileSize c<n) :
    (forestRemainderProfilePMF n c).toReal =
      criticalUnrootedTreeWeight (n-forestProfileSize c)*forestProfileWeight c/forestCriticalMass n := by
  rw [forestRemainderProfilePMF_real_count,←forestRemainderProfile_count_scaled n c hn,forestCriticalMass_actual]
  have hden : (Nat.card (UnrootedLabelledForest (Fin n)):ℝ)≠0 := by
    rw [←uniformForestTotal_count]
    exact (unrootedForestWeightSum_pos n (by norm_num)).ne'
  have hρ : treeRho^n≠0 := (pow_pos treeRho_pos _).ne'
  have hf : (n.factorial:ℝ)≠0 := by positivity
  field_simp


/-- A general real profile mass before exponential normalization. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def profileProduct (rate : ℕ → ℝ) (c : ℕ →₀ ℕ) : ℝ :=
  c.prod (fun j k => rate j^k/(k.factorial:ℝ))

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileProduct_nonneg {rate : ℕ → ℝ} (hrate : ∀ j,0≤rate j) (c : ℕ →₀ ℕ) :
    0≤profileProduct rate c := by
  unfold profileProduct Finsupp.prod
  exact Finset.prod_nonneg (fun j _ => div_nonneg (pow_nonneg (hrate j) _) (by positivity))

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def finiteProfileExtend (S : Finset ℕ) (v : S → ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset S (fun j => if h : j∈S then v ⟨j,h⟩ else 0) (by
    intro j hj
    by_cases h : j∈S
    · exact h
    · simp [h] at hj)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem finiteProfileExtend_apply (S : Finset ℕ) (v : S → ℕ) (j : ℕ) :
    finiteProfileExtend S v j = if h : j∈S then v ⟨j,h⟩ else 0 := rfl

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem finiteProfileExtend_support (S : Finset ℕ) (v : S → ℕ) :
    (finiteProfileExtend S v).support⊆S := by
  intro j hj
  by_contra h
  have hh := Finsupp.mem_support_iff.mp hj
  rw [finiteProfileExtend_apply,dif_neg h] at hh
  exact hh rfl

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def finiteProfileEquiv (S : Finset ℕ) : {c : ℕ →₀ ℕ // c.support⊆S} ≃ (S → ℕ) where
  toFun c j := c.val j.val
  invFun v := ⟨finiteProfileExtend S v,finiteProfileExtend_support S v⟩
  left_inv c := by
    apply Subtype.ext
    ext j
    change finiteProfileExtend S (fun i => c.val i.val) j = c.val j
    rw [finiteProfileExtend_apply]
    split
    · rfl
    · rename_i h
      exact (Finsupp.notMem_support_iff.mp (fun hj => h (c.property hj))).symm
  right_inv v := by
    funext j
    change finiteProfileExtend S v j.val=v j
    rw [finiteProfileExtend_apply,dif_pos j.property]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem ennreal_tsum_finite_profiles {S : Finset ℕ} (f : S → ℕ → ℝ≥0∞) :
    (∑' v : S → ℕ, ∏ j, f j (v j)) = ∏ j, ∑' k,f j k := by
  let e : S ≃ Fin S.card := (Fintype.equivFin ↥S).trans (finCongr (Fintype.card_coe S))
  rw [←(Equiv.arrowCongr e.symm (Equiv.refl ℕ)).tsum_eq]
  have he (v : Fin S.card → ℕ) :
      (∏ j : S, f j ((Equiv.arrowCongr e.symm (Equiv.refl ℕ)) v j)) =
        ∏ i : Fin S.card, f (e.symm i) (v i) := by
    apply Fintype.prod_equiv e
    intro j
    simp [Equiv.arrowCongr,Equiv.symm_symm]
  simp_rw [he]
  rw [ennreal_tsum_fin_vector_product]
  apply Fintype.prod_equiv e.symm
  intro i
  rfl

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileProduct_finite_mass (rate : ℕ → ℝ) (hrate : ∀ j,0≤rate j) (S : Finset ℕ) :
    (∑' c : {c : ℕ →₀ ℕ // c.support⊆S}, ENNReal.ofReal (profileProduct rate c.val)) =
      ENNReal.ofReal (Real.exp (∑ j ∈ S, rate j)) := by
  rw [←(finiteProfileEquiv S).symm.tsum_eq]
  have hprod (v : S → ℕ) :
      ENNReal.ofReal (profileProduct rate ((finiteProfileEquiv S).symm v).val) =
        ∏ j : S, ENNReal.ofReal (rate j.val^(v j)/((v j).factorial:ℝ)) := by
    change ENNReal.ofReal (profileProduct rate (finiteProfileExtend S v))=_
    unfold profileProduct
    rw [Finsupp.prod_of_support_subset _ (finiteProfileExtend_support S v) _
      (fun i _ => by simp),ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        div_nonneg (pow_nonneg (hrate i) _) (by positivity)),←Finset.prod_attach]
    change (∏ j : S, ENNReal.ofReal (rate j.val^((finiteProfileExtend S v) j.val)/
      (((finiteProfileExtend S v) j.val).factorial:ℝ)))=_
    apply Finset.prod_congr rfl
    intro j hj
    rw [finiteProfileExtend_apply,dif_pos j.property]
  simp_rw [hprod]
  rw [ennreal_tsum_finite_profiles (fun (j : S) k => ENNReal.ofReal (rate j.val^k/(k.factorial:ℝ)))]
  have hsum (j : S) : (∑' k : ℕ,ENNReal.ofReal (rate j.val^k/(k.factorial:ℝ))) =
      ENNReal.ofReal (Real.exp (rate j.val)) := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (pow_nonneg (hrate j.val) _) (by positivity))
      (Real.summable_pow_div_factorial _),forestExpSeries]
  simp_rw [hsum]
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]
  exact Finset.prod_attach S (fun j => ENNReal.ofReal (Real.exp (rate j)))

/-- True normalization of the finitely supported product law; the countable
sum is obtained from finite support exhaustions, not an unproved infinite product. Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileProduct_total (rate : ℕ → ℝ) (hrate : ∀ j,0≤rate j) (hs : Summable rate) :
    (∑' c : ℕ →₀ ℕ,ENNReal.ofReal (profileProduct rate c)) =
      ENNReal.ofReal (Real.exp (∑' j,rate j)) := by
  classical
  have hsub (S : Finset ℕ) :
      (∑' c : {c : ℕ →₀ ℕ // c.support⊆S}, ENNReal.ofReal (profileProduct rate c.val)) ≤
        ∑' c : ℕ →₀ ℕ,ENNReal.ofReal (profileProduct rate c) :=
    ENNReal.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => zero_le _) (fun _ => le_rfl) ENNReal.summable
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro T
    let S := T.biUnion Finsupp.support
    have hT (c : ↥T) : c.val.support⊆S := by
      intro j hj
      exact Finset.mem_biUnion.mpr ⟨c.val,c.property,hj⟩
    let f : ↥T → {c : ℕ →₀ ℕ // c.support⊆S} := fun c => ⟨c.val,hT c⟩
    have hf : Function.Injective f := fun c d h => Subtype.ext (congrArg (fun x : {c : ℕ →₀ ℕ // c.support⊆S} => x.val) h)
    calc
      _ = ∑' c : ↥T,ENNReal.ofReal (profileProduct rate c.val) := (Finset.tsum_subtype T _).symm
      _ ≤ ∑' c : {c : ℕ →₀ ℕ // c.support⊆S}, ENNReal.ofReal (profileProduct rate c.val) :=
        ENNReal.summable.tsum_le_tsum_of_inj f hf (fun _ _ => zero_le _) (fun _ => le_rfl) ENNReal.summable
      _ = ENNReal.ofReal (Real.exp (∑ j∈S, rate j)) := profileProduct_finite_mass rate hrate S
      _ ≤ ENNReal.ofReal (Real.exp (∑' j,rate j)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hs.sum_le_tsum S (fun i _ => hrate i)))
  · have ht : Tendsto (fun L => ENNReal.ofReal (Real.exp (∑ j∈range L,rate j))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑' j,rate j)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat)
    apply le_of_tendsto ht
    filter_upwards with L
    rw [←profileProduct_finite_mass rate hrate (range L)]
    exact hsub (range L)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileProduct_summable (rate : ℕ → ℝ) (hrate : ∀ j,0≤rate j) (hs : Summable rate) :
    Summable (profileProduct rate) ∧ (∑' c : ℕ →₀ ℕ,profileProduct rate c)=Real.exp (∑' j,rate j) := by
  have ht := profileProduct_total rate hrate hs
  have hne : (∑' c : ℕ →₀ ℕ, ENNReal.ofReal (profileProduct rate c))≠⊤ := by rw [ht]; exact ENNReal.ofReal_ne_top
  have h := ENNReal.hasSum_toReal hne
  rw [←ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),ht,ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  simp_rw [ENNReal.toReal_ofReal (profileProduct_nonneg hrate _)] at h
  exact ⟨h.summable,h.tsum_eq⟩


/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestSmallTreeRate (j : ℕ) : ℝ := criticalUnrootedTreeWeight (j+1)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTreeRate_nonneg (j : ℕ) : 0≤forestSmallTreeRate j := criticalUnrootedTreeWeight_nonneg _

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTreeRate_total :
    Summable forestSmallTreeRate ∧ (∑' j,forestSmallTreeRate j)=1/2 := by
  have hs := criticalUnrootedTreeWeight_summable
  refine ⟨(summable_nat_add_iff 1).2 hs,?_⟩
  have hh := hs.tsum_eq_zero_add
  rw [criticalUnrootedTreeWeight_mass,criticalUnrootedTreeWeight_zero,zero_add] at hh
  exact hh.symm

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestProfileWeight_eq_product (c : ℕ →₀ ℕ) :
    forestProfileWeight c=profileProduct forestSmallTreeRate c := rfl

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestSmallTreeLimitMass (c : ℕ →₀ ℕ) : ℝ :=
  Real.exp (-1/2)*forestProfileWeight c

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTreeLimitMass_hasSum : HasSum forestSmallTreeLimitMass 1 := by
  have h := profileProduct_summable forestSmallTreeRate forestSmallTreeRate_nonneg forestSmallTreeRate_total.1
  rw [forestSmallTreeRate_total.2] at h
  have hp : HasSum (profileProduct forestSmallTreeRate) (Real.exp (1/2)) := by rw [←h.2]; exact h.1.hasSum
  have hh := hp.mul_left (Real.exp (-1/2))
  rw [show (-1/2:ℝ)=-(1/2) by ring,Real.exp_neg,inv_mul_cancel₀ (Real.exp_ne_zero _)] at hh
  have he : forestSmallTreeLimitMass = fun c => (Real.exp (1/2))⁻¹*profileProduct forestSmallTreeRate c := by
    funext c
    rw [forestSmallTreeLimitMass,forestProfileWeight_eq_product,show (-1/2:ℝ)=-(1/2) by ring,Real.exp_neg]
  rw [he]
  exact hh

/-- Actual normalized probability measure on finitely supported positive-size counts. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestSmallTreeLimitPMF : PMF (ℕ →₀ ℕ) :=
  ⟨fun c => ENNReal.ofReal (forestSmallTreeLimitMass c),by
    have hs := forestSmallTreeLimitMass_hasSum
    have hsum : (∑' c, ENNReal.ofReal (forestSmallTreeLimitMass c))=1 := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun c => (show 0≤forestSmallTreeLimitMass c from
        mul_nonneg (Real.exp_pos _).le (forestProfileWeight_nonneg c))) hs.summable,hs.tsum_eq]
      norm_num
    rw [←hsum]
    exact ENNReal.summable.hasSum⟩

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTreeLimitPMF_real (c : ℕ →₀ ℕ) :
    (forestSmallTreeLimitPMF c).toReal=forestSmallTreeLimitMass c :=
  ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (forestProfileWeight_nonneg c))

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestRemainderProfilePMF_pointwise (c : ℕ →₀ ℕ) :
    Tendsto (fun n => (forestRemainderProfilePMF n c).toReal) atTop
      (𝓝 (forestSmallTreeLimitPMF c).toReal) := by
  rw [forestSmallTreeLimitPMF_real]
  have htail : criticalUnrootedTreeWeight ~[atTop] (fun n : ℕ => 1/Real.sqrt (2*Real.pi)*(n:ℝ)^(-(5/2):ℝ)) := by
    have he : (fun n : ℕ => 1/Real.sqrt (2*Real.pi)*(n:ℝ)^(-(5/2):ℝ))=
        unrootedTreeStirlingMain := by
      funext n
      unfold unrootedTreeStirlingMain
      rw [show (-(5/2):ℝ)=(-5/2:ℝ) by ring]
    rw [he]
    exact criticalUnrootedTreeWeight_stirling
  have ht := powerTail_shift_ratio (by positivity : 0<1/Real.sqrt (2*Real.pi)) htail (forestProfileSize c)
  have hl := (ht.mul_const (forestProfileWeight c)).div forestCriticalMass_limit (Real.exp_ne_zero _)
  simp only [one_mul] at hl
  have he : forestProfileWeight c/Real.exp (1/2)=forestSmallTreeLimitMass c := by
    unfold forestSmallTreeLimitMass
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.exp_neg,div_eq_mul_inv,mul_comm]
  rw [he] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (2*forestProfileSize c)] with n hn
  rw [forestRemainderProfilePMF_exact n c hn]
  change (criticalUnrootedTreeWeight (n-forestProfileSize c)/criticalUnrootedTreeWeight n*forestProfileWeight c)/
    (forestCriticalMass n/criticalUnrootedTreeWeight n)=_
  have hu := (criticalUnrootedTreeWeight_pos n (by omega)).ne'
  have ha := (forestCriticalMass_pos n).ne'
  field_simp

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTree_min_summable (n : ℕ) :
    Summable (fun c => min (forestRemainderProfilePMF n c).toReal (forestSmallTreeLimitPMF c).toReal) :=
  Summable.of_nonneg_of_le (fun _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ => min_le_right _ _) (forestPMF_real_hasSum forestSmallTreeLimitPMF).summable

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTree_min_limit :
    Tendsto (fun n => ∑' c, min (forestRemainderProfilePMF n c).toReal (forestSmallTreeLimitPMF c).toReal)
      atTop (𝓝 1) := by
  rw [←(forestPMF_real_hasSum forestSmallTreeLimitPMF).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (bound:=fun c => (forestSmallTreeLimitPMF c).toReal)
    (forestPMF_real_hasSum _).summable
  · intro c
    simpa only [min_self] using (forestRemainderProfilePMF_pointwise c).min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (forestSmallTreeLimitPMF c).toReal) atTop
        (𝓝 (forestSmallTreeLimitPMF c).toReal))
  · filter_upwards with n c
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact min_le_right _ _

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTree_abs_identity (n : ℕ) :
    (∑' c, |(forestRemainderProfilePMF n c).toReal-(forestSmallTreeLimitPMF c).toReal|)=
      2-2*(∑' c,min (forestRemainderProfilePMF n c).toReal (forestSmallTreeLimitPMF c).toReal) := by
  have hp := forestPMF_real_hasSum (forestRemainderProfilePMF n)
  have hq := forestPMF_real_hasSum forestSmallTreeLimitPMF
  have hm := forestSmallTree_min_summable n
  have he (c : ℕ →₀ ℕ) :
      |(forestRemainderProfilePMF n c).toReal-(forestSmallTreeLimitPMF c).toReal|=
        (forestRemainderProfilePMF n c).toReal+(forestSmallTreeLimitPMF c).toReal-
          2*min (forestRemainderProfilePMF n c).toReal (forestSmallTreeLimitPMF c).toReal := by
    rcases le_total (forestRemainderProfilePMF n c).toReal (forestSmallTreeLimitPMF c).toReal with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  rw [(hp.summable.add hq.summable).tsum_sub (hm.mul_left 2),
    hp.summable.tsum_add hq.summable,tsum_mul_left,hp.tsum_eq,hq.tsum_eq]
  ring

/-- Whole residual profile total variation, on the genuine Finsupp state space. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestSmallTreeTotalVariation (n : ℕ) : ℝ :=
  (1/2:ℝ)*∑' c, |(forestRemainderProfilePMF n c).toReal-(forestSmallTreeLimitPMF c).toReal|

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTreeTotalVariation_limit :
    Tendsto forestSmallTreeTotalVariation atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∑' c, |(forestRemainderProfilePMF n c).toReal-
      (forestSmallTreeLimitPMF c).toReal|) atTop (𝓝 0) := by
    simp_rw [forestSmallTree_abs_identity]
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).mul forestSmallTree_min_limit)
    norm_num at h
    exact h
  simpa only [forestSmallTreeTotalVariation,mul_zero] using ht.const_mul (1/2:ℝ)


/-- The part of a profile outside a finite collection of observed coordinates. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def ProfileOutside (S : Finset ℕ) :=
  {d : ℕ →₀ ℕ // ∀ j∈S, d j=0}

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def profileMaskRate (S : Finset ℕ) (rate : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j∈S then 0 else rate j

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileMaskRate_nonneg (S : Finset ℕ) {rate : ℕ → ℝ} (hrate : ∀ j,0≤rate j) (j : ℕ) :
    0≤profileMaskRate S rate j := by
  unfold profileMaskRate
  split
  · exact le_rfl
  · exact hrate j

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileMaskRate_summable (S : Finset ℕ) {rate : ℕ → ℝ} (hrate : ∀ j,0≤rate j)
    (hs : Summable rate) : Summable (profileMaskRate S rate) :=
  hs.of_nonneg_of_le (profileMaskRate_nonneg S hrate) (fun j => by
    unfold profileMaskRate
    split
    · exact hrate j
    · exact le_rfl)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileMaskRate_total (S : Finset ℕ) {rate : ℕ → ℝ} (hrate : ∀ j,0≤rate j)
    (hs : Summable rate) :
    (∑' j,profileMaskRate S rate j)=(∑' j,rate j)-∑ j∈S,rate j := by
  let f := fun j : ℕ => if j∈S then rate j else 0
  have hf : Summable f := hs.of_nonneg_of_le (fun j => by
    change 0≤(if j∈S then rate j else 0)
    split
    · exact hrate j
    · exact le_rfl) (fun j => by
    change (if j∈S then rate j else 0)≤rate j
    split
    · exact le_rfl
    · exact hrate j)
  have hsum : (∑' j,f j)=∑ j∈S,rate j := by
    rw [tsum_eq_sum (s:=S) (by intro j hj; simp [f,hj])]
    exact Finset.sum_congr rfl (fun j hj => by simp [f,hj])
  have he : (fun j => f j+profileMaskRate S rate j)=rate := by
    funext j
    by_cases hj : j∈S <;> simp [f,profileMaskRate,hj]
  have ht := hf.tsum_add (profileMaskRate_summable S hrate hs)
  rw [he,hsum] at ht
  linarith

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileProduct_add_disjoint (rate : ℕ → ℝ) {c d : ℕ →₀ ℕ}
    (h : Disjoint c.support d.support) :
    profileProduct rate (c+d)=profileProduct rate c*profileProduct rate d := by
  unfold profileProduct Finsupp.prod
  rw [Finsupp.support_add_eq h,Finset.prod_union h]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    have hd : d j=0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hj)
    simp [Finsupp.add_apply,hd]
  · apply Finset.prod_congr rfl
    intro j hj
    have hc : c j=0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h.symm hj)
    simp [Finsupp.add_apply,hc]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileProduct_mask_eq (S : Finset ℕ) (rate : ℕ → ℝ) (d : ProfileOutside S) :
    profileProduct (profileMaskRate S rate) d.val=profileProduct rate d.val := by
  unfold profileProduct Finsupp.prod
  apply Finset.prod_congr rfl
  intro j hj
  have h : j∉S := fun h => (Finsupp.mem_support_iff.mp hj) (d.property j h)
  simp [profileMaskRate,h]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileProduct_mask_zero (S : Finset ℕ) (rate : ℕ → ℝ) (d : ℕ →₀ ℕ)
    (h : ¬∀ j∈S,d j=0) :
    profileProduct (profileMaskRate S rate) d=0 := by
  push Not at h
  obtain ⟨j,hj,hne⟩ := h
  unfold profileProduct Finsupp.prod
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hne)
  simp [profileMaskRate,hj,zero_pow hne]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileProduct_outside_total (S : Finset ℕ) (rate : ℕ → ℝ)
    (hrate : ∀ j,0≤rate j) (hs : Summable rate) :
    (∑' d : ProfileOutside S, ENNReal.ofReal (profileProduct rate d.val)) =
      ENNReal.ofReal (Real.exp ((∑' j,rate j)-∑ j∈S,rate j)) := by
  have hsupport : Function.support (fun d : ℕ →₀ ℕ =>
      ENNReal.ofReal (profileProduct (profileMaskRate S rate) d)) ⊆
      {d | ∀ j∈S,d j=0} := by
    intro d hd
    by_contra hn
    apply hd
    simp [profileProduct_mask_zero S rate d hn]
  calc
    _ = ∑' d : ProfileOutside S, ENNReal.ofReal (profileProduct (profileMaskRate S rate) d.val) := by
      simp_rw [profileProduct_mask_eq S rate]
    _ = ∑' d : ℕ →₀ ℕ, ENNReal.ofReal (profileProduct (profileMaskRate S rate) d) :=
      tsum_subtype_eq_of_support_subset hsupport
    _ = _ := by
      rw [profileProduct_total _ (profileMaskRate_nonneg S hrate) (profileMaskRate_summable S hrate hs),
        profileMaskRate_total S hrate hs]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def profileRestrictionFiber (S : Finset ℕ) (v : S → ℕ) :=
  {c : ℕ →₀ ℕ // ∀ j : S,c j.val=v j}

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def profileRestrictionEquiv (S : Finset ℕ) (v : S → ℕ) :
    ProfileOutside S ≃ profileRestrictionFiber S v where
  toFun d := ⟨finiteProfileExtend S v+d.val,fun j => by
    rw [Finsupp.add_apply,finiteProfileExtend_apply,dif_pos j.property,d.property j.val j.property,add_zero]⟩
  invFun c := ⟨c.val.filter (·∉S),fun j hj => by simp [hj]⟩
  left_inv d := by
    apply Subtype.ext
    ext j
    change (Finsupp.filter (·∉S) (finiteProfileExtend S v+d.val)) j=d.val j
    by_cases hj : j∈S
    · simp [hj,d.property j hj]
    · simp [hj,Finsupp.add_apply,finiteProfileExtend_apply]
  right_inv c := by
    apply Subtype.ext
    ext j
    change (finiteProfileExtend S v+c.val.filter (·∉S)) j=c.val j
    by_cases hj : j∈S
    · simp [Finsupp.add_apply,finiteProfileExtend_apply,hj,c.property ⟨j,hj⟩]
    · simp [Finsupp.add_apply,finiteProfileExtend_apply,hj]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileRestriction_disjoint (S : Finset ℕ) (v : S → ℕ) (d : ProfileOutside S) :
    Disjoint (finiteProfileExtend S v).support d.val.support := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  exact (Finsupp.mem_support_iff.mp hk) (d.property j (finiteProfileExtend_support S v hj))

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem profileProduct_finiteExtend (S : Finset ℕ) (v : S → ℕ) (rate : ℕ → ℝ) :
    profileProduct rate (finiteProfileExtend S v) = ∏ j : S, rate j.val^(v j)/((v j).factorial:ℝ) := by
  unfold profileProduct
  rw [Finsupp.prod_of_support_subset _ (finiteProfileExtend_support S v) _ (fun j _ => by simp),
    ←Finset.prod_attach]
  change (∏ j : S, rate j.val^(finiteProfileExtend S v j.val)/
    (((finiteProfileExtend S v) j.val).factorial:ℝ))=_
  apply Finset.prod_congr rfl
  intro j hj
  rw [finiteProfileExtend_apply,dif_pos j.property]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTreeLimit_restriction_mass (S : Finset ℕ) (v : S → ℕ) :
    (∑' c : profileRestrictionFiber S v,forestSmallTreeLimitPMF c.val) =
      ENNReal.ofReal (Real.exp (-(∑ j∈S,forestSmallTreeRate j))*
        profileProduct forestSmallTreeRate (finiteProfileExtend S v)) := by
  rw [←(profileRestrictionEquiv S v).tsum_eq]
  have he (d : ProfileOutside S) : forestSmallTreeLimitPMF ((profileRestrictionEquiv S v) d).val =
      ENNReal.ofReal (Real.exp (-1/2)*profileProduct forestSmallTreeRate (finiteProfileExtend S v))*
        ENNReal.ofReal (profileProduct forestSmallTreeRate d.val) := by
    change ENNReal.ofReal (Real.exp (-1/2)*forestProfileWeight (finiteProfileExtend S v+d.val))=_
    rw [forestProfileWeight_eq_product,profileProduct_add_disjoint _ (profileRestriction_disjoint S v d),
      ←mul_assoc,ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
        (profileProduct_nonneg forestSmallTreeRate_nonneg _))]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left,profileProduct_outside_total S forestSmallTreeRate forestSmallTreeRate_nonneg
    forestSmallTreeRate_total.1,forestSmallTreeRate_total.2,←ENNReal.ofReal_mul
      (mul_nonneg (Real.exp_pos _).le (profileProduct_nonneg forestSmallTreeRate_nonneg _))]
  congr 1
  rw [mul_comm (Real.exp (-1/2)) _,mul_assoc,←Real.exp_add,
    show (-1/2:ℝ)+(1/2-∑ j∈S,forestSmallTreeRate j)=-(∑ j∈S,forestSmallTreeRate j) by ring,mul_comm]

/-- Actual finite-coordinate projection of the countable profile law. Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestSmallTreeMarginal (S : Finset ℕ) : PMF (S → ℕ) :=
  forestSmallTreeLimitPMF.map (fun c j => c j.val)

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
def forestSmallTreePoissonRate (j : ℕ) : ℝ≥0 :=
  ⟨forestSmallTreeRate j,forestSmallTreeRate_nonneg j⟩

/-- Every finite family has exactly the product law of the indicated Poisson
coordinates. This proves independence, not merely one-coordinate convergence. Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTreeMarginal_exact (S : Finset ℕ) (v : S → ℕ) :
    forestSmallTreeMarginal S v =
      ∏ j : S, ProbabilityTheory.poissonPMF (forestSmallTreePoissonRate j.val) (v j) := by
  classical
  have hsupport : Function.support (fun c : ℕ →₀ ℕ =>
      if v=(fun j : S => c j.val) then forestSmallTreeLimitPMF c else 0) ⊆
      {c | ∀ j:S,c j.val=v j} := by
    intro c hc
    by_contra hn
    have hne : v≠(fun j : S => c j.val) := by
      intro h
      apply hn
      intro j
      exact (congrFun h j).symm
    apply hc
    simp [hne]
  have hm : forestSmallTreeMarginal S v =
      (∑' c : profileRestrictionFiber S v,forestSmallTreeLimitPMF c.val) := by
    rw [forestSmallTreeMarginal,PMF.map_apply]
    calc
      _ = ∑' c : ℕ →₀ ℕ, if v=(fun j : S => c j.val) then forestSmallTreeLimitPMF c else 0 := by
        apply tsum_congr
        intro c
        by_cases h : v=(fun j:S => c j.val) <;> simp [h]
      _ = ∑' c : profileRestrictionFiber S v,
          if v=(fun j : S => c.val j.val) then forestSmallTreeLimitPMF c.val else 0 :=
        (tsum_subtype_eq_of_support_subset hsupport).symm
      _ = _ := by
        apply tsum_congr
        intro c
        have he : v=(fun j:S => c.val j.val) := funext (fun j => (c.property j).symm)
        simp [he]
  rw [hm,forestSmallTreeLimit_restriction_mass,profileProduct_finiteExtend]
  simp_rw [←ProbabilityTheory.poissonPMFReal_ofReal_eq_poissonPMF]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun j _ => ProbabilityTheory.poissonPMFReal_nonneg)]
  congr 1
  simp only [ProbabilityTheory.poissonPMFReal,forestSmallTreePoissonRate,NNReal.coe_mk,mul_div_assoc]
  rw [Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_neg_distrib]
  change Real.exp (-(∑ j∈S,forestSmallTreeRate j))*_ =
    Real.exp (-(∑ j ∈ S.attach,forestSmallTreeRate j.val))*_
  rw [Finset.sum_attach]

/-- Math Workspace anchor: h-4d99ff5b51f5d858 -/
theorem forestSmallTreeProfile_finite_support (c : ℕ →₀ ℕ) :
    {j | c j≠0}.Finite := by
  simpa only [←Finsupp.mem_support_iff] using c.support.finite_toSet

end
end MathLibrary.AnalyticCombinatorics
