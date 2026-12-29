import MathLibrary.AnalyticCombinatorics.BicyclicFiveCount
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.GetD

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph PowerSeries
open scoped Classical

/-- The actual ten unordered non-loop edges, with an explicit small integer
encoding. Mask calculations avoid large nested Sym2 quotient reductions. Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveEdgeAt (i : Fin 10) : Sym2 (Fin 5) :=
  ![s(0,1),s(0,2),s(0,3),s(0,4),s(1,2),s(1,3),s(1,4),s(2,3),s(2,4),s(3,4)] i

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveLiteralEdges : Finset (Sym2 (Fin 5)) := univ.image fiveEdgeAt

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveLiteralDegree (S : Finset (Sym2 (Fin 5))) (a : Fin 5) : ℕ :=
  ((univ : Finset (Fin 5)).filter (fun b=>s(a,b)∈S)).card

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveMaskIndexSet (m : Fin 1024) : Finset (Fin 10) :=
  univ.filter (fun i=>m.val.testBit i.val)

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveMaskEdges (m : Fin 1024) : Finset (Sym2 (Fin 5)) :=
  (fiveMaskIndexSet m).image fiveEdgeAt

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveMaskCore (m : Fin 1024) : Prop :=
  (fiveMaskIndexSet m).card=6 ∧ ∀ a : Fin 5,2≤fiveLiteralDegree (fiveMaskEdges m) a

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
instance fiveMaskCoreDecidable (m : Fin 1024) : Decidable (fiveMaskCore m) := by unfold fiveMaskCore; infer_instance

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveLabelLookup (l : List (Fin 5)) (a : Fin 5) : Fin 5 := l.getD a.val 0

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRelabelEdges (l : List (Fin 5)) (S : Finset (Sym2 (Fin 5))) :
    Finset (Sym2 (Fin 5)) := S.image (Sym2.map (fiveLabelLookup l))

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveThetaAllLongEdges : Finset (Sym2 (Fin 5)) :=
  {s(0,2),s(2,1),s(0,3),s(3,1),s(0,4),s(4,1)}

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveThetaDirectEdges : Finset (Sym2 (Fin 5)) :=
  {s(0,1),s(0,2),s(2,1),s(0,3),s(3,4),s(4,1)}

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveFigureEightEdges : Finset (Sym2 (Fin 5)) :=
  {s(0,1),s(1,2),s(2,0),s(0,3),s(3,4),s(4,0)}

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveCoreTemplate (kind : Fin 3) : Finset (Sym2 (Fin 5)) :=
  if kind=0 then fiveThetaAllLongEdges else if kind=1 then fiveThetaDirectEdges else fiveFigureEightEdges

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveFigureChoices : Finset (Fin 5 × Finset (Fin 5)) :=
  (univ : Finset (Fin 5)).biUnion (fun i=>
    (((univ : Finset (Fin 5)).erase i).powersetCard 2).image (fun A=>(i,A)))

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveFigureChoiceEdges (p : Fin 5 × Finset (Fin 5)) : Finset (Sym2 (Fin 5)) :=
  fiveLiteralEdges.filter (fun e=>
    p.1∈e ∨ (∀ x : Fin 5,x∈e→x∈p.2) ∨
      (∀ x : Fin 5,x∈e→x≠p.1 ∧ x∉p.2))

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveFigureChoiceMask (p : Fin 5 × Finset (Fin 5)) : Fin 1024 :=
  ⟨((∑ i : Fin 10,if fiveEdgeAt i∈fiveFigureChoiceEdges p then 2^i.val else 0) % 1024),
    Nat.mod_lt _ (by decide)⟩

/-- Each row is a proposed finite witness, independently checked by the
ordinary Lean kernel in small blocks. Kind 0 and 1 are the two theta path
patterns; kind 2 is a figure-eight. Math Workspace anchor: h-6168cb20d891ab52 -/
structure FiveCoreRow where
  mask : Fin 1024
  kind : Fin 3
  labels : List (Fin 5)
  deriving DecidableEq

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveCoreRowValid (r : FiveCoreRow) : Prop :=
  fiveMaskCore r.mask ∧ r.labels.length=5 ∧ r.labels.Nodup ∧
  fiveMaskEdges r.mask=fiveRelabelEdges r.labels (fiveCoreTemplate r.kind) ∧
  (r.kind=2 → (fiveFigureChoices.filter (fun p=>fiveFigureChoiceEdges p=fiveMaskEdges r.mask)).card=2)

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
instance fiveCoreRowValidDecidable (r : FiveCoreRow) : Decidable (fiveCoreRowValid r) := by unfold fiveCoreRowValid; infer_instance

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRows0 : List FiveCoreRow := [
  ⟨126,0,[0,1,2,3,4]⟩,
  ⟨207,2,[0,1,4,2,3]⟩,
  ⟨221,1,[0,1,4,3,2]⟩,
  ⟨222,1,[0,2,3,4,1]⟩,
  ⟨235,1,[0,1,4,2,3]⟩,
  ⟨238,1,[0,3,2,4,1]⟩,
  ⟨249,2,[1,0,4,2,3]⟩,
  ⟨250,1,[1,2,3,4,0]⟩,
  ⟨252,1,[1,3,2,4,0]⟩,
  ⟨303,2,[0,1,3,2,4]⟩
]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRows1 : List FiveCoreRow := [
  ⟨317,1,[0,1,3,4,2]⟩,
  ⟨318,1,[0,2,4,3,1]⟩,
  ⟨359,1,[0,1,3,2,4]⟩,
  ⟨366,1,[0,4,2,3,1]⟩,
  ⟨373,2,[1,0,3,2,4]⟩,
  ⟨374,1,[1,2,4,3,0]⟩,
  ⟨380,1,[1,4,2,3,0]⟩,
  ⟨413,0,[0,2,1,3,4]⟩,
  ⟨427,1,[0,2,4,1,3]⟩,
  ⟨429,1,[0,3,1,4,2]⟩
]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRows2 : List FiveCoreRow := [
  ⟨441,1,[1,2,3,0,4]⟩,
  ⟨442,2,[2,0,4,1,3]⟩,
  ⟨444,1,[2,3,1,4,0]⟩,
  ⟨455,1,[0,2,3,1,4]⟩,
  ⟨461,1,[0,4,1,3,2]⟩,
  ⟨469,1,[1,2,4,0,3]⟩,
  ⟨470,2,[2,0,3,1,4]⟩,
  ⟨476,1,[2,4,1,3,0]⟩,
  ⟨483,0,[1,2,0,3,4]⟩,
  ⟨485,1,[1,3,0,4,2]⟩
]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRows3 : List FiveCoreRow := [
  ⟨486,1,[2,3,0,4,1]⟩,
  ⟨489,1,[1,4,0,3,2]⟩,
  ⟨490,1,[2,4,0,3,1]⟩,
  ⟨492,0,[3,4,0,1,2]⟩,
  ⟨543,2,[0,1,2,3,4]⟩,
  ⟨571,1,[0,1,2,4,3]⟩,
  ⟨574,1,[0,3,4,2,1]⟩,
  ⟨599,1,[0,1,2,3,4]⟩,
  ⟨606,1,[0,4,3,2,1]⟩,
  ⟨627,2,[1,0,2,3,4]⟩
]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRows4 : List FiveCoreRow := [
  ⟨630,1,[1,3,4,2,0]⟩,
  ⟨634,1,[1,4,3,2,0]⟩,
  ⟨667,1,[0,2,1,4,3]⟩,
  ⟨669,1,[0,3,4,1,2]⟩,
  ⟨683,0,[0,3,1,2,4]⟩,
  ⟨697,1,[1,3,2,0,4]⟩,
  ⟨698,1,[2,3,1,0,4]⟩,
  ⟨700,2,[3,0,4,1,2]⟩,
  ⟨711,1,[0,3,2,1,4]⟩,
  ⟨715,1,[0,4,1,2,3]⟩
]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRows5 : List FiveCoreRow := [
  ⟨723,1,[1,2,0,4,3]⟩,
  ⟨725,0,[1,3,0,2,4]⟩,
  ⟨726,1,[2,3,0,1,4]⟩,
  ⟨729,1,[1,4,0,2,3]⟩,
  ⟨730,0,[2,4,0,1,3]⟩,
  ⟨732,1,[3,4,0,2,1]⟩,
  ⟨739,1,[1,3,4,0,2]⟩,
  ⟨742,2,[3,0,2,1,4]⟩,
  ⟨746,1,[3,4,1,2,0]⟩,
  ⟨791,1,[0,2,1,3,4]⟩
]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRows6 : List FiveCoreRow := [
  ⟨797,1,[0,4,3,1,2]⟩,
  ⟨807,1,[0,3,1,2,4]⟩,
  ⟨811,1,[0,4,2,1,3]⟩,
  ⟨819,1,[1,2,0,3,4]⟩,
  ⟨821,1,[1,3,0,2,4]⟩,
  ⟨822,0,[2,3,0,1,4]⟩,
  ⟨825,0,[1,4,0,2,3]⟩,
  ⟨826,1,[2,4,0,1,3]⟩,
  ⟨828,1,[3,4,0,1,2]⟩,
  ⟨839,0,[0,4,1,2,3]⟩
]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRows7 : List FiveCoreRow := [
  ⟨853,1,[1,4,2,0,3]⟩,
  ⟨854,1,[2,4,1,0,3]⟩,
  ⟨860,2,[4,0,3,1,2]⟩,
  ⟨867,1,[1,4,3,0,2]⟩,
  ⟨870,1,[3,4,1,0,2]⟩,
  ⟨874,2,[4,0,2,1,3]⟩,
  ⟨915,2,[2,0,1,3,4]⟩,
  ⟨917,1,[2,3,4,1,0]⟩,
  ⟨921,1,[2,4,3,1,0]⟩,
  ⟨931,1,[2,3,4,0,1]⟩
]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveRows8 : List FiveCoreRow := [
  ⟨933,2,[3,0,1,2,4]⟩,
  ⟨937,1,[3,4,2,1,0]⟩,
  ⟨963,1,[2,4,3,0,1]⟩,
  ⟨965,1,[3,4,2,0,1]⟩,
  ⟨969,2,[4,0,1,2,3]⟩
]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveCoreRows : List FiveCoreRow := fiveRows0++fiveRows1++fiveRows2++fiveRows3++fiveRows4++fiveRows5++fiveRows6++fiveRows7++fiveRows8

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRows0_valid : ∀ r∈fiveRows0,fiveCoreRowValid r := by
  have h : List.Forall fiveCoreRowValid fiveRows0 := by
    simp only [fiveRows0,List.Forall]
    decide
  exact List.forall_iff_forall_mem.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRows1_valid : ∀ r∈fiveRows1,fiveCoreRowValid r := by
  have h : List.Forall fiveCoreRowValid fiveRows1 := by
    simp only [fiveRows1,List.Forall]
    decide
  exact List.forall_iff_forall_mem.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRows2_valid : ∀ r∈fiveRows2,fiveCoreRowValid r := by
  have h : List.Forall fiveCoreRowValid fiveRows2 := by
    simp only [fiveRows2,List.Forall]
    decide
  exact List.forall_iff_forall_mem.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRows3_valid : ∀ r∈fiveRows3,fiveCoreRowValid r := by
  have h : List.Forall fiveCoreRowValid fiveRows3 := by
    simp only [fiveRows3,List.Forall]
    decide
  exact List.forall_iff_forall_mem.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRows4_valid : ∀ r∈fiveRows4,fiveCoreRowValid r := by
  have h : List.Forall fiveCoreRowValid fiveRows4 := by
    simp only [fiveRows4,List.Forall]
    decide
  exact List.forall_iff_forall_mem.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRows5_valid : ∀ r∈fiveRows5,fiveCoreRowValid r := by
  have h : List.Forall fiveCoreRowValid fiveRows5 := by
    simp only [fiveRows5,List.Forall]
    decide
  exact List.forall_iff_forall_mem.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRows6_valid : ∀ r∈fiveRows6,fiveCoreRowValid r := by
  have h : List.Forall fiveCoreRowValid fiveRows6 := by
    simp only [fiveRows6,List.Forall]
    decide
  exact List.forall_iff_forall_mem.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRows7_valid : ∀ r∈fiveRows7,fiveCoreRowValid r := by
  have h : List.Forall fiveCoreRowValid fiveRows7 := by
    simp only [fiveRows7,List.Forall]
    decide
  exact List.forall_iff_forall_mem.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRows8_valid : ∀ r∈fiveRows8,fiveCoreRowValid r := by
  have h : List.Forall fiveCoreRowValid fiveRows8 := by
    simp only [fiveRows8,List.Forall]
    decide
  exact List.forall_iff_forall_mem.mp h

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveCoreRows_valid : ∀ r∈fiveCoreRows,fiveCoreRowValid r := by
  rw [fiveCoreRows]
  exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨fiveRows0_valid,fiveRows1_valid⟩,fiveRows2_valid⟩,fiveRows3_valid⟩,fiveRows4_valid⟩,fiveRows5_valid⟩,fiveRows6_valid⟩,fiveRows7_valid⟩,fiveRows8_valid⟩

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveThetaMaskSet : Finset (Fin 1024) :=
  ((fiveCoreRows.filter (fun r=>r.kind≠2)).map FiveCoreRow.mask).toFinset

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveFigureMaskSet : Finset (Fin 1024) :=
  ((fiveCoreRows.filter (fun r=>r.kind=2)).map FiveCoreRow.mask).toFinset

/- Bounded ordinary reduction in 32 separate cases, each checking only
32 masks. Every possible simple graph subset is represented, not sampled. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock0 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((0:Fin 32),j)) ↔
      finProdFinEquiv ((0:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock1 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((1:Fin 32),j)) ↔
      finProdFinEquiv ((1:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock2 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((2:Fin 32),j)) ↔
      finProdFinEquiv ((2:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock3 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((3:Fin 32),j)) ↔
      finProdFinEquiv ((3:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock4 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((4:Fin 32),j)) ↔
      finProdFinEquiv ((4:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock5 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((5:Fin 32),j)) ↔
      finProdFinEquiv ((5:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock6 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((6:Fin 32),j)) ↔
      finProdFinEquiv ((6:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock7 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((7:Fin 32),j)) ↔
      finProdFinEquiv ((7:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock8 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((8:Fin 32),j)) ↔
      finProdFinEquiv ((8:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock9 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((9:Fin 32),j)) ↔
      finProdFinEquiv ((9:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock10 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((10:Fin 32),j)) ↔
      finProdFinEquiv ((10:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock11 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((11:Fin 32),j)) ↔
      finProdFinEquiv ((11:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock12 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((12:Fin 32),j)) ↔
      finProdFinEquiv ((12:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock13 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((13:Fin 32),j)) ↔
      finProdFinEquiv ((13:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock14 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((14:Fin 32),j)) ↔
      finProdFinEquiv ((14:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock15 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((15:Fin 32),j)) ↔
      finProdFinEquiv ((15:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock16 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((16:Fin 32),j)) ↔
      finProdFinEquiv ((16:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock17 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((17:Fin 32),j)) ↔
      finProdFinEquiv ((17:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock18 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((18:Fin 32),j)) ↔
      finProdFinEquiv ((18:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock19 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((19:Fin 32),j)) ↔
      finProdFinEquiv ((19:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock20 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((20:Fin 32),j)) ↔
      finProdFinEquiv ((20:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock21 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((21:Fin 32),j)) ↔
      finProdFinEquiv ((21:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock22 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((22:Fin 32),j)) ↔
      finProdFinEquiv ((22:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock23 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((23:Fin 32),j)) ↔
      finProdFinEquiv ((23:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock24 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((24:Fin 32),j)) ↔
      finProdFinEquiv ((24:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock25 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((25:Fin 32),j)) ↔
      finProdFinEquiv ((25:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock26 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((26:Fin 32),j)) ↔
      finProdFinEquiv ((26:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock27 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((27:Fin 32),j)) ↔
      finProdFinEquiv ((27:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock28 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((28:Fin 32),j)) ↔
      finProdFinEquiv ((28:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock29 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((29:Fin 32),j)) ↔
      finProdFinEquiv ((29:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock30 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((30:Fin 32),j)) ↔
      finProdFinEquiv ((30:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCoreBlock31 :
    ∀ j : Fin 32, fiveMaskCore (finProdFinEquiv ((31:Fin 32),j)) ↔
      finProdFinEquiv ((31:Fin 32),j)∈fiveCoreRows.map FiveCoreRow.mask := by decide

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskCore_iff_table (m : Fin 1024) :
    fiveMaskCore m ↔ m∈fiveCoreRows.map FiveCoreRow.mask := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin 32 × Fin 32 ≃ Fin 1024).surjective m
  fin_cases i
  · exact fiveMaskCoreBlock0 j
  · exact fiveMaskCoreBlock1 j
  · exact fiveMaskCoreBlock2 j
  · exact fiveMaskCoreBlock3 j
  · exact fiveMaskCoreBlock4 j
  · exact fiveMaskCoreBlock5 j
  · exact fiveMaskCoreBlock6 j
  · exact fiveMaskCoreBlock7 j
  · exact fiveMaskCoreBlock8 j
  · exact fiveMaskCoreBlock9 j
  · exact fiveMaskCoreBlock10 j
  · exact fiveMaskCoreBlock11 j
  · exact fiveMaskCoreBlock12 j
  · exact fiveMaskCoreBlock13 j
  · exact fiveMaskCoreBlock14 j
  · exact fiveMaskCoreBlock15 j
  · exact fiveMaskCoreBlock16 j
  · exact fiveMaskCoreBlock17 j
  · exact fiveMaskCoreBlock18 j
  · exact fiveMaskCoreBlock19 j
  · exact fiveMaskCoreBlock20 j
  · exact fiveMaskCoreBlock21 j
  · exact fiveMaskCoreBlock22 j
  · exact fiveMaskCoreBlock23 j
  · exact fiveMaskCoreBlock24 j
  · exact fiveMaskCoreBlock25 j
  · exact fiveMaskCoreBlock26 j
  · exact fiveMaskCoreBlock27 j
  · exact fiveMaskCoreBlock28 j
  · exact fiveMaskCoreBlock29 j
  · exact fiveMaskCoreBlock30 j
  · exact fiveMaskCoreBlock31 j

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaMask_count : fiveThetaMaskSet.card=70 := by decide

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskSet_disjoint : Disjoint fiveThetaMaskSet fiveFigureMaskSet := by decide

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveFigureChoice_count : fiveFigureChoices.card=5*Nat.choose 4 2 := by decide

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveFigureChoice_covered : ∀ p∈fiveFigureChoices,
    fiveFigureChoiceMask p∈fiveFigureMaskSet ∧
      fiveMaskEdges (fiveFigureChoiceMask p)=fiveFigureChoiceEdges p := by
  have h : ∀ p : ↥fiveFigureChoices, fiveFigureChoiceMask p.val∈fiveFigureMaskSet ∧
      fiveMaskEdges (fiveFigureChoiceMask p.val)=fiveFigureChoiceEdges p.val := by decide
  exact fun p hp=>h ⟨p,hp⟩

noncomputable section

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveEdgeAt_injective : Function.Injective fiveEdgeAt := by decide

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveLiteralEdges_eq_complete : fiveLiteralEdges=(⊤ : SimpleGraph (Fin 5)).edgeFinset := by
  have hl : fiveLiteralEdges={s(0,1),s(0,2),s(0,3),s(0,4),s(1,2),s(1,3),s(1,4),s(2,3),s(2,4),s(3,4)} := by decide
  rw [hl]
  ext e
  induction e using Sym2.inductionOn with
  | _ a b => fin_cases a <;> fin_cases b <;> decide

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskIndexSet_injective : Function.Injective fiveMaskIndexSet := by
  intro m n h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<10
  · let i : Fin 10 := ⟨j,hj⟩
    have he := congrArg (fun S : Finset (Fin 10)=>i∈S) h
    have hiff : (m.val.testBit j=true) ↔ (n.val.testBit j=true) := by
      simpa [fiveMaskIndexSet,i] using Iff.of_eq he
    cases hm : m.val.testBit j <;> cases hn : n.val.testBit j <;> simp_all
  · have hpow : 1024≤2^j := by
      change 2^10≤2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (m.isLt.trans_le hpow),
      Nat.testBit_eq_false_of_lt (n.isLt.trans_le hpow)]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskIndexSet_surjective : Function.Surjective fiveMaskIndexSet := by
  have h : Fintype.card (Fin 1024)=Fintype.card (Finset (Fin 10)) := by
    rw [Fintype.card_finset,Fintype.card_fin,Fintype.card_fin]
    decide
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq h)).mp fiveMaskIndexSet_injective

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskEdges_injective : Function.Injective fiveMaskEdges := by
  intro m n he
  apply fiveMaskIndexSet_injective
  exact Finset.image_injective fiveEdgeAt_injective he

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskEdges_subset_complete (m : Fin 1024) :
    fiveMaskEdges m⊆(⊤ : SimpleGraph (Fin 5)).edgeFinset := by
  rw [←fiveLiteralEdges_eq_complete]
  exact image_subset_image (subset_univ _)

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskEdges_card (m : Fin 1024) :
    (fiveMaskEdges m).card=(fiveMaskIndexSet m).card :=
  card_image_of_injective _ fiveEdgeAt_injective

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveFigureMask_fibres (m : Fin 1024) (hm : m∈fiveFigureMaskSet) :
    (fiveFigureChoices.filter (fun p=>fiveFigureChoiceEdges p=fiveMaskEdges m)).card=2 := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have h := fiveCoreRows_valid r (List.mem_filter.mp hr).1
  exact he ▸ h.2.2.2.2 (by simpa using (List.mem_filter.mp hr).2)

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveFigureChoice_image :
    fiveFigureChoices.image fiveFigureChoiceEdges=fiveFigureMaskSet.image fiveMaskEdges := by
  apply subset_antisymm
  · intro S hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨fiveFigureChoiceMask p,(fiveFigureChoice_covered p hp).1,
      (fiveFigureChoice_covered p hp).2⟩
  · intro S hs
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
    have hc := fiveFigureMask_fibres m hm
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<(fiveFigureChoices.filter (fun p=>fiveFigureChoiceEdges p=fiveMaskEdges m)).card by omega)
    exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveFigureMask_count : fiveFigureMaskSet.card=15 := by
  have h := card_eq_sum_card_image fiveFigureChoiceEdges fiveFigureChoices
  rw [fiveFigureChoice_count,fiveFigureChoice_image] at h
  have hconst : ∀ S∈fiveFigureMaskSet.image fiveMaskEdges,
      (fiveFigureChoices.filter (fun p=>fiveFigureChoiceEdges p=S)).card=2 := by
    intro S hs
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
    exact fiveFigureMask_fibres m hm
  rw [sum_const_nat hconst,card_image_of_injective _ fiveMaskEdges_injective,
    show Nat.choose 4 2=6 by decide] at h
  omega

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveLabelLookup_injective (l : List (Fin 5)) (hlen : l.length=5) (hn : l.Nodup) :
    Function.Injective (fiveLabelLookup l) := by
  intro x y he
  have hx : x.val<l.length := by rw [hlen]; exact x.isLt
  have hy : y.val<l.length := by rw [hlen]; exact y.isLt
  have hget : l.get ⟨x.val,hx⟩=l.get ⟨y.val,hy⟩ := by
    unfold fiveLabelLookup at he
    rw [List.getD_eq_getElem l 0 hx,List.getD_eq_getElem l 0 hy] at he
    exact he
  exact Fin.ext (congrArg (fun z:Fin l.length=>z.val) (hn.injective_get hget))

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveLabelPermutation (l : List (Fin 5)) (hlen : l.length=5) (hn : l.Nodup) :
    Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (fiveLabelLookup l) (fiveLabelLookup_injective l hlen hn).bijective_of_finite

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveRelabelEdges_iso (l : List (Fin 5)) (hlen : l.length=5) (hn : l.Nodup)
    (S : Finset (Sym2 (Fin 5))) :
    Nonempty (fromEdgeSet (↑S : Set (Sym2 (Fin 5))) ≃g
      fromEdgeSet (↑(fiveRelabelEdges l S) : Set (Sym2 (Fin 5)))) := by
  let f := fiveLabelPermutation l hlen hn
  refine ⟨⟨f,?_⟩⟩
  intro a b
  simp only [fromEdgeSet_adj,Finset.mem_coe,fiveRelabelEdges,mem_image]
  change (∃ e∈S,Sym2.map (fiveLabelLookup l) e=s(f a,f b)) ∧ f a≠f b ↔ s(a,b)∈S ∧ a≠b
  constructor
  · rintro ⟨⟨e,he,hmap⟩,hne⟩
    have heq : e=s(a,b) := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        change s(f x,f y)=s(f a,f b) at hmap
        rw [Sym2.eq_iff] at hmap ⊢
        exact hmap.imp (fun h=>⟨f.injective h.1,f.injective h.2⟩)
          (fun h=>⟨f.injective h.1,f.injective h.2⟩)
    exact ⟨heq ▸ he,fun h=>hne (congrArg f h)⟩
  · rintro ⟨he,hab⟩
    exact ⟨⟨s(a,b),he,rfl⟩,f.injective.ne hab⟩

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveGraphOfMask_edges (m : Fin 1024) :
    (fromEdgeSet (↑(fiveMaskEdges m):Set (Sym2 (Fin 5)))).edgeFinset=fiveMaskEdges m := by
  ext e
  rw [mem_edgeFinset,edgeSet_fromEdgeSet]
  simp only [Set.mem_diff,Finset.mem_coe,Sym2.mem_diagSet]
  exact ⟨And.left,fun he=>⟨he,(⊤ : SimpleGraph (Fin 5)).not_isDiag_of_mem_edgeSet
    (mem_edgeFinset.mp (fiveMaskEdges_subset_complete m he))⟩⟩

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveGraphOfMask (m : Fin 1024) (h : fiveMaskCore m) : FiveSixEdgeGraph := by
  refine ⟨fromEdgeSet (↑(fiveMaskEdges m):Set (Sym2 (Fin 5))),?_⟩
  rw [Nat.card_eq_fintype_card,←edgeFinset_card,fiveGraphOfMask_edges,fiveMaskEdges_card,h.1]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveGraphOfMask_actual_edges (m : Fin 1024) (h : fiveMaskCore m) :
    (fiveGraphOfMask m h).val.edgeFinset=fiveMaskEdges m := by
  ext e
  simp only [fiveGraphOfMask,Subtype.coe_mk,mem_edgeFinset,edgeSet_fromEdgeSet,
    Set.mem_diff,Finset.mem_coe,Sym2.mem_diagSet]
  exact ⟨And.left,fun he=>⟨he,(⊤ : SimpleGraph (Fin 5)).not_isDiag_of_mem_edgeSet
    (mem_edgeFinset.mp (fiveMaskEdges_subset_complete m he))⟩⟩

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveDegree_actual (G : FiveSixEdgeGraph) (a : Fin 5) :
    fiveLiteralDegree G.val.edgeFinset a=G.val.degree a := by
  unfold fiveLiteralDegree SimpleGraph.degree
  congr 1
  ext b
  simp [mem_neighborFinset,mem_edgeFinset]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveActualGraph_has_mask (G : FiveSixEdgeGraph) :
    ∃ m : Fin 1024,fiveMaskEdges m=G.val.edgeFinset := by
  let S : Finset (Fin 10) := univ.filter (fun i=>fiveEdgeAt i∈G.val.edgeFinset)
  obtain ⟨m,hm⟩ := fiveMaskIndexSet_surjective S
  refine ⟨m,?_⟩
  unfold fiveMaskEdges
  rw [hm]
  ext e
  constructor
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hi).2
  · intro he
    have heTop := (edgeFinset_mono (show G.val≤⊤ from le_top)) he
    rw [←fiveLiteralEdges_eq_complete] at heTop
    obtain ⟨i,_,rfl⟩ := mem_image.mp heTop
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskTheta_valid (m : Fin 1024) (hm : m∈fiveThetaMaskSet) : fiveMaskCore m := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  exact he ▸ (fiveCoreRows_valid r (List.mem_filter.mp hr).1).1

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveMaskFigure_valid (m : Fin 1024) (hm : m∈fiveFigureMaskSet) : fiveMaskCore m := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  exact he ▸ (fiveCoreRows_valid r (List.mem_filter.mp hr).1).1

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def FiveCoreGraph := {G : FiveSixEdgeGraph // ∀ a,2≤G.val.degree a}
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def FiveThetaCoreGraph := {G : FiveSixEdgeGraph // ∃ m∈fiveThetaMaskSet,fiveMaskEdges m=G.val.edgeFinset}
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def FiveFigureEightCoreGraph := {G : FiveSixEdgeGraph // ∃ m∈fiveFigureMaskSet,fiveMaskEdges m=G.val.edgeFinset}

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveThetaCoreGraph_equiv : ↥fiveThetaMaskSet ≃ FiveThetaCoreGraph :=
  Equiv.ofBijective (fun m=>⟨fiveGraphOfMask m.val (fiveMaskTheta_valid m.val m.prop),by
    exact ⟨m.val,m.prop,(fiveGraphOfMask_actual_edges _ _).symm⟩⟩) ⟨by
      intro a b hab
      apply Subtype.ext
      apply fiveMaskEdges_injective
      have he := congrArg (fun G : FiveThetaCoreGraph=>G.val.val.edgeFinset) hab
      change (fiveGraphOfMask a.val (fiveMaskTheta_valid a.val a.prop)).val.edgeFinset =
        (fiveGraphOfMask b.val (fiveMaskTheta_valid b.val b.prop)).val.edgeFinset at he
      rw [fiveGraphOfMask_actual_edges,fiveGraphOfMask_actual_edges] at he
      exact he,by
      intro G
      obtain ⟨m,hm,he⟩ := G.prop
      refine ⟨⟨m,hm⟩,Subtype.ext (Subtype.ext (edgeFinset_inj.mp ?_))⟩
      change (fiveGraphOfMask m (fiveMaskTheta_valid m hm)).val.edgeFinset=G.val.val.edgeFinset
      rw [fiveGraphOfMask_actual_edges]
      exact he⟩

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveFigureCoreGraph_equiv : ↥fiveFigureMaskSet ≃ FiveFigureEightCoreGraph :=
  Equiv.ofBijective (fun m=>⟨fiveGraphOfMask m.val (fiveMaskFigure_valid m.val m.prop),by
    exact ⟨m.val,m.prop,(fiveGraphOfMask_actual_edges _ _).symm⟩⟩) ⟨by
      intro a b hab
      apply Subtype.ext
      apply fiveMaskEdges_injective
      have he := congrArg (fun G : FiveFigureEightCoreGraph=>G.val.val.edgeFinset) hab
      change (fiveGraphOfMask a.val (fiveMaskFigure_valid a.val a.prop)).val.edgeFinset =
        (fiveGraphOfMask b.val (fiveMaskFigure_valid b.val b.prop)).val.edgeFinset at he
      rw [fiveGraphOfMask_actual_edges,fiveGraphOfMask_actual_edges] at he
      exact he,by
      intro G
      obtain ⟨m,hm,he⟩ := G.prop
      refine ⟨⟨m,hm⟩,Subtype.ext (Subtype.ext (edgeFinset_inj.mp ?_))⟩
      change (fiveGraphOfMask m (fiveMaskFigure_valid m hm)).val.edgeFinset=G.val.val.edgeFinset
      rw [fiveGraphOfMask_actual_edges]
      exact he⟩

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaCoreGraph_count : Nat.card FiveThetaCoreGraph=70 := by
  rw [←Nat.card_congr fiveThetaCoreGraph_equiv,Nat.card_eq_fintype_card,Fintype.card_coe,
    fiveThetaMask_count]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveFigureCoreGraph_count : Nat.card FiveFigureEightCoreGraph=15 := by
  rw [←Nat.card_congr fiveFigureCoreGraph_equiv,Nat.card_eq_fintype_card,Fintype.card_coe,
    fiveFigureMask_count]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveAllCoreGraph_classification (G : FiveCoreGraph) :
    (∃ m∈fiveThetaMaskSet,fiveMaskEdges m=G.val.val.edgeFinset) ∨
      (∃ m∈fiveFigureMaskSet,fiveMaskEdges m=G.val.val.edgeFinset) := by
  obtain ⟨m,he⟩ := fiveActualGraph_has_mask G.val
  have h : fiveMaskCore m := by
    constructor
    · rw [←fiveMaskEdges_card,he,edgeFinset_card,←Nat.card_eq_fintype_card,G.val.prop]
    · intro a
      rw [he,fiveDegree_actual]
      exact G.prop a
  obtain ⟨r,hr,hm⟩ := List.mem_map.mp ((fiveMaskCore_iff_table m).mp h)
  by_cases hkind : r.kind=2
  · right
    refine ⟨m,?_,he⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa using hkind⟩,hm⟩)
  · left
    refine ⟨m,?_,he⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa using hkind⟩,hm⟩)

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveTheta_actual_shapes (G : FiveThetaCoreGraph) :
    Nonempty (fromEdgeSet (↑fiveThetaAllLongEdges:Set (Sym2 (Fin 5))) ≃g G.val.val) ∨
      Nonempty (fromEdgeSet (↑fiveThetaDirectEdges:Set (Sym2 (Fin 5))) ≃g G.val.val) := by
  obtain ⟨m,hm,he⟩ := G.prop
  obtain ⟨r,hr,hm'⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have h := fiveCoreRows_valid r (List.mem_filter.mp hr).1
  have hshape := fiveRelabelEdges_iso r.labels h.2.1 h.2.2.1 (fiveCoreTemplate r.kind)
  have hh := h.2.2.2.1
  rw [←hh,hm',he,coe_edgeFinset,fromEdgeSet_edgeSet] at hshape
  have hk : r.kind≠2 := by simpa using (List.mem_filter.mp hr).2
  have hcases : r.kind=0 ∨ r.kind=1 := by omega
  rcases hcases with h₀|h₁
  · exact Or.inl (by simpa [fiveCoreTemplate,h₀] using hshape)
  · exact Or.inr (by simpa [fiveCoreTemplate,h₁] using hshape)

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveFigure_actual_shape (G : FiveFigureEightCoreGraph) :
    Nonempty (kernelExpandedGraph figureEightHub figureEightSegments ≃g G.val.val) := by
  obtain ⟨m,hm,he⟩ := G.prop
  obtain ⟨r,hr,hm'⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have h := fiveCoreRows_valid r (List.mem_filter.mp hr).1
  have hshape := fiveRelabelEdges_iso r.labels h.2.1 h.2.2.1 (fiveCoreTemplate r.kind)
  rw [←h.2.2.2.1,hm',he,coe_edgeFinset,fromEdgeSet_edgeSet] at hshape
  have hkind : r.kind=2 := by simpa using (List.mem_filter.mp hr).2
  have hmodel : fiveCoreTemplate r.kind=fiveFigureEightEdges := by simp [fiveCoreTemplate,hkind]
  rw [hmodel] at hshape
  have ht : fromEdgeSet (↑fiveFigureEightEdges:Set (Sym2 (Fin 5)))=
      kernelExpandedGraph figureEightHub figureEightSegments := by
    rw [kernelExpandedGraph,figureEight_actual_edges]
    rfl
  rwa [ht] at hshape

/-- Explicit actual path templates for the two theta five-point modes. Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveThetaHub (a : Fin 2) : Fin 5 := a.castLE (by norm_num)
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveThetaLongSegments : List (KernelPathSegment 2 5) :=
  [⟨0,1,[2]⟩,⟨0,1,[3]⟩,⟨0,1,[4]⟩]
/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def fiveThetaDirectSegments : List (KernelPathSegment 2 5) :=
  [⟨0,1,[]⟩,⟨0,1,[2]⟩,⟨0,1,[3,4]⟩]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaLong_template :
    kernelExpandedGraph fiveThetaHub fiveThetaLongSegments=
      fromEdgeSet (↑fiveThetaAllLongEdges : Set (Sym2 (Fin 5))) := by
  rw [kernelExpandedGraph]
  have he : (kernelExpandedEdges fiveThetaHub fiveThetaLongSegments).toFinset=
      fiveThetaAllLongEdges := by decide
  rw [he]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaDirect_template :
    kernelExpandedGraph fiveThetaHub fiveThetaDirectSegments=
      fromEdgeSet (↑fiveThetaDirectEdges : Set (Sym2 (Fin 5))) := by
  rw [kernelExpandedGraph]
  have he : (kernelExpandedEdges fiveThetaHub fiveThetaDirectSegments).toFinset=
      fiveThetaDirectEdges := by decide
  rw [he]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaLong_edges_list :
    kernelExpandedEdges fiveThetaHub fiveThetaLongSegments=
      [s(0,2),s(2,1),s(0,3),s(3,1),s(0,4),s(4,1)] := rfl

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaDirect_edges_list :
    kernelExpandedEdges fiveThetaHub fiveThetaDirectSegments=
      [s(0,1),s(0,2),s(2,1),s(0,3),s(3,4),s(4,1)] := rfl

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaLong_neighbors (a : Fin 5) :
    (kernelExpandedGraph fiveThetaHub fiveThetaLongSegments).neighborFinset a=
      (if a=0 ∨ a=1 then {2,3,4} else {0,1}) := by
  ext b
  rw [mem_neighborFinset,kernelExpandedGraph]
  fin_cases a <;> fin_cases b <;>
    simp [fiveThetaLong_edges_list,fromEdgeSet_adj]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaDirect_neighbors (a : Fin 5) :
    (kernelExpandedGraph fiveThetaHub fiveThetaDirectSegments).neighborFinset a=
      (if a=0 then {1,2,3} else if a=1 then {0,2,4} else if a=2 then {0,1}
        else if a=3 then {0,4} else {1,3}) := by
  ext b
  rw [mem_neighborFinset,kernelExpandedGraph]
  fin_cases a <;> fin_cases b <;>
    simp [fiveThetaDirect_edges_list,fromEdgeSet_adj]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaLong_realization :
    KernelSubdivisionCertificate thetaKernel fiveThetaHub fiveThetaLongSegments := by
  constructor
  · intro a b h
    exact Fin.ext (congrArg (fun x:Fin 5=>x.val) h)
  · decide
  · intro a
    fin_cases a <;> decide
  · intro x
    fin_cases x
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inl ⟨1,rfl⟩
    all_goals exact Or.inr (by decide)
  · intro p hp he
    simp [fiveThetaLongSegments] at hp
    rcases hp with h|h|h <;> subst p <;> contradiction
  · rw [fiveThetaLong_edges_list]; decide
  · rw [fiveThetaLong_edges_list]; decide
  · intro e
    induction e using Sym2.inductionOn with
    | _ a b => fin_cases a <;> fin_cases b <;> decide
  · apply (connected_iff_exists_forall_reachable _).2
    refine ⟨0,fun x=>?_⟩
    have h02 : (kernelExpandedGraph fiveThetaHub fiveThetaLongSegments).Adj 0 2 := by
      simp [kernelExpandedGraph,fiveThetaLong_edges_list,fromEdgeSet_adj]
    fin_cases x
    · exact Reachable.refl _
    · exact h02.reachable.trans (Adj.reachable (by
        simp [kernelExpandedGraph,fiveThetaLong_edges_list,fromEdgeSet_adj]))
    all_goals apply Adj.reachable; simp [kernelExpandedGraph,fiveThetaLong_edges_list,fromEdgeSet_adj]
  · rw [Nat.card_eq_fintype_card,←edgeFinset_card,
      kernelExpandedGraph_edgeFinset _ _ (by rw [fiveThetaLong_edges_list]; decide),fiveThetaLong_edges_list]
    decide
  · intro a
    fin_cases a
    · change (kernelExpandedGraph fiveThetaHub fiveThetaLongSegments).degree 0=kernelVertexDegree thetaKernel 0
      rw [SimpleGraph.degree,fiveThetaLong_neighbors,kernelTwo_degree_zero]
      decide
    · change (kernelExpandedGraph fiveThetaHub fiveThetaLongSegments).degree 1=kernelVertexDegree thetaKernel 1
      rw [SimpleGraph.degree,fiveThetaLong_neighbors,kernelTwo_degree_one]
      decide
  · intro x hx
    fin_cases x
    · simp [fiveThetaLongSegments] at hx
    · simp [fiveThetaLongSegments] at hx
    all_goals rw [SimpleGraph.degree,fiveThetaLong_neighbors]; decide

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveThetaDirect_realization :
    KernelSubdivisionCertificate thetaKernel fiveThetaHub fiveThetaDirectSegments := by
  constructor
  · intro a b h
    exact Fin.ext (congrArg (fun x:Fin 5=>x.val) h)
  · decide
  · intro a
    fin_cases a <;> decide
  · intro x
    fin_cases x
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inl ⟨1,rfl⟩
    all_goals exact Or.inr (by decide)
  · intro p hp he
    simp [fiveThetaDirectSegments] at hp
    rcases hp with h|h|h <;> subst p <;> contradiction
  · rw [fiveThetaDirect_edges_list]; decide
  · rw [fiveThetaDirect_edges_list]; decide
  · intro e
    induction e using Sym2.inductionOn with
    | _ a b => fin_cases a <;> fin_cases b <;> decide
  · apply (connected_iff_exists_forall_reachable _).2
    refine ⟨0,fun x=>?_⟩
    have h01 : (kernelExpandedGraph fiveThetaHub fiveThetaDirectSegments).Adj 0 1 := by
      simp [kernelExpandedGraph,fiveThetaDirect_edges_list,fromEdgeSet_adj]
    fin_cases x
    · exact Reachable.refl _
    · exact h01.reachable
    · apply Adj.reachable; simp [kernelExpandedGraph,fiveThetaDirect_edges_list,fromEdgeSet_adj]
    · apply Adj.reachable; simp [kernelExpandedGraph,fiveThetaDirect_edges_list,fromEdgeSet_adj]
    · exact h01.reachable.trans (Adj.reachable (by
        simp [kernelExpandedGraph,fiveThetaDirect_edges_list,fromEdgeSet_adj]))
  · rw [Nat.card_eq_fintype_card,←edgeFinset_card,
      kernelExpandedGraph_edgeFinset _ _ (by rw [fiveThetaDirect_edges_list]; decide),fiveThetaDirect_edges_list]
    decide
  · intro a
    fin_cases a
    · change (kernelExpandedGraph fiveThetaHub fiveThetaDirectSegments).degree 0=kernelVertexDegree thetaKernel 0
      rw [SimpleGraph.degree,fiveThetaDirect_neighbors,kernelTwo_degree_zero]
      decide
    · change (kernelExpandedGraph fiveThetaHub fiveThetaDirectSegments).degree 1=kernelVertexDegree thetaKernel 1
      rw [SimpleGraph.degree,fiveThetaDirect_neighbors,kernelTwo_degree_one]
      decide
  · intro x hx
    fin_cases x
    · simp [fiveThetaDirectSegments] at hx
    · simp [fiveThetaDirectSegments] at hx
    all_goals rw [SimpleGraph.degree,fiveThetaDirect_neighbors]; decide

/-- A five-point dumbbell subdivision is impossible by the actual
disjoint interior-label lower bound, so has zero true certificates. Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveDumbbell_impossible (hub : Fin 2→Fin 5) (ps : List (KernelPathSegment 2 5)) :
    ¬KernelSubdivisionCertificate dumbbellKernel hub ps := by
  intro h
  have := dumbbell_minimal_vertices h
  omega

/-- The original compositional expressions (18.1) as actual formal power
series in the marked core variable. Only these finite coefficients are
asserted here; their general graph interpretation is not assumed. Math Workspace anchor: h-6168cb20d891ab52 -/
def thetaCoreOuter : PowerSeries ℚ :=
  C (1/12) * (X:PowerSeries ℚ)^5 * geometricOuter^3+
    C (1/4) * (X:PowerSeries ℚ)^4 * geometricOuter^2

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def figureEightCoreOuter : PowerSeries ℚ :=
  C (1/8) * (X:PowerSeries ℚ)^5 * geometricOuter^2

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
def dumbbellCoreOuter : PowerSeries ℚ :=
  C (1/8) * (X:PowerSeries ℚ)^6 * geometricOuter^3

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem geometricOuter_constant_one : geometricOuter.constantCoeff=1 := by
  simp [geometricOuter]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem geometricOuter_coeff_one : coeff 1 geometricOuter=1 := by
  simp [geometricOuter]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem thetaCoreOuter_five_coeff : coeff 5 thetaCoreOuter=7/12 := by
  unfold thetaCoreOuter
  rw [map_add,mul_assoc,mul_assoc,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul']
  norm_num [coeff_zero_eq_constantCoeff,geometricOuter_constant_one,
    pow_two,coeff_one_mul,geometricOuter_coeff_one]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem figureEightCoreOuter_five_coeff : coeff 5 figureEightCoreOuter=1/8 := by
  unfold figureEightCoreOuter
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  norm_num [coeff_zero_eq_constantCoeff,geometricOuter_constant_one]

/-- Math Workspace anchor: h-6168cb20d891ab52 -/
theorem dumbbellCoreOuter_five_coeff : coeff 5 dumbbellCoreOuter=0 := by
  unfold dumbbellCoreOuter
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  norm_num

/-- Finite coefficient predictions and independently counted actual graph
classes agree on seventy, fifteen, zero. Math Workspace anchor: h-6168cb20d891ab52 -/
theorem fiveCore_count_coefficient_check :
    (Nat.card FiveThetaCoreGraph:ℚ)=(5:ℕ).factorial*coeff 5 thetaCoreOuter ∧
    (Nat.card FiveFigureEightCoreGraph:ℚ)=(5:ℕ).factorial*coeff 5 figureEightCoreOuter ∧
    (5:ℕ).factorial*coeff 5 dumbbellCoreOuter=0 := by
  rw [fiveThetaCoreGraph_count,fiveFigureCoreGraph_count,thetaCoreOuter_five_coeff,
    figureEightCoreOuter_five_coeff,dumbbellCoreOuter_five_coeff]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
