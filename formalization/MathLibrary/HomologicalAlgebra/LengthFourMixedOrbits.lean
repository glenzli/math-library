import MathLibrary.HomologicalAlgebra.CharacteristicTwoOrbitPeriodic
import MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher
import MathLibrary.HomologicalAlgebra.HochschildMarkedLetterExample
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Length-four cyclic homology over a field of characteristic two
Actual normalized word-bar chains, rather than assuming a comparison with a
small periodic model. All matrix ranks below have kernel-checked certificates. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open scoped BigOperators
namespace MathLibrary.HomologicalAlgebra.LengthFourMixedOrbits
open MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher (ChainIndex NEWord faces)
open MathLibrary.HomologicalAlgebra.CyclicOrbitHomology
open Module

abbrev x : Bool := false
abbrev y : Bool := true
def reprWord : Fin 6 → List Bool :=
  ![[x,x,x,x],[x,x,x,y],[x,x,y,y],[x,y,x,y],[x,y,y,y],[y,y,y,y]]
def period : Fin 6 → ℕ := ![1,4,4,2,4,1]
theorem period_pos (r : Fin 6) : 0<period r := by fin_cases r <;> decide
theorem repr_length (r : Fin 6) : (reprWord r).length=4 := by fin_cases r <;> decide
abbrev RotIndex := Sigma (fun r : Fin 6 => Fin (period r))
def rotWord (a : RotIndex) : List Bool := (reprWord a.1).rotate a.2.val
theorem rot_length (a : RotIndex) : (rotWord a).length=4 := by rw [rotWord,List.length_rotate,repr_length]

/-- The six rotation representatives and their stated sizes are genuine least periods. -/
theorem repr_period (r : Fin 6) : leastPeriod (reprWord r) (by rw [repr_length]; decide) = period r := by
  have hp : 0<leastPeriod (reprWord r) (by rw [repr_length]; decide) := leastPeriod_pos _ _
  have hl : leastPeriod (reprWord r) (by rw [repr_length]; decide)≤4 :=
    le_trans (leastPeriod_le_length (reprWord r) (by rw [repr_length]; decide)) (le_of_eq (repr_length r))
  have hr := leastPeriod_rotate (reprWord r) (by rw [repr_length]; decide)
  have hmin := leastPeriod_min (reprWord r) (by rw [repr_length]; decide)
  generalize h : leastPeriod (reprWord r) (by rw [repr_length]; decide)=n at hp hl hr hmin ⊢
  have hP : n≤period r := hmin (period r) (period_pos r) (by fin_cases r <;> decide)
  fin_cases r <;> interval_cases n <;> first | rfl | contradiction | (exfalso; revert hr; decide)

theorem rot_inj : Function.Injective rotWord := by decide

theorem rot_surj (w : List Bool) (hw : w.length=4) : ∃ a : RotIndex, rotWord a=w := by
  rcases w with _|⟨a,w⟩
  · simp at hw
  rcases w with _|⟨b,w⟩
  · simp at hw
  rcases w with _|⟨c,w⟩
  · simp at hw
  rcases w with _|⟨d,w⟩
  · simp at hw
  cases w with
  | nil => cases a <;> cases b <;> cases c <;> cases d <;> decide
  | cons e w => simp at hw

/-- An explicit bijection from the six actual rotation blocks to the sixteen
binary words of length four, not a mere orbit count. -/
noncomputable def allWordEquiv : RotIndex ≃ {w : List Bool // w.length=4} :=
  Equiv.ofBijective (fun a => ⟨rotWord a,rot_length a⟩)
    ⟨fun a b h => rot_inj (congrArg Subtype.val h),fun w => by
      obtain ⟨a,ha⟩ := rot_surj w.val w.property
      exact ⟨a,Subtype.ext ha⟩⟩

/-- A shape is the list of block lengths (the initial unbarred block may
be zero, all other blocks are positive). The first eight are even degree. -/
def shape : Fin 16 → List ℕ :=
  ![[4],[0,1,3],[0,2,2],[1,1,2],[0,3,1],[1,2,1],[2,1,1],[0,1,1,1,1],
    [0,4],[1,3],[2,2],[3,1],[0,1,1,2],[0,1,2,1],[0,2,1,1],[1,1,1,1]]
def barDegree (s : Fin 16) : ℕ := (shape s).tail.length
theorem shape_inj : Function.Injective shape := by decide
theorem shape_nonempty (s : Fin 16) : shape s≠[] := by fin_cases s <;> decide
theorem shape_sum (s : Fin 16) : (shape s).sum=4 := by fin_cases s <;> decide
theorem shape_parity (s : Fin 16) : barDegree s % 2 = if s.val<8 then 0 else 1 := by
  fin_cases s <;> decide
theorem shape_zero_iff (s : Fin 16) : barDegree s=0 ↔ s=0 := by fin_cases s <;> decide
theorem shape_negative_in (s : Fin 16) (hs : s.val<8) :
    2≤barDegree s ↔ s≠0 := by decide +revert
theorem shape_le_four (s : Fin 16) : barDegree s≤4 := by fin_cases s <;> decide

/-- Exhaustion of every legal positive-length normalized block shape. -/
theorem shape_surj (n : ℕ) (t : List ℕ) (hs : n+t.sum=4)
    (ht : ∀ a∈t,0<a) : ∃ s : Fin 16, shape s=n::t := by
  have hlen : t.length≤t.sum := List.length_le_sum_of_one_le _ (fun a ha => by have := ht a ha; omega)
  have hn : n≤4 := by omega
  rcases t with _|⟨a,t⟩
  · simp at hs; subst n; exact ⟨0,rfl⟩
  have ha : 0<a := ht a (by simp)
  rcases t with _|⟨b,t⟩
  · simp at hs
    have hA : a≤4 := by omega
    interval_cases n <;> interval_cases a <;> first | omega | decide
  have hb : 0<b := ht b (by simp)
  rcases t with _|⟨c,t⟩
  · simp at hs
    have hA : a≤4 := by omega
    have hB : b≤4 := by omega
    interval_cases n <;> interval_cases a <;> interval_cases b <;> first | omega | decide
  have hc : 0<c := ht c (by simp)
  rcases t with _|⟨d,t⟩
  · simp at hs
    have hA : a≤4 := by omega
    have hB : b≤4 := by omega
    have hC : c≤4 := by omega
    interval_cases n <;> interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide
  have hd : 0<d := ht d (by simp)
  cases t with
  | nil =>
    simp at hs
    have h0 : n=0 := by omega
    have h1 : a=1 := by omega
    have h2 : b=1 := by omega
    have h3 : c=1 := by omega
    have h4 : d=1 := by omega
    subst n; subst a; subst b; subst c; subst d
    exact ⟨7,rfl⟩
  | cons e t =>
    simp at hlen hs
    omega

def splitBy : List ℕ → List Bool → List (List Bool)
  | [],_ => []
  | a::as,w => w.take a :: splitBy as (w.drop a)
def rawOfChain (p : ChainIndex Bool) : List (List Bool) :=
  p.1::p.2.map Subtype.val
def chainOfRaw : List (List Bool) → ChainIndex Bool
  | [] => ([],[])
  | a::as => (a,as.filterMap (fun w => if h:w≠[] then some ⟨w,h⟩ else none))

theorem splitBy_recover (l : List (List Bool)) : splitBy (l.map List.length) l.flatten=l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [splitBy,List.take_left,List.drop_left,ih]

theorem chainOfRaw_rawOfChain (p : ChainIndex Bool) : chainOfRaw (rawOfChain p)=p := by
  rcases p with ⟨u,ws⟩
  change (u,(ws.map Subtype.val).filterMap (fun w => if h:w≠[] then some ⟨w,h⟩ else none))=(u,ws)
  congr 1
  induction ws with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons,List.filterMap_cons,dif_pos a.property,ih]

abbrev Code := RotIndex × Fin 16
def rawDecode (c : Code) := splitBy (shape c.2) (rotWord c.1)
def decode (c : Code) : ChainIndex Bool := chainOfRaw (rawDecode c)
def totalLength (p : ChainIndex Bool) : ℕ := (rawOfChain p).flatten.length
theorem decode_raw_exact (c : Code) : rawOfChain (decode c)=rawDecode c := by decide +revert
theorem rawDecode_shape (c : Code) : (rawDecode c).map List.length=shape c.2 := by decide +revert
theorem rawDecode_word (c : Code) : (rawDecode c).flatten=rotWord c.1 := by decide +revert
theorem decode_degree (c : Code) : (decode c).2.length=barDegree c.2 := by decide +revert
theorem decode_length (c : Code) : totalLength (decode c)=4 := by
  rw [totalLength,decode_raw_exact,rawDecode_word,rot_length]

theorem decode_inj : Function.Injective decode := by
  intro a b h
  have hr := congrArg rawOfChain h
  rw [decode_raw_exact,decode_raw_exact] at hr
  have hw := congrArg List.flatten hr
  rw [rawDecode_word,rawDecode_word] at hw
  have hs := congrArg (List.map List.length) hr
  rw [rawDecode_shape,rawDecode_shape] at hs
  exact Prod.ext (rot_inj hw) (shape_inj hs)

theorem decode_surj (p : ChainIndex Bool) (hp : totalLength p=4) :
    ∃ c : Code,decode c=p := by
  obtain ⟨a,ha⟩ := rot_surj (rawOfChain p).flatten hp
  have hs : p.1.length+(p.2.map (fun w => w.val.length)).sum=4 := by
    simpa [totalLength,rawOfChain,List.length_flatten,List.map_map,Function.comp_def] using hp
  have ht (i : ℕ) (hi : i∈p.2.map (fun w => w.val.length)) : 0 < i := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hi
    exact List.length_pos_iff_ne_nil.mpr w.property
  obtain ⟨s,hs⟩ := shape_surj p.1.length (p.2.map (fun w => w.val.length)) hs ht
  refine ⟨(a,s),?_⟩
  change chainOfRaw (splitBy (shape s) (rotWord a))=p
  rw [ha,show shape s=(rawOfChain p).map List.length by simpa [rawOfChain,List.map_map,Function.comp_def] using hs,
    splitBy_recover,chainOfRaw_rawOfChain]

/-- Actual length-four normalized Hochschild basis indices, exhaustively and
uniquely represented by orbit word and block shape. -/
noncomputable def actualBarBasisEquiv : Code ≃ {p : ChainIndex Bool // totalLength p=4} :=
  Equiv.ofBijective (fun c => ⟨decode c,decode_length c⟩)
    ⟨fun a b he => decode_inj (congrArg Subtype.val he),fun p => by
      obtain ⟨c,hc⟩ := decode_surj p.val p.property
      exact ⟨c,Subtype.ext hc⟩⟩


/-- Internal merge and cyclic last-to-first merge of actual block lengths.
A move carries the starting-position shift and output shape. -/
def shapeNumber (ls : List ℕ) : Fin 16 :=
  ((List.finRange 16).find? (fun i => shape i==ls)).getD 0
def mergeLength (ls : List ℕ) (i : ℕ) : List ℕ :=
  ls.take i ++ [ls[i]!+ls[i+1]!] ++ ls.drop (i+2)
def cyclicMergeLength (ls : List ℕ) : List ℕ := (ls.getLast!+ls.head!)::ls.tail.dropLast
def bMoves (s : Fin 16) : List (ℕ × Fin 16) :=
  let ls := shape s
  let n := barDegree s
  if n=0 then [] else
    (List.range n).map (fun i => (0,shapeNumber (mergeLength ls i))) ++
      [(4-ls.getLast!,shapeNumber (cyclicMergeLength ls))]
/-- Normalized Connes B: insert the unit as new outer block, and rotate all
old blocks. A formerly empty outer block becomes an internal unit and
annihilates the term. Signs are all one in the chosen characteristic. -/
def BMoves (s : Fin 16) : List (ℕ × Fin 16) :=
  let ls := shape s
  if ls.head! ≠ 0 then
    (List.range ls.length).map (fun i => ((ls.take i).sum,shapeNumber (0::ls.rotate i)))
  else []

def actualConnesFaces (p : ChainIndex Bool) : List (ChainIndex Bool) :=
  if h:p.1≠[] then
    let w := (⟨p.1,h⟩ : NEWord Bool)::p.2
    (List.range w.length).map (fun i => ([],w.rotate i))
  else []

def rotateCode (a : RotIndex) (i : ℕ) : RotIndex :=
  ⟨a.1,⟨(a.2.val+i)%period a.1,Nat.mod_lt _ (period_pos a.1)⟩⟩
def codeMove (c : Code) (m : ℕ × Fin 16) : Code := (rotateCode c.1 m.1,m.2)

theorem boundary_moves_actual (c : Code) :
    (bMoves c.2).map (fun m => decode (codeMove c m))=faces Bool (decode c).1 (decode c).2 := by
  decide +revert
theorem Connes_moves_actual (c : Code) :
    (BMoves c.2).map (fun m => decode (codeMove c m))=actualConnesFaces (decode c) := by
  decide +revert
theorem boundary_degree (s : Fin 16) (m : ℕ × Fin 16) (hm : m∈bMoves s) :
    barDegree m.2+1=barDegree s := by
  have h : ∀ s : Fin 16, (bMoves s).all (fun m => barDegree m.2+1==barDegree s)=true := by decide
  have h' := List.all_eq_true.mp (h s) m hm
  simpa using h'
theorem Connes_degree (s : Fin 16) (m : ℕ × Fin 16) (hm : m∈BMoves s) :
    barDegree m.2=barDegree s+1 := by
  have h : ∀ s : Fin 16, (BMoves s).all (fun m => barDegree m.2==barDegree s+1)=true := by decide
  have h' := List.all_eq_true.mp (h s) m hm
  simpa using h'

/-- Coordinates of one parity of the full normalized mixed bar, on an
actual orbit of length L. Fin L × Fin 8 enumerates all words and all cuts. -/
def parShape (p : Bool) (j : Fin 8) : Fin 16 :=
  ⟨j.val+(if p then 8 else 0),by cases p <;> simp <;> omega⟩
def smallShape (s : Fin 16) : Fin 8 := ⟨s.val%8,Nat.mod_lt _ (by decide)⟩
theorem parShape_degree (p : Bool) (i : Fin 8) :
    barDegree (parShape p i)%2=if p then 1 else 0 := by decide +revert
theorem small_parShape (p : Bool) (i : Fin 8) : smallShape (parShape p i)=i := by decide +revert
theorem parShape_roundtrip (s : Fin 16) :
    parShape (decide (8≤s.val)) (smallShape s)=s := by decide +revert

def colShape (L : ℕ) (p : Bool) (i : Fin (L*8)) := parShape p i.modNat
def colRot (L : ℕ) (i : Fin (L*8)) : Fin L := i.divNat

def totalMoves (s : Fin 16) := bMoves s ++ BMoves s
inductive Kind : Type
  | evenOdd | oddEven | negIncoming | ordinaryBottom | bEvenOdd | bOddEven | BEvenOdd | BOddEven
  deriving DecidableEq, Fintype
def inParity : Kind → Bool
  | .evenOdd | .negIncoming | .bEvenOdd | .BEvenOdd => false
  | .oddEven | .ordinaryBottom | .bOddEven | .BOddEven => true
def kindMoves (kind : Kind) (s : Fin 16) : List (ℕ × Fin 16) :=
  match kind with
  | .evenOdd | .oddEven => totalMoves s
  | .negIncoming => if barDegree s=0 then [] else totalMoves s
  | .ordinaryBottom => if barDegree s=1 then bMoves s else []
  | .bEvenOdd | .bOddEven => bMoves s
  | .BEvenOdd | .BOddEven => BMoves s

/-- Count the actual faces (with multiplicities) yielding each row word
and shape in the finite homogeneous mixed totalization. -/
def entry (L : ℕ) (kind : Kind) (i j : Fin (L*8)) : ZMod 2 :=
  ((kindMoves kind (colShape L (inParity kind) j)).countP (fun m =>
    ((colRot L j).val+m.1)%L== (colRot L i).val &&
      m.2==colShape L (!(inParity kind)) i) : ℕ)
def fullMatrix (L : ℕ) (kind : Kind) : Matrix (Fin (L*8)) (Fin (L*8)) (ZMod 2) := entry L kind


/-- Binary matrix encoded by row masks. The certificates are only small
matrices over ZMod 2; all identities are replayed by the Lean kernel. -/
def bitMatrix (m n : ℕ) (rows : Fin m → ℕ) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => if (rows i).testBit j.val then 1 else 0

noncomputable section
universe u
variable (k : Type u) [Field k] [CharP k 2]
def scalarHom : ZMod 2 →+* k := ZMod.castHom (dvd_refl 2) k
def kMatrix (L : ℕ) (kind : Kind) : Matrix (Fin (L*8)) (Fin (L*8)) k :=
  (fullMatrix L kind).map (scalarHom k)

/-- Exact rank over every characteristic-two field from upper and lower
factorizations verified over the prime field. -/
theorem rank_certificate {n r : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (U : Matrix (Fin n) (Fin r) (ZMod 2)) (V : Matrix (Fin r) (Fin n) (ZMod 2))
    (L : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin n) (Fin r) (ZMod 2))
    (hUV : U*V=A) (hLU : L*U=1) (hVR : V*R=1) :
    Matrix.rank (A.map (scalarHom k))=r := by
  have hUVk : U.map (scalarHom k)*V.map (scalarHom k)=A.map (scalarHom k) := by
    rw [← Matrix.map_mul,hUV]
  have hLUk : L.map (scalarHom k)*U.map (scalarHom k)=1 := by
    rw [← Matrix.map_mul,hLU,Matrix.map_one _ (map_zero _) (map_one _)]
  have hVRk : V.map (scalarHom k)*R.map (scalarHom k)=1 := by
    rw [← Matrix.map_mul,hVR,Matrix.map_one _ (map_zero _) (map_one _)]
  have hlow : (L.map (scalarHom k)*A.map (scalarHom k))*R.map (scalarHom k)=1 := by
    rw [← hUVk,← Matrix.mul_assoc,Matrix.mul_assoc (L.map (scalarHom k)*U.map (scalarHom k)),hLUk,hVRk,mul_one]
  apply Nat.le_antisymm
  · rw [← hUVk]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (U.map (scalarHom k)))
  · have he := (Matrix.rank_mul_le_left (L.map (scalarHom k)*A.map (scalarHom k)) (R.map (scalarHom k))).trans
        (Matrix.rank_mul_le_right (L.map (scalarHom k)) (A.map (scalarHom k)))
    rw [hlow,Matrix.rank_one,Fintype.card_fin] at he
    exact he


theorem rank_1_evenOdd : (kMatrix k 1 .evenOdd).rank=4 := by
  let A : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![23,58,104,58,232,232,232,0]
  let U : Matrix (Fin 8) (Fin 4) (ZMod 2) := bitMatrix 8 4 ![3,6,4,6,12,12,12,0]
  let V : Matrix (Fin 4) (Fin 8) (ZMod 2) := bitMatrix 4 8 ![69,82,104,128]
  let Lf : Matrix (Fin 4) (Fin 8) (ZMod 2) := bitMatrix 4 8 ![7,6,4,20]
  let Rf : Matrix (Fin 8) (Fin 4) (ZMod 2) := bitMatrix 8 4 ![1,2,0,4,0,0,0,8]
  have hA : fullMatrix 1 .evenOdd=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_1_oddEven : (kMatrix k 1 .oddEven).rank=3 := by
  let A : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![0,58,80,176,106,224,80,0]
  let U : Matrix (Fin 8) (Fin 3) (ZMod 2) := bitMatrix 8 3 ![0,7,2,6,5,4,2,0]
  let V : Matrix (Fin 3) (Fin 8) (ZMod 2) := bitMatrix 3 8 ![138,80,224]
  let Lf : Matrix (Fin 3) (Fin 8) (ZMod 2) := bitMatrix 3 8 ![10,4,12]
  let Rf : Matrix (Fin 8) (Fin 3) (ZMod 2) := bitMatrix 8 3 ![0,1,0,0,2,4,0,0]
  have hA : fullMatrix 1 .oddEven=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_1_negIncoming : (kMatrix k 1 .negIncoming).rank=4 := by
  let A : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![22,58,104,58,232,232,232,0]
  let U : Matrix (Fin 8) (Fin 4) (ZMod 2) := bitMatrix 8 4 ![3,5,4,5,12,12,12,0]
  let V : Matrix (Fin 4) (Fin 8) (ZMod 2) := bitMatrix 4 8 ![82,68,104,128]
  let Lf : Matrix (Fin 4) (Fin 8) (ZMod 2) := bitMatrix 4 8 ![6,7,4,20]
  let Rf : Matrix (Fin 8) (Fin 4) (ZMod 2) := bitMatrix 8 4 ![0,1,2,4,0,0,0,8]
  have hA : fullMatrix 1 .negIncoming=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_1_ordinaryBottom : (kMatrix k 1 .ordinaryBottom).rank=0 := by
  let A : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![0,0,0,0,0,0,0,0]
  let U : Matrix (Fin 8) (Fin 0) (ZMod 2) := bitMatrix 8 0 ![0,0,0,0,0,0,0,0]
  let V : Matrix (Fin 0) (Fin 8) (ZMod 2) := bitMatrix 0 8 ![]
  let Lf : Matrix (Fin 0) (Fin 8) (ZMod 2) := bitMatrix 0 8 ![]
  let Rf : Matrix (Fin 8) (Fin 0) (ZMod 2) := bitMatrix 8 0 ![0,0,0,0,0,0,0,0]
  have hA : fullMatrix 1 .ordinaryBottom=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_2_evenOdd : (kMatrix k 2 .evenOdd).rank=8 := by
  let A : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![23,4138,8264,17016,8392,18592,8392,32896,5888,10768,18464,30786,51232,41032,51232,32896]
  let U : Matrix (Fin 16) (Fin 8) (ZMod 2) := bitMatrix 16 8 ![11,22,4,28,36,48,36,160,64,8,16,2,144,132,144,160]
  let V : Matrix (Fin 8) (Fin 16) (ZMod 2) := bitMatrix 8 16 ![21061,30786,8264,10768,18464,128,5888,32768]
  let Lf : Matrix (Fin 8) (Fin 16) (ZMod 2) := bitMatrix 8 16 ![11,50,4,56,52,20,256,148]
  let Rf : Matrix (Fin 16) (Fin 8) (ZMod 2) := bitMatrix 16 8 ![1,2,0,4,8,16,0,32,64,0,0,0,0,0,0,128]
  have hA : fullMatrix 2 .evenOdd=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_2_oddEven : (kMatrix k 2 .oddEven).rank=7 := by
  let A : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![2570,2098,80,8336,616,16544,32976,0,2570,12808,20480,36896,26626,41024,53376,0]
  let U : Matrix (Fin 16) (Fin 7) (ZMod 2) := bitMatrix 16 7 ![3,13,20,36,26,40,52,0,3,66,64,72,1,16,96,0]
  let V : Matrix (Fin 7) (Fin 16) (ZMod 2) := bitMatrix 7 16 ![26626,25096,40976,49184,41024,32896,20480]
  let Lf : Matrix (Fin 7) (Fin 16) (ZMod 2) := bitMatrix 7 16 ![42,43,76,100,72,68,555]
  let Rf : Matrix (Fin 16) (Fin 7) (ZMod 2) := bitMatrix 16 7 ![0,1,0,2,4,8,16,32,0,0,0,0,64,0,0,0]
  have hA : fullMatrix 2 .oddEven=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_2_negIncoming : (kMatrix k 2 .negIncoming).rank=8 := by
  let A : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![22,4138,8264,17016,8392,18592,8392,32896,5632,10768,18464,30786,51232,41032,51232,32896]
  let U : Matrix (Fin 16) (Fin 8) (ZMod 2) := bitMatrix 16 8 ![11,21,4,92,36,48,36,160,64,72,16,1,144,132,144,160]
  let V : Matrix (Fin 8) (Fin 16) (ZMod 2) := bitMatrix 8 16 ![30786,17476,8264,15376,18464,128,5632,32768]
  let Lf : Matrix (Fin 8) (Fin 16) (ZMod 2) := bitMatrix 8 16 ![50,267,4,312,52,20,256,148]
  let Rf : Matrix (Fin 16) (Fin 8) (ZMod 2) := bitMatrix 16 8 ![0,1,2,4,8,16,0,32,0,64,0,0,0,0,0,128]
  have hA : fullMatrix 2 .negIncoming=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_2_ordinaryBottom : (kMatrix k 2 .ordinaryBottom).rank=1 := by
  let A : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![2570,0,0,0,0,0,0,0,2570,0,0,0,0,0,0,0]
  let U : Matrix (Fin 16) (Fin 1) (ZMod 2) := bitMatrix 16 1 ![1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
  let V : Matrix (Fin 1) (Fin 16) (ZMod 2) := bitMatrix 1 16 ![2570]
  let Lf : Matrix (Fin 1) (Fin 16) (ZMod 2) := bitMatrix 1 16 ![1]
  let Rf : Matrix (Fin 16) (Fin 1) (ZMod 2) := bitMatrix 16 1 ![0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  have hA : fullMatrix 2 .ordinaryBottom=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_4_evenOdd : (kMatrix k 4 .evenOdd).rank=17 := by
  let A : Matrix (Fin 32) (Fin 32) (ZMod 2) := bitMatrix 32 32 ![23,4138,270412,34095216,4202632,134234272,537395392,32896,5888,1059328,69225472,138440706,1075873792,4235272,134266912,8421376,1507328,271187968,541851652,1081082376,545783872,1084229632,12591112,2155872256,385875968,704643088,1275069472,1879181376,2281717792,2684878912,3223324672,2147483776]
  let U : Matrix (Fin 32) (Fin 17) (ZMod 2) := bitMatrix 32 17 ![23,42,76,112,136,160,192,4224,1792,2560,3072,2,6144,4104,4128,36864,24576,16384,4,520,32832,34816,32776,32768,65536,16,1056,18496,32,64,2048,128]
  let V : Matrix (Fin 17) (Fin 32) (ZMod 2) := bitMatrix 17 32 ![34369537,138440706,541851652,2151686152,704643088,2281717792,2684878912,2147483776,70283520,3224379904,3288351744,3223324672,2147516416,272433152,271187968,2155872256,385875968]
  let Lf : Matrix (Fin 17) (Fin 32) (ZMod 2) := bitMatrix 17 32 ![15,50,84,8421520,104,8421536,8421568,8421504,1792,8425984,8426496,8425472,8421376,196608,131072,8388608,16777216]
  let Rf : Matrix (Fin 32) (Fin 17) (ZMod 2) := bitMatrix 32 17 ![1,2,4,8,16,32,64,128,256,512,1024,2048,0,0,0,4096,8192,16384,0,0,0,0,0,32768,65536,0,0,0,0,0,0,0]
  have hA : fullMatrix 4 .evenOdd=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_4_oddEven : (kMatrix k 4 .oddEven).rank=15 := by
  let A : Matrix (Fin 32) (Fin 32) (ZMod 2) := bitMatrix 32 32 ![33818638,2098,262228,8336,33554536,16544,1081536,2155905152,67636738,537088,67130368,2134016,26626,4235264,276873216,2155905152,135135748,137494528,5505028,546308096,6816256,1084227584,2160066576,2155905152,235013128,838860808,1409287168,2415919136,1744961536,2684354624,3221229696,2155905152]
  let U : Matrix (Fin 32) (Fin 15) (ZMod 2) := bitMatrix 32 15 ![7,25,42,1096,52,2128,8288,64,385,1664,2816,16896,3073,1024,2048,64,4226,28672,8194,8192,16512,16384,8,64,4356,4,256,16,4096,32,576,64]
  let V : Matrix (Fin 15) (Fin 32) (ZMod 2) := bitMatrix 15 32 ![281020418,549715972,838860808,2160066576,2415919136,2684354624,2155905152,1086849536,1409287168,1082167296,4235264,276873216,1744961536,546308096,1084227584]
  let Lf : Matrix (Fin 15) (Fin 32) (ZMod 2) := bitMatrix 15 32 ![24618,532556,540775,8328,16544,524480,128,2107904,2116394,2099200,8192,16384,2689612,524288,2097152]
  let Rf : Matrix (Fin 32) (Fin 15) (ZMod 2) := bitMatrix 32 15 ![0,1,2,4,8,16,32,64,0,128,256,0,512,1024,2048,0,0,4096,0,0,8192,16384,0,0,0,0,0,0,0,0,0,0]
  have hA : fullMatrix 4 .oddEven=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_4_negIncoming : (kMatrix k 4 .negIncoming).rank=16 := by
  let A : Matrix (Fin 32) (Fin 32) (ZMod 2) := bitMatrix 32 32 ![22,4138,270412,34095216,4202632,134234272,537395392,32896,5632,1059328,69225472,138440706,1075873792,4235272,134266912,8421376,1441792,271187968,541851652,1081082376,545783872,1084229632,12591112,2155872256,369098752,704643088,1275069472,1879181376,2281717792,2684878912,3223324672,2147483776]
  let U : Matrix (Fin 32) (Fin 16) (ZMod 2) := bitMatrix 32 16 ![11,1045,8230,32824,68,80,96,2112,1408,640,768,1025,2560,2052,2064,18432,12288,4096,8194,132,16416,16896,16388,16384,32768,32776,272,4640,16,32,512,64]
  let V : Matrix (Fin 16) (Fin 32) (ZMod 2) := bitMatrix 16 32 ![208666626,812646404,2151686152,1006632976,2281717792,2684878912,2147483776,3224379904,3288351744,3223324672,70283264,2147516416,271187968,272367616,2155872256,369098752]
  let Lf : Matrix (Fin 16) (Fin 32) (ZMod 2) := bitMatrix 16 32 ![1842,196692,8421520,198503,8421536,8421568,8421504,8425984,8426496,8425472,1792,8421376,131072,196608,8388608,198415]
  let Rf : Matrix (Fin 32) (Fin 16) (ZMod 2) := bitMatrix 32 16 ![0,1,2,4,8,16,32,64,0,128,256,512,1024,0,0,2048,0,4096,8192,0,0,0,0,16384,0,32768,0,0,0,0,0,0]
  have hA : fullMatrix 4 .negIncoming=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem rank_4_ordinaryBottom : (kMatrix k 4 .ordinaryBottom).rank=3 := by
  let A : Matrix (Fin 32) (Fin 32) (ZMod 2) := bitMatrix 32 32 ![33818638,0,0,0,0,0,0,0,67636738,0,0,0,0,0,0,0,135135748,0,0,0,0,0,0,0,235013128,0,0,0,0,0,0,0]
  let U : Matrix (Fin 32) (Fin 3) (ZMod 2) := bitMatrix 32 3 ![7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0]
  let V : Matrix (Fin 3) (Fin 32) (ZMod 2) := bitMatrix 3 32 ![67636738,135135748,235013128]
  let Lf : Matrix (Fin 3) (Fin 32) (ZMod 2) := bitMatrix 3 32 ![256,65536,65793]
  let Rf : Matrix (Fin 32) (Fin 3) (ZMod 2) := bitMatrix 32 3 ![0,1,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  have hA : fullMatrix 4 .ordinaryBottom=A := by decide
  have hUV : U*V=A := by decide
  have hLU : Lf*U=1 := by decide
  have hVR : V*Rf=1 := by decide
  rw [kMatrix,hA]
  exact rank_certificate k A U V Lf Rf hUV hLU hVR

theorem mixed_1_prime :
    fullMatrix 1 .bOddEven * fullMatrix 1 .bEvenOdd=0 ∧
    fullMatrix 1 .bEvenOdd * fullMatrix 1 .bOddEven=0 ∧
    fullMatrix 1 .BOddEven * fullMatrix 1 .BEvenOdd=0 ∧
    fullMatrix 1 .BEvenOdd * fullMatrix 1 .BOddEven=0 ∧
    fullMatrix 1 .bOddEven * fullMatrix 1 .BEvenOdd + fullMatrix 1 .BOddEven * fullMatrix 1 .bEvenOdd=0 ∧
    fullMatrix 1 .bEvenOdd * fullMatrix 1 .BOddEven + fullMatrix 1 .BEvenOdd * fullMatrix 1 .bOddEven=0 ∧
    fullMatrix 1 .oddEven * fullMatrix 1 .evenOdd=0 ∧
    fullMatrix 1 .evenOdd * fullMatrix 1 .oddEven=0 ∧
    fullMatrix 1 .oddEven * fullMatrix 1 .negIncoming=0 := by
  let b0 : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![22,58,104,58,128,128,128,0]
  have hb0 : fullMatrix 1 .bEvenOdd=b0 := by decide
  let b1 : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![0,48,80,176,96,224,80,0]
  have hb1 : fullMatrix 1 .bOddEven=b1 := by decide
  let B0 : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![1,0,0,0,104,104,104,0]
  have hB0 : fullMatrix 1 .BEvenOdd=B0 := by decide
  let B1 : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![0,10,0,0,10,0,0,0]
  have hB1 : fullMatrix 1 .BOddEven=B1 := by decide
  let d0 : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![23,58,104,58,232,232,232,0]
  have hd0 : fullMatrix 1 .evenOdd=d0 := by decide
  let d1 : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![0,58,80,176,106,224,80,0]
  have hd1 : fullMatrix 1 .oddEven=d1 := by decide
  let dn : Matrix (Fin 8) (Fin 8) (ZMod 2) := bitMatrix 8 8 ![22,58,104,58,232,232,232,0]
  have hdn : fullMatrix 1 .negIncoming=dn := by decide
  rw [hb0,hb1,hB0,hB1,hd0,hd1,hdn]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

theorem mixed_2_prime :
    fullMatrix 2 .bOddEven * fullMatrix 2 .bEvenOdd=0 ∧
    fullMatrix 2 .bEvenOdd * fullMatrix 2 .bOddEven=0 ∧
    fullMatrix 2 .BOddEven * fullMatrix 2 .BEvenOdd=0 ∧
    fullMatrix 2 .BEvenOdd * fullMatrix 2 .BOddEven=0 ∧
    fullMatrix 2 .bOddEven * fullMatrix 2 .BEvenOdd + fullMatrix 2 .BOddEven * fullMatrix 2 .bEvenOdd=0 ∧
    fullMatrix 2 .bEvenOdd * fullMatrix 2 .BOddEven + fullMatrix 2 .BEvenOdd * fullMatrix 2 .bOddEven=0 ∧
    fullMatrix 2 .oddEven * fullMatrix 2 .evenOdd=0 ∧
    fullMatrix 2 .evenOdd * fullMatrix 2 .oddEven=0 ∧
    fullMatrix 2 .oddEven * fullMatrix 2 .negIncoming=0 := by
  let b0 : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![22,4138,8264,17016,128,128,128,32896,5632,10768,18464,30786,32768,32768,32768,32896]
  have hb0 : fullMatrix 2 .bEvenOdd=b0 := by decide
  let b1 : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![2570,48,80,8336,96,16544,32976,0,2570,12288,20480,36896,24576,41024,53376,0]
  have hb1 : fullMatrix 2 .bOddEven=b1 := by decide
  let B0 : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![1,0,0,0,8264,18464,8264,0,256,0,0,0,18464,8264,18464,0]
  have hB0 : fullMatrix 2 .BEvenOdd=B0 := by decide
  let B1 : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![0,2050,0,0,520,0,0,0,0,520,0,0,2050,0,0,0]
  have hB1 : fullMatrix 2 .BOddEven=B1 := by decide
  let d0 : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![23,4138,8264,17016,8392,18592,8392,32896,5888,10768,18464,30786,51232,41032,51232,32896]
  have hd0 : fullMatrix 2 .evenOdd=d0 := by decide
  let d1 : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![2570,2098,80,8336,616,16544,32976,0,2570,12808,20480,36896,26626,41024,53376,0]
  have hd1 : fullMatrix 2 .oddEven=d1 := by decide
  let dn : Matrix (Fin 16) (Fin 16) (ZMod 2) := bitMatrix 16 16 ![22,4138,8264,17016,8392,18592,8392,32896,5632,10768,18464,30786,51232,41032,51232,32896]
  have hdn : fullMatrix 2 .negIncoming=dn := by decide
  rw [hb0,hb1,hB0,hB1,hd0,hd1,hdn]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

theorem mask_4_b0 : fullMatrix 4 .bEvenOdd=bitMatrix 32 32 ![22,4138,270412,34095216,128,128,128,32896,5632,1059328,69225472,138440706,32768,32768,32768,8421376,1441792,271187968,541851652,1081082376,8388608,8388608,8388608,2155872256,369098752,704643088,1275069472,1879181376,2147483648,2147483648,2147483648,2147483776] := by decide
theorem mask_4_b1 : fullMatrix 4 .bOddEven=bitMatrix 32 32 ![33818638,48,80,8336,96,16544,1081536,0,67636738,12288,20480,2134016,24576,4235264,276873216,0,135135748,3145728,5242880,546308096,6291456,1084227584,2160066576,0,235013128,805306368,1342177280,2415919136,1610612736,2684354624,3221229696,0] := by decide
theorem mask_4_B0 : fullMatrix 4 .BEvenOdd=bitMatrix 32 32 ![1,0,0,0,4202504,134234144,537395264,0,256,0,0,0,1075841024,4202504,134234144,0,65536,0,0,0,537395264,1075841024,4202504,0,16777216,0,0,0,134234144,537395264,1075841024,0] := by decide
theorem mask_4_B1 : fullMatrix 4 .BOddEven=bitMatrix 32 32 ![0,2050,262148,0,33554440,0,0,2155905152,0,524800,67109888,0,2050,0,0,2155905152,0,134348800,262148,0,524800,0,0,2155905152,0,33554440,67109888,0,134348800,0,0,2155905152] := by decide
theorem mask_4_d0 : fullMatrix 4 .evenOdd=bitMatrix 32 32 ![23,4138,270412,34095216,4202632,134234272,537395392,32896,5888,1059328,69225472,138440706,1075873792,4235272,134266912,8421376,1507328,271187968,541851652,1081082376,545783872,1084229632,12591112,2155872256,385875968,704643088,1275069472,1879181376,2281717792,2684878912,3223324672,2147483776] := by decide
theorem mask_4_d1 : fullMatrix 4 .oddEven=bitMatrix 32 32 ![33818638,2098,262228,8336,33554536,16544,1081536,2155905152,67636738,537088,67130368,2134016,26626,4235264,276873216,2155905152,135135748,137494528,5505028,546308096,6816256,1084227584,2160066576,2155905152,235013128,838860808,1409287168,2415919136,1744961536,2684354624,3221229696,2155905152] := by decide
theorem mask_4_dn : fullMatrix 4 .negIncoming=bitMatrix 32 32 ![22,4138,270412,34095216,4202632,134234272,537395392,32896,5632,1059328,69225472,138440706,1075873792,4235272,134266912,8421376,1441792,271187968,541851652,1081082376,545783872,1084229632,12591112,2155872256,369098752,704643088,1275069472,1879181376,2281717792,2684878912,3223324672,2147483776] := by decide
theorem mixed_4_identity_0 : fullMatrix 4 .bOddEven * fullMatrix 4 .bEvenOdd=0 := by
  rw [mask_4_b0,mask_4_b1]
  decide
theorem mixed_4_identity_1 : fullMatrix 4 .bEvenOdd * fullMatrix 4 .bOddEven=0 := by
  rw [mask_4_b0,mask_4_b1]
  decide
theorem mixed_4_identity_2 : fullMatrix 4 .BOddEven * fullMatrix 4 .BEvenOdd=0 := by
  rw [mask_4_B0,mask_4_B1]
  decide
theorem mixed_4_identity_3 : fullMatrix 4 .BEvenOdd * fullMatrix 4 .BOddEven=0 := by
  rw [mask_4_B0,mask_4_B1]
  decide
theorem mixed_4_identity_4 : fullMatrix 4 .bOddEven * fullMatrix 4 .BEvenOdd + fullMatrix 4 .BOddEven * fullMatrix 4 .bEvenOdd=0 := by
  rw [mask_4_B0,mask_4_B1,mask_4_b0,mask_4_b1]
  decide
theorem mixed_4_identity_5 : fullMatrix 4 .bEvenOdd * fullMatrix 4 .BOddEven + fullMatrix 4 .BEvenOdd * fullMatrix 4 .bOddEven=0 := by
  rw [mask_4_B0,mask_4_B1,mask_4_b0,mask_4_b1]
  decide
theorem mixed_4_identity_6 : fullMatrix 4 .oddEven * fullMatrix 4 .evenOdd=0 := by
  rw [mask_4_d0,mask_4_d1]
  decide
theorem mixed_4_identity_7 : fullMatrix 4 .evenOdd * fullMatrix 4 .oddEven=0 := by
  rw [mask_4_d0,mask_4_d1]
  decide
theorem mixed_4_identity_8 : fullMatrix 4 .oddEven * fullMatrix 4 .negIncoming=0 := by
  rw [mask_4_d1,mask_4_dn]
  decide
theorem mixed_4_prime :
  fullMatrix 4 .bOddEven * fullMatrix 4 .bEvenOdd=0 ∧
  fullMatrix 4 .bEvenOdd * fullMatrix 4 .bOddEven=0 ∧
  fullMatrix 4 .BOddEven * fullMatrix 4 .BEvenOdd=0 ∧
  fullMatrix 4 .BEvenOdd * fullMatrix 4 .BOddEven=0 ∧
  fullMatrix 4 .bOddEven * fullMatrix 4 .BEvenOdd + fullMatrix 4 .BOddEven * fullMatrix 4 .bEvenOdd=0 ∧
  fullMatrix 4 .bEvenOdd * fullMatrix 4 .BOddEven + fullMatrix 4 .BEvenOdd * fullMatrix 4 .bOddEven=0 ∧
  fullMatrix 4 .oddEven * fullMatrix 4 .evenOdd=0 ∧
  fullMatrix 4 .evenOdd * fullMatrix 4 .oddEven=0 ∧
  fullMatrix 4 .oddEven * fullMatrix 4 .negIncoming=0 :=
  ⟨mixed_4_identity_0,mixed_4_identity_1,mixed_4_identity_2,mixed_4_identity_3,mixed_4_identity_4,mixed_4_identity_5,mixed_4_identity_6,mixed_4_identity_7,mixed_4_identity_8⟩

/-- Every matrix entry is literally the coefficient of the target
normalized word chain in the signed bar or Connes formula. -/
def actualFaceList (kind : Kind) (p : ChainIndex Bool) : List (ChainIndex Bool) :=
  match kind with
  | .evenOdd | .oddEven => faces Bool p.1 p.2 ++ actualConnesFaces p
  | .negIncoming => if p.2.length=0 then [] else faces Bool p.1 p.2 ++ actualConnesFaces p
  | .ordinaryBottom => if p.2.length=1 then faces Bool p.1 p.2 else []
  | .bEvenOdd | .bOddEven => faces Bool p.1 p.2
  | .BEvenOdd | .BOddEven => actualConnesFaces p

theorem kind_moves_actual (kind : Kind) (c : Code) :
    (kindMoves kind c.2).map (fun m => decode (codeMove c m))=actualFaceList kind (decode c) := by
  cases kind <;> simp [kindMoves,actualFaceList,totalMoves,boundary_moves_actual,Connes_moves_actual,decode_degree]
  · split <;> rename_i h <;> simp [h,boundary_moves_actual,Connes_moves_actual,totalMoves]
  · split <;> rename_i h <;> simp [h,boundary_moves_actual]

def parityCode (r : Fin 6) (p : Bool) (i : Fin (period r*8)) : Code :=
  (⟨r,colRot (period r) i⟩,colShape (period r) p i)

theorem move_target_iff (r : Fin 6) (p q : Bool) (i j : Fin (period r*8)) (m : ℕ × Fin 16) :
    decode (codeMove (parityCode r p j) m)=decode (parityCode r q i) ↔
      ((colRot (period r) j).val+m.1)%period r=(colRot (period r) i).val ∧ m.2=colShape (period r) q i := by
  constructor
  · intro h
    have he := decode_inj h
    exact ⟨congrArg (fun c : Code => c.1.2.val) he,congrArg Prod.snd he⟩
  · rintro ⟨h1,h2⟩
    apply congrArg decode
    apply Prod.ext
    · apply congrArg (Sigma.mk r)
      exact Fin.ext h1
    · exact h2

theorem matrix_actual_entry (r : Fin 6) (kind : Kind) (i j : Fin (period r*8)) :
    kMatrix k (period r) kind i j =
      (((actualFaceList kind (decode (parityCode r (inParity kind) j))).countP
        (fun p => decide (p=decode (parityCode r (!(inParity kind)) i)))) : k) := by
  change scalarHom k ((kindMoves kind (colShape (period r) (inParity kind) j)).countP _ : ℕ)=_
  rw [map_natCast,← kind_moves_actual,List.countP_map]
  congr 1
  apply List.countP_congr
  intro m hm
  simp only [Function.comp_apply,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact (move_target_iff r _ _ i j m).symm

/-- The verified normalized tensor-bar boundary is the unsigned sum of
these same genuine word faces in characteristic two. -/
theorem alternating_char_two (fs : List (ChainIndex Bool)) :
    MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.alternating_sum k Bool fs =
    (fs.map (fun p => MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2)).sum := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    change MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2 -
      MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.alternating_sum k Bool ps =
      MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2 +
      (ps.map (fun p => MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2)).sum
    rw [ih,sub_eq_add_neg]
    have htwo : (2:k)=0 := CharP.cast_eq_zero k 2
    have hneg (z : MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.WordChain k Bool) : -z=z := by
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_smul k z,htwo,zero_smul]
    rw [hneg]

theorem true_word_boundary (p : ChainIndex Bool) :
    MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.boundary k Bool
      (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2) =
      ((faces Bool p.1 p.2).map (fun q => MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool q.1 q.2)).sum := by
  rw [MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.boundary_alternating_faces,alternating_char_two]

/-- Actual Connes map on the true normalized bar word module. The outer
empty word is the algebra unit, and every term with an internal empty word
is zero in the normalized tensor group. -/
def trueConnes :
    MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.WordChain k Bool →ₗ[k]
    MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.WordChain k Bool :=
  Finsupp.linearCombination k (fun p => ((actualConnesFaces p).map
    (fun q => MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool q.1 q.2)).sum)
theorem trueConnes_basis (p : ChainIndex Bool) :
    trueConnes k (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2) =
      ((actualConnesFaces p).map (fun q => MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool q.1 q.2)).sum := by
  rcases p with ⟨a,w⟩
  simp [trueConnes,MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol,Finsupp.linearCombination_single]

abbrev ParIndex := Sigma (fun r : Fin 6 => Fin (period r*8))
def mixedCode (p : Bool) (a : ParIndex) : Code := parityCode a.1 p a.2
theorem mixedCode_inj (p : Bool) : Function.Injective (mixedCode p) := by decide +revert
theorem mixedCode_parity (p : Bool) (a : ParIndex) :
    barDegree (mixedCode p a).2%2=if p then 1 else 0 := by decide +revert
theorem mixedCode_surj (p : Bool) (c : Code) (hp : barDegree c.2%2=if p then 1 else 0) :
    ∃ a : ParIndex, mixedCode p a=c := by decide +revert

/-- Every chain in a total-degree parity has exactly one orbit/cut basis
index, with no unrepresented chains or duplicated representatives. -/
def parBasisEquiv (p : Bool) : ParIndex ≃ {a : ChainIndex Bool // totalLength a=4 ∧ a.2.length%2=if p then 1 else 0} :=
  Equiv.ofBijective (fun a => ⟨decode (mixedCode p a),decode_length _,by rw [decode_degree,mixedCode_parity]⟩)
    ⟨fun a b h => mixedCode_inj p (decode_inj (congrArg Subtype.val h)),fun a => by
      obtain ⟨c,hc⟩ := decode_surj a.val a.property.1
      have hh : barDegree c.2%2=if p then 1 else 0 := by rw [← decode_degree,hc]; exact a.property.2
      obtain ⟨i,hi⟩ := mixedCode_surj p c hh
      exact ⟨i,Subtype.ext (by change decode (mixedCode p i)=a.val; rw [hi,hc])⟩⟩

abbrev WordModule := MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.WordChain k Bool
def ActualParity (p : Bool) : Submodule k (WordModule k) :=
  Finsupp.supported k k {a | totalLength a=4 ∧ a.2.length%2=if p then 1 else 0}
abbrev OrbitV (L : ℕ) := Fin (L*8) → k
abbrev TotalV := ∀ r : Fin 6, OrbitV k (period r)
def actualParityLinear (p : Bool) : ActualParity k p ≃ₗ[k] (ParIndex → k) :=
  (((Finsupp.supportedEquivFinsupp {a : ChainIndex Bool | totalLength a=4 ∧ a.2.length%2=if p then 1 else 0}).trans
    (Finsupp.domLCongr (R:=k) (parBasisEquiv p).symm)).trans (Finsupp.linearEquivFunOnFinite k k ParIndex))
def curryParity : (ParIndex → k) ≃ₗ[k] TotalV k where
  toFun f r i := f ⟨r,i⟩
  invFun v a := v a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by funext a; cases a; rfl
  right_inv _ := rfl
def actualTotalParity (p : Bool) : ActualParity k p ≃ₗ[k] TotalV k :=
  (actualParityLinear k p).trans (curryParity k)


/-- The actual lengths of the six rotation blocks and their mixed identities. -/
theorem period_mixed (r : Fin 6) :
    fullMatrix (period r) .bOddEven * fullMatrix (period r) .bEvenOdd=0 ∧
    fullMatrix (period r) .bEvenOdd * fullMatrix (period r) .bOddEven=0 ∧
    fullMatrix (period r) .BOddEven * fullMatrix (period r) .BEvenOdd=0 ∧
    fullMatrix (period r) .BEvenOdd * fullMatrix (period r) .BOddEven=0 ∧
    fullMatrix (period r) .bOddEven * fullMatrix (period r) .BEvenOdd + fullMatrix (period r) .BOddEven * fullMatrix (period r) .bEvenOdd=0 ∧
    fullMatrix (period r) .bEvenOdd * fullMatrix (period r) .BOddEven + fullMatrix (period r) .BEvenOdd * fullMatrix (period r) .bOddEven=0 ∧
    fullMatrix (period r) .oddEven * fullMatrix (period r) .evenOdd=0 ∧
    fullMatrix (period r) .evenOdd * fullMatrix (period r) .oddEven=0 ∧
    fullMatrix (period r) .oddEven * fullMatrix (period r) .negIncoming=0 := by
  fin_cases r <;> first | exact mixed_1_prime | exact mixed_2_prime | exact mixed_4_prime

theorem kMatrix_zero_mul (L : ℕ) (kind kind' : Kind)
    (h : fullMatrix L kind * fullMatrix L kind'=0) :
    kMatrix k L kind * kMatrix k L kind'=0 := by
  rw [kMatrix,kMatrix,← Matrix.map_mul,h]
  ext i j
  simp

def blockLinear {ι : Type*} {V W : ι → Type*}
    [∀ i,AddCommGroup (V i)] [∀ i,Module k (V i)]
    [∀ i,AddCommGroup (W i)] [∀ i,Module k (W i)]
    (f : ∀ i,V i →ₗ[k] W i) : (∀ i,V i) →ₗ[k] (∀ i,W i) where
  toFun v i := f i (v i)
  map_add' x y := by funext i; exact map_add _ _ _
  map_smul' a x := by funext i; exact map_smul _ _ _

/-- Range of an actual block map, not just a sum of putative ranks. -/
def blockRangeEquiv {ι : Type*} {V W : ι → Type*}
    [∀ i,AddCommGroup (V i)] [∀ i,Module k (V i)]
    [∀ i,AddCommGroup (W i)] [∀ i,Module k (W i)]
    (f : ∀ i,V i →ₗ[k] W i) : (blockLinear k f).range ≃ₗ[k] ∀ i,(f i).range := by
  let φ : (blockLinear k f).range →ₗ[k] ∀ i,(f i).range :=
    { toFun := fun x i => ⟨x.val i, by
        obtain ⟨v,hv⟩ := x.property
        exact ⟨v i,congrFun hv i⟩⟩
      map_add' := by intro a b; funext i; rfl
      map_smul' := by intro a b; funext i; rfl }
  apply LinearEquiv.ofBijective φ
  constructor
  · intro a b hab
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hab i)
  · intro y
    choose v hv using fun i => (y i).property
    refine ⟨⟨fun i => (y i).val,⟨v,funext hv⟩⟩,?_⟩
    funext i
    rfl

theorem blockRank {ι : Type*} [Fintype ι] {V W : ι → Type*}
    [∀ i,AddCommGroup (V i)] [∀ i,Module k (V i)]
    [∀ i,AddCommGroup (W i)] [∀ i,Module k (W i)]
    [∀ i,FiniteDimensional k (V i)]
    (f : ∀ i,V i →ₗ[k] W i) :
    finrank k (blockLinear k f).range=∑ i,finrank k (f i).range := by
  rw [(blockRangeEquiv k f).finrank_eq,Module.finrank_pi_fintype]

section Homology
variable {V E W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E]
  [AddCommGroup W] [Module k W]
def boundaries (dout : E →ₗ[k] W) (din : V →ₗ[k] E) (h : dout.comp din=0) :
    V →ₗ[k] dout.ker :=
  din.codRestrict dout.ker (fun x => LinearMap.congr_fun h x)
abbrev ActualHomology (dout : E →ₗ[k] W) (din : V →ₗ[k] E) (h : dout.comp din=0) :=
  dout.ker ⧸ (boundaries k dout din h).range

theorem homology_rank_sum [FiniteDimensional k V] [FiniteDimensional k E]
    (dout : E →ₗ[k] W) (din : V →ₗ[k] E) (h : dout.comp din=0) :
    finrank k (ActualHomology k dout din h)+finrank k din.range+finrank k dout.range=finrank k E := by
  have hker : (boundaries k dout din h).ker=din.ker := by
    ext v
    change (boundaries k dout din h v=0) ↔ (din v=0)
    constructor
    · intro h0; exact congrArg Subtype.val h0
    · intro h0; exact Subtype.ext h0
  have hr : finrank k (boundaries k dout din h).range=finrank k din.range := by
    have a := LinearMap.finrank_range_add_finrank_ker (boundaries k dout din h)
    have b := LinearMap.finrank_range_add_finrank_ker din
    rw [hker] at a
    omega
  have h1 := Submodule.finrank_quotient_add_finrank (boundaries k dout din h).range
  have h2 := LinearMap.finrank_range_add_finrank_ker dout
  rw [hr] at h1
  change finrank k (ActualHomology k dout din h)+finrank k din.range=finrank k dout.ker at h1
  omega
end Homology

def parityKind (p : Bool) : Kind := if p then .oddEven else .evenOdd
def parityD (p : Bool) : TotalV k →ₗ[k] TotalV k :=
  blockLinear k (fun r => (kMatrix k (period r) (parityKind p)).mulVecLin)

theorem parityD_squared (p : Bool) : (parityD k (!p)).comp (parityD k p)=0 := by
  apply LinearMap.ext
  intro v
  funext r
  change (kMatrix k (period r) (parityKind (!p))).mulVecLin
    ((kMatrix k (period r) (parityKind p)).mulVecLin (v r))=0
  rw [← LinearMap.comp_apply,← Matrix.mulVecLin_mul]
  obtain ⟨_,_,_,_,_,_,he,ho,_⟩ := period_mixed r
  cases p
  · change (kMatrix k (period r) .oddEven * kMatrix k (period r) .evenOdd).mulVecLin (v r)=0
    rw [kMatrix_zero_mul k _ _ _ he,Matrix.mulVecLin_zero]; rfl
  · change (kMatrix k (period r) .evenOdd * kMatrix k (period r) .oddEven).mulVecLin (v r)=0
    rw [kMatrix_zero_mul k _ _ _ ho,Matrix.mulVecLin_zero]; rfl

theorem totalDim : finrank k (TotalV k)=128 := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi,Fintype.card_fin]
  simp [Fin.sum_univ_succ,period]

theorem parityRankFalse : finrank k (parityD k false).range=67 := by
  rw [parityD,blockRank]
  have h (r : Fin 6) :
      finrank k (kMatrix k (period r) .evenOdd).mulVecLin.range=
        ![4,17,17,8,17,4] r := by
    change (kMatrix k (period r) .evenOdd).rank=_
    fin_cases r <;> first | exact rank_1_evenOdd k | exact rank_2_evenOdd k | exact rank_4_evenOdd k
  change (∑ r : Fin 6,finrank k (kMatrix k (period r) .evenOdd).mulVecLin.range)=67
  simp only [h,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide
theorem parityRankTrue : finrank k (parityD k true).range=58 := by
  rw [parityD,blockRank]
  have h (r : Fin 6) :
      finrank k (kMatrix k (period r) .oddEven).mulVecLin.range=
        ![3,15,15,7,15,3] r := by
    change (kMatrix k (period r) .oddEven).rank=_
    fin_cases r <;> first | exact rank_1_oddEven k | exact rank_2_oddEven k | exact rank_4_oddEven k
  change (∑ r : Fin 6,finrank k (kMatrix k (period r) .oddEven).mulVecLin.range)=58
  simp only [h,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide

/-- Periodic total degree n includes exactly the true bar-chain degrees of
the same parity. Each has unique Laurent exponent (d-n)/2. -/
theorem degree_laurent (n d : ℤ) : d%2=n%2 ↔ ∃! j : ℤ,d-2*j=n := by
  constructor
  · intro h
    refine ⟨(d-n)/2,by omega,?_⟩
    intro y hy
    omega
  · rintro ⟨j,hj,_⟩
    omega
theorem degree_power_nonnegative (n d j : ℤ) (h : d-2*j=n) : 0≤j ↔ n≤d := by omega
theorem degree_power_nonpositive (n d j : ℤ) (h : d-2*j=n) : j≤0 ↔ d≤n := by omega
theorem degree_b_and_B (n d j : ℤ) (h : d-2*j=n) :
    (d-1)-2*j=n-1 ∧ (d+1)-2*(j+1)=n-1 := by omega

def oddDegree (n : ℤ) : Bool := decide (n%2=1)
abbrev HP (n : ℤ) :=
  ActualHomology k (parityD k (oddDegree n)) (parityD k (!(oddDegree n)))
    (by have h := parityD_squared k (!(oddDegree n)); simpa using h)
theorem HP_dimension (n : ℤ) : finrank k (HP k n)=3 := by
  have he := homology_rank_sum k (parityD k (oddDegree n)) (parityD k (!(oddDegree n)))
    (by have h := parityD_squared k (!(oddDegree n)); simpa using h)
  change finrank k (HP k n)+finrank k (parityD k (!(oddDegree n))).range+
    finrank k (parityD k (oddDegree n)).range=finrank k (TotalV k) at he
  rw [totalDim] at he
  have hr (p : Bool) : finrank k (parityD k (!p)).range+finrank k (parityD k p).range=125 := by
    cases p
    · change finrank k (parityD k true).range+finrank k (parityD k false).range=125
      rw [parityRankTrue,parityRankFalse]
    · change finrank k (parityD k false).range+finrank k (parityD k true).range=125
      rw [parityRankFalse,parityRankTrue]
  have h := hr (oddDegree n)
  omega


/-- Actual truncated degree spaces; absent powers of u are removed, not
left as extra homology directions in a padded matrix. -/
def ActiveSpace (L : ℕ) (p : Bool) (q : Fin 16 → Prop) : Submodule k (OrbitV k L) where
  carrier := {v | ∀ i, ¬q (colShape L p i) → v i=0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    change a i+b i=0
    rw [ha i hi,hb i hi,add_zero]
  smul_mem' := by
    intro r a ha i hi
    change r • a i=0
    rw [ha i hi,smul_zero]

def cutActive (L : ℕ) (p : Bool) (q : Fin 16 → Prop) : OrbitV k L →ₗ[k] ActiveSpace k L p q := by
  classical
  exact
    { toFun := fun v => ⟨fun i => if q (colShape L p i) then v i else 0,
        fun i hi => if_neg hi⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext i
        by_cases h : q (colShape L p i) <;> simp [h]
      map_smul' := by
        intro a b
        apply Subtype.ext
        funext i
        by_cases h : q (colShape L p i) <;> simp [h] }

theorem cutActive_apply (L : ℕ) (p : Bool) (q : Fin 16 → Prop) (v : OrbitV k L) (i : Fin (L*8))
    [DecidablePred q] : (cutActive k L p q v).val i=if q (colShape L p i) then v i else 0 := by
  classical
  by_cases h : q (colShape L p i) <;> simp [cutActive,h]

theorem inactive_columns (L : ℕ) (p : Bool) (q : Fin 16 → Prop) [DecidablePred q]
    (M : Matrix (Fin (L*8)) (Fin (L*8)) k)
    (hM : ∀ i j, ¬q (colShape L p j)→M i j=0) (v : OrbitV k L) :
    M.mulVecLin (cutActive k L p q v).val=M.mulVecLin v := by
  funext i
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [cutActive_apply]
  by_cases h : q (colShape L p j)
  · simp [h]
  · simp [h,hM i j h]

theorem negColumn_zero (L : ℕ) (i j : Fin (L*8)) (h : colShape L false j=0) :
    kMatrix k L .negIncoming i j=0 := by
  change scalarHom k (entry L .negIncoming i j)=0
  simp [entry,kindMoves,inParity,h,barDegree,shape]
theorem ordinaryColumn_zero (L : ℕ) (i j : Fin (L*8)) (h : barDegree (colShape L true j)≠1) :
    kMatrix k L .ordinaryBottom i j=0 := by
  change scalarHom k (entry L .ordinaryBottom i j)=0
  simp [entry,kindMoves,inParity,h]
theorem ordinaryRow_zero (L : ℕ) (i j : Fin (L*8)) (hi : colShape L false i≠0) :
    kMatrix k L .ordinaryBottom i j=0 := by
  change scalarHom k (entry L .ordinaryBottom i j)=0
  by_cases hj : barDegree (colShape L true j)=1
  · have hcount : (bMoves (colShape L true j)).countP (fun m =>
        ((colRot L j).val+m.1)%L== (colRot L i).val && m.2==colShape L false i)=0 := by
      apply List.countP_eq_zero.mpr
      intro m hm
      simp only [Bool.and_eq_true,beq_iff_eq,not_and]
      intro _ hs
      have hd := boundary_degree _ _ hm
      rw [hj,hs] at hd
      exact hi ((shape_zero_iff _).mp (by omega))
    simp [entry,kindMoves,inParity,hj,hcount]
  · exact ordinaryColumn_zero k L i j hj

abbrev NegSourceOrbit (L : ℕ) := ActiveSpace k L false (fun s => s≠0)
def negInOrbit (L : ℕ) : NegSourceOrbit k L →ₗ[k] OrbitV k L :=
  (kMatrix k L .negIncoming).mulVecLin.comp (NegSourceOrbit k L).subtype

theorem negInRange (L : ℕ) : (negInOrbit k L).range=(kMatrix k L .negIncoming).mulVecLin.range := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨cutActive k L false (fun s => s≠0) x,?_⟩
    exact inactive_columns k L false (fun s => s≠0) _ (fun i j h => negColumn_zero k L i j (not_not.mp h)) x

abbrev NegSource := ∀ r : Fin 6, NegSourceOrbit k (period r)
def negIn : NegSource k →ₗ[k] TotalV k := blockLinear k (fun r=>negInOrbit k (period r))

theorem negSquare : (parityD k true).comp (negIn k)=0 := by
  apply LinearMap.ext
  intro v
  funext r
  change (kMatrix k (period r) .oddEven).mulVecLin
    ((kMatrix k (period r) .negIncoming).mulVecLin (v r).val)=0
  rw [← LinearMap.comp_apply,← Matrix.mulVecLin_mul]
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := period_mixed r
  rw [kMatrix_zero_mul k _ _ _ h,Matrix.mulVecLin_zero]
  rfl

theorem negInRank : finrank k (negIn k).range=64 := by
  rw [negIn,blockRank]
  have h (r : Fin 6) : finrank k (negInOrbit k (period r)).range= ![4,16,16,8,16,4] r := by
    rw [negInRange]
    change (kMatrix k (period r) .negIncoming).rank=_
    fin_cases r <;> first | exact rank_1_negIncoming k | exact rank_2_negIncoming k | exact rank_4_negIncoming k
  simp only [h,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide

abbrev HCminusOne := ActualHomology k (parityD k true) (negIn k) (negSquare k)
theorem HCminusOne_dimension : finrank k (HCminusOne k)=6 := by
  have h := homology_rank_sum k (parityD k true) (negIn k) (negSquare k)
  change finrank k (HCminusOne k)+finrank k (negIn k).range+
    finrank k (parityD k true).range=finrank k (TotalV k) at h
  rw [negInRank,parityRankTrue,totalDim] at h
  omega

abbrev OrdinarySourceOrbit (L : ℕ) := ActiveSpace k L true (fun s => barDegree s=1)
abbrev OrdinaryTargetOrbit (L : ℕ) := ActiveSpace k L false (fun s => s=0)
theorem ordinaryMapsBottom (L : ℕ) (v : OrbitV k L) :
    (kMatrix k L .ordinaryBottom).mulVecLin v ∈ OrdinaryTargetOrbit k L := by
  intro i hi
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j hj
  rw [ordinaryRow_zero k L i j hi,zero_mul]
def ordinaryInOrbit (L : ℕ) : OrdinarySourceOrbit k L →ₗ[k] OrdinaryTargetOrbit k L :=
  ((kMatrix k L .ordinaryBottom).mulVecLin.comp (OrdinarySourceOrbit k L).subtype).codRestrict
    (OrdinaryTargetOrbit k L) (fun v => ordinaryMapsBottom k L v.val)

/-- The actual bottom complex has no outgoing differential, and its
incoming map is the restricted normalized Hochschild boundary. -/
def ordinaryRangeEquiv (L : ℕ) :
    (ordinaryInOrbit k L).range ≃ₗ[k] (kMatrix k L .ordinaryBottom).mulVecLin.range := by
  let f : (ordinaryInOrbit k L).range →ₗ[k] (kMatrix k L .ordinaryBottom).mulVecLin.range :=
    { toFun := fun v => ⟨v.val.val,by
        obtain ⟨x,hx⟩ := v.property
        exact ⟨x.val,congrArg Subtype.val hx⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    change a.val.val=b.val.val at h'
    exact h'
  · intro v
    obtain ⟨x,hx⟩ := v.property
    let w := cutActive k L true (fun s => barDegree s=1) x
    refine ⟨⟨ordinaryInOrbit k L w,⟨w,rfl⟩⟩,?_⟩
    apply Subtype.ext
    change (kMatrix k L .ordinaryBottom).mulVecLin w.val=v.val
    rw [← hx]
    exact inactive_columns k L true (fun s => barDegree s=1) _ (fun i j h => ordinaryColumn_zero k L i j h) x

theorem ordinaryInRank (L : ℕ) :
    finrank k (ordinaryInOrbit k L).range = (kMatrix k L .ordinaryBottom).rank :=
  (ordinaryRangeEquiv k L).finrank_eq

theorem parityCode_mod (L : ℕ) (i : Fin (L*8)) :
    colShape L false i=0 ↔ i.modNat=0 := by
  change parShape false i.modNat=0 ↔ i.modNat=0
  constructor
  · intro h
    apply Fin.ext
    have hh := congrArg (fun s : Fin 16 => s.val) h
    exact hh
  · intro h; rw [h]; rfl

def bottomEquiv (L : ℕ) : OrdinaryTargetOrbit k L ≃ₗ[k] (Fin L → k) where
  toFun v i := v.val (finProdFinEquiv (i,0))
  invFun w := ⟨fun i => if i.modNat=0 then w i.divNat else 0,by
    intro i hi
    change (if i.modNat=0 then w i.divNat else 0)=0
    rw [if_neg (fun h => hi ((parityCode_mod L i).mpr h))]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    change (if i.modNat=0 then v.val (finProdFinEquiv (i.divNat,0)) else 0)=v.val i
    by_cases hi : i.modNat=0
    · rw [if_pos hi,← hi,← finProdFinEquiv_symm_apply,Equiv.apply_symm_apply]
    · rw [if_neg hi]
      exact (v.property i (fun hh => hi ((parityCode_mod L i).mp hh))).symm
  right_inv w := by
    funext i
    have h := finProdFinEquiv.symm_apply_apply (i,(0:Fin 8))
    rw [finProdFinEquiv_symm_apply] at h
    change (if (finProdFinEquiv (i,(0:Fin 8))).modNat=0 then
        w (finProdFinEquiv (i,(0:Fin 8))).divNat else 0)=w i
    have hm : (finProdFinEquiv (i,(0:Fin 8))).modNat=0 := congrArg Prod.snd h
    have hd : (finProdFinEquiv (i,(0:Fin 8))).divNat=i := congrArg Prod.fst h
    rw [hm,hd,if_pos rfl]

theorem bottomDimension (L : ℕ) : finrank k (OrdinaryTargetOrbit k L)=L := by
  rw [(bottomEquiv k L).finrank_eq,Module.finrank_pi_fintype]
  simp

abbrev OrdinarySource := ∀ r : Fin 6, OrdinarySourceOrbit k (period r)
abbrev OrdinaryTarget := ∀ r : Fin 6, OrdinaryTargetOrbit k (period r)
def ordinaryIn : OrdinarySource k →ₗ[k] OrdinaryTarget k :=
  blockLinear k (fun r=>ordinaryInOrbit k (period r))
abbrev HCzero := OrdinaryTarget k ⧸ (ordinaryIn k).range

theorem ordinaryRank : finrank k (ordinaryIn k).range=10 := by
  rw [ordinaryIn,blockRank]
  have h (r : Fin 6) : finrank k (ordinaryInOrbit k (period r)).range= ![0,3,3,1,3,0] r := by
    rw [ordinaryInRank]
    fin_cases r <;> first | exact rank_1_ordinaryBottom k | exact rank_2_ordinaryBottom k | exact rank_4_ordinaryBottom k
  simp only [h,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide
theorem ordinaryTargetDim : finrank k (OrdinaryTarget k)=16 := by
  rw [Module.finrank_pi_fintype]
  simp only [bottomDimension,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide
theorem HCzero_dimension : finrank k (HCzero k)=6 := by
  have h := Submodule.finrank_quotient_add_finrank (ordinaryIn k).range
  change finrank k (HCzero k)+finrank k (ordinaryIn k).range=finrank k (OrdinaryTarget k) at h
  rw [ordinaryRank,ordinaryTargetDim] at h
  omega


/-- Source degree/power restrictions are exactly the spaces just used;
negative degree 1 and ordinary degree 0 are not arbitrary padded choices. -/
theorem negative_one_shapes (s : Fin 16) (hs : barDegree s%2=1) :
    ∃ j : ℤ, 0≤j ∧ (barDegree s:ℤ)-2*j=1 := by
  have h : 1≤barDegree s := by omega
  obtain ⟨j,hj,_⟩ := (degree_laurent 1 (barDegree s)).mp (by omega)
  exact ⟨j,by omega,hj⟩
theorem negative_two_shapes (s : Fin 16) (hs : s.val<8) :
    (∃ j : ℤ, 0≤j ∧ (barDegree s:ℤ)-2*j=2) ↔ s≠0 := by
  have hd : barDegree s%2=0 := by rw [shape_parity]; simp [hs]
  constructor
  · rintro ⟨j,hj,h⟩
    exact (shape_negative_in s hs).mp (by omega)
  · intro h
    have hle := (shape_negative_in s hs).mpr h
    obtain ⟨j,hj,_⟩ := (degree_laurent 2 (barDegree s)).mp (by omega)
    exact ⟨j,by omega,hj⟩
theorem ordinary_bottom_shapes (s : Fin 16) :
    (∃ j : ℤ,j≤0 ∧ (barDegree s:ℤ)-2*j=0) ↔ s=0 := by
  constructor
  · rintro ⟨j,hj,h⟩
    exact (shape_zero_iff s).mp (by omega)
  · intro hs
    exact ⟨0,by omega,by rw [(shape_zero_iff s).mpr hs]; norm_num⟩
theorem ordinary_in_shapes (s : Fin 16) :
    (∃ j : ℤ,j≤0 ∧ (barDegree s:ℤ)-2*j=1) ↔ barDegree s=1 := by
  constructor
  · rintro ⟨j,hj,h⟩; omega
  · intro h
    exact ⟨0,by omega,by rw [h]; norm_num⟩

/-- Basis coefficients of the actual normalized boundary and Connes sum;
the rank certificates above apply to this operation on actual chains. -/
theorem face_sum_coeff (fs : List (ChainIndex Bool)) (q : ChainIndex Bool) :
    ((fs.map (fun p => MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2)).sum : WordModule k) q =
      (fs.countP (fun p => decide (p=q)) : k) := by
  induction fs with
  | nil => simp
  | cons a t ih =>
    change (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool a.1 a.2) q+
      ((t.map (fun p => MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2)).sum : WordModule k) q =_
    rw [ih]
    by_cases h : a=q
    · subst a
      simp [MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol,List.countP_cons,add_comm]
    · simp [MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol,List.countP_cons,h]

def actualKindOp (kind : Kind) : WordModule k →ₗ[k] WordModule k :=
  Finsupp.linearCombination k (fun p => ((actualFaceList kind p).map
    (fun q => MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool q.1 q.2)).sum)
theorem actualKindOp_basis (kind : Kind) (p : ChainIndex Bool) :
    actualKindOp k kind (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2)=
    ((actualFaceList kind p).map (fun q => MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool q.1 q.2)).sum := by
  rcases p with ⟨u,w⟩
  simp [actualKindOp,MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol,Finsupp.linearCombination_single]

theorem actualKind_matrix_coeff (r : Fin 6) (kind : Kind) (i j : Fin (period r*8)) :
    actualKindOp k kind
      (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool
        (decode (parityCode r (inParity kind) j)).1 (decode (parityCode r (inParity kind) j)).2)
      (decode (parityCode r (!(inParity kind)) i))=kMatrix k (period r) kind i j := by
  rw [actualKindOp_basis,face_sum_coeff,matrix_actual_entry]

/-- Distinct rotation-block rows always have coefficient zero. -/
theorem actualKind_cross_orbit (r r' : Fin 6) (hne : r≠r') (kind : Kind)
    (i : Fin (period r'*8)) (j : Fin (period r*8)) :
    actualKindOp k kind
      (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool
        (decode (parityCode r (inParity kind) j)).1 (decode (parityCode r (inParity kind) j)).2)
      (decode (parityCode r' (!(inParity kind)) i))=0 := by
  rw [actualKindOp_basis,face_sum_coeff,← kind_moves_actual,List.countP_map]
  have hz : List.countP (fun m => decide (decode (codeMove (parityCode r (inParity kind) j) m) =
      decode (parityCode r' (!(inParity kind)) i))) (kindMoves kind (parityCode r (inParity kind) j).2)=0 := by
    apply List.countP_eq_zero.mpr
    intro m hm
    simp only [decide_eq_true_eq]
    intro he
    exact hne (congrArg (fun c : Code => c.1.1) (decode_inj he))
  simpa only [Function.comp_def,hz,Nat.cast_zero]

theorem actualKind_evenOdd_basis (p : ChainIndex Bool) :
    actualKindOp k .evenOdd (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2) =
    MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.boundary k Bool
      (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2)+
    trueConnes k (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2) := by
  rw [actualKindOp_basis,true_word_boundary,trueConnes_basis]
  simp [actualFaceList]
theorem actualKind_oddEven_basis (p : ChainIndex Bool) :
    actualKindOp k .oddEven (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2) =
    MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.boundary k Bool
      (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2)+
    trueConnes k (MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher.symbol k Bool p.1 p.2) := by
  rw [actualKindOp_basis,true_word_boundary,trueConnes_basis]
  simp [actualFaceList]


open MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher
abbrev A := FreeAlgebra k Bool
def freeWordBasis : Basis (List Bool) k (A k) :=
  MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution.algebra_word_basis k Bool
theorem unit_word : freeWordBasis k []=1 :=
  MathLibrary.HomologicalAlgebra.HochschildMarkedLetterExample.empty_word k
def normalizedTensorBasis (n : ℕ) :
    Basis (GradeIndex Bool n) k (BarTensor k (A k) n) :=
  bar_tensor_basis k Bool (A k) (freeWordBasis k) (unit_word k) n
def realWordTensorEquiv (n : ℕ) : BarTensor k (A k) n ≃ₗ[k] grade k Bool n :=
  bar_tensor_equiv k Bool (A k) (freeWordBasis k) (unit_word k) n
theorem actual_normalized_basis (n : ℕ) (p : GradeIndex Bool n) :
    (realWordTensorEquiv k n (normalizedTensorBasis k n p)).val = symbol k Bool p.val.1 p.val.2 := by
  rw [realWordTensorEquiv,normalizedTensorBasis,bar_tensor_equiv_basis,grade_basis_symbol]

theorem actualConnes_degree (p q : ChainIndex Bool) (h : q∈actualConnesFaces p) :
    q.2.length=p.2.length+1 := by
  unfold actualConnesFaces at h
  split at h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    simp
  · simp at h

theorem trueConnes_grade (n : ℕ) {v : WordModule k} (hv : v∈grade k Bool n) :
    trueConnes k v∈grade k Bool (n+1) := by
  apply grade_map_of_symbols k Bool (trueConnes k) n (n+1) _ hv
  intro u ws hn
  rw [show trueConnes k (symbol k Bool u ws)=_ from trueConnes_basis k (u,ws)]
  have h (q : ChainIndex Bool) (hq : q∈actualConnesFaces (u,ws)) :
      symbol k Bool q.1 q.2∈grade k Bool (n+1) := by
    have hh := actualConnes_degree (u,ws) q hq
    change q.2.length=ws.length+1 at hh
    rw [hn] at hh
    exact hh ▸ symbol_grade k Bool q.1 q.2
  have hsum (fs : List (ChainIndex Bool)) (hh : ∀ q∈fs, symbol k Bool q.1 q.2∈grade k Bool (n+1)) :
      (fs.map (fun q => symbol k Bool q.1 q.2)).sum∈grade k Bool (n+1) := by
    induction fs with
    | nil => exact (grade k Bool (n+1)).zero_mem
    | cons q qs ih =>
      change symbol k Bool q.1 q.2+_∈_
      apply (grade k Bool (n+1)).add_mem
      · exact hh q (by simp)
      · exact ih (fun t ht => hh t (by simp [ht]))
  exact hsum _ h

def actualBarConnes (n : ℕ) : BarTensor k (A k) n →ₗ[k] BarTensor k (A k) (n+1) :=
  (realWordTensorEquiv k (n+1)).symm.toLinearMap.comp
    ((((trueConnes k).comp (grade k Bool n).subtype).codRestrict
      (grade k Bool (n+1)) (fun v => trueConnes_grade k n v.property)).comp
      (realWordTensorEquiv k n).toLinearMap)
theorem actualBarConnes_basis (n : ℕ) (p : GradeIndex Bool n) :
    (realWordTensorEquiv k (n+1) (actualBarConnes k n (normalizedTensorBasis k n p))).val =
      ((actualConnesFaces p.val).map (fun q => symbol k Bool q.1 q.2)).sum := by
  unfold actualBarConnes
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  change trueConnes k (realWordTensorEquiv k n (normalizedTensorBasis k n p)).val=_
  rw [actual_normalized_basis,trueConnes_basis]


theorem actualParityLinear_apply (p : Bool) (v : ActualParity k p) (a : ParIndex) :
    actualParityLinear k p v a=v.val (decode (mixedCode p a)) := rfl
theorem actualTotalParity_apply (p : Bool) (v : ActualParity k p)
    (r : Fin 6) (i : Fin (period r*8)) :
    actualTotalParity k p v r i=v.val (decode (parityCode r p i)) := rfl

def parityBasis (p : Bool) : Basis ParIndex k (ActualParity k p) :=
  (Pi.basisFun k ParIndex).map (actualParityLinear k p).symm

theorem parityBasis_value (p : Bool) (a : ParIndex) :
    (parityBasis k p a).val=symbol k Bool (decode (mixedCode p a)).1 (decode (mixedCode p a)).2 := by
  let v : ActualParity k p := ⟨symbol k Bool (decode (mixedCode p a)).1 (decode (mixedCode p a)).2,
    Finsupp.single_mem_supported k 1 ((parBasisEquiv p a).property)⟩
  have hv : actualParityLinear k p v=(Pi.basisFun k ParIndex) a := by
    funext b
    rw [actualParityLinear_apply]
    change Finsupp.single (decode (mixedCode p a)) (1:k) (decode (mixedCode p b))=_
    by_cases h : b=a
    · subst b; simp [Pi.basisFun_apply]
    · have he : decode (mixedCode p a)≠decode (mixedCode p b) := by
        intro he
        exact h ((mixedCode_inj p (decode_inj he)).symm)
      simp [Finsupp.single_apply,Pi.basisFun_apply,h,he,Ne.symm he]
  have hb : parityBasis k p a=v := by
    apply (actualParityLinear k p).injective
    rw [parityBasis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,hv]
  exact congrArg Subtype.val hb

theorem parityBasis_same (p : Bool) (r : Fin 6) (i j : Fin (period r*8)) :
    actualTotalParity k p (parityBasis k p ⟨r,j⟩) r i=(Pi.single j (1:k) : OrbitV k (period r)) i := by
  rw [actualTotalParity_apply,parityBasis_value]
  change Finsupp.single (decode (parityCode r p j)) (1:k) (decode (parityCode r p i))=_
  by_cases h : i=j
  · subst i; simp
  · have he : decode (parityCode r p j)≠decode (parityCode r p i) := by
      intro he
      have hh := mixedCode_inj p (show mixedCode p ⟨r,j⟩=mixedCode p ⟨r,i⟩ from decode_inj he)
      exact h (by cases hh; rfl)
    simp [Finsupp.single_apply,h,he,Ne.symm he]
theorem parityBasis_cross (p : Bool) (r r' : Fin 6) (hne : r≠r')
    (i : Fin (period r'*8)) (j : Fin (period r*8)) :
    actualTotalParity k p (parityBasis k p ⟨r,j⟩) r' i=0 := by
  rw [actualTotalParity_apply,parityBasis_value]
  change Finsupp.single (decode (parityCode r p j)) (1:k) (decode (parityCode r' p i))=_
  have he : decode (parityCode r p j)≠decode (parityCode r' p i) :=
    fun he => hne (congrArg (fun c : Code => c.1.1) (decode_inj he))
  simp [Finsupp.single_apply,he,Ne.symm he]

theorem kind_output_parity (kind : Kind) (s : Fin 16)
    (hs : barDegree s%2=if inParity kind then 1 else 0) :
    (kindMoves kind s).all (fun m => decide (barDegree m.2%2=if !(inParity kind) then 1 else 0))=true := by
  decide +revert

theorem actualKind_basis_supported (kind : Kind) (c : Code)
    (hs : barDegree c.2%2=if inParity kind then 1 else 0) :
    actualKindOp k kind (symbol k Bool (decode c).1 (decode c).2)∈ActualParity k (!(inParity kind)) := by
  rw [actualKindOp_basis,ActualParity]
  apply (Finsupp.mem_supported' k _).mpr
  intro q hq
  rw [face_sum_coeff,← kind_moves_actual,List.countP_map]
  have hz : (kindMoves kind c.2).countP (fun m => decide (decode (codeMove c m)=q))=0 := by
    apply List.countP_eq_zero.mpr
    intro m hm
    simp only [decide_eq_true_eq]
    intro he
    apply hq
    subst q
    refine ⟨decode_length _,?_⟩
    rw [decode_degree]
    have h := List.all_eq_true.mp (kind_output_parity kind c.2 hs) m hm
    simpa only [codeMove,decide_eq_true_eq] using h
  simpa only [Function.comp_def,hz,Nat.cast_zero]

def kindLinear (kind : Kind) : TotalV k →ₗ[k] TotalV k :=
  blockLinear k (fun r => (kMatrix k (period r) kind).mulVecLin)

def transportedKind (kind : Kind) : ActualParity k (inParity kind) →ₗ[k] ActualParity k (!(inParity kind)) :=
  (actualTotalParity k (!(inParity kind))).symm.toLinearMap.comp
    ((kindLinear k kind).comp (actualTotalParity k (inParity kind)).toLinearMap)
theorem transportedKind_coord (kind : Kind) (v : ActualParity k (inParity kind)) (r : Fin 6) (i : Fin (period r*8)) :
    (transportedKind k kind v).val (decode (parityCode r (!(inParity kind)) i)) =
      kindLinear k kind (actualTotalParity k (inParity kind) v) r i := by
  rw [← actualTotalParity_apply]
  simp [transportedKind]

/-- Equality of the actual normalized-chain map and the certified
block-matrix map through the explicit full basis equivalence. -/
theorem transportedKind_actual (kind : Kind) :
    (ActualParity k (!(inParity kind))).subtype.comp (transportedKind k kind)=
      (actualKindOp k kind).comp (ActualParity k (inParity kind)).subtype := by
  apply (parityBasis k (inParity kind)).ext
  intro a
  apply Finsupp.ext
  intro q
  change (transportedKind k kind (parityBasis k (inParity kind) a)).val q=
    actualKindOp k kind (parityBasis k (inParity kind) a).val q
  rw [parityBasis_value]
  by_cases hq : totalLength q=4 ∧ q.2.length%2=if !(inParity kind) then 1 else 0
  · obtain ⟨b,hb⟩ := (parBasisEquiv (!(inParity kind))).surjective ⟨q,hq⟩
    have hq' : decode (mixedCode (!(inParity kind)) b)=q := congrArg Subtype.val hb
    rcases a with ⟨r,j⟩
    rcases b with ⟨r',i⟩
    change decode (parityCode r' (!(inParity kind)) i)=q at hq'
    rw [← hq',transportedKind_coord]
    change (kMatrix k (period r') kind).mulVecLin
      (actualTotalParity k (inParity kind) (parityBasis k (inParity kind) ⟨r,j⟩) r') i=_
    by_cases hr : r=r'
    · subst r'
      rw [show actualTotalParity k (inParity kind) (parityBasis k (inParity kind) ⟨r,j⟩) r=
          Pi.single j (1:k) from funext (fun i => parityBasis_same k _ r i j),
        Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      change kMatrix k (period r) kind i j=_
      exact (actualKind_matrix_coeff k r kind i j).symm
    · rw [show actualTotalParity k (inParity kind) (parityBasis k (inParity kind) ⟨r,j⟩) r'=0 from
          funext (fun i => parityBasis_cross k _ r r' hr i j),map_zero]
      change 0=_
      exact (actualKind_cross_orbit k r r' hr kind i j).symm
  · have hl := (Finsupp.mem_supported' k _).mp (transportedKind k kind (parityBasis k _ a)).property q hq
    have hr := (Finsupp.mem_supported' k _).mp (actualKind_basis_supported k kind
      (mixedCode (inParity kind) a) (mixedCode_parity (inParity kind) a)) q hq
    exact hl.trans hr.symm


theorem kMatrix_mul_add_zero (L : ℕ) (a b c d : Kind)
    (h : fullMatrix L a*fullMatrix L b+fullMatrix L c*fullMatrix L d=0) :
    kMatrix k L a*kMatrix k L b+kMatrix k L c*kMatrix k L d=0 := by
  rw [kMatrix,kMatrix,kMatrix,kMatrix,← Matrix.map_mul,← Matrix.map_mul]
  ext i j
  change scalarHom k ((fullMatrix L a*fullMatrix L b) i j)+
      scalarHom k ((fullMatrix L c*fullMatrix L d) i j)=0
  rw [← map_add]
  have he := congrFun (congrFun h i) j
  change (fullMatrix L a*fullMatrix L b) i j+(fullMatrix L c*fullMatrix L d) i j=0 at he
  rw [he,map_zero]

/-- The actual b and B matrices satisfy the mixed-complex laws over the
arbitrary characteristic-two field, not just the prime-field examples. -/
theorem period_mixed_field (r : Fin 6) :
    kMatrix k (period r) .bOddEven*kMatrix k (period r) .bEvenOdd=0 ∧
    kMatrix k (period r) .bEvenOdd*kMatrix k (period r) .bOddEven=0 ∧
    kMatrix k (period r) .BOddEven*kMatrix k (period r) .BEvenOdd=0 ∧
    kMatrix k (period r) .BEvenOdd*kMatrix k (period r) .BOddEven=0 ∧
    kMatrix k (period r) .bOddEven*kMatrix k (period r) .BEvenOdd+
      kMatrix k (period r) .BOddEven*kMatrix k (period r) .bEvenOdd=0 ∧
    kMatrix k (period r) .bEvenOdd*kMatrix k (period r) .BOddEven+
      kMatrix k (period r) .BEvenOdd*kMatrix k (period r) .bOddEven=0 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,_,_,_⟩ := period_mixed r
  exact ⟨kMatrix_zero_mul k _ _ _ h1,kMatrix_zero_mul k _ _ _ h2,
    kMatrix_zero_mul k _ _ _ h3,kMatrix_zero_mul k _ _ _ h4,kMatrix_mul_add_zero k _ _ _ _ _ h5,
    kMatrix_mul_add_zero k _ _ _ _ _ h6⟩

theorem actualKind_evenOdd_map :
    actualKindOp k .evenOdd = boundary k Bool+trueConnes k := by
  apply Finsupp.lhom_ext'
  rintro ⟨a,w⟩
  apply LinearMap.ext_ring
  exact actualKind_evenOdd_basis k (a,w)
theorem actualKind_oddEven_map :
    actualKindOp k .oddEven = boundary k Bool+trueConnes k := by
  apply Finsupp.lhom_ext'
  rintro ⟨a,w⟩
  apply LinearMap.ext_ring
  exact actualKind_oddEven_basis k (a,w)

/-- Complete requested dimensions of the true finite weight-four normalized
mixed complex, all fields of characteristic two, every periodic degree. -/
theorem all_dimensions (n : ℤ) :
    finrank k (HP k n)=3 ∧ finrank k (HCminusOne k)=6 ∧ finrank k (HCzero k)=6 :=
  ⟨HP_dimension k n,HCminusOne_dimension k,HCzero_dimension k⟩

end
end MathLibrary.HomologicalAlgebra.LengthFourMixedOrbits
