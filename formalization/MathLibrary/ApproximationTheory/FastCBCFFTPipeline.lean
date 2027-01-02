import MathLibrary.ApproximationTheory.FastCBCRadixTwoFFT
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MathLibrary.ApproximationTheory.FastCBCFFTPipeline
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.FastCBCPeriodicKernel
open MathLibrary.ApproximationTheory.FastCBCKernelIncrement
open MathLibrary.ApproximationTheory.FastCBCCyclicCorrelation
open MathLibrary.ApproximationTheory.FastCBCDFT
open MathLibrary.ApproximationTheory.FastCBCConvolutionFold
open MathLibrary.ApproximationTheory.FastCBCRadixTwoFFT
open scoped BigOperators Classical Topology
open Filter Asymptotics
noncomputable section

/- Read a materialized finite vector; the default is outside its mathematical
input prefix and is never used for a valid entry. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTRead {α : Type} {N : ℕ} (X : Vector α N) (k : ℕ) (z : α) : α :=
  if h : k<N then X[k] else z

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_read_lt {α : Type} {N : ℕ} (X : Vector α N) (k : ℕ) (z : α) (hk : k<N) :
    lCBCFFTRead X k z=X[k] := by simp only [lCBCFFTRead,dif_pos hk]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTPacketCost {α : Type} {N : ℕ} (P : Vector (α × ℕ) N) : ℕ :=
  ∑ k:Fin N,(P[k.val]'k.isLt).2

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_packet_cost_const {α : Type} {N c : ℕ} (f : Fin N → α × ℕ)
    (h : ∀ k,(f k).2=c) : lCBCFFTPacketCost (Vector.ofFn f)=N*c := by
  unfold lCBCFFTPacketCost
  have hc : ∀ k ∈ (Finset.univ : Finset (Fin N)),((Vector.ofFn f)[k.val]'k.isLt).2=c := by
    intro k _
    simpa only [Vector.getElem_ofFn] using h k
  rw [Finset.sum_const_nat hc,Finset.card_univ,Fintype.card_fin]

/- Additional arithmetic primitives count one exact complex reciprocal or one
exact real subtraction, respectively. Conversions and index reads are not
arithmetic-unit operations in this specified model. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTReciprocal (a : ℂ) : ℂ × ℕ := (a⁻¹,1)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTRealSub (a b : ℝ) : ℝ × ℕ := (a-b,1)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_neg_index_bound {M : ℕ} [NeZero M] (k : ℕ) : lCBCNegIndex M k<M :=
  ZMod.val_lt _

/- Inverse DFT really is a forward DFT at the negative output index followed
by one length-dependent reciprocal multiplication. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_idft_dft_neg {M : ℕ} [NeZero M] (V : ℕ → ℂ) (k : ℕ) :
    (M:ℂ)⁻¹*lCBCDFTArray M V (lCBCNegIndex M k)=lCBCIDFTArray M V k := by
  unfold lCBCDFTArray lCBCIDFTArray
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [←l_cbc_character_neg (L:=M),←l_cbc_character_pos (L:=M),lCBCNegIndex,
    ZMod.natCast_zmod_val,mul_neg,neg_neg]

/- One actual forward evaluator plus materialized neg-index scaled output;
the reciprocal is formed once and its primitive cost included. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTInverse (tw : (n : ℕ) → Vector ℂ (2^(n+1))) (n : ℕ) (V : ℕ → ℂ) :
    Vector ℂ (2^n) × ℕ :=
  let F := lCBCFFTBuild tw n V
  let r := lCBCFFTReciprocal ((2^n:ℕ):ℂ)
  let B : Vector (ℂ × ℕ) (2^n) := Vector.ofFn (fun k=>lCBCFFTMultiply r.1
    (lCBCFFTRead F.1 (lCBCNegIndex (2^n) k.val) 0))
  (B.map Prod.fst,F.2+r.2+lCBCFFTPacketCost B)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_inverse_correct (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (hTw : ∀ n k (hk : k<2^(n+1)),(tw n)[k]=lCBCFourierNegPhase (2^(n+1)) 1 k)
    (n : ℕ) (V : ℕ → ℂ) (k : ℕ) (hk : k<2^n) :
    (lCBCFFTInverse tw n V).1[k]=lCBCIDFTArray (2^n) V k := by
  letI : NeZero ((2:ℕ)^n) := ⟨by positivity⟩
  have hn := l_cbc_fft_neg_index_bound (M:=2^n) k
  simp only [lCBCFFTInverse,Vector.getElem_map,Vector.getElem_ofFn,lCBCFFTReciprocal,lCBCFFTMultiply]
  rw [l_cbc_fft_read_lt _ _ _ hn,l_cbc_fft_build_correct tw hTw n V _ hn,l_cbc_fft_idft_dft_neg]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_inverse_cost (tw : (n : ℕ) → Vector ℂ (2^(n+1))) (n : ℕ) (V : ℕ → ℂ) :
    (lCBCFFTInverse tw n V).2=2*n*2^n+1+2^n := by
  simp only [lCBCFFTInverse,lCBCFFTReciprocal,l_cbc_fft_build_cost]
  rw [l_cbc_fft_packet_cost_const (c:=1) (fun k : Fin (2^n)=>lCBCFFTMultiply (((2^n:ℕ):ℂ)⁻¹)
    (lCBCFFTRead (lCBCFFTBuild tw n V).1 (lCBCNegIndex (2^n) k.val) 0)) (fun _=>rfl),mul_one]

/- Actual pointwise multiply of both stored transforms. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTPointwise {N : ℕ} (A B : Vector ℂ N) : Vector (ℂ × ℕ) N :=
  Vector.ofFn (fun k=>lCBCFFTMultiply (A[k.val]'(k.isLt)) (B[k.val]'(k.isLt)))

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_pointwise_value {N : ℕ} (A B : Vector ℂ N) (k : ℕ) (hk : k<N) :
    (lCBCFFTPointwise A B)[k]=(A[k]*B[k],1) := by
  simp only [lCBCFFTPointwise,Vector.getElem_ofFn,lCBCFFTMultiply]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_pointwise_cost {N : ℕ} (A B : Vector ℂ N) :
    lCBCFFTPacketCost (lCBCFFTPointwise A B)=N := by
  unfold lCBCFFTPointwise
  rw [l_cbc_fft_packet_cost_const (c:=1) (fun k : Fin N=>lCBCFFTMultiply
    (A[k.val]'(k.isLt)) (B[k.val]'(k.isLt))) (fun _=>rfl),mul_one]

/- Materialized fold, one complex addition per output even when tail is zero. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTFoldPackets (L : ℕ) {M : ℕ} (X : Vector ℂ M) : Vector (ℂ × ℕ) L :=
  Vector.ofFn (fun b=>lCBCFFTAdd (lCBCFFTRead X b.val 0)
    (if b.val+L<M then lCBCFFTRead X (b.val+L) 0 else 0))

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_fold_packet_value {L M : ℕ} (X : Vector ℂ M) (b : ℕ) (hb : b<L) :
    ((lCBCFFTFoldPackets L X)[b]).1=lCBCFoldPadded L M (fun k=>lCBCFFTRead X k 0) b := by
  simp only [lCBCFFTFoldPackets,Vector.getElem_ofFn,lCBCFFTAdd,lCBCFoldPadded]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_fold_packet_cost (L : ℕ) {M : ℕ} (X : Vector ℂ M) :
    lCBCFFTPacketCost (lCBCFFTFoldPackets L X)=L := by
  unfold lCBCFFTFoldPackets
  rw [l_cbc_fft_packet_cost_const (c:=1) (fun k : Fin L=>lCBCFFTAdd (lCBCFFTRead X k.val 0)
    (if k.val+L<M then lCBCFFTRead X (k.val+L) 0 else 0)) (fun _=>rfl),mul_one]

/- The least exponent for a power-of-two padded length at least 2L-1. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTPadExponent (L : ℕ) : ℕ := Nat.clog 2 (2*L-1)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTPadLength (L : ℕ) : ℕ := 2^lCBCFFTPadExponent L

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_padding_minimal (L k : ℕ) :
    lCBCFFTPadExponent L≤k ↔ 2*L-1≤2^k := Nat.clog_le_iff_le_pow (by decide)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_padding_enough (L : ℕ) : 2*L-1≤lCBCFFTPadLength L :=
  Nat.le_pow_clog (by decide) _

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_padding_bound {L : ℕ} (hL : 0<L) : lCBCFFTPadLength L≤4*L := by
  by_cases h : 1<L
  · have hq : 1<2*L-1 := by omega
    have hn : 0<lCBCFFTPadExponent L := Nat.clog_pos (by decide) hq
    have hb : 2^(lCBCFFTPadExponent L-1)<2*L-1 :=
      Nat.pow_pred_clog_lt_self (by decide) hq
    unfold lCBCFFTPadLength
    rw [show lCBCFFTPadExponent L=(lCBCFFTPadExponent L-1)+1 by omega,pow_succ']
    omega
  · have h1 : L=1 := by omega
    subst L
    decide

/- Actual padded correlation pipeline, not a direct finite summation call:
two independent forward evaluations, one materialized pointwise product,
one actual inverse evaluation, one materialized length-L fold. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTCorrelateAt (tw : (n : ℕ) → Vector ℂ (2^(n+1))) (n L : ℕ) (V U : ℕ → ℝ) :
    Vector ℂ L × ℕ :=
  let A := lCBCZeroPad L (lCBCReverseArray L (fun a=>Complex.ofReal (V a)))
  let B := lCBCZeroPad L (fun a=>Complex.ofReal (U a))
  let X := lCBCFFTBuild tw n A
  let Y := lCBCFFTBuild tw n B
  let P := lCBCFFTPointwise X.1 Y.1
  let I := lCBCFFTInverse tw n (fun k=>lCBCFFTRead (P.map Prod.fst) k 0)
  let F := lCBCFFTFoldPackets L I.1
  (F.map Prod.fst,X.2+Y.2+lCBCFFTPacketCost P+I.2+lCBCFFTPacketCost F)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_correlate_at_correct (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (hTw : ∀ n k (hk : k<2^(n+1)),(tw n)[k]=lCBCFourierNegPhase (2^(n+1)) 1 k)
    (n L : ℕ) (hL : 0<L) (hM : 2*L-1≤2^n) (V U : ℕ → ℝ) (b : ℕ) (hb : b<L) :
    (lCBCFFTCorrelateAt tw n L V U).1[b]=Complex.ofReal (lCBCCyclicCorr L V U b) := by
  letI : NeZero L := ⟨hL.ne'⟩
  letI : NeZero ((2:ℕ)^n) := ⟨by positivity⟩
  let A := lCBCZeroPad L (lCBCReverseArray L (fun a=>Complex.ofReal (V a)))
  let B := lCBCZeroPad L (fun a=>Complex.ofReal (U a))
  let X := lCBCFFTBuild tw n A
  let Y := lCBCFFTBuild tw n B
  let P := lCBCFFTPointwise X.1 Y.1
  let I := lCBCFFTInverse tw n (fun k=>lCBCFFTRead (P.map Prod.fst) k 0)
  have hpref (k : ℕ) (hk : k<2^n) :
      lCBCFFTRead I.1 k 0=lCBCIDFTArray (2^n)
        (fun j=>lCBCDFTArray (2^n) A j*lCBCDFTArray (2^n) B j) k := by
    rw [l_cbc_fft_read_lt _ _ _ hk]
    change (lCBCFFTInverse tw n (fun j=>lCBCFFTRead (P.map Prod.fst) j 0)).1[k]=_
    rw [l_cbc_fft_inverse_correct tw hTw n _ k hk]
    unfold lCBCIDFTArray
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    change lCBCFFTRead (P.map Prod.fst) j 0*lCBCFourierPhase (2^n) j k=
      (lCBCDFTArray (2^n) A j*lCBCDFTArray (2^n) B j)*lCBCFourierPhase (2^n) j k
    rw [l_cbc_fft_read_lt _ _ _ hj',Vector.getElem_map]
    change (lCBCFFTPointwise X.1 Y.1)[j].1*lCBCFourierPhase (2^n) j k=_
    rw [l_cbc_fft_pointwise_value]
    change (lCBCFFTBuild tw n A).1[j]*(lCBCFFTBuild tw n B).1[j]*lCBCFourierPhase (2^n) j k=_
    rw [l_cbc_fft_build_correct tw hTw n A j hj',l_cbc_fft_build_correct tw hTw n B j hj']
  change ((lCBCFFTFoldPackets L I.1).map Prod.fst)[b]=_
  rw [Vector.getElem_map,l_cbc_fft_fold_packet_value,l_cbc_real_corr_folded_dft (M:=2^n) hM V U b hb]
  unfold lCBCFoldPadded
  have hbM : b<2^n := by omega
  change lCBCFFTRead I.1 b 0+(if b+L<2^n then lCBCFFTRead I.1 (b+L) 0 else 0)=
    lCBCIDFTArray (2^n) (fun j=>lCBCDFTArray (2^n) A j*lCBCDFTArray (2^n) B j) b+
      (if b+L<2^n then lCBCIDFTArray (2^n)
        (fun j=>lCBCDFTArray (2^n) A j*lCBCDFTArray (2^n) B j) (b+L) else 0)
  rw [hpref b hbM]
  by_cases h : b+L<2^n
  · simp only [if_pos h,hpref (b+L) h]
  · simp only [if_neg h]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_correlate_at_cost (tw : (n : ℕ) → Vector ℂ (2^(n+1))) (n L : ℕ) (V U : ℕ → ℝ) :
    (lCBCFFTCorrelateAt tw n L V U).2=6*n*2^n+2*2^n+L+1 := by
  simp only [lCBCFFTCorrelateAt,l_cbc_fft_build_cost,l_cbc_fft_pointwise_cost,
    l_cbc_fft_inverse_cost,l_cbc_fft_fold_packet_cost]
  ring

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTCorrelate (tw : (n : ℕ) → Vector ℂ (2^(n+1))) (L : ℕ) (V U : ℕ → ℝ) : Vector ℂ L × ℕ :=
  lCBCFFTCorrelateAt tw (lCBCFFTPadExponent L) L V U

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_correlate_correct (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (hTw : ∀ n k (hk : k<2^(n+1)),(tw n)[k]=lCBCFourierNegPhase (2^(n+1)) 1 k)
    (L : ℕ) (hL : 0<L) (V U : ℕ → ℝ) (b : ℕ) (hb : b<L) :
    (lCBCFFTCorrelate tw L V U).1[b]=Complex.ofReal (lCBCCyclicCorr L V U b) :=
  l_cbc_fft_correlate_at_correct tw hTw (lCBCFFTPadExponent L) L hL (l_cbc_fft_padding_enough L) V U b hb

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_correlate_cost (tw : (n : ℕ) → Vector ℂ (2^(n+1))) (L : ℕ) (V U : ℕ → ℝ) :
    (lCBCFFTCorrelate tw L V U).2=6*lCBCFFTPadExponent L*lCBCFFTPadLength L+2*lCBCFFTPadLength L+L+1 :=
  l_cbc_fft_correlate_at_cost tw (lCBCFFTPadExponent L) L V U

/- The actual U input's L subtractions are materialized and counted; the
precomputed index map rho supplies the nonzero residue numbering. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTInputU (L : ℕ) (ρ : ℕ → ℕ) (φ : ℕ → ℝ) : Vector (ℝ × ℕ) L :=
  Vector.ofFn (fun a=>lCBCFFTRealSub (φ (ρ a.val)) 1)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_input_u_value (L : ℕ) (ρ : ℕ → ℕ) (φ : ℕ → ℝ) (a : ℕ) (ha : a<L) :
    lCBCFFTRead ((lCBCFFTInputU L ρ φ).map Prod.fst) a 0=φ (ρ a)-1 := by
  simp only [l_cbc_fft_read_lt _ _ _ ha,Vector.getElem_map,lCBCFFTInputU,Vector.getElem_ofFn,lCBCFFTRealSub]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_input_u_cost (L : ℕ) (ρ : ℕ → ℕ) (φ : ℕ → ℝ) :
    lCBCFFTPacketCost (lCBCFFTInputU L ρ φ)=L := by
  unfold lCBCFFTInputU
  rw [l_cbc_fft_packet_cost_const (c:=1) (fun a : Fin L=>lCBCFFTRealSub (φ (ρ a.val)) 1)
    (fun _=>rfl),mul_one]

/- Final per-candidate affine normalization packet has an actual add and
multiply; scale and the zero-residue contribution are formed only once. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTNormalize (scale c z : ℂ) : ℂ × ℕ :=
  let a := lCBCFFTAdd c z
  let b := lCBCFFTMultiply scale a.1
  (b.1,a.2+b.2)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_normalize_value (scale c z : ℂ) : lCBCFFTNormalize scale c z=(scale*(c+z),2) := rfl

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTNormalizePackets {L : ℕ} (scale c : ℂ) (C : Vector ℂ L) : Vector (ℂ × ℕ) L :=
  Vector.ofFn (fun b=>lCBCFFTNormalize scale c (C[b.val]'(b.isLt)))

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_normalize_packet_value {L : ℕ} (scale c : ℂ) (C : Vector ℂ L) (b : ℕ) (hb : b<L) :
    (lCBCFFTNormalizePackets scale c C)[b]=(scale*(c+C[b]),2) := by
  simp only [lCBCFFTNormalizePackets,Vector.getElem_ofFn,l_cbc_fft_normalize_value]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_normalize_packet_cost {L : ℕ} (scale c : ℂ) (C : Vector ℂ L) :
    lCBCFFTPacketCost (lCBCFFTNormalizePackets scale c C)=2*L := by
  unfold lCBCFFTNormalizePackets
  rw [l_cbc_fft_packet_cost_const (c:=2) (fun k : Fin L=>lCBCFFTNormalize scale c (C[k.val]'(k.isLt)))
    (fun _=>rfl),mul_comm]

/- All p-1 candidate increments, from precomputed kernel/prefix samples and
precomputed root numbering. Exact arithmetic values and recorded operation
counts are returned together in one materialized vector plus total. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTPrimeCandidates (tw : (n : ℕ) → Vector ℂ (2^(n+1))) (p : ℕ)
    (ρ : ℕ → ℕ) (v φ : ℕ → ℝ) : Vector ℂ (p-1) × ℕ :=
  let L := p-1
  let U := lCBCFFTInputU L ρ φ
  let C := lCBCFFTCorrelate tw L (fun a=>v (ρ a)) (fun a=>lCBCFFTRead (U.map Prod.fst) a 0)
  let q := lCBCFFTRealSub (φ 0) 1
  let c := lCBCFFTMultiply (v 0:ℂ) (q.1:ℂ)
  let r := lCBCFFTReciprocal (p:ℂ)
  let D := lCBCFFTNormalizePackets r.1 c.1 C.1
  (D.map Prod.fst,lCBCFFTPacketCost U+C.2+q.2+c.2+r.2+lCBCFFTPacketCost D)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_prime_candidate_value (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (hTw : ∀ n k (hk : k<2^(n+1)),(tw n)[k]=lCBCFourierNegPhase (2^(n+1)) 1 k)
    (p : ℕ) (hp : 1<p) (ρ : ℕ → ℕ) (v φ : ℕ → ℝ) (b : ℕ) (hb : b<p-1) :
    (lCBCFFTPrimeCandidates tw p ρ v φ).1[b]=
      (p:ℂ)⁻¹*(Complex.ofReal (v 0*(φ 0-1))+
        Complex.ofReal (lCBCCyclicCorr (p-1) (fun a=>v (ρ a)) (fun a=>φ (ρ a)-1) b)) := by
  have hL : 0<p-1 := Nat.sub_pos_of_lt hp
  simp only [lCBCFFTPrimeCandidates,Vector.getElem_map,l_cbc_fft_normalize_packet_value,
    lCBCFFTReciprocal,lCBCFFTMultiply,lCBCFFTRealSub]
  rw [l_cbc_fft_correlate_correct tw hTw _ hL _ _ b hb,Complex.ofReal_mul]
  have hc : lCBCCyclicCorr (p-1) (fun a=>v (ρ a))
      (fun a=>lCBCFFTRead ((lCBCFFTInputU (p-1) ρ φ).map Prod.fst) a 0) b=
        lCBCCyclicCorr (p-1) (fun a=>v (ρ a)) (fun a=>φ (ρ a)-1) b := by
    unfold lCBCCyclicCorr
    apply Finset.sum_congr rfl
    intro a _
    change v (ρ a)*lCBCFFTRead ((lCBCFFTInputU (p-1) ρ φ).map Prod.fst) ((a+b)%(p-1)) 0=
      v (ρ a)*(φ (ρ ((a+b)%(p-1)))-1)
    rw [l_cbc_fft_input_u_value _ _ _ _ (Nat.mod_lt _ hL)]
  rw [hc]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_prime_candidate_native (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (hTw : ∀ n k (hk : k<2^(n+1)),(tw n)[k]=lCBCFourierNegPhase (2^(n+1)) 1 k)
    {d p : ℕ} {s γ : Fin (d+1) → ℝ} (hs : ∀ i,1/2<s i) (hw : ∀ i,0<γ i) (hp : p.Prime)
    (u : lFrequency d) (g : (ZMod p)ˣ) (hg : orderOf g=p-1) (b : ℕ) (hb : b<p-1) :
    (lCBCFFTPrimeCandidates tw p (lCBCResidue g)
      (lCBCPrefixArray (Fin.init s) (Fin.init γ) p u)
      (fun j=>lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((j:ℝ)/(p:ℝ)))).1[b]=
      Complex.ofReal (lCBCDelta s γ p u (lCBCResidue g b:ℤ)) := by
  let v := lCBCPrefixArray (Fin.init s) (Fin.init γ) p u
  let φ := fun j : ℕ=>lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((j:ℝ)/(p:ℝ))
  change (lCBCFFTPrimeCandidates tw p (lCBCResidue g) v φ).1[b]=_
  rw [l_cbc_fft_prime_candidate_value tw hTw p hp.one_lt (lCBCResidue g) v φ b hb]
  have h := l_cbc_native_correlation hs hw hp u g hg b
  have hr : (p:ℝ)*lCBCDelta s γ p u (lCBCResidue g b:ℤ)=
      v 0*(φ 0-1)+lCBCCyclicCorr (p-1) (fun a=>v (lCBCResidue g a))
        (fun a=>φ (lCBCResidue g a)-1) b := by
    simpa only [v,φ,lCBCCyclicV,lCBCCyclicU,Nat.cast_zero,zero_div] using h
  have hc := congrArg Complex.ofReal hr
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_add] at hc
  rw [Complex.ofReal_mul,←hc,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℂ)≠0),one_mul]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_prime_exact_cost (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (p : ℕ) (ρ : ℕ → ℕ) (v φ : ℕ → ℝ) :
    (lCBCFFTPrimeCandidates tw p ρ v φ).2=
      6*lCBCFFTPadExponent (p-1)*lCBCFFTPadLength (p-1)+2*lCBCFFTPadLength (p-1)+4*(p-1)+4 := by
  simp only [lCBCFFTPrimeCandidates,l_cbc_fft_input_u_cost,l_cbc_fft_correlate_cost,
    lCBCFFTRealSub,lCBCFFTMultiply,lCBCFFTReciprocal,l_cbc_fft_normalize_packet_cost]
  ring

/- Actual operation count from the evaluator, with the padded length bound;
no claim about machine time, memory, bit complexity, or obtaining constants. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_prime_cost_bound (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (p : ℕ) (hp : 1<p) (ρ : ℕ → ℕ) (v φ : ℕ → ℝ) :
    (lCBCFFTPrimeCandidates tw p ρ v φ).2≤40*p*(lCBCFFTPadExponent (p-1)+1) := by
  let n := lCBCFFTPadExponent (p-1)
  let M := lCBCFFTPadLength (p-1)
  have hm : M≤4*p := (l_cbc_fft_padding_bound (by omega : 0<p-1)).trans (by omega)
  rw [l_cbc_fft_prime_exact_cost]
  change 6*n*M+2*M+4*(p-1)+4≤40*p*(n+1)
  calc
    _ ≤ 6*n*(4*p)+2*(4*p)+4*p+4 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (6*n) hm)
        (Nat.mul_le_mul_left 2 hm)) (Nat.mul_le_mul_left 4 (Nat.sub_le p 1))) 4
    _ ≤ 6*n*(4*p)+2*(4*p)+4*p+4*p := by omega
    _ ≤ _ := by nlinarith

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_padding_log_bound (p : ℕ) (hp : 1<p) :
    (lCBCFFTPadExponent (p-1):ℝ)+1≤(4*Real.log (p:ℝ))/Real.log 2 := by
  let n := lCBCFFTPadExponent (p-1)
  have hm : (2:ℕ)^n≤4*p := (l_cbc_fft_padding_bound (by omega : 0<p-1)).trans (by omega)
  have hmR : (2:ℝ)^n≤4*(p:ℝ) := by exact_mod_cast hm
  have hpR : 0<(p:ℝ) := by positivity
  have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^n) hmR
  rw [Real.log_pow,Real.log_mul (by norm_num : (4:ℝ)≠0) hpR.ne'] at hlog
  have h4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have h2p : Real.log 2≤Real.log (p:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤p by omega))
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  change (n:ℝ)+1≤(4*Real.log (p:ℝ))/Real.log 2
  apply (le_div_iff₀ hl2).2
  rw [h4] at hlog
  linarith

/- True asymptotic operation count, with inputs allowed to vary arbitrarily
with p: the bound is for the actually returned evaluator cost. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_prime_cost_bigO (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (ρ : ℕ → ℕ → ℕ) (v φ : ℕ → ℕ → ℝ) :
    (fun p : ℕ=>((lCBCFFTPrimeCandidates tw p (ρ p) (v p) (φ p)).2:ℝ))
      =O[atTop] (fun p : ℕ=>(p:ℝ)*Real.log (p:ℝ)) := by
  apply Asymptotics.isBigO_iff.2
  refine ⟨160/Real.log 2,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with p hp
  have hp1 : 1<p := by omega
  have hpR : 0≤(p:ℝ) := Nat.cast_nonneg _
  have hlog : 0≤Real.log (p:ℝ) := Real.log_natCast_nonneg _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (mul_nonneg hpR hlog)]
  have hcost : ((lCBCFFTPrimeCandidates tw p (ρ p) (v p) (φ p)).2:ℝ)≤
      40*(p:ℝ)*((lCBCFFTPadExponent (p-1):ℝ)+1) := by
    exact_mod_cast l_cbc_fft_prime_cost_bound tw p hp1 (ρ p) (v p) (φ p)
  calc
    _ ≤ _ := hcost
    _ ≤ 40*(p:ℝ)*((4*Real.log (p:ℝ))/Real.log 2) :=
      mul_le_mul_of_nonneg_left (l_cbc_fft_padding_log_bound p hp1) (by positivity)
    _ = _ := by ring

end
end MathLibrary.ApproximationTheory.FastCBCFFTPipeline
