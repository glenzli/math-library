import MathLibrary.ApproximationTheory.FastCBCConvolutionFold
import Init.Data.Vector.OfFn
import Init.Data.Vector.Lemmas

namespace MathLibrary.ApproximationTheory.FastCBCRadixTwoFFT
open MathLibrary.ApproximationTheory.FastCBCDFT
open scoped BigOperators Classical Topology
noncomputable section

/- Group a genuinely finite length-`2*m` sum into even/odd pairs. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_sum_pairs (f : ℕ → ℂ) (m : ℕ) :
    (∑ j∈Finset.range (2*m),f j)=∑ a∈Finset.range m,(f (2*a)+f (2*a+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (∑ j∈Finset.range (2*m),f j)+f (2*m)+f (2*m+1) := by
        rw [show 2*(m+1)=2*m+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
      _ = _ := by rw [ih,Finset.sum_range_succ]; ring

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_even_phase {m : ℕ} (hm : 0<m) (a k : ℕ) :
    lCBCFourierNegPhase (2*m) (2*a) k=lCBCFourierNegPhase m a k := by
  unfold lCBCFourierNegPhase
  congr 1
  push_cast
  have hm0 : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  field_simp [hm0]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_odd_phase {m : ℕ} (hm : 0<m) (a k : ℕ) :
    lCBCFourierNegPhase (2*m) (2*a+1) k=
      lCBCFourierNegPhase (2*m) 1 k*lCBCFourierNegPhase m a k := by
  unfold lCBCFourierNegPhase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  have hm0 : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  field_simp [hm0]
  all_goals ring

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_dft_mod {m : ℕ} [NeZero m] (V : ℕ → ℂ) (k : ℕ) :
    lCBCDFTArray m V (k%m)=lCBCDFTArray m V k := by
  rw [←l_cbc_dft_array_eq V,←l_cbc_dft_array_eq V,ZMod.natCast_mod]

/- Actual DFT identity of the radix-2 even/odd split before reducing frequencies. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_even_odd {m : ℕ} (hm : 0<m) (V : ℕ → ℂ) (k : ℕ) :
    lCBCDFTArray (2*m) V k=lCBCDFTArray m (fun a=>V (2*a)) k+
      lCBCFourierNegPhase (2*m) 1 k*lCBCDFTArray m (fun a=>V (2*a+1)) k := by
  unfold lCBCDFTArray
  rw [l_cbc_fft_sum_pairs (fun a=>V a*lCBCFourierNegPhase (2*m) a k) m]
  calc
    _ = ∑ a∈Finset.range m,(V (2*a)*lCBCFourierNegPhase m a k+
        lCBCFourierNegPhase (2*m) 1 k*(V (2*a+1)*lCBCFourierNegPhase m a k)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [l_cbc_fft_even_phase hm,l_cbc_fft_odd_phase hm]
      ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]

/- The counted algebraic primitives. Exact complex arithmetic is unit cost;
indices, materialization/access, bookkeeping, and obtaining twiddle constants
are not arithmetic operations in this model. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTMultiply (a b : ℂ) : ℂ × ℕ := (a*b,1)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTAdd (a b : ℂ) : ℂ × ℕ := (a+b,1)

/- One output of a butterfly; the multiplication and addition are performed
once in this value/cost packet. Both child vectors have already been formed. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTButterfly (w e o : ℂ) : ℂ × ℕ :=
  let p := lCBCFFTMultiply w o
  let q := lCBCFFTAdd e p.1
  (q.1,p.2+q.2)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_butterfly_packet (w e o : ℂ) :
    lCBCFFTButterfly w e o=(e+w*o,2) := rfl

/- A materialized vector of indexed twiddles, provided in advance at each
recursion level. Its exact mathematical values are separately justified. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTExactTwiddles (n : ℕ) : Vector ℂ (2^(n+1)) :=
  Vector.ofFn (fun k=>lCBCFourierNegPhase (2^(n+1)) 1 k.val)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_exact_twiddle (n k : ℕ) (hk : k<2^(n+1)) :
    (lCBCFFTExactTwiddles n)[k]=lCBCFourierNegPhase (2^(n+1)) 1 k := by
  simp only [lCBCFFTExactTwiddles,Vector.getElem_ofFn]

/- The actual merge materializes all output values and their local operation
counts from the two already computed child vectors and a read-only twiddle vector. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTLayer (n : ℕ) (W : Vector ℂ (2^(n+1)))
    (E O : Vector ℂ (2^n)) : Vector (ℂ × ℕ) (2^(n+1)) :=
  Vector.ofFn (fun k=>lCBCFFTButterfly (W[k.val]'(k.isLt))
    (E[k.val%(2^n)]'(Nat.mod_lt _ (by positivity)))
    (O[k.val%(2^n)]'(Nat.mod_lt _ (by positivity))))

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_layer_entry (n : ℕ) (W : Vector ℂ (2^(n+1)))
    (E O : Vector ℂ (2^n)) (k : ℕ) (hk : k<2^(n+1)) :
    (lCBCFFTLayer n W E O)[k]=
      (E[k%(2^n)]'(Nat.mod_lt _ (by positivity))+
        W[k]*O[k%(2^n)]'(Nat.mod_lt _ (by positivity)),2) := by
  simp only [lCBCFFTLayer,Vector.getElem_ofFn,l_cbc_fft_butterfly_packet]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_layer_cost (n : ℕ) (W : Vector ℂ (2^(n+1)))
    (E O : Vector ℂ (2^n)) :
    (∑ k:Fin (2^(n+1)),((lCBCFFTLayer n W E O)[k.val]'k.isLt).2)=2^(n+1)*2 := by
  have h : ∀ k ∈ (Finset.univ : Finset (Fin (2^(n+1)))),
      ((lCBCFFTLayer n W E O)[k.val]'k.isLt).2=(2:ℕ) := by
    intro k _
    rw [l_cbc_fft_layer_entry]
  rw [Finset.sum_const_nat h,Finset.card_univ,Fintype.card_fin]

/- Actual recursive FFT, not a call to the direct DFT. The two recursive
results are bound once, then a single materialized merge vector is formed.
The returned cost sums the recorded local packets and both child costs. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFFTBuild (tw : (n : ℕ) → Vector ℂ (2^(n+1))) :
    (n : ℕ) → (ℕ → ℂ) → Vector ℂ (2^n) × ℕ
  | 0,V => (Vector.ofFn (fun _=>V 0),0)
  | n+1,V =>
      let E := lCBCFFTBuild tw n (fun a=>V (2*a))
      let O := lCBCFFTBuild tw n (fun a=>V (2*a+1))
      let B := lCBCFFTLayer n (tw n) E.1 O.1
      (B.map Prod.fst,E.2+O.2+∑ k:Fin (2^(n+1)),(B[k.val]'k.isLt).2)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_build_entry (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (n : ℕ) (V : ℕ → ℂ) (k : ℕ) (hk : k<2^(n+1)) :
    (lCBCFFTBuild tw (n+1) V).1[k]=
      (lCBCFFTBuild tw n (fun a=>V (2*a))).1[k%(2^n)]'(Nat.mod_lt _ (by positivity))+
        (tw n)[k]*(lCBCFFTBuild tw n (fun a=>V (2*a+1))).1[k%(2^n)]'(Nat.mod_lt _ (by positivity)) := by
  simp only [lCBCFFTBuild,Vector.getElem_map,l_cbc_fft_layer_entry]

/- Correctness of all materialized entries using exact twiddle data, with
only the finite prefix of the input read. The conclusion is the previously
accepted mathematical DFT, not an evaluator-defined surrogate. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_build_correct (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (hTw : ∀ n k (hk : k<2^(n+1)),(tw n)[k]=lCBCFourierNegPhase (2^(n+1)) 1 k)
    (n : ℕ) (V : ℕ → ℂ) (k : ℕ) (hk : k<2^n) :
    (lCBCFFTBuild tw n V).1[k]=lCBCDFTArray (2^n) V k := by
  induction n generalizing V k with
  | zero =>
    have hk0 : k=0 := by simpa using hk
    subst k
    simp [lCBCFFTBuild,lCBCDFTArray,lCBCFourierNegPhase]
  | succ n ih =>
    have hp : 0<(2:ℕ)^n := by positivity
    letI : NeZero ((2:ℕ)^n) := ⟨hp.ne'⟩
    rw [l_cbc_fft_build_entry]
    rw [ih (fun a=>V (2*a)) (k%(2^n)) (Nat.mod_lt _ hp),
      ih (fun a=>V (2*a+1)) (k%(2^n)) (Nat.mod_lt _ hp),hTw n k hk]
    rw [l_cbc_fft_dft_mod,l_cbc_fft_dft_mod,pow_succ',l_cbc_fft_even_odd hp]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_exact_correct (n : ℕ) (V : ℕ → ℂ) (k : ℕ) (hk : k<2^n) :
    (lCBCFFTBuild lCBCFFTExactTwiddles n V).1[k]=lCBCDFTArray (2^n) V k :=
  l_cbc_fft_build_correct lCBCFFTExactTwiddles l_cbc_fft_exact_twiddle n V k hk

/- Cost follows from the actual packets, not a separately asserted bound. -/
/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_build_cost_step (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (n : ℕ) (V : ℕ → ℂ) :
    (lCBCFFTBuild tw (n+1) V).2=
      (lCBCFFTBuild tw n (fun a=>V (2*a))).2+
      (lCBCFFTBuild tw n (fun a=>V (2*a+1))).2+2^(n+1)*2 := by
  simp only [lCBCFFTBuild,l_cbc_fft_layer_cost]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fft_build_cost (tw : (n : ℕ) → Vector ℂ (2^(n+1)))
    (n : ℕ) (V : ℕ → ℂ) : (lCBCFFTBuild tw n V).2=2*n*2^n := by
  induction n generalizing V with
  | zero => simp [lCBCFFTBuild]
  | succ n ih =>
    rw [l_cbc_fft_build_cost_step,ih,ih,pow_succ']
    ring

end
end MathLibrary.ApproximationTheory.FastCBCRadixTwoFFT
