import MathLibrary.AnalyticCombinatorics.BoundedDyckFirstReturn
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Algebra.BigOperators.Intervals

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv PowerSeries DyckStep
open scoped Classical
noncomputable section

/-- Height-zero paths: exactly one empty path, no nonempty paths. Math Workspace anchor: h-07527f658ca07e7d -/
theorem boundedDyckCount_zero_cap (n : ℕ) :
    boundedDyckCount n 0=if n=0 then 1 else 0 := by
  cases n with
  | zero => simp [boundedDyckCount_zero]
  | succ n => simp [boundedDyckCount_height_zero_succ]

/-- The actual first-return recurrence at cap one has only its k=0 term. Math Workspace anchor: h-07527f658ca07e7d -/
theorem boundedDyckCount_one_cap (n : ℕ) : boundedDyckCount n 1=1 := by
  induction n with
  | zero => exact boundedDyckCount_zero 1
  | succ n ih =>
    rw [boundedDyckCount_succ]
    calc
      _ = boundedDyckCount 0 0*boundedDyckCount (n-0) 1 := by
        apply Finset.sum_eq_single 0
        · intro k _ hk
          rw [boundedDyckCount_zero_cap,if_neg hk,zero_mul]
        · simp
      _ = 1 := by rw [boundedDyckCount_zero,Nat.sub_zero,ih,mul_one]

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem boundedDyckCount_two_cap_sum (n : ℕ) :
    boundedDyckCount (n+1) 2=∑ k∈range (n+1),boundedDyckCount k 2 := by
  rw [boundedDyckCount_succ]
  simp only [boundedDyckCount_one_cap,one_mul]
  simpa only [Nat.add_sub_cancel] using
    (Finset.sum_range_reflect (fun k=>boundedDyckCount k 2) (n+1))

/-- Independently from the first-return count, not by composition cardinality. Math Workspace anchor: h-07527f658ca07e7d -/
theorem boundedDyckCount_two_cap_double (n : ℕ) :
    boundedDyckCount (n+2) 2=2*boundedDyckCount (n+1) 2 := by
  rw [show n+2=(n+1)+1 by omega,boundedDyckCount_two_cap_sum,Finset.sum_range_succ,
    ←boundedDyckCount_two_cap_sum n,two_mul]

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem boundedDyckCount_two_cap (n : ℕ) :
    boundedDyckCount (n+1) 2=2^n := by
  induction n with
  | zero => simp [boundedDyckCount_two_cap_sum,boundedDyckCount_zero]
  | succ n ih =>
    rw [show n+1+1=n+2 by omega,boundedDyckCount_two_cap_double,ih,pow_succ]
    exact Nat.mul_comm _ _

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem boundedDyckOGF_one_cap :
    boundedDyckOGF 1=(1-(PowerSeries.X : PowerSeries ℚ))⁻¹ := by
  rw [boundedDyckOGF_continuedFraction 0,boundedDyckOGF_height_zero,mul_one]

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem boundedDyckOGF_two_cap :
    boundedDyckOGF 2=(1-PowerSeries.X)*(1-2*PowerSeries.X)⁻¹ := by
  let x:PowerSeries ℚ:=PowerSeries.X
  let a:PowerSeries ℚ:=1-x
  let b:PowerSeries ℚ:=1-2*x
  have ha : a.constantCoeff≠0:=by
    unfold a x
    simp
  have hb : b.constantCoeff≠0:=by
    unfold b x
    simp
  have he1 : a*boundedDyckOGF 1=1:=by
    rw [boundedDyckOGF_one_cap]
    exact PowerSeries.mul_inv_cancel a ha
  have he2 : (1-x*boundedDyckOGF 1)*boundedDyckOGF 2=1:=by
    rw [boundedDyckOGF_continuedFraction 1]
    apply PowerSeries.mul_inv_cancel
    unfold x
    simp
  have hba : b=a*(1-x*boundedDyckOGF 1):=by
    calc
      b = a-x := by unfold a b; ring
      _ = a-x*(a*boundedDyckOGF 1) := by rw [he1,mul_one]
      _ = a*(1-x*boundedDyckOGF 1) := by ring
  have hg : b*boundedDyckOGF 2=a:=by
    rw [hba,mul_assoc,he2,mul_one]
  change boundedDyckOGF 2=a*b⁻¹
  calc
    _ = (b⁻¹*b)*boundedDyckOGF 2 := by rw [PowerSeries.inv_mul_cancel b hb,one_mul]
    _ = b⁻¹*a := by rw [mul_assoc,hg]
    _ = a*b⁻¹ := mul_comm _ _

/-- Actual alternating cap-one paths, formed by successive single
up-down excursions. Math Workspace anchor: h-07527f658ca07e7d -/
def capOneDyckWord : ℕ → DyckWord
  | 0 => 0
  | n+1 => (0 : DyckWord).nest+capOneDyckWord n

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem capOneDyckWord_length (n : ℕ) : (capOneDyckWord n).semilength=n := by
  induction n with
  | zero => exact DyckWord.semilength_zero
  | succ n ih => simp only [capOneDyckWord,DyckWord.semilength_add,
      DyckWord.semilength_nest,DyckWord.semilength_zero,ih]; omega

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem capOneDyckWord_cap (n : ℕ) : boundedDyckCap (capOneDyckWord n) 1 := by
  induction n with
  | zero => exact boundedDyckCap_zero_word 1
  | succ n ih =>
    apply (boundedDyckCap_add _ _ _).2
    exact ⟨(boundedDyckCap_nest _ 0).2 (boundedDyckCap_zero_word 0),ih⟩

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem capOneDyckWord_unique (p : DyckWord) (hp : boundedDyckCap p 1) :
    capOneDyckWord p.semilength=p := by
  have hcard:=boundedDyckCount_one_cap p.semilength
  unfold boundedDyckCount at hcard
  obtain ⟨w,hw⟩:=Fintype.card_eq_one_iff.mp hcard
  let a:BoundedDyckWord p.semilength 1:=⟨capOneDyckWord p.semilength,
    capOneDyckWord_length _,capOneDyckWord_cap _⟩
  let b:BoundedDyckWord p.semilength 1:=⟨p,rfl,hp⟩
  exact congrArg (fun z:BoundedDyckWord p.semilength 1=>z.val) ((hw a).trans (hw b).symm)

/-- Concatenate the actual excursions dictated by the positive block sizes. Math Workspace anchor: h-07527f658ca07e7d -/
def capTwoDyckFromBlocks : List ℕ → DyckWord
  | [] => 0
  | k::l => (capOneDyckWord (k-1)).nest+capTwoDyckFromBlocks l

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem capTwoDyckFromBlocks_cap (l : List ℕ) :
    boundedDyckCap (capTwoDyckFromBlocks l) 2 := by
  induction l with
  | nil => exact boundedDyckCap_zero_word 2
  | cons k l ih =>
    apply (boundedDyckCap_add _ _ _).2
    exact ⟨(boundedDyckCap_nest _ 1).2 (capOneDyckWord_cap _),ih⟩

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem capTwoDyckFromBlocks_length (l : List ℕ) (hp : ∀ k∈l,0<k) :
    (capTwoDyckFromBlocks l).semilength=l.sum := by
  induction l with
  | nil => exact DyckWord.semilength_zero
  | cons k l ih =>
    have hk:=hp k (by simp)
    have hh:=ih (fun j hj=>hp j (List.mem_cons_of_mem _ hj))
    simp only [capTwoDyckFromBlocks,DyckWord.semilength_add,DyckWord.semilength_nest,
      capOneDyckWord_length,hh,List.sum_cons]
    omega

/-- Read successive genuine first-return segments, using the semilength
as fuel. Each call removes a segment of strictly positive semilength. Math Workspace anchor: h-07527f658ca07e7d -/
def capTwoDyckBlocks : ℕ → DyckWord → List ℕ
  | 0,_ => []
  | m+1,p => if p=0 then [] else
      (p.insidePart.semilength+1)::capTwoDyckBlocks m p.outsidePart

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem capTwoDyckBlocks_valid (m : ℕ) (p : DyckWord) (hL : p.semilength≤m) :
    (∀ k∈capTwoDyckBlocks m p,0<k) ∧ (capTwoDyckBlocks m p).sum=p.semilength := by
  induction m generalizing p with
  | zero =>
    have h0 : p.semilength=0:=by omega
    simp [capTwoDyckBlocks,h0]
  | succ m ih =>
    by_cases hp:p=0
    · subst p
      simp [capTwoDyckBlocks,DyckWord.semilength_zero]
    · have hs:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
      have hh:=ih p.outsidePart (by omega)
      rw [capTwoDyckBlocks,if_neg hp]
      constructor
      · intro k hk
        rcases List.mem_cons.mp hk with h|h
        · omega
        · exact hh.1 k h
      · rw [List.sum_cons,hh.2]; omega

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem capTwoDyckBlocks_rebuild (m : ℕ) (p : DyckWord)
    (hL : p.semilength≤m) (hc : boundedDyckCap p 2) :
    capTwoDyckFromBlocks (capTwoDyckBlocks m p)=p := by
  induction m generalizing p with
  | zero =>
    have h0 : p.semilength=0:=by omega
    rw [(boundedDyck_semilength_zero p).1 h0]
    rfl
  | succ m ih =>
    by_cases hp:p=0
    · subst p; simp [capTwoDyckBlocks,capTwoDyckFromBlocks]
    · have hs:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
      have he:=DyckWord.nest_insidePart_add_outsidePart hp
      rw [←he,boundedDyckCap_add,boundedDyckCap_nest] at hc
      have hh:=ih p.outsidePart (by omega) hc.2
      rw [capTwoDyckBlocks,if_neg hp,capTwoDyckFromBlocks,Nat.add_sub_cancel,
        capOneDyckWord_unique _ hc.1,hh,he]

/-- Math Workspace anchor: h-07527f658ca07e7d -/
theorem capTwoDyckFromBlocks_read (l : List ℕ) (hp : ∀ k∈l,0<k)
    (m : ℕ) (hm : l.sum≤m) :
    capTwoDyckBlocks m (capTwoDyckFromBlocks l)=l := by
  induction l generalizing m with
  | nil => cases m <;> simp [capTwoDyckBlocks,capTwoDyckFromBlocks]
  | cons k l ih =>
    have hk:=hp k (by simp)
    have hp' : ∀ j∈l,0<j:=fun j hj=>hp j (List.mem_cons_of_mem _ hj)
    have hsum : k+l.sum≤m:=by simpa using hm
    cases m with
    | zero => omega
    | succ m =>
      let p:=capOneDyckWord (k-1)
      let q:=capTwoDyckFromBlocks l
      have hne:p.nest+q≠0:=by
        intro he
        have heL:=congrArg DyckWord.semilength he
        simp only [DyckWord.semilength_add,DyckWord.semilength_nest,DyckWord.semilength_zero] at heL
        omega
      have hh:=ih hp' m (by omega)
      change capTwoDyckBlocks (m+1) (p.nest+q)=k::l
      rw [capTwoDyckBlocks,if_neg hne,DyckWord.insidePart_add DyckWord.nest_ne_zero,
        DyckWord.insidePart_nest,DyckWord.outsidePart_add DyckWord.nest_ne_zero,
        DyckWord.outsidePart_nest,zero_add]
      have hlen : p.semilength+1=k:=by unfold p; rw [capOneDyckWord_length]; omega
      rw [hlen]
      exact congrArg (List.cons k) hh

/-- Actual cap-two Dyck words correspond bijectively to ordered positive
compositions, read at successive genuine returns to ground. Math Workspace anchor: h-07527f658ca07e7d -/
def boundedDyckTwoCompositionEquiv (n : ℕ) :
    BoundedDyckWord n 2 ≃ Composition n where
  toFun p:=by
    have hh:=capTwoDyckBlocks_valid n p.val (by rw [p.prop.1])
    exact ⟨capTwoDyckBlocks n p.val,fun hk=>hh.1 _ hk,hh.2.trans p.prop.1⟩
  invFun c:=⟨capTwoDyckFromBlocks c.blocks,
    (capTwoDyckFromBlocks_length _ (fun _ hk=>c.blocks_pos hk)).trans c.blocks_sum,
    capTwoDyckFromBlocks_cap _⟩
  left_inv p:=by
    apply Subtype.ext
    exact capTwoDyckBlocks_rebuild n p.val (by rw [p.prop.1]) p.prop.2
  right_inv c:=by
    apply Composition.ext
    exact capTwoDyckFromBlocks_read c.blocks (fun _ hk=>c.blocks_pos hk) n (by rw [c.blocks_sum])

/-- Direct independent cut-slot count, via Mathlib's genuine positive
composition/cut equivalence and its verified cardinal formula. Math Workspace anchor: h-07527f658ca07e7d -/
theorem boundedDyckCount_two_cap_direct (n : ℕ) :
    boundedDyckCount n 2=2^(n-1) := by
  unfold boundedDyckCount
  rw [Fintype.card_congr (boundedDyckTwoCompositionEquiv n),composition_card]

end
end MathLibrary.AnalyticCombinatorics
