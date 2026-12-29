import MathLibrary.MathematicalComputerScience.ContextFreeNormalize
import MathLibrary.MathematicalComputerScience.ContextFreeCNFPumping

/-! Normalization transfers the pumping theorem to arbitrary finite grammars. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

/-- Math Workspace anchor: h-6fa159c6fa72727b (finite_context_free_pumps). -/
theorem finite_context_free_pumps {T : Type} [Finite T] (g : ContextFreeGrammar T) [Finite g.NT] :
    ∃ p : ℕ, CFLPumpsAt g.language p := by
  classical
  letI : Fintype g.NT := Fintype.ofFinite g.NT
  letI : Finite (normalizeToCNF g).NT := normalizeToCNF_finite
  letI : Fintype (normalizeToCNF g).NT := Fintype.ofFinite _
  refine ⟨2 ^ Fintype.card (normalizeToCNF g).NT,?_⟩
  rw [← normalizeToCNF_language (g := g)]
  exact cnf_context_free_pumps (g := normalizeToCNF g) normalizeToCNF_normal

def unarySquareLengths : Language Unit := {word | ∃ n : ℕ, word.length = n*n}

/-- Math Workspace anchor: h-7886a3970d810678 (unary_square_lengths_never_pump). -/
theorem unary_square_lengths_never_pump (p : ℕ) : ¬ CFLPumpsAt unarySquareLengths p := by
  intro pumping
  let w := List.replicate (p*p) ()
  have accepts : w ∈ unarySquareLengths := ⟨p,List.length_replicate⟩
  have long : p ≤ w.length := by
    change p ≤ (List.replicate (p*p) ()).length
    rw [List.length_replicate]
    exact Nat.le_mul_of_pos_right p pumping.1
  obtain ⟨u,v,x,y,z,cut,pumped⟩ := pumping.2 w accepts long
  obtain ⟨n,reads⟩ : ∃ n : ℕ, (u ++ word_power v 2 ++ x ++ word_power y 2 ++ z).length = n*n := pumped 2
  have twice (s : List Unit) : (word_power s 2).length = s.length + s.length := by
    rw [show (2 : ℕ) = 1+1 from rfl,word_power_succ,show (1 : ℕ) = 0+1 from rfl,
      word_power_succ,word_power_zero,List.nil_append,List.length_append]
  have original := congrArg List.length cut.splits
  simp only [w,List.length_replicate,List.length_append] at original
  have enlarged : n*n = p*p + (v++y).length := by
    simp only [List.length_append,twice] at reads ⊢
    omega
  have positive := cut.positiveRemoved
  have bound := cut.localBound
  have total : (v++y).length ≤ p := by
    simp only [List.length_append] at bound ⊢
    omega
  have next : p+1 ≤ n := by
    by_contra! smaller
    have product := Nat.mul_le_mul (show n ≤ p by omega) (show n ≤ p by omega)
    omega
  have product := Nat.mul_le_mul next next
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at product
  omega

/-- Math Workspace anchor: h-7886a3970d810678 (unary_square_language_not_generated). -/
theorem unary_square_language_not_generated (g : ContextFreeGrammar Unit) [Finite g.NT] :
    g.language ≠ unarySquareLengths := by
  intro equality
  obtain ⟨p,pumping⟩ := finite_context_free_pumps g
  rw [equality] at pumping
  exact unary_square_lengths_never_pump p pumping

end MathLibrary.MathematicalComputerScience.ContextFree
