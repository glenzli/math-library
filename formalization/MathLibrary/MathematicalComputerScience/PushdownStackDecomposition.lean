import MathLibrary.MathematicalComputerScience.PushdownFromContextFree

/-!
# Finite pushdown runs and protected stack suffixes

The input component records exactly the letters consumed. A run that pops a
stack prefix can be framed by a protected suffix. Conversely, a run to the
empty stack splits at the first time that prefix has been popped.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u v w

variable {T : Type u} {Q : Type v} {Γ : Type w}

inductive PushdownMachine.StackRun (p : PushdownMachine T Q Γ) :
    Q → List Γ → List T → ℕ → Q → List Γ → Prop where
  | nil (q : Q) (stack : List Γ) : StackRun p q stack [] 0 q stack
  | step (rule : PushdownRule T Q Γ) (member : rule ∈ p.rules)
      {tail : List Γ} {word : List T} {count : ℕ} {finish : Q} {final : List Γ}
      (rest : StackRun p rule.nextState (rule.push ++ tail) word count finish final) :
      StackRun p rule.sourceState (rule.top :: tail) (rule.input.toList ++ word) (count + 1)
        finish final

variable {p : PushdownMachine T Q Γ}

namespace PushdownMachine.StackRun

theorem frame {q finish : Q} {source final : List Γ} {word : List T} {count : ℕ}
    (run : p.StackRun q source word count finish final) (suffix : List Γ) :
    p.StackRun q (source ++ suffix) word count finish (final ++ suffix) := by
  induction run with
  | nil q stack => exact .nil q (stack ++ suffix)
  | step rule member _ ih =>
    exact .step rule member (by simpa only [List.append_assoc] using ih)

theorem trans {q middle finish : Q} {source bridge final : List Γ}
    {first last : List T} {n m : ℕ}
    (front : p.StackRun q source first n middle bridge)
    (back : p.StackRun middle bridge last m finish final) :
    p.StackRun q source (first ++ last) (n + m) finish final := by
  induction front with
  | nil => simpa only [List.nil_append,Nat.zero_add] using back
  | step rule member _ ih =>
    simpa only [List.append_assoc,Nat.succ_add] using (StackRun.step rule member (ih back))

theorem toRun {q finish : Q} {source final : List Γ} {word : List T} {count : ℕ}
    (run : p.StackRun q source word count finish final) (unread : List T) :
    p.Run ⟨q,word ++ unread,source⟩ ⟨finish,unread,final⟩ := by
  induction run with
  | nil => exact .refl
  | @step rule member tail word _ _ _ _ ih =>
    rw [List.append_assoc]
    exact (Relation.ReflTransGen.single
      ⟨rule,member,word ++ unread,tail,rfl,rfl⟩).trans ih

theorem fromRun {source target : PushdownConfig T Q Γ} (run : p.Run source target) :
    ∃ word count, source.unread = word ++ target.unread ∧
      p.StackRun source.state source.stack word count target.state target.stack := by
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],0,rfl,.nil _ _⟩
  | head step _ ih =>
    obtain ⟨r,member,unread,tail,rfl,rfl⟩ := step
    obtain ⟨word,count,eq,suffix⟩ := ih
    exact ⟨r.input.toList ++ word,count + 1,
      (congrArg (fun rest => r.input.toList ++ rest) eq).trans (List.append_assoc _ _ _).symm,
      .step r member suffix⟩

theorem splitAtBottom {q finish : Q} {source final : List Γ} {word : List T} {count : ℕ}
    (run : p.StackRun q source word count finish final)
    (left right : List Γ) (initial : source = left ++ right) (empty : final = []) :
    ∃ middle first last n m, word = first ++ last ∧ count = n + m ∧
      p.StackRun q left first n middle [] ∧ p.StackRun middle right last m finish [] := by
  induction run generalizing left right with
  | nil q stack =>
    subst stack
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
    exact ⟨q,[],[],0,0,rfl,rfl,.nil _ _,.nil _ _⟩
  | @step rule member tail word count finish final rest ih =>
    cases left with
    | nil =>
      have back : p.StackRun rule.sourceState right (rule.input.toList ++ word) (count + 1)
          finish [] := by
        rw [← empty, ← List.nil_append right, ← initial]
        exact .step rule member rest
      exact ⟨rule.sourceState,[],_,0,_,rfl,(Nat.zero_add _).symm,.nil _ _,back⟩
    | cons top leftTail =>
      obtain ⟨topEq,tailEq⟩ := List.cons.inj initial
      subst tail
      subst top
      obtain ⟨middle,first,last,n,m,letters,counts,front,back⟩ :=
        ih (rule.push ++ leftTail) right (List.append_assoc _ _ _).symm empty
      exact ⟨middle,rule.input.toList ++ first,last,n + 1,m,
        (congrArg (fun rest => rule.input.toList ++ rest) letters).trans
          (List.append_assoc _ _ _).symm,
        by omega,.step rule member front,back⟩

/-- Explicit real run decomposition into successive single-symbol pops. -/
inductive Pops (p : PushdownMachine T Q Γ) :
    Q → List Γ → List T → ℕ → Q → Prop where
  | nil (q : Q) : Pops p q [] [] 0 q
  | cons {q middle finish : Q} {symbol : Γ} {tail : List Γ}
      {first rest : List T} {n m : ℕ}
      (pop : p.StackRun q [symbol] first n middle [])
      (other : Pops p middle tail rest m finish) :
      Pops p q (symbol :: tail) (first ++ rest) (n + m) finish

theorem toPops {start finish : Q} {stack : List Γ} {word : List T} {count : ℕ}
    (run : p.StackRun start stack word count finish []) : Pops p start stack word count finish := by
  induction stack generalizing start word count with
  | nil => cases run; exact .nil _
  | cons symbol rest ih =>
    obtain ⟨middle,first,last,n,m,rfl,rfl,pop,tail⟩ := run.splitAtBottom [symbol] rest rfl rfl
    exact .cons pop (ih tail)

theorem Pops.toStackRun {start finish : Q} {stack : List Γ} {word : List T} {count : ℕ}
    (pops : Pops p start stack word count finish) : p.StackRun start stack word count finish [] := by
  induction pops with
  | nil => exact .nil _ _
  | cons pop _ ih => exact (pop.frame _).trans ih

end PushdownMachine.StackRun

end MathLibrary.MathematicalComputerScience.ContextFree
