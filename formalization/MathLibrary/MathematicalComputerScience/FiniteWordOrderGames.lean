import MathLibrary.MathematicalComputerScience.WordEhrenfeuchtFraisse
import MathLibrary.MathematicalComputerScience.PumpingLemma

/-!
# Winning on long finite orders and repeated words

After a first move, split at the chosen points. The two outer gaps can
be played independently for the remaining rounds and the chosen points
are matched to each other. An ordered sum expresses the same invariant
after each further move.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.WordEF

universe u

variable {α : Type u}

def PositionIso.refl (A : Positions α) : PositionIso A A where
  points := Equiv.refl _
  color _ := rfl
  before _ _ := Iff.rfl

def PositionIso.sum {A B C D : Positions α} (left : PositionIso A C) (right : PositionIso B D) :
    PositionIso (A.sum B) (C.sum D) where
  points := Equiv.sumCongr left.points right.points
  color
  | .inl a => left.color a
  | .inr b => right.color b
  before
  | .inl a, .inl b => left.before a b
  | .inl _, .inr _ => Iff.rfl
  | .inr _, .inl _ => Iff.rfl
  | .inr a, .inr b => right.before a b

def finiteOrder (n : ℕ) : Positions Unit where
  Point := Fin n
  before := (· < ·)
  color _ := ()

def wordPositions (word : List α) : Positions α where
  Point := Fin word.length
  before := (· < ·)
  color := word.get

def orderSumIso (n m : ℕ) :
    PositionIso ((finiteOrder n).sum (finiteOrder m)) (finiteOrder (n + m)) where
  points := finSumFinEquiv
  color _ := rfl
  before x y := by
    rcases x with a | a <;> rcases y with b | b
    · rfl
    · change True ↔ a.val < n + b.val
      exact iff_of_true trivial (by have bound := a.isLt; omega)
    · change False ↔ n + a.val < b.val
      exact iff_of_false not_false (by have bound := b.isLt; omega)
    · change a.val < b.val ↔ n + a.val < n + b.val
      omega

def orderResizeIso {n m : ℕ} (length : n = m) : PositionIso (finiteOrder n) (finiteOrder m) where
  points := finCongr length
  color _ := rfl
  before _ _ := Iff.rfl

def splitAtPointIso {n : ℕ} (p : Fin n) :
    PositionIso ((finiteOrder p.val).sum ((finiteOrder 1).sum (finiteOrder (n - (p.val + 1)))))
      (finiteOrder n) :=
  ((PositionIso.refl _).sum (orderSumIso _ _)).trans
    ((orderSumIso _ _).trans (orderResizeIso (by have bound := p.isLt; omega)))

theorem splitAtPointIso_center {n : ℕ} (p : Fin n) :
    (splitAtPointIso p).points (.inr (.inl (0 : Fin 1))) = p := by
  apply Fin.ext
  change p.val + 0 = p.val
  rfl

def threshold (rounds : ℕ) : ℕ := 2 ^ rounds - 1

/-- Math Workspace anchor: h-030775cd639cf2fb (threshold succ). -/
theorem threshold_succ (r : ℕ) : threshold (r + 1) = 2 * threshold r + 1 := by
  unfold threshold
  rw [pow_succ]
  have positive : 0 < 2 ^ r := pow_pos (by decide : 0 < (2 : ℕ)) _
  omega

def Gap (r n m : ℕ) : Prop := n = m ∨ (threshold r ≤ n ∧ threshold r ≤ m)

theorem Gap.symm {r n m : ℕ} : Gap r n m → Gap r m n :=
  fun h => h.elim (fun same => Or.inl same.symm) (fun long => Or.inr long.symm)

theorem gap_split {r n m : ℕ} (compatible : Gap (r + 1) n m) (p : Fin n) :
    ∃ q : Fin m, Gap r p.val q.val ∧ Gap r (n - (p.val + 1)) (m - (q.val + 1)) := by
  rcases compatible with equal | ⟨longN, longM⟩
  · subst m
    exact ⟨p, Or.inl rfl, Or.inl rfl⟩
  · rw [threshold_succ] at longN longM
    have beforeEnd := p.isLt
    by_cases leftShort : p.val < threshold r
    · have fits : p.val < m := by omega
      have leftN : threshold r ≤ n - (p.val + 1) := by omega
      have leftM : threshold r ≤ m - (p.val + 1) := by omega
      exact ⟨⟨p.val, fits⟩, Or.inl rfl, Or.inr ⟨leftN, leftM⟩⟩
    · by_cases rightShort : n - (p.val + 1) < threshold r
      · let right := n - (p.val + 1)
        have fits : m - (right + 1) < m := by dsimp [right]; omega
        have longLeft : threshold r ≤ m - (right + 1) := by dsimp [right]; omega
        have sameRight : n - (p.val + 1) = m - (m - (right + 1) + 1) := by dsimp [right]; omega
        exact ⟨⟨m - (right + 1), fits⟩, Or.inr ⟨by omega, longLeft⟩, Or.inl sameRight⟩
      · have fits : threshold r < m := by omega
        have longN' : threshold r ≤ n - (p.val + 1) := by omega
        have longM' : threshold r ≤ m - (threshold r + 1) := by omega
        exact ⟨⟨threshold r, fits⟩, Or.inr ⟨by omega, le_rfl⟩, Or.inr ⟨longN', longM'⟩⟩

theorem split_order_answer {r n m : ℕ} (p : Fin n) (q : Fin m)
    (left : Wins r (empty (A := finiteOrder p.val) (B := finiteOrder q.val)))
    (right : Wins r (empty (A := finiteOrder (n - (p.val + 1))) (B := finiteOrder (m - (q.val + 1))))) :
    Wins r (withPair (empty (A := finiteOrder n) (B := finiteOrder m)) p q) := by
  have strategy := left.sum ((diagonal_wins (finiteOrder 1) r).sum right)
  let source := splitAtPointIso p
  let target := splitAtPointIso q
  apply (strategy.transport source.symm target.symm).subpair
  intro a b h
  rcases h with ⟨leftMatch, rightMatch⟩ | impossible
  · have sourcePoint : source.points.symm p = .inr (.inl (0 : Fin 1)) :=
      source.points.symm_apply_eq.mpr (splitAtPointIso_center p).symm
    have targetPoint : target.points.symm q = .inr (.inl (0 : Fin 1)) :=
      target.points.symm_apply_eq.mpr (splitAtPointIso_center q).symm
    change sumPairing empty (sumPairing (fun a b : Fin 1 => a = b) empty)
      (source.points.symm a) (target.points.symm b)
    rw [leftMatch, rightMatch, sourcePoint, targetPoint]
    rfl
  · exact impossible.elim

/-- Math Workspace anchor: h-030775cd639cf2fb (long orders win). -/
theorem long_orders_win (r : ℕ) {n m : ℕ} (compatible : Gap r n m) :
    Wins r (empty (A := finiteOrder n) (B := finiteOrder m)) := by
  have noPairs (a b : ℕ) : Agreement (empty (A := finiteOrder a) (B := finiteOrder b)) :=
    ⟨fun h => h.elim, fun h _ => h.elim, fun h _ => h.elim⟩
  induction r generalizing n m with
  | zero => exact noPairs n m
  | succ r ih =>
    refine ⟨noPairs _ _, ?_, ?_⟩
    · intro p
      obtain ⟨q, left, right⟩ := gap_split compatible p
      exact ⟨q, split_order_answer p q (ih left) (ih right)⟩
    · intro q
      obtain ⟨p, left, right⟩ := gap_split compatible.symm q
      exact ⟨p, split_order_answer p q (ih left.symm) (ih right.symm)⟩

def concatIso (u v : List α) : PositionIso ((wordPositions u).sum (wordPositions v)) (wordPositions (u ++ v)) where
  points := finSumFinEquiv.trans (finCongr List.length_append.symm)
  color
  | .inl index => by
    change u.get index = (u ++ v)[index.val]
    rw [List.getElem_append_left index.isLt]
    rfl
  | .inr index => by
    change v.get index = (u ++ v)[u.length + index.val]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    exact congrArg v.get (Fin.ext (Nat.add_sub_cancel_left _ _).symm)
  before p q := by
    rcases p with a | a <;> rcases q with b | b
    · rfl
    · change True ↔ a.val < u.length + b.val
      exact iff_of_true trivial (by have bound := a.isLt; omega)
    · change False ↔ u.length + a.val < b.val
      exact iff_of_false not_false (by have bound := b.isLt; omega)
    · change a.val < b.val ↔ u.length + a.val < u.length + b.val
      omega

theorem wordRepeat_getElem (w : List α) (n : ℕ) (block : Fin n) (offset : Fin w.length) :
    (word_power w n)[offset.val + w.length * block.val]'(by
      rw [length_word_power]
      exact (finProdFinEquiv (block, offset)).isLt) = w.get offset := by
  induction n with
  | zero => exact block.elim0
  | succ n ih =>
    simp only [word_power_succ_left, List.getElem_append]
    by_cases first : block.val = 0
    · have index : offset.val + w.length * block.val = offset.val := by simp [first]
      rw [dif_pos (by rw [index]; exact offset.isLt)]
      exact congrArg w.get (Fin.ext index)
    · have positive : 0 < block.val := Nat.pos_of_ne_zero first
      let prev : Fin n := ⟨block.val - 1, by have bound := block.isLt; omega⟩
      have shift : offset.val + w.length * block.val = w.length + (offset.val + w.length * prev.val) := by
        have prevSucc : block.val = prev.val + 1 := by dsimp [prev]; omega
        calc
          _ = offset.val + w.length * (prev.val + 1) := by rw [← prevSucc]
          _ = _ := by rw [Nat.mul_succ]; omega
      rw [dif_neg (by omega)]
      have sub : offset.val + w.length * block.val - w.length = offset.val + w.length * prev.val := by omega
      exact (congrArg (word_power w n).get (Fin.ext sub)).trans (ih prev)

def repeatIso (w : List α) (n : ℕ) :
    PositionIso ((finiteOrder n).copies (wordPositions w)) (wordPositions (word_power w n)) where
  points := finProdFinEquiv.trans (finCongr (length_word_power w n).symm)
  color := fun ⟨block, offset⟩ => (wordRepeat_getElem w n block offset).symm
  before x y := by
    change (x.1.val < y.1.val ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)) ↔
      x.2.val + w.length * x.1.val < y.2.val + w.length * y.1.val
    have earlier (a b : Fin n × Fin w.length) (less : a.1.val < b.1.val) :
        a.2.val + w.length * a.1.val < b.2.val + w.length * b.1.val := by
      have within := a.2.isLt
      have distance := Nat.mul_le_mul_left w.length (Nat.succ_le_of_lt less)
      rw [Nat.mul_succ] at distance
      omega
    constructor
    · rintro (less | ⟨same, within⟩)
      · exact earlier x y less
      · have index := congrArg Fin.val same
        rw [index]
        omega
    · intro less
      rcases lt_trichotomy x.1.val y.1.val with forward | same | backward
      · exact Or.inl forward
      · exact Or.inr ⟨Fin.ext same, by rw [same] at less; omega⟩
      · exact (Nat.lt_asymm less (earlier y x backward)).elim

/-- Math Workspace anchor: h-3dcc33e4bb16ff79 (repeated word game). -/
theorem repeated_word_game (r m : ℕ) (x u y : List α) (large : threshold r ≤ m) :
    Wins r (empty
      (A := wordPositions (x ++ word_power u m ++ y))
      (B := wordPositions (x ++ word_power u (m + 1) ++ y))) := by
  have blocks := (long_orders_win r (Or.inr ⟨large, large.trans (Nat.le_succ _)⟩)).copies (wordPositions u)
  have withEnds := ((diagonal_wins (wordPositions x) r).sum blocks).sum (diagonal_wins (wordPositions y) r)
  let leftIso := (((PositionIso.refl _).sum (repeatIso u m)).trans (concatIso x (word_power u m))).sum
    (PositionIso.refl (wordPositions y))
  let rightIso := (((PositionIso.refl _).sum (repeatIso u (m + 1))).trans (concatIso x (word_power u (m + 1)))).sum
    (PositionIso.refl (wordPositions y))
  exact (withEnds.transport (leftIso.trans (concatIso _ _)).symm
    (rightIso.trans (concatIso _ _)).symm).subpair (fun _ _ => False.elim)

end MathLibrary.MathematicalComputerScience.WordEF
