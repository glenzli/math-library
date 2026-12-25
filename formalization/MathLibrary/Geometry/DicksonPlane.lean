import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

namespace MathLibrary.Geometry.Dickson

/-- The coordinate field with elements `a + b i` and `i² = -1`. -/
abbrev K := QuadraticAlgebra (ZMod 3) (-1) 0

instance instFintypeK : Fintype K := Fintype.ofEquiv (ZMod 3 × ZMod 3)
  (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0).symm

private theorem no_quadratic_root : ∀ x : ZMod 3, x ^ 2 ≠ -1 + 0 * x := by decide

instance instQuadraticNoRoot : Fact (∀ x : ZMod 3, x ^ 2 ≠ -1 + 0 * x) := ⟨no_quadratic_root⟩

/-- The generator of the quadratic field used in the coordinates. -/
def imaginary : K := ⟨0, 1⟩

/-- The conjugate slopes have nonzero real and imaginary coordinates. -/
def usesConjugate (m : K) : Prop := m.re ≠ 0 ∧ m.im ≠ 0

instance instDecidableUsesConjugate (m : K) : Decidable (usesConjugate m) :=
  inferInstanceAs (Decidable (m.re ≠ 0 ∧ m.im ≠ 0))

/-- The coordinate test selects exactly the nonzero nonsquare coefficients. -/
theorem usesConjugate_iff : ∀ m : K,
    usesConjugate m ↔ m ≠ 0 ∧ ¬ ∃ x : K, x * x = m := by decide

/-- The additive map used as the slope of the graph line with coefficient `m`. -/
def slope (m : K) : K →+ K where
  toFun x := if usesConjugate m then m * star x else m * x
  map_zero' := by split <;> simp
  map_add' x y := by split <;> simp [mul_add]

/-- Ordinary multiplication gives the comparison family of graph directions. -/
def ordinarySlope (m : K) : K →+ K where
  toFun x := m * x
  map_zero' := mul_zero m
  map_add' x y := mul_add m x y

private theorem distinct_slope_values : ∀ (m n x : K),
    m ≠ n → x ≠ 0 → slope m x ≠ slope n x := by decide

/-- At every nonzero horizontal displacement all nine graph slopes give distinct
vertical displacements, hence give all nine. -/
theorem slope_at_bijective (x : K) (hx : x ≠ 0) :
    Function.Bijective (fun m : K => slope m x) := by
  apply Finite.injective_iff_bijective.mp
  intro m n h
  by_contra hmn
  exact distinct_slope_values m n x hmn hx h

/-- The difference between distinct slope operators is bijective. -/
theorem slope_difference_bijective {m n : K} (hmn : m ≠ n) :
    Function.Bijective (fun x : K => slope m x - slope n x) := by
  let d : K →+ K := slope m - slope n
  change Function.Bijective d
  apply Finite.injective_iff_bijective.mp
  intro x y he
  by_contra hxy
  have hval : d (x - y) = 0 := by rw [map_sub, he, sub_self]
  exact distinct_slope_values m n (x - y) hmn (sub_ne_zero.mpr hxy) (sub_eq_zero.mp hval)

/-- A direction is either vertical or indexed by a graph coefficient. -/
abbrev Direction := Option K

abbrev AffinePoint := K × K
abbrev AffineLine := Direction × K

/-- A vertical affine line with the specified horizontal coordinate. -/
def vertical (x : K) : AffineLine := (none, x)

/-- A graph affine line with the specified direction and intercept. -/
def graph (m b : K) : AffineLine := (some m, b)

/-- Incidence in the graph model, with a selectable family of slopes. -/
def affineIncidence (F : K → K →+ K) (p : AffinePoint) (l : AffineLine) : Prop :=
  match l.1 with
  | none => p.1 = l.2
  | some m => F m p.1 + l.2 = p.2

instance instDecidableAffineIncidence (F : K → K →+ K) (p : AffinePoint) (l : AffineLine) :
    Decidable (affineIncidence F p l) := by
  unfold affineIncidence
  split <;> infer_instance

/-- There is exactly one line of the given direction through the point. -/
theorem line_in_direction (F : K → K →+ K) (p : AffinePoint) (d : Direction) :
    ∃! l : AffineLine, affineIncidence F p l ∧ l.1 = d := by
  cases d with
  | none =>
    refine ⟨vertical p.1, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨d, b⟩ ⟨hp, rfl⟩
    exact Prod.ext rfl hp.symm
  | some m =>
    refine ⟨graph m (p.2 - F m p.1), ⟨?_, rfl⟩, ?_⟩
    · change F m p.1 + (p.2 - F m p.1) = p.2
      abel
    · rintro ⟨d, b⟩ ⟨hp, rfl⟩
      change F m p.1 + b = p.2 at hp
      refine Prod.ext ?_ ?_
      · rfl
      change b = p.2 - F m p.1
      rw [← hp]
      abel

/-- Point–point incidence follows from bijectivity of evaluation at every
nonzero horizontal displacement. The same proof applies to ordinary slopes. -/
theorem affine_join (F : K → K →+ K)
    (heval : ∀ x : K, x ≠ 0 → Function.Bijective (fun m : K => F m x))
    {p q : AffinePoint} (hpq : p ≠ q) :
    ∃! l : AffineLine, affineIncidence F p l ∧ affineIncidence F q l := by
  by_cases hx : p.1 = q.1
  · refine ⟨vertical p.1, ⟨rfl, hx.symm⟩, ?_⟩
    rintro ⟨d, b⟩ ⟨hp, hq⟩
    cases d with
    | none => exact Prod.ext rfl hp.symm
    | some m =>
      change F m p.1 + b = p.2 at hp
      change F m q.1 + b = q.2 at hq
      rw [hx] at hp
      exact (hpq (Prod.ext hx (hp.symm.trans hq))).elim
  · have hu : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    obtain ⟨m, hm⟩ := (heval (q.1 - p.1) hu).2 (q.2 - p.2)
    change F m (q.1 - p.1) = q.2 - p.2 at hm
    have hm' : F m q.1 - F m p.1 = q.2 - p.2 := by simpa only [map_sub] using hm
    have hb : p.2 - F m p.1 = q.2 - F m q.1 := by
      calc
        p.2 - F m p.1 = q.2 - F m p.1 - (q.2 - p.2) := by abel
        _ = q.2 - F m p.1 - (F m q.1 - F m p.1) := by rw [hm']
        _ = q.2 - F m q.1 := by abel
    refine ⟨graph m (p.2 - F m p.1), ⟨?_, ?_⟩, ?_⟩
    · change F m p.1 + (p.2 - F m p.1) = p.2
      abel
    · change F m q.1 + (p.2 - F m p.1) = q.2
      rw [hb]
      abel
    · rintro ⟨d, b⟩ ⟨hp, hq⟩
      cases d with
      | none => exact (hx (hp.trans hq.symm)).elim
      | some n =>
        change F n p.1 + b = p.2 at hp
        change F n q.1 + b = q.2 at hq
        have hn : F n (q.1 - p.1) = q.2 - p.2 := by
          rw [map_sub, ← hq, ← hp]
          abel
        have hnm : n = m := (heval (q.1 - p.1) hu).1 (hn.trans hm.symm)
        subst n
        refine Prod.ext ?_ ?_
        · rfl
        change b = p.2 - F m p.1
        rw [← hp]
        abel

private theorem ordinary_slope_at_bijective (x : K) (hx : x ≠ 0) :
    Function.Bijective (fun m : K => ordinarySlope m x) := by
  apply Finite.injective_iff_bijective.mp
  intro m n h
  exact mul_right_cancel₀ hx h

/-- Affine lines of distinct directions have a unique finite intersection. -/
theorem distinct_directions_meet {l l' : AffineLine} (h : l.1 ≠ l'.1) :
    ∃! p : AffinePoint, affineIncidence slope p l ∧ affineIncidence slope p l' := by
  rcases l with ⟨d, b⟩
  rcases l' with ⟨d', b'⟩
  cases d with
  | none =>
    cases d' with
    | none => exact (h rfl).elim
    | some n =>
      refine ⟨(b, slope n b + b'), ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change x = b at hx
      subst x
      exact Prod.ext rfl hy.symm
  | some m =>
    cases d' with
    | none =>
      refine ⟨(b', slope m b' + b), ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hy, hx⟩
      change x = b' at hx
      subst x
      exact Prod.ext rfl hy.symm
    | some n =>
      have hmn : m ≠ n := fun hmn => h (congrArg some hmn)
      obtain ⟨x, hx⟩ := (slope_difference_bijective hmn).2 (b' - b)
      change slope m x - slope n x = b' - b at hx
      have he : slope m x + b = slope n x + b' := by
        calc
          slope m x + b = (slope m x - slope n x) + (slope n x + b) := by abel
          _ = slope n x + b' := by rw [hx]; abel
      refine ⟨(x, slope m x + b), ⟨rfl, he.symm⟩, ?_⟩
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      change slope m u + b = v at hu
      change slope n u + b' = v at hv
      have hd : slope m u - slope n u = b' - b := by
        calc
          slope m u - slope n u =
              (slope m u + b) - (slope n u + b') + (b' - b) := by abel
          _ = b' - b := by rw [hu, hv, sub_self, zero_add]
      have hux : u = x := (slope_difference_bijective hmn).1 (hd.trans hx.symm)
      subst u
      exact Prod.ext rfl hu.symm

/-- In the completion, the finite points are joined by one point per direction. -/
abbrev Point := AffinePoint ⊕ Direction

/-- The completion adds the line at infinity to the labeled affine lines. -/
abbrev Line := Option AffineLine

/-- A completed graph or vertical line contains its corresponding direction
point; the line at infinity contains just the direction points. -/
def incident : Point → Line → Prop
  | .inl p, some l => affineIncidence slope p l
  | .inl _, none => False
  | .inr d, some l => l.1 = d
  | .inr _, none => True

instance instDecidableIncident (p : Point) (l : Line) : Decidable (incident p l) := by
  cases p <;> cases l <;> unfold incident <;> infer_instance

/-- The completed model has 91 points and 91 lines. -/
theorem completion_cardinalities : Fintype.card Point = 91 ∧ Fintype.card Line = 91 := by decide

private theorem join_finite_direction (p : AffinePoint) (d : Direction) :
    ∃! l : Line, incident (.inl p) l ∧ incident (.inr d) l := by
  obtain ⟨l, hl, huniq⟩ := line_in_direction slope p d
  refine ⟨some l, hl, ?_⟩
  rintro (_ | l') h
  · exact h.1.elim
  · exact congrArg some (huniq l' h)

/-- Any two distinct completed points determine a unique line. -/
theorem points_join {p q : Point} (hpq : p ≠ q) :
    ∃! l : Line, incident p l ∧ incident q l := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      have hn : p ≠ q := fun hp => hpq (congrArg Sum.inl hp)
      obtain ⟨l, hl, huniq⟩ := affine_join slope slope_at_bijective hn
      refine ⟨some l, hl, ?_⟩
      rintro (_ | l') h
      · exact h.1.elim
      · exact congrArg some (huniq l' h)
    | inr d => exact join_finite_direction p d
  | inr d =>
    cases q with
    | inl q => simpa only [and_comm] using (join_finite_direction q d)
    | inr d' =>
      refine ⟨none, ⟨trivial, trivial⟩, ?_⟩
      rintro (_ | l) h
      · rfl
      · exact (hpq (congrArg Sum.inr (h.1.symm.trans h.2))).elim

private theorem meet_at_infinity (l : AffineLine) :
    ∃! p : Point, incident p (some l) ∧ incident p none := by
  refine ⟨Sum.inr l.1, ⟨rfl, trivial⟩, ?_⟩
  rintro (p | d) h
  · exact h.2.elim
  · exact congrArg Sum.inr h.1.symm

private theorem parallel_no_finite_meet {l l' : AffineLine} {p : AffinePoint}
    (hd : l.1 = l'.1) (hl : affineIncidence slope p l)
    (hl' : affineIncidence slope p l') : l = l' := by
  rcases l with ⟨d, b⟩
  rcases l' with ⟨d', b'⟩
  change d = d' at hd
  subst d'
  cases d with
  | none => exact Prod.ext rfl (hl.symm.trans hl')
  | some m =>
    change slope m p.1 + b = p.2 at hl
    change slope m p.1 + b' = p.2 at hl'
    exact Prod.ext rfl (add_left_cancel (hl.trans hl'.symm))

/-- Any two distinct completed lines have a unique point of intersection. -/
theorem lines_meet {l l' : Line} (hll' : l ≠ l') :
    ∃! p : Point, incident p l ∧ incident p l' := by
  cases l with
  | none =>
    cases l' with
    | none => exact (hll' rfl).elim
    | some l' => simpa only [and_comm] using meet_at_infinity l'
  | some l =>
    cases l' with
    | none => exact meet_at_infinity l
    | some l' =>
      by_cases hd : l.1 = l'.1
      · refine ⟨.inr l.1, ⟨rfl, hd.symm⟩, ?_⟩
        rintro (p | d) h
        · exact (hll' (congrArg some (parallel_no_finite_meet hd h.1 h.2))).elim
        · exact congrArg Sum.inr h.1.symm
      · obtain ⟨p, hp, huniq⟩ := distinct_directions_meet hd
        refine ⟨.inl p, hp, ?_⟩
        rintro (q | d) h
        · exact congrArg Sum.inl (huniq q h)
        · exact (hd (h.1.trans h.2.symm)).elim

/-- The included affine point with the specified coordinates. -/
def finitePoint (x y : K) : Point := .inl (x, y)

/-- The four corners of the unit square, considered as finite points. -/
def squareVertex : Fin 4 → Point
  | 0 => finitePoint 0 0
  | 1 => finitePoint 0 1
  | 2 => finitePoint 1 0
  | _ => finitePoint 1 1

/-- The four corners are distinct and no three are collinear. -/
theorem quadrangle :
    (∀ i j, squareVertex i = squareVertex j → i = j) ∧
    (∀ (l : Line) (i j k : Fin 4), i ≠ j → i ≠ k → j ≠ k →
      ¬(incident (squareVertex i) l ∧ incident (squareVertex j) l ∧ incident (squareVertex k) l)) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Every completed line contains precisely ten points, including the line at infinity. -/
theorem completion_line_size : ∀ l : Line,
    (Finset.univ.filter (fun p : Point => incident p l)).card = 10 := by decide

/-- The three vertices of the first triangle in the explicit counterexample. -/
def firstVertex : Fin 3 → Point
  | 0 => finitePoint 1 0
  | 1 => finitePoint 0 1
  | _ => finitePoint 1 1

/-- The corresponding vertices of the second triangle. -/
def secondVertex : Fin 3 → Point
  | 0 => finitePoint (-1) 0
  | 1 => finitePoint 0 imaginary
  | _ => finitePoint (1 + imaginary) (1 + imaginary)

/-- The lines joining corresponding vertices, ordered by vertex. -/
def centerLine : Fin 3 → Line
  | 0 => some (graph 0 0)
  | 1 => some (vertical 0)
  | _ => some (graph 1 0)

/-- Edges of the first triangle, ordered as 12, 13, 23. -/
def firstEdge : Fin 3 → Line
  | 0 => some (graph (-1) 1)
  | 1 => some (vertical 1)
  | _ => some (graph 0 1)

/-- Edges of the second triangle, ordered as 12, 13, 23. -/
def secondEdge : Fin 3 → Line
  | 0 => some (graph imaginary imaginary)
  | 1 => some (graph (-imaginary) (-imaginary))
  | _ => some (graph (-(1 + imaginary)) imaginary)

/-- The three corresponding edge intersections, ordered as 12, 13, 23. -/
def edgePoint : Fin 3 → Point
  | 0 => finitePoint (-imaginary) (1 + imaginary)
  | 1 => finitePoint 1 imaginary
  | _ => finitePoint (-imaginary) 1

/-- The two endpoints associated with each entry in the edge table. -/
def endpointPair : Fin 3 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (0, 2)
  | _ => (1, 2)

/-- The explicit triangles are perspective from the origin and have no
perspectivity axis. The incidence axioms make each exhibited intersection unique. -/
theorem non_desargues_configuration :
    (∀ i, firstVertex i ≠ secondVertex i ∧ finitePoint 0 0 ≠ firstVertex i ∧
      finitePoint 0 0 ≠ secondVertex i ∧ incident (finitePoint 0 0) (centerLine i) ∧
      incident (firstVertex i) (centerLine i) ∧ incident (secondVertex i) (centerLine i)) ∧
    (∀ i j, firstVertex i = firstVertex j → i = j) ∧
    (∀ i j, secondVertex i = secondVertex j → i = j) ∧
    (∀ l, ¬(incident (firstVertex 0) l ∧ incident (firstVertex 1) l ∧ incident (firstVertex 2) l) ∧
      ¬(incident (secondVertex 0) l ∧ incident (secondVertex 1) l ∧ incident (secondVertex 2) l)) ∧
    (∀ i, firstEdge i ≠ secondEdge i ∧
      incident (firstVertex (endpointPair i).1) (firstEdge i) ∧
      incident (firstVertex (endpointPair i).2) (firstEdge i) ∧
      incident (secondVertex (endpointPair i).1) (secondEdge i) ∧
      incident (secondVertex (endpointPair i).2) (secondEdge i) ∧
      incident (edgePoint i) (firstEdge i) ∧ incident (edgePoint i) (secondEdge i)) ∧
    (∀ i j, edgePoint i = edgePoint j → i = j) ∧
    (∀ l, ¬(incident (edgePoint 0) l ∧ incident (edgePoint 1) l ∧ incident (edgePoint 2) l)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem unique_iff_of_witness {α : Type*} {P : α → Prop} (h : ∃! x, P x)
    {x : α} (hx : P x) (y : α) : P y ↔ y = x :=
  ⟨fun hy => h.unique hy hx, fun hy => hy.symm ▸ hx⟩

/-- The ordinary and Dickson affine lines through `(i,0)` and `(1,1)` have
the indicated, different directions and intercepts. -/
theorem comparison_join :
    (∀ l, (affineIncidence ordinarySlope (imaginary, 0) l ∧
      affineIncidence ordinarySlope (1, 1) l) ↔ l = graph (-1 - imaginary) (-1 + imaginary)) ∧
    (∀ l, (affineIncidence slope (imaginary, 0) l ∧
      affineIncidence slope (1, 1) l) ↔ l = graph (-1 + imaginary) (-1 - imaginary)) := by
  have hpq : ((imaginary, 0) : AffinePoint) ≠ (1, 1) := by decide
  exact ⟨unique_iff_of_witness (affine_join ordinarySlope ordinary_slope_at_bijective hpq)
    (by decide), unique_iff_of_witness (affine_join slope slope_at_bijective hpq) (by decide)⟩

/-- The indicated two lines of different directions intersect at a finite point.
The two parallel ones intersect at their common point at infinity. -/
theorem finite_and_infinite_intersections :
    (∀ p, (incident p (some (graph 1 0)) ∧
      incident p (some (graph (1 + imaginary) 1))) ↔ p = finitePoint (1 - imaginary) (1 - imaginary)) ∧
    (∀ p, (incident p (some (graph (1 + imaginary) 1)) ∧
      incident p (some (graph (1 + imaginary) 0))) ↔ p = .inr (some (1 + imaginary))) := by
  exact ⟨unique_iff_of_witness (lines_meet (by decide)) (by decide),
    unique_iff_of_witness (lines_meet (by decide)) (by decide)⟩

/-- Conjugation agrees with cubing in the coordinate field. -/
theorem conjugation_eq_cube : ∀ x : K, star x = x ^ 3 := by decide

/-- Conjugation sends a nonvertical direction to the conjugate coefficient. -/
def conjugateDirection (d : Direction) : Direction := d.map star

/-- Coordinatewise conjugation and its extension to the line at infinity. -/
def conjugatePoint : Point → Point
  | .inl (x, y) => finitePoint (star x) (star y)
  | .inr d => .inr (conjugateDirection d)

/-- Conjugation acts on both the affine direction and the intercept. -/
def conjugateLine : Line → Line
  | none => none
  | some (d, b) => some (conjugateDirection d, star b)

private theorem conjugate_slope : ∀ m x : K, star (slope m x) = slope (star m) (star x) := by
  decide

/-- Coordinatewise conjugation preserves every incidence of the completed plane. -/
theorem conjugation_preserves_incidence (p : Point) (l : Line) :
    incident (conjugatePoint p) (conjugateLine l) ↔ incident p l := by
  rcases p with ⟨x, y⟩ | d
  · rcases l with _ | ⟨e, b⟩
    · rfl
    · cases e with
      | none =>
        change star x = star b ↔ x = b
        exact star_injective.eq_iff
      | some m =>
        change slope (star m) (star x) + star b = star y ↔ slope m x + b = y
        rw [← conjugate_slope, ← star_add]
        exact star_injective.eq_iff
  · rcases l with _ | ⟨e, b⟩
    · rfl
    · change conjugateDirection e = conjugateDirection d ↔ e = d
      cases e <;> cases d <;> simp [conjugateDirection]

/-- Conjugation is an involution on both points and lines. -/
theorem conjugation_involutions :
    (∀ p : Point, conjugatePoint (conjugatePoint p) = p) ∧
      (∀ l : Line, conjugateLine (conjugateLine l) = l) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The fixed directions are vertical and the three coefficients from the prime field. -/
theorem conjugation_fixed_directions : ∀ d : Direction,
    conjugateDirection d = d ↔ d = none ∨ d = some 0 ∨ d = some 1 ∨ d = some (-1) := by
  decide

end MathLibrary.Geometry.Dickson
