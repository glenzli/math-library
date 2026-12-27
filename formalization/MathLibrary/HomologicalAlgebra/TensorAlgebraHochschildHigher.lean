import MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildOne
import Mathlib.Data.List.Induction
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Explicit higher word-bar contraction

A bar word is an outer word followed by a list of nonempty internal
words. Its normalized Hochschild boundary merges adjacent words and
closes the last word around the front. Splitting the first internal
word letter by letter supplies a contracting homotopy in degrees at
least two.
-/

set_option autoImplicit false
open Module Finsupp
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher

abbrev NEWord (α : Type*) := {w : List α // w ≠ []}
def letter {α : Type*} (a : α) : NEWord α := ⟨[a], by simp⟩
def word_cons {α : Type*} (a : α) (w : NEWord α) : NEWord α := ⟨a::w.1,by simp⟩
def word_append {α : Type*} (w z : NEWord α) : NEWord α :=
  ⟨w.1++z.1, List.append_ne_nil_of_right_ne_nil _ z.2⟩

variable (k : Type*) [Field k] (α : Type*)
abbrev ChainIndex := List α × List (NEWord α)
abbrev WordChain := ChainIndex α →₀ k

noncomputable def symbol (u : List α) (ws : List (NEWord α)) : WordChain k α :=
  single (u,ws) 1

noncomputable def prepend (w : NEWord α) : WordChain k α →ₗ[k] WordChain k α :=
  Finsupp.lmapDomain k k fun p => (p.1,w::p.2)

noncomputable def outer_append (a : α) : WordChain k α →ₗ[k] WordChain k α :=
  Finsupp.lmapDomain k k fun p => (p.1++[a],p.2)

@[simp] lemma prepend_symbol (w : NEWord α) (u : List α) (ws : List (NEWord α)) :
    prepend k α w (symbol k α u ws) = symbol k α u (w::ws) := by
  simp [prepend, symbol, Finsupp.lmapDomain_apply]

@[simp] lemma outer_append_symbol (a : α) (u : List α) (ws : List (NEWord α)) :
    outer_append k α a (symbol k α u ws) = symbol k α (u++[a]) ws := by
  simp [outer_append, symbol, Finsupp.lmapDomain_apply]

lemma outer_append_prepend (a : α) (w : NEWord α) (x : WordChain k α) :
    outer_append k α a (prepend k α w x) = prepend k α w (outer_append k α a x) := by
  have h : (outer_append k α a).comp (prepend k α w) =
      (prepend k α w).comp (outer_append k α a) := by
    apply Finsupp.lhom_ext'
    rintro ⟨u,ws⟩
    apply LinearMap.ext_ring
    change outer_append k α a (prepend k α w (symbol k α u ws)) =
      prepend k α w (outer_append k α a (symbol k α u ws))
    simp
  exact LinearMap.congr_fun h x

/-- The signed internal and wraparound faces following the first face,
with the sign of the first internal face removed. -/
noncomputable def rest_boundary (u : List α) (w : NEWord α) (ws : List (NEWord α)) :
    WordChain k α :=
  (List.recOn (motive := fun _ => NEWord α → WordChain k α) ws
    (fun z => symbol k α (z.1++u) [])
    (fun z zs rec w => symbol k α u (word_append w z::zs) - prepend k α w (rec z))) w

@[simp] lemma rest_nil (u : List α) (w : NEWord α) :
    rest_boundary k α u w [] = symbol k α (w.1++u) [] := rfl

@[simp] lemma rest_cons (u : List α) (w z : NEWord α) (zs : List (NEWord α)) :
    rest_boundary k α u w (z::zs) =
      symbol k α u (word_append w z::zs) - prepend k α w (rest_boundary k α u z zs) := rfl

lemma rest_append_outer (a : α) (u : List α) (w : NEWord α) (ws : List (NEWord α)) :
    outer_append k α a (rest_boundary k α u w ws) =
      rest_boundary k α (u++[a]) w ws := by
  induction ws generalizing w with
  | nil => simp [List.append_assoc]
  | cons z zs ih =>
    rw [rest_cons, map_sub, outer_append_symbol, outer_append_prepend, ih, rest_cons]

/-- Normalized Hochschild boundary, expressed on the basis of words. -/
noncomputable def boundary : WordChain k α →ₗ[k] WordChain k α :=
  Finsupp.linearCombination k fun p =>
    match p.2 with
    | [] => 0
    | w::ws => symbol k α (p.1++w.1) ws - rest_boundary k α p.1 w ws

@[simp] lemma boundary_symbol_nil (u : List α) :
    boundary k α (symbol k α u []) = 0 := by
  simp [boundary, symbol]

@[simp] lemma boundary_symbol_cons (u : List α) (w : NEWord α) (ws : List (NEWord α)) :
    boundary k α (symbol k α u (w::ws)) =
      symbol k α (u++w.1) ws - rest_boundary k α u w ws := by
  simp [boundary, symbol]

/-- The high-degree homotopy splits off successive first letters of the
first internal word. The empty suffix does not contribute a term. -/
noncomputable def split_first (w u : List α) (ws : List (NEWord α)) : WordChain k α :=
  (List.recOn (motive := fun _ => List α → List (NEWord α) → WordChain k α) w
    (fun _ _ => 0)
    (fun a v rec u ws =>
      if hv : v = [] then 0 else
        - symbol k α u (letter a :: ⟨v,hv⟩ :: ws) + rec (u++[a]) ws)) u ws

@[simp] lemma split_singleton (a : α) (u : List α) (ws : List (NEWord α)) :
    split_first k α [a] u ws = 0 := by simp [split_first]

lemma split_cons (a : α) (v : NEWord α) (u : List α) (ws : List (NEWord α)) :
    split_first k α (a::v.1) u ws =
      -symbol k α u (letter a::v::ws) + split_first k α v.1 (u++[a]) ws := by
  simp only [split_first, dif_neg v.2]

noncomputable def homotopy : WordChain k α →ₗ[k] WordChain k α :=
  Finsupp.linearCombination k fun p =>
    match p.2 with
    | [] => 0
    | w::ws => split_first k α w.1 p.1 ws

@[simp] lemma homotopy_symbol_nil (u : List α) :
    homotopy k α (symbol k α u []) = 0 := by simp [homotopy, symbol]

@[simp] lemma homotopy_symbol_cons (u : List α) (w : NEWord α) (ws : List (NEWord α)) :
    homotopy k α (symbol k α u (w::ws)) = split_first k α w.1 u ws := by
  simp [homotopy, symbol]

lemma homotopy_symbol_letter (a : α) (u : List α) (ws : List (NEWord α)) :
    homotopy k α (symbol k α u (letter a::ws)) = 0 := by
  rw [homotopy_symbol_cons]
  exact split_singleton k α a u ws

lemma homotopy_symbol_word_cons (a : α) (v : NEWord α)
    (u : List α) (ws : List (NEWord α)) :
    homotopy k α (symbol k α u (word_cons a v::ws)) =
      -symbol k α u (letter a::v::ws) +
        homotopy k α (symbol k α (u++[a]) (v::ws)) := by
  rw [homotopy_symbol_cons, homotopy_symbol_cons]
  exact split_cons k α a v u ws

lemma homotopy_prepend_letter (a : α) (x : WordChain k α) :
    homotopy k α (prepend k α (letter a) x) = 0 := by
  have h : (homotopy k α).comp (prepend k α (letter a)) = 0 := by
    apply Finsupp.lhom_ext'
    rintro ⟨u,ws⟩
    apply LinearMap.ext_ring
    change homotopy k α (prepend k α (letter a) (symbol k α u ws)) = 0
    rw [prepend_symbol, homotopy_symbol_letter]
  exact LinearMap.congr_fun h x

lemma homotopy_prepend_cons (a : α) (v : NEWord α) (x : WordChain k α) :
    homotopy k α (prepend k α (word_cons a v) x) =
      - prepend k α (letter a) (prepend k α v x) +
        homotopy k α (prepend k α v (outer_append k α a x)) := by
  have h : (homotopy k α).comp (prepend k α (word_cons a v)) =
      - (prepend k α (letter a)).comp (prepend k α v) +
        ((homotopy k α).comp (prepend k α v)).comp (outer_append k α a) := by
    apply Finsupp.lhom_ext'
    rintro ⟨u,ws⟩
    apply LinearMap.ext_ring
    change homotopy k α (prepend k α (word_cons a v) (symbol k α u ws)) =
      -prepend k α (letter a) (prepend k α v (symbol k α u ws)) +
        homotopy k α (prepend k α v (outer_append k α a (symbol k α u ws)))
    simp only [prepend_symbol, outer_append_symbol]
    exact homotopy_symbol_word_cons k α a v u ws
  exact LinearMap.congr_fun h x

/-- Expand the differential on a chain with at least two internal words. -/
lemma boundary_symbol_two (u : List α) (w z : NEWord α) (zs : List (NEWord α)) :
    boundary k α (symbol k α u (w::z::zs)) =
      symbol k α (u++w.1) (z::zs) - symbol k α u (word_append w z::zs) +
        prepend k α w (rest_boundary k α u z zs) := by
  rw [boundary_symbol_cons,rest_cons]
  abel

lemma word_append_letter (a : α) (z : NEWord α) :
    word_append (letter a) z = word_cons a z := rfl

lemma word_append_cons (a : α) (v z : NEWord α) :
    word_append (word_cons a v) z = word_cons a (word_append v z) := rfl

lemma word_cons_outer_assoc (u : List α) (a : α) (v : NEWord α) :
    u ++ (word_cons a v).1 = (u++[a])++v.1 := by
  simp [word_cons, List.append_assoc]

/-- The normalized word-bar contracting homotopy in every degree with
at least two internal words. -/
theorem high_contraction_symbol (u : List α) (w z : NEWord α) (zs : List (NEWord α)) :
    boundary k α (homotopy k α (symbol k α u (w::z::zs))) +
      homotopy k α (boundary k α (symbol k α u (w::z::zs))) =
      symbol k α u (w::z::zs) := by
  obtain ⟨w,hw⟩ := w
  induction w generalizing u with
  | nil => contradiction
  | cons a v ih =>
    by_cases hv : v = []
    · subst v
      change boundary k α (homotopy k α (symbol k α u (letter a::z::zs))) +
        homotopy k α (boundary k α (symbol k α u (letter a::z::zs))) = _
      rw [homotopy_symbol_letter, map_zero, zero_add, boundary_symbol_two,
        map_add, map_sub, homotopy_prepend_letter, add_zero,
        word_append_letter, homotopy_symbol_word_cons]
      change homotopy k α (symbol k α (u++[a]) (z::zs)) -
        (-symbol k α u (letter a::z::zs) +
          homotopy k α (symbol k α (u++[a]) (z::zs))) =
        symbol k α u (letter a::z::zs)
      abel
    · let v' : NEWord α := ⟨v,hv⟩
      have hrec := ih (u++[a]) hv
      change boundary k α (homotopy k α
          (symbol k α (u++[a]) (v'::z::zs))) +
        homotopy k α (boundary k α (symbol k α (u++[a]) (v'::z::zs))) =
          symbol k α (u++[a]) (v'::z::zs) at hrec
      change boundary k α (homotopy k α
          (symbol k α u (word_cons a v'::z::zs))) +
        homotopy k α (boundary k α (symbol k α u (word_cons a v'::z::zs))) =
          symbol k α u (word_cons a v'::z::zs)
      calc
        _ = symbol k α u (word_cons a v'::z::zs) +
            (boundary k α (homotopy k α (symbol k α (u++[a]) (v'::z::zs))) +
              homotopy k α (boundary k α (symbol k α (u++[a]) (v'::z::zs))) -
                symbol k α (u++[a]) (v'::z::zs)) := by
          rw [homotopy_symbol_word_cons, map_add, map_neg,
            boundary_symbol_two k α u (letter a) v' (z::zs),
            boundary_symbol_two k α u (word_cons a v') z zs,
            boundary_symbol_two k α (u++[a]) v' z zs,
            word_append_letter, word_append_cons, word_cons_outer_assoc]
          simp only [map_add, map_sub, homotopy_symbol_word_cons,
            homotopy_prepend_cons, rest_append_outer, rest_cons,
            prepend_symbol, letter]
          abel
        _ = _ := by rw [hrec, sub_self, add_zero]

lemma word_append_assoc (w z t : NEWord α) :
    word_append (word_append w z) t = word_append w (word_append z t) :=
  Subtype.ext (List.append_assoc _ _ _)

noncomputable def rest_op (w : NEWord α) : WordChain k α →ₗ[k] WordChain k α :=
  Finsupp.linearCombination k fun p => rest_boundary k α p.1 w p.2

@[simp] lemma rest_op_symbol (w : NEWord α) (u : List α) (ws : List (NEWord α)) :
    rest_op k α w (symbol k α u ws) = rest_boundary k α u w ws := by
  simp [rest_op, symbol]

lemma rest_op_prepend (w z : NEWord α) (x : WordChain k α) :
    rest_op k α w (prepend k α z x) =
      prepend k α (word_append w z) x - prepend k α w (rest_op k α z x) := by
  have h : (rest_op k α w).comp (prepend k α z) =
      prepend k α (word_append w z) - (prepend k α w).comp (rest_op k α z) := by
    apply Finsupp.lhom_ext'
    rintro ⟨u,ws⟩
    apply LinearMap.ext_ring
    change rest_op k α w (prepend k α z (symbol k α u ws)) =
      prepend k α (word_append w z) (symbol k α u ws) -
        prepend k α w (rest_op k α z (symbol k α u ws))
    simp only [prepend_symbol, rest_op_symbol, rest_cons]
  exact LinearMap.congr_fun h x

lemma rest_op_rest_boundary (u : List α) (w z : NEWord α) (ws : List (NEWord α)) :
    rest_op k α w (rest_boundary k α u z ws) =
      rest_boundary k α u (word_append w z) ws := by
  induction ws generalizing w z with
  | nil => simp [word_append, List.append_assoc]
  | cons t ts ih =>
    rw [rest_cons, map_sub,
      ← prepend_symbol k α (word_append z t) u ts, rest_op_prepend, rest_op_prepend,
      rest_op_symbol, ih, rest_cons, word_append_assoc, prepend_symbol]
    abel

noncomputable def outer_concat (w : NEWord α) : WordChain k α →ₗ[k] WordChain k α :=
  Finsupp.lmapDomain k k fun p => (p.1++w.1,p.2)

@[simp] lemma outer_concat_symbol (w : NEWord α) (u : List α) (ws : List (NEWord α)) :
    outer_concat k α w (symbol k α u ws) = symbol k α (u++w.1) ws := by
  simp [outer_concat, symbol, Finsupp.lmapDomain_apply]

lemma outer_concat_prepend (w z : NEWord α) (x : WordChain k α) :
    outer_concat k α w (prepend k α z x) = prepend k α z (outer_concat k α w x) := by
  have h : (outer_concat k α w).comp (prepend k α z) =
      (prepend k α z).comp (outer_concat k α w) := by
    apply Finsupp.lhom_ext'
    rintro ⟨u,ws⟩
    apply LinearMap.ext_ring
    change outer_concat k α w (prepend k α z (symbol k α u ws)) =
      prepend k α z (outer_concat k α w (symbol k α u ws))
    simp
  exact LinearMap.congr_fun h x

lemma outer_concat_rest_boundary (u : List α) (w z : NEWord α) (ws : List (NEWord α)) :
    outer_concat k α w (rest_boundary k α u z ws) =
      rest_boundary k α (u++w.1) z ws := by
  induction ws generalizing z with
  | nil => simp [List.append_assoc]
  | cons t ts ih =>
    rw [rest_cons, map_sub, outer_concat_symbol, outer_concat_prepend, ih, rest_cons]

lemma boundary_prepend (w : NEWord α) (x : WordChain k α) :
    boundary k α (prepend k α w x) = outer_concat k α w x - rest_op k α w x := by
  have h : (boundary k α).comp (prepend k α w) =
      outer_concat k α w - rest_op k α w := by
    apply Finsupp.lhom_ext'
    rintro ⟨u,ws⟩
    apply LinearMap.ext_ring
    change boundary k α (prepend k α w (symbol k α u ws)) =
      outer_concat k α w (symbol k α u ws) - rest_op k α w (symbol k α u ws)
    simp
  exact LinearMap.congr_fun h x

/-- The all-degree differential squares to zero. -/
theorem boundary_squared : (boundary k α).comp (boundary k α) = 0 := by
  apply Finsupp.lhom_ext'
  rintro ⟨u,ws⟩
  apply LinearMap.ext_ring
  change boundary k α (boundary k α (symbol k α u ws)) = 0
  rcases ws with _ | ⟨w,ws⟩
  · simp
  rcases ws with _ | ⟨z,zs⟩
  · simp
  · rw [boundary_symbol_two, map_add, map_sub, boundary_symbol_cons,
      boundary_symbol_cons _ _ u (word_append w z) zs, boundary_prepend,
      outer_concat_rest_boundary, rest_op_rest_boundary]
    simp only [word_append, List.append_assoc]
    abel

/-- All remaining faces in their order: merge first two inner words,
then subsequent merges (retaining the leading words), then wrap. -/
def rest_faces (u : List α) (w : NEWord α) (ws : List (NEWord α)) :
    List (ChainIndex α) :=
  (List.recOn (motive := fun _ => NEWord α → List (ChainIndex α)) ws
    (fun z => [(z.1++u,[])])
    (fun z zs rec w => (u,word_append w z::zs)::(rec z).map
      (fun p => (p.1,w::p.2)))) w

def faces (u : List α) (ws : List (NEWord α)) : List (ChainIndex α) :=
  match ws with
  | [] => []
  | w::tail => (u++w.1,tail)::rest_faces α u w tail

noncomputable def alternating_sum (fs : List (ChainIndex α)) : WordChain k α :=
  fs.foldr (fun p x => symbol k α p.1 p.2 - x) 0

lemma alternating_sum_prepend (w : NEWord α) (fs : List (ChainIndex α)) :
    alternating_sum k α (fs.map (fun p => (p.1,w::p.2))) =
      prepend k α w (alternating_sum k α fs) := by
  induction fs with
  | nil => simp [alternating_sum]
  | cons p ps ih =>
    change symbol k α p.1 (w::p.2) -
      alternating_sum k α (ps.map (fun p => (p.1,w::p.2))) =
      prepend k α w (symbol k α p.1 p.2 - alternating_sum k α ps)
    rw [ih, map_sub, prepend_symbol]

lemma rest_boundary_alternating (u : List α) (w : NEWord α) (ws : List (NEWord α)) :
    rest_boundary k α u w ws = alternating_sum k α (rest_faces α u w ws) := by
  induction ws generalizing w with
  | nil => simp [rest_faces, alternating_sum]
  | cons z zs ih =>
    rw [rest_cons, ih]
    change symbol k α u (word_append w z::zs) -
      prepend k α w (alternating_sum k α (rest_faces α u z zs)) =
      symbol k α u (word_append w z::zs) -
        alternating_sum k α ((rest_faces α u z zs).map (fun p => (p.1,w::p.2)))
    rw [alternating_sum_prepend]

/-- The differential is exactly the alternating sum of all normalized
Hochschild bar faces on the word basis, in every degree. -/
theorem boundary_alternating_faces (u : List α) (ws : List (NEWord α)) :
    boundary k α (symbol k α u ws) = alternating_sum k α (faces α u ws) := by
  cases ws with
  | nil => simp [faces, alternating_sum]
  | cons w ws => rw [boundary_symbol_cons, rest_boundary_alternating]; rfl

/-- The normalized degree-n word chain group: internal words are
nonempty by type and there are exactly n of them. -/
def grade (n : ℕ) : Submodule k (WordChain k α) :=
  Finsupp.supported k k {p | p.2.length = n}

lemma symbol_grade (u : List α) (ws : List (NEWord α)) :
    symbol k α u ws ∈ grade k α ws.length :=
  Finsupp.single_mem_supported k 1 rfl

lemma grade_map_of_symbols (f : WordChain k α →ₗ[k] WordChain k α) (n m : ℕ)
    (h : ∀ u ws, ws.length = n → f (symbol k α u ws) ∈ grade k α m)
    {x : WordChain k α} (hx : x ∈ grade k α n) :
    f x ∈ grade k α m := by
  have hle : grade k α n ≤ (grade k α m).comap f := by
    rw [grade, Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro y ⟨⟨u,ws⟩,hws,rfl⟩
    exact h u ws hws
  exact hle hx

lemma prepend_grade (w : NEWord α) (n : ℕ) {x : WordChain k α}
    (hx : x ∈ grade k α n) : prepend k α w x ∈ grade k α (n+1) := by
  apply grade_map_of_symbols k α _ n _ _ hx
  intro u ws hws
  rw [prepend_symbol]
  simpa only [List.length_cons, hws] using symbol_grade k α u (w::ws)

lemma rest_boundary_grade (u : List α) (w : NEWord α) (ws : List (NEWord α)) :
    rest_boundary k α u w ws ∈ grade k α ws.length := by
  induction ws generalizing w with
  | nil => rw [rest_nil]; exact symbol_grade k α (w.1++u) []
  | cons z zs ih =>
    rw [rest_cons]
    apply Submodule.sub_mem
    · exact symbol_grade k α u (word_append w z::zs)
    · exact prepend_grade k α w zs.length (ih z)

/-- The differential decreases normalized bar degree by one. -/
theorem boundary_grade (n : ℕ) {x : WordChain k α} (hx : x ∈ grade k α (n+1)) :
    boundary k α x ∈ grade k α n := by
  apply grade_map_of_symbols k α _ (n+1) n _ hx
  intro u ws hws
  cases ws with
  | nil => simp at hws
  | cons w ws =>
    have hw : ws.length = n := Nat.succ.inj hws
    rw [← hw, boundary_symbol_cons]
    apply Submodule.sub_mem
    · exact symbol_grade k α (u++w.1) ws
    · exact rest_boundary_grade k α u w ws

lemma split_first_grade (w u : List α) (ws : List (NEWord α)) :
    split_first k α w u ws ∈ grade k α (ws.length+2) := by
  induction w generalizing u with
  | nil => exact Submodule.zero_mem _
  | cons a v ih =>
    by_cases hv : v = []
    · subst v
      rw [split_singleton]
      exact Submodule.zero_mem _
    · let v' : NEWord α := ⟨v,hv⟩
      rw [show v = v'.1 by rfl, split_cons]
      apply Submodule.add_mem
      · apply Submodule.neg_mem
        exact symbol_grade k α u (letter a::v'::ws)
      · exact ih (u++[a])

/-- The homotopy increases normalized bar degree by one. -/
theorem homotopy_grade (n : ℕ) {x : WordChain k α} (hx : x ∈ grade k α n) :
    homotopy k α x ∈ grade k α (n+1) := by
  apply grade_map_of_symbols k α _ n (n+1) _ hx
  intro u ws hws
  cases ws with
  | nil => rw [homotopy_symbol_nil]; exact Submodule.zero_mem _
  | cons w ws =>
    rw [← hws, homotopy_symbol_cons]
    exact split_first_grade k α w.1 u ws

/-- The contracting identity extends linearly to every normalized word
chain in a degree at least two. -/
theorem high_contraction (n : ℕ) {x : WordChain k α} (hx : x ∈ grade k α (n+2)) :
    boundary k α (homotopy k α x) + homotopy k α (boundary k α x) = x := by
  let f := (boundary k α).comp (homotopy k α) + (homotopy k α).comp (boundary k α) -
    (LinearMap.id : WordChain k α →ₗ[k] WordChain k α)
  have h : grade k α (n+2) ≤ LinearMap.ker f := by
    rw [grade, Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,ws⟩,hws,rfl⟩
    change boundary k α (homotopy k α (symbol k α u ws)) +
      homotopy k α (boundary k α (symbol k α u ws)) - symbol k α u ws = 0
    cases ws with
    | nil => simp at hws
    | cons w ws =>
      cases ws with
      | nil => simp at hws
      | cons z zs => rw [high_contraction_symbol, sub_self]
  exact sub_eq_zero.mp (h hx)

/-- Every normalized word-bar cycle of degree at least two is a boundary.
The primitive is explicitly the splitting homotopy. -/
theorem high_word_cycles_are_boundaries (n : ℕ)
    (x : WordChain k α) (hx : x ∈ grade k α (n+2)) (hz : boundary k α x = 0) :
    ∃ y : WordChain k α, y ∈ grade k α (n+3) ∧ boundary k α y = x := by
  refine ⟨homotopy k α x,homotopy_grade k α (n+2) hx,?_⟩
  have h := high_contraction k α n hx
  rwa [hz, map_zero, add_zero] at h

/-- Actual linear boundary between consecutive normalized word-bar grades. -/
noncomputable def graded_boundary (n : ℕ) : grade k α (n+1) →ₗ[k] grade k α n :=
  LinearMap.codRestrict (grade k α n)
    ((boundary k α).comp (grade k α (n+1)).subtype)
    (fun x => boundary_grade k α n x.2)

/-- Exactness at every degree at least two in the graded word-bar complex. -/
theorem graded_higher_exact (n : ℕ) :
    LinearMap.range (graded_boundary k α (n+2)) =
      LinearMap.ker (graded_boundary k α (n+1)) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    change boundary k α (boundary k α y.1) = 0
    exact LinearMap.congr_fun (boundary_squared k α) y.1
  · intro h
    have hz : boundary k α x.1 = 0 := congrArg Subtype.val h
    obtain ⟨y,hy,heq⟩ := high_word_cycles_are_boundaries k α n x.1 x.2 hz
    exact ⟨⟨y,hy⟩, Subtype.ext heq⟩

/-! # Identification of the normalized word grades with tensor chains -/

abbrev GradeIndex (α : Type*) (n : ℕ) := {p : ChainIndex α // p.2.length = n}

noncomputable def grade_basis (n : ℕ) : Basis (GradeIndex α n) k (grade k α n) :=
  Finsupp.basisSingleOne.map
    (Finsupp.supportedEquivFinsupp (R := k) (M := k) {p : ChainIndex α | p.2.length = n}).symm

theorem grade_basis_symbol (n : ℕ) (p : GradeIndex α n) :
    (grade_basis k α n p).1 = symbol k α p.1.1 p.1.2 := by
  classical
  exact Finsupp.supportedEquivFinsupp_symm_single (R := k)
    {p : ChainIndex α | p.2.length = n} p (1 : k)

def grade_zero_index : List α ≃ GradeIndex α 0 where
  toFun u := ⟨(u,[]),rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (List.length_eq_zero_iff.mp p.2).symm)

lemma grade_nonempty (n : ℕ) (p : GradeIndex α (n+1)) : p.1.2 ≠ [] := by
  intro h
  have hp := p.2
  rw [h] at hp
  simp at hp

def grade_succ_index (n : ℕ) : (GradeIndex α n × NEWord α) ≃ GradeIndex α (n+1) where
  toFun p := ⟨(p.1.1.1,p.1.1.2++[p.2]),by rw [List.length_append, p.1.2]; rfl⟩
  invFun p := (⟨(p.1.1,p.1.2.dropLast),by
    simp [List.length_dropLast,p.2]⟩,p.1.2.getLast (grade_nonempty α n p))
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext rfl (List.dropLast_concat)
    · exact List.getLast_append_singleton _
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (List.dropLast_append_getLast _)

section ActualAlgebra
open TensorAlgebraHochschildZero
variable (A : Type*) [Ring A] [Algebra k A]
variable (B : Basis (List α) k A)
variable (h0 : B [] = 1)

noncomputable def nonempty_coords : A →ₗ[k] (NEWord α →₀ k) :=
  B.constr k fun w => if hw : w = [] then 0 else single ⟨w,hw⟩ 1

@[simp] lemma nonempty_coords_nil : nonempty_coords k α A B (B []) = 0 := by
  simp [nonempty_coords]

@[simp] lemma nonempty_coords_word (w : NEWord α) :
    nonempty_coords k α A B (B w.1) = single w 1 := by
  simp [nonempty_coords,w.2]

/-- The actual quotient by constants has the nonempty-word basis. -/
noncomputable def reduced_to_words : Reduced k A →ₗ[k] (NEWord α →₀ k) :=
  Submodule.liftQSpanSingleton (1 : A) (nonempty_coords k α A B) (by
    rw [← h0, nonempty_coords_nil])

noncomputable def words_to_reduced : (NEWord α →₀ k) →ₗ[k] Reduced k A :=
  Finsupp.linearCombination k fun w => Submodule.Quotient.mk (B w.1)

@[simp] lemma reduced_to_words_mk (w : NEWord α) :
    reduced_to_words k α A B h0 (Submodule.Quotient.mk (B w.1)) = single w 1 :=
  nonempty_coords_word k α A B w

@[simp] lemma words_to_reduced_single (w : NEWord α) :
    words_to_reduced k α A B (single w 1) = Submodule.Quotient.mk (B w.1) := by
  simp [words_to_reduced]

noncomputable def reduced_word_equiv :
    Reduced k A ≃ₗ[k] (NEWord α →₀ k) :=
  LinearEquiv.ofLinear (reduced_to_words k α A B h0) (words_to_reduced k α A B)
    (by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change reduced_to_words k α A B h0 (words_to_reduced k α A B (single w 1)) = single w 1
      rw [words_to_reduced_single,reduced_to_words_mk]) (by
      apply LinearMap.ext
      intro x
      obtain ⟨a,rfl⟩ := (k ∙ (1 : A)).mkQ_surjective x
      have h : ((words_to_reduced k α A B).comp (reduced_to_words k α A B h0)).comp
          (k ∙ (1 : A)).mkQ = (k ∙ (1 : A)).mkQ := by
        apply B.ext
        intro w
        by_cases hw : w = []
        · subst w
          rw [h0]
          have h1 : (k ∙ (1 : A)).mkQ (1 : A) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self 1)
          simp [h1]
        · change words_to_reduced k α A B (nonempty_coords k α A B (B w)) =
            Submodule.Quotient.mk (B w)
          rw [show nonempty_coords k α A B (B w) = single (⟨w,hw⟩ : NEWord α) 1 from
            nonempty_coords_word k α A B ⟨w,hw⟩, words_to_reduced_single]
      exact LinearMap.congr_fun h a)

noncomputable def reduced_word_basis : Basis (NEWord α) k (Reduced k A) :=
  Finsupp.basisSingleOne.map (reduced_word_equiv k α A B h0).symm

theorem reduced_word_basis_class (w : NEWord α) :
    reduced_word_basis k α A B h0 w = Submodule.Quotient.mk (B w.1) := by
  apply (reduced_word_equiv k α A B h0).injective
  change (reduced_word_equiv k α A B h0)
    ((reduced_word_equiv k α A B h0).symm (single w 1)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (reduced_to_words_mk k α A B h0 w).symm

/-- The degree-zero word model is the actual algebra A. -/
noncomputable def grade_zero_equiv : A ≃ₗ[k] grade k α 0 :=
  B.equiv (grade_basis k α 0) (grade_zero_index α)

theorem grade_zero_equiv_basis (u : List α) :
    (grade_zero_equiv k α A B (B u)).1 = symbol k α u [] := by
  rw [grade_zero_equiv, Basis.equiv_apply, grade_basis_symbol]
  rfl

/-- Attaching another actual normalized tensor slot gives the next word
grade. Together with grade_zero_equiv this identifies every degree with
the iterated tensor chain A ⊗ (A/k1)^{⊗n}. -/
noncomputable def grade_succ_tensor_equiv (n : ℕ) :
    grade k α n ⊗[k] Reduced k A ≃ₗ[k] grade k α (n+1) :=
  ((grade_basis k α n).tensorProduct (reduced_word_basis k α A B h0)).equiv
    (grade_basis k α (n+1)) (grade_succ_index α n)

theorem grade_succ_tensor_equiv_basis (n : ℕ) (p : GradeIndex α n) (w : NEWord α) :
    (grade_succ_tensor_equiv k α A B h0 n
      (grade_basis k α n p ⊗ₜ[k] Submodule.Quotient.mk (B w.1))).1 =
        symbol k α p.1.1 (p.1.2++[w]) := by
  rw [← reduced_word_basis_class k α A B h0 w,
    ← Basis.tensorProduct_apply (grade_basis k α n) (reduced_word_basis k α A B h0) p w,
    grade_succ_tensor_equiv, Basis.equiv_apply, grade_basis_symbol]
  rfl

/-- The actual normalized Hochschild tensor chains, with left association:
C₀=A, Cₙ₊₁=Cₙ⊗ₖ(A/k1). Using bundled modules here makes the recursively
defined tensor spaces carry their actual module structures. -/
def BarTensor (n : ℕ) : ModuleCat k :=
  Nat.rec (ModuleCat.of k A)
    (fun _ M => ModuleCat.of k (M ⊗[k] Reduced k A)) n

/-- Exact word coordinates on every actual iterated bar tensor space. -/
noncomputable def bar_tensor_equiv : (n : ℕ) → BarTensor k A n ≃ₗ[k] grade k α n
  | 0 => grade_zero_equiv k α A B
  | n+1 => (TensorProduct.congr (bar_tensor_equiv n) (LinearEquiv.refl k (Reduced k A))).trans
      (grade_succ_tensor_equiv k α A B h0 n)

noncomputable def bar_tensor_basis (n : ℕ) :
    Basis (GradeIndex α n) k (BarTensor k A n) :=
  (grade_basis k α n).map (bar_tensor_equiv k α A B h0 n).symm

@[simp] lemma bar_tensor_equiv_basis (n : ℕ) (p : GradeIndex α n) :
    bar_tensor_equiv k α A B h0 n (bar_tensor_basis k α A B h0 n p) =
      grade_basis k α n p := by
  simp [bar_tensor_basis]

theorem bar_tensor_basis_zero (u : List α) :
    bar_tensor_basis k α A B h0 0 (grade_zero_index α u) = B u := by
  apply (bar_tensor_equiv k α A B h0 0).injective
  rw [bar_tensor_equiv_basis]
  change grade_basis k α 0 (grade_zero_index α u) = grade_zero_equiv k α A B (B u)
  apply Subtype.ext
  rw [grade_basis_symbol, grade_zero_equiv_basis]
  rfl

/-- A basis element in degree n+1 really is a pure tensor of the
degree-n basis word with the class of a nonempty algebra word. -/
theorem bar_tensor_basis_succ (n : ℕ) (p : GradeIndex α n) (w : NEWord α) :
    bar_tensor_basis k α A B h0 (n+1) (grade_succ_index α n (p,w)) =
      bar_tensor_basis k α A B h0 n p ⊗ₜ[k] Submodule.Quotient.mk (B w.1) := by
  apply (bar_tensor_equiv k α A B h0 (n+1)).injective
  rw [bar_tensor_equiv_basis]
  change grade_basis k α (n+1) (grade_succ_index α n (p,w)) =
    grade_succ_tensor_equiv k α A B h0 n
      ((TensorProduct.congr (bar_tensor_equiv k α A B h0 n)
        (LinearEquiv.refl k (Reduced k A))) (bar_tensor_basis k α A B h0 n p ⊗ₜ[k]
            Submodule.Quotient.mk (B w.1)))
  rw [TensorProduct.congr_tmul,bar_tensor_equiv_basis,LinearEquiv.refl_apply]
  apply Subtype.ext
  rw [grade_basis_symbol,grade_succ_tensor_equiv_basis]
  rfl

/-- The normalized Hochschild boundary on actual tensor groups, defined
by the complete alternating face formula in the verified tensor basis. -/
noncomputable def tensor_bar_boundary (n : ℕ) : BarTensor k A (n+1) →ₗ[k] BarTensor k A n :=
  (bar_tensor_equiv k α A B h0 n).symm.toLinearMap.comp
    ((graded_boundary k α n).comp (bar_tensor_equiv k α A B h0 (n+1)).toLinearMap)

@[simp] lemma tensor_bar_boundary_graded (n : ℕ) (x : BarTensor k A (n+1)) :
    bar_tensor_equiv k α A B h0 n (tensor_bar_boundary k α A B h0 n x) =
      graded_boundary k α n (bar_tensor_equiv k α A B h0 (n+1) x) := by
  simp [tensor_bar_boundary]

/-- The tensor differential evaluates on each pure word tensor to the
alternating sum of the actual merging and wraparound bar faces. -/
theorem tensor_bar_boundary_faces (n : ℕ) (p : GradeIndex α (n+1)) :
    (bar_tensor_equiv k α A B h0 n
      (tensor_bar_boundary k α A B h0 n (bar_tensor_basis k α A B h0 (n+1) p))).1 =
      alternating_sum k α (faces α p.1.1 p.1.2) := by
  rw [tensor_bar_boundary_graded,bar_tensor_equiv_basis]
  change boundary k α (grade_basis k α (n+1) p).1 = _
  rw [grade_basis_symbol,boundary_alternating_faces]

theorem tensor_bar_boundary_squared (n : ℕ) :
    (tensor_bar_boundary k α A B h0 n).comp (tensor_bar_boundary k α A B h0 (n+1)) = 0 := by
  apply LinearMap.ext
  intro x
  change tensor_bar_boundary k α A B h0 n (tensor_bar_boundary k α A B h0 (n+1) x) = 0
  apply (bar_tensor_equiv k α A B h0 n).injective
  rw [tensor_bar_boundary_graded,tensor_bar_boundary_graded,map_zero]
  apply Subtype.ext
  exact LinearMap.congr_fun (boundary_squared k α) (bar_tensor_equiv k α A B h0 (n+2) x).1

set_option maxRecDepth 2000 in
/-- The actual normalized tensor-bar complex is exact in every degree
at least two, witnessed by the explicit word-splitting homotopy. -/
theorem tensor_bar_higher_exact (n : ℕ) :
    LinearMap.range (tensor_bar_boundary k α A B h0 (n+2)) =
      LinearMap.ker (tensor_bar_boundary k α A B h0 (n+1)) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change tensor_bar_boundary k α A B h0 (n+1) (tensor_bar_boundary k α A B h0 (n+2) y) = 0
    exact LinearMap.congr_fun (tensor_bar_boundary_squared k α A B h0 (n+1)) y
  · intro hx
    have hz : bar_tensor_equiv k α A B h0 (n+2) x ∈
        LinearMap.ker (graded_boundary k α (n+1)) := by
      change graded_boundary k α (n+1) (bar_tensor_equiv k α A B h0 (n+2) x) = 0
      rw [← tensor_bar_boundary_graded, show tensor_bar_boundary k α A B h0 (n+1) x = 0
        from hx,map_zero]
    rw [← graded_higher_exact] at hz
    obtain ⟨y,hy⟩ := hz
    refine ⟨(bar_tensor_equiv k α A B h0 (n+3)).symm y,?_⟩
    apply (bar_tensor_equiv k α A B h0 (n+2)).injective
    rw [tensor_bar_boundary_graded,LinearEquiv.apply_symm_apply,hy]

/-- The first tensor bar grade has exactly the prior actual normalized
one-chain coordinates. -/
theorem bar_tensor_equiv_one_word (u : List α) (w : NEWord α) :
    (bar_tensor_equiv k α A B h0 1
      (B u ⊗ₜ[k] Submodule.Quotient.mk (B w.1))).1 =
      symbol k α u [w] := by
  have h := bar_tensor_basis_succ k α A B h0 0 (grade_zero_index α u) w
  rw [bar_tensor_basis_zero] at h
  calc
    _ = (bar_tensor_equiv k α A B h0 1
      (bar_tensor_basis k α A B h0 1 (grade_succ_index α 0 (grade_zero_index α u,w)))).1 :=
      congrArg (fun x : BarTensor k A 1 => (bar_tensor_equiv k α A B h0 1 x).1) h.symm
    _ = _ := by rw [bar_tensor_equiv_basis,grade_basis_symbol]; rfl

/-- Coordinates on the ordinary actual normalized one-chain tensor
A⊗(A/k1), without unfolding the recursive bundled tensor type. -/
noncomputable def one_tensor_coordinates :
    A ⊗[k] Reduced k A ≃ₗ[k] grade k α 1 :=
  (TensorProduct.congr (grade_zero_equiv k α A B)
    (LinearEquiv.refl k (Reduced k A))).trans (grade_succ_tensor_equiv k α A B h0 0)

theorem one_tensor_coordinates_word (u : List α) (w : NEWord α) :
    (one_tensor_coordinates k α A B h0 (B u ⊗ₜ[k] Submodule.Quotient.mk (B w.1))).1 =
      symbol k α u [w] := by
  change (grade_succ_tensor_equiv k α A B h0 0
    ((TensorProduct.congr (grade_zero_equiv k α A B)
      (LinearEquiv.refl k (Reduced k A))) (B u ⊗ₜ[k] Submodule.Quotient.mk (B w.1)))).1 = _
  rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply]
  have h : grade_zero_equiv k α A B (B u) = grade_basis k α 0 (grade_zero_index α u) :=
    Basis.equiv_apply B u (grade_basis k α 0) (grade_zero_index α)
  rw [h,grade_succ_tensor_equiv_basis]
  rfl

variable (hB : ∀ l r : List α, B l * B r = B (l++r))

include hB in
set_option maxRecDepth 2000 in
/-- The all-degree tensor-bar boundary and the previously published
normalized commutator boundary have identical coordinates on every
pure word-basis tensor in degree one. -/
theorem tensor_bar_boundary_one_word (u : List α) (w : NEWord α) :
    (bar_tensor_equiv k α A B h0 0 (tensor_bar_boundary k α A B h0 0
      (B u ⊗ₜ[k] Submodule.Quotient.mk (B w.1)))).1 =
        (grade_zero_equiv k α A B
          (normalized_boundary k A (B u ⊗ₜ[k] Submodule.Quotient.mk (B w.1)))).1 := by
  have h := bar_tensor_basis_succ k α A B h0 0 (grade_zero_index α u) w
  rw [bar_tensor_basis_zero] at h
  calc
    _ = (bar_tensor_equiv k α A B h0 0 (tensor_bar_boundary k α A B h0 0
      (bar_tensor_basis k α A B h0 1 (grade_succ_index α 0 (grade_zero_index α u,w))))).1 :=
      congrArg (fun x : BarTensor k A 1 =>
        (bar_tensor_equiv k α A B h0 0 (tensor_bar_boundary k α A B h0 0 x)).1) h.symm
    _ = alternating_sum k α (faces α u [w]) := tensor_bar_boundary_faces k α A B h0 0 (grade_succ_index α 0 (grade_zero_index α u,w))
    _ = _ := by
      rw [normalized_boundary_tmul,hB,hB]
      simp only [map_sub,Submodule.coe_sub,grade_zero_equiv_basis]
      simp [faces,rest_faces,alternating_sum]

open TensorAlgebraHochschildOne in
include hB in
set_option maxRecDepth 2000 in
/-- After reassociation, both actual degree-two bar boundaries have
identical coordinates on every pure word-basis triple. -/
theorem tensor_bar_boundary_two_word (u : List α) (w z : NEWord α) :
    (bar_tensor_equiv k α A B h0 1 (tensor_bar_boundary k α A B h0 1
      ((B u ⊗ₜ[k] Submodule.Quotient.mk (B w.1)) ⊗ₜ[k] Submodule.Quotient.mk (B z.1)))).1 =
    (one_tensor_coordinates k α A B h0 (normalized_boundary_two k A
      (B u ⊗ₜ[k] (reduce k A (B w.1) ⊗ₜ[k] reduce k A (B z.1))))).1 := by
  have h₁ := bar_tensor_basis_succ k α A B h0 0 (grade_zero_index α u) w
  rw [bar_tensor_basis_zero] at h₁
  have h₂ := bar_tensor_basis_succ k α A B h0 1
    (grade_succ_index α 0 (grade_zero_index α u,w)) z
  rw [h₁] at h₂
  calc
    _ = (bar_tensor_equiv k α A B h0 1 (tensor_bar_boundary k α A B h0 1
      (bar_tensor_basis k α A B h0 2
        (grade_succ_index α 1 (grade_succ_index α 0 (grade_zero_index α u,w),z))))).1 :=
      congrArg (fun x : BarTensor k A 2 =>
        (bar_tensor_equiv k α A B h0 1 (tensor_bar_boundary k α A B h0 1 x)).1) h₂.symm
    _ = alternating_sum k α (faces α u [w,z]) := tensor_bar_boundary_faces k α A B h0 1 (grade_succ_index α 1 (grade_succ_index α 0 (grade_zero_index α u,w),z))
    _ = _ := by
      rw [normalized_boundary_two_tmul,hB,hB,hB]
      change alternating_sum k α (faces α u [w,z]) =
        (one_tensor_coordinates k α A B h0
          (B (u++w.1) ⊗ₜ[k] Submodule.Quotient.mk (B z.1) -
           B u ⊗ₜ[k] Submodule.Quotient.mk (B (word_append w z).1) +
           B (z.1++u) ⊗ₜ[k] Submodule.Quotient.mk (B w.1))).1
      simp only [map_add,map_sub,Submodule.coe_add,Submodule.coe_sub,one_tensor_coordinates_word]
      simp [faces,rest_faces,alternating_sum]
      abel

end ActualAlgebra

section TensorAlgebra
open TensorAlgebraHochschildZero
variable (V : Type*) [AddCommGroup V] [Module k V]
variable (b : Basis α k V)

/-- For A=T_k(V) the exactness above applies to the real tensor algebra
in arbitrary characteristic. Thus normalized bar HH_i(A)=0 for i≥2. -/
theorem tensor_algebra_higher_hh_vanishes (n : ℕ) :
    LinearMap.range (tensor_bar_boundary k α (TensorAlgebra k V)
      (tensor_word_basis k α V b) (tensor_word_basis_nil k α V b) (n+2)) =
      LinearMap.ker (tensor_bar_boundary k α (TensorAlgebra k V)
        (tensor_word_basis k α V b) (tensor_word_basis_nil k α V b) (n+1)) :=
  tensor_bar_higher_exact k α (TensorAlgebra k V) (tensor_word_basis k α V b)
    (tensor_word_basis_nil k α V b) n

end TensorAlgebra
end MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildHigher
