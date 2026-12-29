import MathLibrary.InformationTheory.PrefixCoding.HuffmanOptimality.TreeContexts

/-!
# Deepest sibling exchange and contraction

Move a least-weight leaf into one of the two deepest positions, then hold
that position fixed while moving the other least-weight leaf into its sibling.
-/

namespace MathLibrary.InformationTheory.PrefixCoding.FullTree

variable {α : Type*}

/-- A subtree consisting of a pair of sibling leaves. -/
def siblings (a b : α) : FullTree α := .fork (.leaf a) (.leaf b)

/-- Math Workspace anchor: #h-047a1f3d0cb087a2

Exchanging the leaf outside the hole with its chosen sibling slot changes
weighted length by the weight difference times the depth difference.
-/
theorem sibling_swap_cost {c c' : Context α} {a x y : α} {d : ℕ}
    (h : c.ReplacesOutside c' a (.leaf x) d) (w : α → ℝ) :
    (c'.fill (siblings a y)).costAt w 0 - (c.fill (siblings x y)).costAt w 0 =
      (w a - w x) * ((c.depth : ℝ) + 1 - d) := by
  calc
    _ = ((c'.fill (siblings a y)).costAt w 0 - (c.fill (siblings a y)).costAt w 0) +
        ((c.fill (siblings a y)).costAt w 0 - (c.fill (siblings x y)).costAt w 0) := by ring
    _ = _ := by
      rw [h.cost_gap, c.costAt_fill_gap]
      simp only [siblings, costAt, Nat.zero_add]
      push_cast
      ring

/-- Moving a lighter leaf into a deeper sibling slot cannot increase cost. -/
theorem sibling_swap_le {c c' : Context α} {a x y : α} {d : ℕ}
    (h : c.ReplacesOutside c' a (.leaf x) d) (w : α → ℝ)
    (hw : w a ≤ w x) (hd : d ≤ c.depth + 1) :
    (c'.fill (siblings a y)).costAt w 0 ≤ (c.fill (siblings x y)).costAt w 0 := by
  have hd' : (d : ℝ) ≤ (c.depth : ℝ) + 1 := by exact_mod_cast hd
  apply sub_nonpos.mp
  rw [sibling_swap_cost h]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (sub_nonneg.mpr hd')

private theorem flip_siblings_cost (c : Context α) (a b : α) (w : α → ℝ) :
    (c.fill (siblings a b)).costAt w 0 = (c.fill (siblings b a)).costAt w 0 := by
  rw [← sub_eq_zero, c.costAt_fill_gap]
  simp [siblings, costAt, add_comm]

private theorem flip_siblings_height (c : Context α) (a b : α) :
    (c.fill (siblings a b)).height = (c.fill (siblings b a)).height :=
  c.fill_height_congr rfl

private theorem flip_siblings_bag (c : Context α) (a b : α) :
    (c.fill (siblings a b)).leafBag = (c.fill (siblings b a)).leafBag := by
  simp [siblings, add_comm]

private theorem replace_left_sibling (c : Context α) {a x y : α}
    (ha : a ∈ c.outside) (w : α → ℝ) (hw : w a ≤ w x)
    (hh : (c.fill (siblings x y)).height = c.depth + 1) :
    ∃ c' : Context α, c'.depth = c.depth ∧
      (c'.fill (siblings a y)).leafBag = (c.fill (siblings x y)).leafBag ∧
      (c'.fill (siblings a y)).height = c.depth + 1 ∧
      (c'.fill (siblings a y)).costAt w 0 ≤ (c.fill (siblings x y)).costAt w 0 := by
  obtain ⟨c', d, h⟩ := c.replaceOutside ha (.leaf x)
  refine ⟨c', h.depth_eq, ?_, ?_, ?_⟩
  · have hb : c'.outside + {a} = c.outside + {x} := by simpa using h.bag_eq
    simp only [Context.leafBag_fill, siblings, leafBag_fork, leafBag_leaf]
    calc
      _ = (c'.outside + {a}) + {y} := by ac_rfl
      _ = _ := by rw [hb]; ac_rfl
  · calc
      _ = (c.fill (siblings a y)).height := h.same_height rfl _
      _ = (c.fill (siblings x y)).height := c.fill_height_congr rfl
      _ = _ := hh
  · have hd : d ≤ c.depth + 1 := (h.location (siblings x y)).depth_le_height.trans_eq hh
    exact sibling_swap_le h w hw hd

private theorem put_least_on_left (c : Context α) {a x y : α} (w : α → ℝ)
    (hmem : a ∈ (c.fill (siblings x y)).leafBag) (hw : w a ≤ w x)
    (hh : (c.fill (siblings x y)).height = c.depth + 1) :
    ∃ c' : Context α, ∃ y' : α, c'.depth = c.depth ∧
      (c'.fill (siblings a y')).leafBag = (c.fill (siblings x y)).leafBag ∧
      (c'.fill (siblings a y')).height = c.depth + 1 ∧
      (c'.fill (siblings a y')).costAt w 0 ≤ (c.fill (siblings x y)).costAt w 0 := by
  classical
  by_cases hax : a = x
  · subst x
    exact ⟨c, y, rfl, rfl, hh, le_rfl⟩
  · by_cases hay : a = y
    · subst y
      exact ⟨c, x, rfl, flip_siblings_bag c a x, (flip_siblings_height c a x).trans hh,
        (flip_siblings_cost c a x w).le⟩
    · have hout : a ∈ c.outside := by
        simpa [siblings, Multiset.mem_add, hax, hay] using hmem
      obtain ⟨c', hdep, hb, hh', hc⟩ := replace_left_sibling c hout w hw hh
      exact ⟨c', y, hdep, hb, hh', hc⟩

/-- The two selected smallest labels can occupy deepest sibling leaves
without increasing cost. Comparators need not already be optimal. -/
theorem deepest_siblings_for_two_least (t : FullTree α) (w : α → ℝ) (a b : α) (rest : Multiset α)
    (hbag : t.leafBag = {a} + ({b} + rest)) (hab : w a ≤ w b)
    (hmin : ∀ z ∈ rest, w b ≤ w z) :
    ∃ c : Context α,
      (c.fill (siblings a b)).leafBag = t.leafBag ∧
      (c.fill (siblings a b)).costAt w 0 ≤ t.costAt w 0 ∧ c.depth + 1 = t.height := by
  classical
  have hpos : 0 < t.height := by
    cases t with
    | fork l r => simp [height]
    | leaf i =>
      have hcard := congrArg Multiset.card hbag
      simp at hcard
  obtain ⟨c, x, y, hl, hh⟩ := exists_deepest_siblings t hpos
  change t = c.fill (siblings x y) at hl
  subst t
  have hleast : ∀ q ∈ (c.fill (siblings x y)).leafBag, w a ≤ w q := by
    intro q hq
    rw [hbag] at hq
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl | hm
    · exact le_rfl
    · exact hab
    · exact hab.trans (hmin q hm)
  have ha : a ∈ (c.fill (siblings x y)).leafBag := by simp [hbag]
  have hx : x ∈ (c.fill (siblings x y)).leafBag := by simp [siblings]
  obtain ⟨c', y', hdepth, hbag', hh', hcost⟩ := put_least_on_left c w ha (hleast x hx) hh
  by_cases hy : b = y'
  · subst y'
    exact ⟨c', hbag', hcost, by rw [hdepth, hh]⟩
  · have hboth := hbag'.trans hbag
    have hremaining : {y'} + c'.outside = {b} + rest := by
      simp only [Context.leafBag_fill, siblings, leafBag_fork, leafBag_leaf, add_assoc] at hboth
      exact add_left_cancel hboth
    have hbOut : b ∈ c'.outside := by
      have hm : b ∈ ({y'} : Multiset α) + c'.outside := by rw [hremaining]; simp
      exact (Multiset.mem_add.mp hm).resolve_left (by simpa using hy)
    have hby : w b ≤ w y' := by
      have hm : y' ∈ ({b} : Multiset α) + rest := by rw [← hremaining]; simp
      exact hmin y' ((Multiset.mem_add.mp hm).resolve_left (by simpa using Ne.symm hy))
    have hflipped : (c'.fill (siblings y' a)).height = c'.depth + 1 :=
      (flip_siblings_height c' y' a).trans (hh'.trans (congrArg (· + 1) hdepth.symm))
    obtain ⟨c'', hdep, hnewBag, _, hnewCost⟩ := replace_left_sibling c' hbOut w hby hflipped
    refine ⟨c'', ?_, ?_, ?_⟩
    · exact (flip_siblings_bag c'' a b).trans
        (hnewBag.trans ((flip_siblings_bag c' y' a).trans hbag'))
    · exact (flip_siblings_cost c'' a b w).le.trans
        (hnewCost.trans ((flip_siblings_cost c' y' a w).le.trans hcost))
    · rw [hdep, hdepth, hh]

/-- The deepest-sibling exchange applies to either ordering of a selected pair
of smallest weights, including ties. -/
theorem deepest_siblings_for_two_minima (t : FullTree α) (w : α → ℝ) (a b : α) (rest : Multiset α)
    (hbag : t.leafBag = {a} + ({b} + rest))
    (hmin : ∀ z ∈ rest, w a ≤ w z ∧ w b ≤ w z) :
    ∃ c : Context α,
      (c.fill (siblings a b)).leafBag = t.leafBag ∧
      (c.fill (siblings a b)).costAt w 0 ≤ t.costAt w 0 ∧ c.depth + 1 = t.height := by
  rcases le_total (w a) (w b) with hab | hba
  · exact deepest_siblings_for_two_least t w a b rest hbag hab (fun z hz => (hmin z hz).2)
  · have hswap : t.leafBag = {b} + ({a} + rest) := by rw [hbag]; ac_rfl
    obtain ⟨c, hb, hc, hh⟩ :=
      deepest_siblings_for_two_least t w b a rest hswap hba (fun z hz => (hmin z hz).1)
    exact ⟨c, (flip_siblings_bag c a b).trans hb, (flip_siblings_cost c a b w).le.trans hc, hh⟩

/-- Contracting a pair of sibling leaves lowers weighted length by their combined
weight. In reverse, expanding the combined leaf incurs the same increment. -/
theorem contract_siblings_cost (c : Context α) (a b combined : α) (w : α → ℝ)
    (hw : w combined = w a + w b) :
    (c.fill (siblings a b)).costAt w 0 =
      (c.fill (.leaf combined)).costAt w 0 + (w a + w b) := by
  have h := c.costAt_fill_gap (siblings a b) (.leaf combined) w 0
  simp only [siblings, costAt, Nat.zero_add, hw] at h
  push_cast at h
  unfold siblings
  nlinarith

/-- A contracted optimum remains optimal, since any competing contracted tree
can be expanded at one occurrence of the combined weight. -/
theorem contracted_optimum (c : Context ℝ) (a b : ℝ)
    (hopt : ∀ t : FullTree ℝ, t.leafBag = (c.fill (siblings a b)).leafBag →
      (c.fill (siblings a b)).costAt id 0 ≤ t.costAt id 0)
    (other : FullTree ℝ) (hother : other.leafBag = (c.fill (.leaf (a + b))).leafBag) :
    (c.fill (.leaf (a + b))).costAt id 0 ≤ other.costAt id 0 := by
  have hm : a + b ∈ other.leafBag := by rw [hother]; simp
  obtain ⟨d, hd⟩ := Context.exists_of_mem_leafBag hm
  have hout : d.outside = c.outside := by
    rw [← hd] at hother
    simp only [Context.leafBag_fill, leafBag_leaf] at hother
    exact add_left_cancel hother
  have hex : (d.fill (siblings a b)).leafBag = (c.fill (siblings a b)).leafBag := by
    simp only [Context.leafBag_fill, hout]
  have hcompare := hopt (d.fill (siblings a b)) hex
  rw [contract_siblings_cost c a b (a + b) id rfl,
      contract_siblings_cost d a b (a + b) id rfl, hd] at hcompare
  exact (add_le_add_iff_right _).mp hcompare

end MathLibrary.InformationTheory.PrefixCoding.FullTree
