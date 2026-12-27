import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Tactic.Abel

/-!
# The signed prism identity on vertex words

We use augmented words in the calculation. The degree of a word is its length
minus one, and the prism of the empty word is zero.
-/

namespace MathLibrary.Topology.SimplicialPrism

variable {V W : Type*}

abbrev Chains (V : Type*) := FreeAbelianGroup (List V)

abbrev word (xs : List V) : Chains V := FreeAbelianGroup.of xs

/-- Add a common initial vertex to each term of a word chain. -/
def cone (a : V) : Chains V →+ Chains V :=
  FreeAbelianGroup.lift fun xs => word (a :: xs)

@[simp] theorem cone_word (a : V) (xs : List V) : cone a (word xs) = word (a :: xs) :=
  FreeAbelianGroup.lift_apply_of _ _

/-- Apply a vertex map to every vertex in a word. -/
def mapWord (f : V → W) : Chains V →+ Chains W :=
  FreeAbelianGroup.lift fun xs => word (xs.map f)

@[simp] theorem mapWord_word (f : V → W) (xs : List V) :
    mapWord f (word xs) = word (xs.map f) :=
  FreeAbelianGroup.lift_apply_of _ _

theorem mapWord_cone (f : V → W) (a : V) (c : Chains V) :
    mapWord f (cone a c) = cone (f a) (mapWord f c) := by
  have h : (mapWord f).comp (cone a) = (cone (f a)).comp (mapWord f) := by
    apply FreeAbelianGroup.lift_ext
    intro xs
    simp
  exact DFunLike.congr_fun h c

/-- The alternating face sum on a vertex word, including the augmentation. -/
def boundaryOn : List V → Chains V
  | [] => 0
  | a :: xs => word xs - cone a (boundaryOn xs)

/-- The alternating face differential on word chains. -/
def boundary : Chains V →+ Chains V := FreeAbelianGroup.lift boundaryOn

@[simp] theorem boundary_word (xs : List V) :
    boundary (word xs) = boundaryOn xs :=
  FreeAbelianGroup.lift_apply_of _ _

theorem boundary_cone (a : V) (c : Chains V) :
    boundary (cone a c) = c - cone a (boundary c) := by
  have h : (boundary : Chains V →+ Chains V).comp (cone a) =
      AddMonoidHom.id _ - (cone a).comp boundary := by
    apply FreeAbelianGroup.lift_ext
    intro xs
    simp [boundaryOn]
  exact DFunLike.congr_fun h c

theorem boundary_mapWord (f : V → W) (c : Chains V) :
    boundary (mapWord f c) = mapWord f (boundary c) := by
  have h : (boundary : Chains W →+ Chains W).comp (mapWord f) = (mapWord f).comp boundary := by
    apply FreeAbelianGroup.lift_ext
    intro xs
    induction xs with
    | nil => simp [boundaryOn]
    | cons a xs ih =>
      simp only [AddMonoidHom.comp_apply, mapWord_word, boundary_word, List.map_cons, boundaryOn,
        map_sub, mapWord_cone] at ih ⊢
      rw [ih]
  exact DFunLike.congr_fun h c

theorem boundary_squared (c : Chains V) : boundary (boundary c) = 0 := by
  have h : (boundary : Chains V →+ Chains V).comp boundary = 0 := by
    apply FreeAbelianGroup.lift_ext
    intro xs
    induction xs with
    | nil => simp [boundaryOn]
    | cons a xs ih =>
      change boundary (boundary (cone a (word xs))) = 0
      rw [boundary_cone, map_sub, boundary_cone]
      change boundary (word xs) - (boundary (word xs) - cone a (boundary (boundary (word xs)))) = 0
      rw [show boundary (boundary (word xs)) = 0 from ih, map_zero, sub_zero, sub_self]
  exact DFunLike.congr_fun h c

/-- The degree-raising prism obtained by switching once from f to g. -/
def prismOn (f g : V → W) : List V → Chains W
  | [] => 0
  | a :: xs => word (f a :: g a :: xs.map g) - cone (f a) (prismOn f g xs)

def prism (f g : V → W) : Chains V →+ Chains W :=
  FreeAbelianGroup.lift (prismOn f g)

@[simp] theorem prism_word (f g : V → W) (xs : List V) :
    prism f g (word xs) = prismOn f g xs :=
  FreeAbelianGroup.lift_apply_of _ _

theorem prism_cone (f g : V → W) (a : V) (c : Chains V) :
    prism f g (cone a c) = cone (f a) (cone (g a) (mapWord g c)) - cone (f a) (prism f g c) := by
  have h : (prism f g).comp (cone a) =
      (cone (f a)).comp ((cone (g a)).comp (mapWord g)) - (cone (f a)).comp (prism f g) := by
    apply FreeAbelianGroup.lift_ext
    intro xs
    simp [prismOn]
  exact DFunLike.congr_fun h c

/-- The signed prism identity, before imposing the orientation relations.

Math Workspace anchor: h-528ed72130dda7c9 -/
theorem prism_chain_identity (f g : V → W) (c : Chains V) :
    boundary (prism f g c) + prism f g (boundary c) = mapWord g c - mapWord f c := by
  have h : (boundary : Chains W →+ Chains W).comp (prism f g) + (prism f g).comp boundary =
      mapWord g - mapWord f := by
    apply FreeAbelianGroup.lift_ext
    intro xs
    change boundary (prism f g (word xs)) + prism f g (boundary (word xs)) =
      mapWord g (word xs) - mapWord f (word xs)
    induction xs with
    | nil => simp [prismOn, boundaryOn]
    | cons a xs ih =>
      change boundary (prism f g (cone a (word xs))) + prism f g (boundary (cone a (word xs))) =
        mapWord g (cone a (word xs)) - mapWord f (cone a (word xs))
      calc
        _ = cone (g a) (mapWord g (word xs)) - cone (f a) (mapWord g (word xs)) +
              cone (f a) (boundary (prism f g (word xs)) + prism f g (boundary (word xs))) := by
          simp only [prism_cone, boundary_cone, map_sub, map_add, boundary_mapWord]
          abel
        _ = _ := by
          rw [ih, mapWord_cone, mapWord_cone, map_sub]
          abel
  exact DFunLike.congr_fun h c

end MathLibrary.Topology.SimplicialPrism
