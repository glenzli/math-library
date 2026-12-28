import MathLibrary.HomologicalAlgebra.ExtensionClassification
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Unsigned lifts of projective-resolution cocycles and Yoneda products

The textbook records the ordinary descending-complex coordinates of actual
extension classes. We use exact syzygy rows rather than indiscriminately
identifying those coordinates with a differently signed shift convention.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Category
open MathLibrary.HomologicalAlgebra.ExtensionClassification

namespace MathLibrary.HomologicalAlgebra.YonedaUnsignedResolutionLift

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A : C}
variable (P : ProjectiveResolution A)

/-- The literal syzygy object: the augmentation kernel in degree 1 and the
kernel of the preceding differential in every higher positive degree. -/
noncomputable def K : ℕ → C
  | 0 => A
  | 1 => kernel (P.π.f 0)
  | n+2 => kernel (P.complex.d (n+1) n)

noncomputable def inc : (n : ℕ) → K P (n+1) ⟶ P.complex.X n
  | 0 => kernel.ι (P.π.f 0)
  | n+1 => kernel.ι (P.complex.d (n+1) n)

noncomputable def q : (n : ℕ) → P.complex.X n ⟶ K P n
  | 0 => P.π.f 0
  | 1 => kernel.lift (P.π.f 0) (P.complex.d 1 0) P.complex_d_comp_π_f_zero
  | n+2 => kernel.lift (P.complex.d (n+1) n) (P.complex.d (n+2) (n+1))
      (P.complex.d_comp_d _ _ _)

instance incMono (n : ℕ) : Mono (inc P n) := by
  cases n with
  | zero => exact (inferInstance : Mono (kernel.ι (P.π.f 0)))
  | succ n => exact (inferInstance : Mono (kernel.ι (P.complex.d (n+1) n)))

/-- The actual differential is the quotient map onto the syzygy followed
by its inclusion. -/
theorem q_inc (n : ℕ) : q P (n+1) ≫ inc P n = P.complex.d (n+1) n := by
  cases n <;> exact kernel.lift_ι _ _ _

theorem exactZero :
    (ShortComplex.mk (P.complex.d 1 0) (P.π.f 0) P.complex_d_comp_π_f_zero).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ P.isColimitCokernelCofork

instance qEpi (n : ℕ) : Epi (q P n) := by
  cases n with
  | zero => change Epi (P.π.f 0); infer_instance
  | succ n =>
    cases n with
    | zero =>
      have e := LongExtension.seamFactor (exactZero P)
      have he : e.val = q P 1 := (cancel_mono (inc P 0)).mp
        (e.property.1.trans (q_inc P 0).symm)
      rw [← he]
      exact e.property.2
    | succ n =>
      have e := LongExtension.seamFactor (P.exact_succ n)
      have he : e.val = q P (n+2) := (cancel_mono (inc P (n+1))).mp
        (e.property.1.trans (q_inc P (n+1)).symm)
      rw [← he]
      exact e.property.2

theorem inc_q_zero (n : ℕ) : inc P n ≫ q P n = 0 := by
  cases n with
  | zero => exact kernel.condition _
  | succ n =>
    apply (cancel_mono (inc P n)).mp
    rw [assoc,q_inc,zero_comp]
    exact kernel.condition _

/-- Each actual projective term lies in a genuine short exact syzygy row. -/
noncomputable def row (n : ℕ) : Extension (K P (n+1)) (K P n) := by
  let S := ShortComplex.mk (inc P n) (q P n) (inc_q_zero P n)
  have lim : IsLimit (KernelFork.ofι S.f S.zero) := by
    cases n with
    | zero => exact kernelIsKernel _
    | succ n =>
      refine Fork.IsLimit.mk _ (fun s =>
        kernel.lift (P.complex.d (n+1) n) s.ι ?_) ?_ ?_
      · change s.ι ≫ P.complex.d (n+1) n = 0
        rw [← q_inc P n,← assoc]
        have h : s.ι ≫ q P (n+1) = 0 := by simpa only [comp_zero] using Fork.condition s
        rw [h,zero_comp]
      · intro s
        exact kernel.lift_ι _ _ _
      · intro s m h
        apply (cancel_mono (inc P (n+1))).mp
        exact h.trans (kernel.lift_ι _ _ _).symm
  exact ⟨_,S.f,S.g,S.zero,ShortComplex.ShortExact.mk'
    (S.exact_of_f_is_kernel lim)
    (by change Mono (inc P n);infer_instance)
    (by change Epi (q P n);infer_instance)⟩

/-- Any genuine cocycle descends to the actual syzygy, by epicity of the
preceding quotient and the cokernel universal property. -/
noncomputable def coordinate {Y : C} (n : ℕ) (c : P.complex.X n ⟶ Y)
    (hc : P.complex.d (n+1) n ≫ c = 0) : K P n ⟶ Y := by
  have h : inc P n ≫ c = 0 := by
    apply (cancel_epi (q P (n+1))).mp
    rw [← assoc,q_inc,hc,comp_zero]
  exact (row P n).exact.exact.desc c h

theorem q_coordinate {Y : C} (n : ℕ) (c : P.complex.X n ⟶ Y)
    (hc : P.complex.d (n+1) n ≫ c = 0) :
    q P n ≫ coordinate P n c hc = c :=
  (row P n).exact.exact.g_desc _ _

/-- The actual unsigned homotopy-compatible lifting equations, in the
descending indexing convention of the source. -/
structure UnsignedLift (d : ℕ) (c : P.complex.X d ⟶ A) where
  L : ∀ j : ℕ, P.complex.X (d+j) ⟶ P.complex.X j
  aug : L 0 ≫ q P 0 = c
  commute : ∀ j, L (j+1) ≫ P.complex.d (j+1) j =
      P.complex.d (d+j+1) (d+j) ≫ L j


/-- A single stage of the recursively chosen lift, with the precise
annihilation needed to construct the next stage. -/
structure LiftStage (d j : ℕ) where
  l : P.complex.X (d+j) ⟶ P.complex.X j
  killed : P.complex.d (d+j+1) (d+j) ≫ l ≫ q P j = 0

noncomputable abbrev liftInitial (d : ℕ) (c : P.complex.X d ⟶ A)
    (hc : P.complex.d (d+1) d ≫ c = 0) : LiftStage P d 0 := by
  let l : P.complex.X d ⟶ P.complex.X 0 :=
    @Projective.factorThru C _ (P.complex.X d) (K P 0) (P.complex.X 0)
      (P.projective d) c (q P 0) (qEpi P 0)
  have hl : l ≫ q P 0 = c :=
    @Projective.factorThru_comp C _ (P.complex.X d) (K P 0) (P.complex.X 0)
      (P.projective d) c (q P 0) (qEpi P 0)
  refine ⟨l,?_⟩
  change P.complex.d (d+1) d ≫ l ≫ q P 0 = 0
  rw [hl]
  exact hc

theorem liftInitial_aug (d : ℕ) (c : P.complex.X d ⟶ A)
    (hc : P.complex.d (d+1) d ≫ c = 0) :
    (liftInitial P d c hc).l ≫ q P 0 = c :=
  @Projective.factorThru_comp C _ (P.complex.X d) (K P 0) (P.complex.X 0)
    (P.projective d) c (q P 0) (qEpi P 0)

/-- The intermediate map into the actual kernel row. -/
noncomputable def liftKernel {d j : ℕ} (S : LiftStage P d j) :
    P.complex.X (d+j+1) ⟶ K P (j+1) :=
  (row P j).exact.exact.lift
    (P.complex.d (d+j+1) (d+j) ≫ S.l)
    ((assoc _ _ _).trans S.killed)

theorem liftKernel_inc {d j : ℕ} (S : LiftStage P d j) :
    liftKernel P S ≫ inc P j = P.complex.d (d+j+1) (d+j) ≫ S.l :=
  (row P j).exact.exact.lift_f _ _

noncomputable abbrev liftNext {d j : ℕ} (S : LiftStage P d j) : LiftStage P d (j+1) := by
  letI := P.projective (d+j+1)
  let l := Projective.factorThru (liftKernel P S) (q P (j+1))
  refine ⟨l,?_⟩
  rw [Projective.factorThru_comp]
  apply (cancel_mono (inc P j)).mp
  rw [assoc,liftKernel_inc,zero_comp]
  change P.complex.d (d+j+2) (d+j+1) ≫
    P.complex.d (d+j+1) (d+j) ≫ S.l = 0
  rw [← assoc,P.complex.d_comp_d,zero_comp]

theorem liftNext_comm {d j : ℕ} (S : LiftStage P d j) :
    (liftNext P S).l ≫ P.complex.d (j+1) j =
      P.complex.d (d+j+1) (d+j) ≫ S.l := by
  letI := P.projective (d+j+1)
  rw [← q_inc P j,← assoc]
  change (Projective.factorThru (liftKernel P S) (q P (j+1)) ≫ q P (j+1)) ≫ inc P j = _
  rw [Projective.factorThru_comp,liftKernel_inc]

/-- All stages are chosen consistently by ordinary recursion. -/
noncomputable def chosenStage (d : ℕ) (c : P.complex.X d ⟶ A)
    (hc : P.complex.d (d+1) d ≫ c = 0) (j : ℕ) : LiftStage P d j :=
  Nat.rec (liftInitial P d c hc) (fun _ s => liftNext P s) j

/-- Actual lift existence for every cocycle and every nonnegative degree,
with the textbook unsigned commutation formula. -/
noncomputable def chooseLift (d : ℕ) (c : P.complex.X d ⟶ A)
    (hc : P.complex.d (d+1) d ≫ c = 0) : UnsignedLift P d c := by
  refine ⟨fun j => (chosenStage P d c hc j).l,?_,?_⟩
  · exact liftInitial_aug P d c hc
  · intro j
    exact liftNext_comm P (chosenStage P d c hc j)

/-- Given an arbitrary valid lift, the induced map on each genuine syzygy
is obtained by the cokernel universal property. -/
noncomputable def liftOnK {d : ℕ} {c : P.complex.X d ⟶ A}
    (L : UnsignedLift P d c) (j : ℕ) : K P (d+j) ⟶ K P j := by
  have h : inc P (d+j) ≫ L.L j ≫ q P j = 0 := by
    apply (cancel_epi (q P (d+j+1))).mp
    rw [← assoc,q_inc,← assoc,← L.commute j,assoc]
    have hz : P.complex.d (j+1) j ≫ q P j = 0 := by
      rw [← q_inc P j,assoc,inc_q_zero,comp_zero]
    rw [hz,comp_zero,comp_zero]
  exact (row P (d+j)).exact.exact.desc (L.L j ≫ q P j) h

theorem liftOnK_q {d : ℕ} {c : P.complex.X d ⟶ A}
    (L : UnsignedLift P d c) (j : ℕ) :
    q P (d+j) ≫ liftOnK P L j = L.L j ≫ q P j :=
  (row P (d+j)).exact.exact.g_desc _ _

theorem liftOnK_inc {d : ℕ} {c : P.complex.X d ⟶ A}
    (L : UnsignedLift P d c) (j : ℕ) :
    liftOnK P L (j+1) ≫ inc P j = inc P (d+j) ≫ L.L j := by
  apply (cancel_epi (q P (d+j+1))).mp
  calc
    q P (d+j+1) ≫ liftOnK P L (j+1) ≫ inc P j =
      (L.L (j+1) ≫ q P (j+1)) ≫ inc P j := by
        rw [← assoc]
        exact congrArg (fun f => f ≫ inc P j) (liftOnK_q P L (j+1))
    _ = L.L (j+1) ≫ P.complex.d (j+1) j := by rw [assoc,q_inc]
    _ = P.complex.d (d+j+1) (d+j) ≫ L.L j := L.commute j
    _ = q P (d+j+1) ≫ inc P (d+j) ≫ L.L j := by rw [← assoc,q_inc]

/-- The unsigned lift induces genuine maps of each short exact syzygy
row, preserving exactly the source's unsign-shifted differential. -/
noncomputable def liftRowMap {d : ℕ} {c : P.complex.X d ⟶ A}
    (L : UnsignedLift P d c) (j : ℕ) :
    Extension.Map (row P (d+j)) (row P j)
      (liftOnK P L (j+1)) (liftOnK P L j) :=
  ⟨L.L j,(liftOnK_inc P L j).symm,(liftOnK_q P L j).symm⟩

theorem liftOnK_zero {d : ℕ} {c : P.complex.X d ⟶ A}
    (hc : P.complex.d (d+1) d ≫ c = 0) (L : UnsignedLift P d c) :
    liftOnK P L 0 = coordinate P d c hc := by
  apply (cancel_epi (q P d)).mp
  calc
    q P d ≫ liftOnK P L 0 = L.L 0 ≫ q P 0 := liftOnK_q P L 0
    _ = c := L.aug
    _ = q P d ≫ coordinate P d c hc := (q_coordinate P d c hc).symm

/-- The class of the literal truncated projective resolution, with its
initial syzygy retained. This is formed by Yoneda composition of the
actual short exact rows, not by importing a signed shift convention. -/
noncomputable def truncClass : (n : ℕ) → Ext A (K P n) n
  | 0 => Ext.mk₀ (𝟙 A)
  | n+1 => (truncClass n).comp (row P n).classOf rfl

/-- Cocycles are interpreted in the source's unsigned coordinates by
pushing out the actual truncation at the syzygy map. -/
noncomputable def unsignedClass {Y : C} (n : ℕ) (c : P.complex.X n ⟶ Y)
    (hc : P.complex.d (n+1) n ≫ c = 0) : Ext A Y n :=
  (truncClass P n).comp (Ext.mk₀ (coordinate P n c hc)) (add_zero n)

/-- The truncated class paired with the induced syzygy map is precisely
the class obtained by the actual compositional Yoneda operation. -/
theorem lifted_truncClass {d : ℕ} {c : P.complex.X d ⟶ A}
    (hc : P.complex.d (d+1) d ≫ c = 0) (L : UnsignedLift P d c) (j : ℕ) :
    (truncClass P (d+j)).comp (Ext.mk₀ (liftOnK P L j)) (add_zero (d+j)) =
      (unsignedClass P d c hc).comp (truncClass P j) rfl := by
  induction j with
  | zero =>
    rw [liftOnK_zero P hc L]
    change unsignedClass P d c hc =
      (unsignedClass P d c hc).comp (Ext.mk₀ (𝟙 A)) _
    simp
  | succ j ih =>
    have H := (liftRowMap P L j).class_naturality
    change ((truncClass P (d+j)).comp (row P (d+j)).classOf rfl).comp
      (Ext.mk₀ (liftOnK P L (j+1))) (show d+j+1+0=d+j+1 by omega) =
      (unsignedClass P d c hc).comp ((truncClass P j).comp (row P j).classOf rfl) rfl
    rw [Ext.comp_assoc _ _ _ (show d+j+1=d+j+1 by rfl) (add_zero 1) (by omega)]
    rw [H]
    rw [← Ext.comp_assoc _ _ _ (add_zero (d+j)) (zero_add 1) (by omega)]
    rw [ih]
    exact Ext.comp_assoc _ _ _ rfl rfl rfl

/-- The source product representative is always a real cocycle. -/
theorem product_cocycle {d e : ℕ} {c : P.complex.X d ⟶ A}
    (L : UnsignedLift P d c) (b : P.complex.X e ⟶ A)
    (hb : P.complex.d (e+1) e ≫ b = 0) :
    P.complex.d (d+e+1) (d+e) ≫ L.L e ≫ b = 0 := by
  rw [← assoc,← L.commute e,assoc,hb,comp_zero]

/-- The induced syzygy map for the product is the composite of the
induced lift map and the original left-hand syzygy coordinate. -/
theorem product_coordinate {d e : ℕ} {c : P.complex.X d ⟶ A}
    (L : UnsignedLift P d c) (b : P.complex.X e ⟶ A)
    (hb : P.complex.d (e+1) e ≫ b = 0) :
    coordinate P (d+e) (L.L e ≫ b) (product_cocycle P L b hb) =
      liftOnK P L e ≫ coordinate P e b hb := by
  apply (cancel_epi (q P (d+e))).mp
  rw [q_coordinate,← assoc,liftOnK_q,assoc,q_coordinate]

/-- Actual Yoneda composition of the two unsigned source cocycle classes
is represented by b∘L_e, with exactly the source multiplication order. -/
theorem unsigned_product {d e : ℕ} (c : P.complex.X d ⟶ A)
    (hc : P.complex.d (d+1) d ≫ c = 0) (b : P.complex.X e ⟶ A)
    (hb : P.complex.d (e+1) e ≫ b = 0) (L : UnsignedLift P d c) :
    (unsignedClass P d c hc).comp (unsignedClass P e b hb) rfl =
      unsignedClass P (d+e) (L.L e ≫ b) (product_cocycle P L b hb) := by
  change (unsignedClass P d c hc).comp (unsignedClass P e b hb) rfl =
    (truncClass P (d+e)).comp (Ext.mk₀ (coordinate P (d+e) (L.L e ≫ b)
      (product_cocycle P L b hb))) (add_zero (d+e))
  rw [product_coordinate]
  rw [← Ext.mk₀_comp_mk₀]
  rw [← Ext.comp_assoc _ _ _ (add_zero (d+e)) (zero_add 0) (by omega)]
  rw [lifted_truncClass P hc L e]
  rw [Ext.comp_assoc _ _ _ rfl (add_zero e) (by omega)]
  rfl

/-- Appending a row on the left of a genuine long extension literally
splices its exact chain with that single short exact row. -/
noncomputable def snoc {Y : C} : {B X : C} → {n : ℕ} →
    LongExtension B X n → Extension Y B → LongExtension Y X (n+1)
  | _, _, _, .one S, T => .cons S (.one T)
  | _, _, _, .cons S U, T => .cons S (snoc U T)

theorem snoc_class {Y B X : C} {n : ℕ}
    (S : LongExtension B X n) (T : Extension Y B) :
    (snoc S T).classOf = S.classOf.comp T.classOf rfl := by
  induction S with
  | one S => rfl
  | cons S U ih =>
    simp only [snoc,LongExtension.classOf,ih]
    exact (Ext.comp_assoc _ _ _ (by omega) (by omega) (by omega)).symm

/-- The actual finite exact truncation with its final kernel, represented
by adjacent short exact rows. -/
noncomputable def truncExtension : (n : ℕ) → LongExtension (K P (n+1)) A n
  | 0 => .one (row P 0)
  | n+1 => snoc (truncExtension n) (row P (n+1))

theorem trunc_class_actual (n : ℕ) :
    (truncExtension P n).classOf = truncClass P (n+1) := by
  induction n with
  | zero => change (row P 0).classOf = (Ext.mk₀ (𝟙 A)).comp (row P 0).classOf _; simp
  | succ n ih =>
    rw [truncExtension,snoc_class,ih,truncClass]
    rfl

/-- The unsigned coordinate is the actual class of the pushed-out
truncation, as in the source, not an arbitrary reparametrization. -/
theorem unsignedClass_actual {Y : C} (n : ℕ)
    (c : P.complex.X (n+1) ⟶ Y) (hc : P.complex.d (n+2) (n+1) ≫ c = 0) :
    unsignedClass P (n+1) c hc =
      ((truncExtension P n).push (coordinate P (n+1) c hc)).classOf := by
  rw [LongExtension.push_class, trunc_class_actual, unsignedClass]

/-- Actual composition with each projective syzygy row is bijective in
positive Ext degrees, by the real long exact sequence and projectivity. -/
theorem rowShift_bijective {Y : C} (n e p : ℕ) (he : 0<e) (h : 1+e=p) :
    Function.Bijective (fun z : Ext (K P (n+1)) Y e =>
      (row P n).classOf.comp z h) := by
  letI : Projective (row P n).E := P.projective n
  constructor
  · intro x y hxy
    dsimp only at hxy
    have hz : (row P n).classOf.comp (x-y) h = 0 := by
      rw [sub_eq_add_neg,Ext.comp_add,Ext.comp_neg,hxy,add_neg_cancel]
    obtain ⟨z,hz'⟩ := Ext.contravariant_sequence_exact₁ (row P n).exact Y (x-y) h hz
    have hz0 : z=0 := by
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
      exact Ext.eq_zero_of_projective z
    rw [hz0,Ext.comp_zero] at hz'
    exact sub_eq_zero.mp hz'.symm
  · intro x
    have hz : (Ext.mk₀ (row P n).p).comp x (zero_add p) = 0 := by
      have hp : 0<p := by omega
      obtain ⟨p',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
      exact Ext.eq_zero_of_projective _
    exact Ext.contravariant_sequence_exact₃ (row P n).exact Y x hz h

/-- All successive projective rows leave positive-degree extensions
bijective after raising the degree. -/
theorem truncComp_bijective_positive {Y : C} (n e p : ℕ)
    (he : 0<e) (h : n+e=p) :
    Function.Bijective (fun z : Ext (K P n) Y e =>
      (truncClass P n).comp z h) := by
  induction n generalizing e p with
  | zero =>
    have h' : e=p := (zero_add e).symm.trans h
    cases h'
    have H (z : Ext (K P 0) Y e) : (truncClass P 0).comp z (zero_add e) = z := by
      exact Ext.mk₀_id_comp z
    constructor
    · intro x y hxy
      exact (H x).symm.trans (hxy.trans (H y))
    · intro z
      exact ⟨z,H z⟩
  | succ n ih =>
    have h₁ : 1+e=e+1 := by omega
    have h₂ : n+(e+1)=p := by omega
    have hr := rowShift_bijective (Y := Y) P n e (e+1) he h₁
    have ht := ih (e+1) p (by omega) h₂
    have H := ht.comp hr
    convert H using 1
    funext z
    exact Ext.comp_assoc _ _ _ rfl h₁ (by omega)

/-- The kernel of the coordinate-to-Ext map is precisely restriction
from the preceding projective term, by the actual LES. -/
theorem rowCoordinate_zero_iff {Y : C} (n : ℕ) (h : K P (n+1) ⟶ Y) :
    (row P n).classOf.comp (Ext.mk₀ h) (add_zero 1) = 0 ↔
      ∃ t : P.complex.X n ⟶ Y, inc P n ≫ t = h := by
  constructor
  · intro hz
    obtain ⟨z,hz'⟩ := Ext.contravariant_sequence_exact₁ (row P n).exact Y (Ext.mk₀ h)
      (n₁ := 1) (by omega) hz
    obtain ⟨t,rfl⟩ := (Ext.mk₀_bijective (P.complex.X n) Y).2 z
    refine ⟨t,(Ext.mk₀_bijective _ _).1 ?_⟩
    change Ext.mk₀ (inc P n ≫ t) = Ext.mk₀ h
    rw [← Ext.mk₀_comp_mk₀]
    exact hz'
  · rintro ⟨t,ht⟩
    rw [← ht,← Ext.mk₀_comp_mk₀,← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (by omega)]
    have H : (row P n).classOf.comp (Ext.mk₀ (inc P n)) (add_zero 1) = 0 :=
      (row P n).exact.extClass_comp
    rw [H,Ext.zero_comp]

/-- No hidden sign choice: the kernel of the unsigned-class map is
exactly the ordinary source coboundaries. -/
theorem unsignedClass_zero_iff {Y : C} (n : ℕ)
    (c : P.complex.X (n+1) ⟶ Y) (hc : P.complex.d (n+2) (n+1) ≫ c = 0) :
    unsignedClass P (n+1) c hc = 0 ↔
      ∃ t : P.complex.X n ⟶ Y, P.complex.d (n+1) n ≫ t = c := by
  rw [unsignedClass,truncClass,Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega)]
  let f := fun z : Ext (K P n) Y 1 => (truncClass P n).comp z (show n+1=n+1 from rfl)
  have hi : Function.Injective f := (truncComp_bijective_positive P n 1 (n+1) (by omega) rfl).1
  have hz : f 0 = 0 := Ext.comp_zero _ _ _ _ _
  change f _ = 0 ↔ _
  rw [← hz,hi.eq_iff,rowCoordinate_zero_iff]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    rw [← q_inc P n,assoc,ht,q_coordinate]
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    apply (cancel_epi (q P (n+1))).mp
    rw [← assoc,q_inc,q_coordinate,ht]

/-- Every genuine positive Ext class arises from an unsigned cycle of the
given projective resolution. -/
theorem unsignedClass_surjective {Y : C} (n : ℕ) (z : Ext A Y (n+1)) :
    ∃ (c : P.complex.X (n+1) ⟶ Y) (hc : P.complex.d (n+2) (n+1) ≫ c = 0),
      unsignedClass P (n+1) c hc = z := by
  obtain ⟨u,hu⟩ := (truncComp_bijective_positive P n 1 (n+1) (by omega) rfl).2 z
  letI : Projective (row P n).E := P.projective n
  have hz : (Ext.mk₀ (row P n).p).comp u (zero_add 1) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨v,hv⟩ := Ext.contravariant_sequence_exact₃ (row P n).exact Y u hz (n₀ := 0) (by omega)
  obtain ⟨h,rfl⟩ := (Ext.mk₀_bijective (K P (n+1)) Y).2 v
  let c := q P (n+1) ≫ h
  have hc : P.complex.d (n+2) (n+1) ≫ c = 0 := by
    rw [← q_inc P (n+1)]
    change (q P (n+2) ≫ inc P (n+1)) ≫ q P (n+1) ≫ h = 0
    rw [assoc,← assoc (inc P (n+1)),inc_q_zero,zero_comp,comp_zero]
  have hcoord : coordinate P (n+1) c hc = h := (cancel_epi (q P (n+1))).mp
    (q_coordinate P (n+1) c hc)
  refine ⟨c,hc,?_⟩
  rw [unsignedClass,truncClass,hcoord,Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega)]
  rw [hv]
  exact hu

/-- The actual additive group of ordinary descending-resolution cocycles. -/
def cycles (Y : C) (n : ℕ) : AddSubgroup (P.complex.X n ⟶ Y) where
  carrier := {c | P.complex.d (n+1) n ≫ c = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change P.complex.d (n+1) n ≫ a = 0 at ha
    change P.complex.d (n+1) n ≫ b = 0 at hb
    change P.complex.d (n+1) n ≫ (a+b) = 0
    rw [Preadditive.comp_add,ha,hb,add_zero]
  neg_mem' := by
    intro c hc
    change P.complex.d (n+1) n ≫ c = 0 at hc
    change P.complex.d (n+1) n ≫ (-c) = 0
    rw [Preadditive.comp_neg,hc,neg_zero]

/-- Boundaries are actual precompositions by the resolution differential. -/
def boundaryMap (Y : C) (n : ℕ) : (P.complex.X n ⟶ Y) →+ cycles P Y (n+1) where
  toFun t := ⟨P.complex.d (n+1) n ≫ t,by
    change P.complex.d (n+2) (n+1) ≫ P.complex.d (n+1) n ≫ t = 0
    rw [← assoc,P.complex.d_comp_d,zero_comp]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' := by
    intro a b
    apply Subtype.ext
    change P.complex.d (n+1) n ≫ (a+b) = P.complex.d (n+1) n ≫ a + P.complex.d (n+1) n ≫ b
    rw [Preadditive.comp_add]

/-- The ordinary cochain cocycles map additively into the actual Ext
group using the source's unsigned extension convention. -/
noncomputable def unsignedClassHom (Y : C) (n : ℕ) :
    cycles P Y n →+ Ext A Y n where
  toFun c := unsignedClass P n c.val c.property
  map_zero' := by
    have h : coordinate P n (0 : P.complex.X n ⟶ Y) (by simp) = 0 := by
      apply (cancel_epi (q P n)).mp
      rw [q_coordinate,comp_zero]
    change (truncClass P n).comp (Ext.mk₀ (coordinate P n 0 _)) _ = 0
    rw [h,Ext.mk₀_zero,Ext.comp_zero]
  map_add' := by
    intro a b
    have h : coordinate P n (a+b).val (a+b).property =
        coordinate P n a.val a.property + coordinate P n b.val b.property := by
      apply (cancel_epi (q P n)).mp
      rw [q_coordinate,Preadditive.comp_add,q_coordinate,q_coordinate]
      rfl
    change (truncClass P n).comp (Ext.mk₀ (coordinate P n (a+b).val (a+b).property)) _ =
      (truncClass P n).comp (Ext.mk₀ (coordinate P n a.val a.property)) _ +
      (truncClass P n).comp (Ext.mk₀ (coordinate P n b.val b.property)) _
    rw [h,Ext.mk₀_add,Ext.comp_add]

/-- Its kernel is exactly the usual, unsigned coboundary subgroup. -/
theorem unsignedClass_ker (Y : C) (n : ℕ) :
    (unsignedClassHom P Y (n+1)).ker = (boundaryMap P Y n).range := by
  ext c
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  change unsignedClass P (n+1) c.val c.property = 0 ↔
    ∃ t, boundaryMap P Y n t=c
  rw [unsignedClass_zero_iff]
  exact ⟨fun ⟨t,ht⟩ => ⟨t,Subtype.ext ht⟩,fun ⟨t,ht⟩ => ⟨t,congrArg Subtype.val ht⟩⟩

theorem unsignedClassHom_surjective (Y : C) (n : ℕ) :
    Function.Surjective (unsignedClassHom P Y (n+1)) := by
  intro z
  obtain ⟨c,hc,hz⟩ := unsignedClass_surjective P n z
  exact ⟨⟨c,hc⟩,hz⟩

/-- The actual quotient of the ordinary cocycles by ordinary coboundaries
is additively isomorphic to the genuine derived Ext. This removes any
possibility of using just a model with insufficiently checked classes. -/
noncomputable def unsignedCohomologyEquiv (Y : C) (n : ℕ) :
    ((cycles P Y (n+1)) ⧸ (boundaryMap P Y n).range) ≃+ Ext A Y (n+1) :=
  (QuotientAddGroup.quotientAddEquivOfEq (unsignedClass_ker P Y n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (unsignedClassHom_surjective P Y n))

/-- The actual quotient equivalence literally sends a cycle representative
to the pushed-out extension class used above. -/
theorem unsignedCohomologyEquiv_mk (Y : C) (n : ℕ) (z : cycles P Y (n+1)) :
    unsignedCohomologyEquiv P Y n (QuotientAddGroup.mk z) =
      unsignedClass P (n+1) z.val z.property := rfl

/-- In degree zero the source coordinate is the actual self/other
homomorphism descending through the augmentation. -/
theorem unsignedClass_zero_degree {Y : C} (c : P.complex.X 0 ⟶ Y)
    (hc : P.complex.d 1 0 ≫ c = 0) :
    unsignedClass P 0 c hc = Ext.mk₀ (coordinate P 0 c hc) := by
  exact Ext.mk₀_id_comp _

/-- The product does not depend on the chosen lift, as it is represented
by the same genuine Ext composition. -/
theorem product_independent_of_lift {d e : ℕ} (c : P.complex.X d ⟶ A)
    (hc : P.complex.d (d+1) d ≫ c = 0) (b : P.complex.X e ⟶ A)
    (hb : P.complex.d (e+1) e ≫ b = 0)
    (L L' : UnsignedLift P d c) :
    unsignedClass P (d+e) (L.L e ≫ b) (product_cocycle P L b hb) =
    unsignedClass P (d+e) (L'.L e ≫ b) (product_cocycle P L' b hb) :=
  (unsigned_product P c hc b hb L).symm.trans (unsigned_product P c hc b hb L')

end MathLibrary.HomologicalAlgebra.YonedaUnsignedResolutionLift
