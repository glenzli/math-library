import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! The source cone uses positive projection on the shifted summand.
Mathlib's standard distinguished triangle uses the negative projection.
Here we instantiate the literal positive projection and prove its actual
long-exact connecting map has the sign of the source, with no assumed
comparison. Chain degree n is cochain degree -n as in §2.5. -/
namespace MathLibrary.HomologicalAlgebra.PositiveConeConnectingMap
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
open HomologicalComplex CochainComplex CochainComplex.mappingCone
open CategoryTheory.Preadditive
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
variable {A : Type*} [Category A] [Abelian A]
  {K L : CochainComplex A ℤ} (f : K ⟶ L)

abbrev shifted := K⟦(1:ℤ)⟧
abbrev cone := mappingCone f

def projection : cone f ⟶ shifted (K:=K) :=
  -(triangle f).mor₃

lemma inr_projection : inr f ≫ projection f = 0 := by
  simp [projection]

def coneRow : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (inr f) (projection f) (inr_projection f)

def shiftTermIso (i : ℤ) : (shifted (K:=K)).X i ≅ K.X (i+1) :=
  K.shiftFunctorObjXIso 1 i (i+1) rfl

def sectionAt (i : ℤ) : (shifted (K:=K)).X i ⟶ (cone f).X i :=
  (shiftTermIso (K:=K) i).hom ≫ (inl f).v (i+1) i (by omega)

lemma sectionAt_projection (i : ℤ) :
    sectionAt f i ≫ (projection f).f i = 𝟙 _ := by
  simp [sectionAt,projection,shiftTermIso,inl_v_triangle_mor₃_f]

def coneSplit (i : ℤ) : ((coneRow f).map (eval A (ComplexShape.up ℤ) i)).Splitting where
  s := sectionAt f i
  r := (snd f).v i i (add_zero i)
  f_r := inr_f_snd_v f i
  s_g := sectionAt_projection f i
  id := by
    change (snd f).v i i (add_zero i) ≫ (inr f).f i +
      (projection f).f i ≫ sectionAt f i = 𝟙 _
    simp [ext_from_iff f _ _ rfl,sectionAt,projection,shiftTermIso]

theorem coneRowExact : (coneRow f).ShortExact :=
  shortExact_of_degreewise_shortExact _ (fun i => (coneSplit f i).shortExact)

def shiftedHomologyIso (i : ℤ) : (shifted (K:=K)).homology i ≅ K.homology (i+1) :=
  ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 i (i+1) (by omega)).app K

/-- Concrete closure transported from the shifted complex back to K. -/
lemma shiftCyclesClosed (i : ℤ) :
    (shifted (K:=K)).iCycles i ≫ (shiftTermIso (K:=K) i).hom ≫ K.d (i+1) (i+2)=0 := by
  have h := (shifted (K:=K)).iCycles_d i (i+1)
  change (shifted (K:=K)).iCycles i ≫ (shifted (K:=K)).d i (i+1) = 0 at h
  dsimp [shifted,shiftTermIso,shiftFunctorObjXIso] at h ⊢
  simp only [Linear.comp_units_smul] at h
  have h' : i+1+1=i+2 := by omega
  simp at h
  rw [← h',id_comp]
  exact h

lemma sectionDifferential (i : ℤ) :
    (shifted (K:=K)).iCycles i ≫ sectionAt f i ≫ (cone f).d i (i+1) =
      ((shifted (K:=K)).iCycles i ≫ (shiftTermIso (K:=K) i).hom ≫ f.f (i+1)) ≫ (inr f).f (i+1) := by
  rw [sectionAt,assoc,(show (inl f).v (i+1) i (by omega) ≫ (cone f).d i (i+1) =
      -K.d (i+1) (i+2) ≫ (inl f).v (i+2) (i+1) (by omega) +
        f.f (i+1) ≫ (inr f).f (i+1) from homotopyCofiber.inlX_d f i (i+1) (i+2) rfl (by change i+1+1=i+2; omega))]
  simp only [comp_add,assoc,comp_neg]
  rw [← assoc ((shiftTermIso (K:=K) i).hom),← assoc ((shifted (K:=K)).iCycles i),
    shiftCyclesClosed (K:=K) i,zero_comp,neg_zero,zero_add]

/-- The genuine connecting map of the positive-projection cone
short exact sequence is the source H(f), with no minus sign. -/
theorem connecting_eq (i : ℤ) :
    (coneRowExact f).δ i (i+1) rfl = (shiftedHomologyIso (K:=K) i).hom ≫ homologyMap f (i+1) := by
  let T := shifted (K:=K)
  let x := T.iCycles i
  let y := x ≫ sectionAt f i
  let z := x ≫ (shiftTermIso (K:=K) i).hom
  let a := z ≫ f.f (i+1)
  have hx : x ≫ T.d i (i+1)=0 := T.iCycles_d i (i+1)
  have hy : y ≫ (projection f).f i=x := by dsimp [y]; rw [assoc,sectionAt_projection,comp_id]
  have ha : a ≫ (inr f).f (i+1)= y ≫ (cone f).d i (i+1) := by
    simpa [a,z,y,x,assoc] using (sectionDifferential f i).symm
  have hh := (coneRowExact f).δ_eq i (i+1) rfl x hx y hy a ha (i+2) (by simp; omega)
  have hxid : T.liftCycles x (i+1) (by simp) hx = 𝟙 _ := by
    apply (cancel_mono (T.iCycles i)).mp
    simp [x]
  have hz : z ≫ K.d (i+1) (i+2)=0 := by dsimp [z,x,T]; rw [assoc]; exact shiftCyclesClosed i
  have hcomp := K.liftCycles_shift_homologyπ x (i+1) (by simp) hx (i+1) (by omega) (i+2)
    (by simp; omega)
  change T.liftCycles x (i+1) (by simp) hx ≫ T.homologyπ i =
    K.liftCycles z (i+2) (by simp; omega) hz ≫ K.homologyπ (i+1) ≫
      (shiftedHomologyIso (K:=K) i).inv at hcomp
  rw [hxid,id_comp] at hcomp
  have hshift : T.homologyπ i ≫ (shiftedHomologyIso (K:=K) i).hom =
      K.liftCycles z (i+2) (by simp; omega) hz ≫ K.homologyπ (i+1) := by
    rw [hcomp]; simp only [assoc,Iso.inv_hom_id,comp_id]
  apply (cancel_epi (T.homologyπ i)).mp
  rw [← assoc,hshift,assoc,homologyπ_naturality,← assoc]
  rw [K.liftCycles_comp_cyclesMap]
  change T.liftCycles x (i+1) (by simp) hx ≫ T.homologyπ i ≫ (coneRowExact f).δ i (i+1) rfl = _ at hh
  rw [hxid,id_comp] at hh
  exact hh

/-- The source's cone acyclicity criterion, proved using the actual
positive-projection connecting maps and all degrees of the long sequence. -/
theorem coneAcyclicIffQuasiIso : (cone f).Acyclic ↔ QuasiIso f := by
  let hS := coneRowExact f
  constructor
  · intro h
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let i := n-1
    have hs : i+1=n := by dsimp [i]; omega
    have h1 := (h i).isZero_homology
    have h2 := (h (i+1)).isZero_homology
    haveI hi : IsIso (hS.δ i (i+1) rfl) := hS.isIso_δ i (i+1) rfl h1 h2
    change IsIso ((coneRowExact f).δ i (i+1) rfl) at hi
    rw [connecting_eq] at hi
    have hI : IsIso (homologyMap f (i+1)) :=
      IsIso.of_isIso_comp_left (shiftedHomologyIso (K:=K) i).hom _
    rwa [hs] at hI
  · intro h
    letI := h
    have hd (i : ℤ) : IsIso (hS.δ i (i+1) rfl) := by
      change IsIso ((coneRowExact f).δ i (i+1) rfl)
      rw [connecting_eq]
      infer_instance
    intro n
    have hin : homologyMap (inr f) n = 0 := by
      let i := n-1
      have hi : i+1=n := by dsimp [i]; omega
      haveI := hd i
      have he := hS.δ_comp i (i+1) rfl
      have hh : hS.δ i (i+1) rfl ≫ homologyMap (inr f) (i+1) = 0 := he
      have hz : homologyMap (inr f) (i+1)=0 :=
        (cancel_epi (hS.δ i (i+1) rfl)).mp (by rw [hh,comp_zero])
      rwa [hi] at hz
    have hout : homologyMap (projection f) n = 0 := by
      haveI := hd n
      have he : homologyMap (projection f) n ≫ hS.δ n (n+1) rfl=0 := hS.comp_δ n (n+1) rfl
      exact (cancel_mono (hS.δ n (n+1) rfl)).mp (by rw [he,zero_comp])
    have hex := hS.homology_exact₂ n
    rw [exactAt_iff_isZero_homology]; exact hex.isZero_X₂ hin hout

end
end MathLibrary.HomologicalAlgebra.PositiveConeConnectingMap
