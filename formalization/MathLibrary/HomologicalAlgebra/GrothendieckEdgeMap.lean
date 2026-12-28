import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Additive

/-! The p=0 edge of the Grothendieck spectral sequence: actual
projection from the total bicomplex, augmentation, preservation of
cycles by the left exact functor, and descent through the quotient.
Existence and convergence of the Cartan–Eilenberg resolution are
the theorem's input, not asserted anew. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex₂
namespace MathLibrary.HomologicalAlgebra.GrothendieckEdgeMap
noncomputable section
universe u₁ u₂ v₁ v₂
variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

section Comparison
variable (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]

/-- Left exactness preserves the actual cycle kernel; no assumption
that it preserves the subsequent homology quotient. -/
def cycleIso (S:ShortComplex A) : (S.map G).cycles ≅ G.obj S.cycles :=
  ((S.map G).isoCyclesOfIsLimit
    ((KernelFork.ofι S.iCycles S.iCycles_g).mapIsLimit S.cyclesIsKernel G)).symm

@[reassoc]
theorem cycleIso_i (S:ShortComplex A) :
    (cycleIso G S).hom ≫ G.map S.iCycles = (S.map G).iCycles :=
  by
    let kf := (KernelFork.ofι S.iCycles S.iCycles_g).map G
    let hl := (KernelFork.ofι S.iCycles S.iCycles_g).mapIsLimit S.cyclesIsKernel G
    change ((S.map G).isoCyclesOfIsLimit hl).inv ≫ kf.ι=(S.map G).iCycles
    exact (S.map G).isoCyclesOfIsLimit_inv_ι hl

@[reassoc]
theorem cycleIso_boundary (S:ShortComplex A) :
    (S.map G).toCycles ≫ (cycleIso G S).hom = G.map S.toCycles := by
  apply (cancel_mono (G.map S.iCycles)).mp
  rw [Category.assoc,cycleIso_i,ShortComplex.toCycles_i,← G.map_comp,ShortComplex.toCycles_i]
  rfl

/-- Canonical comparison H(GS)→G(H(S)), defined by applying G
to the actual quotient of cycles and using its cokernel property,
without requiring G to be right exact. -/
def compare (S:ShortComplex A) : (S.map G).homology ⟶ G.obj S.homology :=
  (S.map G).descHomology ((cycleIso G S).hom ≫ G.map S.homologyπ)
    (by rw [← Category.assoc,cycleIso_boundary,← G.map_comp,
      S.toCycles_comp_homologyπ,G.map_zero])

@[reassoc]
theorem compare_on_cycles (S:ShortComplex A) :
    (S.map G).homologyπ ≫ compare G S =
      (cycleIso G S).hom ≫ G.map S.homologyπ :=
  (S.map G).π_descHomology _ _

theorem cycleIso_natural {S T:ShortComplex A} (f:S⟶T) :
    ShortComplex.cyclesMap (G.mapShortComplex.map f) ≫ (cycleIso G T).hom =
      (cycleIso G S).hom ≫ G.map (ShortComplex.cyclesMap f) := by
  apply (cancel_mono (G.map T.iCycles)).mp
  have h₁ : ShortComplex.cyclesMap (G.mapShortComplex.map f) ≫ (T.map G).iCycles =
      (S.map G).iCycles ≫ G.map f.τ₂ :=
    ShortComplex.cyclesMap_i (G.mapShortComplex.map f)
  calc
    _ = ShortComplex.cyclesMap (G.mapShortComplex.map f) ≫ (T.map G).iCycles := by
      rw [Category.assoc,cycleIso_i]
    _ = (S.map G).iCycles ≫ G.map f.τ₂ := h₁
    _ = (cycleIso G S).hom ≫ G.map (S.iCycles ≫ f.τ₂) := by
      rw [G.map_comp,← Category.assoc,cycleIso_i]
    _ = (cycleIso G S).hom ≫ G.map (ShortComplex.cyclesMap f ≫ T.iCycles) := by
      rw [ShortComplex.cyclesMap_i]
    _ = _ := by rw [G.map_comp,← Category.assoc]

theorem compare_natural {S T:ShortComplex A} (f:S⟶T) :
    ShortComplex.homologyMap (G.mapShortComplex.map f) ≫ compare G T =
      compare G S ≫ G.map (ShortComplex.homologyMap f) := by
  apply (cancel_epi ((S.map G).homologyπ)).mp
  have h₁ : (S.map G).homologyπ ≫ ShortComplex.homologyMap (G.mapShortComplex.map f) =
      ShortComplex.cyclesMap (G.mapShortComplex.map f) ≫ (T.map G).homologyπ :=
    ShortComplex.homologyπ_naturality (G.mapShortComplex.map f)
  calc
    _ = (ShortComplex.cyclesMap (G.mapShortComplex.map f) ≫ (T.map G).homologyπ) ≫ compare G T := by
      rw [← Category.assoc,h₁]
    _ = (ShortComplex.cyclesMap (G.mapShortComplex.map f) ≫ (cycleIso G T).hom) ≫ G.map T.homologyπ := by
      rw [Category.assoc,compare_on_cycles,← Category.assoc]
    _ = (cycleIso G S).hom ≫ G.map (ShortComplex.cyclesMap f ≫ T.homologyπ) := by
      rw [cycleIso_natural,G.map_comp,Category.assoc]
    _ = (cycleIso G S).hom ≫ G.map (S.homologyπ ≫ ShortComplex.homologyMap f) := by
      rw [ShortComplex.homologyπ_naturality]
    _ = _ := by rw [G.map_comp,← Category.assoc,← compare_on_cycles,Category.assoc]

/-- The split horizontal data of a Cartan–Eilenberg resolution:
the boundary subobject has a split epimorphism from the previous
term and a complementary direct summand equal to actual homology.
All maps refer to the real kernel and homology quotient of S. -/
structure SplitHorizontal (S:ShortComplex A) where
  boundary : A
  onto : S.X₁ ⟶ boundary
  ontoSection : boundary ⟶ S.X₁
  incl : boundary ⟶ S.cycles
  retract : S.cycles ⟶ boundary
  sectionH : S.homology ⟶ S.cycles
  onto_split : ontoSection ≫ onto=𝟙 _
  boundary_factor : onto ≫ incl=S.toCycles
  section_split : sectionH ≫ S.homologyπ=𝟙 _
  split_sum : retract ≫ incl + S.homologyπ ≫ sectionH=𝟙 _

variable {G}
theorem split_boundary_annihilated {S:ShortComplex A} (h:SplitHorizontal S) :
    G.map h.incl ≫ (cycleIso G S).inv ≫ (S.map G).homologyπ=0 := by
  have h₁ : h.ontoSection ≫ S.toCycles=h.incl := by
    rw [← h.boundary_factor,← Category.assoc,h.onto_split,Category.id_comp]
  rw [← h₁,G.map_comp,Category.assoc]
  have hb : G.map S.toCycles ≫ (cycleIso G S).inv=(S.map G).toCycles := by
    rw [← cycleIso_boundary G S,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  calc
    _ = G.map h.ontoSection ≫ (G.map S.toCycles ≫ (cycleIso G S).inv) ≫ (S.map G).homologyπ := by
      simp only [Category.assoc]
    _ = 0 := by rw [hb,(S.map G).toCycles_comp_homologyπ,comp_zero]

/-- Horizontal split exactness is preserved by an additive functor:
the actual canonical comparison above is an isomorphism, proved
using the complement and the actual boundary factor, not assumed. -/
def splitCompareIso {S:ShortComplex A} (h:SplitHorizontal S) :
    (S.map G).homology ≅ G.obj S.homology where
  hom := compare G S
  inv := G.map h.sectionH ≫ (cycleIso G S).inv ≫ (S.map G).homologyπ
  hom_inv_id := by
    apply (cancel_epi ((S.map G).homologyπ)).mp
    simp only [Category.assoc,Category.comp_id]
    rw [← Category.assoc,compare_on_cycles]
    simp only [Category.assoc]
    have hs : G.map h.retract ≫ G.map h.incl + G.map S.homologyπ ≫ G.map h.sectionH = 𝟙 _ := by
      rw [← G.map_comp,← G.map_comp,← G.map_add,h.split_sum,G.map_id]
    have hs' := congrArg (fun f => f ≫ (cycleIso G S).inv ≫ (S.map G).homologyπ) hs
    simp only [add_comp,Category.assoc,Category.id_comp,split_boundary_annihilated h,
      comp_zero,zero_add] at hs'
    rw [hs',← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  inv_hom_id := by
    simp only [Category.assoc,compare_on_cycles,Iso.inv_hom_id_assoc]
    rw [← G.map_comp,h.section_split,G.map_id]

/-- The same comparison on actual cochain cohomology. -/
def cochainCompare (K:CochainComplex A ℕ) (n:ℕ) :
    ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology n ⟶
      G.obj (K.homology n) :=
  compare G (K.sc n)

theorem cochainCompare_natural {K L:CochainComplex A ℕ} (f:K⟶L) (n:ℕ) :
    homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map f) n ≫ cochainCompare (G:=G) L n =
      cochainCompare (G:=G) K n ≫ G.map (homologyMap f n) :=
  compare_natural G ((shortComplexFunctor A (ComplexShape.up ℕ) n).map f)

end Comparison

/-- The standard cochain signs on nonnegative degrees, as used in
the textbook. Mathlib provides this on integers and chain naturals;
the analogous natural cochain instance is local to this module. -/
local instance cochainTensorSigns : ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := MonoidHom.mk' (fun (i:ℕ) => (-1:ℤˣ)^i) (pow_add (-1:ℤˣ))
  rel_add p q r h := by change p+1=q at h; change p+r+1=q+r; omega
  add_rel p q r h := by change p+1=q at h; change r+p+1=r+q; omega
  ε'_succ p q h := by
    change p+1=q at h
    subst q
    change (-1:ℤˣ)^(p+1)= -((-1:ℤˣ)^p)
    rw [pow_succ,mul_neg,mul_one]

section Total
abbrev upN := ComplexShape.up ℕ
abbrev Bicomplex (A:Type u₁) [Category.{v₁} A] [HasZeroMorphisms A] :=
  HomologicalComplex₂ A upN upN

variable (J:Bicomplex B) [J.HasTotal upN]

abbrev row (p:ℕ) := J.flip.X p
abbrev vertical : row J 0 ⟶ row J 1 := J.flip.d 0 1

theorem sign_horizontal (q p:ℕ) : ComplexShape.ε₁ upN upN upN (q,p)=1 := rfl
theorem sign_vertical (q p:ℕ) : ComplexShape.ε₂ upN upN upN (q,p)=(-1:ℤˣ)^q := rfl

/-- Actual summand projection in total degree n, keeping exactly p=0. -/
def summandHead (n q p:ℕ) (h:q+p=n) : (J.X q).X p ⟶ (row J 0).X n :=
  if hp:p=0 then eqToHom (by subst p; simp at h; subst n; rfl) else 0

theorem summandHead_zero (n q p:ℕ) (h:q+p=n) (hp:p≠0) :
    summandHead J n q p h=0 := dif_neg hp

theorem summandHead_head (n:ℕ) :
    summandHead J n n 0 (by omega)=𝟙 _ := by simp [summandHead]

def projHead (n:ℕ) : (J.total upN).X n ⟶ (row J 0).X n :=
  J.totalDesc (fun q p h => summandHead J n q p h)

@[reassoc]
theorem ι_projHead (n q p:ℕ) (h:q+p=n) :
    J.ιTotal upN q p n h ≫ projHead J n=summandHead J n q p h :=
  J.ι_totalDesc _ q p h

/-- Exact signed differential formula on each real coproduct
summand, as used to check the augmentation and edge projection. -/
theorem total_on_summand (n q p:ℕ) (h:q+p=n) :
    J.ιTotal upN q p n h ≫ (J.total upN).d n (n+1) =
    ((J.d q (q+1)).f p ≫ J.ιTotal upN (q+1) p (n+1) (by change q+1+p=n+1; omega)) +
      ((-1:ℤˣ)^q) • ((J.X q).d p (p+1) ≫ J.ιTotal upN q (p+1) (n+1) (by change q+(p+1)=n+1; omega)) := by
  rw [HomologicalComplex₂.total_d,comp_add,J.ι_D₁,J.ι_D₂,
    J.d₁_eq upN (show upN.Rel q (q+1) from rfl) p (n+1)
      (by change q+1+p=n+1; omega),
    J.d₂_eq upN q (show upN.Rel p (p+1) from rfl) (n+1)
      (by change q+(p+1)=n+1; omega),
    sign_horizontal,sign_vertical,one_smul]

/-- The actual projection onto the p=0 row is a cochain map:
horizontal terms stay in the row and every vertical term raises p. -/
def projRow : J.total upN ⟶ row J 0 where
  f := projHead J
  comm' n m h := by
    change n+1=m at h
    subst m
    apply HomologicalComplex₂.total.hom_ext upN
    intro q p h
    change q+p=n at h
    rw [← Category.assoc,ι_projHead,← Category.assoc,total_on_summand J n q p h,
      add_comp,Category.assoc,Linear.units_smul_comp,Category.assoc,ι_projHead,ι_projHead]
    rw [summandHead_zero J (n+1) q (p+1) _ (by omega),comp_zero,smul_zero,add_zero]
    cases p with
    | zero =>
        have he:q=n := by omega
        subst q
        rw [summandHead_head,summandHead_head,Category.id_comp,Category.comp_id]
        rfl
    | succ p =>
        rw [summandHead_zero J n q (p+1) h (by omega),
          summandHead_zero J (n+1) (q+1) (p+1) _ (by omega),comp_zero,zero_comp]

variable {J} {K:CochainComplex B ℕ}
variable (a:K⟶row J 0) (ha:a ≫ vertical J=0)
include ha

/-- The source augmentation into vertical degree zero gives a cochain
map into the signed total complex, because its vertical differential
vanishes. -/
def augTotal : K⟶J.total upN where
  f n := a.f n ≫ J.ιTotal upN n 0 n (by change n+0=n; omega)
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [Category.assoc,total_on_summand J n n 0 (by omega),comp_add,← Category.assoc,
      Linear.comp_units_smul,← Category.assoc]
    have hv : a.f n ≫ (J.X n).d 0 1=0 := by
      exact HomologicalComplex.congr_hom ha n
    rw [hv,zero_comp,smul_zero,add_zero]
    change (a.f n ≫ (row J 0).d n (n+1)) ≫ _ = _
    rw [a.comm,Category.assoc]

theorem aug_projection : augTotal a ha ≫ projRow J=a := by
  ext n
  change (a.f n ≫ J.ιTotal upN n 0 n _) ≫ projHead J n=a.f n
  rw [Category.assoc,ι_projHead,summandHead_head]; exact Category.comp_id _

end Total

section ModuleFiltration
universe u
variable {R:Type u} [Ring R]
variable (J:Bicomplex (ModuleCat.{u} R))

/-- The actual descending first-quadrant filtration in module
coordinates: span of the coproduct summands with vertical p≥j. -/
def filtration (n j:ℕ) : Submodule R ((J.total upN).X n) :=
  Submodule.span R {x | ∃ (q p:ℕ) (h:q+p=n), j≤p ∧
    ∃ y:(J.X q).X p,(J.ιTotal upN q p n h) y=x}

theorem filtration_decreasing (n j:ℕ) : filtration J n (j+1)≤filtration J n j := by
  apply Submodule.span_mono
  rintro x ⟨q,p,h,hp,y,hy⟩
  exact ⟨q,p,h,by omega,y,hy⟩

/-- At p=0 the descending filtration contains every summand and
is the entire total-degree module, by the real coproduct property. -/
theorem filtration_zero_top (n:ℕ) : filtration J n 0=⊤ := by
  let Q := ModuleCat.of R (((J.total upN).X n) ⧸ filtration J n 0)
  let quotient : (J.total upN).X n⟶Q := ModuleCat.ofHom (filtration J n 0).mkQ
  have h : quotient=0 := by
    apply HomologicalComplex₂.total.hom_ext upN
    intro q p h
    change q+p=n at h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change (filtration J n 0).mkQ (J.ιTotal upN q p n h y)=0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨q,p,h,by omega,y,rfl⟩)
  apply top_unique
  intro x _
  have h' := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x
  exact (Submodule.Quotient.mk_eq_zero _).mp h'

/-- All levels are subcomplexes: each summand of the actual signed
differential either keeps or raises the vertical index. -/
theorem filtration_preserved (n j:ℕ) :
    Submodule.map ((J.total upN).d n (n+1)).hom (filtration J n j) ≤ filtration J (n+1) j := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro x ⟨q,p,h,hp,y,rfl⟩
  have h₁ : J.ιTotal upN (q+1) p (n+1) (by change q+1+p=n+1; omega)
        ((J.d q (q+1)).f p y) ∈ filtration J (n+1) j :=
    Submodule.subset_span ⟨q+1,p,by omega,hp,_,rfl⟩
  have h₂ : J.ιTotal upN q (p+1) (n+1) (by change q+(p+1)=n+1; omega)
        ((J.X q).d p (p+1) y) ∈ filtration J (n+1) j :=
    Submodule.subset_span ⟨q,p+1,by omega,by omega,_,rfl⟩
  have H := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (total_on_summand J n q p h)) y
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_add,LinearMap.add_apply,
    Units.smul_def,ModuleCat.hom_zsmul,LinearMap.smul_apply] at H
  change (J.total upN).d n (n+1) (J.ιTotal upN q p n h y) ∈ filtration J (n+1) j
  rw [H]
  exact Submodule.add_mem _ h₁ (zsmul_mem h₂ _)

theorem filtration_one_le_ker (n:ℕ) :
    filtration J n 1≤LinearMap.ker (projHead J n).hom := by
  apply Submodule.span_le.mpr
  rintro x ⟨q,p,h,hp,y,rfl⟩
  change projHead J n (J.ιTotal upN q p n h y)=0
  have he := (ι_projHead J n q p h).trans (summandHead_zero J n q p h (by omega))
  exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp he) y

theorem filtration_one_eq_ker (n:ℕ) :
    filtration J n 1=LinearMap.ker (projHead J n).hom := by
  apply le_antisymm (filtration_one_le_ker J n)
  let Q := ModuleCat.of R (((J.total upN).X n) ⧸ filtration J n 1)
  let quotient : (J.total upN).X n⟶Q := ModuleCat.ofHom (filtration J n 1).mkQ
  let head : (row J 0).X n ⟶ (J.total upN).X n := J.ιTotal upN n 0 n (by change n+0=n; omega)
  have he : quotient=projHead J n ≫ head ≫ quotient := by
    apply HomologicalComplex₂.total.hom_ext upN
    intro q p h
    change q+p=n at h
    by_cases hp:p=0
    · subst p
      have hn:q=n := by omega
      subst q
      change head ≫ quotient=head ≫ projHead J n ≫ head ≫ quotient
      rw [← Category.assoc,← Category.assoc]
      have hp' : head ≫ projHead J n=𝟙 _ :=
        (ι_projHead J n n 0 (by omega)).trans (summandHead_head J n)
      rw [hp',Category.id_comp]
    · rw [← Category.assoc,ι_projHead,summandHead_zero J n q p h hp,zero_comp]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      change (filtration J n 1).mkQ (J.ιTotal upN q p n h y)=0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨q,p,h,by omega,y,rfl⟩)
  intro x hx
  have hx' : projHead J n x=0 := hx
  have h:=DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp he) x
  change (filtration J n 1).mkQ x=quotient (head (projHead J n x)) at h
  rw [hx',map_zero,map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp h

theorem projHead_surjective (n:ℕ) : Function.Surjective (projHead J n) := by
  intro x
  refine ⟨J.ιTotal upN n 0 n (by change n+0=n; omega) x,?_⟩
  have h := (ι_projHead J n n 0 (by omega)).trans (summandHead_head J n)
  exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x

/-- Thus projection onto row zero is precisely quotient by F¹,
with a true vector/module quotient equivalence. -/
def gradedZeroEquiv (n:ℕ) :
    (((J.total upN).X n) ⧸ filtration J n 1) ≃ₗ[R] (row J 0).X n :=
  (Submodule.quotEquivOfEq _ _ (filtration_one_eq_ker J n)).trans
    ((projHead J n).hom.quotKerEquivOfSurjective (projHead_surjective J n))

theorem gradedZeroEquiv_mk (n:ℕ) (x:(J.total upN).X n) :
    gradedZeroEquiv J n (Submodule.Quotient.mk x)=projHead J n x := by
  rw [gradedZeroEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The p≥1 summands form an actual subcomplex, so the projection
is the actual degree-zero associated graded complex map. -/
theorem filtration_one_preserved (n:ℕ) :
    Submodule.map ((J.total upN).d n (n+1)).hom (filtration J n 1) ≤ filtration J (n+1) 1 := by
  rw [filtration_one_eq_ker,filtration_one_eq_ker]
  rintro x ⟨y,hy,rfl⟩
  have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp ((projRow J).comm n (n+1))) y
  change projHead J n y=0 at hy
  change (row J 0).d n (n+1) (projHead J n y)=
    projHead J (n+1) ((J.total upN).d n (n+1) y) at h
  rw [hy,map_zero] at h
  exact h.symm

end ModuleFiltration

section Edge
universe u w
variable {R : Type u} [Ring R] {S : Type w} [Ring S]
variable (G:ModuleCat.{u} R ⥤ ModuleCat.{w} S) [G.Additive] [PreservesFiniteLimits G]
variable {K:CochainComplex (ModuleCat.{u} R) ℕ} {J:Bicomplex (ModuleCat.{u} R)}

abbrev Gcomplex := G.mapHomologicalComplex upN

/-- The actual bicomplex D=GJ has both differential directions
given by functorial application of G. -/
def Gdouble (J:Bicomplex (ModuleCat.{u} R)) : Bicomplex (ModuleCat.{w} S) :=
  ((Gcomplex G).mapHomologicalComplex upN).obj J

theorem Gdouble_row (p:ℕ) : row (Gdouble G J) p=(Gcomplex G).obj (row J p) := rfl

theorem Gdouble_vertical :
    vertical (Gdouble G J)=(Gcomplex G).map (vertical J) := rfl

variable (a:K⟶row J 0) (ha:a ≫ vertical J=0)

abbrev mappedAug : (Gcomplex G).obj K ⟶ row (Gdouble G J) 0 :=
  (Gcomplex G).map a

include ha in
theorem mappedAug_vertical :
    mappedAug G a ≫ vertical (Gdouble G J)=0 := by
  rw [Gdouble_vertical,← Functor.map_comp,ha,Functor.map_zero]

abbrev augTotalG : (Gcomplex G).obj K ⟶ (Gdouble G J).total upN :=
  augTotal (mappedAug G a) (mappedAug_vertical G a ha)

theorem augTotalG_projection :
    augTotalG G a ha ≫ projRow (Gdouble G J)=mappedAug G a :=
  aug_projection (mappedAug G a) (mappedAug_vertical G a ha)

variable (n:ℕ)

include ha in
/-- The vertical zero-cycle sequence on W starts with Hⁿ(K) and
its actual augmentation on horizontal homology. -/
theorem hAug_vertical :
    homologyMap a n ≫ homologyMap (vertical J) n=0 := by
  rw [← homologyMap_comp,ha,homologyMap_zero]

/-- First project a genuine total cohomology class to the quotient
by F¹ (the row at p=0), then take its true horizontal homology
comparison into G(W^{0,n}). -/
def rawEdge : ((Gdouble G J).total upN).homology n ⟶
    G.obj ((row J 0).homology n) :=
  homologyMap (projRow (Gdouble G J)) n ≫ cochainCompare (G:=G) (row J 0) n

/-- This is the diagram before identifying the vertical zero cycles. -/
theorem rawEdge_after_aug :
    homologyMap (augTotalG G a ha) n ≫ rawEdge G (J:=J) n =
      cochainCompare (G:=G) K n ≫ G.map (homologyMap a n) := by
  rw [rawEdge,← Category.assoc,← homologyMap_comp,augTotalG_projection]
  exact cochainCompare_natural (G:=G) a n

/-- Under Theorem 30.1 the actual augmentation into the total
complex is a quasi-isomorphism. We use that precise comparison,
not a hypothesis on the edge map. Consequently the projected
class lies in the vertical zero-cycle kernel. -/
theorem rawEdge_vertical_zero [IsIso (homologyMap (augTotalG G a ha) n)] :
    rawEdge G (J:=J) n ≫ G.map (homologyMap (vertical J) n)=0 := by
  apply (cancel_epi (homologyMap (augTotalG G a ha) n)).mp
  rw [← Category.assoc,rawEdge_after_aug,Category.assoc,← G.map_comp,
    hAug_vertical a ha,G.map_zero,comp_zero,comp_zero]

variable (hker:IsLimit (KernelFork.ofι (homologyMap a n) (hAug_vertical a ha n)))

/-- The actual augmented cohomology kernel (W-resolution at p=0)
is preserved by G's left exactness. -/
def mappedKernelLimit :
    IsLimit ((KernelFork.ofι (homologyMap a n) (hAug_vertical a ha n)).map G) :=
  (KernelFork.ofι _ _).mapIsLimit hker G

/-- The genuine p=0 edge from total cohomology to G(HⁿK): the
factor of the true row projection and horizontal quotient through
the preserved vertical zero-cycle kernel. -/
def edge [IsIso (homologyMap (augTotalG G a ha) n)] :
    ((Gdouble G J).total upN).homology n ⟶ G.obj (K.homology n) :=
  (KernelFork.IsLimit.lift' (mappedKernelLimit G a ha n hker) (rawEdge G (J:=J) n)
    (rawEdge_vertical_zero G a ha n)).val

theorem edge_factor [IsIso (homologyMap (augTotalG G a ha) n)] :
    edge G a ha n hker ≫ G.map (homologyMap a n)=rawEdge G (J:=J) n :=
  (KernelFork.IsLimit.lift' (mappedKernelLimit G a ha n hker) (rawEdge G (J:=J) n)
    (rawEdge_vertical_zero G a ha n)).property

/-- The requested formula: upon identifying the total cohomology
with Hⁿ(GK) by the actual augmentation isomorphism, the edge map
is the comparison defined on the actual cycle quotient. -/
theorem edge_after_aug [IsIso (homologyMap (augTotalG G a ha) n)] :
    homologyMap (augTotalG G a ha) n ≫ edge G a ha n hker =
      cochainCompare (G:=G) K n := by
  haveI : Mono (G.map (homologyMap a n)) := by
    exact Fork.IsLimit.mono (mappedKernelLimit G a ha n hker)
  apply (cancel_mono (G.map (homologyMap a n))).mp
  rw [Category.assoc,edge_factor,rawEdge_after_aug]

/-- Actual cycles formulation, using no assumption that G is exact
on K. In particular boundary representatives map to zero. -/
theorem edge_on_cycles [IsIso (homologyMap (augTotalG G a ha) n)] :
    ((Gcomplex G).obj K).homologyπ n ≫
      homologyMap (augTotalG G a ha) n ≫ edge G a ha n hker =
    (cycleIso G (K.sc n)).hom ≫ G.map (K.homologyπ n) := by
  rw [edge_after_aug]
  exact compare_on_cycles G (K.sc n)

/-- In the actual module category, the displayed map really sends
an individual closed representative to G of its quotient class. -/
theorem edge_on_closed_element [IsIso (homologyMap (augTotalG G a ha) n)]
    (z:((Gcomplex G).obj K).cycles n) :
    edge G a ha n hker
      (homologyMap (augTotalG G a ha) n (((Gcomplex G).obj K).homologyπ n z)) =
      G.map (K.homologyπ n) ((cycleIso G (K.sc n)).hom z) :=
  DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (edge_on_cycles G a ha n hker)) z

/-- Actual boundaries are killed before taking the quotient. -/
theorem boundary_formula_zero :
    (((Gcomplex G).obj K).sc n).toCycles ≫
      (cycleIso G (K.sc n)).hom ≫ G.map (K.homologyπ n)=0 := by
  change ((K.sc n).map G).toCycles ≫ (cycleIso G (K.sc n)).hom ≫ G.map (K.sc n).homologyπ=0
  rw [← Category.assoc,cycleIso_boundary,← G.map_comp,
    ShortComplex.toCycles_comp_homologyπ,G.map_zero]

/-- CE horizontal splitting identifies the projection's target with
the actual E₁ horizontal cohomology G(W^{0,n}). -/
def row_homology_iso (h:SplitHorizontal ((row J 0).sc n)) :
    (row (Gdouble G J) 0).homology n ≅ G.obj ((row J 0).homology n) :=
  splitCompareIso (G:=G) h

theorem rawEdge_is_horizontal_class (h:SplitHorizontal ((row J 0).sc n)) :
    rawEdge G (J:=J) n =
      homologyMap (projRow (Gdouble G J)) n ≫ (row_homology_iso G (J:=J) n h).hom := rfl

end Edge

end
end MathLibrary.HomologicalAlgebra.GrothendieckEdgeMap
