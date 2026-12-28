import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Section 30.1: construct the actual injective horseshoe, then the
Cartan–Eilenberg bicomplex. No convergence or spectral sequence claim. -/
namespace MathLibrary.HomologicalAlgebra.CartanEilenbergConstruction
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
open HomologicalComplex
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

section Horseshoe
variable (S : ShortComplex C) (hS : S.ShortExact)
variable (I : InjectiveResolution S.X₁) (J : InjectiveResolution S.X₃)

def extension : S.X₂ ⟶ I.cocomplex.X 0 := by
  haveI := hS.mono_f
  exact Injective.factorThru (I.ι.f 0) S.f

@[reassoc (attr := simp)]
lemma extension_comp : S.f ≫ extension S hS I = I.ι.f 0 := by
  simp [extension]

/-- The degree-zero defect factors through the actual cokernel of S.f. -/
def defect : S.X₃ ⟶ I.cocomplex.X 1 :=
  CokernelCofork.IsColimit.desc' hS.gIsCokernel (extension S hS I ≫ I.cocomplex.d 0 1) (by simp) |>.1

@[reassoc (attr := simp)]
lemma defect_comp : S.g ≫ defect S hS I = extension S hS I ≫ I.cocomplex.d 0 1 :=
  (CokernelCofork.IsColimit.desc' hS.gIsCokernel (extension S hS I ≫ I.cocomplex.d 0 1) (by simp)).2

lemma defect_closed : defect S hS I ≫ I.cocomplex.d 1 2 = 0 := by
  haveI := hS.epi_g
  apply (cancel_epi S.g).mp
  rw [← assoc,defect_comp,assoc,d_comp_d,comp_zero]
  simp

/-- The initial off-diagonal map extending the negative defect. -/
def alpha0 : J.cocomplex.X 0 ⟶ I.cocomplex.X 1 :=
  Injective.factorThru (- defect S hS I) (J.ι.f 0)

@[reassoc (attr := simp)]
lemma alpha0_comp : J.ι.f 0 ≫ alpha0 S hS I J = -defect S hS I := by
  simp [alpha0]

/-- Shift the actual injective complex by one and negate its differential.
Maps into it express the off-diagonal anticommutativity condition. -/
def negTail : CochainComplex C ℕ :=
  CochainComplex.of (fun n => I.cocomplex.X (n+1))
    (fun n => -I.cocomplex.d (n+1) (n+2)) (by intro n; simp)

@[simp]
lemma negTail_d (n : ℕ) : (negTail S I).d n (n+1) = -I.cocomplex.d (n+1) (n+2) :=
  CochainComplex.of_d _ _ _ n

instance negTail_injective (n : ℕ) : Injective ((negTail S I).X n) := I.injective (n+1)

def alpha1 : J.cocomplex.X 1 ⟶ (negTail S I).X 1 :=
  J.exact₀.descToInjective (alpha0 S hS I J ≫ (negTail S I).d 0 1) (by
    rw [← assoc,alpha0_comp,negTail_d,Preadditive.neg_comp,Preadditive.comp_neg,defect_closed]
    simp)

lemma alpha1_comm : alpha0 S hS I J ≫ (negTail S I).d 0 1 =
    J.cocomplex.d 0 1 ≫ alpha1 S hS I J := by
  symm
  exact J.exact₀.comp_descToInjective _ _

def alphaSucc (n : ℕ)
    (p : Σ' (f : J.cocomplex.X n ⟶ (negTail S I).X n)
      (g : J.cocomplex.X (n+1) ⟶ (negTail S I).X (n+1)),
      f ≫ (negTail S I).d n (n+1) = J.cocomplex.d n (n+1) ≫ g) :
    Σ' h : J.cocomplex.X (n+2) ⟶ (negTail S I).X (n+2),
      p.2.1 ≫ (negTail S I).d (n+1) (n+2) = J.cocomplex.d (n+1) (n+2) ≫ h := by
  have w : J.cocomplex.d n (n+1) ≫ p.2.1 ≫ (negTail S I).d (n+1) (n+2) = 0 := by
    rw [← assoc,← p.2.2,assoc,d_comp_d,comp_zero]
  exact ⟨(J.exact_succ n).descToInjective _ w, ((J.exact_succ n).comp_descToInjective _ w).symm⟩

def alpha : J.cocomplex ⟶ negTail S I :=
  CochainComplex.mkHom _ _ (alpha0 S hS I J) (alpha1 S hS I J) (alpha1_comm S hS I J)
    (alphaSucc S I J)

@[simp]
lemma alpha_zero : (alpha S hS I J).f 0 = alpha0 S hS I J := rfl

def alphaAt (n : ℕ) : J.cocomplex.X n ⟶ I.cocomplex.X (n+1) :=
  (alpha S hS I J).f n

@[simp]
lemma alphaAt_zero : alphaAt S hS I J 0 = alpha0 S hS I J := rfl

lemma alpha_anticomm (n : ℕ) :
    alphaAt S hS I J n ≫ I.cocomplex.d (n+1) (n+2) +
      J.cocomplex.d n (n+1) ≫ alphaAt S hS I J (n+1) = 0 := by
  have h := (alpha S hS I J).comm n (n+1)
  rw [negTail_d,Preadditive.comp_neg] at h
  change -(alphaAt S hS I J n ≫ I.cocomplex.d (n+1) (n+2)) =
    J.cocomplex.d n (n+1) ≫ alphaAt S hS I J (n+1) at h
  rw [← h,add_neg_cancel]

def middleX (n : ℕ) : C := I.cocomplex.X n ⊞ J.cocomplex.X n

def middleD (n : ℕ) : middleX S I J n ⟶ middleX S I J (n+1) :=
  biprod.lift (biprod.fst ≫ I.cocomplex.d n (n+1) + biprod.snd ≫ alphaAt S hS I J n)
    (biprod.snd ≫ J.cocomplex.d n (n+1))

@[reassoc (attr := simp)]
lemma middleD_fst (n : ℕ) :
    middleD S hS I J n ≫ biprod.fst =
      biprod.fst ≫ I.cocomplex.d n (n+1) + biprod.snd ≫ alphaAt S hS I J n := by
  simp [middleD]

@[reassoc (attr := simp)]
lemma middleD_snd (n : ℕ) :
    middleD S hS I J n ≫ biprod.snd = biprod.snd ≫ J.cocomplex.d n (n+1) := by
  simp [middleD]

@[reassoc (attr := simp)]
lemma inl_middleD (n : ℕ) :
    biprod.inl ≫ middleD S hS I J n = I.cocomplex.d n (n+1) ≫ biprod.inl := by
  apply biprod.hom_ext <;> simp [Preadditive.comp_add]

lemma middleD_sq (n : ℕ) : middleD S hS I J n ≫ middleD S hS I J (n+1) = 0 := by
  apply biprod.hom_ext
  · rw [assoc,middleD_fst,Preadditive.comp_add,← assoc,middleD_fst,← assoc,middleD_snd,
      Preadditive.add_comp,assoc,d_comp_d,comp_zero,zero_add]
    simp only [assoc, ← Preadditive.comp_add, alpha_anticomm, comp_zero,zero_comp]
  · simp

def middleComplex : CochainComplex C ℕ :=
  CochainComplex.of (middleX S I J) (middleD S hS I J) (middleD_sq S hS I J)

@[simp]
lemma middleComplex_d (n : ℕ) : (middleComplex S hS I J).d n (n+1) = middleD S hS I J n :=
  CochainComplex.of_d _ _ _ n

instance middleInjective (n : ℕ) : Injective ((middleComplex S hS I J).X n) := by
  change Injective (I.cocomplex.X n ⊞ J.cocomplex.X n)
  infer_instance

def incl : I.cocomplex ⟶ middleComplex S hS I J where
  f n := biprod.inl
  comm' i j hij := by
    obtain rfl : i+1=j := hij
    rw [middleComplex_d,inl_middleD]

def proj : middleComplex S hS I J ⟶ J.cocomplex where
  f n := biprod.snd
  comm' i j hij := by
    obtain rfl : i+1=j := hij
    rw [middleComplex_d,middleD_snd]

@[simp]
lemma incl_proj : incl S hS I J ≫ proj S hS I J = 0 := by
  ext n : 1
  exact biprod.inl_snd

def horseshoe : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (incl S hS I J) (proj S hS I J) (incl_proj S hS I J)

def degreeSplit (n : ℕ) :
    ((horseshoe S hS I J).map (eval C (ComplexShape.up ℕ) n)).Splitting :=
  ShortComplex.Splitting.ofHasBinaryBiproduct _ _

lemma horseshoeExact : (horseshoe S hS I J).ShortExact :=
  shortExact_of_degreewise_shortExact _ (fun n => (degreeSplit S hS I J n).shortExact)

/-- The middle augmentation is the chosen extension paired with the
prescribed right endpoint injection. -/
def middleAug : S.X₂ ⟶ (middleComplex S hS I J).X 0 :=
  biprod.lift (extension S hS I) (S.g ≫ J.ι.f 0)

@[reassoc (attr := simp)]
lemma leftAug : S.f ≫ middleAug S hS I J = I.ι.f 0 ≫ (incl S hS I J).f 0 := by
  apply biprod.hom_ext
  · simp [middleAug,incl]
  · simp [middleAug,incl,S.zero_assoc]

@[reassoc (attr := simp)]
lemma rightAug : middleAug S hS I J ≫ (proj S hS I J).f 0 = S.g ≫ J.ι.f 0 := by
  simp [middleAug,proj]

lemma middleAug_closed :
    middleAug S hS I J ≫ (middleComplex S hS I J).d 0 1 = 0 := by
  rw [middleComplex_d]
  apply biprod.hom_ext
  · rw [assoc,middleD_fst,Preadditive.comp_add,← assoc,← assoc]
    simp only [middleAug,biprod.lift_fst,biprod.lift_snd,alphaAt_zero,assoc,alpha0_comp,
      Preadditive.comp_neg,defect_comp,add_neg_cancel,zero_comp]
  · simp [middleAug]

/-- The augmented version contains the original object in degree zero,
so its acyclicity verifies all the exactness of the resolution. -/
def augmentedResolution {X : C} (T : InjectiveResolution X) : CochainComplex C ℕ :=
  CochainComplex.augment T.cocomplex (T.ι.f 0) T.ι_f_zero_comp_complex_d

lemma augmentedResolutionAcyclic {X : C} (T : InjectiveResolution X) :
    (augmentedResolution T).Acyclic := by
  intro n
  rcases n with _|_|n
  · rw [(augmentedResolution T).exactAt_iff' 0 0 1 (by simp) (by simp)]
    exact (ShortComplex.exact_iff_mono _ (by simp [augmentedResolution])).2 (by
      change Mono (T.ι.f 0); infer_instance)
  · rw [(augmentedResolution T).exactAt_iff' 0 1 2 (by simp) (by simp)]
    exact T.exact₀
  · rw [(augmentedResolution T).exactAt_iff' (n+1) (n+2) (n+3) (by simp) (by simp)]
    exact T.exact_succ n

def augmentedMiddle : CochainComplex C ℕ :=
  CochainComplex.augment (middleComplex S hS I J) (middleAug S hS I J) (middleAug_closed S hS I J)

def augIncl : augmentedResolution I ⟶ augmentedMiddle S hS I J where
  f
    | 0 => S.f
    | n+1 => (incl S hS I J).f n
  comm' i j hij := by
    obtain rfl : i+1=j := hij
    cases i with
    | zero => exact leftAug S hS I J
    | succ i => exact (incl S hS I J).comm i (i+1)

def augProj : augmentedMiddle S hS I J ⟶ augmentedResolution J where
  f
    | 0 => S.g
    | n+1 => (proj S hS I J).f n
  comm' i j hij := by
    obtain rfl : i+1=j := hij
    cases i with
    | zero => exact (rightAug S hS I J).symm
    | succ i => exact (proj S hS I J).comm i (i+1)

def augmentedSequence : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (augIncl S hS I J) (augProj S hS I J) (by
    ext n : 1
    cases n
    · exact S.zero
    · exact biprod.inl_snd)

lemma augmentedSequenceExact : (augmentedSequence S hS I J).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  cases n with
  | zero => exact hS
  | succ n => exact (degreeSplit S hS I J n).shortExact

lemma augmentedMiddleAcyclic : (augmentedMiddle S hS I J).Acyclic := by
  intro n
  apply ((augmentedMiddle S hS I J).exactAt_iff_isZero_homology n).2
  let V := augmentedSequence S hS I J
  have hx := ((augmentedResolution I).exactAt_iff_isZero_homology n).1
    (augmentedResolutionAcyclic I n)
  have hz := ((augmentedResolution J).exactAt_iff_isZero_homology n).1
    (augmentedResolutionAcyclic J n)
  have hex := (augmentedSequenceExact S hS I J).homology_exact₂ n
  apply hex.isZero_of_both_zeros
  · exact hx.eq_of_src _ _
  · exact hz.eq_of_tgt _ _

lemma middleAug_mono : Mono (middleAug S hS I J) := by
  have h := augmentedMiddleAcyclic S hS I J 0
  rw [(augmentedMiddle S hS I J).exactAt_iff' 0 0 1 (by simp) (by simp)] at h
  exact (ShortComplex.exact_iff_mono _ (by simp [augmentedMiddle])).1 h

lemma middleAug_exact : (ShortComplex.mk (middleAug S hS I J) ((middleComplex S hS I J).d 0 1)
    (middleAug_closed S hS I J)).Exact := by
  have h := augmentedMiddleAcyclic S hS I J 1
  rw [(augmentedMiddle S hS I J).exactAt_iff' 0 1 2 (by simp) (by simp)] at h
  exact h

lemma middleExactSucc (n : ℕ) : (middleComplex S hS I J).ExactAt (n+1) := by
  have h := augmentedMiddleAcyclic S hS I J (n+2)
  rw [(augmentedMiddle S hS I J).exactAt_iff' (n+1) (n+2) (n+3) (by simp) (by simp)] at h
  rw [(middleComplex S hS I J).exactAt_iff' n (n+1) (n+2) (by simp) (by simp)]
  exact h

def middleAugMap : (CochainComplex.single₀ C).obj S.X₂ ⟶ middleComplex S hS I J :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨middleAug S hS I J,middleAug_closed S hS I J⟩

@[simp]
lemma middleAugMap_zero : (middleAugMap S hS I J).f 0 = middleAug S hS I J :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The genuine middle resolution of the short exact sequence with the
prescribed left and right resolutions. -/
def middleResolution : InjectiveResolution S.X₂ where
  cocomplex := middleComplex S hS I J
  injective n := middleInjective S hS I J n
  ι := middleAugMap S hS I J
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨middleAug_exact S hS I J,middleAug_mono S hS I J⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact middleExactSucc S hS I J n
      · exact CochainComplex.exactAt_succ_single_obj _ _⟩

def inclResolution : InjectiveResolution.Hom I (middleResolution S hS I J) S.f where
  hom := incl S hS I J
  ι_f_zero_comp_hom_f_zero := by
    simp only [CochainComplex.single₀_map_f_zero]
    change I.ι.f 0 ≫ (incl S hS I J).f 0 = S.f ≫ (middleAugMap S hS I J).f 0
    rw [middleAugMap_zero,leftAug]

def projResolution : InjectiveResolution.Hom (middleResolution S hS I J) J S.g where
  hom := proj S hS I J
  ι_f_zero_comp_hom_f_zero := by
    simp only [CochainComplex.single₀_map_f_zero]
    change (middleAugMap S hS I J).f 0 ≫ (proj S hS I J).f 0 = S.g ≫ J.ι.f 0
    rw [middleAugMap_zero,rightAug]

end Horseshoe

section CE
variable (K : CochainComplex C ℕ)

/-- True horizontal boundaries: the image of the incoming differential
factored through the actual cycles. -/
def B (q : ℕ) : C := Abelian.image (K.toCycles q.pred q)
def bι (q : ℕ) : B K q ⟶ K.cycles q := Abelian.image.ι (K.toCycles q.pred q)

def bπ (q : ℕ) : K.X q ⟶ B K (q+1) := Abelian.factorThruImage (K.toCycles q (q+1))

@[reassoc (attr := simp)]
lemma bπ_bι (q : ℕ) : bπ K q ≫ bι K (q+1) = K.toCycles q (q+1) := by
  exact Abelian.image.fac _

@[reassoc (attr := simp)]
lemma bι_homologyπ (q : ℕ) : bι K q ≫ K.homologyπ q = 0 :=
  Abelian.image_ι_comp_eq_zero (K.toCycles_comp_homologyπ q.pred q)

instance bι_mono (q : ℕ) : Mono (bι K q) := by
  unfold bι; infer_instance
instance bπ_epi (q : ℕ) : Epi (bπ K q) := by
  unfold bπ; infer_instance

@[reassoc (attr := simp)]
lemma cycle_bπ (q : ℕ) : K.iCycles q ≫ bπ K q = 0 := by
  apply (cancel_mono (bι K (q+1))).mp
  rw [assoc,bπ_bι,zero_comp]
  apply (cancel_mono (K.iCycles (q+1))).mp
  rw [assoc,toCycles_i,zero_comp,iCycles_d]

lemma B0Zero : IsZero (B K 0) := by
  have h : K.toCycles 0 0 = 0 := K.toCycles_eq_zero (by decide)
  have hx : Abelian.image.ι (K.toCycles 0 0) = 0 := by
    apply (cancel_epi (Abelian.factorThruImage (K.toCycles 0 0))).mp
    rw [Abelian.image.fac,comp_zero,h]
  exact IsZero.of_mono_eq_zero _ hx

def boundaryCycleSeq (q : ℕ) : ShortComplex C :=
  ShortComplex.mk (bι K q) (K.homologyπ q) (bι_homologyπ K q)

lemma boundaryCycleExact (q : ℕ) : (boundaryCycleSeq K q).ShortExact := by
  refine { exact := ?_, mono_f := bι_mono K q, epi_g := by change Epi (K.homologyπ q); infer_instance }
  let T := ShortComplex.mk (K.toCycles q.pred q) (K.homologyπ q) (K.toCycles_comp_homologyπ q.pred q)
  have hT : T.Exact := ShortComplex.exact_of_g_is_cokernel _
    (K.homologyIsCokernel (i := q.pred) (j := q) (by cases q <;> simp [CochainComplex.prev_nat_zero,CochainComplex.prev_nat_succ]))
  exact (T.exact_iff_exact_image_ι).1 hT

def cycleTermSeq (q : ℕ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles q) (bπ K q) (cycle_bπ K q)

lemma cycleTermExact (q : ℕ) : (cycleTermSeq K q).ShortExact := by
  refine { exact := ?_, mono_f := by change Mono (K.iCycles q); infer_instance, epi_g := bπ_epi K q }
  let T := ShortComplex.mk (K.iCycles q) (K.toCycles q (q+1)) (by
    rw [← cancel_mono (K.iCycles (q+1)),assoc,toCycles_i,zero_comp,iCycles_d])
  have hT : T.Exact := by
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' _ _ (fun {A} f hf => ?_)
    have hz : f ≫ K.d q (q+1) = 0 := by
      change f ≫ K.toCycles q (q+1) = 0 at hf
      rw [← toCycles_i,← assoc,hf,zero_comp]
    exact KernelFork.IsLimit.lift' (K.cyclesIsKernel q (q+1) (by simp)) f hz
  let φ : cycleTermSeq K q ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) (bι K (q+1))
    (by simp [T,cycleTermSeq]) (by simp [T,cycleTermSeq])
  haveI : Epi φ.τ₁ := by dsimp [φ]; infer_instance
  haveI : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
  haveI : Mono φ.τ₃ := bι_mono K (q+1)
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hT

/-- Choose the trivial zero-boundary resolution at q=0. Nonzero
boundary degrees and all homology degrees may be prescribed. -/
structure EndResolutions where
  BR : ∀ q, InjectiveResolution (B K q)
  WR : ∀ q, InjectiveResolution (K.homology q)
  BZero : ∀ p, IsZero ((BR 0).cocomplex.X p)

def endResolutions [EnoughInjectives C] : EndResolutions K where
  BR
    | 0 => by
      haveI : Injective (B K 0) := (B0Zero K).injective
      exact InjectiveResolution.self (B K 0)
    | q+1 => InjectiveResolution.of (B K (q+1))
  WR q := InjectiveResolution.of (K.homology q)
  BZero p := by
    cases p with
    | zero => exact B0Zero K
    | succ p => exact isZero_single_obj_X _ _ _ _ (by simp)

variable (T : EndResolutions K)

def ZR (q : ℕ) : InjectiveResolution (K.cycles q) :=
  middleResolution (boundaryCycleSeq K q) (boundaryCycleExact K q) (T.BR q) (T.WR q)

def JR (q : ℕ) : InjectiveResolution (K.X q) :=
  middleResolution (cycleTermSeq K q) (cycleTermExact K q) (ZR K T q) (T.BR (q+1))

def BtoZ (q : ℕ) : (T.BR q).cocomplex ⟶ (ZR K T q).cocomplex :=
  incl (boundaryCycleSeq K q) (boundaryCycleExact K q) (T.BR q) (T.WR q)

def ZtoW (q : ℕ) : (ZR K T q).cocomplex ⟶ (T.WR q).cocomplex :=
  proj (boundaryCycleSeq K q) (boundaryCycleExact K q) (T.BR q) (T.WR q)

def ZtoJ (q : ℕ) : (ZR K T q).cocomplex ⟶ (JR K T q).cocomplex :=
  incl (cycleTermSeq K q) (cycleTermExact K q) (ZR K T q) (T.BR (q+1))

def JtoB (q : ℕ) : (JR K T q).cocomplex ⟶ (T.BR (q+1)).cocomplex :=
  proj (cycleTermSeq K q) (cycleTermExact K q) (ZR K T q) (T.BR (q+1))

@[reassoc (attr := simp)]
lemma BtoZ_ZtoW (q : ℕ) : BtoZ K T q ≫ ZtoW K T q = 0 :=
  incl_proj _ _ _ _

@[reassoc (attr := simp)]
lemma ZtoJ_JtoB (q : ℕ) : ZtoJ K T q ≫ JtoB K T q = 0 :=
  incl_proj _ _ _ _

def BZW (q : ℕ) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (BtoZ K T q) (ZtoW K T q) (BtoZ_ZtoW K T q)

def ZJB (q : ℕ) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (ZtoJ K T q) (JtoB K T q) (ZtoJ_JtoB K T q)

def BZWsplit (q p : ℕ) : ((BZW K T q).map (eval C (ComplexShape.up ℕ) p)).Splitting :=
  degreeSplit _ _ _ _ _

def ZJBsplit (q p : ℕ) : ((ZJB K T q).map (eval C (ComplexShape.up ℕ) p)).Splitting :=
  degreeSplit _ _ _ _ _

def horizontal (q : ℕ) : (JR K T q).cocomplex ⟶ (JR K T (q+1)).cocomplex :=
  JtoB K T q ≫ BtoZ K T (q+1) ≫ ZtoJ K T (q+1)

lemma horizontal_sq (q : ℕ) : horizontal K T q ≫ horizontal K T (q+1) = 0 := by
  simp [horizontal]

/-- Actual Cartan–Eilenberg bicomplex, with horizontal degree q first
and vertical resolution degree p second. -/
def bicomplex : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of (fun q => (JR K T q).cocomplex) (horizontal K T) (horizontal_sq K T)

@[simp]
lemma bicomplex_d (q : ℕ) : (bicomplex K T).d q (q+1) = horizontal K T q :=
  CochainComplex.of_d _ _ _ q

lemma commute (p q : ℕ) :
    ((bicomplex K T).d q (q+1)).f p ≫ ((bicomplex K T).X (q+1)).d p (p+1) =
      ((bicomplex K T).X q).d p (p+1) ≫ ((bicomplex K T).d q (q+1)).f (p+1) :=
  ((bicomplex K T).d q (q+1)).comm _ _

def aug (q : ℕ) : K.X q ⟶ ((bicomplex K T).X q).X 0 := (JR K T q).ι.f 0

lemma BtoZ_aug (q : ℕ) : (T.BR q).ι.f 0 ≫ (BtoZ K T q).f 0 =
    bι K q ≫ (ZR K T q).ι.f 0 := by
  have h := (inclResolution (boundaryCycleSeq K q) (boundaryCycleExact K q) (T.BR q) (T.WR q)).ι_f_zero_comp_hom_f_zero
  rw [CochainComplex.single₀_map_f_zero] at h
  exact h

lemma ZtoW_aug (q : ℕ) : (ZR K T q).ι.f 0 ≫ (ZtoW K T q).f 0 =
    K.homologyπ q ≫ (T.WR q).ι.f 0 := by
  have h := (projResolution (boundaryCycleSeq K q) (boundaryCycleExact K q) (T.BR q) (T.WR q)).ι_f_zero_comp_hom_f_zero
  rw [CochainComplex.single₀_map_f_zero] at h
  exact h

lemma ZtoJ_aug (q : ℕ) : (ZR K T q).ι.f 0 ≫ (ZtoJ K T q).f 0 =
    K.iCycles q ≫ (JR K T q).ι.f 0 := by
  have h := (inclResolution (cycleTermSeq K q) (cycleTermExact K q) (ZR K T q) (T.BR (q+1))).ι_f_zero_comp_hom_f_zero
  rw [CochainComplex.single₀_map_f_zero] at h
  exact h

lemma JtoB_aug (q : ℕ) : (JR K T q).ι.f 0 ≫ (JtoB K T q).f 0 =
    bπ K q ≫ (T.BR (q+1)).ι.f 0 := by
  have h := (projResolution (cycleTermSeq K q) (cycleTermExact K q) (ZR K T q) (T.BR (q+1))).ι_f_zero_comp_hom_f_zero
  rw [CochainComplex.single₀_map_f_zero] at h
  exact h

lemma aug_horizontal (q : ℕ) : aug K T q ≫ (horizontal K T q).f 0 =
    K.d q (q+1) ≫ aug K T (q+1) := by
  change (JR K T q).ι.f 0 ≫
    ((JtoB K T q).f 0 ≫ (BtoZ K T (q+1)).f 0 ≫ (ZtoJ K T (q+1)).f 0) =
      K.d q (q+1) ≫ (JR K T (q+1)).ι.f 0
  rw [← assoc,JtoB_aug,assoc,← assoc ((T.BR (q+1)).ι.f 0),BtoZ_aug,
    assoc,ZtoJ_aug,bπ_bι_assoc,toCycles_i_assoc]

section HorizontalHomology

variable {D : Type*} [Category D] [Abelian D]
variable (G : C ⥤ D) [G.Additive]

/-- The true horizontal row of the CE bicomplex, after an arbitrary
additive functor. Split exactness replaces any exactness hypothesis on G. -/
def row (p : ℕ) : CochainComplex C ℕ := (bicomplex K T).flip.X p

def mappedRow (p : ℕ) : CochainComplex D ℕ :=
  (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj (row K T p)

def mBZW (q p : ℕ) : ShortComplex D :=
  ((BZW K T q).map (eval C (ComplexShape.up ℕ) p)).map G

def mZJB (q p : ℕ) : ShortComplex D :=
  ((ZJB K T q).map (eval C (ComplexShape.up ℕ) p)).map G

def mBZWSplit (q p : ℕ) : (mBZW K T G q p).Splitting := (BZWsplit K T q p).map G

def mZJBSplit (q p : ℕ) : (mZJB K T G q p).Splitting := (ZJBsplit K T q p).map G

abbrev bIn (q p : ℕ) := (mBZW K T G q p).f
abbrev wOut (q p : ℕ) := (mBZW K T G q p).g
abbrev zIn (q p : ℕ) := (mZJB K T G q p).f
abbrev bOut (q p : ℕ) := (mZJB K T G q p).g

instance bInMono (q p : ℕ) : Mono (bIn K T G q p) := (mBZWSplit K T G q p).shortExact.mono_f
instance zInMono (q p : ℕ) : Mono (zIn K T G q p) := (mZJBSplit K T G q p).shortExact.mono_f
instance bOutEpi (q p : ℕ) : Epi (bOut K T G q p) := (mZJBSplit K T G q p).shortExact.epi_g
instance wOutEpi (q p : ℕ) : Epi (wOut K T G q p) := (mBZWSplit K T G q p).shortExact.epi_g

lemma mappedRowD (q p : ℕ) : (mappedRow K T G p).d q (q+1) =
    bOut K T G q p ≫ bIn K T G (q+1) p ≫ zIn K T G (q+1) p := by
  change G.map (((bicomplex K T).d q (q+1)).f p) =
    G.map ((JtoB K T q).f p) ≫ G.map ((BtoZ K T (q+1)).f p) ≫ G.map ((ZtoJ K T (q+1)).f p)
  rw [bicomplex_d]
  simp [horizontal,Functor.map_comp]

/-- Actual incoming boundary map in degree zero factors through the
zero object. In every positive degree it is the split projection. -/
def prevOut (q p : ℕ) : (mappedRow K T G p).X q.pred ⟶ G.obj ((T.BR q).cocomplex.X p) :=
  match q with
  | 0 => 0
  | n+1 => bOut K T G n p

instance prevOutEpi (q p : ℕ) : Epi (prevOut K T G q p) := by
  cases q with
  | zero =>
    constructor
    intro A g h _
    exact (G.map_isZero (T.BZero p)).eq_of_src g h
  | succ n => exact bOutEpi K T G n p

lemma mappedIncomingD (q p : ℕ) : (mappedRow K T G p).d q.pred q =
    prevOut K T G q p ≫ bIn K T G q p ≫ zIn K T G q p := by
  cases q with
  | zero =>
    change (mappedRow K T G p).d 0 0 = (0 : _ ⟶ _) ≫ _
    rw [(mappedRow K T G p).shape 0 0 (by decide),zero_comp]
  | succ n => exact mappedRowD K T G n p

def mappedShort (q p : ℕ) : ShortComplex D :=
  (mappedRow K T G p).sc' q.pred q (q+1)

lemma rowCycleCondition (q p : ℕ) : zIn K T G q p ≫ (mappedShort K T G q p).g = 0 := by
  change zIn K T G q p ≫ (mappedRow K T G p).d q (q+1) = 0
  rw [mappedRowD,← assoc,(mZJB K T G q p).zero,zero_comp]

/-- The actual left term of the split Z-J-B row is the kernel of the
horizontal differential, proved by cancelling its following two split monos. -/
def rowCycleKernel (q p : ℕ) :
    IsLimit (KernelFork.ofι (zIn K T G q p) (rowCycleCondition K T G q p)) := by
  refine KernelFork.IsLimit.ofι' _ _ (fun {A} f hf => ?_)
  have h : f ≫ bOut K T G q p = 0 := by
    apply (cancel_mono (bIn K T G (q+1) p)).mp
    apply (cancel_mono (zIn K T G (q+1) p)).mp
    change f ≫ (mappedRow K T G p).d q (q+1) = 0 at hf
    rw [mappedRowD] at hf
    simpa only [assoc,zero_comp] using hf
  exact KernelFork.IsLimit.lift' (mZJBSplit K T G q p).fIsKernel f h

lemma rowBoundaryFactor (q p : ℕ) :
    (rowCycleKernel K T G q p).lift (KernelFork.ofι _ (mappedShort K T G q p).zero) =
      prevOut K T G q p ≫ bIn K T G q p := by
  apply (cancel_mono (zIn K T G q p)).mp
  have hf := (rowCycleKernel K T G q p).fac (KernelFork.ofι _ (mappedShort K T G q p).zero) WalkingParallelPair.zero
  change (rowCycleKernel K T G q p).lift (KernelFork.ofι _ (mappedShort K T G q p).zero) ≫ zIn K T G q p = (mappedShort K T G q p).f at hf
  rw [hf]
  change (mappedRow K T G p).d q.pred q = _
  rw [mappedIncomingD,assoc]

lemma rowCokerCondition (q p : ℕ) :
    (rowCycleKernel K T G q p).lift (KernelFork.ofι _ (mappedShort K T G q p).zero) ≫
      wOut K T G q p = 0 := by
  rw [rowBoundaryFactor,assoc,(mBZW K T G q p).zero,comp_zero]

/-- The actual horizontal boundaries are the image of the incoming
differential: the factor to the chosen B term is epi and the map onward
through Z into J is mono. -/
def rowBoundaryImage (q p : ℕ) : Abelian.image ((mappedShort K T G q p).f) ≅
    G.obj ((T.BR q).cocomplex.X p) := by
  let e := prevOut K T G q p
  let m := bIn K T G q p ≫ zIn K T G q p
  have hc : e ≫ m = (mappedShort K T G q p).f := (mappedIncomingD K T G q p).symm
  haveI : Epi e := prevOutEpi K T G q p
  haveI : StrongEpi e := strongEpi_of_epi e
  haveI : Mono m := by dsimp [m]; infer_instance
  exact Abelian.imageIsoImage _ ≪≫ (Limits.image.isoStrongEpiMono e m hc).symm

lemma rowBoundaryImage_i (q p : ℕ) :
    (rowBoundaryImage K T G q p).hom ≫ bIn K T G q p ≫ zIn K T G q p =
      Abelian.image.ι ((mappedShort K T G q p).f) := by
  unfold rowBoundaryImage
  rw [Iso.trans_hom,Iso.symm_hom,assoc,Limits.image.isoStrongEpiMono_inv_comp_mono,
    Abelian.imageIsoImage_hom_comp_image_ι]

def rowHomologyData (q p : ℕ) : (mappedShort K T G q p).LeftHomologyData where
  K := G.obj ((ZR K T q).cocomplex.X p)
  H := G.obj ((T.WR q).cocomplex.X p)
  i := zIn K T G q p
  π := wOut K T G q p
  wi := rowCycleCondition K T G q p
  hi := rowCycleKernel K T G q p
  wπ := rowCokerCondition K T G q p
  hπ := isCokernelEpiComp (mBZWSplit K T G q p).gIsCokernel
    (prevOut K T G q p) (rowBoundaryFactor K T G q p)

def mappedCyclesIso (q p : ℕ) :
    (mappedRow K T G p).cycles q ≅ G.obj ((ZR K T q).cocomplex.X p) :=
  (mappedRow K T G p).cyclesIsoSc' q.pred q (q+1)
    (by cases q <;> simp [CochainComplex.prev_nat_zero,CochainComplex.prev_nat_succ]) (by simp)
    ≪≫ (rowHomologyData K T G q p).cyclesIso

def mappedHomologyIso (q p : ℕ) :
    (mappedRow K T G p).homology q ≅ G.obj ((T.WR q).cocomplex.X p) :=
  (mappedRow K T G p).homologyIsoSc' q.pred q (q+1)
    (by cases q <;> simp [CochainComplex.prev_nat_zero,CochainComplex.prev_nat_succ]) (by simp)
    ≪≫ (rowHomologyData K T G q p).homologyIso

@[reassoc (attr := simp)]
lemma mappedCyclesIso_i (q p : ℕ) :
    (mappedCyclesIso K T G q p).hom ≫ zIn K T G q p = (mappedRow K T G p).iCycles q := by
  change (_ ≫ (rowHomologyData K T G q p).cyclesIso.hom) ≫ (rowHomologyData K T G q p).i = _
  rw [assoc,ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i]
  unfold mappedShort
  exact cyclesIsoSc'_hom_iCycles _ _ _ _ _ _

@[reassoc]
lemma mappedHomologyIso_π (q p : ℕ) :
    (mappedRow K T G p).homologyπ q ≫ (mappedHomologyIso K T G q p).hom =
      (mappedCyclesIso K T G q p).hom ≫ wOut K T G q p := by
  unfold mappedHomologyIso mappedCyclesIso
  rw [Iso.trans_hom,Iso.trans_hom,← assoc,π_homologyIsoSc'_hom,assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,assoc]
  rfl

/-- Vertical differential as an actual morphism of mapped horizontal rows. -/
def verticalRowMap (p p' : ℕ) : mappedRow K T G p ⟶ mappedRow K T G p' :=
  (G.mapHomologicalComplex _).map ((bicomplex K T).flip.d p p')

@[simp]
lemma verticalRowMap_f (p p' q : ℕ) :
    (verticalRowMap K T G p p').f q = G.map ((JR K T q).cocomplex.d p p') := rfl

lemma vertical_cycles (q p p' : ℕ) :
    cyclesMap (verticalRowMap K T G p p') q ≫ (mappedCyclesIso K T G q p').hom =
      (mappedCyclesIso K T G q p).hom ≫ G.map ((ZR K T q).cocomplex.d p p') := by
  apply (cancel_mono (zIn K T G q p')).mp
  rw [assoc,mappedCyclesIso_i,cyclesMap_i]
  change (mappedRow K T G p).iCycles q ≫ G.map ((JR K T q).cocomplex.d p p') =
    ((mappedCyclesIso K T G q p).hom ≫ G.map ((ZR K T q).cocomplex.d p p')) ≫
      G.map ((ZtoJ K T q).f p')
  rw [assoc,← G.map_comp,← (ZtoJ K T q).comm, G.map_comp,← assoc]
  change _ = ((mappedCyclesIso K T G q p).hom ≫ zIn K T G q p) ≫ _
  rw [mappedCyclesIso_i]

lemma vertical_homology (q p p' : ℕ) :
    homologyMap (verticalRowMap K T G p p') q ≫ (mappedHomologyIso K T G q p').hom =
      (mappedHomologyIso K T G q p).hom ≫ G.map ((T.WR q).cocomplex.d p p') := by
  apply (cancel_epi ((mappedRow K T G p).homologyπ q)).mp
  rw [← assoc,homologyπ_naturality,assoc,mappedHomologyIso_π,← assoc,vertical_cycles,assoc]
  change (mappedCyclesIso K T G q p).hom ≫ G.map ((ZR K T q).cocomplex.d p p') ≫
      G.map ((ZtoW K T q).f p') = _
  rw [← G.map_comp,← (ZtoW K T q).comm,G.map_comp,← assoc]
  change ((mappedCyclesIso K T G q p).hom ≫ wOut K T G q p) ≫ _ = _
  rw [← mappedHomologyIso_π,assoc]

/-- Taking horizontal homology gives a true cochain complex in the
remaining vertical degree, isomorphic to the termwise mapped W resolution. -/
def verticalHomologyComplex (q : ℕ) : CochainComplex D ℕ :=
  ((homologyFunctor D (ComplexShape.up ℕ) q).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (((G.mapHomologicalComplex (ComplexShape.up ℕ)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (bicomplex K T).flip)

def verticalHomologyComplexIso (q : ℕ) :
    verticalHomologyComplex K T G q ≅
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((T.WR q).cocomplex) :=
  HomologicalComplex.Hom.isoOfComponents (fun p => mappedHomologyIso K T G q p) (by
    intro p p' _
    exact (vertical_homology K T G q p p').symm)

end HorizontalHomology

/-- The actual augmentation into the horizontal row of vertical degree
zero is a cochain map, and its individual components are precisely
the injective resolution augmentations. -/
def augmentation : K ⟶ row K T 0 where
  f := aug K T
  comm' q q' h := by
    obtain rfl : q+1=q' := h
    change aug K T q ≫ ((bicomplex K T).d q (q+1)).f 0 = _
    rw [bicomplex_d,aug_horizontal]

lemma augmentationVerticalZero (q : ℕ) :
    (augmentation K T).f q ≫ ((bicomplex K T).X q).d 0 1 = 0 :=
  (JR K T q).ι_f_zero_comp_complex_d


end CE
end
end MathLibrary.HomologicalAlgebra.CartanEilenbergConstruction
