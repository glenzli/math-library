import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Stone–Weierstrass for indistinguishable points
Chapter 4 of the Approximation Theory manuscript.

We reuse Mathlib's lattice and Stone–Weierstrass results, and adapt the
two finite subcover construction to the weaker, fixed-target hypothesis
rather than strong separation for every continuous function.
-/

namespace MathLibrary.ApproximationTheory

open ContinuousMap
open scoped Topology
noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Math Workspace anchor: h-3ccdcd2c1f90a010
Fixed-target two-point matching, not strong separation for every function. -/
theorem lattice_match_target [Nonempty K] (L : Set C(K, ℝ)) (f : C(K, ℝ))
    (hInf : ∀ g ∈ L, ∀ h ∈ L, g ⊓ h ∈ L)
    (hSup : ∀ g ∈ L, ∀ h ∈ L, g ⊔ h ∈ L)
    (hMatch : ∀ x y : K, ∃ g ∈ L, g x = f x ∧ g y = f y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ h ∈ L, ‖h-f‖ < ε := by
  classical
  choose g hg gx gy using hMatch
  let U (x y : K) : Set K := {z | f z - ε < g x y z}
  have U_nhds (x y : K) : U x y ∈ 𝓝 y := by
    apply IsOpen.mem_nhds
    · apply isOpen_lt <;> fun_prop
    · change f y-ε < g x y y
      rw [gy]
      exact sub_lt_self _ hε
  choose ys hys using fun x => CompactSpace.elim_nhds_subcover (U x) (U_nhds x)
  have yn (x : K) : (ys x).Nonempty :=
    Set.nonempty_of_union_eq_top_of_nonempty _ _ inferInstance (hys x)
  let h (x : K) : C(K, ℝ) := (ys x).sup' (yn x) (g x)
  have hh (x : K) : h x ∈ L :=
    Finset.sup'_mem L hSup _ _ _ fun y _ => hg x y
  have hlo (x z : K) : f z-ε < h x z := by
    obtain ⟨y,hy,hz⟩ := Set.exists_set_mem_of_union_eq_top _ _ (hys x) z
    simp only [h,coe_sup',Finset.sup'_apply,Finset.lt_sup'_iff]
    exact ⟨y,hy,hz⟩
  have hx (x : K) : h x x = f x := by simp [h,gx]
  let W (x : K) : Set K := {z | h x z < f z + ε}
  have W_nhds (x : K) : W x ∈ 𝓝 x := by
    apply IsOpen.mem_nhds
    · apply isOpen_lt <;> fun_prop
    · change h x x < f x+ε
      rw [hx]
      exact lt_add_of_pos_right _ hε
  obtain ⟨xs,hxs⟩ := CompactSpace.elim_nhds_subcover W W_nhds
  have xn : xs.Nonempty :=
    Set.nonempty_of_union_eq_top_of_nonempty _ _ inferInstance hxs
  let k : C(K, ℝ) := xs.inf' xn h
  refine ⟨k,Finset.inf'_mem L hInf _ _ _ fun x _ => hh x,?_⟩
  rw [← dist_eq_norm,ContinuousMap.dist_lt_iff hε]
  intro z
  rw [Real.dist_eq,abs_lt]
  obtain ⟨x,hm,hz⟩ := Set.exists_set_mem_of_union_eq_top _ _ hxs z
  have hhi : k z < f z+ε := by
    simp only [k,ContinuousMap.inf'_apply,Finset.inf'_lt_iff]
    exact ⟨x,hm,hz⟩
  have hlow : f z-ε < k z := by
    simp only [k,ContinuousMap.inf'_apply,Finset.lt_inf'_iff]
    exact fun x _ => hlo x z
  constructor <;> linarith

/-- Two points are observationally equivalent when every algebra element has equal values. -/
def algebraObservationalEq (A : Subalgebra ℝ C(K, ℝ)) (x y : K) : Prop :=
  ∀ g ∈ A, (g : C(K,ℝ)) x = g y

omit [CompactSpace K] in
private theorem two_point_algebra_match (A : Subalgebra ℝ C(K, ℝ)) (f : C(K, ℝ))
    (hf : ∀ x y, algebraObservationalEq A x y → f x=f y)
    (x y : K) : ∃ g ∈ A, g x=f x ∧ g y=f y := by
  classical
  by_cases he : algebraObservationalEq A x y
  · refine ⟨algebraMap ℝ C(K, ℝ) (f x),A.algebraMap_mem _,?_,?_⟩
    · simp
    · simpa using hf x y he
  · have hs : ∃ g ∈ A, (g : C(K,ℝ)) x ≠ g y := by
      simpa [algebraObservationalEq] using he
    obtain ⟨g,hg,hne⟩ := hs
    let c (t : ℝ) : C(K,ℝ) := algebraMap ℝ C(K,ℝ) t
    let h := c (f x) + (((f y-f x)/(g y-g x)) : ℝ) • (g-c (g x))
    refine ⟨h,A.add_mem (A.algebraMap_mem _) (A.smul_mem (A.sub_mem hg (A.algebraMap_mem _)) _),?_,?_⟩
    · simp [h,c]
    · simp [h,c]
      have hdiff : g y-g x ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp
      ring

/-- Math Workspace anchor: h-5f67ab30791cdd3d
The closure is exactly all continuous functions constant on observational equivalence classes.
Includes the separating-points case, not just density under separation. -/
theorem stone_weierstrass_observational [Nonempty K] (A : Subalgebra ℝ C(K, ℝ)) :
    (A.topologicalClosure : Set C(K, ℝ)) =
      {f | ∀ x y, algebraObservationalEq A x y → f x=f y} ∧
    (A.SeparatesPoints → A.topologicalClosure = ⊤) := by
  constructor
  · ext f
    constructor
    · intro hf x y hxy
      rw [Subalgebra.topologicalClosure_coe] at hf
      by_contra hne
      have hpos : 0 < |f x-f y| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hf (|f x-f y|/3) (by positivity)
      have hdx := (ContinuousMap.dist_lt_iff (by positivity : 0 < |f x-f y|/3)).mp hd x
      have hdy := (ContinuousMap.dist_lt_iff (by positivity : 0 < |f x-f y|/3)).mp hd y
      have hEq := hxy g hg
      rw [Real.dist_eq] at hdx hdy
      have tri : |f x-f y| ≤ |f x-g x| + |f y-g y| := by
        calc
          _ = |(f x-g x)-(f y-g y)| := by rw [hEq]; congr 1; ring
          _ ≤ _ := abs_sub _ _
      linarith
    · intro hf
      have closedB := A.isClosed_topologicalClosure
      have hIn (g : C(K,ℝ)) (hg : g ∈ A.topologicalClosure) (h : C(K,ℝ)) (hh : h ∈ A.topologicalClosure) :
          g ⊓ h ∈ A.topologicalClosure :=
        inf_mem_closed_subalgebra A.topologicalClosure closedB ⟨g,hg⟩ ⟨h,hh⟩
      have hSu (g : C(K,ℝ)) (hg : g ∈ A.topologicalClosure) (h : C(K,ℝ)) (hh : h ∈ A.topologicalClosure) :
          g ⊔ h ∈ A.topologicalClosure :=
        sup_mem_closed_subalgebra A.topologicalClosure closedB ⟨g,hg⟩ ⟨h,hh⟩
      have hMatch (x y : K) : ∃ g ∈ A.topologicalClosure, (g : C(K,ℝ)) x=f x ∧ g y=f y := by
        obtain ⟨g,hg,hx,hy⟩ := two_point_algebra_match A f hf x y
        exact ⟨g,A.le_topologicalClosure hg,hx,hy⟩
      apply closedB.closure_subset
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨g,hg,hd⟩ := lattice_match_target (A.topologicalClosure : Set C(K,ℝ)) f hIn hSu hMatch ε hε
      exact ⟨g,hg,by rw [dist_comm,dist_eq_norm]; exact hd⟩
  · exact subalgebra_topologicalClosure_eq_top_of_separatesPoints A


/-- Math Workspace anchor: h-40d4cdaa2fda3b20
Multivariate real polynomial approximation on any compact Euclidean set, not
only a product of intervals. The quantified candidate is an actual MvPolynomial. -/
theorem compact_euclidean_polynomial_approximation {d : ℕ}
    (S : Set (Fin d → ℝ)) (hS : IsCompact S) (f : C(S, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ x : S, |MvPolynomial.eval x.val P-f x| < ε := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let coord (i : Fin d) : C(S, ℝ) :=
    ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩
  let evalPoly : MvPolynomial (Fin d) ℝ →ₐ[ℝ] C(S, ℝ) := MvPolynomial.aeval coord
  have sep : evalPoly.range.SeparatesPoints := by
    intro x y hne
    have hxy : ∃ i : Fin d, x.val i ≠ y.val i := by
      by_contra! h
      exact hne (Subtype.ext (funext h))
    obtain ⟨i,hi⟩ := hxy
    refine ⟨⇑(coord i),⟨coord i,?_,rfl⟩,hi⟩
    exact (AlgHom.mem_range _).mpr ⟨MvPolynomial.X i,MvPolynomial.aeval_X coord i⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    evalPoly.range sep f ε hε
  obtain ⟨P,hP⟩ := (AlgHom.mem_range _).mp g.property
  refine ⟨P,fun x => ?_⟩
  have hv : (evalPoly P) x = MvPolynomial.eval x.val P := by
    change (ContinuousMap.evalAlgHom ℝ ℝ x) (MvPolynomial.aeval coord P) = _
    rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    rfl
  rw [← hv,hP]
  have hp := (ContinuousMap.norm_lt_iff _ hε).mp hg x
  simpa [Real.norm_eq_abs] using hp


abbrev SliderUnit := Set.Icc (0:ℝ) 1
abbrev SliderSquare := SliderUnit × SliderUnit

def sliderFirst : C(SliderSquare, ℝ) :=
  ⟨fun x => x.1.val, continuous_subtype_val.comp continuous_fst⟩
def sliderSecond : C(SliderSquare, ℝ) :=
  ⟨fun x => x.2.val, continuous_subtype_val.comp continuous_snd⟩

def sliderReadouts (i : Fin 2) : C(SliderSquare, ℝ) :=
  if i = 0 then sliderFirst+sliderSecond else sliderFirst*sliderSecond

def sliderEval : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] C(SliderSquare, ℝ) :=
  MvPolynomial.aeval sliderReadouts

private theorem sliderEval_scalar (P : MvPolynomial (Fin 2) ℝ) (x : SliderSquare) :
    (sliderEval P) x = MvPolynomial.eval (fun i => sliderReadouts i x) P := by
  change (ContinuousMap.evalAlgHom ℝ ℝ x) (MvPolynomial.aeval sliderReadouts P) = _
  rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  rfl

private theorem sliderReadouts_eq_iff (x y : SliderSquare) :
    (∀ i, sliderReadouts i x=sliderReadouts i y) ↔ x=y ∨ x=(y.2,y.1) := by
  constructor
  · intro h
    have hs := h 0
    have hp := h 1
    change x.1.val+x.2.val = y.1.val+y.2.val at hs
    have hp' : x.1.val*x.2.val = y.1.val*y.2.val := by
      simpa [sliderReadouts,sliderFirst,sliderSecond] using hp
    have he : (x.1.val-y.1.val)*(x.1.val-y.2.val)=0 := by
      calc
        _ = x.1.val*(x.1.val+x.2.val-y.1.val-y.2.val) - (x.1.val*x.2.val-y.1.val*y.2.val) := by ring
        _ = 0 := by
          rw [hp', show x.1.val+x.2.val-y.1.val-y.2.val=0 by linarith]
          ring
    rcases mul_eq_zero.mp he with h1|h2
    · left
      apply Prod.ext
      · apply Subtype.ext; linarith
      · apply Subtype.ext; linarith
    · right
      apply Prod.ext
      · apply Subtype.ext; linarith
      · apply Subtype.ext; linarith
  · rintro (rfl|h)
    · simp
    · intro i
      subst x
      by_cases hi : i=0 <;> simp [sliderReadouts,hi,sliderFirst,sliderSecond,add_comm,mul_comm]

/-- Math Workspace anchor: h-9d40b2bdfe1fe003
Identical sum and product readouts are exactly equality up to swap;
all symmetric continuous functions are approximable by polynomials in those
readouts. For the first coordinate the exact minimum is 1/2, attained by half
the sum. -/
theorem slider_readout_approximation :
    (∀ x y : SliderSquare, algebraObservationalEq sliderEval.range x y ↔
      x=y ∨ x=(y.2,y.1)) ∧
    (∀ f : C(SliderSquare, ℝ), (∀ x, f x = f (x.2,x.1)) →
      ∀ ε > 0, ∃ P : MvPolynomial (Fin 2) ℝ, ‖sliderEval P-f‖ < ε) ∧
    (‖sliderEval (MvPolynomial.C (1/2:ℝ) * MvPolynomial.X 0)-sliderFirst‖=1/2) ∧
    (∀ P : MvPolynomial (Fin 2) ℝ, 1/2 ≤ ‖sliderEval P-sliderFirst‖) := by
  let z : SliderUnit := ⟨0,by norm_num,by norm_num⟩
  let o : SliderUnit := ⟨1,by norm_num,by norm_num⟩
  letI : Nonempty SliderSquare := ⟨(z,z)⟩
  have equiv (x y : SliderSquare) :
      algebraObservationalEq sliderEval.range x y ↔ x=y ∨ x=(y.2,y.1) := by
    rw [← sliderReadouts_eq_iff x y]
    constructor
    · intro he i
      have hm : sliderReadouts i ∈ sliderEval.range :=
        (AlgHom.mem_range _).mpr ⟨MvPolynomial.X i,MvPolynomial.aeval_X sliderReadouts i⟩
      exact he _ hm
    · intro he g hg
      obtain ⟨P,rfl⟩ := (AlgHom.mem_range _).mp hg
      rw [sliderEval_scalar,sliderEval_scalar]
      rw [show (fun i => sliderReadouts i x)=(fun i => sliderReadouts i y) from funext he]
  have lower (P : MvPolynomial (Fin 2) ℝ) : 1/2 ≤ ‖sliderEval P-sliderFirst‖ := by
    let g := sliderEval P
    have hm : g ∈ sliderEval.range := (AlgHom.mem_range _).mpr ⟨P,rfl⟩
    have he := (equiv (o,z) (z,o)).mpr (Or.inr rfl) g hm
    have hb1 := ContinuousMap.norm_coe_le_norm (g-sliderFirst) (o,z)
    have hb2 := ContinuousMap.norm_coe_le_norm (g-sliderFirst) (z,o)
    change |g (o,z)-1| ≤ ‖g-sliderFirst‖ at hb1
    change |g (z,o)-0| ≤ ‖g-sliderFirst‖ at hb2
    have hi1 := neg_le_of_abs_le hb1
    have hi2 := le_of_abs_le hb2
    change 1/2 ≤ ‖g-sliderFirst‖
    linarith
  refine ⟨equiv,?_,?_,lower⟩
  · intro f hf ε hε
    have hmem : f ∈ (sliderEval.range.topologicalClosure : Set C(SliderSquare,ℝ)) := by
      rw [(stone_weierstrass_observational sliderEval.range).1]
      intro x y he
      rcases (equiv x y).mp he with rfl|he'
      · rfl
      · rw [he']
        exact (hf y).symm
    rw [Subalgebra.topologicalClosure_coe] at hmem
    obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hmem ε hε
    obtain ⟨P,rfl⟩ := (AlgHom.mem_range _).mp hg
    exact ⟨P,by rw [← dist_eq_norm,dist_comm]; exact hd⟩
  · let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (1/2:ℝ) * MvPolynomial.X 0
    change ‖sliderEval P-sliderFirst‖=1/2
    refine le_antisymm ?_ (lower P)
    apply (ContinuousMap.norm_le _ (by norm_num : 0 ≤ (1/2:ℝ))).mpr
    intro x
    have hval : (sliderEval P-sliderFirst) x = (x.2.val-x.1.val)/2 := by
      simp [sliderEval,P,MvPolynomial.aeval_X,sliderReadouts,sliderFirst,sliderSecond]
      ring
    rw [Real.norm_eq_abs,hval,abs_le]
    have hu0 := x.1.property.1
    have hu1 := x.1.property.2
    have hv0 := x.2.property.1
    have hv1 := x.2.property.2
    constructor <;> linarith

end
end MathLibrary.ApproximationTheory
