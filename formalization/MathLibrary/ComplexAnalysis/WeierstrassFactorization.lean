import MathLibrary.ComplexAnalysis.WeierstrassZeroConstruction
import MathLibrary.ComplexAnalysis.NormalizedEntireQuotient
import MathLibrary.ComplexAnalysis.HolomorphicLogarithmAndRoots
import Mathlib.Logic.Denumerable

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology Classical BigOperators

noncomputable section

private theorem entire_order_ne_top {f : ℂ→ℂ} (hf : Differentiable ℂ f) (hn : f≠0) (z : ℂ) :
    analyticOrderAt f z ≠ ⊤ := by
  intro ht
  have he := (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.mp ht)
  exact hn (funext fun w => he (mem_univ w))

/-- Math Workspace anchor: h-d7b0ac99da95220a -/
theorem entireZeros_finite_on_compacts {f : ℂ→ℂ} (hf : Differentiable ℂ f) (hn : f≠0)
    {K : Set ℂ} (hK : IsCompact K) : ({z | f z=0}∩K).Finite := by
  by_contra hfin
  have hinf : ({z | f z=0}∩K).Infinite := hfin
  obtain ⟨a,ha,hacc⟩ := hinf.exists_accPt_of_subset_isCompact hK inter_subset_right
  have hnon : ∀ᶠ z in 𝓝[≠] a, f z≠0 := by
    by_contra hh
    exact hn (funext fun z =>
      (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (mem_univ a) (by simpa only [Filter.Frequently,not_not] using hh) (mem_univ z))
  haveI : NeBot (𝓝[≠] a ⊓ 𝓟 ({z | f z=0}∩K)) := hacc
  have hpr : ∀ᶠ z in 𝓟 ({z | f z=0}∩K), f z=0 :=
    Filter.eventually_principal.mpr (fun z hz => hz.1)
  have hz : ∀ᶠ z in 𝓝[≠] a ⊓ 𝓟 ({z | f z=0}∩K), f z=0 :=
    hpr.filter_mono inf_le_right
  obtain ⟨z,hz',hnz⟩ := (hz.and (hnon.filter_mono inf_le_left)).exists
  exact hnz hz'

/-- Math Workspace anchor: h-d7b0ac99da95220a -/
def entireZeroOccurrences (f : ℂ→ℂ) : Set (ℂ×ℕ) :=
  {p | p.1≠0 ∧ p.2<analyticOrderNatAt f p.1}

private theorem entireZeroOccurrence_is_zero {f : ℂ→ℂ} (hf : Differentiable ℂ f)
    {p : ℂ×ℕ} (hp : p∈entireZeroOccurrences f) : f p.1=0 := by
  by_contra hn
  have ha := (hf.differentiableOn.analyticOnNhd isOpen_univ) p.1 (mem_univ p.1)
  have he := ha.analyticOrderAt_eq_zero.mpr hn
  have hh := hp.2
  simp [analyticOrderNatAt,he] at hh

private theorem entireZeroOccurrences_finite_disk {f : ℂ→ℂ}
    (hf : Differentiable ℂ f) (hn : f≠0) (R : ℝ) :
    {p : ℂ×ℕ | p∈entireZeroOccurrences f ∧ ‖p.1‖≤R}.Finite := by
  let Z := {z | f z=0}∩closedBall (0:ℂ) R
  have hZ : Z.Finite := entireZeros_finite_on_compacts hf hn (isCompact_closedBall _ _)
  have H : (⋃ z∈Z, (fun k : ℕ => (z,k)) '' Iio (analyticOrderNatAt f z)).Finite :=
    hZ.biUnion (fun z _ => (Set.finite_Iio _).image _)
  apply H.subset
  intro p hp
  have hz : p.1∈Z := ⟨entireZeroOccurrence_is_zero hf hp.1, mem_closedBall_zero_iff.mpr hp.2⟩
  exact mem_iUnion.mpr ⟨p.1,mem_iUnion.mpr ⟨hz,⟨p.2,hp.1.2,rfl⟩⟩⟩

private theorem entireZeroOccurrences_countable {f : ℂ→ℂ}
    (hf : Differentiable ℂ f) (hn : f≠0) : (entireZeroOccurrences f).Countable := by
  have H : (⋃ R : ℕ, {p : ℂ×ℕ | p∈entireZeroOccurrences f ∧ ‖p.1‖≤(R:ℝ)}).Countable :=
    Set.countable_iUnion fun R => (entireZeroOccurrences_finite_disk hf hn R).countable
  apply H.mono
  intro p hp
  obtain ⟨R,hR⟩ := exists_nat_ge ‖p.1‖
  exact mem_iUnion.mpr ⟨R,hp,hR⟩

private def entireZeroFiberEquiv (f : ℂ→ℂ) {z : ℂ} (hz : z≠0) :
    {p : entireZeroOccurrences f // p.val.1=z} ≃ Fin (analyticOrderNatAt f z) where
  toFun p := ⟨p.val.val.2,by simpa [p.property] using p.val.property.2⟩
  invFun n := ⟨⟨(z,n),hz,n.isLt⟩,rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl
  right_inv n := by ext; rfl

private def indexFiberEquiv {ι : Type*} (f : ℂ→ℂ)
    (e : ι ≃ entireZeroOccurrences f) (z : ℂ) :
    {i : ι // (e i).val.1=z} ≃ {p : entireZeroOccurrences f // p.val.1=z} where
  toFun i := ⟨e i,i.property⟩
  invFun p := ⟨e.symm p,by simpa using p.property⟩
  left_inv i := by ext; simp
  right_inv p := by
    apply Subtype.ext
    exact e.apply_symm_apply p.val

/-- Math Workspace anchor: h-d7b0ac99da95220a -/
theorem entireZeroListing {f : ℂ→ℂ} (hf : Differentiable ℂ f) (hn : f≠0) :
    (∃ (N : ℕ) (a : ℕ→ℂ), (∀ n<N, a n≠0) ∧
      ∀ z ≠ (0:ℂ), ((Finset.range N).filter (fun n => a n=z)).card = analyticOrderNatAt f z) ∨
    (∃ a : ℕ→ℂ, (∀ n, a n≠0) ∧ EscapingZeroSequence a ∧
      ∀ z ≠ (0:ℂ), {n | a n=z}.ncard=analyticOrderNatAt f z) := by
  let T := entireZeroOccurrences f
  by_cases hfin : T.Finite
  · letI : Finite T := finite_coe_iff.mpr hfin
    let N := Nat.card T
    let e : Fin N ≃ T := (Finite.equivFin T).symm
    let a : ℕ→ℂ := fun n => if h : n<N then (e ⟨n,h⟩).val.1 else 1
    left
    refine ⟨N,a,?_,?_⟩
    · intro n hn
      simpa [a,hn] using (e ⟨n,hn⟩).property.1
    · intro z hz
      let s := (Finset.range N).filter (fun n => a n=z)
      let ee : (s : Set ℕ) ≃ {i : Fin N // (e i).val.1=z} := {
        toFun n := by
          have hn : n.val<N ∧ a n.val=z := by simpa [s] using n.property
          exact ⟨⟨n,hn.1⟩,by simpa [a,hn.1] using hn.2⟩
        invFun i := ⟨i.val.val,by simp [s,a,i.val.isLt,i.property]⟩
        left_inv n := by ext; rfl
        right_inv i := by ext; rfl }
      have E := ee.trans ((indexFiberEquiv f e z).trans (entireZeroFiberEquiv f hz))
      have H := Nat.card_congr E
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin] at H
      exact H
  · letI : Countable T := Set.countable_coe_iff.mpr (entireZeroOccurrences_countable hf hn)
    letI : Infinite T := infinite_coe_iff.mpr hfin
    let e : ℕ ≃ T := nonempty_equiv_of_countable.some
    let a : ℕ→ℂ := fun n => (e n).val.1
    right
    refine ⟨a,fun n => (e n).property.1,?_,?_⟩
    · intro R
      let s := {p : ℂ×ℕ | p∈entireZeroOccurrences f ∧ ‖p.1‖≤R}
      have hS := entireZeroOccurrences_finite_disk hf hn R
      have hI : Function.Injective (fun n : ℕ => (e n).val) :=
        Subtype.val_injective.comp e.injective
      apply (hS.preimage hI.injOn).subset
      intro n hn
      exact ⟨(e n).property,hn⟩
    · intro z hz
      have E := (indexFiberEquiv f e z).trans (entireZeroFiberEquiv f hz)
      simpa [a] using Nat.card_congr E

/-- Math Workspace anchor: h-d7b0ac99da95220a -/
theorem entireFactorization_from_exact_orders {f P : ℂ→ℂ}
    (hf : Differentiable ℂ f) (hP : Differentiable ℂ P) (hPn : P≠0)
    (horder : ∀ z, analyticOrderAt f z=analyticOrderAt P z) :
    ∃ H : ℂ→ℂ, Differentiable ℂ H ∧ ∀ z, f z=P z*Complex.exp (H z) := by
  obtain ⟨Q,hQ,hQn,hF,_⟩ := equalOrderEntireQuotient hf hP hPn horder
  obtain ⟨H,hH,hE⟩ := simply_connected_holomorphic_logarithm isOpen_univ
    (convex_complex_domain_simply_connected convex_univ univ_nonempty) hQ.differentiableOn (fun z _ => hQn z)
  refine ⟨H,differentiableOn_univ.mp hH,?_⟩
  intro z
  rw [hE z (mem_univ z)]
  exact hF z

/-- Math Workspace anchor: h-d7b0ac99da95220a -/
theorem weierstrassFactorization (f : ℂ→ℂ) (hf : Differentiable ℂ f) (hn : f≠0) :
    ∃ P H : ℂ→ℂ, Differentiable ℂ P ∧ Differentiable ℂ H ∧
      (∀ z, analyticOrderAt P z=analyticOrderAt f z) ∧
      (∀ z, f z=P z*Complex.exp (H z)) ∧
      ((∃ (N : ℕ) (a : ℕ→ℂ), (∀ n<N, a n≠0) ∧
        (∀ z ≠ (0:ℂ), ((Finset.range N).filter (fun n => a n=z)).card = analyticOrderNatAt f z) ∧
        P = (fun z => z^(analyticOrderNatAt f 0) * ∏ n ∈ Finset.range N, (1-z/a n))) ∨
       (∃ a : ℕ→ℂ, (∀ n, a n≠0) ∧ EscapingZeroSequence a ∧
         (∀ z ≠ (0:ℂ), {n | a n=z}.ncard=analyticOrderNatAt f z) ∧
         P = (fun z => z^(analyticOrderNatAt f 0)*weierstrassZeroProduct a z))) := by
  let m := analyticOrderNatAt f 0
  have hfOrder : ∀ z, analyticOrderAt f z=(analyticOrderNatAt f z:ℕ∞) :=
    fun z => (Nat.cast_analyticOrderNatAt (entire_order_ne_top hf hn z)).symm
  rcases entireZeroListing hf hn with ⟨N,a,ha,hl⟩ | ⟨a,ha,hEsc,hl⟩
  · let P : ℂ→ℂ := fun z => z^m * ∏ n ∈ Finset.range N, (1-z/a n)
    obtain ⟨hP,h0,hord⟩ := weierstrassFiniteConstruction a N m ha
    have hSame : ∀ z, analyticOrderAt P z=analyticOrderAt f z := by
      intro z
      by_cases hz : z=0
      · subst z; exact h0.trans (hfOrder 0).symm
      · exact (hord z hz).trans (by rw [hl z hz,hfOrder])
    have hPn : P≠0 := by
      intro he
      have htop : analyticOrderAt P 0 = ⊤ := analyticOrderAt_eq_top.mpr (by simp [he])
      exact entire_order_ne_top hf hn 0 ((hSame 0).symm.trans htop)
    obtain ⟨H,hH,hE⟩ := entireFactorization_from_exact_orders hf hP hPn (fun z => (hSame z).symm)
    exact ⟨P,H,hP,hH,hSame,hE,Or.inl ⟨N,a,ha,hl,rfl⟩⟩
  · let P : ℂ→ℂ := fun z => z^m*weierstrassZeroProduct a z
    obtain ⟨hP,h0,hord⟩ := weierstrassZeroConstruction a hEsc ha m
    have hSame : ∀ z, analyticOrderAt P z=analyticOrderAt f z := by
      intro z
      by_cases hz : z=0
      · subst z; exact h0.trans (hfOrder 0).symm
      · exact (hord z hz).trans (by rw [hl z hz,hfOrder])
    have hPn : P≠0 := by
      intro he
      have htop : analyticOrderAt P 0 = ⊤ := analyticOrderAt_eq_top.mpr (by simp [he])
      exact entire_order_ne_top hf hn 0 ((hSame 0).symm.trans htop)
    obtain ⟨H,hH,hE⟩ := entireFactorization_from_exact_orders hf hP hPn (fun z => (hSame z).symm)
    exact ⟨P,H,hP,hH,hSame,hE,Or.inr ⟨a,ha,hEsc,hl,rfl⟩⟩

end
end MathLibrary.ComplexAnalysis
