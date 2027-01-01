import MathLibrary.ApproximationTheory.RankOneLatticeNodes
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

namespace MathLibrary.ApproximationTheory.RankOneLatticeGCDReduction
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-821bc0b61da2874c -/
def lReducedN {d : ℕ} (N : ℕ) (z : Fin d → ℤ) : ℕ :=
  N/lGeneratorGCD N z

/-- Math Workspace anchor: h-821bc0b61da2874c -/
def lReducedVector {d : ℕ} (N : ℕ) (z : Fin d → ℤ) : Fin d → ℤ :=
  fun i => z i/(lGeneratorGCD N z : ℤ)

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduction_factorization {d : ℕ} (N : ℕ) (z : Fin d → ℤ) :
    lGeneratorGCD N z*lReducedN N z=N ∧
      ∀ i,(lGeneratorGCD N z : ℤ)*lReducedVector N z i=z i := by
  refine ⟨Nat.mul_div_cancel' (l_gcd_dvd_N N z),?_⟩
  intro i
  exact Int.mul_ediv_cancel' (l_gcd_dvd_coord N z i)

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_positive {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ) :
    0<lGeneratorGCD N z ∧ 0<lReducedN N z := by
  have hg := Nat.pos_of_dvd_of_pos (l_gcd_dvd_N N z) hN
  refine ⟨hg,Nat.pos_of_ne_zero ?_⟩
  intro h
  have H := (l_reduction_factorization N z).1
  rw [h,mul_zero] at H
  exact hN.ne' H.symm

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_gcd_one {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ) :
    lGeneratorGCD (lReducedN N z) (lReducedVector N z)=1 := by
  let g := lGeneratorGCD N z
  let M := lReducedN N z
  let zz := lReducedVector N z
  let q := lGeneratorGCD M zz
  have hNmul : g*M=N := (l_reduction_factorization N z).1
  have hZmul (i : Fin d) : (g:ℤ)*zz i=z i := (l_reduction_factorization N z).2 i
  have hu : g*q∣N := hNmul ▸ Nat.mul_dvd_mul_left g (l_gcd_dvd_N M zz)
  have hv (i : Fin d) : ((g*q : ℕ):ℤ)∣z i := by
    rw [Nat.cast_mul,←hZmul i]
    exact mul_dvd_mul_left (g:ℤ) (l_gcd_dvd_coord M zz i)
  have hd : g*q∣g := l_gcd_greatest N z hu hv
  have hd' : g*q∣g*1 := by simpa only [mul_one] using hd
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left (l_reduced_positive hN z).1 hd')

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_node_same_index {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ)
    (θ : UnitAddTorus (Fin d)) (a : ℕ) :
    lNode N z θ a=lNode (lReducedN N z) (lReducedVector N z) θ a := by
  let g := lGeneratorGCD N z
  let M := lReducedN N z
  let zz := lReducedVector N z
  have hg : (g:ℝ)≠0 := by exact_mod_cast (l_reduced_positive hN z).1.ne'
  have hm : (M:ℝ)≠0 := by exact_mod_cast (l_reduced_positive hN z).2.ne'
  have hNmul : (N:ℝ)=(g:ℝ)*(M:ℝ) := by exact_mod_cast (l_reduction_factorization N z).1.symm
  funext i
  have hz : (z i:ℝ)=(g:ℝ)*(zz i:ℝ) := by exact_mod_cast ((l_reduction_factorization N z).2 i).symm
  have H : (a:ℝ)*(z i:ℝ)/(N:ℝ)=(a:ℝ)*(zz i:ℝ)/(M:ℝ) := by
    rw [hz,hNmul]
    field_simp [hg,hm]
  change θ i+(((a:ℝ)*(z i:ℝ)/(N:ℝ)):UnitAddCircle)=
    θ i+(((a:ℝ)*(zz i:ℝ)/(M:ℝ)):UnitAddCircle)
  rw [H]

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_collision_iff {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ)
    (θ : UnitAddTorus (Fin d)) (a b : ℕ) :
    lNode N z θ a=lNode N z θ b ↔ (lReducedN N z : ℤ)∣((a:ℤ)-(b:ℤ)) := by
  rw [l_reduced_node_same_index hN z θ a,l_reduced_node_same_index hN z θ b,
    l_node_eq_iff (l_reduced_positive hN z).2 (lReducedVector N z) θ a b]
  exact ⟨l_coordinate_coprime_cancel (l_reduced_gcd_one hN z),fun H i => dvd_mul_of_dvd_left H _⟩

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_node_period_mul {d : ℕ} {M : ℕ} (hM : 0<M) (z : Fin d → ℤ)
    (θ : UnitAddTorus (Fin d)) (a b : ℕ) :
    lNode M z θ (b+M*a)=lNode M z θ b := by
  apply (l_node_eq_iff hM z θ (b+M*a) b).mpr
  intro i
  refine ⟨(a:ℤ)*z i,?_⟩
  push_cast
  ring

/-- Math Workspace anchor: h-821bc0b61da2874c -/
def lReducedIndexEquiv {d : ℕ} (N : ℕ) (z : Fin d → ℤ) :
    Fin (lGeneratorGCD N z) × Fin (lReducedN N z) ≃ Fin N :=
  finProdFinEquiv.trans (finCongr (l_reduction_factorization N z).1)

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_index_val {d : ℕ} (N : ℕ) (z : Fin d → ℤ)
    (p : Fin (lGeneratorGCD N z) × Fin (lReducedN N z)) :
    (lReducedIndexEquiv N z p).val=p.2.val+lReducedN N z*p.1.val := by
  simp [lReducedIndexEquiv,finProdFinEquiv]

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_index_node {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ)
    (θ : UnitAddTorus (Fin d)) (p : Fin (lGeneratorGCD N z) × Fin (lReducedN N z)) :
    lNode N z θ (lReducedIndexEquiv N z p).val=lNode (lReducedN N z) (lReducedVector N z) θ p.2.val := by
  rw [l_reduced_index_val,l_reduced_node_same_index hN z]
  exact l_node_period_mul (l_reduced_positive hN z).2 (lReducedVector N z) θ p.1.val p.2.val

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_distinct_nodes_reduced {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) :
    lDistinctNodes N z θ=lDistinctNodes (lReducedN N z) (lReducedVector N z) θ := by
  ext x
  simp only [lDistinctNodes,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨p,rfl⟩ := (lReducedIndexEquiv N z).surjective j
    exact ⟨p.2,(l_reduced_index_node hN z θ p).symm⟩
  · rintro ⟨b,rfl⟩
    let a : Fin (lGeneratorGCD N z) := ⟨0,(l_reduced_positive hN z).1⟩
    exact ⟨lReducedIndexEquiv N z (a,b),l_reduced_index_node hN z θ (a,b)⟩

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_distinct_node_card {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) :
    (lDistinctNodes N z θ).card=N/lGeneratorGCD N z := by
  rw [l_distinct_nodes_reduced hN z θ]
  exact l_distinct_node_card (l_reduced_positive hN z).2 (lReducedVector N z) θ (l_reduced_gcd_one hN z)

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_fiber_card {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d))
    (b : Fin (lReducedN N z)) :
    Fintype.card {j : Fin N // lNode N z θ j.val=lNode (lReducedN N z) (lReducedVector N z) θ b.val}=
      lGeneratorGCD N z := by
  let e := lReducedIndexEquiv N z
  let f : Fin (lGeneratorGCD N z) →
    {j : Fin N // lNode N z θ j.val=lNode (lReducedN N z) (lReducedVector N z) θ b.val} :=
    fun a => ⟨e (a,b),l_reduced_index_node hN z θ (a,b)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a a' H
      exact congrArg Prod.fst (e.injective (congrArg Subtype.val H))
    · intro j
      obtain ⟨p,hp⟩ := e.surjective j.val
      have H : lNode (lReducedN N z) (lReducedVector N z) θ p.2.val=
          lNode (lReducedN N z) (lReducedVector N z) θ b.val := by
        rw [←l_reduced_index_node hN z θ p]
        exact (congrArg (fun t : Fin N => lNode N z θ t.val) hp).trans j.property
      have hp2 : p.2=b := l_nodes_injective (l_reduced_positive hN z).2
        (lReducedVector N z) θ (l_reduced_gcd_one hN z) H
      refine ⟨p.1,Subtype.ext ?_⟩
      change e (p.1,b)=j.val
      exact (congrArg (fun t : Fin (lReducedN N z) => e (p.1,t)) hp2.symm).trans hp
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin _)

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_all_distinct_nodes_fibers {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d))
    (x : UnitAddTorus (Fin d)) (hx : x∈lDistinctNodes N z θ) :
    Fintype.card {j : Fin N // lNode N z θ j.val=x}=lGeneratorGCD N z := by
  rw [l_distinct_nodes_reduced hN z θ] at hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
  exact l_reduced_fiber_card hN z θ b

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_rule {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d))
    (f : UnitAddTorus (Fin d) → ℂ) :
    lRule N z θ f=lRule (lReducedN N z) (lReducedVector N z) θ f := by
  let g := lGeneratorGCD N z
  let M := lReducedN N z
  let zz := lReducedVector N z
  let e := lReducedIndexEquiv N z
  have hNmul : (N:ℂ)=(g:ℂ)*(M:ℂ) := by exact_mod_cast (l_reduction_factorization N z).1.symm
  have hg : (g:ℂ)≠0 := by exact_mod_cast (l_reduced_positive hN z).1.ne'
  have hm : (M:ℂ)≠0 := by exact_mod_cast (l_reduced_positive hN z).2.ne'
  have H : (∑ j : Fin N,f (lNode N z θ j.val))=(g:ℂ)*∑ b : Fin M,f (lNode M zz θ b.val) := by
    calc
      _ = ∑ p : Fin g × Fin M,f (lNode N z θ (e p).val) :=
        (Equiv.sum_comp e (fun j : Fin N => f (lNode N z θ j.val))).symm
      _ = ∑ p : Fin g × Fin M,f (lNode M zz θ p.2.val) := by
        apply Finset.sum_congr rfl
        intro p _
        exact congrArg f (l_reduced_index_node hN z θ p)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        change (∑ _ : Fin g,∑ b : Fin M,f (lNode M zz θ b.val))=(g:ℂ)*∑ b : Fin M,f (lNode M zz θ b.val)
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [l_rule_fin_sum,l_rule_fin_sum,H,hNmul]
  let B := ∑ b : Fin M,f (lNode M zz θ b.val)
  change (1/((g:ℂ)*(M:ℂ)))*((g:ℂ)*B)=(1/(M:ℂ))*B
  rw [←mul_assoc]
  have Hc : (1/((g:ℂ)*(M:ℂ)))*(g:ℂ)=1/(M:ℂ) := by field_simp [hg,hm]
  rw [Hc]

/-- Math Workspace anchor: h-821bc0b61da2874c -/
theorem l_reduced_singleton_case {d : ℕ} {N : ℕ} (hN : 0<N) (z : Fin d → ℤ) (θ : UnitAddTorus (Fin d))
    (hg : lReducedN N z=1) (f : UnitAddTorus (Fin d) → ℂ) :
    lDistinctNodes N z θ={θ} ∧ lRule N z θ f=f θ := by
  constructor
  · rw [l_distinct_nodes_reduced hN z θ]
    have H : (lDistinctNodes (lReducedN N z) (lReducedVector N z) θ).card=1 :=
      (l_distinct_node_card (l_reduced_positive hN z).2 (lReducedVector N z) θ (l_reduced_gcd_one hN z)).trans hg
    have hθ : θ∈lDistinctNodes (lReducedN N z) (lReducedVector N z) θ := by
      apply Finset.mem_image.mpr
      exact ⟨⟨0,(l_reduced_positive hN z).2⟩,Finset.mem_univ _,l_node_zero _ _ _⟩
    rcases Finset.card_eq_one.mp H with ⟨y,hy⟩
    rw [hy] at hθ ⊢
    rw [Finset.mem_singleton.mp hθ]
  · rw [l_reduced_rule hN z θ f,hg,lRule]
    simp [l_node_zero]

end
end MathLibrary.ApproximationTheory.RankOneLatticeGCDReduction
