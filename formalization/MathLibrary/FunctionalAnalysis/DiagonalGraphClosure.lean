-- Candidate Ex17.2: actual c00 and maximal n-diagonal graph closure.
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
local notation "ℓ₂" => lp (fun _ : ℕ=>ℂ) 2
def maximalDiagonalDomain (a:ℕ→ℝ) : Submodule ℂ ℓ₂ where
  carrier:={x | Memℓp (fun j=>(a j:ℂ)*x j) 2}
  zero_mem':=by
    change Memℓp (fun j=>(a j:ℂ)*(0:ℓ₂) j) 2
    simpa only [lp.coeFn_zero,Pi.zero_apply,mul_zero] using (zero_mem_ℓp' (p:=2) (E:=fun _:ℕ=>ℂ))
  add_mem':=by
    intro x y hx hy
    change Memℓp (fun j=>(a j:ℂ)*x j) 2 at hx
    change Memℓp (fun j=>(a j:ℂ)*y j) 2 at hy
    change Memℓp (fun j=>(a j:ℂ)*(x j+y j)) 2
    convert hx.add hy using 1
    funext j
    exact mul_add _ _ _
  smul_mem':=by
    intro c x hx
    change Memℓp (fun j=>(a j:ℂ)*x j) 2 at hx
    change Memℓp (fun j=>(a j:ℂ)*(c*x j)) 2
    convert hx.const_smul c using 1
    funext j
    dsimp
    ring

def maximalDiagonal (a:ℕ→ℝ) : ℓ₂ →ₗ.[ℂ] ℓ₂ where
  domain:=maximalDiagonalDomain a
  toFun:={toFun:=fun x=>⟨fun j=>(a j:ℂ)*(x:ℓ₂) j,x.property⟩
          map_add':=by intro x y; apply lp.ext; funext j; change (a j:ℂ)*((x:ℓ₂) j+(y:ℓ₂) j)=_; rw [mul_add]; rfl
          map_smul':=by intro c x; apply lp.ext; funext j; change (a j:ℂ)*(c*(x:ℓ₂) j)=c*((a j:ℂ)*(x:ℓ₂) j); ring}

theorem maximalDiagonal_apply (a:ℕ→ℝ) (x:(maximalDiagonal a).domain) (j:ℕ) :
    maximalDiagonal a x j=(a j:ℂ)*(x:ℓ₂) j := rfl

/-- Actual finite nonzero support in the full Hilbert space. -/
def finiteSequenceDomain : Submodule ℂ ℓ₂ where
  carrier:={x | (Function.support (x:ℕ→ℂ)).Finite}
  zero_mem':=by
    change (Function.support (fun _ : ℕ=> (0:ℂ))).Finite
    simp
  add_mem':=by
    intro x y hx hy
    apply (hx.union hy).subset
    intro j hj
    simp only [Function.mem_support,Set.mem_union] at hj ⊢
    by_contra! h
    apply hj
    change x j+y j=0
    rw [h.1,h.2,add_zero]
  smul_mem':=by
    intro c x hx
    apply hx.subset
    intro j hj
    simp only [Function.mem_support] at hj ⊢
    intro h
    apply hj
    change c*x j=0
    rw [h,mul_zero]

def naturalDiagonalCoeff (j:ℕ):ℝ:=(j:ℝ)+1
def naturalMaximalDiagonal : ℓ₂ →ₗ.[ℂ] ℓ₂ := maximalDiagonal naturalDiagonalCoeff

theorem finiteSequence_le_maximal : finiteSequenceDomain≤naturalMaximalDiagonal.domain := by
  intro x hx
  change (Function.support (x:ℕ→ℂ)).Finite at hx
  change Memℓp (fun j=>(naturalDiagonalCoeff j:ℂ)*x j) 2
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s:=hx.toFinset)
  intro j hj
  have h:x j=0 := by
    by_contra h
    exact hj (hx.mem_toFinset.mpr h)
  simp [h]

def naturalDiagonalFinite : ℓ₂ →ₗ.[ℂ] ℓ₂ :=
  ⟨finiteSequenceDomain,naturalMaximalDiagonal.toFun.comp (Submodule.inclusion finiteSequence_le_maximal)⟩

theorem finiteSequence_single (j:ℕ) (c:ℂ) : lp.single 2 j c∈finiteSequenceDomain := by
  change (Function.support ((lp.single 2 j c:ℓ₂):ℕ→ℂ)).Finite
  apply (Set.finite_singleton j).subset
  intro k hk
  change (lp.single 2 j c:ℓ₂) k≠0 at hk
  by_contra h
  exact hk (lp.single_apply_ne _ _ _ h)

def naturalDiagonalPrefix (x:ℓ₂) (N:ℕ) : ℓ₂ :=
  ∑ j∈Finset.range N, lp.single 2 j (x j)

theorem naturalDiagonalPrefix_mem (x:ℓ₂) (N:ℕ) : naturalDiagonalPrefix x N∈finiteSequenceDomain :=
  Submodule.sum_mem _ fun j _=>finiteSequence_single j (x j)

theorem naturalDiagonalPrefix_apply (x:ℓ₂) (N j:ℕ) :
    naturalDiagonalPrefix x N j=if j<N then x j else 0 := by
  simp only [naturalDiagonalPrefix,lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single,Finset.mem_range]

theorem naturalDiagonalPrefix_tendsto (x:ℓ₂) : Tendsto (naturalDiagonalPrefix x) atTop (𝓝 x) :=
  (lp.hasSum_single (p:=2) (by norm_num) x).tendsto_sum_nat

theorem naturalDiagonal_graph_characterization (p:ℓ₂×ℓ₂) :
    p∈naturalMaximalDiagonal.graph ↔ ∀ j,p.2 j=(naturalDiagonalCoeff j:ℂ)*p.1 j := by
  constructor
  · intro h
    obtain ⟨x,hx,hy⟩:=naturalMaximalDiagonal.mem_graph_iff.mp h
    intro j
    rw [←hx,←hy]
    exact maximalDiagonal_apply naturalDiagonalCoeff x j
  · intro h
    have hmem:p.1∈naturalMaximalDiagonal.domain := by
      change Memℓp (fun j=>(naturalDiagonalCoeff j:ℂ)*p.1 j) 2
      convert lp.memℓp p.2 using 1
      funext j
      exact (h j).symm
    refine naturalMaximalDiagonal.mem_graph_iff.mpr ⟨⟨p.1,hmem⟩,rfl,?_⟩
    apply lp.ext
    funext j
    exact (h j).symm

theorem naturalDiagonal_closed : naturalMaximalDiagonal.IsClosed := by
  change IsClosed (naturalMaximalDiagonal.graph:Set (ℓ₂×ℓ₂))
  have he : (naturalMaximalDiagonal.graph:Set (ℓ₂×ℓ₂))=⋂ j:ℕ,{p:ℓ₂×ℓ₂|p.2 j=(naturalDiagonalCoeff j:ℂ)*p.1 j} := by
    ext p
    simp only [Set.mem_iInter,Set.mem_setOf_eq,SetLike.mem_coe,naturalDiagonal_graph_characterization]
  rw [he]
  apply isClosed_iInter
  intro j
  have hc : Continuous (fun x:ℓ₂=>x j) := by
    exact (continuous_apply j).comp (lp.uniformContinuous_coe (p:=2)).continuous
  exact isClosed_eq (hc.comp continuous_snd) (continuous_const.mul (hc.comp continuous_fst))

theorem naturalDiagonalFinite_graph_subset : (naturalDiagonalFinite.graph:Set (ℓ₂×ℓ₂))⊆naturalMaximalDiagonal.graph := by
  intro p hp
  obtain ⟨x,hx,hy⟩:=naturalDiagonalFinite.mem_graph_iff.mp hp
  refine naturalMaximalDiagonal.mem_graph_iff.mpr ⟨Submodule.inclusion finiteSequence_le_maximal x,hx,hy⟩

theorem naturalDiagonal_prefix_image (x:naturalMaximalDiagonal.domain) (N:ℕ) :
    naturalDiagonalFinite ⟨naturalDiagonalPrefix (x:ℓ₂) N,naturalDiagonalPrefix_mem _ _⟩=
      naturalDiagonalPrefix (naturalMaximalDiagonal x) N := by
  apply lp.ext
  funext j
  change (naturalDiagonalCoeff j:ℂ)*naturalDiagonalPrefix (x:ℓ₂) N j=naturalDiagonalPrefix (naturalMaximalDiagonal x) N j
  have h:=maximalDiagonal_apply naturalDiagonalCoeff x j
  change naturalMaximalDiagonal x j=_ at h
  rw [naturalDiagonalPrefix_apply,naturalDiagonalPrefix_apply,h]
  split <;> simp_all

/-- The actual graph closure equals the maximal domain graph, not merely a relation. -/
theorem naturalDiagonalFinite_graph_closure :
    closure (naturalDiagonalFinite.graph:Set (ℓ₂×ℓ₂))=naturalMaximalDiagonal.graph := by
  apply le_antisymm
  · exact closure_minimal naturalDiagonalFinite_graph_subset naturalDiagonal_closed
  · intro p hp
    obtain ⟨x,hx,hy⟩:=naturalMaximalDiagonal.mem_graph_iff.mp hp
    have hlim : Tendsto (fun N=>(naturalDiagonalPrefix (x:ℓ₂) N,naturalDiagonalPrefix (naturalMaximalDiagonal x) N)) atTop (𝓝 ((x:ℓ₂),naturalMaximalDiagonal x)) :=
      (naturalDiagonalPrefix_tendsto _).prodMk_nhds (naturalDiagonalPrefix_tendsto _)
    have hmem (N:ℕ) : (naturalDiagonalPrefix (x:ℓ₂) N,naturalDiagonalPrefix (naturalMaximalDiagonal x) N)∈naturalDiagonalFinite.graph :=
      naturalDiagonalFinite.mem_graph_iff.mpr ⟨⟨naturalDiagonalPrefix (x:ℓ₂) N,naturalDiagonalPrefix_mem _ _⟩,rfl,naturalDiagonal_prefix_image x N⟩
    have hp' : ((x:ℓ₂),naturalMaximalDiagonal x)=p := Prod.ext hx hy
    rw [←hp']
    exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun N=>subset_closure (hmem N))

/-- The explicit textbook vector n⁻² (zero-based successor indexing) lies in the maximal domain. -/
def naturalDiagonalCounterexample : ℓ₂ := by
  refine ⟨fun j=>((1/((j:ℝ)+1)^2:ℝ):ℂ),memℓp_gen ?_⟩
  have h : Summable (fun j:ℕ=>1/((j:ℝ)+1)^4) := by
    have h0 : Summable (fun n:ℕ=>1/(n:ℝ)^4):=Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  convert h using 1
  funext j
  rw [ENNReal.toReal_ofNat,Real.rpow_two,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_pow,one_pow]
  ring

theorem naturalDiagonalCounterexample_mem : naturalDiagonalCounterexample∈naturalMaximalDiagonal.domain := by
  change Memℓp (fun j=>(naturalDiagonalCoeff j:ℂ)*naturalDiagonalCounterexample j) 2
  apply memℓp_gen
  have h : Summable (fun j:ℕ=>1/((j:ℝ)+1)^2) := by
    have h0:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  convert h using 1
  funext j
  change ‖(((j:ℝ)+1:ℝ):ℂ) * (((1/((j:ℝ)+1)^2:ℝ):ℂ))‖ ^ (2:ℝ)=_
  rw [Real.rpow_two,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  field_simp [show ((j:ℝ)+1)≠0 by positivity]

theorem naturalDiagonalCounterexample_not_finite : naturalDiagonalCounterexample∉finiteSequenceDomain := by
  intro h
  change (Function.support (naturalDiagonalCounterexample:ℕ→ℂ)).Finite at h
  have he : Function.support (naturalDiagonalCounterexample:ℕ→ℂ)=univ := by
    ext j
    simp only [Function.mem_support,Set.mem_univ,iff_true]
    change (((1/((j:ℝ)+1)^2:ℝ):ℂ))≠0
    exact_mod_cast (show 1/((j:ℝ)+1)^2≠0 by positivity)
  rw [he] at h
  exact Set.infinite_univ h

theorem naturalDiagonalFinite_not_closed : ¬naturalDiagonalFinite.IsClosed := by
  intro h
  let x:naturalMaximalDiagonal.domain:=⟨naturalDiagonalCounterexample,naturalDiagonalCounterexample_mem⟩
  have hp : ((x:ℓ₂),naturalMaximalDiagonal x)∈(naturalMaximalDiagonal.graph:Set (ℓ₂×ℓ₂)):=naturalMaximalDiagonal.mem_graph x
  have hc : IsClosed (naturalDiagonalFinite.graph:Set (ℓ₂×ℓ₂)):=h
  rw [←naturalDiagonalFinite_graph_closure,hc.closure_eq] at hp
  obtain ⟨y,hy,_⟩:=naturalDiagonalFinite.mem_graph_iff.mp hp
  apply naturalDiagonalCounterexample_not_finite
  change (y:ℓ₂)=naturalDiagonalCounterexample at hy
  rw [←hy]
  exact y.property

theorem naturalDiagonal_domain_proper : naturalMaximalDiagonal.domain≠⊤ := by
  let x:ℓ₂:=⟨fun j=>((1/((j:ℝ)+1):ℝ):ℂ),memℓp_gen (by
    have h0:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h:Summable (fun j:ℕ=>1/((j:ℝ)+1)^2):=by simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
    convert h using 1
    funext j
    rw [ENNReal.toReal_ofNat,Real.rpow_two,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_pow,one_pow])⟩
  intro he
  have hx:x∈naturalMaximalDiagonal.domain:=by rw [he]; exact Submodule.mem_top
  change Memℓp (fun j=>(naturalDiagonalCoeff j:ℂ)*x j) 2 at hx
  have hh:=hx.summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  have e (j:ℕ) : (naturalDiagonalCoeff j:ℂ)*x j=1:=by
    change (((j:ℝ)+1:ℝ):ℂ)*((1/((j:ℝ)+1):ℝ):ℂ)=1
    push_cast
    field_simp
  simp only [e,norm_one,Real.one_rpow] at hh
  have hlim : Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 0):=hh.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

theorem finiteSequence_not_complete : ¬CompleteSpace finiteSequenceDomain := by
  intro hc
  have hi:IsComplete (finiteSequenceDomain:Set ℓ₂):=completeSpace_coe_iff_isComplete.mp hc
  have hcl:=hi.isClosed
  apply naturalDiagonalCounterexample_not_finite
  exact hcl.mem_of_tendsto (naturalDiagonalPrefix_tendsto naturalDiagonalCounterexample)
    (Eventually.of_forall (naturalDiagonalPrefix_mem naturalDiagonalCounterexample))

theorem naturalDiagonalFinite_source_exercise_17_2 :
    ¬naturalDiagonalFinite.IsClosed ∧ closure (naturalDiagonalFinite.graph:Set (ℓ₂×ℓ₂))=naturalMaximalDiagonal.graph ∧
    naturalMaximalDiagonal.IsClosed ∧ naturalMaximalDiagonal.domain≠⊤ ∧ ¬CompleteSpace finiteSequenceDomain ∧ naturalDiagonalCounterexample∈naturalMaximalDiagonal.domain ∧
      naturalDiagonalCounterexample∉finiteSequenceDomain :=
  ⟨naturalDiagonalFinite_not_closed,naturalDiagonalFinite_graph_closure,naturalDiagonal_closed,naturalDiagonal_domain_proper,finiteSequence_not_complete,
    naturalDiagonalCounterexample_mem,naturalDiagonalCounterexample_not_finite⟩
end MathLibrary.FunctionalAnalysis
