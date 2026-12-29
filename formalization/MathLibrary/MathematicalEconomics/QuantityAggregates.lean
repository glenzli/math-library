import MathLibrary.MathematicalEconomics.CompetitiveProduction

open Set Filter Topology BigOperators
namespace MathLibrary.MathematicalEconomics

def quantity_sum {n : ℕ} (x : Goods n) : ℝ := ∑ i,x i

theorem quantity_sum_add {n : ℕ} (x y : Goods n) :
    quantity_sum (x+y)=quantity_sum x+quantity_sum y := Finset.sum_add_distrib

theorem quantity_sum_scale {n : ℕ} (x : Goods n) (t : ℝ) :
    quantity_sum (t • x)=t*quantity_sum x := by
  unfold quantity_sum
  rw [Finset.mul_sum]
  rfl

theorem quantity_sum_mono {n : ℕ} (x y : Goods n) (h : x≤y) :
    quantity_sum x≤quantity_sum y := Finset.sum_le_sum (fun i _=>h i)

theorem quantity_sum_positive {n : ℕ} (cap : Goods n) (hc : positive_prices cap) :
    0<quantity_sum cap := (hc 0).trans_le (Finset.single_le_sum (fun i _=>(hc i).le) (Finset.mem_univ 0))

theorem quantity_sum_continuous {n : ℕ} : Continuous (quantity_sum : Goods n→ℝ) :=
  continuous_finset_sum _ fun i _=>continuous_apply i

def capacity_fiber {n : ℕ} (cap : Goods n) (Q : ℝ) : Set (Goods n) :=
  Icc 0 cap ∩ {x|quantity_sum x=Q}

theorem capacity_fiber_nonempty {n : ℕ} (cap : Goods n) (hc : positive_prices cap)
    (Q : ℝ) (hQ : Q∈Icc 0 (quantity_sum cap)) : (capacity_fiber cap Q).Nonempty := by
  have hcap := quantity_sum_positive cap hc
  let t := Q/quantity_sum cap
  have ht : 0≤t := div_nonneg hQ.1 hcap.le
  have ht1 : t≤1 := (div_le_iff₀ hcap).mpr (by simpa using hQ.2)
  let x := t • cap
  refine ⟨x,⟨fun i=>mul_nonneg ht (hc i).le,?_⟩,?_⟩
  · intro i
    change t*cap i≤cap i
    simpa using mul_le_mul_of_nonneg_right ht1 (hc i).le
  · change quantity_sum x=Q
    rw [show x=t • cap from rfl,quantity_sum_scale]
    dsimp [t]
    field_simp [hcap.ne']

theorem capacity_fiber_compact {n : ℕ} (cap : Goods n) (Q : ℝ) :
    IsCompact (capacity_fiber cap Q) := isCompact_Icc.inter_right
    (isClosed_singleton.preimage quantity_sum_continuous)

def allocation_objective {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (x : Goods n) : ℝ :=
  ∑ i,v i (x i)

noncomputable def aggregate_benefit {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n) (Q : ℝ) : ℝ :=
  sSup (allocation_objective v '' capacity_fiber cap Q)

noncomputable def aggregate_cost {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n) (Q : ℝ) : ℝ :=
  sInf (allocation_objective v '' capacity_fiber cap Q)

theorem allocation_objective_continuous {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n)
    (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i))) :
    ContinuousOn (allocation_objective v) (Icc 0 cap) := by
  apply continuousOn_finset_sum
  intro i _
  exact (hv i).comp (continuous_apply i).continuousOn (fun x hx=>⟨hx.1 i,hx.2 i⟩)

theorem aggregate_benefit_attained {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n) (Q : ℝ)
    (hc : positive_prices cap) (hQ : Q∈Icc 0 (quantity_sum cap))
    (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i))) :
    ∃ x∈capacity_fiber cap Q,allocation_objective v x=aggregate_benefit v cap Q ∧
      IsGreatest (allocation_objective v '' capacity_fiber cap Q) (aggregate_benefit v cap Q) := by
  obtain ⟨x,hx,hmax⟩ := (capacity_fiber_compact cap Q).exists_isMaxOn (capacity_fiber_nonempty cap hc Q hQ)
    ((allocation_objective_continuous v cap hv).mono fun _ h=>h.1)
  have H : IsGreatest (allocation_objective v '' capacity_fiber cap Q) (allocation_objective v x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
  have he : aggregate_benefit v cap Q=allocation_objective v x := H.csSup_eq
  exact ⟨x,hx,he.symm,he.symm ▸ H⟩

theorem aggregate_cost_attained {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n) (Q : ℝ)
    (hc : positive_prices cap) (hQ : Q∈Icc 0 (quantity_sum cap))
    (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i))) :
    ∃ x∈capacity_fiber cap Q,allocation_objective v x=aggregate_cost v cap Q ∧
      IsLeast (allocation_objective v '' capacity_fiber cap Q) (aggregate_cost v cap Q) := by
  obtain ⟨x,hx,hmin⟩ := (capacity_fiber_compact cap Q).exists_isMinOn (capacity_fiber_nonempty cap hc Q hQ)
    ((allocation_objective_continuous v cap hv).mono fun _ h=>h.1)
  have H : IsLeast (allocation_objective v '' capacity_fiber cap Q) (allocation_objective v x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hmin hy⟩
  have he : aggregate_cost v cap Q=allocation_objective v x := H.csInf_eq
  exact ⟨x,hx,he.symm,he.symm ▸ H⟩

theorem capacity_fiber_increase {n : ℕ} (cap x : Goods n) (Q R : ℝ)
    (hx : x∈capacity_fiber cap Q) (hQR : Q≤R) (hR : R≤quantity_sum cap) :
    ∃ y∈capacity_fiber cap R,x≤y := by
  have hQcap : Q≤quantity_sum cap := hQR.trans hR
  rcases eq_or_lt_of_le hQcap with h|h
  · have he : Q=R := le_antisymm hQR (h ▸ hR)
    exact ⟨x,he ▸ hx,le_rfl⟩
  · let t := (R-Q)/(quantity_sum cap-Q)
    have hD : 0<quantity_sum cap-Q := sub_pos.mpr h
    have ht : 0≤t := div_nonneg (sub_nonneg.mpr hQR) hD.le
    have ht1 : t≤1 := (div_le_iff₀ hD).mpr (by linarith)
    let y := (1-t) • x+t • cap
    have hbox : y∈Icc (0:Goods n) cap := (convex_Icc 0 cap) hx.1 ⟨hx.1.1.trans hx.1.2,le_rfl⟩
      (by linarith) ht (by ring)
    have hqty : quantity_sum y=R := by
      unfold y
      rw [quantity_sum_add,quantity_sum_scale,quantity_sum_scale,hx.2]
      unfold t
      field_simp [hD.ne']
      ring
    refine ⟨y,⟨hbox,hqty⟩,?_⟩
    intro i
    change x i≤(1-t)*x i+t*cap i
    nlinarith [mul_nonneg ht (sub_nonneg.mpr (hx.1.2 i))]

theorem capacity_fiber_decrease {n : ℕ} (cap x : Goods n) (Q R : ℝ)
    (hx : x∈capacity_fiber cap R) (hQR : Q≤R) (hQ : 0≤Q) :
    ∃ y∈capacity_fiber cap Q,y≤x := by
  rcases eq_or_lt_of_le (hQ.trans hQR) with h|h
  · have he : Q=R := le_antisymm hQR (h.symm ▸ hQ)
    exact ⟨x,he.symm ▸ hx,le_rfl⟩
  · let t := Q/R
    have ht : 0≤t := div_nonneg hQ h.le
    have ht1 : t≤1 := (div_le_iff₀ h).mpr (by simpa using hQR)
    let y := t • x
    have hyx : y≤x := fun j=>by change t*x j≤x j; simpa using mul_le_mul_of_nonneg_right ht1 (hx.1.1 j)
    have hbox : y∈Icc (0:Goods n) cap := ⟨fun i=>mul_nonneg ht (hx.1.1 i),hyx.trans hx.1.2⟩
    have hqty : quantity_sum y=Q := by
      rw [show y=t • x from rfl,quantity_sum_scale,hx.2]
      dsimp [t]
      field_simp [h.ne']
    exact ⟨y,⟨hbox,hqty⟩,hyx⟩


theorem allocation_objective_mono {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap x y : Goods n)
    (hv : ∀ i,MonotoneOn (v i) (Icc 0 (cap i))) (hx : x∈Icc 0 cap)
    (hy : y∈Icc 0 cap) (hxy : x≤y) :
    allocation_objective v x≤allocation_objective v y :=
  Finset.sum_le_sum (fun i _=>hv i ⟨hx.1 i,hx.2 i⟩ ⟨hy.1 i,hy.2 i⟩ (hxy i))

theorem allocation_objective_ordered_gap {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap x y : Goods n)
    (L : ℝ) (hv : ∀ i,MonotoneOn (v i) (Icc 0 (cap i)))
    (hLip : ∀ i a b, a∈Icc 0 (cap i) → b∈Icc 0 (cap i) → |v i a-v i b|≤L*|a-b|)
    (hx : x∈Icc 0 cap) (hy : y∈Icc 0 cap) (hxy : x≤y) :
    allocation_objective v y-allocation_objective v x≤L*(quantity_sum y-quantity_sum x) := by
  unfold allocation_objective quantity_sum
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hm := hv i ⟨hx.1 i,hx.2 i⟩ ⟨hy.1 i,hy.2 i⟩ (hxy i)
  have H := hLip i (y i) (x i) ⟨hy.1 i,hy.2 i⟩ ⟨hx.1 i,hx.2 i⟩
  rwa [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr (hxy i))] at H

theorem aggregate_benefit_concave {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n)
    (hc : positive_prices cap) (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i)))
    (hconc : ∀ i,ConcaveOn ℝ (Icc 0 (cap i)) (v i)) :
    ConcaveOn ℝ (Icc 0 (quantity_sum cap)) (aggregate_benefit v cap) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro Q hQ R hR a b ha hb hab
  obtain ⟨x,hx,hX,_⟩ := aggregate_benefit_attained v cap Q hc hQ hv
  obtain ⟨y,hy,hY,_⟩ := aggregate_benefit_attained v cap R hc hR hv
  let z := a • x+b • y
  have hz : z∈capacity_fiber cap (a*Q+b*R) := by
    refine ⟨(convex_Icc 0 cap) hx.1 hy.1 ha hb hab,?_⟩
    change quantity_sum z=a*Q+b*R
    rw [show z=a • x+b • y from rfl,quantity_sum_add,quantity_sum_scale,quantity_sum_scale,hx.2,hy.2]
  have hmid : a*Q+b*R∈Icc 0 (quantity_sum cap) := (convex_Icc _ _) hQ hR ha hb hab
  obtain ⟨_,_,_,H⟩ := aggregate_benefit_attained v cap (a*Q+b*R) hc hmid hv
  change a*aggregate_benefit v cap Q+b*aggregate_benefit v cap R≤aggregate_benefit v cap (a*Q+b*R)
  rw [←hX,←hY]
  calc
    _ ≤ allocation_objective v z := by
      unfold allocation_objective
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact (hconc i).2 ⟨hx.1.1 i,hx.1.2 i⟩ ⟨hy.1.1 i,hy.1.2 i⟩ ha hb hab
    _ ≤ _ := H.2 ⟨z,hz,rfl⟩

theorem aggregate_cost_convex {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n)
    (hc : positive_prices cap) (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i)))
    (hconv : ∀ i,ConvexOn ℝ (Icc 0 (cap i)) (v i)) :
    ConvexOn ℝ (Icc 0 (quantity_sum cap)) (aggregate_cost v cap) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro Q hQ R hR a b ha hb hab
  obtain ⟨x,hx,hX,_⟩ := aggregate_cost_attained v cap Q hc hQ hv
  obtain ⟨y,hy,hY,_⟩ := aggregate_cost_attained v cap R hc hR hv
  let z := a • x+b • y
  have hz : z∈capacity_fiber cap (a*Q+b*R) := by
    refine ⟨(convex_Icc 0 cap) hx.1 hy.1 ha hb hab,?_⟩
    change quantity_sum z=a*Q+b*R
    rw [show z=a • x+b • y from rfl,quantity_sum_add,quantity_sum_scale,quantity_sum_scale,hx.2,hy.2]
  have hmid : a*Q+b*R∈Icc 0 (quantity_sum cap) := (convex_Icc _ _) hQ hR ha hb hab
  obtain ⟨_,_,_,H⟩ := aggregate_cost_attained v cap (a*Q+b*R) hc hmid hv
  change aggregate_cost v cap (a*Q+b*R)≤a*aggregate_cost v cap Q+b*aggregate_cost v cap R
  rw [←hX,←hY]
  calc
    _ ≤ allocation_objective v z := H.2 ⟨z,hz,rfl⟩
    _ ≤ _ := by
      unfold allocation_objective
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact (hconv i).2 ⟨hx.1.1 i,hx.1.2 i⟩ ⟨hy.1.1 i,hy.1.2 i⟩ ha hb hab

theorem aggregate_benefit_gap {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n)
    (L Q R : ℝ) (hc : positive_prices cap) (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i)))
    (hm : ∀ i,MonotoneOn (v i) (Icc 0 (cap i)))
    (hLip : ∀ i a b, a∈Icc 0 (cap i) → b∈Icc 0 (cap i) → |v i a-v i b|≤L*|a-b|)
    (hQ : Q∈Icc 0 (quantity_sum cap)) (hR : R∈Icc 0 (quantity_sum cap)) (hQR : Q≤R) :
    0≤aggregate_benefit v cap R-aggregate_benefit v cap Q ∧
    aggregate_benefit v cap R-aggregate_benefit v cap Q≤L*(R-Q) := by
  obtain ⟨x,hx,hX,HQ⟩ := aggregate_benefit_attained v cap Q hc hQ hv
  obtain ⟨y,hy,hY,HR⟩ := aggregate_benefit_attained v cap R hc hR hv
  obtain ⟨z,hz,hxz⟩ := capacity_fiber_increase cap x Q R hx hQR hR.2
  obtain ⟨w,hw,hwy⟩ := capacity_fiber_decrease cap y Q R hy hQR hQ.1
  have hmono : aggregate_benefit v cap Q≤aggregate_benefit v cap R := by
    rw [←hX]
    exact (allocation_objective_mono v cap x z hm hx.1 hz.1 hxz).trans (HR.2 ⟨z,hz,rfl⟩)
  have hgap := allocation_objective_ordered_gap v cap w y L hm hLip hw.1 hy.1 hwy
  have hwle := HQ.2 ⟨w,hw,rfl⟩
  rw [hY,hy.2,hw.2] at hgap
  exact ⟨sub_nonneg.mpr hmono,by linarith⟩

theorem aggregate_cost_gap {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n)
    (L Q R : ℝ) (hc : positive_prices cap) (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i)))
    (hm : ∀ i,MonotoneOn (v i) (Icc 0 (cap i)))
    (hLip : ∀ i a b, a∈Icc 0 (cap i) → b∈Icc 0 (cap i) → |v i a-v i b|≤L*|a-b|)
    (hQ : Q∈Icc 0 (quantity_sum cap)) (hR : R∈Icc 0 (quantity_sum cap)) (hQR : Q≤R) :
    0≤aggregate_cost v cap R-aggregate_cost v cap Q ∧ aggregate_cost v cap R-aggregate_cost v cap Q≤L*(R-Q) := by
  obtain ⟨x,hx,hX,HQ⟩ := aggregate_cost_attained v cap Q hc hQ hv
  obtain ⟨y,hy,hY,HR⟩ := aggregate_cost_attained v cap R hc hR hv
  obtain ⟨z,hz,hxz⟩ := capacity_fiber_increase cap x Q R hx hQR hR.2
  obtain ⟨w,hw,hwy⟩ := capacity_fiber_decrease cap y Q R hy hQR hQ.1
  have hmono : aggregate_cost v cap Q≤aggregate_cost v cap R := by
    rw [←hY]
    exact (HQ.2 ⟨w,hw,rfl⟩).trans (allocation_objective_mono v cap w y hm hw.1 hy.1 hwy)
  have hgap := allocation_objective_ordered_gap v cap x z L hm hLip hx.1 hz.1 hxz
  have hzge := HR.2 ⟨z,hz,rfl⟩
  rw [hX,hz.2,hx.2] at hgap
  exact ⟨sub_nonneg.mpr hmono,by linarith⟩


theorem finite_max_lipschitz_bound {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n)
    (K : Fin (n+1)→NNReal) (hK : ∀ i,LipschitzOnWith (K i) (v i) (Icc 0 (cap i))) :
    ∀ i a b, a∈Icc 0 (cap i) → b∈Icc 0 (cap i) →
    |v i a-v i b|≤(↑(Finset.univ.sup K):ℝ)*|a-b| := by
  intro i a b ha hb
  have H := (hK i).dist_le_mul a ha b hb
  rw [Real.dist_eq,Real.dist_eq] at H
  exact H.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) (abs_nonneg _))

theorem aggregate_benefit_shape {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n)
    (K : Fin (n+1)→NNReal) (hc : positive_prices cap)
    (hK : ∀ i,LipschitzOnWith (K i) (v i) (Icc 0 (cap i)))
    (hm : ∀ i,MonotoneOn (v i) (Icc 0 (cap i)))
    (hC : ∀ i,ConcaveOn ℝ (Icc 0 (cap i)) (v i)) :
    ConcaveOn ℝ (Icc 0 (quantity_sum cap)) (aggregate_benefit v cap) ∧
    MonotoneOn (aggregate_benefit v cap) (Icc 0 (quantity_sum cap)) ∧
    LipschitzOnWith (Finset.univ.sup K) (aggregate_benefit v cap) (Icc 0 (quantity_sum cap)) := by
  have hv (i:Fin (n+1)) := (hK i).continuousOn
  have hg Q R hQ hR hQR := aggregate_benefit_gap v cap ((Finset.univ.sup K : NNReal) : ℝ) Q R hc hv hm
    (finite_max_lipschitz_bound v cap K hK) hQ hR hQR
  have hmono : MonotoneOn (aggregate_benefit v cap) (Icc 0 (quantity_sum cap)) :=
    fun Q hQ R hR hQR=>sub_nonneg.mp (hg Q R hQ hR hQR).1
  refine ⟨aggregate_benefit_concave v cap hc hv hC,hmono,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro Q hQ R hR
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total Q R with h|h
  · rw [abs_sub_comm (aggregate_benefit v cap Q),abs_sub_comm Q,
      abs_of_nonneg (sub_nonneg.mpr (hmono hQ hR h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hg Q R hQ hR h).2
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hR hQ h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hg R Q hR hQ h).2

theorem aggregate_cost_shape {n : ℕ} (v : Fin (n+1)→ℝ→ℝ) (cap : Goods n)
    (K : Fin (n+1)→NNReal) (hc : positive_prices cap)
    (hK : ∀ i,LipschitzOnWith (K i) (v i) (Icc 0 (cap i)))
    (hm : ∀ i,MonotoneOn (v i) (Icc 0 (cap i)))
    (hC : ∀ i,ConvexOn ℝ (Icc 0 (cap i)) (v i)) :
    ConvexOn ℝ (Icc 0 (quantity_sum cap)) (aggregate_cost v cap) ∧
    MonotoneOn (aggregate_cost v cap) (Icc 0 (quantity_sum cap)) ∧
    LipschitzOnWith (Finset.univ.sup K) (aggregate_cost v cap) (Icc 0 (quantity_sum cap)) := by
  have hv (i:Fin (n+1)) := (hK i).continuousOn
  have hg Q R hQ hR hQR := aggregate_cost_gap v cap ((Finset.univ.sup K : NNReal) : ℝ) Q R hc hv hm
    (finite_max_lipschitz_bound v cap K hK) hQ hR hQR
  have hmono : MonotoneOn (aggregate_cost v cap) (Icc 0 (quantity_sum cap)) :=
    fun Q hQ R hR hQR=>sub_nonneg.mp (hg Q R hQ hR hQR).1
  refine ⟨aggregate_cost_convex v cap hc hv hC,hmono,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro Q hQ R hR
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total Q R with h|h
  · rw [abs_sub_comm (aggregate_cost v cap Q),abs_sub_comm Q,
      abs_of_nonneg (sub_nonneg.mpr (hmono hQ hR h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hg Q R hQ hR h).2
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hR hQ h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hg R Q hR hQ h).2

/-- Math Workspace anchor: h-91f61f1ff8f8274e — true aggregate benefit and cost shape. -/
theorem aggregate_quantity_shape {n f : ℕ}
    (v : Fin (n+1)→ℝ→ℝ) (c : Fin (f+1)→ℝ→ℝ) (cap : Goods n) (prodCap : Goods f)
    (Kv : Fin (n+1)→NNReal) (Kc : Fin (f+1)→NNReal)
    (hcap : positive_prices cap) (hpcap : positive_prices prodCap)
    (hLv : ∀ i,LipschitzOnWith (Kv i) (v i) (Icc 0 (cap i)))
    (hLc : ∀ i,LipschitzOnWith (Kc i) (c i) (Icc 0 (prodCap i)))
    (hmv : ∀ i,MonotoneOn (v i) (Icc 0 (cap i)))
    (hmc : ∀ i,MonotoneOn (c i) (Icc 0 (prodCap i)))
    (hCv : ∀ i,ConcaveOn ℝ (Icc 0 (cap i)) (v i))
    (hCc : ∀ i,ConvexOn ℝ (Icc 0 (prodCap i)) (c i))
    (_hc0 : ∀ i,c i 0=0) :
    ConcaveOn ℝ (Icc 0 (quantity_sum cap)) (aggregate_benefit v cap) ∧
    MonotoneOn (aggregate_benefit v cap) (Icc 0 (quantity_sum cap)) ∧
    LipschitzOnWith (Finset.univ.sup Kv) (aggregate_benefit v cap) (Icc 0 (quantity_sum cap)) ∧
    ConvexOn ℝ (Icc 0 (quantity_sum prodCap)) (aggregate_cost c prodCap) ∧
    MonotoneOn (aggregate_cost c prodCap) (Icc 0 (quantity_sum prodCap)) ∧
    LipschitzOnWith (Finset.univ.sup Kc) (aggregate_cost c prodCap) (Icc 0 (quantity_sum prodCap)) := by
  obtain ⟨h1,h2,h3⟩ := aggregate_benefit_shape v cap Kv hcap hLv hmv hCv
  exact ⟨h1,h2,h3,aggregate_cost_shape c prodCap Kc hpcap hLc hmc hCc⟩


theorem actual_surplus_of_trade {n f : ℕ} (v : Fin (n+1)→ℝ→ℝ)
    (c : Fin (f+1)→ℝ→ℝ) (cap : Goods n) (prodCap : Goods f)
    (hcap : positive_prices cap) (hpcap : positive_prices prodCap)
    (hv : ∀ i,ContinuousOn (v i) (Icc 0 (cap i)))
    (hc : ∀ j,ContinuousOn (c j) (Icc 0 (prodCap j)))
    (hmono : ∀ j,MonotoneOn (c j) (Icc 0 (prodCap j)))
    (hB : ContinuousOn (aggregate_benefit v cap) (Icc 0 (quantity_sum cap)))
    (hC : ContinuousOn (aggregate_cost c prodCap) (Icc 0 (quantity_sum prodCap))) :
    ∃ Q∈Icc 0 (min (quantity_sum cap) (quantity_sum prodCap)),
      ∃ x∈capacity_fiber cap Q, ∃ y∈capacity_fiber prodCap Q,
      allocation_objective v x=aggregate_benefit v cap Q ∧
      allocation_objective c y=aggregate_cost c prodCap Q ∧
      IsMaxOn (fun q=>aggregate_benefit v cap q-aggregate_cost c prodCap q)
        (Icc 0 (min (quantity_sum cap) (quantity_sum prodCap))) Q ∧
      ∀ x'∈Icc 0 cap, ∀ y'∈Icc 0 prodCap, quantity_sum x'≤quantity_sum y' →
        allocation_objective v x'-allocation_objective c y'≤
          allocation_objective v x-allocation_objective c y := by
  have hX := quantity_sum_positive cap hcap
  have hY := quantity_sum_positive prodCap hpcap
  have hn : (Icc (0:ℝ) (min (quantity_sum cap) (quantity_sum prodCap))).Nonempty :=
    ⟨0,le_rfl,le_min hX.le hY.le⟩
  have hsB : Icc (0:ℝ) (min (quantity_sum cap) (quantity_sum prodCap)) ⊆ Icc 0 (quantity_sum cap) :=
    fun _ h=>⟨h.1,h.2.trans (min_le_left _ _)⟩
  have hsC : Icc (0:ℝ) (min (quantity_sum cap) (quantity_sum prodCap)) ⊆ Icc 0 (quantity_sum prodCap) :=
    fun _ h=>⟨h.1,h.2.trans (min_le_right _ _)⟩
  obtain ⟨Q,hQ,hmax⟩ := isCompact_Icc.exists_isMaxOn hn ((hB.mono hsB).sub (hC.mono hsC))
  obtain ⟨x,hx,heX,_⟩ := aggregate_benefit_attained v cap Q hcap (hsB hQ) hv
  obtain ⟨y,hy,heY,_⟩ := aggregate_cost_attained c prodCap Q hpcap (hsC hQ) hc
  refine ⟨Q,hQ,x,hx,y,hy,heX,heY,hmax,?_⟩
  intro x' hx' y' hy' hxy'
  let q := quantity_sum x'
  have hq0 : 0≤q := by simpa [q,quantity_sum] using (Finset.sum_nonneg (fun i _=>hx'.1 i))
  have hqX : q≤quantity_sum cap := quantity_sum_mono x' cap hx'.2
  have hqY : q≤quantity_sum prodCap := hxy'.trans (quantity_sum_mono y' prodCap hy'.2)
  have hxq : x'∈capacity_fiber cap q := ⟨hx',rfl⟩
  obtain ⟨y'',hy'',hyy⟩ := capacity_fiber_decrease prodCap y' q (quantity_sum y') ⟨hy',rfl⟩ hxy' hq0
  obtain ⟨_,_,_,hgreat⟩ := aggregate_benefit_attained v cap q hcap ⟨hq0,hqX⟩ hv
  obtain ⟨_,_,_,hleast⟩ := aggregate_cost_attained c prodCap q hpcap ⟨hq0,hqY⟩ hc
  have h1 := hgreat.2 ⟨x',hxq,rfl⟩
  have h2 := hleast.2 ⟨y'',hy'',rfl⟩
  have h3 := allocation_objective_mono c prodCap y'' y' hmono hy''.1 hy' hyy
  have h4 := hmax (show q∈Icc 0 (min (quantity_sum cap) (quantity_sum prodCap)) from ⟨hq0,le_min hqX hqY⟩)
  change aggregate_benefit v cap q-aggregate_cost c prodCap q≤
      aggregate_benefit v cap Q-aggregate_cost c prodCap Q at h4
  linarith

theorem aggregate_surplus_from_assumptions {n f : ℕ}
    (v : Fin (n+1)→ℝ→ℝ) (c : Fin (f+1)→ℝ→ℝ) (cap : Goods n) (prodCap : Goods f)
    (Kv : Fin (n+1)→NNReal) (Kc : Fin (f+1)→NNReal)
    (hcap : positive_prices cap) (hpcap : positive_prices prodCap)
    (hLv : ∀ i,LipschitzOnWith (Kv i) (v i) (Icc 0 (cap i)))
    (hLc : ∀ i,LipschitzOnWith (Kc i) (c i) (Icc 0 (prodCap i)))
    (hmv : ∀ i,MonotoneOn (v i) (Icc 0 (cap i)))
    (hmc : ∀ i,MonotoneOn (c i) (Icc 0 (prodCap i)))
    (hCv : ∀ i,ConcaveOn ℝ (Icc 0 (cap i)) (v i))
    (hCc : ∀ i,ConvexOn ℝ (Icc 0 (prodCap i)) (c i))
    (_hc0 : ∀ i,c i 0=0) :
    ∃ Q∈Icc 0 (min (quantity_sum cap) (quantity_sum prodCap)),
      ∃ x∈capacity_fiber cap Q, ∃ y∈capacity_fiber prodCap Q,
      allocation_objective v x=aggregate_benefit v cap Q ∧
      allocation_objective c y=aggregate_cost c prodCap Q ∧
      IsMaxOn (fun q=>aggregate_benefit v cap q-aggregate_cost c prodCap q)
        (Icc 0 (min (quantity_sum cap) (quantity_sum prodCap))) Q ∧
      ∀ x'∈Icc 0 cap, ∀ y'∈Icc 0 prodCap, quantity_sum x'≤quantity_sum y' →
        allocation_objective v x'-allocation_objective c y'≤
          allocation_objective v x-allocation_objective c y := by
  have hB := (aggregate_benefit_shape v cap Kv hcap hLv hmv hCv).2.2.continuousOn
  have hC := (aggregate_cost_shape c prodCap Kc hpcap hLc hmc hCc).2.2.continuousOn
  exact actual_surplus_of_trade v c cap prodCap hcap hpcap (fun i=>(hLv i).continuousOn)
    (fun i=>(hLc i).continuousOn) hmc hB hC

noncomputable def two_quadratic_costs : Fin 2→ℝ→ℝ := ![fun y=>y^2/2,fun y=>y^2]
def two_quadratic_caps : Goods 1 := ![1,3]

theorem two_quadratic_value (y : Goods 1) :
    allocation_objective two_quadratic_costs y=y 0^2/2+y 1^2 := by
  simp [allocation_objective,two_quadratic_costs,Fin.sum_univ_two]

theorem quantity_sum_pair (y : Goods 1) : quantity_sum y=y 0+y 1 := by
  simp [quantity_sum,Fin.sum_univ_two]

/-- Math Workspace anchor: h-6639c61573f7d389 — exact capacity-constrained two-firm optimum. -/
theorem aggregate_exercise_12_1 (Q : ℝ) (hQ : Q∈Icc 0 4) :
    let opt : Goods 1 := if Q≤3/2 then ![2*Q/3,Q/3] else ![1,Q-1]
    let cost := if Q≤3/2 then Q^2/3 else 1/2+(Q-1)^2
    opt∈capacity_fiber two_quadratic_caps Q ∧
    allocation_objective two_quadratic_costs opt=cost ∧
    aggregate_cost two_quadratic_costs two_quadratic_caps Q=cost ∧
    (∀ y∈capacity_fiber two_quadratic_caps Q,
      cost≤allocation_objective two_quadratic_costs y ∧
      (allocation_objective two_quadratic_costs y=cost ↔ y=opt)) ∧
    (opt 0=1 ↔ 3/2≤Q) := by
  dsimp only
  by_cases h : Q≤3/2
  · simp only [if_pos h]
    let opt : Goods 1 := ![2*Q/3,Q/3]
    have hopt : opt∈capacity_fiber two_quadratic_caps Q := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro i; fin_cases i <;> simp [opt] <;> linarith [hQ.1]
      · intro i; fin_cases i <;> simp [opt,two_quadratic_caps] <;> linarith
      · change quantity_sum opt=Q
        rw [quantity_sum_pair]; simp [opt]; ring
    have hv : allocation_objective two_quadratic_costs opt=Q^2/3 := by
      rw [two_quadratic_value]; simp [opt]; ring
    have bound (y:Goods 1) (hy:y∈capacity_fiber two_quadratic_caps Q) :
        Q^2/3≤allocation_objective two_quadratic_costs y ∧
        (allocation_objective two_quadratic_costs y=Q^2/3 ↔ y=opt) := by
      have hqty : quantity_sum y=Q := hy.2
      rw [quantity_sum_pair] at hqty
      rw [two_quadratic_value]
      have hy1 : y 1=Q-y 0 := by linarith
      rw [hy1]
      have hd : y 0^2/2+(Q-y 0)^2-Q^2/3=3/2*(y 0-2*Q/3)^2 := by ring
      constructor
      · nlinarith [sq_nonneg (y 0-2*Q/3)]
      · constructor
        · intro H
          have hsq : (y 0-2*Q/3)^2=0 := by nlinarith
          have he : y 0=2*Q/3 := by nlinarith [sq_eq_zero_iff.mp hsq]
          ext i; fin_cases i <;> simp [opt,he]; linarith
        · intro H
          have eq0 := congrFun H 0
          simp [opt] at eq0
          rw [eq0]; ring
    have least : IsLeast (allocation_objective two_quadratic_costs '' capacity_fiber two_quadratic_caps Q) (Q^2/3) :=
      ⟨⟨opt,hopt,hv⟩,by rintro _ ⟨y,hy,rfl⟩; exact (bound y hy).1⟩
    refine ⟨hopt,hv,least.csInf_eq,bound,?_⟩
    simp
    constructor <;> intro H <;> linarith
  · simp only [if_neg h]
    have hQ' : 3/2<Q := lt_of_not_ge h
    let opt : Goods 1 := ![1,Q-1]
    have hopt : opt∈capacity_fiber two_quadratic_caps Q := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro i; fin_cases i <;> simp [opt]; linarith
      · intro i; fin_cases i <;> simp [opt,two_quadratic_caps]; linarith [hQ.2]
      · change quantity_sum opt=Q
        rw [quantity_sum_pair]; simp [opt]
    have hv : allocation_objective two_quadratic_costs opt=1/2+(Q-1)^2 := by
      rw [two_quadratic_value]; simp [opt]
    have bound (y:Goods 1) (hy:y∈capacity_fiber two_quadratic_caps Q) :
        1/2+(Q-1)^2≤allocation_objective two_quadratic_costs y ∧
        (allocation_objective two_quadratic_costs y=1/2+(Q-1)^2 ↔ y=opt) := by
      have hqty : quantity_sum y=Q := hy.2
      rw [quantity_sum_pair] at hqty
      have hy0 : y 0≤1 := hy.1.2 0
      rw [two_quadratic_value,show y 1=Q-y 0 by linarith]
      have hd : y 0^2/2+(Q-y 0)^2-(1/2+(Q-1)^2)=
          (1-y 0)*(2*Q-3)+3/2*(1-y 0)^2 := by ring
      have hm : 0≤(1-y 0)*(2*Q-3) := mul_nonneg (by linarith) (by linarith)
      constructor
      · nlinarith [sq_nonneg (1-y 0)]
      · constructor
        · intro H
          have hsq : (1-y 0)^2=0 := by nlinarith [sq_nonneg (1-y 0)]
          have he := sq_eq_zero_iff.mp hsq
          ext i
          fin_cases i
          · simp [opt]; linarith
          · simp [opt]; linarith
        · intro H
          have eq0 := congrFun H 0
          simp [opt] at eq0
          rw [eq0]; ring
    have least : IsLeast (allocation_objective two_quadratic_costs '' capacity_fiber two_quadratic_caps Q) (1/2+(Q-1)^2) :=
      ⟨⟨opt,hopt,hv⟩,by rintro _ ⟨y,hy,rfl⟩; exact (bound y hy).1⟩
    exact ⟨hopt,hv,least.csInf_eq,bound,by simp [hQ'.le]⟩


noncomputable def quadratic_buyer (a p x : ℝ) : ℝ := a*x-x^2/2-p*x
noncomputable def quadratic_seller (a p y : ℝ) : ℝ := p*y-a*y^2

def two_buyer_two_seller_clearing (p x₁ x₂ y₁ y₂ : ℝ) : Prop :=
  0≤p ∧ x₁∈Icc 0 4 ∧ x₂∈Icc 0 3 ∧ y₁∈Icc 0 4 ∧ y₂∈Icc 0 4 ∧
  IsMaxOn (quadratic_buyer 4 p) (Icc 0 4) x₁ ∧
  IsMaxOn (quadratic_buyer 3 p) (Icc 0 3) x₂ ∧
  IsMaxOn (quadratic_seller (1/2) p) (Icc 0 4) y₁ ∧
  IsMaxOn (quadratic_seller 1 p) (Icc 0 4) y₂ ∧ x₁+x₂=y₁+y₂

theorem two_buyer_one_quadratic_deriv (p x : ℝ) :
    HasDerivAt (quadratic_buyer 4 p) (4-x-p) x := by
  unfold quadratic_buyer
  convert (((hasDerivAt_const x (4:ℝ)).mul (hasDerivAt_id x)).sub
      (((hasDerivAt_id x).pow 2).div_const 2)).sub
      ((hasDerivAt_const x p).mul (hasDerivAt_id x)) using 1
  simp only [id_eq]
  ring

theorem two_buyer_two_seller_unique (p x₁ x₂ y₁ y₂ : ℝ) :
    two_buyer_two_seller_clearing p x₁ x₂ y₁ y₂ ↔
      p=2 ∧ x₁=2 ∧ x₂=1 ∧ y₁=2 ∧ y₂=1 := by
  constructor
  · rintro ⟨_,_,_,_,_,h₁,h₂,h₃,h₄,hcl⟩
    have ha := h₁ (show (2:ℝ)∈Icc 0 4 by norm_num)
    have hb := h₂ (show (1:ℝ)∈Icc 0 3 by norm_num)
    have hc := h₃ (show (2:ℝ)∈Icc 0 4 by norm_num)
    have hd := h₄ (show (1:ℝ)∈Icc 0 4 by norm_num)
    change quadratic_buyer 4 p 2≤quadratic_buyer 4 p x₁ at ha
    change quadratic_buyer 3 p 1≤quadratic_buyer 3 p x₂ at hb
    change quadratic_seller (1/2) p 2≤quadratic_seller (1/2) p y₁ at hc
    change quadratic_seller 1 p 1≤quadratic_seller 1 p y₂ at hd
    unfold quadratic_buyer at ha hb
    unfold quadratic_seller at hc hd
    have hnet : (11:ℝ)/2≤4*x₁-x₁^2/2+3*x₂-x₂^2/2-y₁^2/2-y₂^2 := by
      nlinarith [congrArg (fun t:ℝ=>p*t) hcl]
    have hgap : (11:ℝ)/2-(4*x₁-x₁^2/2+3*x₂-x₂^2/2-y₁^2/2-y₂^2) =
        (x₁-2)^2/2+(x₂-1)^2/2+(y₁-2)^2/2+(y₂-1)^2 -
        2*(x₁+x₂-y₁-y₂) := by ring
    have hz : x₁+x₂-y₁-y₂=0 := by linarith
    rw [hz] at hgap
    have hsq₁ := sq_nonneg (x₁-2)
    have hsq₂ := sq_nonneg (x₂-1)
    have hsq₃ := sq_nonneg (y₁-2)
    have hsq₄ := sq_nonneg (y₂-1)
    have e₁ : x₁=2 := by
      have : (x₁-2)^2=0 := by nlinarith
      linarith [sq_eq_zero_iff.mp this]
    have e₂ : x₂=1 := by
      have : (x₂-1)^2=0 := by nlinarith
      linarith [sq_eq_zero_iff.mp this]
    have e₃ : y₁=2 := by
      have : (y₁-2)^2=0 := by nlinarith
      linarith [sq_eq_zero_iff.mp this]
    have e₄ : y₂=1 := by
      have : (y₂-1)^2=0 := by nlinarith
      linarith [sq_eq_zero_iff.mp this]
    rw [e₁] at h₁
    have loc := h₁.isLocalMax (Icc_mem_nhds (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<4))
    have hp := loc.hasDerivAt_eq_zero (two_buyer_one_quadratic_deriv p 2)
    exact ⟨by linarith,e₁,e₂,e₃,e₄⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_,by norm_num⟩
    · intro a _
      change quadratic_buyer 4 2 a≤quadratic_buyer 4 2 2
      unfold quadratic_buyer
      nlinarith [sq_nonneg (a-2)]
    · intro a _
      change quadratic_buyer 3 2 a≤quadratic_buyer 3 2 1
      unfold quadratic_buyer
      nlinarith [sq_nonneg (a-1)]
    · intro a _
      change quadratic_seller (1/2) 2 a≤quadratic_seller (1/2) 2 2
      unfold quadratic_seller
      nlinarith [sq_nonneg (a-2)]
    · intro a _
      change quadratic_seller 1 2 a≤quadratic_seller 1 2 1
      unfold quadratic_seller
      nlinarith [sq_nonneg (a-1)]

/-- Math Workspace anchor: h-d5bf288aa2f80f36 — actual clearing and uniqueness. -/
theorem aggregate_exercise_12_2 :
    two_buyer_two_seller_clearing 2 2 1 2 1 ∧
    (∀ p x₁ x₂ y₁ y₂, two_buyer_two_seller_clearing p x₁ x₂ y₁ y₂ →
      p=2 ∧ x₁=2 ∧ x₂=1 ∧ y₁=2 ∧ y₂=1 ∧
      4*x₁-x₁^2/2+3*x₂-x₂^2/2-y₁^2/2-y₂^2=11/2) := by
  refine ⟨(two_buyer_two_seller_unique 2 2 1 2 1).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro p x₁ x₂ y₁ y₂ H
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := (two_buyer_two_seller_unique p x₁ x₂ y₁ y₂).mp H
  norm_num

end MathLibrary.MathematicalEconomics
