import MathLibrary.ApproximationTheory.RationalBest
import MathLibrary.ApproximationTheory.StrongUnicity

namespace MathLibrary.ApproximationTheory
open Polynomial ContinuousMap Filter Set
open scoped BigOperators Topology
noncomputable section

variable {a b : ℝ}

def rdWeightError (w f r : C(Icc a b,ℝ)) : ℝ := ‖w*(f-r)‖
def rdBest (m n : ℕ) (w f r : C(Icc a b,ℝ)) : Prop :=
  r ∈ RationalClass a b m n ∧ ∀ g ∈ RationalClass a b m n, rdWeightError w f r ≤ rdWeightError w f g
def rdInf (m n : ℕ) (w f : C(Icc a b,ℝ)) : ℝ :=
  sInf ((rdWeightError w f) '' RationalClass a b m n)

theorem rd_weight_min (hab : a<b) (w : C(Icc a b,ℝ)) (hw : ∀ x,0<w x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x,δ≤w x := by
  letI : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab.le⟩⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set (Icc a b)).Nonempty) w.continuous.continuousOn
  exact ⟨w x,hw x,fun y => hmin (Set.mem_univ y)⟩

theorem rd_weight_norm_equiv (hab : a<b) (w : C(Icc a b,ℝ)) (hw : ∀ x,0<w x) :
    ∃ δ : ℝ,0<δ ∧ ∀ f r : C(Icc a b,ℝ),
      δ*‖f-r‖≤rdWeightError w f r ∧ rdWeightError w f r≤‖w‖*‖f-r‖ := by
  obtain ⟨δ,hδ,hδw⟩ := rd_weight_min hab w hw
  refine ⟨δ,hδ,fun f r => ⟨?_,norm_mul_le _ _⟩⟩
  have h : ‖f-r‖≤rdWeightError w f r/δ := by
    apply (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg _) hδ.le)).mpr
    intro x
    apply (le_div_iff₀ hδ).mpr
    have hn := ContinuousMap.norm_coe_le_norm (w*(f-r)) x
    change |w x*(f x-r x)|≤rdWeightError w f r at hn
    rw [abs_mul,abs_of_pos (hw x)] at hn
    calc
      ‖(f-r) x‖*δ ≤ |f x-r x| * w x := mul_le_mul_of_nonneg_left (hδw x) (abs_nonneg _)
      _ ≤ rdWeightError w f r := by rw [mul_comm]; exact hn
  rw [le_div_iff₀ hδ] at h
  simpa [mul_comm] using h

theorem rd_error_cross_iff (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x) (p q : ℝ[X])
    (hq : ∀ x ∈ Icc a b,0<q.eval x) (E : ℝ) (hE : 0≤E) :
    rdWeightError w f (rationalMap p q hq)≤E ↔
    ∀ x : Icc a b, w x*|p.eval x.val-f x*q.eval x.val|≤E*q.eval x.val := by
  rw [rdWeightError,ContinuousMap.norm_le _ hE]
  apply forall_congr'
  intro x
  have hx := hq x.val x.property
  change |w x*(f x-p.eval x.val/q.eval x.val)|≤E ↔ _
  rw [abs_mul,abs_of_pos (hw x),←abs_neg,neg_sub]
  have he : p.eval x.val/q.eval x.val-f x=
    (p.eval x.val-f x*q.eval x.val)/q.eval x.val := by field_simp
  rw [he,abs_div,abs_of_pos hx,←mul_div_assoc,div_le_iff₀ hx]

theorem rd_error_nonneg (w f g : C(Icc a b,ℝ)) : 0≤rdWeightError w f g := norm_nonneg _

theorem rd_inf_bdd (m n : ℕ) (w f : C(Icc a b,ℝ)) :
    BddBelow ((rdWeightError w f) '' RationalClass a b m n) :=
  ⟨0,by rintro _ ⟨g,_,rfl⟩; exact rd_error_nonneg _ _ _⟩

theorem rd_inf_nonempty (m n : ℕ) (w f : C(Icc a b,ℝ)) :
    ((rdWeightError w f) '' RationalClass a b m n).Nonempty := by
  have hq : ∀ x ∈ Icc a b, 0<(1:ℝ[X]).eval x := by simp
  exact ⟨_,rationalMap 0 1 hq,⟨0,1,⟨by simp,by simp,hq⟩,rfl⟩,rfl⟩

theorem rd_best_inf (m n : ℕ) (w f r : C(Icc a b,ℝ)) (hr : rdBest m n w f r) :
    rdWeightError w f r=rdInf m n w f := by
  apply le_antisymm
  · apply le_csInf (rd_inf_nonempty m n w f)
    rintro _ ⟨g,hg,rfl⟩
    exact hr.2 g hg
  · exact csInf_le (rd_inf_bdd m n w f) ⟨r,hr.1,rfl⟩

private theorem rd_dense_nonroot_interval {a b : ℝ} (hab : a<b) {g : ℝ[X]} (hg : g≠0) :
    Dense {x : Icc a b | g.eval x.val ≠ 0} := by
  let T : Set ℝ := {x | g.IsRoot x}
  have ht : T.Finite := finite_setOf_isRoot hg
  have hd : Dense (Tᶜ : Set ℝ) := by
    simpa [Set.compl_eq_univ_diff] using (dense_univ.diff_finite ht)
  have hi : Ioo a b ⊆ closure (Ioo a b ∩ Tᶜ) := by
    intro x hx
    exact (isOpen_Ioo.inter_closure (s:=Ioo a b) (t:=Tᶜ)) ⟨hx,by rw [hd.closure_eq]; trivial⟩
  have hcl : Icc a b ⊆ closure (Ioo a b ∩ Tᶜ) := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal hi isClosed_closure
  intro x
  rw [closure_subtype]
  apply closure_mono (s:=Ioo a b ∩ Tᶜ) _ (hcl x.property)
  rintro y ⟨hy,hyr⟩
  exact ⟨⟨y,Ioo_subset_Icc_self hy⟩,hyr,rfl⟩

private theorem rd_coprime_no_common_root {p q : ℝ[X]} (h : IsCoprime p q) (x : ℝ) :
    p.eval x=0 → q.eval x≠0 := by
  obtain ⟨A,B,hAB⟩ := h
  intro hp hq
  have he := congrArg (Polynomial.eval x) hAB
  simp [Polynomial.eval_add,Polynomial.eval_mul,hp,hq] at he

private theorem rd_nonvanishing_fixed_sign {a b : ℝ} (hab : a<b) (q : ℝ[X])
    (hq : ∀ x ∈ Icc a b, q.eval x≠0) :
    (∀ x ∈ Icc a b, 0<q.eval x) ∨ (∀ x ∈ Icc a b, q.eval x<0) := by
  have ha : a∈Icc a b := ⟨le_rfl,hab.le⟩
  rcases lt_or_gt_of_ne (hq a ha) with hneg|hpos
  · right
    intro x hx
    by_contra! h
    have hz : (0:ℝ)∈Icc (q.eval a) (q.eval x) := ⟨hneg.le,h⟩
    obtain ⟨y,hy,hey⟩ := isPreconnected_Icc.intermediate_value ha hx q.continuous.continuousOn hz
    exact hq y hy hey
  · left
    intro x hx
    by_contra! h
    have hz : (0:ℝ)∈Icc (q.eval x) (q.eval a) := ⟨h,hpos.le⟩
    obtain ⟨y,hy,hey⟩ := isPreconnected_Icc.intermediate_value hx ha q.continuous.continuousOn hz
    exact hq y hy hey

theorem rd_cancel_limit {a b : ℝ} (hab : a<b) {m n : ℕ}
    (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x) (p q : ℝ[X]) (hp : p.natDegree≤m) (hq : q.natDegree≤n)
    (hq0 : q≠0) (E : ℝ) (hE : 0≤E)
    (h : ∀ x : Icc a b, w x*|p.eval x.val-f x*q.eval x.val|≤E*|q.eval x.val|) :
    ∃ P Q : ℝ[X], ∃ hpq : PositiveRationalPair a b m n P Q,
      ReducedRationalPair P Q ∧ rdWeightError w f (rationalMap P Q hpq.2.2) ≤ E := by
  let g := gcd p q
  have hg : g≠0 := gcd_ne_zero_of_right hq0
  let P := p/g
  let Q := q/g
  have hpEq : g*P=p := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left p q)
  have hqEq : g*Q=q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right p q)
  have hP : P.natDegree≤m := by
    by_cases hp0 : p=0
    · simp [P,hp0]
    exact (natDegree_le_of_dvd ⟨g,by rw [mul_comm,hpEq]⟩ hp0).trans hp
  have hQ : Q.natDegree≤n := (natDegree_le_of_dvd ⟨g,by rw [mul_comm,hqEq]⟩ hq0).trans hq
  have hcop : IsCoprime P Q := isCoprime_div_gcd_div_gcd hq0
  let S : Set (Icc a b) := {x | w x*|P.eval x.val-f x*Q.eval x.val|≤E*|Q.eval x.val|}
  have hS : IsClosed S := by
    apply isClosed_le <;> dsimp <;> fun_prop
  have hineq : ∀ x : Icc a b, w x*|P.eval x.val-f x*Q.eval x.val|≤E*|Q.eval x.val| := by
    have hd := rd_dense_nonroot_interval hab hg
    have hsub : {x : Icc a b | g.eval x.val≠0} ⊆ S := by
      intro x hx
      have hh := h x
      have hevalp := congrArg (Polynomial.eval x.val) hpEq
      have hevalq := congrArg (Polynomial.eval x.val) hqEq
      simp only [Polynomial.eval_mul] at hevalp hevalq
      rw [← hevalp,← hevalq] at hh
      have he : g.eval x.val*P.eval x.val-f x*(g.eval x.val*Q.eval x.val)=
          g.eval x.val*(P.eval x.val-f x*Q.eval x.val) := by ring
      rw [he,abs_mul,abs_mul,mul_left_comm E _,←mul_assoc,mul_comm (w x) _,mul_assoc] at hh
      exact (mul_le_mul_iff_of_pos_left (abs_pos.mpr hx)).mp hh
    have hall := closure_minimal hsub hS
    rw [hd.closure_eq] at hall
    exact fun x => hall (Set.mem_univ x)
  have hQnz (x : ℝ) (hx : x∈Icc a b) : Q.eval x≠0 := by
    intro hz
    have hi := hineq ⟨x,hx⟩
    simp only [hz,mul_zero,sub_zero,abs_zero] at hi
    have hh : |P.eval x|≤0 := by
      apply (mul_le_mul_iff_of_pos_left (hw ⟨x,hx⟩)).mp
      simpa using hi
    exact rd_coprime_no_common_root hcop x (abs_nonpos_iff.mp hh) hz
  by_cases hP0 : P=0
  · have hz : ∀ x : Icc a b, w x*|f x|≤E := by
      intro x
      have hh := hineq x
      rw [hP0,eval_zero,zero_sub,abs_neg,abs_mul,←mul_assoc] at hh
      exact (mul_le_mul_iff_of_pos_right (abs_pos.mpr (hQnz x.val x.property))).mp hh
    have hpq : PositiveRationalPair a b m n 0 1 := ⟨by simp,by simp,by simp⟩
    refine ⟨0,1,hpq,Or.inl ⟨rfl,rfl⟩,?_⟩
    apply (rd_error_cross_iff w f hw 0 1 hpq.2.2 E hE).mpr
    intro x
    simpa using hz x
  rcases rd_nonvanishing_fixed_sign hab Q hQnz with hpos|hneg
  · have hpq : PositiveRationalPair a b m n P Q := ⟨hP,hQ,hpos⟩
    refine ⟨P,Q,hpq,Or.inr ⟨hP0,hcop⟩,(rd_error_cross_iff w f hw P Q hpos E hE).mpr (fun x => ?_)⟩
    simpa [abs_of_pos (hpos x.val x.property)] using hineq x
  · have hpq : PositiveRationalPair a b m n (-P) (-Q) := ⟨by simpa using hP, by simpa using hQ,
      fun x hx => by simpa using neg_pos.mpr (hneg x hx)⟩
    refine ⟨-P,-Q,hpq,Or.inr ⟨neg_ne_zero.mpr hP0,hcop.neg_left.neg_right⟩,
      (rd_error_cross_iff w f hw (-P) (-Q) hpq.2.2 E hE).mpr (fun x => ?_)⟩
    have he : -P.eval x.val-f x* -Q.eval x.val=-(P.eval x.val-f x*Q.eval x.val) := by ring
    simpa only [eval_neg,he,abs_neg,abs_of_neg (hneg x.val x.property)] using hineq x

private theorem rd_polyspace_finite (a b : ℝ) (n : ℕ) :
    FiniteDimensional ℝ (poly_space a b n) := by
  haveI : FiniteDimensional ℝ (degreeLE ℝ n) := by
    rw [degreeLE_eq_span_X_pow]
    exact FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
  unfold poly_space
  infer_instance

/-- The rational minimax error is genuinely attained. Compactness is used for
the normalized denominator and cross-multiplied inequality, not the quotients. -/
theorem rd_best_exists {a b : ℝ} (hab : a<b) (m n : ℕ) (W f : C(Icc a b,ℝ)) (hW : ∀ x,0<W x) :
    ∃ r : C(Icc a b,ℝ), rdBest m n W f r := by
  letI : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab.le⟩⟩
  let Y := poly_space a b m
  let Z := poly_space a b n
  haveI : FiniteDimensional ℝ Y := rd_polyspace_finite a b m
  haveI : FiniteDimensional ℝ Z := rd_polyspace_finite a b n
  obtain ⟨δ,hδ,hδW⟩ := rd_weight_min hab W hW
  let F := ‖W*f‖
  have hFw (x : Icc a b) : W x*|f x|≤F := by
    have h := ContinuousMap.norm_coe_le_norm (W*f) x
    change |W x*f x|≤F at h
    simpa [abs_mul,abs_of_pos (hW x)] using h
  let T := ℝ × Y × Z
  let B : Set T := Icc 0 F ×ˢ (Metric.closedBall (0:Y) (2*F/δ) ×ˢ Metric.closedBall (0:Z) 1)
  let N : Set T := {z | ‖z.2.2‖=1}
  let A (x : Icc a b) : Set T := {z | 0≤ (z.2.2 : C(Icc a b,ℝ)) x ∧
    W x*|(z.2.1 : C(Icc a b,ℝ)) x-f x*(z.2.2 : C(Icc a b,ℝ)) x| ≤
      z.1*(z.2.2 : C(Icc a b,ℝ)) x}
  let S := B ∩ (N ∩ ⋂ x, A x)
  have hN : IsClosed N := isClosed_eq (continuous_snd.snd.norm) continuous_const
  have hA (x : Icc a b) : IsClosed (A x) := by
    have hP : Continuous (fun z : T => (z.2.1 : C(Icc a b,ℝ)) x) :=
      (continuous_eval_const x).comp (continuous_subtype_val.comp continuous_snd.fst)
    have hQ : Continuous (fun z : T => (z.2.2 : C(Icc a b,ℝ)) x) :=
      (continuous_eval_const x).comp (continuous_subtype_val.comp continuous_snd.snd)
    exact (isClosed_le continuous_const hQ).inter
      (isClosed_le (continuous_const.mul (hP.sub (continuous_const.mul hQ)).abs) (continuous_fst.mul hQ))
  have hSc : IsCompact S :=
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).inter_right
      (hN.inter (isClosed_iInter hA))
  have hF : 0≤F := norm_nonneg _
  have hOne : (1:C(Icc a b,ℝ)) ∈ Z := by
    apply mem_poly_space.mpr
    exact ⟨1,by simp,by ext x; simp⟩
  let z0 : T := (F,0,⟨1,hOne⟩)
  have hz0 : z0∈S := by
    refine ⟨⟨⟨hF,le_rfl⟩,?_,?_⟩,?_,?_⟩
    · simp [z0,Metric.mem_closedBall]
      positivity
    · change dist (1:C(Icc a b,ℝ)) 0 ≤ 1
      rw [dist_zero_right,norm_one]
    · simp [N,z0,Submodule.coe_norm]
    · apply Set.mem_iInter.mpr
      intro x
      change 0≤(1:ℝ) ∧ W x*|0-f x*1|≤F*1
      refine ⟨by norm_num,?_⟩
      simpa using hFw x
  obtain ⟨z,hz,hmin⟩ := hSc.exists_isMinOn ⟨z0,hz0⟩ (f:=Prod.fst) continuous_fst.continuousOn
  have hE : 0≤z.1 := hz.1.1.1
  have hEF : z.1≤F := hz.1.1.2
  obtain ⟨p,hp,hpc⟩ := mem_poly_space.mp z.2.1.property
  obtain ⟨q,hq,hqc⟩ := mem_poly_space.mp z.2.2.property
  have hnorm : ‖q.toContinuousMapOn (Icc a b)‖=1 := by
    rw [hqc,← Submodule.coe_norm]
    exact hz.2.1
  have hq0 : q≠0 := by
    intro h
    rw [h,show (0:ℝ[X]).toContinuousMapOn (Icc a b) = 0 by ext x; simp, norm_zero] at hnorm
    norm_num at hnorm
  have hCross (x : Icc a b) : W x*|p.eval x.val-f x*q.eval x.val|≤z.1*|q.eval x.val| := by
    have hx := Set.mem_iInter.mp hz.2.2 x
    change 0≤ (z.2.2:C(Icc a b,ℝ)) x ∧ W x*|(z.2.1:C(Icc a b,ℝ)) x-f x*(z.2.2:C(Icc a b,ℝ)) x|≤z.1*(z.2.2:C(Icc a b,ℝ)) x at hx
    rw [← hpc,← hqc] at hx
    change 0≤q.eval x.val ∧ W x*|p.eval x.val-f x*q.eval x.val|≤z.1*q.eval x.val at hx
    simpa [abs_of_nonneg hx.1] using hx.2
  obtain ⟨P,Q,hPQ,_,hEr⟩ := rd_cancel_limit hab W f hW p q hp hq hq0 z.1 hE hCross
  let r := rationalMap P Q hPQ.2.2
  refine ⟨r,⟨P,Q,hPQ,rfl⟩,?_⟩
  intro g hg
  by_cases hgF : rdWeightError W f g ≤ F
  · obtain ⟨u,v,huv,rfl⟩ := hg
    let e := rdWeightError W f (rationalMap u v huv.2.2)
    let U : Y := ⟨u.toContinuousMapOn (Icc a b), mem_poly_space.mpr ⟨u,huv.1,rfl⟩⟩
    let V : Z := ⟨v.toContinuousMapOn (Icc a b), mem_poly_space.mpr ⟨v,huv.2.1,rfl⟩⟩
    let c := ‖V‖
    have hc : 0<c := by
      have hv := huv.2.2 a ⟨le_rfl,hab.le⟩
      have hvn := ContinuousMap.norm_coe_le_norm (V:C(Icc a b,ℝ)) ⟨a,le_rfl,hab.le⟩
      change |v.eval a|≤‖(V:C(Icc a b,ℝ))‖ at hvn
      rw [abs_of_pos hv,← Submodule.coe_norm] at hvn
      exact hv.trans_le hvn
    let w : T := (e,c⁻¹•U,c⁻¹•V)
    have hwV : ‖w.2.2‖=1 := by
      change ‖c⁻¹•V‖=1
      rw [Submodule.coe_norm,Submodule.coe_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),← Submodule.coe_norm]
      exact inv_mul_cancel₀ hc.ne'
    have hwQ (x : Icc a b) : (w.2.2:C(Icc a b,ℝ)) x = c⁻¹*v.eval x.val := rfl
    have hwP (x : Icc a b) : (w.2.1:C(Icc a b,ℝ)) x = c⁻¹*u.eval x.val := rfl
    have hwqpos (x : Icc a b) : 0<(w.2.2:C(Icc a b,ℝ)) x := by
      rw [hwQ]
      exact mul_pos (inv_pos.mpr hc) (huv.2.2 x.val x.property)
    have hwqbound (x : Icc a b) : (w.2.2:C(Icc a b,ℝ)) x ≤ 1 := by
      have hh := ContinuousMap.norm_coe_le_norm (w.2.2:C(Icc a b,ℝ)) x
      rw [Real.norm_eq_abs,abs_of_pos (hwqpos x),← Submodule.coe_norm,hwV] at hh
      exact hh
    have he : 0≤e := norm_nonneg _
    have hcw (x : Icc a b) :
        W x*|(w.2.1:C(Icc a b,ℝ)) x-f x*(w.2.2:C(Icc a b,ℝ)) x| ≤ e*(w.2.2:C(Icc a b,ℝ)) x := by
      have hh := (rd_error_cross_iff W f hW u v huv.2.2 e he).mp le_rfl x
      rw [hwP,hwQ,show c⁻¹*u.eval x.val-f x*(c⁻¹*v.eval x.val)=c⁻¹*(u.eval x.val-f x*v.eval x.val) by ring,
        abs_mul,abs_of_pos (inv_pos.mpr hc),mul_left_comm e _,←mul_assoc,mul_comm (W x) _,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hc.le)
    have hwb (x : Icc a b) : |(w.2.1:C(Icc a b,ℝ)) x|≤2*F/δ := by
      let y := (w.2.2:C(Icc a b,ℝ)) x
      let x' := (w.2.1:C(Icc a b,ℝ)) x
      have hfy : W x*|f x*y|≤F := by
        rw [abs_mul,abs_of_pos (hwqpos x),←mul_assoc]
        exact (mul_le_mul (hFw x) (hwqbound x) (hwqpos x).le hF).trans (by simp)
      have heq : x'= x'-f x*y + f x*y := by ring
      apply (le_div_iff₀ hδ).mpr
      calc
        |x'| * δ ≤ W x*|x'| := by rw [mul_comm (W x)]; exact mul_le_mul_of_nonneg_left (hδW x) (abs_nonneg _)
        _ = W x*|x'-f x*y+f x*y| := congrArg (fun t => W x*|t|) heq
        _ ≤ W x*(|x'-f x*y| + |f x*y|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (hW x).le
        _ = W x*|x'-f x*y| + W x*|f x*y| := by ring
        _ ≤ e*y+F := add_le_add (hcw x) hfy
        _ ≤ 2*F := by
          have hh := mul_le_mul hgF (hwqbound x) (hwqpos x).le hF
          change e*y ≤ F*1 at hh
          linarith
    have hw : w∈S := by
      refine ⟨⟨⟨he,hgF⟩,?_,?_⟩,hwV,?_⟩
      · change dist (w.2.1:C(Icc a b,ℝ)) 0 ≤ 2*F/δ
        rw [dist_zero_right]
        exact (ContinuousMap.norm_le _ (by positivity)).mpr (fun x => hwb x)
      · change dist (w.2.2:C(Icc a b,ℝ)) 0 ≤ 1
        rw [dist_zero_right,← Submodule.coe_norm,hwV]
      · exact Set.mem_iInter.mpr (fun x => ⟨(hwqpos x).le,hcw x⟩)
    exact hEr.trans (hmin hw)
  · exact hEr.trans (hEF.trans (le_of_not_ge hgF))

theorem rd_reduced_scaling (hab : a<b) (p q u v : ℝ[X])
    (hq : ∀ x ∈ Icc a b,0<q.eval x) (hv : ∀ x ∈ Icc a b,0<v.eval x)
    (hpq : ReducedRationalPair p q) (huv : ReducedRationalPair u v)
    (heq : rationalMap p q hq=rationalMap u v hv) :
    ∃ c : ℝ,0<c ∧ u=Polynomial.C c*p ∧ v=Polynomial.C c*q := by
  have hcros : u*q=v*p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite hab).mono
    intro x hx
    have h := congrArg (fun g : C(Icc a b,ℝ) => g ⟨x,hx⟩) heq
    change p.eval x/q.eval x=u.eval x/v.eval x at h
    have h' := (div_eq_div_iff (hq x hx).ne' (hv x hx).ne').mp h
    change (u*q).eval x=(v*p).eval x
    simp only [eval_mul]
    linear_combination -h'
  rcases hpq with ⟨rfl,rfl⟩|⟨hp0,hcop⟩
  · have hu0 : u=0 := by simpa using hcros
    rcases huv with ⟨rfl,rfl⟩|⟨hu,_⟩
    · exact ⟨1,by norm_num,by simp,by simp⟩
    · exact (hu hu0).elim
  · have hdiv : p ∣ u := hcop.dvd_of_dvd_mul_right ⟨v,by simpa [mul_comm] using hcros⟩
    obtain ⟨S,hS⟩ := hdiv
    have hvS : v = S*q := by
      rw [hS] at hcros
      apply mul_left_cancel₀ hp0
      linear_combination -hcros
    have hs0 : S≠0 := by
      intro h
      have hh := hv a ⟨le_rfl,hab.le⟩
      simp [hvS,h] at hh
    have hu0 : u≠0 := by rw [hS]; exact mul_ne_zero hp0 hs0
    have hcop' : IsCoprime u v := by
      rcases huv with h|h
      · exact (hu0 h.1).elim
      · exact h.2
    obtain ⟨A,B,hAB⟩ := hcop'
    have hunit : IsUnit S := isUnit_of_dvd_one ⟨A*p+B*q,by rw [←hAB,hS,hvS]; ring⟩
    have hdegree : S.degree=0 := isUnit_iff_degree_eq_zero.mp hunit
    have hnd : S.natDegree=0 := by
      rw [degree_eq_natDegree hs0] at hdegree
      exact_mod_cast hdegree
    have hconst := eq_C_of_natDegree_eq_zero hnd
    have hc : 0<S.coeff 0 := by
      have hh := hv a ⟨le_rfl,hab.le⟩
      rw [hvS,hconst,eval_mul,eval_C] at hh
      exact pos_of_mul_pos_left hh (hq a ⟨le_rfl,hab.le⟩).le
    exact ⟨S.coeff 0,hc,by rw [hS,hconst,mul_comm]; simp,by rw [hvS,hconst]; simp⟩

/-- Math Workspace anchor: h-19b374c2e938c4a8
任意实非退化闭区间、连续目标、严格正连续权、非负次数 m,n，真正的正分母有理类带权一致误差达到下确界；既约正分母表示仅差正比例，权范数等价。 -/
theorem rd_best_attains_infimum (hab : a<b) (m n : ℕ)
    (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x) :
    ∃ r ∈ RationalClass a b m n, rdWeightError w f r=rdInf m n w f := by
  obtain ⟨r,hr⟩ := rd_best_exists hab m n w f hw
  exact ⟨r,hr.1,rd_best_inf m n w f r hr⟩

theorem rd_perturb_positive (hab : a<b) {m n : ℕ} (p q u v : ℝ[X])
    (hpq : PositiveRationalPair a b m n p q) (hu : u.natDegree≤m) (hv : v.natDegree≤n) :
    ∃ η : ℝ, 0<η ∧ ∀ ε : ℝ, |ε|≤η →
      PositiveRationalPair a b m n (p+C ε*u) (q+C ε*v) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
    q.continuous.continuousOn
  let δ := q.eval x
  have hδ : 0<δ := hpq.2.2 x hx
  let M := ‖v.toContinuousMapOn (Icc a b)‖+1
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨δ/(2*M),by positivity,fun ε hε => ⟨?_,?_,?_⟩⟩
  · exact (natDegree_add_le _ _).trans (max_le hpq.1 ((natDegree_C_mul_le _ _).trans hu))
  · exact (natDegree_add_le _ _).trans (max_le hpq.2.1 ((natDegree_C_mul_le _ _).trans hv))
  · intro y hy
    have hδy : δ ≤ q.eval y := hmin hy
    have hm : |v.eval y|≤M := by
      have h := ContinuousMap.norm_coe_le_norm (v.toContinuousMapOn (Icc a b)) ⟨y,hy⟩
      change |v.eval y|≤‖v.toContinuousMapOn (Icc a b)‖ at h
      dsimp [M]; linarith
    have hh : |ε*v.eval y|≤δ/2 := by
      rw [abs_mul]
      calc
        _ ≤ (δ/(2*M))*M := mul_le_mul hε hm (abs_nonneg _) (by positivity)
        _ = δ/2 := by field_simp
    simp only [eval_add,eval_mul,eval_C]
    linarith [neg_le_of_abs_le hh]

theorem rd_perturb_difference {p q u v : ℝ[X]} (ε : ℝ)
    (hq : ∀ x ∈ Icc a b,0<q.eval x) (hQ : ∀ x ∈ Icc a b,0<(q+C ε*v).eval x)
    (x : Icc a b) :
    rationalMap (p+C ε*u) (q+C ε*v) hQ x-rationalMap p q hq x =
      ε*(u*q-v*p).eval x.val/(q.eval x.val*(q+C ε*v).eval x.val) := by
  have h1 := (hq x.val x.property).ne'
  have h2 := (hQ x.val x.property).ne'
  simp only [eval_add,eval_mul,eval_C] at h2
  simp only [rationalMap_apply,eval_add,eval_mul,eval_C,eval_sub]
  field_simp
  ring

-- The preceding frozen result gives exact image and kernel; here additionally realize
-- every effective direction by an actual interval-positive perturbation.
theorem rd_effective_perturbation (hab : a<b) {m n : ℕ} (p q H : ℝ[X])
    (hpq : PositiveRationalPair a b m n p q) (hred : ReducedRationalPair p q)
    (hH : H.natDegree≤rationalEffectiveDegree m n p q) :
    ∃ u v : ℝ[X], u.natDegree≤m ∧ v.natDegree≤n ∧ q*u-p*v=H ∧
      ∃ η : ℝ, 0<η ∧ ∀ ε : ℝ, |ε|≤η →
      ∃ h : PositiveRationalPair a b m n (p+C ε*u) (q+C ε*v),
        ∀ x : Icc a b, rationalMap (p+C ε*u) (q+C ε*v) h.2.2 x-rationalMap p q hpq.2.2 x =
          ε*H.eval x.val/(q.eval x.val*(q+C ε*v).eval x.val) := by
  have hq0 : q≠0 := by
    intro hz
    have hh := hpq.2.2 a ⟨le_rfl,hab.le⟩
    simp [hz] at hh
  obtain ⟨u,v,hu,hv,h⟩ := rational_cross_surjective hpq.1 hpq.2.1 hq0 hred H hH
  obtain ⟨η,hη,hp⟩ := rd_perturb_positive hab p q u v hpq hu hv
  refine ⟨u,v,hu,hv,by simpa [mul_comm] using h,η,hη,fun ε hε => ⟨hp ε hε,fun x => ?_⟩⟩
  rw [rd_perturb_difference ε hpq.2.2 (hp ε hε).2.2 x,h]


/-- Math Workspace anchor: h-6a4a6bbc299b210d
实际缺陷决定真正差分子线性映射的精确像与核，且所有有效方向都可通过实际正分母有理微扰实现，具有精确差式。 -/
theorem rd_perturb_space_exact (hab : a<b) {m n : ℕ} (p q : ℝ[X])
    (hpq : PositiveRationalPair a b m n p q) (hred : ReducedRationalPair p q) :
    Set.image (rationalCrossLinear p q) {w | w.1.natDegree≤m ∧ w.2.natDegree≤n} =
      {h | h.natDegree≤rationalEffectiveDegree m n p q} ∧
    (∀ u v : ℝ[X], u.natDegree≤m → v.natDegree≤n → (q*u-p*v=0 ↔
      ∃ S : ℝ[X], S.natDegree≤rationalDefect m n p q ∧ u=p*S ∧ v=q*S)) ∧
    (∀ H : ℝ[X], H.natDegree≤rationalEffectiveDegree m n p q →
      ∃ u v : ℝ[X], u.natDegree≤m ∧ v.natDegree≤n ∧ q*u-p*v=H ∧
        ∃ η : ℝ, 0<η ∧ ∀ ε : ℝ, |ε|≤η →
          ∃ h : PositiveRationalPair a b m n (p+Polynomial.C ε*u) (q+Polynomial.C ε*v),
          ∀ x : Icc a b, rationalMap (p+Polynomial.C ε*u) (q+Polynomial.C ε*v) h.2.2 x-rationalMap p q hpq.2.2 x=
            ε*H.eval x.val/(q.eval x.val*(q+Polynomial.C ε*v).eval x.val)) := by
  have hq0 : q≠0 := by
    intro hz
    have h := hpq.2.2 a ⟨le_rfl,hab.le⟩
    simp [hz] at h
  refine ⟨rational_cross_image hpq.1 hpq.2.1 hq0 hred,?_,fun H hH => rd_effective_perturbation hab p q H hpq hred hH⟩
  intro u v hu hv
  simpa [mul_comm] using rational_cross_kernel hpq.1 hpq.2.1 hq0 hred hu hv

theorem rd_weak_cross_zero {d : ℕ} (nodes : Fin (d+2)→ Icc a b)
    (hnodes : StrictMono (fun i => (nodes i).val)) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (H : ℝ[X]) (hd : H.natDegree≤d)
    (hs : ∀ i, 0≤snSign σ i*H.eval (nodes i).val) : H=0 := by
  have hsum := sn_L_annihilates nodes hnodes σ H hd
  rw [sn_L_eval] at hsum
  change (∑ i, snWeight (fun j => (nodes j).val) i*snSign σ i*H.eval (nodes i).val)=0 at hsum
  have hn (i : Fin (d+2)) : 0≤snWeight (fun j => (nodes j).val) i*snSign σ i*H.eval (nodes i).val := by
    rw [mul_assoc]; exact mul_nonneg (sn_weight_pos _ hnodes.injective i).le (hs i)
  have hz (i : Fin (d+2)) : H.eval (nodes i).val=0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hsum i (Finset.mem_univ _)
    have htw := (sn_weight_pos _ hnodes.injective i).ne'
    have hts : snSign σ i≠0 := by
      intro h'
      simpa [h'] using sn_sign_sq σ hσ i
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero htw hts)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero H hnodes.injective hz
  simpa using (show H.natDegree<d+2 by omega)

theorem rd_cross_unique {m n : ℕ} (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q)
    (hred : ReducedRationalPair p q) (g : C(Icc a b,ℝ)) (hg : g∈RationalClass a b m n)
    (nodes : Fin (rationalEffectiveDegree m n p q+2)→Icc a b)
    (hnodes : StrictMono (fun i => (nodes i).val)) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (hs : ∀ i,0≤snSign σ i*(g (nodes i)-rationalMap p q hpq.2.2 (nodes i))) :
    g=rationalMap p q hpq.2.2 := by
  obtain ⟨u,v,huv,rfl⟩ := hg
  let H := u*q-v*p
  have hd := rational_cross_degree hpq.1 hpq.2.1 hred huv.1 huv.2.1
  have hsg (i) : 0≤snSign σ i*H.eval (nodes i).val := by
    let x := nodes i
    have hq := hpq.2.2 x.val x.property
    have hv := huv.2.2 x.val x.property
    have hh : rationalMap u v huv.2.2 x-rationalMap p q hpq.2.2 x=
        H.eval x.val/(v.eval x.val*q.eval x.val) := by
      simp only [rationalMap_apply,H,eval_sub,eval_mul]
      field_simp
    have h := hs i
    change 0≤snSign σ i*(rationalMap u v huv.2.2 x-rationalMap p q hpq.2.2 x) at h
    rw [hh,←mul_div_assoc] at h
    rw [le_div_iff₀ (mul_pos hv hq),zero_mul] at h
    exact h
  have hzero := rd_weak_cross_zero nodes hnodes σ hσ H hd hsg
  ext x
  simp only [rationalMap_apply]
  have h := congrArg (Polynomial.eval x.val) hzero
  simp only [H,eval_sub,eval_mul,eval_zero,sub_eq_zero] at h
  exact (div_eq_div_iff (huv.2.2 x.val x.property).ne' (hpq.2.2 x.val x.property).ne').mpr (by simpa [mul_comm] using h)

theorem rd_weighted_sample_sign {m n : ℕ} (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x)
    (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q)
    (g : C(Icc a b,ℝ)) (x : Icc a b) (t L : ℝ) (ht : |t|=1)
    (hnode : L≤t*(w x*(f x-rationalMap p q hpq.2.2 x))) (hbound : rdWeightError w f g≤L) :
    0≤t*(g x-rationalMap p q hpq.2.2 x) := by
  have hb := (ContinuousMap.norm_coe_le_norm (w*(f-g)) x).trans hbound
  change |w x*(f x-g x)|≤L at hb
  have h : t*(w x*(f x-g x))≤L := (le_abs_self _).trans (by rwa [abs_mul,ht,one_mul])
  apply (mul_le_mul_iff_of_pos_left (hw x)).mp
  rw [mul_zero]
  nlinarith only [hnode,h]

/-- Math Workspace anchor: h-9416473c25906e6a
给定既约正分母候选，任意 D+2 递增有限节点，实际带权误差交错下界 L>0 即得 L≤E*≤E(r)，无需全局极值。 -/
theorem rd_lower_certificate {m n : ℕ} (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x)
    (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q) (hred : ReducedRationalPair p q)
    (nodes : Fin (rationalEffectiveDegree m n p q+2)→Icc a b)
    (hnodes : StrictMono (fun i => (nodes i).val)) (σ L : ℝ) (hσ : σ=1 ∨ σ= -1)
    (_hL : 0<L) (hs : ∀ i,L≤snSign σ i*(w (nodes i)*(f (nodes i)-rationalMap p q hpq.2.2 (nodes i)))) :
    L≤rdInf m n w f ∧ rdInf m n w f≤rdWeightError w f (rationalMap p q hpq.2.2) := by
  constructor
  · apply le_csInf (rd_inf_nonempty m n w f)
    rintro _ ⟨g,hg,rfl⟩
    by_contra! hlt
    have heq := rd_cross_unique p q hpq hred g hg nodes hnodes σ hσ
      (fun i => rd_weighted_sample_sign w f hw p q hpq g (nodes i) (snSign σ i) L
        (sn_sign_abs σ hσ i) (hs i) hlt.le)
    rw [heq] at hlt
    let i : Fin (rationalEffectiveDegree m n p q+2) := 0
    have h := ContinuousMap.norm_coe_le_norm (w*(f-rationalMap p q hpq.2.2)) (nodes i)
    change |w (nodes i)*(f (nodes i)-rationalMap p q hpq.2.2 (nodes i))|≤_ at h
    have ht := sn_sign_abs σ hσ i
    have hle := (hs i).trans (le_abs_self _)
    rw [abs_mul,ht,one_mul] at hle
    exact (not_le_of_gt hlt) (hle.trans h)
  · exact csInf_le (rd_inf_bdd m n w f) ⟨_,⟨p,q,hpq,rfl⟩,rfl⟩

theorem rd_sufficient_unique {m n : ℕ} (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x)
    (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q) (hred : ReducedRationalPair p q)
    (halt : ResidualAlternation (rationalEffectiveDegree m n p q) (w*(f-rationalMap p q hpq.2.2))) :
    rdBest m n w f (rationalMap p q hpq.2.2) ∧
      ∀ g ∈ RationalClass a b m n, rdWeightError w f g≤rdWeightError w f (rationalMap p q hpq.2.2) →
        g=rationalMap p q hpq.2.2 := by
  let E := rdWeightError w f (rationalMap p q hpq.2.2)
  obtain ⟨hE,nodes,hnodes,σ,hσ,heq⟩ := halt
  have hnode (i) : E≤snSign σ i*(w (nodes i)*(f (nodes i)-rationalMap p q hpq.2.2 (nodes i))) := by
    have he := heq i
    change w (nodes i)*(f (nodes i)-rationalMap p q hpq.2.2 (nodes i)) = snSign σ i*E at he
    rw [he,←mul_assoc,←pow_two,sn_sign_sq σ hσ,one_mul]
  have huniq (g : C(Icc a b,ℝ)) (hg : g ∈ RationalClass a b m n) (hge : rdWeightError w f g≤E) :
      g=rationalMap p q hpq.2.2 :=
    rd_cross_unique p q hpq hred g hg nodes hnodes σ hσ (fun i =>
      rd_weighted_sample_sign w f hw p q hpq g (nodes i) (snSign σ i) E
        (sn_sign_abs σ hσ i) (hnode i) hge)
  refine ⟨⟨⟨p,q,hpq,rfl⟩,?_⟩,huniq⟩
  intro g hg
  by_contra! hlt
  have h := huniq g hg hlt.le
  rw [h] at hlt
  exact lt_irrefl _ hlt

private theorem rd_uniform_small_descent {a b : ℝ} (hab : a<b) (r h : C(Set.Icc a b,ℝ))
    (hE : 0<‖r‖) (hs : ∀ x, |r x|=‖r‖ → 0<r x*h x) :
    ∃ η : ℝ, 0<η ∧ ∀ (x : Set.Icc a b) (t : ℝ), 0<t → t≤η → |r x-t*h x|<‖r‖ := by
  letI : Nonempty (Set.Icc a b) := ⟨⟨a,le_rfl,hab.le⟩⟩
  let E := ‖r‖
  let M := ‖h‖
  have hM : 0≤M := norm_nonneg _
  have hr (x : Set.Icc a b) : |r x|≤E := by
    simpa [E,Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r x
  have hh (x : Set.Icc a b) : |h x|≤M := by
    simpa [M,Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h x
  let g (x : Set.Icc a b) := max (E^2-(r x)^2) (r x*h x)
  have gpos (x : Set.Icc a b) : 0<g x := by
    by_cases hlt : |r x|<E
    · have habs : (r x)^2<E^2 := by
        nlinarith [sq_abs (r x),abs_nonneg (r x)]
      exact lt_of_lt_of_le (sub_pos.mpr habs) (le_max_left _ _)
    · have hEq : |r x|=E := le_antisymm (hr x) (le_of_not_gt hlt)
      exact lt_of_lt_of_le (hs x hEq) (le_max_right _ _)
  obtain ⟨x0,hx0,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set (Set.Icc a b)).Nonempty)
    (f:=g) (by
      apply Continuous.continuousOn
      dsimp [g]
      fun_prop)
  let δ := g x0
  have hδ : 0<δ := gpos x0
  have hδle (x : Set.Icc a b) : δ≤g x := hmin (Set.mem_univ x)
  let A := 2*E*M+M^2+1
  have hA : 0<A := by dsimp [A]; positivity
  let η := min 1 (δ/(2*A))
  have hη : 0<η := lt_min (by norm_num) (div_pos hδ (by positivity))
  refine ⟨η,hη,?_⟩
  intro x t ht htle
  have ht1 : t≤1 := htle.trans (min_le_left _ _)
  have htA : t*A ≤ δ/2 := by
    have hle := mul_le_mul_of_nonneg_right (htle.trans (min_le_right (1:ℝ) (δ/(2*A)))) hA.le
    change t*A≤_ at hle
    have hhA : δ/(2*A)*A=δ/2 := by field_simp
    rwa [hhA] at hle
  change |r x-t*h x| < E
  have hrsq : (r x)^2≤E^2 := by nlinarith [hr x,sq_abs (r x),abs_nonneg (r x)]
  have hhsq : (h x)^2≤M^2 := by nlinarith [hh x,sq_abs (h x),abs_nonneg (h x)]
  have hprd : -(E*M) ≤ r x*h x := by
    have habs : |r x*h x|≤E*M := by
      rw [abs_mul]
      exact mul_le_mul (hr x) (hh x) (abs_nonneg _) hE.le
    exact neg_le_of_abs_le habs
  have hMul : -2*(t*(r x*h x)) ≤ 2*(t*(E*M)) := by
    have hb := mul_le_mul_of_nonneg_left hprd ht.le
    linarith
  have hSq : t^2*(h x)^2 ≤ t*M^2 := by
    calc
      _ ≤ t^2*M^2 := mul_le_mul_of_nonneg_left hhsq (sq_nonneg t)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith : t^2≤t) (sq_nonneg M)
  have hAM : M^2≤A := by
    dsimp [A]
    have hh : 0≤E*M := mul_nonneg hE.le hM
    linarith
  have htMs : t*M^2≤δ/2 := (mul_le_mul_of_nonneg_left hAM ht.le).trans htA
  have hsq : (r x-t*h x)^2<E^2 := by
    have hcase := hδle x
    change δ≤max (E^2-(r x)^2) (r x*h x) at hcase
    rcases le_max_iff.mp hcase with hslack|hprod
    · have hpert : 2*(t*(E*M))+t*M^2 ≤ t*A := by
        dsimp [A]
        nlinarith
      nlinarith [hMul,hSq,hpert,htA,hslack]
    · have hhprod := mul_le_mul_of_nonneg_left hprod ht.le
      have his : 0<t*δ := mul_pos ht hδ
      have hts : t^2*(h x)^2≤t*(δ/2) := by
        calc
          _ ≤ t^2*M^2 := mul_le_mul_of_nonneg_left hhsq (sq_nonneg t)
          _ = t*(t*M^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htMs ht.le
      nlinarith [hhprod,hrsq,hts,his]
  have hsabs := sq_abs (r x-t*h x)
  have hnonneg := abs_nonneg (r x-t*h x)
  nlinarith



private theorem rd_lower_denominator {a b : ℝ} (hab : a<b) (q : ℝ[X]) (hq : ∀ x ∈ Icc a b, 0 < q.eval x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x ∈ Icc a b, δ≤q.eval x := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) q.continuous.continuousOn
  exact ⟨q.eval x,hq x hx,fun y hy => hmin hy⟩

theorem rd_necessary {a b : ℝ} (hab : a<b) {m n : ℕ}
    (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x) (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q)
    (hred : ReducedRationalPair p q)
    (hb : rdBest m n w f (rationalMap p q hpq.2.2))
    (hE : 0<rdWeightError w f (rationalMap p q hpq.2.2)) :
    ResidualAlternation (rationalEffectiveDegree m n p q) (w*(f-rationalMap p q hpq.2.2)) := by
  by_contra hn
  let r := w*(f-rationalMap p q hpq.2.2)
  obtain ⟨h,hd,hpos,hneg⟩ := residual_extrema_sign_separator hab r hE hn
  have hs (x : Icc a b) (hx : |r x|=‖r‖) :
      0<r x * (w*(h.toContinuousMapOn (Icc a b))) x := by
    change 0<r x*(w x*h.eval x.val)
    by_cases hsg : 0≤r x
    · rw [abs_of_nonneg hsg] at hx
      exact mul_pos (hx ▸ hE) (mul_pos (hw x) (hpos x hx))
    · rw [abs_of_neg (lt_of_not_ge hsg)] at hx
      have hneg' : r x= -‖r‖ := by linarith
      exact mul_pos_of_neg_of_neg (lt_of_not_ge hsg) (mul_neg_of_pos_of_neg (hw x) (hneg x hneg'))
  obtain ⟨η,hη,hdes⟩ := rd_uniform_small_descent hab r (w*(h.toContinuousMapOn _)) hE hs
  have hq0 : q ≠ 0 := by
    intro hz
    have h := hpq.2.2 a ⟨le_rfl,hab.le⟩
    simp [hz] at h
  obtain ⟨u,v,hu,hv,heq⟩ := rational_cross_surjective hpq.1 hpq.2.1 hq0 hred h hd
  obtain ⟨δ,hδ,hdq⟩ := rd_lower_denominator hab q hpq.2.2
  let M := ‖v.toContinuousMapOn (Icc a b)‖+1
  have hM : 0<M := by dsimp [M]; positivity
  let ε := min (δ/(2*M)) (η*(δ^2/2))
  have hε : 0<ε := lt_min (div_pos hδ (by positivity)) (by positivity)
  have hεM : ε*M≤δ/2 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left (δ/(2*M)) (η*(δ^2/2))) hM.le
    dsimp [ε]
    calc
      _ ≤ δ/(2*M)*M := hh
      _ = δ/2 := by field_simp
  have hεη : ε≤η*(δ^2/2) := min_le_right _ _
  let P := p+C ε*u
  let Q := q+C ε*v
  have hQ (x : Icc a b) : δ/2 ≤ Q.eval x.val := by
    have hvb : |v.eval x.val|≤M := by
      have hh := ContinuousMap.norm_coe_le_norm (v.toContinuousMapOn (Icc a b)) x
      change |v.eval x.val|≤‖v.toContinuousMapOn (Icc a b)‖ at hh
      linarith
    have hn := (neg_le_of_abs_le hvb)
    have hh := mul_le_mul_of_nonneg_left hn hε.le
    have hq := hdq x.val x.property
    simp [Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    linarith
  have hqp : ∀ x ∈ Icc a b, 0<Q.eval x := fun x hx => (by
    have h := hQ ⟨x,hx⟩; linarith)
  have hpair : PositiveRationalPair a b m n P Q :=
    ⟨(natDegree_add_le _ _).trans (max_le hpq.1 ((natDegree_C_mul_le _ _).trans hu)),
      (natDegree_add_le _ _).trans (max_le hpq.2.1 ((natDegree_C_mul_le _ _).trans hv)),hqp⟩
  have himpr : rdWeightError w f (rationalMap P Q hqp) < rdWeightError w f (rationalMap p q hpq.2.2) := by
    apply (ContinuousMap.norm_lt_iff _ hE).mpr
    intro x
    change |w x*(f x-rationalMap P Q hqp x)|<‖r‖
    let t := ε/(q.eval x.val*Q.eval x.val)
    have hden : δ^2/2 ≤ q.eval x.val*Q.eval x.val := by
      have h := mul_le_mul (hdq x.val x.property) (hQ x) (by positivity) (hpq.2.2 x.val x.property).le
      nlinarith
    have hdenp := mul_pos (hpq.2.2 x.val x.property) (hqp x.val x.property)
    have ht : 0<t := div_pos hε hdenp
    have htle : t≤η := (div_le_iff₀ hdenp).mpr (hεη.trans (mul_le_mul_of_nonneg_left hden hη.le))
    have hdif : rationalMap P Q hqp x-rationalMap p q hpq.2.2 x=t*h.eval x.val := by
      have he := congrArg (Polynomial.eval x.val) heq
      simp only [Polynomial.eval_sub,Polynomial.eval_mul] at he
      simp only [rationalMap_apply,P,Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,t]
      have hq := (hpq.2.2 x.val x.property).ne'
      have hQ' := (hqp x.val x.property).ne'
      simp only [Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hQ'
      field_simp
      linear_combination ε * he
    have hd' := hdes x t ht htle
    change |r x-t*(w x*h.eval x.val)|<‖r‖ at hd'
    have hrw : w x*(f x-rationalMap P Q hqp x)=r x-t*(w x*h.eval x.val) := by
      change _ = w x*(f x-rationalMap p q hpq.2.2 x)-_
      rw [show rationalMap P Q hqp x = rationalMap p q hpq.2.2 x+t*h.eval x.val by linarith only [hdif]]
      ring
    rwa [hrw]
  exact not_lt_of_ge (hb.2 _ ⟨P,Q,hpair,rfl⟩) himpr

/-- Math Workspace anchor: h-706245e5186de73a
对任意严格正连续权，正误差时既约候选在真实有理类中最佳当且仅当 D+2 个实际带权极值交错；零误差候选自然最佳。 -/
theorem rd_alternation_iff (hab : a<b) {m n : ℕ} (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x)
    (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q) (hred : ReducedRationalPair p q)
    (hE : 0<rdWeightError w f (rationalMap p q hpq.2.2)) :
    rdBest m n w f (rationalMap p q hpq.2.2) ↔
      ResidualAlternation (rationalEffectiveDegree m n p q) (w*(f-rationalMap p q hpq.2.2)) :=
  ⟨fun h => rd_necessary hab w f hw p q hpq hred h hE,
    fun h => (rd_sufficient_unique w f hw p q hpq hred h).1⟩

theorem rd_error_zero_iff (w f r : C(Icc a b,ℝ)) (hw : ∀ x,0<w x) :
    rdWeightError w f r=0 ↔ f=r := by
  constructor
  · intro h
    have h' := norm_eq_zero.mp h
    ext x
    have hy := congrArg (fun W : C(Icc a b,ℝ) => W x) h'
    change w x*(f x-r x)=0 at hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (hw x).ne')
  · rintro rfl
    simp [rdWeightError]

theorem rd_exact_best {m n : ℕ} (w f : C(Icc a b,ℝ)) (hf : f∈RationalClass a b m n) :
    rdBest m n w f f := ⟨hf,fun _ _ => by simp [rdWeightError]⟩

/-- Math Workspace anchor: h-373361da0e8b93d4
任意权、区间、次数下唯一最佳有理函数，不以表示系数身份区分。 -/
theorem rd_best_unique (hab : a<b) (m n : ℕ) (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x) :
    ∃! r : C(Icc a b,ℝ), rdBest m n w f r := by
  obtain ⟨r,hr⟩ := rd_best_exists hab m n w f hw
  refine ⟨r,hr,?_⟩
  intro g hg
  have heq : rdWeightError w f g=rdWeightError w f r := le_antisymm (hg.2 r hr.1) (hr.2 g hg.1)
  by_cases h : rdWeightError w f r=0
  · exact ((rd_error_zero_iff w f g hw).mp (heq.trans h)).symm.trans ((rd_error_zero_iff w f r hw).mp h)
  · obtain ⟨p,q,hpq,rfl⟩ := hr.1
    obtain ⟨P,Q,hPQ,hred,hmap⟩ := rational_reduce_representation hab p q hpq
    rw [←hmap] at hr h ⊢
    have halt := (rd_alternation_iff hab w f hw P Q hPQ hred
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).mp hr
    exact (rd_sufficient_unique w f hw P Q hPQ hred halt).2 g hg.1 (hg.2 _ hr.1)


def rdP : ℝ[X] := X+Polynomial.C 1
def rdQ : ℝ[X] := X+Polynomial.C 3
def rdU : ℝ[X] := X^3-Polynomial.C 3*X^2+Polynomial.C 9*X+Polynomial.C (27/2)
def rdV : ℝ[X] := Polynomial.C (81/2)

theorem rd_pq_degree : rdP.natDegree=1 ∧ rdQ.natDegree=1 := by
  exact ⟨natDegree_X_add_C 1,natDegree_X_add_C 3⟩

theorem rd_pq_reduced : ReducedRationalPair rdP rdQ := by
  right
  refine ⟨?_,Polynomial.C (-(1/2)),Polynomial.C (1/2),?_⟩
  · intro h; have hz := rd_pq_degree.1; rw [h,natDegree_zero] at hz; omega
  · apply Polynomial.funext
    intro x
    simp [rdP,rdQ]
    ring

theorem rd_qpos (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : 0<rdQ.eval x := by
  simp [rdQ]; linarith [hx.1]

/-- Math Workspace anchor: h-1e6c24bbfeab88b0
真实 P=X+1,Q=X+3 既约正分母且缺陷1、D=4、需6点；原题 x^4 的具体 U=X³−3X²+9X+27/2、V=81/2，QU−PV=X⁴，次数满足且小扰动正分母。 -/
theorem rd_ex01 :
    PositiveRationalPair 0 1 3 2 rdP rdQ ∧ ReducedRationalPair rdP rdQ ∧
    rationalDefect 3 2 rdP rdQ=1 ∧ rationalEffectiveDegree 3 2 rdP rdQ=4 ∧
    rationalEffectiveDegree 3 2 rdP rdQ+2=6 ∧
    rdU.natDegree≤3 ∧ rdV.natDegree≤2 ∧ rdQ*rdU-rdP*rdV=X^4 ∧
    ∃ η : ℝ,0<η ∧ ∀ ε : ℝ,|ε|≤η →
      PositiveRationalPair 0 1 3 2 (rdP+Polynomial.C ε*rdU) (rdQ+Polynomial.C ε*rdV) := by
  have h := rd_pq_degree
  have hpair : PositiveRationalPair 0 1 3 2 rdP rdQ := ⟨by omega,by omega,fun x hx => rd_qpos x ⟨by linarith [hx.1],hx.2⟩⟩
  have hp0 := rd_pq_reduced
  have hp : rdP≠0 := by intro h0; rw [h0,natDegree_zero] at h; omega
  have hdef : rationalDefect 3 2 rdP rdQ=1 := by simp [rationalDefect,hp,h.1,h.2]
  have hD : rationalEffectiveDegree 3 2 rdP rdQ=4 := by simp [rationalEffectiveDegree,hdef]
  have hu : rdU.natDegree≤3 := by
    unfold rdU
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_sub_le _ _).trans
        apply max_le
        · simp
        · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  have hv : rdV.natDegree≤2 := by simp [rdV]
  refine ⟨hpair,hp0,hdef,hD,by omega,hu,hv,?_,rd_perturb_positive (by norm_num) rdP rdQ rdU rdV hpair hu hv⟩
  apply Polynomial.funext
  intro x
  simp [rdP,rdQ,rdU,rdV]
  ring


theorem rd_alt_from_samples {d : ℕ} (r : C(Icc a b,ℝ)) (E : ℝ) (hE : 0<E)
    (nodes : Fin (d+2)→Icc a b) (hmono : StrictMono (fun i => (nodes i).val))
    (hbound : ∀ x, |r x|≤E) (hs : ∀ i, r (nodes i)=(-1:ℝ)^i.val*E) :
    ‖r‖=E ∧ ResidualAlternation d r := by
  have he : ‖r‖=E := by
    apply le_antisymm ((ContinuousMap.norm_le _ hE.le).mpr hbound)
    have h := ContinuousMap.norm_coe_le_norm r (nodes 0)
    rw [Real.norm_eq_abs,hs 0] at h
    simpa [abs_of_pos hE] using h
  exact ⟨he,by refine ⟨by rwa [he],nodes,hmono,1,Or.inl rfl,?_⟩; intro i; rw [he,one_mul]; exact hs i⟩

def rdAbs : C(Icc (-1:ℝ) 1,ℝ) := ⟨fun x => |x.val|, continuous_subtype_val.abs⟩
def rdConst {a b : ℝ} (c : ℝ) : C(Icc a b,ℝ) := ContinuousMap.const _ c

theorem rd_const_pair {m n : ℕ} (c : ℝ) : PositiveRationalPair a b m n (Polynomial.C c) 1 :=
  ⟨by simp,by simp,by simp⟩

theorem rd_const_map {m n : ℕ} (c : ℝ) :
    rationalMap (Polynomial.C c) 1 (rd_const_pair (a:=a) (b:=b) (m:=m) (n:=n) c).2.2 = rdConst c := by
  ext x
  simp [rdConst]

theorem rd_half_reduced : ReducedRationalPair (Polynomial.C (1/2:ℝ)) 1 :=
  Or.inr ⟨C_ne_zero.mpr (by norm_num),isCoprime_one_right⟩

theorem rd_half_defect :
    rationalDefect 1 1 (Polynomial.C (1/2:ℝ)) 1=1 ∧
    rationalEffectiveDegree 1 1 (Polynomial.C (1/2:ℝ)) 1=1 := by
  simp [rationalDefect,rationalEffectiveDegree]

theorem rd_three_mono : StrictMono (fun i => (snThreeNodes i).val) := sn_three_mono

theorem rd_abs_const_error (c : ℝ) (hc : 0<c) :
    rdWeightError 1 rdAbs (rdConst c)=max c |1-c| ∧
    rdWeightError 1 rdAbs (rdConst c)=1/2+|c-1/2| := by
  have hM : 0≤max c |1-c| := hc.le.trans (le_max_left _ _)
  have he : rdWeightError 1 rdAbs (rdConst c)=max c |1-c| := by
    unfold rdWeightError
    rw [one_mul]
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ hM).mpr
      intro x
      change abs (|x.val|-c)≤_
      have hx : |x.val|≤1 := abs_le.mpr x.property
      apply abs_le.mpr
      constructor
      · have h : c≤max c |1-c| := le_max_left _ _
        linarith [abs_nonneg x.val]
      · have h := (le_abs_self (1-c)).trans (le_max_right c |1-c|)
        linarith
    · apply max_le
      · have h := ContinuousMap.norm_coe_le_norm (rdAbs-rdConst c) (⟨0,by norm_num⟩ : Icc (-1:ℝ) 1)
        simpa [rdAbs,rdConst,abs_of_pos hc] using h
      · have h := ContinuousMap.norm_coe_le_norm (rdAbs-rdConst c) (⟨1,by norm_num⟩ : Icc (-1:ℝ) 1)
        simpa [rdAbs,rdConst] using h
  refine ⟨he,he.trans ?_⟩
  rcases le_or_gt c (1/2) with h|h
  · rw [abs_of_nonneg (by linarith : 0≤1-c),max_eq_right (by linarith),abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith : 0≤c-1/2),max_eq_left]
    · ring
    · apply abs_le.mpr; constructor <;> linarith

/-- Math Workspace anchor: h-81603b812adb2173
真实 |x| 于 [-1,1]，类型(1,1) 唯一最优常函数 1/2、最优误差1/2，三点误差 1/2,−1/2,1/2；c>0 时 E(c)=max(c,|1−c|)=1/2+|c−1/2|。 -/
theorem rd_ex02 :
    rdBest 1 1 1 rdAbs (rdConst (1/2)) ∧
    rdInf 1 1 1 rdAbs=1/2 ∧ (∀ g, rdBest 1 1 1 rdAbs g → g=rdConst (1/2)) ∧
    (∀ i : Fin 3, rdAbs (snThreeNodes i)-rdConst (a:=(-1)) (b:=1) (1/2) (snThreeNodes i)=(-1:ℝ)^i.val/2) ∧
    (∀ c : ℝ, 0<c → rdWeightError 1 rdAbs (rdConst c)=max c |1-c| ∧
      rdWeightError 1 rdAbs (rdConst c)=1/2+|c-1/2|) := by
  let r : C(Icc (-1:ℝ) 1,ℝ) := rdConst (1/2)
  have hs (i : Fin 3) : rdAbs (snThreeNodes i)-r (snThreeNodes i)=(-1:ℝ)^i.val/2 := by
    fin_cases i <;> norm_num [rdAbs,r,rdConst,snThreeNodes,snThree]
  have hE : rdWeightError 1 rdAbs r=1/2 := by
    have hh := (rd_abs_const_error (1/2) (by norm_num)).2
    norm_num at hh; exact hh
  have halt : ResidualAlternation 1 ((1:C(Icc (-1:ℝ) 1,ℝ))*(rdAbs-r)) := by
    have he : ‖(1:C(Icc (-1:ℝ) 1,ℝ))*(rdAbs-r)‖=1/2 := hE
    refine ⟨by rw [he]; norm_num,snThreeNodes,rd_three_mono,1,Or.inl rfl,?_⟩
    intro i
    rw [he,one_mul,one_mul,ContinuousMap.sub_apply,hs]; ring
  let hpq := rd_const_pair (a:=(-1)) (b:=1) (m:=1) (n:=1) (1/2)
  have hmap : rationalMap (Polynomial.C (1/2:ℝ)) 1 hpq.2.2=r := rd_const_map (m:=1) (n:=1) _
  have h := rd_sufficient_unique 1 rdAbs (by intro x; simp) (Polynomial.C (1/2)) 1 hpq rd_half_reduced
    (by rw [rd_half_defect.2,hmap]; exact halt)
  rw [hmap] at h
  exact ⟨h.1,(rd_best_inf _ _ _ _ _ h.1).symm.trans hE,fun g hg => h.2 g hg.1 (hg.2 _ h.1.1),hs,rd_abs_const_error⟩

def rdT4 : C(Icc (-1:ℝ) 1,ℝ) := (Polynomial.C 8*X^4-Polynomial.C 8*X^2+1 : ℝ[X]).toContinuousMapOn _
theorem rd_t4_apply (x : Icc (-1:ℝ) 1) : rdT4 x=8*x.val^4-8*x.val^2+1 := by simp [rdT4]
theorem rd_t4_bound (x : Icc (-1:ℝ) 1) : |rdT4 x|≤1 := by
  rw [rd_t4_apply,abs_le]
  have h : x.val^2≤1 := by nlinarith [x.property.1,x.property.2,mul_nonneg (show 0≤1-x.val by linarith [x.property.2]) (show 0≤1+x.val by linarith [x.property.1])]
  constructor
  · nlinarith [sq_nonneg (2*x.val^2-1)]
  · nlinarith [mul_nonneg (sq_nonneg x.val) (sub_nonneg.mpr h)]

def rdFive (i : Fin 5) : ℝ := ![-1,-(Real.sqrt 2)⁻¹,0,(Real.sqrt 2)⁻¹,1] i

theorem rd_sqrt_inv_bounds : 0<(Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹<1 ∧ ((Real.sqrt 2)⁻¹)^2=1/2 := by
  have h2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have h : 1<Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  exact ⟨by positivity, (inv_lt_one₀ (by positivity)).mpr h, by rw [inv_pow,h2]; norm_num⟩

def rdFiveNodes (i : Fin 5) : Icc (-1:ℝ) 1 := ⟨rdFive i, by
  obtain ⟨hp,hl,h2⟩ := rd_sqrt_inv_bounds
  fin_cases i
  · norm_num [rdFive]
  · change -(1:ℝ)≤-(Real.sqrt 2)⁻¹ ∧ -(Real.sqrt 2)⁻¹≤1
    constructor <;> linarith
  · norm_num [rdFive]
  · change -(1:ℝ)≤(Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹≤1
    constructor <;> linarith
  · norm_num [rdFive]⟩

theorem rd_five_mono : StrictMono (fun i => (rdFiveNodes i).val) := by
  obtain ⟨hp,hl,_⟩ := rd_sqrt_inv_bounds
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals norm_num [rdFiveNodes,rdFive] <;> linarith

theorem rd_t4_nodes (i : Fin 5) : rdT4 (rdFiveNodes i)=(-1:ℝ)^i.val := by
  have h := rd_sqrt_inv_bounds.2.2
  have h4 : ((Real.sqrt 2)⁻¹)^4=1/4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,h]; norm_num
  have h4' : (Real.sqrt 2^4)⁻¹=1/4 := by rw [←inv_pow]; exact h4
  rw [rd_t4_apply]
  fin_cases i <;> norm_num [rdFiveNodes,rdFive,h4']


def rdR : C(Icc (-1:ℝ) 1,ℝ) := rationalMap rdP rdQ rd_qpos
def rdF4 : C(Icc (-1:ℝ) 1,ℝ) := rdR+(1/10:ℝ)•rdT4

/-- Math Workspace anchor: h-15cdfd598a74bda6
真实 r=(X+1)/(X+3)，f=r+(8x⁴−8x²+1)/10，类型(2,2) 缺陷1、D=3，五个精确节点 −1,−1/√2,0,1/√2,1 交错，唯一最佳误差1/10。 -/
theorem rd_ex03 :
    rationalDefect 2 2 rdP rdQ=1 ∧ rationalEffectiveDegree 2 2 rdP rdQ=3 ∧
    rdBest 2 2 1 rdF4 rdR ∧ rdInf 2 2 1 rdF4=1/10 ∧
    (∀ g,rdBest 2 2 1 rdF4 g → g=rdR) ∧
    (∀ i : Fin 5, rdF4 (rdFiveNodes i)-rdR (rdFiveNodes i)=(-1:ℝ)^i.val/10) := by
  have hp0 : rdP≠0 := by intro h; have hh := rd_pq_degree.1; rw [h,natDegree_zero] at hh; omega
  have hd : rationalDefect 2 2 rdP rdQ=1 := by simp [rationalDefect,hp0,rd_pq_degree.1,rd_pq_degree.2]
  have hD : rationalEffectiveDegree 2 2 rdP rdQ=3 := by simp [rationalEffectiveDegree,hd]
  have hpq : PositiveRationalPair (-1) 1 2 2 rdP rdQ := ⟨by rw [rd_pq_degree.1]; norm_num,by rw [rd_pq_degree.2]; norm_num,rd_qpos⟩
  let r : C(Icc (-1:ℝ) 1,ℝ) := (1:C(Icc (-1:ℝ) 1,ℝ))*(rdF4-rdR)
  have hr (x : Icc (-1:ℝ) 1) : r x=rdT4 x/10 := by simp [r,rdF4]; ring
  have h := rd_alt_from_samples r (1/10) (by norm_num) rdFiveNodes rd_five_mono
    (fun x => by rw [hr,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]; linarith [rd_t4_bound x])
    (fun i => by rw [hr,rd_t4_nodes]; ring)
  have ha := rd_sufficient_unique 1 rdF4 (by intro x; simp) rdP rdQ hpq rd_pq_reduced
    (by rw [hD]; exact h.2)
  exact ⟨hd,hD,ha.1,(rd_best_inf _ _ _ _ _ ha.1).symm.trans h.1,
    fun g hg => ha.2 g hg.1 (hg.2 _ ha.1.1),fun i => by
      have hh := hr (rdFiveNodes i); change 1*(rdF4 (rdFiveNodes i)-rdR (rdFiveNodes i))=_ at hh
      rw [one_mul,rd_t4_nodes] at hh; exact hh⟩

def rdT2 : C(Icc (-1:ℝ) 1,ℝ) := (Polynomial.C 2*X^2-1 : ℝ[X]).toContinuousMapOn _
theorem rd_t2_apply (x : Icc (-1:ℝ) 1) : rdT2 x=2*x.val^2-1 := by simp [rdT2]
theorem rd_t2_bound (x : Icc (-1:ℝ) 1) : |rdT2 x|≤1 := by
  rw [rd_t2_apply,abs_le]
  constructor <;> nlinarith [sq_nonneg x.val,mul_nonneg (show 0≤1-x.val by linarith [x.property.2]) (show 0≤1+x.val by linarith [x.property.1])]
theorem rd_t2_nodes (i : Fin 3) : rdT2 (snThreeNodes i)=(-1:ℝ)^i.val := by
  rw [rd_t2_apply]
  fin_cases i <;> norm_num [snThreeNodes,snThree]

/-- Math Workspace anchor: h-641569416f8615dc
真实 f=2x²−1，[-1,1] 类型(1,5)，零函数缺陷5、D=1，三个交错点足够，不是八个；真实最优误差1且零函数唯一。 -/
theorem rd_ex04 :
    rationalDefect 1 5 0 1=5 ∧ rationalEffectiveDegree 1 5 0 1=1 ∧
    rationalEffectiveDegree 1 5 0 1+2=3 ∧
    rdBest 1 5 1 rdT2 0 ∧ rdInf 1 5 1 rdT2=1 ∧
    (∀ g,rdBest 1 5 1 rdT2 g → g=0) ∧ (∀ i : Fin 3,rdT2 (snThreeNodes i)=(-1:ℝ)^i.val) := by
  have hpq : PositiveRationalPair (-1) 1 1 5 0 1 := ⟨by simp,by simp,by simp⟩
  have hmap : rationalMap 0 1 hpq.2.2 = (0:C(Icc (-1:ℝ) 1,ℝ)) := by ext x; simp
  have h := rd_alt_from_samples rdT2 1 (by norm_num) snThreeNodes rd_three_mono rd_t2_bound
    (fun i => by rw [rd_t2_nodes,mul_one])
  have ha := rd_sufficient_unique 1 rdT2 (by intro x; simp) 0 1 hpq (Or.inl ⟨rfl,rfl⟩)
    (by rw [hmap,rational_effective_degree_zero,sub_zero,one_mul]; exact h.2)
  rw [hmap] at ha
  refine ⟨by simp [rationalDefect],by simp [rational_effective_degree_zero],by simp [rational_effective_degree_zero],
    ha.1,(rd_best_inf _ _ _ _ _ ha.1).symm.trans ?_,fun g hg => ha.2 g hg.1 (hg.2 _ ha.1.1),rd_t2_nodes⟩
  simpa [rdWeightError] using h.1

def rdGridT2 : C(Icc (0:ℝ) 1,ℝ) := (Polynomial.C 8*X^2-Polynomial.C 8*X+1 : ℝ[X]).toContinuousMapOn _
def rdGridW : C(Icc (0:ℝ) 1,ℝ) := ((1+X):ℝ[X]).toContinuousMapOn _
theorem rd_grid_w_pos (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 0<((1+X):ℝ[X]).eval x := by
  simp; linarith [hx.1]
def rdGridF : C(Icc (0:ℝ) 1,ℝ) := rdConst (1/2)+
    rationalMap (Polynomial.C 8*X^2-Polynomial.C 8*X+1) (1+X) rd_grid_w_pos

theorem rd_grid_residual (x : Icc (0:ℝ) 1) :
    rdGridW x*(rdGridF x-rdConst (a:=0) (b:=1) (1/2) x)=rdGridT2 x := by
  have h : (1:ℝ)+x.val≠0 := by linarith [x.property.1]
  simp [rdGridW,rdGridF,rdGridT2,rdConst]
  field_simp
theorem rd_grid_t2_bound (x : Icc (0:ℝ) 1) : |rdGridT2 x|≤1 := by
  let y : Icc (-1:ℝ) 1 := ⟨2*x.val-1,by constructor <;> linarith [x.property.1,x.property.2]⟩
  have h : rdGridT2 x=rdT2 y := by simp [rdGridT2,rdT2,y]; ring
  rw [h]; exact rd_t2_bound y
def rdGridNodes (i : Fin 3) : Icc (0:ℝ) 1 :=
  ⟨(i.val:ℝ)/2,by fin_cases i <;> norm_num⟩
theorem rd_grid_nodes_mono : StrictMono (fun i => (rdGridNodes i).val) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [rdGridNodes] at *
theorem rd_grid_t2_nodes (i : Fin 3) : rdGridT2 (rdGridNodes i)=(-1:ℝ)^i.val := by
  fin_cases i <;> norm_num [rdGridT2,rdGridNodes]

/-- Math Workspace anchor: h-e772504be3acef17
真实权 w=1+x、f=1/2+(8x²−8x+1)/(1+x)，[0,1] 类型(1,1) 唯一最优常函数1/2，带权误差1，节点0,1/2,1误差1,−1,1。 -/
theorem rd_ex05 :
    rdBest 1 1 rdGridW rdGridF (rdConst (1/2)) ∧ rdInf 1 1 rdGridW rdGridF=1 ∧
    (∀ g,rdBest 1 1 rdGridW rdGridF g → g=rdConst (1/2)) ∧
    (∀ i : Fin 3,rdGridW (rdGridNodes i)*(rdGridF (rdGridNodes i)-rdConst (a:=0) (b:=1) (1/2) (rdGridNodes i))=(-1:ℝ)^i.val) := by
  have hw (x : Icc (0:ℝ) 1) : 0<rdGridW x := rd_grid_w_pos x.val x.property
  have hr : rdGridW*(rdGridF-rdConst (1/2))=rdGridT2 := by ext x; exact rd_grid_residual x
  have h := rd_alt_from_samples rdGridT2 1 (by norm_num) rdGridNodes rd_grid_nodes_mono rd_grid_t2_bound
    (fun i => by rw [rd_grid_t2_nodes,mul_one])
  let hpq := rd_const_pair (a:=0) (b:=1) (m:=1) (n:=1) (1/2)
  have hmap : rationalMap (Polynomial.C (1/2:ℝ)) 1 hpq.2.2=rdConst (a:=0) (b:=1) (1/2) := rd_const_map (m:=1) (n:=1) _
  have hbest := rd_sufficient_unique rdGridW rdGridF hw (Polynomial.C (1/2)) 1 hpq rd_half_reduced
    (by rw [rd_half_defect.2,hmap,hr]; exact h.2)
  rw [hmap] at hbest
  exact ⟨hbest.1,(rd_best_inf _ _ _ _ _ hbest.1).symm.trans (by rw [rdWeightError,hr]; exact h.1),
    fun g hg => hbest.2 g hg.1 (hg.2 _ hbest.1.1),fun i => (rd_grid_residual _).trans (rd_grid_t2_nodes i)⟩

end
end MathLibrary.ApproximationTheory
