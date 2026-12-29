import MathLibrary.ApproximationTheory.StrongUnicity
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter ContinuousMap
open scoped Polynomial BigOperators Topology
noncomputable section
variable {a b : ℝ} {n : ℕ}

def rmReference (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ) : Prop :=
  StrictMono (fun i=>(x i).val) ∧ (σ=1 ∨ σ= -1) ∧ p.natDegree ≤ n ∧
    ∀ i,f (x i)-p.eval (x i).val=snSign σ i*δ

theorem rm_signed_samples (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) : ∀ i,snSign σ i*(f (x i)-p.eval (x i).val)=δ := by
  intro i
  rw [h.2.2.2,←mul_assoc,←pow_two,sn_sign_sq σ h.2.1 i,one_mul]

theorem rm_sum_delta (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) : snL x σ f=δ := by
  rw [←sn_L_residual x h.1 σ f p h.2.2.1,sn_L_eval]
  change (∑ i,snWeight (fun j=>(x j).val) i*snSign σ i*(f (x i)-p.eval (x i).val))=δ
  simp_rw [mul_assoc,rm_signed_samples f x σ p δ h]
  rw [←Finset.sum_mul,sn_weight_sum _ h.1.injective,one_mul]

def rmData (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ δ : ℝ) (i : Fin (n+2)) : ℝ :=
  f (x i)-snSign σ i*δ

def rmPoly (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) : ℝ[X] :=
  Lagrange.interpolate (Finset.univ.erase (Fin.last (n+1))) (fun i=>(x i).val) (rmData f x σ (snL x σ f))

theorem rm_poly_card : ((Finset.univ : Finset (Fin (n+2))).erase (Fin.last (n+1))).card=n+1 := by simp

theorem rm_poly_degree (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ)
    (hx : StrictMono (fun i=>(x i).val)) : (rmPoly f x σ).natDegree ≤ n := by
  have h:=Lagrange.degree_interpolate_lt (s:=Finset.univ.erase (Fin.last (n+1)))
    (rmData f x σ (snL x σ f)) hx.injective.injOn
  rw [rm_poly_card] at h
  by_cases hz:rmPoly f x σ=0
  · simp [hz]
  change (rmPoly f x σ).degree < ((n+1:ℕ):WithBot ℕ) at h
  rw [degree_eq_natDegree hz] at h
  exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp h)

theorem rm_poly_old_node (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ)
    (hx : StrictMono (fun i=>(x i).val)) (i : Fin (n+2)) (hi : i≠Fin.last (n+1)) :
    (rmPoly f x σ).eval (x i).val=rmData f x σ (snL x σ f) i :=
  Lagrange.eval_interpolate_at_node _ hx.injective.injOn (by simp [hi])

theorem rm_poly_reference (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ)
    (hx : StrictMono (fun i=>(x i).val)) (hσ : σ=1 ∨ σ= -1) :
    rmReference f x σ (rmPoly f x σ) (snL x σ f) := by
  let p:=rmPoly f x σ
  let δ:=snL x σ f
  let v:=fun i=>(x i).val
  have hp := rm_poly_degree f x σ hx
  have hr : ∀ i≠Fin.last (n+1), f (x i)-p.eval (v i)=snSign σ i*δ := by
    intro i hi
    rw [rm_poly_old_node f x σ hx i hi,rmData]
    dsimp [δ]; ring
  refine ⟨hx,hσ,hp,?_⟩
  let i₀ := Fin.last (n+1)
  have hsum : (∑ i,snWeight v i*(snSign σ i*(f (x i)-p.eval (v i))-δ))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,sn_weight_sum v hx.injective,one_mul]
    have hh:=sn_L_residual x hx σ f p hp
    rw [sn_L_eval] at hh
    change (∑ i,snWeight v i*snSign σ i*(f (x i)-p.eval (v i)))=δ at hh
    simp_rw [mul_assoc,mul_sub,Finset.sum_sub_distrib] at hh
    rw [hh,sub_self]
  rw [Finset.sum_eq_single i₀ (fun i _ hi=>by rw [hr i hi,←mul_assoc,←pow_two,sn_sign_sq σ hσ i,one_mul,sub_self,mul_zero]) (by simp)] at hsum
  have hδ : snSign σ i₀*(f (x i₀)-p.eval (v i₀))=δ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left (sn_weight_pos v hx.injective i₀).ne')
  intro i
  by_cases hi:i=i₀
  · subst i
    calc
      _ = (snSign σ i₀)^2*(f (x i₀)-p.eval (v i₀)) := by rw [sn_sign_sq σ hσ i₀,one_mul]
      _ = snSign σ i₀*δ := by rw [pow_two,mul_assoc,hδ]
  · exact hr i hi

/-- Math Workspace anchor: h-a382ff32577c727f
任意真实严格递增 n+2 个区间节点及任意指定交错符号的参考方程，存在唯一低阶实际多项式和幅度 δ=L(f)；若 δ<0 翻转全部符号、同一多项式保留。 -/
theorem rm_reference_unique (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) : δ=snL x σ f ∧ p=rmPoly f x σ := by
  have hδ := (rm_sum_delta f x σ p δ h).symm
  refine ⟨hδ,?_⟩
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ.erase (Fin.last (n+1))) h.1.injective.injOn
  · rw [rm_poly_card]; exact (degree_le_of_natDegree_le h.2.2.1).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  · rw [rm_poly_card]; exact (degree_le_of_natDegree_le (rm_poly_degree f x σ h.1)).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  · intro i hi
    rw [rm_poly_old_node f x σ h.1 i (Finset.mem_erase.mp hi).1,rmData,←hδ]
    linarith [h.2.2.2 i]

theorem rm_sign_neg (σ : ℝ) (i : Fin (n+2)) : snSign (-σ) i= -snSign σ i := by simp [snSign]

theorem rm_reference_flip (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) : rmReference f x (-σ) p (-δ) := by
  refine ⟨h.1,?_,h.2.2.1,?_⟩
  · rcases h.2.1 with h1|h1 <;> rw [h1] <;> norm_num
  · intro i; rw [rm_sign_neg,neg_mul_neg,h.2.2.2]

theorem rm_reference_nonneg (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b)
    (hx : StrictMono (fun i=>(x i).val)) :
    ∃ σ p δ,rmReference f x σ p δ ∧ 0 ≤ δ := by
  by_cases h:0 ≤ snL x 1 f
  · exact ⟨1,rmPoly f x 1,snL x 1 f,rm_poly_reference f x 1 hx (Or.inl rfl),h⟩
  · exact ⟨-1,rmPoly f x 1,-snL x 1 f,rm_reference_flip f x 1 _ _ (rm_poly_reference f x 1 hx (Or.inl rfl)),by linarith⟩

theorem rm_reference_bounds (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) : δ ≤ best_error a b n f ∧ best_error a b n f ≤ intervalError f p := by
  refine ⟨?_,?_⟩
  · rw [←rm_sum_delta f x σ p δ h]; exact (le_abs_self _).trans (sn_L_lower x h.1 σ h.2.1 f)
  · obtain ⟨q,hq,he,hm⟩:=best_polynomial a b n f
    rw [←he]; exact hm p h.2.2.1

theorem rm_stop (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) (hU : intervalError f p=δ) : IsBestPolynomial n f p := by
  refine ⟨h.2.2.1,?_⟩
  intro q hq
  obtain ⟨r,hr,he,hm⟩:=best_polynomial a b n f
  rw [hU]
  exact (rm_reference_bounds f x σ p δ h).1.trans (he ▸ hm q hq)

def rmInterpolation (f : C(Icc a b,ℝ)) (x : Fin (n+1)→Icc a b) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i=>(x i).val) (fun i=>f (x i))

theorem rm_interpolation_degree (f : C(Icc a b,ℝ)) (x : Fin (n+1)→Icc a b)
    (hx : Function.Injective x) : (rmInterpolation f x).natDegree ≤ n := by
  have hi : Function.Injective (fun i=>(x i).val) := fun i j h=>hx (Subtype.ext h)
  have hh:=Lagrange.degree_interpolate_lt (s:=Finset.univ) (fun i=>f (x i)) hi.injOn
  rw [Finset.card_univ,Fintype.card_fin] at hh
  by_cases hz:rmInterpolation f x=0
  · simp [hz]
  change (rmInterpolation f x).degree < ((n+1:ℕ):WithBot ℕ) at hh
  rw [degree_eq_natDegree hz] at hh
  exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hh)

theorem rm_interpolation_node (f : C(Icc a b,ℝ)) (x : Fin (n+1)→Icc a b)
    (hx : Function.Injective x) (i : Fin (n+1)) : (rmInterpolation f x).eval (x i).val=f (x i) := by
  have hi : Function.Injective (fun i=>(x i).val) := fun i j h=>hx (Subtype.ext h)
  exact Lagrange.eval_interpolate_at_node _ hi.injOn (Finset.mem_univ i)

theorem rm_polynomial_exact (f : C(Icc a b,ℝ)) (x : Fin (n+1)→Icc a b) (hx : Function.Injective x)
    (q : ℝ[X]) (hq : q.natDegree ≤ n) (hf : f=q.toContinuousMapOn (Icc a b)) :
    rmInterpolation f x=q ∧ intervalError f (rmInterpolation f x)=0 ∧ best_error a b n f=0 := by
  have hi : Function.Injective (fun i=>(x i).val) := fun i j h=>hx (Subtype.ext h)
  have hcard : ∀ p : ℝ[X],p.natDegree ≤ n→p.degree < ((Finset.univ : Finset (Fin (n+1))).card:ℕ) := by
    intro p hp
    rw [Finset.card_univ,Fintype.card_fin]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  have hh : rmInterpolation f x=q := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hi.injOn
      (hcard _ (rm_interpolation_degree f x hx)) (hcard q hq)
    intro i _
    rw [rm_interpolation_node f x hx,hf]
    rfl
  refine ⟨hh,?_,?_⟩
  · rw [hh,intervalError,hf,sub_self,norm_zero]
  · obtain ⟨p,hp,he,hm⟩:=best_polynomial a b n f
    have hh:=hm q hq
    rw [he,hf,sub_self,norm_zero] at hh
    rw [←hf] at hh
    exact le_antisymm hh (best_error_bounds a b n f).1

theorem rm_new_node (f : C(Icc a b,ℝ)) (x : Fin (n+1)→Icc a b)
    (hx : Function.Injective x) (hf : ∀ q : ℝ[X],q.natDegree ≤ n→f≠q.toContinuousMapOn (Icc a b)) :
    ∃ t : Icc a b,t∉Set.range x ∧ f t≠(rmInterpolation f x).eval t.val := by
  have he := hf (rmInterpolation f x) (rm_interpolation_degree f x hx)
  obtain ⟨t,ht⟩ : ∃ t : Icc a b,f t≠(rmInterpolation f x).eval t.val := by
    by_contra! h
    exact he (ContinuousMap.ext h)
  refine ⟨t,?_,ht⟩
  rintro ⟨j,rfl⟩
  exact ht (rm_interpolation_node f x hx j).symm

/-- Math Workspace anchor: h-147d34aa5f5f805c
任意起始 n+1 个不同区间点上真实插值，若目标非该阶多项式，则存在外部真实新点 t 使 f(t)≠p₀(t)；实际插入并重新排序后的 n+2 点存在正参考幅度与真实低阶参考解。 -/
theorem rm_initial_add (f : C(Icc a b,ℝ)) (x : Fin (n+1)→Icc a b)
    (hx : Function.Injective x) (t : Icc a b) (ht : t∉Set.range x)
    (he : f t≠(rmInterpolation f x).eval t.val) :
    ∃ y : Fin (n+2)→Icc a b,Set.range y=insert t (Set.range x) ∧
      ∃ σ p δ,rmReference f y σ p δ ∧ 0 < δ := by
  classical
  let S := Finset.univ.image x
  have hS : S.card=n+1 := by simp [S,Finset.card_image_of_injective _ hx]
  have htS : t∉S := by simpa [S] using ht
  let T := insert t S
  have hT : T.card=n+2 := by simp [T,Finset.card_insert_of_notMem htS,hS]
  let y : Fin (n+2)→Icc a b := T.orderEmbOfFin hT
  have hy : StrictMono (fun i=>(y i).val) := (T.orderEmbOfFin hT).strictMono
  have hyr : Set.range y=insert t (Set.range x) := by
    rw [Finset.range_orderEmbOfFin]; simp [T,S]
  have htY : t∈Set.range y := by rw [hyr]; exact Set.mem_insert _ _
  obtain ⟨j,hj⟩ := htY
  have hdiff : ∀ i≠j, f (y i)-(rmInterpolation f x).eval (y i).val=0 := by
    intro i hi
    have hm : y i∈Set.range y := ⟨i,rfl⟩
    rw [hyr] at hm
    rcases Set.mem_insert_iff.mp hm with h|⟨k,hk⟩
    · exact False.elim (hi ((T.orderEmbOfFin hT).injective (h.trans hj.symm)))
    · rw [←hk,rm_interpolation_node f x hx,sub_self]
  have hL : snL y 1 f≠0 := by
    rw [←sn_L_residual y hy 1 f (rmInterpolation f x) (rm_interpolation_degree f x hx),sn_L_eval]
    change (∑ i,snWeight (fun k=>(y k).val) i*snSign 1 i*(f (y i)-(rmInterpolation f x).eval (y i).val))≠0
    rw [Finset.sum_eq_single j (fun i _ hi=>by rw [hdiff i hi,mul_zero]) (by simp)]
    rw [hj]
    apply mul_ne_zero
    · exact mul_ne_zero (sn_weight_pos _ hy.injective j).ne' (by simp [snSign])
    · exact sub_ne_zero.mpr he
  refine ⟨y,hyr,?_⟩
  by_cases hp:0 < snL y 1 f
  · exact ⟨1,rmPoly f y 1,snL y 1 f,rm_poly_reference f y 1 hy (Or.inl rfl),hp⟩
  · have hn : 0< -snL y 1 f := by linarith [lt_of_le_of_ne (le_of_not_gt hp) hL]
    exact ⟨-1,rmPoly f y 1,-snL y 1 f,rm_reference_flip f y 1 _ _ (rm_poly_reference f y 1 hy (Or.inl rfl)),hn⟩

def rmInitialNodes (hab : a < b) (i : Fin (n+1)) : Icc a b := ⟨a+(b-a)*(i.val:ℝ)/(n+1:ℝ),by
  have hi : (i.val:ℝ) ≤ (n+1:ℝ) := by exact_mod_cast (show i.val ≤ n+1 by omega)
  refine ⟨?_,?_⟩
  · have : 0 ≤ (b-a)*(i.val:ℝ)/(n+1:ℝ) := div_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (by positivity)) (by positivity)
    linarith
  · have hh : (b-a)*(i.val:ℝ)/(n+1:ℝ) ≤ b-a := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hab.le)])
    linarith⟩

theorem rm_initial_nodes_inj (hab : a < b) : Function.Injective (rmInitialNodes (n:=n) hab) := by
  intro i j h
  have hv := congrArg Subtype.val h
  change a+(b-a)*(i.val:ℝ)/(n+1:ℝ)=a+(b-a)*(j.val:ℝ)/(n+1:ℝ) at hv
  have he : (i.val:ℝ)=(j.val:ℝ) := by
    field_simp at hv
    nlinarith [mul_eq_mul_left_iff.mp (show (b-a)*(i.val:ℝ)=(b-a)*(j.val:ℝ) by nlinarith)]
  exact Fin.ext (by exact_mod_cast he)

/-- Math Workspace anchor: h-ba33c1402ec5cf84
非退化实区间中 f 非 P_n 的元素时存在真实正初始参考集；若 f 已属于 P_n，任意 n+1 点真实插值重建该多项式，最佳误差零。 -/
theorem rm_initial_exists (hab : a < b) (f : C(Icc a b,ℝ))
    (hf : ∀ q : ℝ[X],q.natDegree ≤ n→f≠q.toContinuousMapOn (Icc a b)) :
    ∃ y : Fin (n+2)→Icc a b,∃ σ p δ,rmReference f y σ p δ ∧ 0 < δ := by
  let x:=rmInitialNodes (n:=n) hab
  have hx:=rm_initial_nodes_inj (n:=n) hab
  obtain ⟨t,ht,he⟩:=rm_new_node f x hx hf
  obtain ⟨y,_,σ,p,δ,hr,hδ⟩:=rm_initial_add f x hx t ht he
  exact ⟨y,σ,p,δ,hr,hδ⟩

theorem rm_interval_max (hab : a ≤ b) (f : C(Icc a b,ℝ)) (p : ℝ[X]) :
    ∃ t : Icc a b,|f t-p.eval t.val|=intervalError f p := by
  let g := f-p.toContinuousMapOn (Icc a b)
  haveI : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  obtain ⟨t,_,hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.norm.continuousOn
  have hnorm : ‖g‖=‖g t‖ := le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg (g t))).mpr (fun x=>hm (Set.mem_univ x)))
    (g.norm_coe_le_norm t)
  refine ⟨t,?_⟩
  change |g t|=‖g‖
  exact hnorm.symm

theorem rm_peak_new (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) (hd : 0 ≤ δ) (t : Icc a b) (ht : δ < |f t-p.eval t.val|) : t∉Set.range x := by
  rintro ⟨i,rfl⟩
  rw [h.2.2.2 i,abs_mul,sn_sign_abs _ h.2.1,one_mul,abs_of_nonneg hd] at ht
  exact (lt_irrefl δ) ht

/-- Math Workspace anchor: h-7b352691c68c1c88
任意新参考集及真实新峰幅值 A（取 A=U 即原式），新幅度 δ’恰 δ+w’_t(A−δ)；若 A>δ，则严格增加且不大于真实最佳误差。每次取全局峰都能真实执行交换，或当前解已经最佳。 -/
theorem rm_gain (f : C(Icc a b,ℝ)) (y : Fin (n+2)→Icc a b) (σ : ℝ) (p p' : ℝ[X]) (δ δ' A : ℝ)
    (h : rmReference f y σ p' δ') (hp : p.natDegree ≤ n) (j : Fin (n+2))
    (ht : snSign σ j*(f (y j)-p.eval (y j).val)=A)
    (hkeep : ∀ i≠j,snSign σ i*(f (y i)-p.eval (y i).val)=δ) :
    δ'=δ+snWeight (fun i=>(y i).val) j*(A-δ) := by
  let v:=fun i=>(y i).val
  have hL:=rm_sum_delta f y σ p' δ' h
  rw [←sn_L_residual y h.1 σ f p hp,sn_L_eval] at hL
  change (∑ i,snWeight v i*snSign σ i*(f (y i)-p.eval (v i)))=δ' at hL
  have hs : (∑ i,snWeight v i*snSign σ i*(f (y i)-p.eval (v i)))=
      ∑ i,snWeight v i*(δ+if i=j then A-δ else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]
    by_cases he:i=j
    · subst i; rw [ht,if_pos rfl]; ring
    · rw [hkeep i he,if_neg he,add_zero]
  rw [hs] at hL
  simp_rw [mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,←Finset.sum_mul,sn_weight_sum v h.1.injective,one_mul] at hL
  rw [Finset.sum_ite_eq' Finset.univ j] at hL
  simpa using hL.symm

theorem rm_gain_increases (f : C(Icc a b,ℝ)) (y : Fin (n+2)→Icc a b) (σ : ℝ) (p p' : ℝ[X]) (δ δ' A : ℝ)
    (h : rmReference f y σ p' δ') (hp : p.natDegree ≤ n) (j : Fin (n+2))
    (ht : snSign σ j*(f (y j)-p.eval (y j).val)=A)
    (hkeep : ∀ i≠j,snSign σ i*(f (y i)-p.eval (y i).val)=δ)
    (hA : δ < A) : δ < δ' ∧ δ' ≤ best_error a b n f := by
  rw [rm_gain f y σ p p' δ δ' A h hp j ht hkeep] at *
  have hpw:=sn_weight_pos (fun i=>(y i).val) h.1.injective j
  exact ⟨by nlinarith [mul_pos hpw (sub_pos.mpr hA)],(rm_reference_bounds f y σ p' _ h).1⟩

theorem rm_sign_cases (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (i : Fin (n+2)) :
    snSign σ i=1 ∨ snSign σ i= -1 := by
  have h:=sn_sign_sq σ hσ i
  rcases mul_eq_zero.mp (show (snSign σ i-1)*(snSign σ i+1)=0 by nlinarith) with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem rm_adjacent_sign (σ : ℝ) (i : Fin (n+1)) : snSign σ i.succ= -snSign σ i.castSucc := by
  simp [snSign,pow_succ,mul_neg]

theorem rm_insert_location (x : Fin (n+2)→Icc a b) (_hx : StrictMono (fun i=>(x i).val)) (t : Icc a b)
    (ht : t∉Set.range x) : t.val < (x 0).val ∨ (x (Fin.last (n+1))).val < t.val ∨
      ∃ j : Fin (n+1),(x j.castSucc).val < t.val ∧ t.val < (x j.succ).val := by
  by_cases h0:t.val < (x 0).val
  · exact Or.inl h0
  by_cases hl:(x (Fin.last (n+1))).val < t.val
  · exact Or.inr (Or.inl hl)
  have hne (i : Fin (n+2)) : t.val≠(x i).val := fun h=>ht ⟨i,Subtype.ext h.symm⟩
  have hlast : t.val < (x (Fin.last (n+1))).val := lt_of_le_of_ne (le_of_not_gt hl) (hne _)
  let S := Finset.univ.filter (fun i : Fin (n+2)=>t.val < (x i).val)
  have hs : S.Nonempty := ⟨Fin.last (n+1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlast⟩⟩
  let i := S.min' hs
  have hi : t.val < (x i).val := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have hzero : i≠0 := by intro he; exact h0 (he ▸ hi)
  have hz : i.val≠0 := fun h=>hzero (Fin.ext h)
  let j : Fin (n+1) := ⟨i.val-1,by omega⟩
  have hsucc : j.succ=i := Fin.ext (by dsimp [j]; omega)
  have hj : (x j.castSucc).val < t.val := by
    by_contra! hh
    have hlt : t.val < (x j.castSucc).val := lt_of_le_of_ne hh (hne _)
    have hmem : j.castSucc∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
    have hh:=S.min'_le j.castSucc hmem
    change i ≤ j.castSucc at hh
    rw [←hsucc] at hh
    exact (not_le_of_gt (show j.castSucc < j.succ by exact Nat.lt_succ_self j.val)) hh
  exact Or.inr (Or.inr ⟨j,hj,hsucc ▸ hi⟩)

def rmReplace (x : Fin (n+2)→Icc a b) (j : Fin (n+2)) (t : Icc a b) (i : Fin (n+2)) : Icc a b :=
  if i=j then t else x i

theorem rm_replace_at (x : Fin (n+2)→Icc a b) (j : Fin (n+2)) (t : Icc a b) : rmReplace x j t j=t := by simp [rmReplace]
theorem rm_replace_else (x : Fin (n+2)→Icc a b) (j i : Fin (n+2)) (t : Icc a b) (hi : i≠j) :
    rmReplace x j t i=x i := by simp [rmReplace,hi]

theorem rm_replace_range (x : Fin (n+2)→Icc a b) (hx : Function.Injective x) (j : Fin (n+2)) (t : Icc a b) :
    Set.range (rmReplace x j t)=insert t (Set.range x \ {x j}) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi:i=j
    · subst i; rw [rm_replace_at]; exact Set.mem_insert _ _
    · rw [rm_replace_else x j i t hi]
      apply Set.mem_insert_of_mem
      exact ⟨⟨i,rfl⟩,fun h=>hi (hx h)⟩
  · intro hz
    rcases Set.mem_insert_iff.mp hz with rfl|⟨⟨i,rfl⟩,hi⟩
    · exact ⟨j,rm_replace_at x j _⟩
    · exact ⟨i,rm_replace_else x j i t (fun h=>hi (congrArg x h))⟩

theorem rm_replace_mono (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val))
    (j : Fin (n+2)) (t : Icc a b)
    (hlo : ∀ i < j,(x i).val < t.val) (hhi : ∀ i > j,t.val < (x i).val) :
    StrictMono (fun i=>(rmReplace x j t i).val) := by
  intro i k hik
  change (rmReplace x j t i).val < (rmReplace x j t k).val
  by_cases hi:i=j
  · subst i
    rw [rm_replace_at,rm_replace_else x j k t (ne_of_gt hik)]
    exact hhi k hik
  by_cases hk:k=j
  · subst k
    rw [rm_replace_at,rm_replace_else x j i t hi]
    exact hlo i hik
  rw [rm_replace_else x j i t hi,rm_replace_else x j k t hk]
  exact hx hik

def rmDropFirst (x : Fin (n+2)→Icc a b) (t : Icc a b) : Fin (n+2)→Icc a b :=
  Fin.snoc (fun i : Fin (n+1)=>x i.succ) t

def rmDropLast (x : Fin (n+2)→Icc a b) (t : Icc a b) : Fin (n+2)→Icc a b :=
  Fin.cons t (fun i : Fin (n+1)=>x i.castSucc)

theorem rm_dropFirst_last (x : Fin (n+2)→Icc a b) (t : Icc a b) : rmDropFirst x t (Fin.last (n+1))=t := Fin.snoc_last _ _
theorem rm_dropFirst_cast (x : Fin (n+2)→Icc a b) (t : Icc a b) (i : Fin (n+1)) :
    rmDropFirst x t i.castSucc=x i.succ := Fin.snoc_castSucc _ _ _
theorem rm_dropLast_zero (x : Fin (n+2)→Icc a b) (t : Icc a b) : rmDropLast x t 0=t := Fin.cons_zero _ _
theorem rm_dropLast_succ (x : Fin (n+2)→Icc a b) (t : Icc a b) (i : Fin (n+1)) :
    rmDropLast x t i.succ=x i.castSucc := Fin.cons_succ _ _ _

theorem rm_dropFirst_mono (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val))
    (t : Icc a b) (ht : (x (Fin.last (n+1))).val < t.val) :
    StrictMono (fun i=>(rmDropFirst x t i).val) := by
  intro i k hik
  change (rmDropFirst x t i).val < (rmDropFirst x t k).val
  have hi : i≠Fin.last (n+1) := ne_of_lt (hik.trans_le (Fin.le_last _))
  obtain ⟨j,rfl⟩:=Fin.eq_castSucc_of_ne_last hi
  rw [rm_dropFirst_cast]
  by_cases hk:k=Fin.last (n+1)
  · subst k; rw [rm_dropFirst_last]
    exact (hx.monotone (Fin.le_last _)).trans_lt ht
  obtain ⟨l,rfl⟩:=Fin.eq_castSucc_of_ne_last hk
  rw [rm_dropFirst_cast]
  exact hx (by simpa using hik)

theorem rm_dropLast_mono (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val))
    (t : Icc a b) (ht : t.val < (x 0).val) :
    StrictMono (fun i=>(rmDropLast x t i).val) := by
  intro i k hik
  change (rmDropLast x t i).val < (rmDropLast x t k).val
  have hk:k≠0 := ne_of_gt (Fin.zero_le i |>.trans_lt hik)
  obtain ⟨l,rfl⟩:=Fin.exists_succ_eq.mpr hk
  rw [rm_dropLast_succ]
  by_cases hi:i=0
  · subst i; rw [rm_dropLast_zero]
    exact ht.trans_le (hx.monotone (Fin.zero_le _))
  obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.mpr hi
  rw [rm_dropLast_succ]
  exact hx (by simpa using hik)

theorem rm_dropFirst_range (x : Fin (n+2)→Icc a b) (hx : Function.Injective x) (t : Icc a b) :
    Set.range (rmDropFirst x t)=insert t (Set.range x \ {x 0}) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi:i=Fin.last (n+1)
    · subst i; rw [rm_dropFirst_last]; exact Set.mem_insert _ _
    obtain ⟨j,rfl⟩:=Fin.eq_castSucc_of_ne_last hi
    rw [rm_dropFirst_cast]
    exact Set.mem_insert_of_mem _ ⟨⟨j.succ,rfl⟩,fun h=>Fin.succ_ne_zero _ (hx h)⟩
  · intro hz
    rcases Set.mem_insert_iff.mp hz with rfl|⟨⟨i,rfl⟩,hi⟩
    · exact ⟨Fin.last (n+1),rm_dropFirst_last x _⟩
    · obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.mpr (show i≠0 from fun h=>hi (congrArg x h))
      exact ⟨j.castSucc,rm_dropFirst_cast x t j⟩

theorem rm_dropLast_range (x : Fin (n+2)→Icc a b) (hx : Function.Injective x) (t : Icc a b) :
    Set.range (rmDropLast x t)=insert t (Set.range x \ {x (Fin.last (n+1))}) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi:i=0
    · subst i; rw [rm_dropLast_zero]; exact Set.mem_insert _ _
    obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.mpr hi
    rw [rm_dropLast_succ]
    exact Set.mem_insert_of_mem _ ⟨⟨j.castSucc,rfl⟩,fun h=>(Fin.castSucc_lt_last j).ne (hx h)⟩
  · intro hz
    rcases Set.mem_insert_iff.mp hz with rfl|⟨⟨i,rfl⟩,hi⟩
    · exact ⟨0,rm_dropLast_zero x _⟩
    · obtain ⟨j,rfl⟩:=Fin.eq_castSucc_of_ne_last (show i≠Fin.last (n+1) from fun h=>hi (congrArg x h))
      exact ⟨j.succ,rm_dropLast_succ x t j⟩

def rmExchange (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (p : ℝ[X]) (δ : ℝ)
    (t : Icc a b) (y : Fin (n+2)→Icc a b) (τ : ℝ) (j d : Fin (n+2)) : Prop :=
  StrictMono (fun i=>(y i).val) ∧ (τ=1 ∨ τ= -1) ∧ y j=t ∧
  Set.range y=insert t (Set.range x \ {x d}) ∧
  snSign τ j*(f (y j)-p.eval (y j).val)=|f t-p.eval t.val| ∧
  ∀ i≠j,snSign τ i*(f (y i)-p.eval (y i).val)=δ

theorem rm_reference_inj (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) : Function.Injective x :=
  fun _ _ hh=>h.1.injective (congrArg Subtype.val hh)

theorem rm_replace_rule (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) (t : Icc a b) (j : Fin (n+2))
    (hlo : ∀ i < j,(x i).val < t.val) (hhi : ∀ i > j,t.val < (x i).val)
    (hs : snSign σ j*(f t-p.eval t.val)=|f t-p.eval t.val|) :
    rmExchange f x p δ t (rmReplace x j t) σ j j := by
  refine ⟨rm_replace_mono x h.1 j t hlo hhi,h.2.1,rm_replace_at x j t,
    rm_replace_range x (rm_reference_inj f x σ p δ h) j t,?_,?_⟩
  · rw [rm_replace_at]; exact hs
  · intro i hi; rw [rm_replace_else x j i t hi]; exact rm_signed_samples f x σ p δ h i

theorem rm_sigma_flip (σ : ℝ) (hσ : σ=1 ∨ σ= -1) : -σ=1 ∨ -σ= -1 := by
  rcases hσ with h|h <;> rw [h] <;> norm_num

theorem rm_dropFirst_rule (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) (t : Icc a b) (ht : (x (Fin.last (n+1))).val < t.val)
    (hs : -snSign σ (Fin.last (n+1))*(f t-p.eval t.val)=|f t-p.eval t.val|) :
    rmExchange f x p δ t (rmDropFirst x t) (-σ) (Fin.last (n+1)) 0 := by
  refine ⟨rm_dropFirst_mono x h.1 t ht,rm_sigma_flip σ h.2.1,rm_dropFirst_last x t,
    rm_dropFirst_range x (rm_reference_inj f x σ p δ h) t,?_,?_⟩
  · rw [rm_dropFirst_last,rm_sign_neg]; exact hs
  · intro i hi
    obtain ⟨j,rfl⟩:=Fin.eq_castSucc_of_ne_last hi
    rw [rm_dropFirst_cast,rm_sign_neg,←rm_adjacent_sign]
    exact rm_signed_samples f x σ p δ h j.succ

theorem rm_dropLast_rule (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) (t : Icc a b) (ht : t.val < (x 0).val)
    (hs : -snSign σ (0:Fin (n+2))*(f t-p.eval t.val)=|f t-p.eval t.val|) :
    rmExchange f x p δ t (rmDropLast x t) (-σ) 0 (Fin.last (n+1)) := by
  refine ⟨rm_dropLast_mono x h.1 t ht,rm_sigma_flip σ h.2.1,rm_dropLast_zero x t,
    rm_dropLast_range x (rm_reference_inj f x σ p δ h) t,?_,?_⟩
  · rw [rm_dropLast_zero,rm_sign_neg]; exact hs
  · intro i hi
    obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.mpr hi
    rw [rm_dropLast_succ,rm_sign_neg,rm_adjacent_sign,neg_neg]
    exact rm_signed_samples f x σ p δ h j.castSucc

theorem rm_new_sign (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (j : Fin (n+2)) (r : ℝ) :
    snSign σ j*r=|r| ∨ -snSign σ j*r=|r| := by
  rcases rm_sign_cases σ hσ j with h|h
  · rw [h,one_mul]
    by_cases hr:0 ≤ r
    · exact Or.inl (abs_of_nonneg hr).symm
    · exact Or.inr (by rw [neg_one_mul,abs_of_nonpos (le_of_not_ge hr)])
  · rw [h,neg_neg,one_mul,neg_one_mul]
    by_cases hr:0 ≤ r
    · exact Or.inr (abs_of_nonneg hr).symm
    · exact Or.inl (abs_of_nonpos (le_of_not_ge hr)).symm

/-- Math Workspace anchor: h-7dd363e6d41dd776
真正最大绝对残量存在，若 U=δ 则最佳；若新峰大于 δ，则不在旧节点中。按内侧同号邻点替换、外侧同号近点替换、外侧异号远端删除的三类真实规则，产生严格递增新参考集及重新交错符号，精确保持所有未删旧点并插入新点。 -/
theorem rm_exchange_exists (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) (t : Icc a b) (ht : t∉Set.range x) :
    ∃ y τ j d,rmExchange f x p δ t y τ j d := by
  rcases rm_insert_location x h.1 t ht with hleft|hright|⟨k,hlo,hhi⟩
  · rcases rm_new_sign σ h.2.1 (0:Fin (n+2)) (f t-p.eval t.val) with hs|hs
    · refine ⟨rmReplace x 0 t,σ,0,0,rm_replace_rule f x σ p δ h t 0 ?_ ?_ hs⟩
      · intro i hi; exact False.elim ((not_lt_of_ge (Fin.zero_le i)) hi)
      · intro i _; exact hleft.trans_le (h.1.monotone (Fin.zero_le i))
    · exact ⟨rmDropLast x t,-σ,0,Fin.last (n+1),rm_dropLast_rule f x σ p δ h t hleft hs⟩
  · rcases rm_new_sign σ h.2.1 (Fin.last (n+1)) (f t-p.eval t.val) with hs|hs
    · refine ⟨rmReplace x (Fin.last (n+1)) t,σ,Fin.last (n+1),Fin.last (n+1),
        rm_replace_rule f x σ p δ h t (Fin.last (n+1)) ?_ ?_ hs⟩
      · intro i _; exact (h.1.monotone (Fin.le_last i)).trans_lt hright
      · intro i hi; exact False.elim ((not_lt_of_ge (Fin.le_last i)) hi)
    · exact ⟨rmDropFirst x t,-σ,Fin.last (n+1),0,rm_dropFirst_rule f x σ p δ h t hright hs⟩
  · rcases rm_new_sign σ h.2.1 k.castSucc (f t-p.eval t.val) with hs|hs
    · refine ⟨rmReplace x k.castSucc t,σ,k.castSucc,k.castSucc,
        rm_replace_rule f x σ p δ h t k.castSucc ?_ ?_ hs⟩
      · intro i hi; exact (h.1.monotone hi.le).trans_lt hlo
      · intro i hi
        have hv : k.val < i.val := hi
        exact hhi.trans_le (h.1.monotone (show k.succ ≤ i from Nat.succ_le_iff.mpr hv))
    · have hsign : snSign σ k.succ*(f t-p.eval t.val)=|f t-p.eval t.val| := by rwa [rm_adjacent_sign]
      refine ⟨rmReplace x k.succ t,σ,k.succ,k.succ,rm_replace_rule f x σ p δ h t k.succ ?_ ?_ hsign⟩
      · intro i hi
        have hv : i.val < k.val+1 := hi
        exact (h.1.monotone (show i ≤ k.castSucc from Nat.lt_succ_iff.mp hv)).trans_lt hlo
      · intro i hi; exact hhi.trans_le (h.1.monotone hi.le)

theorem rm_exchange_step (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) (hd : 0 ≤ δ) (t : Icc a b) (ht : δ < |f t-p.eval t.val|) :
    ∃ y τ j d p' δ',rmExchange f x p δ t y τ j d ∧ rmReference f y τ p' δ' ∧ δ < δ' ∧
      δ'=δ+snWeight (fun i=>(y i).val) j*(|f t-p.eval t.val|-δ) ∧ δ'≤best_error a b n f := by
  obtain ⟨y,τ,j,d,he⟩:=rm_exchange_exists f x σ p δ h t (rm_peak_new f x σ p δ h hd t ht)
  have hr:=rm_poly_reference f y τ he.1 he.2.1
  have hg:=rm_gain f y τ p _ δ _ _ hr h.2.2.1 j he.2.2.2.2.1 he.2.2.2.2.2
  have hg' := rm_gain_increases f y τ p _ δ _ _ hr h.2.2.1 j he.2.2.2.2.1 he.2.2.2.2.2 ht
  exact ⟨y,τ,j,d,_,_,he,hr,hg'.1,hg,hg'.2⟩

theorem rm_global_step (hab : a ≤ b) (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) (hd : 0 ≤ δ) :
    IsBestPolynomial n f p ∨ ∃ t y τ j d p' δ',|f t-p.eval t.val|=intervalError f p ∧
      rmExchange f x p δ t y τ j d ∧ rmReference f y τ p' δ' ∧ δ < δ' ∧
      δ'=δ+snWeight (fun i=>(y i).val) j*(intervalError f p-δ) ∧ δ'≤best_error a b n f := by
  by_cases ht:intervalError f p=δ
  · exact Or.inl (rm_stop f x σ p δ h ht)
  have hs : δ < intervalError f p := lt_of_le_of_ne
    ((rm_reference_bounds f x σ p δ h).1.trans (rm_reference_bounds f x σ p δ h).2) (Ne.symm ht)
  obtain ⟨t,ht'⟩:=rm_interval_max hab f p
  obtain ⟨y,τ,j,d,p',δ',he,hr,hi,hg,hb⟩:=rm_exchange_step f x σ p δ h hd t (ht' ▸ hs)
  exact Or.inr ⟨t,y,τ,j,d,p',δ',ht',he,hr,hi,by rwa [ht'] at hg,hb⟩

theorem rm_gapRoots (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val)) (Q : ℝ[X])
    (h : ∀ i : Fin (n+1),∃ z∈Ioo (x i.castSucc).val (x i.succ).val,Q.eval z=0) :
    ∃ z : Fin (n+1)→Icc a b,StrictMono (fun i=>(z i).val) ∧ ∀ i,Q.eval (z i).val=0 := by
  choose r hr hz using h
  let z : Fin (n+1)→Icc a b := fun i => ⟨r i,
    (x i.castSucc).property.1.trans (hr i).1.le,(hr i).2.le.trans (x i.succ).property.2⟩
  refine ⟨z,?_,hz⟩
  intro i j hij
  exact (hr i).2.trans_le ((hx.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_iff.mpr hij)).trans (hr j).1.le)

theorem rm_rolle (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val)) (P : ℝ[X])
    (hz : ∀ i,P.eval (x i).val=0) :
    ∃ z : Fin (n+1)→Icc a b,StrictMono (fun i=>(z i).val) ∧ ∀ i,P.derivative.eval (z i).val=0 := by
  apply rm_gapRoots x hx
  intro i
  obtain ⟨r,hr,h⟩ := exists_deriv_eq_zero
    (hx (show i.castSucc < i.succ from Nat.lt_succ_self i.val)) P.continuous.continuousOn
    ((hz i.castSucc).trans (hz i.succ).symm)
  exact ⟨r,hr,by rwa [P.deriv] at h⟩

theorem rm_iterate_rolle (n : ℕ) (x : Fin (n+1)→Icc a b) (hx : StrictMono (fun i=>(x i).val))
    (P : ℝ[X]) (hz : ∀ i,P.eval (x i).val=0) :
    ∃ z : Icc a b,(derivative^[n] P).eval z.val=0 := by
  induction n generalizing P with
  | zero => exact ⟨x 0,hz 0⟩
  | succ n ih =>
    obtain ⟨y,hy,hzy⟩:=rm_rolle x hx P hz
    obtain ⟨t,ht⟩:=ih y hy P.derivative hzy
    exact ⟨t,by rwa [Function.iterate_succ_apply]⟩

theorem rm_Q_close (f : C(Icc a b,ℝ)) (δ₀ : ℝ) (hδ : 0 < δ₀) :
    ∃ Q : ℝ[X],∀ t : Icc a b,|f t-Q.eval t.val|<δ₀/2 := by
  obtain ⟨Q,hQ⟩:=exists_polynomial_near_continuousMap a b f (δ₀/2) (by positivity)
  refine ⟨Q,fun t=>?_⟩
  have hh:‖(Q.toContinuousMapOn (Icc a b)-f) t‖<δ₀/2 :=
    ((Q.toContinuousMapOn (Icc a b)-f).norm_coe_le_norm t).trans_lt hQ
  change |Q.eval t.val-f t|<δ₀/2 at hh
  rwa [abs_sub_comm] at hh

theorem rm_opposite_root (P : ℝ[X]) (l u : ℝ) (hlu : l < u) (h : P.eval l*P.eval u < 0) :
    ∃ t∈Ioo l u,P.eval t=0 := by
  rcases mul_neg_iff.mp h with h|h
  · exact intermediate_value_Ioo' hlu.le P.continuous.continuousOn ⟨h.2,h.1⟩
  · exact intermediate_value_Ioo hlu.le P.continuous.continuousOn ⟨h.1,h.2⟩

theorem rm_Q_zeros (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p Q : ℝ[X]) (δ δ₀ : ℝ)
    (h : rmReference f x σ p δ) (hd : 0 < δ₀) (hδ : δ₀ ≤ δ) (hQ : ∀ t : Icc a b,|f t-Q.eval t.val|<δ₀/2) :
    ∃ z : Fin (n+1)→Icc a b,StrictMono (fun i=>(z i).val) ∧ ∀ i,p.eval (z i).val=Q.eval (z i).val := by
  have hsign (i : Fin (n+2)) : snSign σ i*(p.eval (x i).val-Q.eval (x i).val) < 0 := by
    have hr := h.2.2.2 i
    have hh := abs_lt.mp (hQ (x i))
    rcases rm_sign_cases σ h.2.1 i with hs|hs
    · rw [hs] at hr ⊢; linarith
    · rw [hs] at hr ⊢; linarith
  obtain ⟨z,hz,hzero⟩:=rm_gapRoots x h.1 (p-Q) (fun i=>by
    apply rm_opposite_root _ _ _ (h.1 (show i.castSucc < i.succ from Nat.lt_succ_self i.val))
    rw [eval_sub,eval_sub]
    have h1:=hsign i.castSucc
    have h2:=hsign i.succ
    rw [rm_adjacent_sign] at h2
    rcases rm_sign_cases σ h.2.1 i.castSucc with hs|hs
    · rw [hs] at h1 h2; apply mul_neg_of_neg_of_pos (by linarith); linarith
    · rw [hs] at h1 h2; apply mul_neg_of_pos_of_neg (by linarith); linarith)
  exact ⟨z,hz,fun i=>sub_eq_zero.mp (by simpa only [eval_sub] using hzero i)⟩

theorem rm_derivative_top (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) :
    derivative^[n] p=Polynomial.C ((n.factorial:ℝ)*p.coeff n) := by
  ext i
  rw [coeff_iterate_derivative]
  by_cases hi:i=0
  · subst i; simp [Nat.descFactorial_self,nsmul_eq_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i+n),nsmul_zero,coeff_C]
    simp [hi]

theorem rm_iterate_derivative_sub (p q : ℝ[X]) (n : ℕ) :
    derivative^[n] (p-q)=derivative^[n] p-derivative^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,derivative_sub,Function.iterate_succ_apply',Function.iterate_succ_apply']

theorem rm_coeff_bound (x : Fin (n+1)→Icc a b) (hx : StrictMono (fun i=>(x i).val)) (p Q : ℝ[X])
    (hp : p.natDegree ≤ n) (he : ∀ i,p.eval (x i).val=Q.eval (x i).val) :
    |p.coeff n|≤snNorm (a:=a) (b:=b) (derivative^[n] Q)/(n.factorial:ℝ) := by
  obtain ⟨t,ht⟩:=rm_iterate_rolle n x hx (p-Q) (fun i=>by rw [eval_sub,he i,sub_self])
  rw [rm_iterate_derivative_sub,rm_derivative_top p n hp,eval_sub,eval_C,sub_eq_zero] at ht
  have hh: |(derivative^[n] Q).eval t.val|≤snNorm (a:=a) (b:=b) (derivative^[n] Q) :=
    ((derivative^[n] Q).toContinuousMapOn (Icc a b)).norm_coe_le_norm t
  rw [←ht,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ))] at hh
  exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hh)

def rmNewtonB (Q : ℝ[X]) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ j∈Finset.range n,((j+1:ℕ):ℝ)*(b-a)^j*snNorm (a:=a) (b:=b) (derivative^[j+1] Q)/((j+1).factorial:ℝ)

theorem rm_newton_B_nonneg (Q : ℝ[X]) (hab : a ≤ b) (n : ℕ) : 0 ≤ rmNewtonB Q a b n := by
  apply Finset.sum_nonneg
  intro i _
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hab) _)) (norm_nonneg _)) (by positivity)

theorem rm_interval_distance (t x : Icc a b) : |t.val-x.val|≤b-a := by
  rw [abs_le]; constructor <;> linarith [t.property.1,t.property.2,x.property.1,x.property.2]

theorem rm_nodal_deriv_bound (x : Fin (n+1)→Icc a b) (t : Icc a b) (_hab : a ≤ b) :
    |(Lagrange.nodal Finset.univ (fun i=>(x i).val)).derivative.eval t.val|≤(n+1:ℝ)*(b-a)^n := by
  classical
  unfold Lagrange.nodal
  rw [derivative_prod_finset,eval_finset_sum]
  calc
    _ ≤ ∑ i : Fin (n+1),|((∏ j∈Finset.univ.erase i,(X-Polynomial.C (x j).val))*derivative (X-Polynomial.C (x i).val)).eval t.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n+1),(b-a)^n := by
      apply Finset.sum_le_sum
      intro i _
      simp only [derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,eval_prod,eval_sub,eval_X,eval_C,Finset.abs_prod]
      have hh : (∏ j∈Finset.univ.erase i,|t.val-(x j).val|)≤∏ _j∈Finset.univ.erase i,(b-a) :=
        Finset.prod_le_prod (s:=Finset.univ.erase i) (fun j _=>abs_nonneg (t.val-(x j).val)) (fun j _=>rm_interval_distance t (x j))
      rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at hh
      simpa using hh
    _ = _ := by simp [nsmul_eq_mul,Nat.cast_add]

theorem rm_newton_step (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val))
    (p p₀ : ℝ[X]) (hp : p.natDegree ≤ n+1) (hp₀ : p₀.natDegree ≤ n)
    (he : ∀ i : Fin (n+1),p.eval (x i.castSucc).val=p₀.eval (x i.castSucc).val) :
    p=p₀+Polynomial.C (p.coeff (n+1))*Lagrange.nodal Finset.univ (fun i : Fin (n+1)=>(x i.castSucc).val) := by
  let v : Fin (n+1)→ℝ := fun i=>(x i.castSucc).val
  let N:=Lagrange.nodal Finset.univ v
  have hv : Function.Injective v := hx.injective.comp (Fin.castSucc_injective _)
  have hN : N.natDegree=n+1 := by rw [Lagrange.natDegree_nodal,Finset.card_univ,Fintype.card_fin]
  have hc : N.coeff (n+1)=1 := by
    rw [←hN,coeff_natDegree]
    exact Lagrange.nodal_monic.leadingCoeff
  apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq Finset.univ hv.injOn
  · rw [Finset.card_univ,Fintype.card_fin,degree_lt_iff_coeff_zero]
    intro i hi
    simp only [coeff_sub,coeff_add,coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p₀.natDegree < i)]
    by_cases h:i=n+1
    · subst i; rw [hc,zero_add,mul_one,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),coeff_eq_zero_of_natDegree_lt (by omega : N.natDegree < i),mul_zero,add_zero,sub_zero]
  · intro i _
    change p.eval (v i)=(p₀+Polynomial.C (p.coeff (n+1))*N).eval (v i)
    rw [eval_add,eval_mul,eval_C,Lagrange.eval_nodal_at_node (Finset.mem_univ i),mul_zero,add_zero]
    exact he i

theorem rm_interpolant_deriv_bound (n : ℕ) (hab : a ≤ b) (x : Fin (n+1)→Icc a b)
    (hx : StrictMono (fun i=>(x i).val)) (p Q : ℝ[X])
    (hp : p.natDegree ≤ n) (he : ∀ i,p.eval (x i).val=Q.eval (x i).val) :
    ∀ t : Icc a b,|p.derivative.eval t.val|≤rmNewtonB Q a b n := by
  induction n generalizing p with
  | zero =>
    intro t
    rw [derivative_of_natDegree_zero (by omega : p.natDegree=0),eval_zero,abs_zero]
    exact rm_newton_B_nonneg Q hab 0
  | succ n ih =>
    let y : Fin (n+1)→Icc a b := fun i=>x i.castSucc
    have hy : StrictMono (fun i=>(y i).val) := hx.comp (Fin.strictMono_castSucc)
    let p₀:=rmInterpolation (Q.toContinuousMapOn (Icc a b)) y
    have hyi : Function.Injective y := fun i j h=>hy.injective (congrArg Subtype.val h)
    have hp₀ : p₀.natDegree ≤ n := rm_interpolation_degree _ y hyi
    have he₀ : ∀ i,p₀.eval (y i).val=Q.eval (y i).val := rm_interpolation_node _ y hyi
    have hN := rm_newton_step x hx p p₀ hp hp₀ (fun i=>(he i.castSucc).trans (he₀ i).symm)
    have hcoeff:=rm_coeff_bound x hx p Q hp he
    intro t
    rw [hN,derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C]
    calc
      _≤|p₀.derivative.eval t.val|+|p.coeff (n+1)*((Lagrange.nodal Finset.univ (fun i : Fin (n+1)=>(x i.castSucc).val)).derivative.eval t.val)| := abs_add_le _ _
      _ ≤ rmNewtonB Q a b n+(snNorm (a:=a) (b:=b) (derivative^[n+1] Q)/((n+1).factorial:ℝ))*((n+1:ℝ)*(b-a)^n) := by
        rw [abs_mul]
        exact add_le_add (ih y hy p₀ hp₀ he₀ t)
          (mul_le_mul hcoeff (rm_nodal_deriv_bound y t hab) (abs_nonneg _)
            (div_nonneg (norm_nonneg _) (by positivity)))
      _ = _ := by
        unfold rmNewtonB
        rw [Finset.sum_range_succ]
        push_cast
        ring

theorem rm_uniform_derivative (hab : a ≤ b) (f : C(Icc a b,ℝ)) (δ₀ : ℝ) (hδ : 0 < δ₀) :
    ∃ Q : ℝ[X],(∀ t : Icc a b,|f t-Q.eval t.val|<δ₀/2) ∧
      ∀ (x : Fin (n+2)→Icc a b) σ p δ,rmReference f x σ p δ→δ₀ ≤ δ→
        ∀ t : Icc a b,|p.derivative.eval t.val|≤rmNewtonB Q a b n := by
  obtain ⟨Q,hQ⟩:=rm_Q_close f δ₀ hδ
  refine ⟨Q,hQ,?_⟩
  intro x σ p δ h hd
  obtain ⟨z,hz,hQz⟩:=rm_Q_zeros f x σ p Q δ δ₀ h hδ hd hQ
  exact rm_interpolant_deriv_bound n hab z hz p Q h.2.2.1 hQz

theorem rm_poly_lipschitz (p : ℝ[X]) (B : ℝ) (_hB : 0 ≤ B)
    (hp : ∀ t : Icc a b,|p.derivative.eval t.val| ≤ B) (x y : Icc a b) :
    |p.eval x.val-p.eval y.val| ≤ B*|x.val-y.val| := by
  have hpos (x y : Icc a b) (hxy : x.val < y.val) : |p.eval y.val-p.eval x.val| ≤ B*(y.val-x.val) := by
    obtain ⟨t,ht,hs⟩:=exists_deriv_eq_slope (fun z=>p.eval z) hxy p.continuous.continuousOn p.differentiable.differentiableOn
    let τ : Icc a b := ⟨t,x.property.1.trans ht.1.le,ht.2.le.trans y.property.2⟩
    rw [p.deriv] at hs
    have hh:=hp τ
    change |p.derivative.eval t| ≤ B at hh
    rw [hs,abs_div,abs_of_pos (sub_pos.mpr hxy)] at hh
    exact (div_le_iff₀ (sub_pos.mpr hxy)).mp hh
  rcases lt_trichotomy x.val y.val with h|h|h
  · rw [abs_sub_comm (p.eval x.val),abs_sub_comm x.val,abs_of_pos (sub_pos.mpr h)]
    exact hpos x y h
  · rw [h,sub_self,sub_self,abs_zero,mul_zero]
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hpos y x h

theorem rm_residual_diff (f : C(Icc a b,ℝ)) (p : ℝ[X]) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ t : Icc a b,|p.derivative.eval t.val| ≤ B) (x y : Icc a b) :
    |(f x-p.eval x.val)-(f y-p.eval y.val)|≤|f x-f y|+B*|x.val-y.val| := by
  rw [show (f x-p.eval x.val)-(f y-p.eval y.val)=(f x-f y)-(p.eval x.val-p.eval y.val) by ring]
  exact (abs_sub _ _).trans (add_le_add_right (rm_poly_lipschitz p B hB hp x y) _)

theorem rm_adjacent_diff (f : C(Icc a b,ℝ)) (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x σ p δ) (hd : 0 ≤ δ) (i : Fin (n+1)) :
    |(f (x i.castSucc)-p.eval (x i.castSucc).val)-(f (x i.succ)-p.eval (x i.succ).val)|=2*δ := by
  rw [h.2.2.2 i.castSucc,h.2.2.2 i.succ,rm_adjacent_sign]
  rw [show snSign σ i.castSucc*δ-(-snSign σ i.castSucc)*δ=2*snSign σ i.castSucc*δ by ring,
      abs_mul,abs_mul,sn_sign_abs σ h.2.1,abs_of_nonneg hd]
  norm_num

theorem rm_uniform_separation (hab : a < b) (f : C(Icc a b,ℝ)) (δ₀ : ℝ) (hδ : 0 < δ₀) :
    ∃ ρ > 0,ρ ≤ b-a ∧ ∀ (x : Fin (n+2)→Icc a b) σ p δ,rmReference f x σ p δ→δ₀ ≤ δ→
      ∀ i j,i≠j→ρ≤|(x i).val-(x j).val| := by
  obtain ⟨Q,_,hQ⟩:=rm_uniform_derivative (n:=n) hab.le f δ₀ hδ
  let B:=rmNewtonB Q a b n
  have hB:=rm_newton_B_nonneg Q hab.le n
  obtain ⟨η,hη,huc⟩:=f.uniform_continuity δ₀ hδ
  let ρ:=min (b-a) (min η (δ₀/(B+1)))
  have hρ : 0 < ρ := lt_min (sub_pos.mpr hab) (lt_min hη (div_pos hδ (by linarith)))
  refine ⟨ρ,hρ,min_le_left _ _,?_⟩
  intro x σ p δ h hd
  have hp : ∀ t : Icc a b,|p.derivative.eval t.val| ≤ B := hQ x σ p δ h hd
  have hsep (i : Fin (n+1)) : ρ ≤ (x i.succ).val-(x i.castSucc).val := by
    by_contra! hsmall
    let t:=x i.castSucc
    let u:=x i.succ
    have htu : t.val < u.val := h.1 (show i.castSucc < i.succ from Nat.lt_succ_self i.val)
    have hdist : |t.val-u.val|<ρ := by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr htu)]; exact hsmall
    have hη' : ρ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
    have hB' : ρ ≤ δ₀/(B+1) := (min_le_right _ _).trans (min_le_right _ _)
    have hfc : |f t-f u|<δ₀ := by
      apply huc (x:=t) (y:=u)
      rw [Subtype.dist_eq,Real.dist_eq]
      exact hdist.trans_le hη'
    have hpc : B*|t.val-u.val|≤δ₀ := by
      have hmul : (B+1)*|t.val-u.val|≤δ₀ := by
        have hle := (le_div_iff₀ (by linarith : 0 < B+1)).mp (hdist.le.trans hB')
        linarith [mul_comm (B+1) |t.val-u.val|]
      nlinarith [abs_nonneg (t.val-u.val)]
    have hh := rm_residual_diff f p B hB hp t u
    change |(f (x i.castSucc)-p.eval (x i.castSucc).val)-(f (x i.succ)-p.eval (x i.succ).val)|≤|f t-f u|+B*|t.val-u.val| at hh
    rw [rm_adjacent_diff f x σ p δ h (hδ.le.trans hd) i] at hh
    linarith
  have hpairs (i j : Fin (n+2)) (hij : i < j) : ρ ≤ (x j).val-(x i).val := by
    obtain ⟨k,rfl⟩:=Fin.eq_castSucc_of_ne_last (ne_of_lt (hij.trans_le (Fin.le_last _)))
    have hv : k.val < j.val := hij
    have hkj : k.succ ≤ j := Nat.succ_le_iff.mpr hv
    exact (hsep k).trans (sub_le_sub_right (h.1.monotone hkj) _)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hj|hj
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (h.1 hj))]; exact hpairs i j hj
  · rw [abs_of_pos (sub_pos.mpr (h.1 hj))]; exact hpairs j i hj

theorem rm_denom_bounds (x : Fin (n+2)→Icc a b) (ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ i j,i≠j→ρ≤|(x i).val-(x j).val|) (i : Fin (n+2)) :
    ρ^(n+1)≤|snDenom (fun j=>(x j).val) i| ∧ |snDenom (fun j=>(x j).val) i|≤(b-a)^(n+1) := by
  classical
  unfold snDenom
  rw [Finset.abs_prod]
  have hc : (Finset.univ.erase i).card=n+1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]; omega
  refine ⟨?_,?_⟩
  · have h := Finset.prod_le_prod (s:=Finset.univ.erase i) (f:=fun _=>ρ)
      (g:=fun j=>|(x i).val-(x j).val|) (fun _ _=>hρ.le) (fun j hj=>hsep i j (Finset.mem_erase.mp hj).1.symm)
    rwa [Finset.prod_const,hc] at h
  · have h := Finset.prod_le_prod (s:=Finset.univ.erase i) (f:=fun j=>|(x i).val-(x j).val|)
      (g:=fun _=>b-a) (fun j _=>abs_nonneg _) (fun j _=>rm_interval_distance (x i) (x j))
    rwa [Finset.prod_const,hc] at h

theorem rm_gamma_bounds (hab : a < b) (x : Fin (n+2)→Icc a b) (ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ i j,i≠j→ρ≤|(x i).val-(x j).val|) (i : Fin (n+2)) :
    ((b-a)^(n+1))⁻¹≤|snGamma (fun j=>(x j).val) i| ∧
      |snGamma (fun j=>(x j).val) i|≤(ρ^(n+1))⁻¹ := by
  have hh:=rm_denom_bounds x ρ hρ hsep i
  have hd : 0 < |snDenom (fun j=>(x j).val) i| := (pow_pos hρ _).trans_le hh.1
  rw [snGamma,abs_inv]
  exact ⟨(inv_le_inv₀ (pow_pos (sub_pos.mpr hab) _) hd).mpr hh.2,
    (inv_le_inv₀ hd (pow_pos hρ _)).mpr hh.1⟩

def rmWeightMin (n : ℕ) (a b ρ : ℝ) : ℝ := (ρ/(b-a))^(n+1)/(n+2:ℝ)

theorem rm_weight_min_pos (hab : a < b) (ρ : ℝ) (hρ : 0 < ρ) : 0 < rmWeightMin n a b ρ := by
  unfold rmWeightMin
  exact div_pos (pow_pos (div_pos hρ (sub_pos.mpr hab)) _) (by positivity)

theorem rm_weight_min_le_one (hab : a < b) (ρ : ℝ) (hρ : 0 < ρ) (hρL : ρ ≤ b-a) : rmWeightMin n a b ρ ≤ 1 := by
  have h : ρ/(b-a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr hρL
  have hpow := pow_le_pow_left₀ (div_nonneg hρ.le (sub_nonneg.mpr hab.le)) h (n+1)
  rw [one_pow] at hpow
  unfold rmWeightMin
  exact (div_le_one (by positivity : 0 < (n:ℝ)+2)).mpr (hpow.trans (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ) ≤ n+2))

theorem rm_weight_lower (hab : a < b) (x : Fin (n+2)→Icc a b) (hx : StrictMono (fun i=>(x i).val))
    (ρ : ℝ) (hρ : 0 < ρ) (hsep : ∀ i j,i≠j→ρ≤|(x i).val-(x j).val|) (i : Fin (n+2)) :
    rmWeightMin n a b ρ ≤ snWeight (fun j=>(x j).val) i := by
  let v:=fun j=>(x j).val
  have hγ:=rm_gamma_bounds hab x ρ hρ hsep i
  have hs : snTotal v ≤ (n+2:ℝ)*(ρ^(n+1))⁻¹ := by
    unfold snTotal
    calc
      _≤∑ j : Fin (n+2),(ρ^(n+1))⁻¹ := Finset.sum_le_sum (fun j _=>(rm_gamma_bounds hab x ρ hρ hsep j).2)
      _=_ := by simp [nsmul_eq_mul,Nat.cast_add]
  have htotal := sn_total_pos v hx.injective
  calc
    _ = ((b-a)^(n+1))⁻¹/((n+2:ℝ)*(ρ^(n+1))⁻¹) := by
      unfold rmWeightMin; rw [div_pow]
      field_simp [show b-a≠0 by linarith,show ρ≠0 from hρ.ne']
    _ ≤ _ := div_le_div₀ (abs_nonneg _) hγ.1 htotal hs

def rmStep (f : C(Icc a b,ℝ)) (θ : ℝ)
    (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (y : Fin (n+2)→Icc a b) (τ : ℝ) (q : ℝ[X]) (ε : ℝ) : Prop :=
  (intervalError f p=δ ∧ y=x ∧ τ=σ ∧ q=p ∧ ε=δ) ∨
    ∃ t : Icc a b,∃ j d,rmExchange f x p δ t y τ j d ∧
      δ < |f t-p.eval t.val| ∧ θ*(intervalError f p-δ)≤|f t-p.eval t.val|-δ

def rmRun (f : C(Icc a b,ℝ)) (θ : ℝ)
    (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ) : Prop :=
  (∀ k,rmReference f (x k) (σ k) (p k) (δ k)) ∧
    ∀ k,rmStep f θ (x k) (σ k) (p k) (δ k) (x (k+1)) (σ (k+1)) (p (k+1)) (δ (k+1))

theorem rm_sample_le_error (f : C(Icc a b,ℝ)) (p : ℝ[X]) (t : Icc a b) :
    |f t-p.eval t.val| ≤ intervalError f p := (f-p.toContinuousMapOn (Icc a b)).norm_coe_le_norm t

theorem rm_step_exists (hab : a ≤ b) (f : C(Icc a b,ℝ)) (θ : ℝ) (hθ : θ ≤ 1)
    (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ) (h : rmReference f x σ p δ) (hd : 0 ≤ δ) :
    ∃ y τ q ε,rmReference f y τ q ε ∧ 0 ≤ ε ∧ rmStep f θ x σ p δ y τ q ε := by
  by_cases hU:intervalError f p=δ
  · exact ⟨x,σ,p,δ,h,hd,Or.inl ⟨hU,rfl,rfl,rfl,rfl⟩⟩
  have hu : δ < intervalError f p := lt_of_le_of_ne
    ((rm_reference_bounds f x σ p δ h).1.trans (rm_reference_bounds f x σ p δ h).2) (Ne.symm hU)
  obtain ⟨t,ht⟩:=rm_interval_max hab f p
  obtain ⟨y,τ,j,d,q,ε,he,hr,hi,_,_⟩:=rm_exchange_step f x σ p δ h hd t (ht ▸ hu)
  exact ⟨y,τ,q,ε,hr,hd.trans hi.le,Or.inr ⟨t,j,d,he,ht ▸ hu,by rw [ht]; nlinarith [mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hu.le)]⟩⟩

theorem rm_step_mono (f : C(Icc a b,ℝ)) (θ : ℝ)
    (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (y : Fin (n+2)→Icc a b) (τ : ℝ) (q : ℝ[X]) (ε : ℝ)
    (h : rmReference f x σ p δ) (h' : rmReference f y τ q ε) (hs : rmStep f θ x σ p δ y τ q ε) :
    δ ≤ ε ∧ (intervalError f p≠δ→δ < ε) := by
  rcases hs with ⟨hU,_,_,_,rfl⟩|⟨t,j,d,he,ht,_⟩
  · exact ⟨le_rfl,fun hn=>False.elim (hn hU)⟩
  · have hh:=rm_gain_increases f y τ p q δ ε _ h' h.2.2.1 j he.2.2.2.2.1 he.2.2.2.2.2 ht
    exact ⟨hh.1.le,fun _=>hh.1⟩

theorem rm_run_mono (f : C(Icc a b,ℝ)) (θ : ℝ)
    (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ) (h : rmRun f θ x σ p δ) :
    Monotone δ := monotone_nat_of_le_succ (fun k=>(rm_step_mono f θ _ _ _ _ _ _ _ _ (h.1 k) (h.1 (k+1)) (h.2 k)).1)

theorem rm_run_stops (f : C(Icc a b,ℝ)) (θ : ℝ)
    (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ) (h : rmRun f θ x σ p δ)
    (k : ℕ) (he : intervalError f (p k)=δ k) : IsBestPolynomial n f (p k) ∧
      ∀ m,δ (k+m)=δ k ∧ p (k+m)=p k := by
  refine ⟨rm_stop f (x k) (σ k) (p k) (δ k) (h.1 k) he,?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rcases h.2 (k+m) with ⟨_,_,_,hp,hd⟩|⟨t,j,d,_,ht,_⟩
    · exact ⟨hd.trans ih.1,hp.trans ih.2⟩
    · have hu:=rm_sample_le_error f (p (k+m)) t
      rw [ih.2,he] at hu
      rw [ih.1,ih.2] at ht
      exact False.elim ((not_lt_of_ge hu) ht)

theorem rm_run_strict (f : C(Icc a b,ℝ)) (θ : ℝ)
    (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ) (h : rmRun f θ x σ p δ)
    (hn : ∀ k,intervalError f (p k)≠δ k) : StrictMono δ :=
  strictMono_nat_of_lt_succ (fun k=>(rm_step_mono f θ _ _ _ _ _ _ _ _ (h.1 k) (h.1 (k+1)) (h.2 k)).2 (hn k))

theorem rm_run_gain (hab : a < b) (f : C(Icc a b,ℝ)) (θ : ℝ) (_hθ : 0 < θ)
    (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ) (h : rmRun f θ x σ p δ)
    (ρ : ℝ) (hρ : 0 < ρ) (hsep : ∀ k i j,i≠j→ρ≤|(x k i).val-(x k j).val|) :
    ∀ k,rmWeightMin n a b ρ*θ*(intervalError f (p k)-δ k) ≤ δ (k+1)-δ k := by
  intro k
  rcases h.2 k with ⟨hU,_,_,_,hδ⟩|⟨t,j,d,he,ht,hmax⟩
  · rw [hU,hδ,sub_self,mul_zero]
  · have hg:=rm_gain f (x (k+1)) (σ (k+1)) (p k) (p (k+1)) (δ k) (δ (k+1))
      _ (h.1 (k+1)) (h.1 k).2.2.1 j he.2.2.2.2.1 he.2.2.2.2.2
    have hw:=rm_weight_lower hab (x (k+1)) (h.1 (k+1)).1 ρ hρ (hsep (k+1)) j
    have hc :=rm_weight_min_pos (n:=n) hab ρ hρ
    have h1 := mul_le_mul_of_nonneg_left hmax hc.le
    have h2 := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr ht.le)
    rw [hg,add_sub_cancel_left]
    nlinarith [h1.trans h2]

theorem rm_gap_step (E δ δ' U α : ℝ) (hα : 0 < α) (_hδ : δ ≤ E) (hδ' : δ'≤E) (hU : E ≤ U)
    (hg : α*(U-δ) ≤ δ'-δ) :
    E-δ'≤(1-α)*(E-δ) ∧ U-δ ≤ (E-δ)/α := by
  have hh := mul_le_mul_of_nonneg_left (show E-δ ≤ U-δ by linarith) hα.le
  refine ⟨by nlinarith [hh.trans hg],?_⟩
  exact (le_div_iff₀ hα).mpr (by nlinarith)
  
theorem rm_gap_geometric (E α : ℝ) (δ : ℕ→ℝ) (hα : α ≤ 1)
    (h : ∀ k,E-δ (k+1) ≤ (1-α)*(E-δ k)) :
    ∀ k,E-δ k ≤ (1-α)^k*(E-δ 0) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    exact (h k).trans ((mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα)).trans_eq (by rw [pow_succ]; ring))

theorem rm_gap_tendsto (E α : ℝ) (δ : ℕ→ℝ) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hn : ∀ k,δ k ≤ E) (h : ∀ k,E-δ (k+1) ≤ (1-α)*(E-δ k)) :
    Tendsto (fun k=>E-δ k) atTop (𝓝 0) := by
  apply squeeze_zero (fun k=>sub_nonneg.mpr (hn k)) (rm_gap_geometric E α δ hα₁ h)
  have hpow:=tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hα₁) (show 1-α < 1 by linarith)
  simpa using hpow.mul_const (E-δ 0)

theorem rm_run_convergence (hab : a < b) (f : C(Icc a b,ℝ)) (θ : ℝ) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ) (h : rmRun f θ x σ p δ)
    (hδ : 0 < δ 0) (pstar : ℝ[X]) (hpstar : IsBestPolynomial n f pstar) :
    ∃ ρ > 0,ρ ≤ b-a ∧
      (∀ k i j,i≠j→ρ≤|(x k i).val-(x k j).val|) ∧
      0 < rmWeightMin n a b ρ ∧ rmWeightMin n a b ρ ≤ 1 ∧
      Monotone δ ∧
      (∀ k,best_error a b n f-δ (k+1) ≤ (1-rmWeightMin n a b ρ*θ)*(best_error a b n f-δ k)) ∧
      (∀ k,intervalError f (p k)-δ k ≤ (best_error a b n f-δ k)/(rmWeightMin n a b ρ*θ)) ∧
      Tendsto δ atTop (𝓝 (best_error a b n f)) ∧
      Tendsto (fun k=>intervalError f (p k)) atTop (𝓝 (best_error a b n f)) ∧
      Tendsto (fun k=>snNorm (a:=a) (b:=b) (p k-pstar)) atTop (𝓝 0) := by
  let E:=best_error a b n f
  have hmono:=rm_run_mono f θ x σ p δ h
  obtain ⟨ρ,hρ,hρL,hsep⟩:=rm_uniform_separation (n:=n) hab f (δ 0) hδ
  have hsep' : ∀ k i j,i≠j→ρ≤|(x k i).val-(x k j).val| :=
    fun k=>hsep (x k) (σ k) (p k) (δ k) (h.1 k) (hmono (Nat.zero_le k))
  let c:=rmWeightMin n a b ρ
  let α:=c*θ
  have hc : 0 < c := rm_weight_min_pos hab ρ hρ
  have hc₁ : c ≤ 1 := rm_weight_min_le_one hab ρ hρ hρL
  have hα : 0 < α := mul_pos hc hθ
  have hα₁ : α ≤ 1 := by exact (mul_le_mul hc₁ hθ₁ hθ.le (by norm_num)).trans_eq (one_mul 1)
  have hE : ∀ k,δ k ≤ E := fun k=>(rm_reference_bounds f (x k) (σ k) (p k) (δ k) (h.1 k)).1
  have hU : ∀ k,E ≤ intervalError f (p k) := fun k=>(rm_reference_bounds f (x k) (σ k) (p k) (δ k) (h.1 k)).2
  have hg:=rm_run_gain hab f θ hθ x σ p δ h ρ hρ hsep'
  have hgap : ∀ k,E-δ (k+1) ≤ (1-α)*(E-δ k) ∧ intervalError f (p k)-δ k ≤ (E-δ k)/α :=
    fun k=>rm_gap_step E (δ k) (δ (k+1)) (intervalError f (p k)) α hα (hE k) (hE (k+1)) (hU k) (hg k)
  have hlim:=rm_gap_tendsto E α δ hα hα₁ hE (fun k=>(hgap k).1)
  have hδlim : Tendsto δ atTop (𝓝 E) := by
    have hh:=tendsto_const_nhds (x:=E) (f:=atTop).sub hlim
    simpa using hh
  have hugap : Tendsto (fun k=>intervalError f (p k)-E) atTop (𝓝 0) := by
    apply squeeze_zero (fun k=>sub_nonneg.mpr (hU k))
      (fun k=>(show intervalError f (p k)-E ≤ intervalError f (p k)-δ k by linarith [hE k]).trans (hgap k).2)
    simpa using hlim.div_const α
  have hUlim : Tendsto (fun k=>intervalError f (p k)) atTop (𝓝 E) := by
    simpa using hugap.add_const E
  obtain ⟨cstar,hcstar,hstrong⟩:=sn_strong_exists hab n f pstar hpstar
  have hnormlim : Tendsto (fun k=>snNorm (a:=a) (b:=b) (p k-pstar)) atTop (𝓝 0) := by
    apply squeeze_zero (g:=fun k=>(intervalError f (p k)-E)/cstar) (fun _=>norm_nonneg _)
    · intro k
      apply (le_div_iff₀ hcstar).mpr
      have hss:=hstrong (p k) (h.1 k).2.2.1
      change E+cstar*snNorm (a:=a) (b:=b) (p k-pstar) ≤ intervalError f (p k) at hss
      change snNorm (a:=a) (b:=b) (p k-pstar)*cstar ≤ intervalError f (p k)-E
      rw [mul_comm]
      exact le_sub_iff_add_le.mpr (by simpa [add_comm] using hss)
    · simpa using hugap.div_const cstar
  exact ⟨ρ,hρ,hρL,hsep',hc,hc₁,hmono,fun k=>(hgap k).1,fun k=>(hgap k).2,hδlim,hUlim,hnormlim⟩

theorem rm_uniform_rate (hab : a < b) (f : C(Icc a b,ℝ)) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ ρ > 0,ρ ≤ b-a ∧ 0 < rmWeightMin n a b ρ ∧ rmWeightMin n a b ρ ≤ 1 ∧
    ∀ (θ : ℝ) (_hθ : 0 < θ) (_hθ₁ : θ ≤ 1)
      (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ)
      (_h : rmRun f θ x σ p δ) (_hd : δ₀ ≤ δ 0),
      (∀ k i j,i≠j→ρ≤|(x k i).val-(x k j).val|) ∧
      (∀ k,best_error a b n f-δ (k+1) ≤ (1-rmWeightMin n a b ρ*θ)*(best_error a b n f-δ k)) ∧
      ∀ k,intervalError f (p k)-δ k ≤ (best_error a b n f-δ k)/(rmWeightMin n a b ρ*θ) := by
  obtain ⟨ρ,hρ,hρL,hsep⟩:=rm_uniform_separation (n:=n) hab f δ₀ hδ₀
  have hc:=rm_weight_min_pos (n:=n) hab ρ hρ
  have hc₁:=rm_weight_min_le_one (n:=n) hab ρ hρ hρL
  refine ⟨ρ,hρ,hρL,hc,hc₁,?_⟩
  intro θ hθ _ x σ p δ h hd
  have hm:=rm_run_mono f θ x σ p δ h
  have hs : ∀ k i j,i≠j→ρ≤|(x k i).val-(x k j).val| :=
    fun k=>hsep _ _ _ _ (h.1 k) (hd.trans (hm (Nat.zero_le k)))
  have hg:=rm_run_gain hab f θ hθ x σ p δ h ρ hρ hs
  have hb:=fun k=>rm_reference_bounds f (x k) (σ k) (p k) (δ k) (h.1 k)
  have hh:=fun k=>rm_gap_step (best_error a b n f) (δ k) (δ (k+1)) (intervalError f (p k))
    _ (mul_pos hc hθ) (hb k).1 (hb (k+1)).1 (hb k).2 (hg k)
  exact ⟨hs,fun k=>(hh k).1,fun k=>(hh k).2⟩

theorem rm_exact_step_peak (f : C(Icc a b,ℝ))
    (x : Fin (n+2)→Icc a b) (σ : ℝ) (p : ℝ[X]) (δ : ℝ)
    (y : Fin (n+2)→Icc a b) (τ : ℝ) (q : ℝ[X]) (ε : ℝ)
    (h : rmStep f 1 x σ p δ y τ q ε) :
    intervalError f p=δ ∨ ∃ t : Icc a b,∃ j d,rmExchange f x p δ t y τ j d ∧
      |f t-p.eval t.val|=intervalError f p := by
  rcases h with ⟨hU,_⟩|⟨t,j,d,he,_,ht⟩
  · exact Or.inl hU
  · exact Or.inr ⟨t,j,d,he,le_antisymm (rm_sample_le_error f p t) (by linarith)⟩

theorem rm_exact_convergence (_hab : a < b) (f : C(Icc a b,ℝ))
    (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ) (h : rmRun f 1 x σ p δ)
    (_hδ : 0 < δ 0) (_pstar : ℝ[X]) (_hpstar : IsBestPolynomial n f _pstar) :
    (∃ k,intervalError f (p k)=δ k ∧ IsBestPolynomial n f (p k)) ∨ StrictMono δ := by
  by_cases he:∃ k,intervalError f (p k)=δ k
  · obtain ⟨k,hk⟩:=he
    exact Or.inl ⟨k,hk,(rm_run_stops f 1 x σ p δ h k hk).1⟩
  · exact Or.inr (rm_run_strict f 1 x σ p δ h (fun k hk=>he ⟨k,hk⟩))

structure rmState (n : ℕ) (f : C(Icc a b,ℝ)) where
  x : Fin (n+2)→Icc a b
  σ : ℝ
  p : ℝ[X]
  δ : ℝ
  reference : rmReference f x σ p δ
  amplitude : 0 ≤ δ

theorem rm_next_exists (hab : a ≤ b) (f : C(Icc a b,ℝ)) (θ : ℝ) (hθ : θ ≤ 1) (r : rmState n f) :
    ∃ s : rmState n f,rmStep f θ r.x r.σ r.p r.δ s.x s.σ s.p s.δ := by
  obtain ⟨y,τ,q,ε,hr,hd,hs⟩:=rm_step_exists hab f θ hθ r.x r.σ r.p r.δ r.reference r.amplitude
  exact ⟨⟨y,τ,q,ε,hr,hd⟩,hs⟩

def rmNext (hab : a ≤ b) (f : C(Icc a b,ℝ)) (θ : ℝ) (hθ : θ ≤ 1) (r : rmState n f) : rmState n f :=
  Classical.choose (rm_next_exists hab f θ hθ r)

theorem rm_next_step (hab : a ≤ b) (f : C(Icc a b,ℝ)) (θ : ℝ) (hθ : θ ≤ 1) (r : rmState n f) :
    rmStep f θ r.x r.σ r.p r.δ (rmNext hab f θ hθ r).x (rmNext hab f θ hθ r).σ
      (rmNext hab f θ hθ r).p (rmNext hab f θ hθ r).δ := Classical.choose_spec (rm_next_exists hab f θ hθ r)

theorem rm_run_exists (hab : a ≤ b) (f : C(Icc a b,ℝ)) (θ : ℝ) (hθ : θ ≤ 1) (r : rmState n f) :
    ∃ x σ p δ,rmRun f θ x σ p δ ∧ x 0=r.x ∧ σ 0=r.σ ∧ p 0=r.p ∧ δ 0=r.δ := by
  let r' : ℕ → rmState n f := fun k=>(rmNext hab f θ hθ)^[k] r
  refine ⟨fun k=>(r' k).x,fun k=>(r' k).σ,fun k=>(r' k).p,fun k=>(r' k).δ,⟨fun k=>(r' k).reference,?_⟩,rfl,rfl,rfl,rfl⟩
  intro k
  have hh: r' (k+1)=rmNext hab f θ hθ (r' k) := by simp only [r',Function.iterate_succ_apply']
  change rmStep f θ (r' k).x (r' k).σ (r' k).p (r' k).δ (r' (k+1)).x (r' (k+1)).σ (r' (k+1)).p (r' (k+1)).δ
  rw [hh]
  exact rm_next_step hab f θ hθ (r' k)

def rmThreeInitial (i : Fin 3) : Icc (-1:ℝ) 1 :=
  ⟨(i.val:ℝ)-1-(if i.val=2 then 1/2 else 0),by fin_cases i <;> norm_num⟩

theorem rm_three_initial_vals :
    (rmThreeInitial 0).val= -1 ∧ (rmThreeInitial 1).val=0 ∧ (rmThreeInitial 2).val=1/2 := by
  norm_num [rmThreeInitial,snThreeNodes,snThree]

theorem rm_three_initial_mono : StrictMono (fun i=>(rmThreeInitial i).val) := by
  intro i j hij
  change i.val < j.val at hij
  fin_cases i <;> fin_cases j <;> norm_num [rmThreeInitial] at *

def rmThreeP : ℝ[X] := snLinear (1/4) (-1/2)

theorem rm_three_initial_ref : rmReference snSquare rmThreeInitial 1 rmThreeP (1/4) := by
  refine ⟨rm_three_initial_mono,Or.inl rfl,sn_linear_degree _ _,?_⟩
  intro i
  fin_cases i <;> norm_num [rmThreeP,sn_linear_eval,snSign,snSquare,rmThreeInitial,snThreeNodes,snThree]

theorem rm_three_initial_delta : snL rmThreeInitial 1 snSquare=1/4 :=
  rm_sum_delta snSquare rmThreeInitial 1 rmThreeP _ rm_three_initial_ref

theorem rm_three_residual_eval (t : Icc (-1:ℝ) 1) :
    snSquare t-rmThreeP.eval t.val=t.val^2+t.val/2-1/4 := by
  simp [snSquare,rmThreeP,sn_linear_eval]
  ring

theorem rm_three_peak : intervalError snSquare rmThreeP=5/4 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro t
    change |snSquare t-rmThreeP.eval t.val|≤(5/4:ℝ)
    rw [rm_three_residual_eval,abs_le]
    have hx:=t.property
    constructor
    · nlinarith [sq_nonneg (t.val+1/4)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg (by linarith [hx.1] : 0 ≤ t.val+1) (by norm_num : 0 ≤ (0:ℝ)))]
  · have hh:=rm_sample_le_error snSquare rmThreeP (snThreeNodes 2)
    rw [rm_three_residual_eval] at hh
    norm_num [snThreeNodes,snThree] at hh
    exact hh

theorem rm_three_peak_at : |snSquare (snThreeNodes 2)-rmThreeP.eval (snThreeNodes 2).val|=intervalError snSquare rmThreeP := by
  rw [rm_three_residual_eval,rm_three_peak]
  norm_num [snThreeNodes,snThree]

theorem rm_three_vertex :
    let t : Icc (-1:ℝ) 1 := ⟨-1/4,by norm_num⟩
    snSquare t-rmThreeP.eval t.val= -5/16 ∧
      ∀ x : Icc (-1:ℝ) 1,snSquare t-rmThreeP.eval t.val ≤ snSquare x-rmThreeP.eval x.val := by
  dsimp only
  constructor
  · rw [rm_three_residual_eval]; norm_num
  · intro x
    rw [rm_three_residual_eval,rm_three_residual_eval]
    norm_num
    nlinarith [sq_nonneg (x.val+1/4)]

theorem rm_three_replace : rmReplace rmThreeInitial 2 (snThreeNodes 2)=snThreeNodes := by
  funext i
  fin_cases i
  · rw [rm_replace_else rmThreeInitial 2 _ _ (by decide)]
    apply Subtype.ext; norm_num [rmThreeInitial,snThreeNodes,snThree]
  · rw [rm_replace_else rmThreeInitial 2 _ _ (by decide)]
    apply Subtype.ext; norm_num [rmThreeInitial,snThreeNodes,snThree]
  · exact rm_replace_at _ _ _

theorem rm_three_exchange :
    rmExchange snSquare rmThreeInitial rmThreeP (1/4) (snThreeNodes 2) snThreeNodes 1 2 2 := by
  have h := rm_replace_rule snSquare rmThreeInitial 1 rmThreeP _ rm_three_initial_ref (snThreeNodes 2) 2
    (by intro i hi; change i.val < 2 at hi; fin_cases i <;> norm_num [rmThreeInitial,snThreeNodes,snThree] at *)
    (by intro i hi; change 2 < i.val at hi; omega)
    (by rw [rm_three_residual_eval]; norm_num [snSign,snThreeNodes,snThree])
  rwa [rm_three_replace] at h

theorem rm_three_final_ref : rmReference snSquare snThreeNodes 1 snHalf (1/2) := by
  refine ⟨sn_three_mono,Or.inl rfl,sn_square_best.1,?_⟩
  intro i
  fin_cases i <;> norm_num [snSquare,snHalf,snSign,snThreeNodes,snThree]

/-- Math Workspace anchor: h-5aecc883f7a82778
真实 [-1,1] 目标 x²、初始节点 −1,0,1/2、参考 p=1/4−x/2、δ=1/4；残量 x²+x/2−1/4、真实最小值−5/16在−1/4，真实最大绝对残量5/4在1。真正同号替换删除1/2、插入1，新参考点−1,0,1、新点权1/4，增量等式给 δ’=1/2，真实新参考 p*=1/2 且整区间误差1/2、最佳停止。 -/
theorem rm_three_gain :
    (1/2:ℝ)=1/4+snWeight snThree 2*(intervalError snSquare rmThreeP-1/4) ∧
      intervalError snSquare snHalf=1/2 ∧ IsBestPolynomial 1 snSquare snHalf := by
  refine ⟨?_,sn_square_half_norm,sn_square_best⟩
  have hg:=rm_gain snSquare snThreeNodes 1 rmThreeP snHalf (1/4) (1/2) _ rm_three_final_ref (sn_linear_degree _ _) 2 rm_three_exchange.2.2.2.2.1 rm_three_exchange.2.2.2.2.2
  rw [rm_three_peak_at] at hg
  exact hg

theorem rm_three_gap_neg (f : C(Icc a b,ℝ)) (x : Fin 3→Icc a b) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x 1 p δ) (t : Icc a b) (hlo : (x 0).val < t.val) (hhi : t.val < (x 1).val)
    (hr : f t-p.eval t.val < 0) :
    rmExchange f x p δ t (rmReplace x 1 t) 1 1 1 ∧
    rmReplace x 1 t 0=x 0 ∧ rmReplace x 1 t 1=t ∧ rmReplace x 1 t 2=x 2 := by
  refine ⟨rm_replace_rule f x 1 p δ h t 1 ?_ ?_ ?_,?_,rm_replace_at x 1 t,?_⟩
  · intro i hi
    change i.val < 1 at hi
    have he:i=0 := Fin.ext (by change i.val=0; omega)
    rwa [he]
  · intro i hi
    change 1 < i.val at hi
    have he:i=2 := Fin.ext (by change i.val=2; omega)
    rw [he]
    exact hhi.trans (h.1 (by decide : (1:Fin 3) < 2))
  · norm_num [snSign,abs_of_neg hr]
  · exact rm_replace_else x 1 0 t (by decide)
  · exact rm_replace_else x 1 2 t (by decide)

/-- Math Workspace anchor: h-16a2d862f9bab2b6
任意三点 x₀<x₁<x₂ 且旧符号+,-,+；新负峰在(x₀,x₁)则删 x₁、真实新索引为(x₀,t,x₂)，符号+,-,+。若 t 在 x₂ 右侧，则删 x₀、新序列(x₁,x₂,t)，符号-,+,-。 -/
theorem rm_three_right_neg (f : C(Icc a b,ℝ)) (x : Fin 3→Icc a b) (p : ℝ[X]) (δ : ℝ)
    (h : rmReference f x 1 p δ) (t : Icc a b) (hlo : (x 2).val < t.val)
    (hr : f t-p.eval t.val < 0) :
    rmExchange f x p δ t (rmDropFirst x t) (-1) 2 0 ∧
      rmDropFirst x t 0=x 1 ∧ rmDropFirst x t 1=x 2 ∧ rmDropFirst x t 2=t := by
  refine ⟨rm_dropFirst_rule f x 1 p δ h t hlo ?_,?_,?_,rm_dropFirst_last x t⟩
  · norm_num [snSign,abs_of_neg hr]
  · exact rm_dropFirst_cast x t 0
  · exact rm_dropFirst_cast x t 1

theorem rm_three_sign_patterns :
    snSign 1 (0:Fin 3)=1 ∧ snSign 1 (1:Fin 3)= -1 ∧ snSign 1 (2:Fin 3)=1 ∧
    snSign (-1) (0:Fin 3)= -1 ∧ snSign (-1) (1:Fin 3)=1 ∧ snSign (-1) (2:Fin 3)= -1 := by
  norm_num [snSign]

def rmGridMax (f : C(Icc a b,ℝ)) (p : ℝ[X]) (S : Finset (Icc a b)) (hS : S.Nonempty) : ℝ :=
  S.sup' hS (fun t=>|f t-p.eval t.val|)

/-- Math Workspace anchor: h-4e04f3ef19d940ea
真实有限网格最大残量只是整区间误差的下界；真实每步增量可按实际新峰替换全局峰（见30.1），网格补连续模后可认证严格上界（练习30.4）。 -/
theorem rm_grid_max_le (f : C(Icc a b,ℝ)) (p : ℝ[X]) (S : Finset (Icc a b)) (hS : S.Nonempty) :
    rmGridMax f p S hS ≤ intervalError f p := by
  apply Finset.sup'_le
  intro t _
  exact rm_sample_le_error f p t

theorem rm_grid_upper (f : C(Icc a b,ℝ)) (Lf : NNReal) (hf : LipschitzWith Lf f)
    (p : ℝ[X]) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 ≤ h) (hp : ∀ t : Icc a b,|p.derivative.eval t.val| ≤ M)
    (S : Finset (Icc a b)) (hS : S.Nonempty) (hfill : ∀ t : Icc a b,∃ z∈S,|t.val-z.val| ≤ h) :
    intervalError f p ≤ rmGridMax f p S hS+(Lf+M)*h := by
  have hS' := hS
  obtain ⟨z,hz⟩:=hS'
  have hGrid : 0 ≤ rmGridMax f p S hS := (abs_nonneg (f z-p.eval z.val)).trans (Finset.le_sup' (fun t=>|f t-p.eval t.val|) hz)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  obtain ⟨y,hy,hd⟩:=hfill t
  have hL:=hf.dist_le_mul t y
  rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq] at hL
  have hres:=rm_residual_diff f p M hM hp t y
  have hh' : |f t-p.eval t.val| ≤ |f y-p.eval y.val|+|(f t-p.eval t.val)-(f y-p.eval y.val)| := by
    calc
      _ = |(f t-p.eval t.val)-(f y-p.eval y.val)+(f y-p.eval y.val)| := by congr 1; ring
      _ ≤ |(f t-p.eval t.val)-(f y-p.eval y.val)|+|f y-p.eval y.val| := abs_add_le _ _
      _ = _ := add_comm _ _
  change |f t-p.eval t.val|≤_
  have h1:=Finset.le_sup' (fun z=>|f z-p.eval z.val|) hy
  have h2:=mul_le_mul_of_nonneg_left hd (show 0 ≤ (Lf:ℝ)+M from add_nonneg Lf.coe_nonneg hM)
  unfold rmGridMax
  nlinarith [hres,hL,h1,h2,hh']

/-- Math Workspace anchor: h-7e9ddc7a0ac9866f
对真实 LipschitzWith L_f 的连续目标、候选实际导数界 M、真实非空有限网格填充距离≤h，U_up=U_grid+(L_f+M)h 为严格整区间上界。真实 δ≤E≤U_up，候选误差与最佳误差间隔≤U_up−δ，候选至最佳多项式一致距离≤C_J(U_up−δ)。 -/
theorem rm_grid_certificate (hab : a < b) (f : C(Icc a b,ℝ)) (Lf : NNReal) (hf : LipschitzWith Lf f)
    (x : Fin (n+2)→Icc a b) (σ : ℝ) (p pstar : ℝ[X]) (δ : ℝ) (hr : rmReference f x σ p δ)
    (hpstar : IsBestPolynomial n f pstar) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hp : ∀ t : Icc a b,|p.derivative.eval t.val| ≤ M) (S : Finset (Icc a b)) (hS : S.Nonempty)
    (hfill : ∀ t : Icc a b,∃ z∈S,|t.val-z.val| ≤ h)
    (J : Fin (n+1)→Fin (n+2)) (hJ : Function.Injective J) :
    let U:=rmGridMax f p S hS+(Lf+M)*h
    δ ≤ best_error a b n f ∧ best_error a b n f ≤ U ∧
      intervalError f p-best_error a b n f ≤ U-δ ∧
      snNorm (a:=a) (b:=b) (p-pstar) ≤ snC (fun i=>(x i).val) J a b*(U-δ) := by
  let U:=rmGridMax f p S hS+(Lf+M)*h
  have hU : intervalError f p ≤ U := rm_grid_upper f Lf hf p M h hM hh hp S hS hfill
  have hb:=rm_reference_bounds f x σ p δ hr
  have hc:=sn_posterior hab x hr.1 J hJ σ hr.2.1 f pstar p hpstar hr.2.2.1 δ U
    (fun i=>(rm_signed_samples f x σ p δ hr i).ge) hU
  exact ⟨hb.1,hb.2.trans hU,by linarith [hb.1],hc.2.2.2⟩

/-- Math Workspace anchor: h-d21ad746550aa474
单点 Remez 一般实际全过程：任何初始正参考幅度且全局峰精确交换的运行，有限停止于真正最佳解或严格递增，δ_k、U_k 收敛真实 E，真实一致范数下 p_k→p*。存在仅依赖 δ₀、区间、f,n 的统一 ρ 和 c=(ρ/L)^(n+1)/(n+2)>0，满足原几何率 1−c 与 U_k−δ_k≤(E−δ_k)/c；实际完整算法运行存在。 -/
theorem rm_exact_full (hab : a < b) (f : C(Icc a b,ℝ))
    (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ) (h : rmRun f 1 x σ p δ)
    (hδ : 0 < δ 0) (pstar : ℝ[X]) (hpstar : IsBestPolynomial n f pstar) :
    ∃ ρ > 0,ρ ≤ b-a ∧ 0 < rmWeightMin n a b ρ ∧
      ((∃ k,intervalError f (p k)=δ k ∧ IsBestPolynomial n f (p k)) ∨ StrictMono δ) ∧
      (∀ k,best_error a b n f-δ (k+1) ≤ (1-rmWeightMin n a b ρ)*(best_error a b n f-δ k)) ∧
      (∀ k,0 ≤ intervalError f (p k)-δ k ∧ intervalError f (p k)-δ k ≤ (best_error a b n f-δ k)/rmWeightMin n a b ρ) ∧
      Tendsto δ atTop (𝓝 (best_error a b n f)) ∧
      Tendsto (fun k=>intervalError f (p k)) atTop (𝓝 (best_error a b n f)) ∧
      Tendsto (fun k=>snNorm (a:=a) (b:=b) (p k-pstar)) atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hρL,_,hc,_,_,hstep,hgap,hδlim,hUlim,hplim⟩:=
    rm_run_convergence hab f 1 (by norm_num) le_rfl x σ p δ h hδ pstar hpstar
  refine ⟨ρ,hρ,hρL,hc,rm_exact_convergence hab f x σ p δ h hδ pstar hpstar,?_,?_,hδlim,hUlim,hplim⟩
  · simpa using hstep
  · intro k
    have hb:=rm_reference_bounds f (x k) (σ k) (p k) (δ k) (h.1 k)
    exact ⟨sub_nonneg.mpr (hb.1.trans hb.2),by simpa using hgap k⟩

/-- Math Workspace anchor: h-9a015472c3eda503
固定任意 θ∈(0,1] 的真实近峰 Remez 运行，每步满足 δ’−δ≥cθ(U−δ)，统一因子1−cθ，严格间隙 U−δ≤(E−δ)/(cθ)；参考下界、真实误差及实际最佳多项式一致距离均收敛。 -/
theorem rm_approx_full (hab : a < b) (f : C(Icc a b,ℝ)) (θ : ℝ) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (x : ℕ→Fin (n+2)→Icc a b) (σ : ℕ→ℝ) (p : ℕ→ℝ[X]) (δ : ℕ→ℝ) (h : rmRun f θ x σ p δ)
    (hδ : 0 < δ 0) (pstar : ℝ[X]) (hpstar : IsBestPolynomial n f pstar) :
    ∃ ρ > 0,ρ ≤ b-a ∧ 0 < rmWeightMin n a b ρ ∧
      (∀ k,rmWeightMin n a b ρ*θ*(intervalError f (p k)-δ k) ≤ δ (k+1)-δ k) ∧
      (∀ k,best_error a b n f-δ (k+1) ≤ (1-rmWeightMin n a b ρ*θ)*(best_error a b n f-δ k)) ∧
      (∀ k,intervalError f (p k)-δ k ≤ (best_error a b n f-δ k)/(rmWeightMin n a b ρ*θ)) ∧
      Tendsto δ atTop (𝓝 (best_error a b n f)) ∧
      Tendsto (fun k=>intervalError f (p k)) atTop (𝓝 (best_error a b n f)) ∧
      Tendsto (fun k=>snNorm (a:=a) (b:=b) (p k-pstar)) atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hρL,hsep,hc,_,_,hstep,hgap,hδlim,hUlim,hplim⟩:=
    rm_run_convergence hab f θ hθ hθ₁ x σ p δ h hδ pstar hpstar
  exact ⟨ρ,hρ,hρL,hc,rm_run_gain hab f θ hθ x σ p δ h ρ hρ hsep,hstep,hgap,hδlim,hUlim,hplim⟩

end
end MathLibrary.ApproximationTheory
