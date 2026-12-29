import MathLibrary.AnalyticCombinatorics.TreeDepthSum
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph Filter
open scoped Classical Topology
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
def actualTreeDiameter (n : ℕ) (T : LabelledTree (Fin n)) : ℕ := T.val.diam

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
def actualRootHeight (n : ℕ) (a : Fin n) (T : LabelledTree (Fin n)) : ℕ :=
  univ.sup (fun b : Fin n => actualTreeDistance T a b)

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem actualRootHeight_ge_dist (n : ℕ) (a b : Fin n) (T : LabelledTree (Fin n)) :
    actualTreeDistance T a b≤actualRootHeight n a T :=
  le_sup (mem_univ b)

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem diameter_dist_le (n : ℕ) (a b : Fin n) (T : LabelledTree (Fin n)) :
    actualTreeDistance T a b≤actualTreeDiameter n T := by
  letI : Nonempty (Fin n) := ⟨a⟩
  exact dist_le_diam ((connected_iff_ediam_ne_top).mp T.property.connected)

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem diameter_large_has_unordered_pair (n d : ℕ) (hn : 2≤n) (hd : 1≤d)
    (T : LabelledTree (Fin n)) (h : d≤actualTreeDiameter n T) :
    ∃ p ∈ increasingVertexPairs (univ : Finset (Fin n)), d≤actualTreeDistance T p.1 p.2 := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨a,b,hD⟩ := T.val.exists_dist_eq_diam
  change actualTreeDistance T a b=actualTreeDiameter n T at hD
  have hab : a≠b := by
    intro he
    subst b
    simp [actualTreeDistance] at hD
    omega
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨(a,b),(increasingVertexPairs_mem univ (a,b)).2 ⟨mem_univ _,mem_univ _,hlt⟩,hD ▸ h⟩
  · refine ⟨(b,a),(increasingVertexPairs_mem univ (b,a)).2 ⟨mem_univ _,mem_univ _,hlt⟩,?_⟩
    change d≤T.val.dist b a
    rw [dist_comm]
    change d≤actualTreeDistance T a b
    rw [hD]
    exact h

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem rootHeight_large_has_other_vertex (n d : ℕ) (hd : 1≤d) (a : Fin n)
    (T : LabelledTree (Fin n)) (h : d≤actualRootHeight n a T) :
    ∃ b ∈ (univ : Finset (Fin n)).erase a, d≤actualTreeDistance T a b := by
  obtain ⟨b,hb,he⟩ := exists_mem_eq_sup (univ : Finset (Fin n)) ⟨a,mem_univ _⟩
    (fun b => actualTreeDistance T a b)
  have hab : b≠a := by
    intro heq
    subst b
    change actualRootHeight n a T=actualTreeDistance T a a at he
    rw [actualTreeDistance,dist_self] at he
    omega
  exact ⟨b,mem_erase.mpr ⟨hab,hb⟩,he ▸ h⟩

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem actualDiameter_le_two_height (n : ℕ) (a : Fin n) (T : LabelledTree (Fin n)) :
    actualTreeDiameter n T≤2*actualRootHeight n a T := by
  letI : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨v,w,he⟩ := T.val.exists_dist_eq_diam
  change T.val.dist v w=actualTreeDiameter n T at he
  rw [←he]
  have h := T.property.connected.dist_triangle (u:=v) (v:=a) (w:=w)
  rw [dist_comm (u:=v) (v:=a)] at h
  have h1 := actualRootHeight_ge_dist n a v T
  have h2 := actualRootHeight_ge_dist n a w T
  dsimp [actualTreeDistance] at h1 h2
  omega

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem uniformTreeProb_finset_union {I : Type} (n : ℕ) (s : Finset I)
    (P : LabelledTree (Fin n)→Prop) (E : I → LabelledTree (Fin n)→Prop)
    (h : ∀ T,P T→∃ i∈s,E i T) :
    uniformTreeProb n P≤∑ i∈s,uniformTreeProb n (E i) := by
  simp_rw [←uniformTreeExpect_indicator]
  change finiteUniformMean (fun T : LabelledTree (Fin n) => if P T then 1 else 0) ≤
    ∑ i∈s, finiteUniformMean (fun T : LabelledTree (Fin n) => if E i T then 1 else 0)
  rw [←finiteUniformMean_sum]
  apply finiteUniformMean_mono
  intro T
  by_cases hp : P T
  · obtain ⟨i,hi,he⟩ := h T hp
    rw [if_pos hp]
    calc
      (1:ℚ) = (if E i T then 1 else 0) := (if_pos he).symm
      _ ≤ _ := single_le_sum (f:=fun j => if E j T then (1:ℚ) else 0) (fun j hj => by dsimp only; split <;> norm_num) hi
  · rw [if_neg hp]
    exact sum_nonneg (fun j hj => by split <;> norm_num)

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
def treeDiameterTail (n d : ℕ) : ℚ :=
  uniformTreeProb n (fun T => d≤actualTreeDiameter n T)

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
def treeRootHeightTail (n : ℕ) (a : Fin n) (d : ℕ) : ℚ :=
  uniformTreeProb n (fun T => d≤actualRootHeight n a T)

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeDiameterTail_union_exact (n d : ℕ) (hn : 2≤n) (hd : 1≤d) (hdn : d≤n) :
    treeDiameterTail n d≤(n.choose 2:ℚ)*distanceTailProduct n d := by
  unfold treeDiameterTail
  have h := uniformTreeProb_finset_union n (increasingVertexPairs (univ : Finset (Fin n)))
    (fun T => d≤actualTreeDiameter n T) (fun p T => d≤actualTreeDistance T p.1 p.2)
    (fun T hT => diameter_large_has_unordered_pair n d hn hd T hT)
  apply h.trans_eq
  have he (p : Fin n×Fin n) (hp : p∈increasingVertexPairs (univ : Finset (Fin n))) :
      uniformTreeProb n (fun T => d≤actualTreeDistance T p.1 p.2)=distanceTailProduct n d :=
    distanceTail_exact n d hn hd hdn p.1 p.2 ((increasingVertexPairs_mem univ p).1 hp).2.2.ne
  rw [sum_congr rfl he,sum_const,increasingVertexPairs_card,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeRootHeightTail_union_exact (n d : ℕ) (hn : 2≤n) (hd : 1≤d) (hdn : d≤n) (a : Fin n) :
    treeRootHeightTail n a d≤((n-1:ℕ):ℚ)*distanceTailProduct n d := by
  unfold treeRootHeightTail
  have h := uniformTreeProb_finset_union n ((univ : Finset (Fin n)).erase a)
    (fun T => d≤actualRootHeight n a T) (fun b T => d≤actualTreeDistance T a b)
    (fun T hT => rootHeight_large_has_other_vertex n d hd a T hT)
  apply h.trans_eq
  have he (b : Fin n) (hb : b∈(univ : Finset (Fin n)).erase a) :
      uniformTreeProb n (fun T => d≤actualTreeDistance T a b)=distanceTailProduct n d :=
    distanceTail_exact n d hn hd hdn a b (mem_erase.mp hb).1.symm
  rw [sum_congr rfl he,sum_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeRootHeightTail_lower_exact (n d : ℕ) (hn : 2≤n) (hd : 1≤d) (hdn : d≤n)
    (a b : Fin n) (hab : a≠b) :
    distanceTailProduct n d≤treeRootHeightTail n a d := by
  rw [←distanceTail_exact n d hn hd hdn a b hab]
  unfold distanceTail treeRootHeightTail
  exact uniformTreeProb_mono n _ _ (fun T h => h.trans (actualRootHeight_ge_dist n a b T))

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeDiameterTail_zero (n d : ℕ) (hn : 2≤n) (hd : n≤d) : treeDiameterTail n d=0 := by
  haveI : IsEmpty {T : LabelledTree (Fin n) // d≤actualTreeDiameter n T} := ⟨fun T => by
    letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    obtain ⟨a,b,he⟩ := T.val.val.exists_dist_eq_diam
    have hh := actualTreeDistance_le n T.val a b
    change actualTreeDistance T.val a b=actualTreeDiameter n T.val at he
    have hd' := T.property
    omega⟩
  unfold treeDiameterTail uniformTreeProb
  simp

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeRootHeightTail_zero (n d : ℕ) (hn : 2≤n) (hd : n≤d) (a : Fin n) :
    treeRootHeightTail n a d=0 := by
  haveI : IsEmpty {T : LabelledTree (Fin n) // d≤actualRootHeight n a T} := ⟨fun T => by
    obtain ⟨b,hb,he⟩ := rootHeight_large_has_other_vertex n d (by omega) a T.val T.property
    have hh := actualTreeDistance_le n T.val a b
    omega⟩
  unfold treeRootHeightTail uniformTreeProb
  simp

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem distanceTailProduct_gaussian_sq_bound (n d : ℕ) (hn : 2≤n) (hd : 1≤d) (hdn : d≤n) :
    (distanceTailProduct n d:ℝ)≤Real.exp (1/(n:ℝ))*Real.exp (-(d:ℝ)^2/(2*(n:ℝ))) := by
  rw [←Real.exp_add]
  apply (distanceProduct_gaussian_bound n d hn hd hdn).trans
  apply Real.exp_le_exp.mpr
  have hn0 : (0:ℝ)<n := by positivity
  have hh : -(d:ℝ)*((d:ℝ)+1)≤-(d:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  have hh' := div_le_div_of_nonneg_right hh (by positivity : 0≤2*(n:ℝ))
  have heq : -(d:ℝ)*((d:ℝ)+1)/(2*(n:ℝ)) = -((d:ℝ)*((d:ℝ)+1)/(2*(n:ℝ))) := by ring
  rw [heq] at hh'
  linarith

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeDiameterTail_gaussian (n d : ℕ) (hn : 2≤n) (hd : 1≤d) :
    (treeDiameterTail n d:ℝ)≤(n.choose 2:ℝ)*Real.exp (1/(n:ℝ))*Real.exp (-(d:ℝ)^2/(2*(n:ℝ))) := by
  by_cases hdn : d≤n
  · have h := treeDiameterTail_union_exact n d hn hd hdn
    have hh : (treeDiameterTail n d:ℝ)≤(n.choose 2:ℝ)*(distanceTailProduct n d:ℝ) := by exact_mod_cast h
    exact hh.trans (by simpa [mul_assoc] using (mul_le_mul_of_nonneg_left
      (distanceTailProduct_gaussian_sq_bound n d hn hd hdn) (Nat.cast_nonneg (α:=ℝ) (n.choose 2))))
  · rw [treeDiameterTail_zero n d hn (by omega)]
    push_cast
    positivity

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeRootHeightTail_gaussian (n d : ℕ) (hn : 2≤n) (hd : 1≤d) (a : Fin n) :
    (treeRootHeightTail n a d:ℝ)≤((n-1:ℕ):ℝ)*Real.exp (1/(n:ℝ))*Real.exp (-(d:ℝ)^2/(2*(n:ℝ))) := by
  by_cases hdn : d≤n
  · have h := treeRootHeightTail_union_exact n d hn hd hdn a
    have hh : (treeRootHeightTail n a d:ℝ)≤((n-1:ℕ):ℝ)*(distanceTailProduct n d:ℝ) := by exact_mod_cast h
    exact hh.trans (by simpa [mul_assoc] using (mul_le_mul_of_nonneg_left
      (distanceTailProduct_gaussian_sq_bound n d hn hd hdn) (Nat.cast_nonneg (α:=ℝ) (n-1))))
  · rw [treeRootHeightTail_zero n d hn (by omega) a]
    push_cast
    positivity

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
def treeLogDistanceThreshold (n : ℕ) (b : ℝ) : ℕ := ⌈b*Real.sqrt ((n:ℝ)*Real.log (n:ℝ))⌉₊

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeLogDistanceThreshold_pos (n : ℕ) (hn : 2≤n) (b : ℝ) (hb : 0<b) :
    1≤treeLogDistanceThreshold n b := by
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  exact Nat.ceil_pos.mpr (mul_pos hb (Real.sqrt_pos.mpr (mul_pos (by positivity) hlog)))

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeLogDistanceThreshold_gaussian (n : ℕ) (hn : 2≤n) (b : ℝ) (hb : 0<b) :
    Real.exp (-(treeLogDistanceThreshold n b:ℝ)^2/(2*(n:ℝ)))≤(n:ℝ)^(-(b^2)/2) := by
  have hn0 : (0:ℝ)<n := by positivity
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have h := Nat.le_ceil (b*Real.sqrt ((n:ℝ)*Real.log (n:ℝ)))
  change b*Real.sqrt ((n:ℝ)*Real.log (n:ℝ))≤(treeLogDistanceThreshold n b:ℝ) at h
  have hsq := pow_le_pow_left₀ (mul_nonneg hb.le (Real.sqrt_nonneg _)) h 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hn0.le hlog.le)] at hsq
  rw [Real.rpow_def_of_pos hn0]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2
  nlinarith

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
def treeDiameterLogTail (n : ℕ) (b : ℝ) : ℝ :=
  if 2≤n then (treeDiameterTail n (treeLogDistanceThreshold n b):ℝ) else 0

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
def treeRootHeightLogTail (n : ℕ) (b : ℝ) : ℝ :=
  if hn : 2≤n then (treeRootHeightTail n (distanceFirstLabel n hn) (treeLogDistanceThreshold n b):ℝ) else 0

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem choose_two_real_upper (n : ℕ) (hn : 2≤n) : (n.choose 2:ℝ)≤(n:ℝ)^2/2 := by
  have h := Nat.div_mul_le_self (n*(n-1)) 2
  rw [←Nat.choose_two_right] at h
  have h' : (n.choose 2:ℝ)*2≤(n:ℝ)*((n-1:ℕ):ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1≤n)] at h'
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeDiameterLogTail_bound (n : ℕ) (hn : 2≤n) (b : ℝ) (hb : 0<b) :
    treeDiameterLogTail n b≤(1/2:ℝ)*Real.exp (1/(n:ℝ))*(n:ℝ)^(2-b^2/2) := by
  rw [treeDiameterLogTail,if_pos hn]
  have h := treeDiameterTail_gaussian n (treeLogDistanceThreshold n b) hn
    (treeLogDistanceThreshold_pos n hn b hb)
  apply h.trans
  calc
    _ ≤ (n.choose 2:ℝ)*Real.exp (1/(n:ℝ))*(n:ℝ)^(-(b^2)/2) :=
      mul_le_mul_of_nonneg_left (treeLogDistanceThreshold_gaussian n hn b hb) (by positivity)
    _ ≤ (n:ℝ)^2/2*Real.exp (1/(n:ℝ))*(n:ℝ)^(-(b^2)/2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (choose_two_real_upper n hn) (Real.exp_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = _ := by
      rw [show 2-b^2/2=(2:ℝ)+(-(b^2)/2) by ring,Real.rpow_add (by positivity : (0:ℝ)<n),Real.rpow_two]
      ring

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeRootHeightLogTail_bound (n : ℕ) (hn : 2≤n) (b : ℝ) (hb : 0<b) :
    treeRootHeightLogTail n b≤Real.exp (1/(n:ℝ))*(n:ℝ)^(1-b^2/2) := by
  rw [treeRootHeightLogTail,dif_pos hn]
  have h := treeRootHeightTail_gaussian n (treeLogDistanceThreshold n b) hn
    (treeLogDistanceThreshold_pos n hn b hb) (distanceFirstLabel n hn)
  apply h.trans
  calc
    _ ≤ ((n-1:ℕ):ℝ)*Real.exp (1/(n:ℝ))*(n:ℝ)^(-(b^2)/2) :=
      mul_le_mul_of_nonneg_left (treeLogDistanceThreshold_gaussian n hn b hb) (by positivity)
    _ ≤ (n:ℝ)*Real.exp (1/(n:ℝ))*(n:ℝ)^(-(b^2)/2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (Real.exp_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = _ := by
      rw [show 1-b^2/2=(1:ℝ)+(-(b^2)/2) by ring,Real.rpow_add (by positivity : (0:ℝ)<n),Real.rpow_one]
      ring

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeLog_bound_decay (a b : ℝ) (h : a<b^2/2) :
    Tendsto (fun n : ℕ => Real.exp (1/(n:ℝ))*(n:ℝ)^(a-b^2/2)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have he := Real.continuous_exp.continuousAt.tendsto.comp hinv
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(a-b^2/2)) atTop (𝓝 0) := by
    rw [show a-b^2/2= -(b^2/2-a) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0<b^2/2-a)).comp tendsto_natCast_atTop_atTop
  simpa using he.mul hpow

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeDiameterLogTail_tendsto (b : ℝ) (hb : 2<b) :
    Tendsto (fun n : ℕ => treeDiameterLogTail n b) atTop (𝓝 0) := by
  have hsq : (2:ℝ)<b^2/2 := by nlinarith
  have h := (treeLog_bound_decay 2 b hsq).const_mul (1/2)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [treeDiameterLogTail,if_pos hn]
    exact_mod_cast uniformTreeProb_nonneg n _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    simpa [mul_assoc] using treeDiameterLogTail_bound n hn b (by linarith)

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeRootHeightLogTail_tendsto (b : ℝ) (hb : Real.sqrt 2<b) :
    Tendsto (fun n : ℕ => treeRootHeightLogTail n b) atTop (𝓝 0) := by
  have hb0 : 0<b := (Real.sqrt_nonneg _).trans_lt hb
  have hsq : (1:ℝ)<b^2/2 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hsq' := pow_lt_pow_left₀ hb (Real.sqrt_nonneg (2:ℝ)) (by norm_num : (2:ℕ)≠0)
    linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (treeLog_bound_decay 1 b hsq)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [treeRootHeightLogTail,dif_pos hn]
    exact_mod_cast uniformTreeProb_nonneg n _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact treeRootHeightLogTail_bound n hn b hb0

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem diameterLogTail_le_height_half (n : ℕ) (hn : 2≤n) (b : ℝ) :
    treeDiameterLogTail n b≤treeRootHeightLogTail n (b/2) := by
  rw [treeDiameterLogTail,if_pos hn,treeRootHeightLogTail,dif_pos hn]
  apply Rat.cast_le.mpr
  apply uniformTreeProb_mono
  intro T hT
  apply Nat.ceil_le.mpr
  have hceil := Nat.le_ceil (b*Real.sqrt ((n:ℝ)*Real.log (n:ℝ)))
  change b*Real.sqrt ((n:ℝ)*Real.log (n:ℝ))≤(treeLogDistanceThreshold n b:ℝ) at hceil
  have hh := actualDiameter_le_two_height n (distanceFirstLabel n hn) T
  have hh' : (treeLogDistanceThreshold n b:ℝ)≤2*(actualRootHeight n (distanceFirstLabel n hn) T:ℝ) := by
    exact_mod_cast hT.trans hh
  linarith

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem treeDiameterLogTail_via_height (b : ℝ) (hb : 2*Real.sqrt 2<b) :
    Tendsto (fun n : ℕ => treeDiameterLogTail n b) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (treeRootHeightLogTail_tendsto (b/2) (by linarith))
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [treeDiameterLogTail,if_pos hn]
    exact_mod_cast uniformTreeProb_nonneg n _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact diameterLogTail_le_height_half n hn b

/-- Math Workspace anchor: h-ccc229b0a51ae5d7 -/
theorem diameter_threshold_constant_improved : (2:ℝ)<2*Real.sqrt 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  nlinarith [Real.sqrt_nonneg (2:ℝ)]

end
end MathLibrary.AnalyticCombinatorics
