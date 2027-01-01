import MathLibrary.ClassicalNumberTheory.PellTwoEightOrbit
import MathLibrary.ClassicalNumberTheory.PellOneLogCount
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.SetTheory.Cardinal.Finite

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

private theorem e_form (z : Fin 2→ℤ) : integerOrbitForm 1 0 (-2) z=z 0^2-2*z 1^2 := by
  unfold integerOrbitForm
  ring
private theorem e_act_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin 2→ℤ) :
    integerOrbitAct (M*N) z=integerOrbitAct M (integerOrbitAct N z) := by
  simp [integerOrbitAct,Matrix.SpecialLinearGroup.coe_mul,Matrix.mulVec_mulVec]
private theorem e_act_one (z : Fin 2→ℤ) : integerOrbitAct 1 z=z := by
  simp [integerOrbitAct,Matrix.SpecialLinearGroup.coe_one]
private theorem e_pres_one : integerOrbitPreserver 1 0 (-2) (1:Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  intro z; rw [e_act_one]
private theorem e_pres_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hM : integerOrbitPreserver 1 0 (-2) M) (hN : integerOrbitPreserver 1 0 (-2) N) :
    integerOrbitPreserver 1 0 (-2) (M*N) := by
  intro z
  rw [e_act_mul,hM,hN]
private theorem e_pres_inv (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hM : integerOrbitPreserver 1 0 (-2) M) : integerOrbitPreserver 1 0 (-2) M⁻¹ := by
  intro z
  have h := hM (integerOrbitAct M⁻¹ z)
  rw [←e_act_mul,mul_inv_cancel,e_act_one] at h
  exact h.symm
private def eNeg : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![-1,0;0,-1],by norm_num [Matrix.det_fin_two_of]⟩
private theorem e_neg_act (z : Fin 2→ℤ) : integerOrbitAct eNeg z= -z := by
  funext i
  fin_cases i <;> simp [integerOrbitAct,eNeg,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
private theorem e_neg_pres : integerOrbitPreserver 1 0 (-2) eNeg := by
  intro z
  rw [e_neg_act,e_form,e_form]
  simp
private theorem e_pow_pres (k : ℤ) : integerOrbitPreserver 1 0 (-2) (pellTwoOrbitGenerator^k) := by
  intro z
  have hz : z=![z 0,z 1] := by funext i; fin_cases i <;> simp
  let r := (pellTwoBase^k).x
  let s := (pellTwoBase^k).y
  have hn : r^2-2*s^2=1 := (pellTwoBase^k).prop
  rw [e_form,e_form]
  unfold integerOrbitAct
  rw [pell_two_orbit_power_matrix]
  conv_lhs => rw [hz]
  simp [pellTwoStabilizer,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  change (r*z 0+2*s*z 1)^2-2*(s*z 0+r*z 1)^2=z 0^2-2*z 1^2
  linear_combination (z 0^2-2*z 1^2)*hn

/-- The actual orbit relation on any chosen subset of original integer
vectors, using all determinant-one matrices preserving the full original
quadratic form, not only a selected subset of powers.
Math Workspace anchor: h-ce387824bae85930 -/
def pellExactOrbitSetoid (P : (Fin 2→ℤ)→Prop) : Setoid {z // P z} where
  r a b := ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    integerOrbitPreserver 1 0 (-2) M ∧ integerOrbitAct M a.1=b.1
  iseqv := {
    refl := by intro a; exact ⟨1,e_pres_one,e_act_one a.1⟩
    symm := by
      intro a b h
      obtain ⟨M,hM,hm⟩ := h
      refine ⟨M⁻¹,e_pres_inv M hM,?_⟩
      rw [←hm,←e_act_mul,inv_mul_cancel,e_act_one]
    trans := by
      intro a b c hab hbc
      obtain ⟨M,hM,hm⟩ := hab
      obtain ⟨N,hN,hn⟩ := hbc
      exact ⟨N*M,e_pres_mul N M hN hM,by rw [e_act_mul,hm,hn]⟩ }

/-- Actual whole-preserving group orbit counts for the equations, considered
here at represented values two and eight. The original primitive predicate
is exact gcd one, not a multiplicity weight or approximate filtering.
Math Workspace anchor: h-ce387824bae85930 -/
noncomputable def pellExactOrbitCount (N : ℤ) : ℕ :=
  Nat.card (Quotient (pellExactOrbitSetoid (fun z=> z 0^2-2*z 1^2=N)))

/-- Actual quotient cardinality with the original primitive predicate.
Math Workspace anchor: h-ce387824bae85930 -/
noncomputable def pellExactPrimitiveOrbitCount (N : ℤ) : ℕ :=
  Nat.card (Quotient (pellExactOrbitSetoid (fun z=> z 0^2-2*z 1^2=N ∧ Int.gcd (z 0) (z 1)=1)))

private theorem e_orbit_unique {P : (Fin 2→ℤ)→Prop} (b : {z // P z})
    (h : ∀ a : {z // P z}, (pellExactOrbitSetoid P).r b a) : Nat.card (Quotient (pellExactOrbitSetoid P))=1 := by
  have hq (q : Quotient (pellExactOrbitSetoid P)) : q=Quotient.mk (pellExactOrbitSetoid P) b := by
    refine Quotient.inductionOn q ?_
    intro a
    exact Quotient.sound ((pellExactOrbitSetoid P).iseqv.symm (h a))
  letI : Nonempty (Quotient (pellExactOrbitSetoid P)) := ⟨Quotient.mk _ b⟩
  letI : Subsingleton (Quotient (pellExactOrbitSetoid P)) := ⟨fun a c=>(hq a).trans (hq c).symm⟩
  exact Nat.card_unique
private theorem e_full_action (N : ℤ) (x y : ℤ) (z : Fin 2→ℤ)
    (h : z 0^2-2*z 1^2=N)
    (hc : ∀ a b : ℤ, a^2-2*b^2=N ↔ ∃ k : ℤ,
       (![a,b]:Fin 2→ℤ)=((pellTwoOrbitGenerator^k:Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![x,y] ∨
       (![a,b]:Fin 2→ℤ)= -(((pellTwoOrbitGenerator^k:Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![x,y])) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
       integerOrbitPreserver 1 0 (-2) M ∧ integerOrbitAct M ![x,y]=z := by
  have hz : z=![z 0,z 1] := by funext i; fin_cases i <;> simp
  obtain ⟨k,hk⟩ := (hc _ _).1 h
  rcases hk with hk|hk
  · exact ⟨pellTwoOrbitGenerator^k,e_pow_pres k,hk.symm.trans hz.symm⟩
  · refine ⟨eNeg*(pellTwoOrbitGenerator^k),e_pres_mul _ _ e_neg_pres (e_pow_pres k),?_⟩
    rw [e_act_mul,e_neg_act]
    exact hk.symm.trans hz.symm

/-- Both original representation spaces have actual orbit count exactly one,
by their verified full signed native matrix orbits. At norm two every
representation is primitive, while norm eight has no primitive quotient
point at all (not an infinite-cardinality convention).
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_exact_orbit_counts :
    pellExactOrbitCount 2=1 ∧ pellExactOrbitCount 8=1 ∧
    pellExactPrimitiveOrbitCount 2=1 ∧ pellExactPrimitiveOrbitCount 8=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold pellExactOrbitCount
    apply e_orbit_unique (⟨![2,1],by norm_num⟩ : {z : Fin 2→ℤ // z 0^2-2*z 1^2=2})
    intro a
    exact e_full_action 2 2 1 a.1 a.2 pell_norm_two_full_orbit
  · unfold pellExactOrbitCount
    apply e_orbit_unique (⟨![4,2],by norm_num⟩ : {z : Fin 2→ℤ // z 0^2-2*z 1^2=8})
    intro a
    exact e_full_action 8 4 2 a.1 a.2 pell_norm_eight_full_orbit
  · unfold pellExactPrimitiveOrbitCount
    apply e_orbit_unique (⟨![2,1],⟨by norm_num,by decide⟩⟩ : {z : Fin 2→ℤ // z 0^2-2*z 1^2=2 ∧ Int.gcd (z 0) (z 1)=1})
    intro a
    exact e_full_action 2 2 1 a.1 a.2.1 pell_norm_two_full_orbit
  · unfold pellExactPrimitiveOrbitCount
    letI : IsEmpty {z : Fin 2→ℤ // z 0^2-2*z 1^2=8 ∧ Int.gcd (z 0) (z 1)=1} := ⟨fun z=>by
      have h := pell_norm_eight_gcd_two (z.1 0) (z.1 1) z.2.1
      rw [z.2.2] at h
      norm_num at h⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- The actual square-divisor roots defined by d²∣8, with d positive.
Math Workspace anchor: h-ce387824bae85930 -/
def pellEightSquareRoots : Finset ℕ := (Finset.Icc 1 8).filter (fun d=>d^2∣(8:ℕ))

/-- Exact positive-square-divisor characterization, with no omitted root.
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_square_roots (d : ℕ) : d∈pellEightSquareRoots ↔ 0<d ∧ d^2∣(8:ℕ) := by
  unfold pellEightSquareRoots
  rw [Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd,_⟩,h⟩; exact ⟨by omega,h⟩
  · rintro ⟨hd,h⟩
    have hsq := Nat.le_of_dvd (by decide : 0<(8:ℕ)) h
    have hm := Nat.mul_le_mul (show 1≤d by omega) (show d≤d from le_rfl)
    rw [pow_two] at hsq
    exact ⟨⟨by omega,by omega⟩,h⟩

/-- The actual two positive roots and their actual Möbius weights recover
exactly the primitive orbit count zero from the two full orbit counts.
This is a source-specific square-factor inversion, not a claim to have
proved the general inversion theorem for every form.
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_mobius_inversion : pellEightSquareRoots={1,2} ∧
    ArithmeticFunction.moebius 1=1 ∧ ArithmeticFunction.moebius 2= -1 ∧
    (pellExactPrimitiveOrbitCount 8:ℤ)=
      (∑ d∈pellEightSquareRoots, ArithmeticFunction.moebius d*(pellExactOrbitCount (8/(d:ℤ)^2):ℤ)) ∧
    (pellExactPrimitiveOrbitCount 8:ℤ)=(pellExactOrbitCount 8:ℤ)-(pellExactOrbitCount 2:ℤ) := by
  have hroots : pellEightSquareRoots={1,2} := by decide
  have h1 := ArithmeticFunction.moebius_apply_one
  have h2 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  obtain ⟨hr2,hr8,_,hp8⟩ := pell_eight_exact_orbit_counts
  refine ⟨hroots,h1,h2,?_,?_⟩
  · rw [hroots,hp8]
    rw [Finset.sum_insert (by decide : (1:ℕ)∉({2}:Finset ℕ)),Finset.sum_singleton,h1,h2]
    norm_num [hr2,hr8]
  · rw [hp8,hr8,hr2]; norm_num

private theorem eU : 1<pellCountU := by unfold pellCountU; linarith [Real.sqrt_nonneg 2]
private theorem eUp : 0<pellCountU := lt_trans zero_lt_one eU
private theorem es2 : 1<Real.sqrt 2 ∧ Real.sqrt 2<3/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hp := Real.sqrt_nonneg 2
  constructor
  · by_contra hh
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh)) (show 0≤1+Real.sqrt 2 by linarith)
    nlinarith only [hm,h]
  · by_contra hh
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh)) (show 0≤Real.sqrt 2+3/2 by linarith)
    nlinarith only [hm,h]
private theorem e_step (z : Fin 2→ℤ) :
    integerOrbitRoot (-Real.sqrt 2) (integerOrbitAct pellTwoOrbitGenerator z)=
      pellCountU*integerOrbitRoot (-Real.sqrt 2) z := by
  have hz : z=![z 0,z 1] := by funext i; fin_cases i <;> simp
  have h := (pell_two_basic_root_scaling (z 0) (z 1)).2
  rw [←hz] at h
  simpa [integerOrbitRoot,integerOrbitAct,pellCountU,pellTwoRootV,mul_comm] using h

/-- Original value-eight signed native matrix powers, from literal (4,2).
Math Workspace anchor: h-ce387824bae85930 -/
noncomputable def pellEightPoint (p : Bool×ℤ) : Fin 2→ℤ :=
  integerOrbitSignedPower pellTwoOrbitGenerator p.1 p.2 ![4,2]

/-- Exact and complete original point parametrization and no repetition.
The single full orbit is infinite, since these signed integer powers are
injective (in particular all nonnegative integer powers are distinct).
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_points (z : Fin 2→ℤ) :
    (z 0^2-2*z 1^2=8 ↔ ∃ p : Bool×ℤ, pellEightPoint p=z) ∧ Function.Injective pellEightPoint := by
  constructor
  · constructor
    · intro h
      have hz : z=![z 0,z 1] := by funext i; fin_cases i <;> simp
      obtain ⟨k,hk⟩ := (pell_norm_eight_full_orbit _ _).1 h
      rcases hk with hk|hk
      · exact ⟨(false,k),hk.symm.trans hz.symm⟩
      · exact ⟨(true,k),hk.symm.trans hz.symm⟩
    · rintro ⟨⟨ε,k⟩,rfl⟩
      have hb : integerOrbitForm 1 0 (-2) ![4,2]=8 := by norm_num [integerOrbitForm]
      have hp := (e_pow_pres k (![4,2]:Fin 2→ℤ)).trans hb
      cases ε
      · change (integerOrbitAct (pellTwoOrbitGenerator^k) ![4,2]) 0^2-2*(integerOrbitAct (pellTwoOrbitGenerator^k) ![4,2]) 1^2=8
        rw [e_form] at hp
        exact hp
      · change (-(integerOrbitAct (pellTwoOrbitGenerator^k) ![4,2])) 0^2-2*(-(integerOrbitAct (pellTwoOrbitGenerator^k) ![4,2])) 1^2=8
        simp only [Pi.neg_apply,neg_sq]
        rw [e_form] at hp
        exact hp
  · exact integer_orbit_signed_power_injective 1 0 (-2) pellTwoOrbitGenerator
      (Real.sqrt 2) (-Real.sqrt 2) pellCountU ![4,2]
      (by simp) (by simp) (by norm_num [integerOrbitForm]) eU e_step

/-- A direct infinite set proof for the actual original representations,
not merely infinitely many parameter labels; injection into true subtype.
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_actual_infinite : Infinite {z : Fin 2→ℤ // z 0^2-2*z 1^2=8} := by
  let f (k : ℤ) : {z : Fin 2→ℤ // z 0^2-2*z 1^2=8} :=
    ⟨pellEightPoint (false,k),(pell_eight_points _).1.2 ⟨(false,k),rfl⟩⟩
  have hi : Function.Injective f := by
    intro k l h
    have he := congrArg Subtype.val h
    change pellEightPoint (false,k)=pellEightPoint (false,l) at he
    exact congrArg Prod.snd ((pell_eight_points (![4,2]:Fin 2→ℤ)).2 he)
  exact Infinite.of_injective f hi

private noncomputable def ev (z : Fin 2→ℤ) : ℝ := pellTwoRootV (z 0) (z 1)
private noncomputable def eu (z : Fin 2→ℤ) : ℝ := pellTwoRootU (z 0) (z 1)
private theorem ev_prod (z : Fin 2→ℤ) (h : z 0^2-2*z 1^2=8) : eu z*ev z=8 := by
  have h' : (z 0:ℝ)^2-2*(z 1:ℝ)^2=8 := by exact_mod_cast h
  exact (pell_two_actual_root_coordinates _ _).1.trans h'
private theorem ev_eq (z : Fin 2→ℤ) : ev z=integerOrbitRoot (-Real.sqrt 2) z := by
  simp [ev,pellTwoRootV,integerOrbitRoot,mul_comm]
private theorem ev_pow (k : ℤ) : ev (pellEightPoint (false,k))=pellCountU^k*(4+2*Real.sqrt 2) := by
  change ev (integerOrbitAct (pellTwoOrbitGenerator^k) ![4,2])=pellCountU^k*(4+2*Real.sqrt 2)
  rw [ev_eq,integer_orbit_root_zpow _ _ _ eU e_step]
  simp [integerOrbitRoot,mul_comm]
private theorem eu_pow (k : ℤ) : eu (pellEightPoint (false,k))=pellCountU^(-k)*(4-2*Real.sqrt 2) := by
  let z := pellEightPoint (false,k)
  have hv : ev z=pellCountU^k*(4+2*Real.sqrt 2) := ev_pow k
  have hvp : 0<ev z := by rw [hv]; exact mul_pos (zpow_pos eUp _) (by linarith [es2.1])
  have hp := ev_prod z ((pell_eight_points z).1.2 ⟨(false,k),rfl⟩)
  have hbase : (4-2*Real.sqrt 2)*(4+2*Real.sqrt 2)=8 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have he : (pellCountU^(-k)*(4-2*Real.sqrt 2))*ev z=8 := by
    rw [hv,zpow_neg]
    calc
      _=(pellCountU^k)⁻¹*pellCountU^k*((4-2*Real.sqrt 2)*(4+2*Real.sqrt 2)) := by ring
      _=_ := by rw [inv_mul_cancel₀ (zpow_pos eUp k).ne',one_mul,hbase]
  exact mul_right_cancel₀ hvp.ne' (hp.trans he.symm)
private theorem e_unsigned_height (k : ℤ) :
    0<(pellEightPoint (false,k) 0:ℝ) ∧
    |(pellEightPoint (false,k) 1:ℝ)|<(pellEightPoint (false,k) 0:ℝ) ∧
    pellCountU^|k|/2≤(pellEightPoint (false,k) 0:ℝ) ∧
    (pellEightPoint (false,k) 0:ℝ)≤8*pellCountU^|k| := by
  let z := pellEightPoint (false,k)
  let v := ev z
  let u := eu z
  have hv : v=pellCountU^k*(4+2*Real.sqrt 2) := ev_pow k
  have hu : u=pellCountU^(-k)*(4-2*Real.sqrt 2) := eu_pow k
  have hv0 : 1<4+2*Real.sqrt 2 := by linarith [es2.1]
  have hv1 : 4+2*Real.sqrt 2<8 := by linarith [es2.2]
  have hu0 : 1<4-2*Real.sqrt 2 := by linarith [es2.2]
  have hu1 : 4-2*Real.sqrt 2<8 := by linarith [es2.1]
  have hvp : 0<v := by rw [hv]; exact mul_pos (zpow_pos eUp _) (by linarith)
  have hup : 0<u := by rw [hu]; exact mul_pos (zpow_pos eUp _) (by linarith)
  have hsum : v+u=2*(z 0:ℝ) := by unfold v u ev eu pellTwoRootV pellTwoRootU; ring
  have hx : 0<(z 0:ℝ) := by linarith only [hsum,hvp,hup]
  have hn := (pell_eight_points z).1.2 ⟨(false,k),rfl⟩
  have hnr : (z 0:ℝ)^2-2*(z 1:ℝ)^2=8 := by exact_mod_cast hn
  have hy : |(z 1:ℝ)|<(z 0:ℝ) := by
    have h := sq_lt_sq.mp (show (z 1:ℝ)^2<(z 0:ℝ)^2 by nlinarith [sq_nonneg (z 1:ℝ)])
    rwa [abs_of_pos hx] at h
  have hk1 := zpow_le_zpow_right₀ eU.le (le_abs_self k)
  have hk2 := zpow_le_zpow_right₀ eU.le (neg_le_abs k)
  have hvh : v≤8*pellCountU^|k| := by
    rw [hv]
    exact (mul_le_mul_of_nonneg_right hk1 (by linarith : 0≤4+2*Real.sqrt 2)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hv1.le (zpow_pos eUp _).le)
  have huh : u≤8*pellCountU^|k| := by
    rw [hu]
    exact (mul_le_mul_of_nonneg_right hk2 (by linarith : 0≤4-2*Real.sqrt 2)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu1.le (zpow_pos eUp _).le)
  have hlow : pellCountU^|k|≤v+u := by
    by_cases hk : 0≤k
    · rw [abs_of_nonneg hk]
      have h := mul_le_mul_of_nonneg_left hv0.le (zpow_pos eUp k).le
      rw [mul_one,←hv] at h
      linarith only [h,hup]
    · rw [abs_of_neg (lt_of_not_ge hk)]
      have h := mul_le_mul_of_nonneg_left hu0.le (zpow_pos eUp (-k)).le
      rw [mul_one,←hu] at h
      linarith only [h,hvp]
  exact ⟨hx,hy,by linarith only [hlow,hsum],by linarith only [hvh,huh,hsum]⟩

/-- Actual coordinate heights of every original signed matrix-power point,
with a uniform positive two-sided exponent bound, independently proved.
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_height (p : Bool×ℤ) :
    |(pellEightPoint p 1:ℝ)|≤|(pellEightPoint p 0:ℝ)| ∧
    pellCountU^|p.2|/2≤|(pellEightPoint p 0:ℝ)| ∧
    |(pellEightPoint p 0:ℝ)|≤8*pellCountU^|p.2| := by
  rcases p with ⟨ε,k⟩
  obtain ⟨hx,hy,hl,hh⟩ := e_unsigned_height k
  cases ε
  · simp only [abs_of_pos hx]; exact ⟨hy.le,hl,hh⟩
  · have he : pellEightPoint (true,k)= -(pellEightPoint (false,k)) := rfl
    rw [he]
    simp only [Pi.neg_apply,Int.cast_neg,abs_neg,abs_of_pos hx]
    exact ⟨hy.le,hl,hh⟩

private theorem e_coord_bound (R : ℝ) (x : ℤ) :
    (-⌊R⌋≤x ∧ x≤⌊R⌋) ↔ |(x:ℝ)|≤R := by
  constructor
  · rintro ⟨hl,hh⟩
    have hn : -x≤⌊R⌋ := by omega
    have hnr := Int.le_floor.mp hn
    push_cast at hnr
    exact abs_le.mpr ⟨by linarith only [hnr],Int.le_floor.mp hh⟩
  · intro h
    have hp := abs_le.mp h
    have hn : ((-x:ℤ):ℝ)≤R := by push_cast; linarith only [hp.1]
    have hi := Int.le_floor.mpr hn
    exact ⟨by omega,Int.le_floor.mpr hp.2⟩

/-- Actual finite box of all original represented-value-eight integer
vectors, by coordinate intervals and the exact equation. This definition is
valid for every real height, not just the asymptotic regime.
Math Workspace anchor: h-ce387824bae85930 -/
noncomputable def pellEightBox (R : ℝ) : Finset (Fin 2→ℤ) :=
  (((Finset.Icc (-⌊R⌋) ⌊R⌋) ×ˢ (Finset.Icc (-⌊R⌋) ⌊R⌋)).filter
    (fun p : ℤ×ℤ=>p.1^2-2*p.2^2=8)).image (fun p=>![p.1,p.2])

/-- Actual primitive box, defined by the original coordinate gcd.
Math Workspace anchor: h-ce387824bae85930 -/
noncomputable def pellEightPrimitiveBox (R : ℝ) : Finset (Fin 2→ℤ) :=
  (pellEightBox R).filter (fun z=>Int.gcd (z 0) (z 1)=1)

/-- Original coordinate membership exactly, including all heights.
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_box_membership (R : ℝ) (z : Fin 2→ℤ) :
    z∈pellEightBox R ↔ z 0^2-2*z 1^2=8 ∧ |(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R := by
  classical
  unfold pellEightBox
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hh,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,hn⟩ := Finset.mem_filter.mp hh
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp he
    exact ⟨hn,(e_coord_bound _ _).1 (Finset.mem_Icc.mp hx),(e_coord_bound _ _).1 (Finset.mem_Icc.mp hy)⟩
  · rintro ⟨hn,hx,hy⟩
    refine Finset.mem_image.mpr ⟨(z 0,z 1),?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ((e_coord_bound _ _).2 hx),Finset.mem_Icc.mpr ((e_coord_bound _ _).2 hy)⟩,hn⟩
    · funext i; fin_cases i <;> simp

/-- The original primitive point count vanishes for every real height R,
while the whole equation has genuine infinitely many actual solutions.
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_primitive_box_empty (R : ℝ) : pellEightPrimitiveBox R=∅ := by
  classical
  ext z
  simp only [pellEightPrimitiveBox,Finset.mem_filter,Finset.notMem_empty,iff_false]
  rintro ⟨hz,hg⟩
  have h := pell_norm_eight_gcd_two (z 0) (z 1) ((pell_eight_box_membership R z).1 hz).1
  rw [hg] at h
  norm_num at h

private noncomputable def elow (R : ℝ) : ℤ := ⌊Real.log (R/8)/Real.log pellCountU⌋
private noncomputable def ehigh (R : ℝ) : ℤ := ⌊Real.log (2*R)/Real.log pellCountU⌋
private theorem er_nonneg (R : ℝ) (hR : 8≤R) : 0≤elow R ∧ 0≤ehigh R := by
  exact ⟨Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos eU).le),
    Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos eU).le)⟩
private theorem er_iff (k : ℤ) (r : ℝ) (hr : 0<r) :
    k≤⌊Real.log r/Real.log pellCountU⌋ ↔ pellCountU^k≤r := by
  rw [←Real.log_le_log_iff (zpow_pos eUp _) hr,Real.log_zpow,Int.le_floor,le_div_iff₀ (Real.log_pos eU)]
private theorem er_low (R : ℝ) (hR : 8≤R) (p : Bool×ℤ) (hp : |p.2|≤elow R) :
    |(pellEightPoint p 0:ℝ)|≤R ∧ |(pellEightPoint p 1:ℝ)|≤R := by
  have hl := (er_iff _ _ (show 0<R/8 by linarith)).1 hp
  obtain ⟨hy,_,hx⟩ := pell_eight_height p
  have he : |(pellEightPoint p 0:ℝ)|≤R := by linarith only [hl,hx]
  exact ⟨he,hy.trans he⟩
private theorem er_high (R : ℝ) (hR : 8≤R) (p : Bool×ℤ) (hp : |(pellEightPoint p 0:ℝ)|≤R) : |p.2|≤ehigh R := by
  apply (er_iff _ _ (show 0<2*R by linarith)).2
  have hh := (pell_eight_height p).2.1
  linarith only [hp,hh]
private noncomputable def erange (m : ℤ) : Finset (Bool×ℤ) := Finset.univ ×ˢ Finset.Icc (-m) m
private theorem erange_card (m : ℤ) (hm : 0≤m) : ((erange m).card:ℤ)=4*m+2 := by
  unfold erange
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool,Int.natCast_mul]
  rw [Int.card_Icc_of_le (-m) m (by omega)]
  ring

/-- Bounds for the actual all-point finite coordinate sets from true signed
integer power ranges. Both interval cardinalities are calculated exactly.
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_count_sandwich (R : ℝ) (hR : 8≤R) :
    4*elow R+2≤((pellEightBox R).card:ℤ) ∧ ((pellEightBox R).card:ℤ)≤4*ehigh R+2 := by
  classical
  obtain ⟨hl,hh⟩ := er_nonneg R hR
  have hsub1 : (erange (elow R)).image pellEightPoint ⊆ pellEightBox R := by
    intro z hz
    obtain ⟨⟨ε,k⟩,hk,rfl⟩ := Finset.mem_image.mp hz
    have hkv : -elow R≤k ∧ k≤elow R := by simpa [erange] using hk
    have hn := (pell_eight_points _).1.2 ⟨(ε,k),rfl⟩
    exact (pell_eight_box_membership R _).2 ⟨hn,er_low R hR _ (abs_le.mpr hkv)⟩
  have hsub2 : pellEightBox R ⊆ (erange (ehigh R)).image pellEightPoint := by
    intro z hz
    obtain ⟨hn,hx,hy⟩ := (pell_eight_box_membership R z).1 hz
    obtain ⟨⟨ε,k⟩,rfl⟩ := (pell_eight_points _).1.1 hn
    have hk := abs_le.mp (er_high R hR (ε,k) hx)
    exact Finset.mem_image.mpr ⟨(ε,k),by simpa [erange] using hk,rfl⟩
  have hi := (pell_eight_points (![4,2]:Fin 2→ℤ)).2
  have h1 := Finset.card_le_card hsub1
  rw [Finset.card_image_of_injective _ hi] at h1
  have h2 := Finset.card_le_card hsub2
  rw [Finset.card_image_of_injective _ hi] at h2
  have h1' : ((erange (elow R)).card:ℤ)≤((pellEightBox R).card:ℤ) := by exact_mod_cast h1
  have h2' : ((pellEightBox R).card:ℤ)≤((erange (ehigh R)).card:ℤ) := by exact_mod_cast h2
  rw [erange_card _ hl] at h1'
  rw [erange_card _ hh] at h2'
  exact ⟨h1',h2'⟩

/-- The actual complete representation count has the original logarithmic
main term with an explicit uniform error, while the original primitive
count is exactly zero at every height. No unproved general count theorem
is used to infer this special case.
Math Workspace anchor: h-ce387824bae85930 -/
theorem pell_eight_log_main_term (R : ℝ) (hR : 8≤R) :
    (pellEightPrimitiveBox R).card=0 ∧
    |((pellEightBox R).card:ℝ)-4*Real.log R/Real.log pellCountU|≤
      4*(1+Real.log 8/Real.log pellCountU+Real.log 2/Real.log pellCountU)+2 := by
  have hRp : 0<R := by linarith
  let L := Real.log R/Real.log pellCountU
  let D := Real.log 8/Real.log pellCountU
  let E := Real.log 2/Real.log pellCountU
  have hD : 0≤D := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos eU).le
  have hE : 0≤E := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos eU).le
  have hlo : L-D<(elow R:ℝ)+1 := by
    have h := Int.lt_floor_add_one (Real.log (R/8)/Real.log pellCountU)
    change Real.log (R/8)/Real.log pellCountU<(elow R:ℝ)+1 at h
    rw [Real.log_div hRp.ne' (by norm_num : (8:ℝ)≠0),sub_div] at h
    exact h
  have hhi : (ehigh R:ℝ)≤L+E := by
    have h := Int.floor_le (Real.log (2*R)/Real.log pellCountU)
    change (ehigh R:ℝ)≤Real.log (2*R)/Real.log pellCountU at h
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hRp.ne',add_div] at h
    change (ehigh R:ℝ)≤E+L at h
    linarith only [h]
  obtain ⟨ha,hb⟩ := pell_eight_count_sandwich R hR
  have ha' : 4*(elow R:ℝ)+2≤((pellEightBox R).card:ℝ) := by exact_mod_cast ha
  have hb' : ((pellEightBox R).card:ℝ)≤4*(ehigh R:ℝ)+2 := by exact_mod_cast hb
  refine ⟨by rw [pell_eight_primitive_box_empty,Finset.card_empty],?_⟩
  have he : 4*Real.log R/Real.log pellCountU=4*L := by dsimp [L]; ring
  rw [he]
  change |((pellEightBox R).card:ℝ)-4*L|≤4*(1+D+E)+2
  apply abs_le.mpr
  constructor <;> linarith only [ha',hb',hlo,hhi,hD,hE]

#check pellExactOrbitSetoid
#print axioms pellExactOrbitSetoid
#check pellExactOrbitCount
#print axioms pellExactOrbitCount
#check pellExactPrimitiveOrbitCount
#print axioms pellExactPrimitiveOrbitCount
#check pell_eight_exact_orbit_counts
#print axioms pell_eight_exact_orbit_counts
#check pellEightSquareRoots
#print axioms pellEightSquareRoots
#check pell_eight_square_roots
#print axioms pell_eight_square_roots
#check pell_eight_mobius_inversion
#print axioms pell_eight_mobius_inversion
#check pellEightPoint
#print axioms pellEightPoint
#check pell_eight_points
#print axioms pell_eight_points
#check pell_eight_actual_infinite
#print axioms pell_eight_actual_infinite
#check pell_eight_height
#print axioms pell_eight_height
#check pellEightBox
#print axioms pellEightBox
#check pellEightPrimitiveBox
#print axioms pellEightPrimitiveBox
#check pell_eight_box_membership
#print axioms pell_eight_box_membership
#check pell_eight_primitive_box_empty
#print axioms pell_eight_primitive_box_empty
#check pell_eight_count_sandwich
#print axioms pell_eight_count_sandwich
#check pell_eight_log_main_term
#print axioms pell_eight_log_main_term

end MathLibrary.ClassicalNumberTheory
