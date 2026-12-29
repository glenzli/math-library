import MathLibrary.AnalyticCombinatorics.TreeDiameterBound

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries
open scoped Classical
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
abbrev DegreeMarkRing := MvPolynomial ℕ ℚ

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def degreeMarkVariable (J : Finset ℕ) (r : ℕ) : DegreeMarkRing :=
  if r∈J then MvPolynomial.X r else 1

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def degreeMarkCount (n : ℕ) (T : LabelledTree (Fin n)) (r : ℕ) : ℕ :=
  (univ.filter (fun v : Fin n => T.val.degree v-1=r)).card

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def treeDegreeMarkWeight (n : ℕ) (J : Finset ℕ) (T : LabelledTree (Fin n)) : DegreeMarkRing :=
  ∏ v : Fin n,degreeMarkVariable J (T.val.degree v-1)

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem treeDegreeMarkWeight_by_type (n : ℕ) (J : Finset ℕ) (T : LabelledTree (Fin n)) :
    treeDegreeMarkWeight n J T=∏ r∈J,(MvPolynomial.X r : DegreeMarkRing)^(degreeMarkCount n T r) := by
  unfold treeDegreeMarkWeight degreeMarkVariable degreeMarkCount
  rw [←prod_filter,←prod_fiberwise_eq_prod_filter' univ J (fun v : Fin n => T.val.degree v-1)
    (fun r => (MvPolynomial.X r : DegreeMarkRing))]
  simp_rw [prod_const]

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def actualDegreeMarkedPGF (n : ℕ) (J : Finset ℕ) : DegreeMarkRing :=
  MvPolynomial.C (1/(labelledTreeCount n:ℚ)) * ∑ T : LabelledTree (Fin n), treeDegreeMarkWeight n J T

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def degreeMarkSingleBox (J : Finset ℕ) : PowerSeries DegreeMarkRing :=
  PowerSeries.mk (fun k => degreeMarkVariable J k * MvPolynomial.C (1/(k.factorial:ℚ)))

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem degreeMarkSingleBox_coeff (J : Finset ℕ) (k : ℕ) :
    coeff k (degreeMarkSingleBox J)=degreeMarkVariable J k * MvPolynomial.C (1/(k.factorial:ℚ)) := by
  simp [degreeMarkSingleBox]

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem degreeMarkSingleBox_exp (J : Finset ℕ) :
    degreeMarkSingleBox J=PowerSeries.exp DegreeMarkRing+
      ∑ r∈J,PowerSeries.monomial r ((MvPolynomial.X r-1)*MvPolynomial.C (1/(r.factorial:ℚ))) := by
  apply PowerSeries.ext
  intro k
  rw [degreeMarkSingleBox_coeff,map_add,map_sum,PowerSeries.coeff_exp]
  change degreeMarkVariable J k * MvPolynomial.C (1/(k.factorial:ℚ))=
    MvPolynomial.C (1/(k.factorial:ℚ))+
    ∑ r∈J,coeff k (PowerSeries.monomial r ((MvPolynomial.X r-1)*MvPolynomial.C (1/(r.factorial:ℚ))))
  simp_rw [PowerSeries.coeff_monomial,eq_comm (a:=k)]
  rw [sum_ite_eq',degreeMarkVariable]
  split <;> simp_all
  ring

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def treeOccupancyExponent (n : ℕ) (T : LabelledTree (Fin n)) : Fin n →₀ ℕ :=
  pruferExponent n (fun v => T.val.degree v)

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem treeOccupancyExponent_apply (n : ℕ) (T : LabelledTree (Fin n)) (v : Fin n) :
    treeOccupancyExponent n T v=T.val.degree v-1 :=
  pruferExponent_apply n _ v

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem treeOccupancyExponent_mem (n : ℕ) (hn : 2≤n) (T : LabelledTree (Fin n)) :
    treeOccupancyExponent n T∈finsuppAntidiag (univ : Finset (Fin n)) (n-2) := by
  rw [mem_finsuppAntidiag]
  exact ⟨by simp_rw [treeOccupancyExponent_apply]; exact prufer_actualDegree_exponent_sum n hn T,subset_univ _⟩

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def occupancyMarkWeight (n : ℕ) (J : Finset ℕ) (l : Fin n →₀ ℕ) : DegreeMarkRing :=
  ∏ v : Fin n,degreeMarkVariable J (l v)

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem treeDegreeMarkWeight_occupancy (n : ℕ) (J : Finset ℕ) (T : LabelledTree (Fin n)) :
    treeDegreeMarkWeight n J T=occupancyMarkWeight n J (treeOccupancyExponent n T) := by
  simp [treeDegreeMarkWeight,occupancyMarkWeight,treeOccupancyExponent_apply]

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem treeOccupancy_fiber_card (n : ℕ) (hn : 2≤n) (l : Fin n →₀ ℕ)
    (hl : l∈finsuppAntidiag (univ : Finset (Fin n)) (n-2)) :
    (univ.filter (fun T : LabelledTree (Fin n) => treeOccupancyExponent n T=l)).card =
      (n-2).factorial/(∏ v : Fin n,(l v).factorial) := by
  let d : Fin n → ℕ := fun v => l v+1
  have hd (v : Fin n) : 0<d v := by simp [d]
  have hs : ∑ v : Fin n,d v=2*n-2 := by
    have hsum := (mem_finsuppAntidiag.mp hl).1
    dsimp [d]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hsum]
    change n-2+n=2*n-2
    omega
  have he (T : LabelledTree (Fin n)) :
      treeOccupancyExponent n T=l ↔ ∀ v,T.val.degree v=d v := by
    constructor
    · intro h v
      have hh := DFunLike.congr_fun h v
      rw [treeOccupancyExponent_apply] at hh
      have hp := prufer_actualDegree_pos n hn T v
      dsimp [d]
      omega
    · intro h
      ext v
      rw [treeOccupancyExponent_apply,h v]
      simp [d]
  have hfilter : (univ.filter (fun T : LabelledTree (Fin n) => treeOccupancyExponent n T=l))=
      (univ.filter (fun T : LabelledTree (Fin n) => ∀ v,T.val.degree v=d v)) := by
    ext T
    simp [he]
  rw [hfilter]
  letI : Fintype (PruferDegreeFiber n d) := by unfold PruferDegreeFiber; infer_instance
  have he' : (univ.filter (fun T : LabelledTree (Fin n) => ∀ v,T.val.degree v=d v)).card =
      pruferDegreeCount n d := by
    rw [pruferDegreeCount,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun T : LabelledTree (Fin n) => ∀ v,T.val.degree v=d v)).symm
  rw [he',prufer_degree_formula n hn d hd hs]
  simp [d]

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem treeDegreeMarkWeight_sum_fibers (n : ℕ) (hn : 2≤n) (J : Finset ℕ) :
    (∑ T : LabelledTree (Fin n),treeDegreeMarkWeight n J T)=
      ∑ l∈finsuppAntidiag (univ : Finset (Fin n)) (n-2),
        MvPolynomial.C (((n-2).factorial/(∏ v : Fin n,(l v).factorial):ℕ):ℚ) *
          occupancyMarkWeight n J l := by
  simp_rw [treeDegreeMarkWeight_occupancy]
  rw [←sum_fiberwise_of_maps_to' (fun T _ => treeOccupancyExponent_mem n hn T) (occupancyMarkWeight n J)]
  apply sum_congr rfl
  intro l hl
  rw [sum_const,treeOccupancy_fiber_card n hn l hl,nsmul_eq_mul]
  rfl

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem degreeMarkSingleBox_power_coeff (n : ℕ) (J : Finset ℕ) (m : ℕ) :
    coeff m (degreeMarkSingleBox J^n)=
      ∑ l∈finsuppAntidiag (univ : Finset (Fin n)) m,
        occupancyMarkWeight n J l * MvPolynomial.C ((1:ℚ)/(∏ v : Fin n,((l v).factorial:ℚ))) := by
  rw [←show (∏ _v : Fin n,degreeMarkSingleBox J)=degreeMarkSingleBox J^n by simp,PowerSeries.coeff_prod]
  apply sum_congr rfl
  intro l hl
  simp_rw [degreeMarkSingleBox_coeff,Finset.prod_mul_distrib,←map_prod]
  rw [←show (∏ v : Fin n,degreeMarkVariable J (l v))=occupancyMarkWeight n J l from rfl,
    prod_div_distrib,prod_const_one]

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem degreeMarkedPGF_general (n : ℕ) (hn : 2≤n) (J : Finset ℕ) :
    actualDegreeMarkedPGF n J =
      MvPolynomial.C (((n-2).factorial:ℚ)/(n:ℚ)^(n-2)) * coeff (n-2) (degreeMarkSingleBox J^n) := by
  rw [actualDegreeMarkedPGF,treeDegreeMarkWeight_sum_fibers n hn J,degreeMarkSingleBox_power_coeff,
    cayley_unrooted n hn,Nat.cast_pow,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro l hl
  have hsum := (mem_finsuppAntidiag.mp hl).1
  have hdiv := Nat.prod_factorial_dvd_factorial_sum (univ : Finset (Fin n)) l
  rw [hsum] at hdiv
  have hne : ((∏ v : Fin n,(l v).factorial:ℕ):ℚ)≠0 := by positivity
  rw [Nat.cast_div hdiv hne,Nat.cast_prod]
  calc
    _ = MvPolynomial.C ((1/(n:ℚ)^(n-2))*((n-2).factorial:ℚ)/(∏ v : Fin n,((l v).factorial:ℚ))) * occupancyMarkWeight n J l := by
      rw [show (1/(n:ℚ)^(n-2))*((n-2).factorial:ℚ)/(∏ v : Fin n,((l v).factorial:ℚ)) =
        (1/(n:ℚ)^(n-2))*(((n-2).factorial:ℚ)/(∏ v : Fin n,((l v).factorial:ℚ))) by ring,MvPolynomial.C_mul]
      ring
    _ = _ := by
      rw [show (1/(n:ℚ)^(n-2))*((n-2).factorial:ℚ)/(∏ v : Fin n,((l v).factorial:ℚ)) =
        (((n-2).factorial:ℚ)/(n:ℚ)^(n-2))*(1/(∏ v : Fin n,((l v).factorial:ℚ))) by ring,MvPolynomial.C_mul]
      ring


/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def twoDegreeMarks : Finset ℕ := {0,1}

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def leafMark : DegreeMarkRing := MvPolynomial.X 0

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def degreeTwoMark : DegreeMarkRing := MvPolynomial.X 1

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem twoDegreeBox_initial :
    coeff 0 (degreeMarkSingleBox twoDegreeMarks)=leafMark ∧
    coeff 1 (degreeMarkSingleBox twoDegreeMarks)=degreeTwoMark ∧
    coeff 2 (degreeMarkSingleBox twoDegreeMarks)=MvPolynomial.C (1/2:ℚ) ∧
    coeff 3 (degreeMarkSingleBox twoDegreeMarks)=MvPolynomial.C (1/6:ℚ) := by
  simp [degreeMarkSingleBox_coeff,twoDegreeMarks,degreeMarkVariable,leafMark,degreeTwoMark,Nat.factorial]

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem fiveDegreeBox_cube_coeff :
    coeff 3 (degreeMarkSingleBox twoDegreeMarks^5)=
      MvPolynomial.C (5/6:ℚ)*leafMark^4+
      MvPolynomial.C (10:ℚ)*leafMark^3*degreeTwoMark+
      MvPolynomial.C (10:ℚ)*leafMark^2*degreeTwoMark^3 := by
  obtain ⟨h0,h1,h2,h3⟩ := twoDegreeBox_initial
  rw [show (5:ℕ)=4+1 by rfl,pow_succ,show (4:ℕ)=3+1 by rfl,pow_succ,
    show (3:ℕ)=2+1 by rfl,pow_succ,pow_two]
  simp only [PowerSeries.coeff_mul,Nat.sum_antidiagonal_succ]
  norm_num [h0,h1,h2,h3,←MvPolynomial.C_mul,←MvPolynomial.C_add]
  ring_nf
  have h10 : MvPolynomial.C (10:ℚ)=(10:DegreeMarkRing) := by exact map_ofNat MvPolynomial.C 10
  have he : MvPolynomial.C (1/2:ℚ)*(20:DegreeMarkRing)=10 := by
    rw [←show MvPolynomial.C (20:ℚ)=(20:DegreeMarkRing) by exact map_ofNat MvPolynomial.C 20,←MvPolynomial.C_mul]
    norm_num
    exact h10
  have he' : MvPolynomial.C (1/6:ℚ)*(5:DegreeMarkRing)=MvPolynomial.C (5/6:ℚ) := by
    rw [←show MvPolynomial.C (5:ℚ)=(5:DegreeMarkRing) by exact map_ofNat MvPolynomial.C 5,←MvPolynomial.C_mul]
    norm_num
  rw [h10]
  calc
    _ = leafMark^2*degreeTwoMark^3*10 + leafMark^3*degreeTwoMark*(MvPolynomial.C (1/2:ℚ)*20) +
      leafMark^4*(MvPolynomial.C (1/6:ℚ)*5) := by ring
    _ = _ := by rw [he,he']

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem fiveDegreeMarkedPGF_egf :
    actualDegreeMarkedPGF 5 twoDegreeMarks =
      MvPolynomial.C (1/25:ℚ)*(leafMark^4+12*leafMark^3*degreeTwoMark+12*leafMark^2*degreeTwoMark^3) := by
  rw [degreeMarkedPGF_general 5 (by omega),show 5-2=3 by rfl,fiveDegreeBox_cube_coeff]
  norm_num [Nat.factorial]
  have h56 : (MvPolynomial.C (6/125:ℚ):DegreeMarkRing)*MvPolynomial.C (5/6:ℚ)=MvPolynomial.C (1/25:ℚ) := by
    rw [←MvPolynomial.C_mul]; norm_num
  have h10 : (MvPolynomial.C (6/125:ℚ):DegreeMarkRing)*MvPolynomial.C 10=MvPolynomial.C (1/25:ℚ)*12 := by
    rw [←show MvPolynomial.C (12:ℚ)=(12:DegreeMarkRing) by exact map_ofNat MvPolynomial.C 12,←MvPolynomial.C_mul,←MvPolynomial.C_mul]; norm_num
  calc
    _ = (MvPolynomial.C (6/125:ℚ)*MvPolynomial.C (5/6:ℚ))*leafMark^4+
      (MvPolynomial.C (6/125:ℚ)*MvPolynomial.C 10)*leafMark^3*degreeTwoMark+
      (MvPolynomial.C (6/125:ℚ)*MvPolynomial.C 10)*leafMark^2*degreeTwoMark^3 := by ring
    _ = _ := by rw [h56,h10]; ring

/- Computable finite word counts: no evaluation of noncomputable graph instances.
   All three repetition patterns are checked by the Lean kernel. -/
/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def smallWordType (f : Fin 3 → Fin 5) : Fin 3 :=
  if f 0=f 1 ∧ f 1=f 2 then 0
  else if f 0=f 1 ∨ f 0=f 2 ∨ f 1=f 2 then 1 else 2

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def smallWordOccupancy (f : Fin 3 → Fin 5) (v : Fin 5) : ℕ :=
  (Finset.univ.filter (fun i : Fin 3 => f i=v)).card

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def smallWordMarkCount (f : Fin 3 → Fin 5) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin 5 => smallWordOccupancy f v=r)).card

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem smallWord_repetition_counts :
    (univ.filter (fun f : Fin 3→Fin 5 => smallWordType f=0)).card=5 ∧
    (univ.filter (fun f : Fin 3→Fin 5 => smallWordType f=1)).card=60 ∧
    (univ.filter (fun f : Fin 3→Fin 5 => smallWordType f=2)).card=60 := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem smallWord_repetition_marks :
    ∀ f : Fin 3→Fin 5,
      (smallWordType f=0 → smallWordMarkCount f 0=4 ∧ smallWordMarkCount f 1=0) ∧
      (smallWordType f=1 → smallWordMarkCount f 0=3 ∧ smallWordMarkCount f 1=1) ∧
      (smallWordType f=2 → smallWordMarkCount f 0=2 ∧ smallWordMarkCount f 1=3) := by
  decide

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def smallWordMarkWeight (f : Fin 3→Fin 5) : DegreeMarkRing :=
  leafMark^(smallWordMarkCount f 0)*degreeTwoMark^(smallWordMarkCount f 1)

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
def smallWordTypeWeight (i : Fin 3) : DegreeMarkRing :=
  if i=0 then leafMark^4
  else if i=1 then leafMark^3*degreeTwoMark else leafMark^2*degreeTwoMark^3

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem smallWordMarkWeight_eq_type (f : Fin 3→Fin 5) :
    smallWordMarkWeight f=smallWordTypeWeight (smallWordType f) := by
  obtain ⟨h0,h1,h2⟩ := smallWord_repetition_marks f
  have he : smallWordType f=0 ∨ smallWordType f=1 ∨ smallWordType f=2 := by
    have h := (smallWordType f).isLt
    omega
  rcases he with he|he|he
  · obtain ⟨ha,hb⟩ := h0 he
    simp [smallWordMarkWeight,smallWordTypeWeight,he,ha,hb]
  · obtain ⟨ha,hb⟩ := h1 he
    simp [smallWordMarkWeight,smallWordTypeWeight,he,ha,hb]
  · obtain ⟨ha,hb⟩ := h2 he
    simp [smallWordMarkWeight,smallWordTypeWeight,he,ha,hb]

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem smallWordMark_sum :
    (∑ f : Fin 3→Fin 5,smallWordMarkWeight f)=
      5*leafMark^4+60*leafMark^3*degreeTwoMark+60*leafMark^2*degreeTwoMark^3 := by
  simp_rw [smallWordMarkWeight_eq_type]
  rw [←sum_fiberwise_of_maps_to' (fun _ _ => mem_univ _) smallWordTypeWeight]
  simp_rw [sum_const,nsmul_eq_mul]
  obtain ⟨hc0,hc1,hc2⟩ := smallWord_repetition_counts
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change ((univ.filter (fun f : Fin 3→Fin 5 => smallWordType f=0)).card:DegreeMarkRing)*
      smallWordTypeWeight 0+
      (((univ.filter (fun f : Fin 3→Fin 5 => smallWordType f=1)).card:DegreeMarkRing)*smallWordTypeWeight 1+
      ((univ.filter (fun f : Fin 3→Fin 5 => smallWordType f=2)).card:DegreeMarkRing)*smallWordTypeWeight 2)=_
  rw [hc0,hc1,hc2]
  simp [smallWordTypeWeight]
  ring

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem smallWordMarkCount_tree (T : LabelledTree (Fin 5)) (r : ℕ) :
    smallWordMarkCount (pruferBijection 5 (by omega) T) r=degreeMarkCount 5 T r := by
  unfold smallWordMarkCount degreeMarkCount smallWordOccupancy
  simp_rw [pruferBijection_occurrences 5 (by omega) T]

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem treeDegreeMark_eq_smallWord (T : LabelledTree (Fin 5)) :
    treeDegreeMarkWeight 5 twoDegreeMarks T=smallWordMarkWeight (pruferBijection 5 (by omega) T) := by
  rw [treeDegreeMarkWeight_by_type,smallWordMarkWeight,smallWordMarkCount_tree,smallWordMarkCount_tree]
  simp [twoDegreeMarks,leafMark,degreeTwoMark,prod_insert]

/-- Math Workspace anchor: h-c4658885c07e2b67 -/
theorem fiveDegreeMarkedPGF_direct :
    actualDegreeMarkedPGF 5 twoDegreeMarks =
      MvPolynomial.C (1/25:ℚ)*(leafMark^4+12*leafMark^3*degreeTwoMark+12*leafMark^2*degreeTwoMark^3) := by
  rw [actualDegreeMarkedPGF,cayley_unrooted 5 (by omega)]
  simp_rw [treeDegreeMark_eq_smallWord]
  rw [(pruferBijection 5 (by omega)).sum_comp,smallWordMark_sum]
  norm_num
  have h5 : MvPolynomial.C (1/125:ℚ)*(5:DegreeMarkRing)=MvPolynomial.C (1/25:ℚ) := by
    rw [←show MvPolynomial.C (5:ℚ)=(5:DegreeMarkRing) by exact map_ofNat MvPolynomial.C 5,←MvPolynomial.C_mul]; norm_num
  have h60 : MvPolynomial.C (1/125:ℚ)*(60:DegreeMarkRing)=MvPolynomial.C (1/25:ℚ)*12 := by
    rw [←show MvPolynomial.C (60:ℚ)=(60:DegreeMarkRing) by exact map_ofNat MvPolynomial.C 60,
      ←show MvPolynomial.C (12:ℚ)=(12:DegreeMarkRing) by exact map_ofNat MvPolynomial.C 12,←MvPolynomial.C_mul,←MvPolynomial.C_mul]; norm_num
  calc
    _ = (MvPolynomial.C (1/125:ℚ)*5)*leafMark^4+
      (MvPolynomial.C (1/125:ℚ)*60)*leafMark^3*degreeTwoMark+
      (MvPolynomial.C (1/125:ℚ)*60)*leafMark^2*degreeTwoMark^3 := by ring
    _ = _ := by rw [h5,h60]; ring

end
end MathLibrary.AnalyticCombinatorics
