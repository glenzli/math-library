import MathLibrary.DifferentialGeometry.RotationNullity

namespace MathLibrary.DifferentialGeometry.CliffordIndex

open Set Module
open scoped Topology Real BigOperators
noncomputable section

open MathLibrary.DifferentialGeometry.CliffordMinimal (α₀ radius_squares)
open MathLibrary.DifferentialGeometry.RotationNullity
  (Product UnitPoint basisPoint basisPoint_read coordinateSpace coordinateSpace_dimension)

/-- The actual radii of the verified minimal S² x S³ member in the
source's eigenvalue formula. The preceding sphere-spectrum theorem
is the designated input to this calculation. -/
def eigenvalue (l k : ℕ) : ℝ :=
  (l:ℝ)*((l:ℝ)+1)/(Real.cos α₀)^2+
  (k:ℝ)*((k:ℝ)+2)/(Real.sin α₀)^2

theorem eigenvalue_formula (l k : ℕ) :
    eigenvalue l k=(5/2:ℝ)*(l:ℝ)*((l:ℝ)+1)+(5/3:ℝ)*(k:ℝ)*((k:ℝ)+2) := by
  rw [eigenvalue,radius_squares.1,radius_squares.2]
  ring

theorem low_values : eigenvalue 0 0=0 ∧ eigenvalue 1 0=5 ∧
    eigenvalue 0 1=5 ∧ eigenvalue 1 1=10 ∧
    eigenvalue 2 0=15 ∧ eigenvalue 0 2=40/3 := by
  norm_num [eigenvalue_formula]

theorem first_high (l k : ℕ) (hl : 2≤l) : 10<eigenvalue l k := by
  have hL : (2:ℝ)≤(l:ℝ) := by exact_mod_cast hl
  have H : (6:ℝ)≤(l:ℝ)*((l:ℝ)+1) := by
    calc
      _ = (2:ℝ)*3 := by norm_num
      _ ≤ _ := mul_le_mul hL (by linarith) (by norm_num) (by linarith)
  have K : 0≤(k:ℝ)*((k:ℝ)+2) := by positivity
  rw [eigenvalue_formula]
  nlinarith

theorem second_high (l k : ℕ) (hk : 2≤k) : 10<eigenvalue l k := by
  have hK : (2:ℝ)≤(k:ℝ) := by exact_mod_cast hk
  have H : (8:ℝ)≤(k:ℝ)*((k:ℝ)+2) := by
    calc
      _ = (2:ℝ)*4 := by norm_num
      _ ≤ _ := mul_le_mul hK (by linarith) (by norm_num) (by linarith)
  have L : 0≤(l:ℝ)*((l:ℝ)+1) := by positivity
  rw [eigenvalue_formula]
  nlinarith

theorem negative_modes (l k : ℕ) :
    eigenvalue l k<10 ↔ (l=0 ∧ k=0) ∨ (l=1 ∧ k=0) ∨ (l=0 ∧ k=1) := by
  constructor
  · intro h
    have H₁ : l≤1 := by
      by_contra hn
      have H := first_high l k (by omega)
      linarith
    have H₂ : k≤1 := by
      by_contra hn
      have H := second_high l k (by omega)
      linarith
    interval_cases l <;> interval_cases k <;> norm_num [eigenvalue_formula] at *
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num [eigenvalue_formula]

theorem zero_modes (l k : ℕ) : eigenvalue l k=10 ↔ l=1 ∧ k=1 := by
  constructor
  · intro h
    have H₁ : l≤1 := by
      by_contra hn
      have H := first_high l k (by omega)
      linarith
    have H₂ : k≤1 := by
      by_contra hn
      have H := second_high l k (by omega)
      linarith
    interval_cases l <;> interval_cases k <;> norm_num [eigenvalue_formula] at *
  · rintro ⟨rfl,rfl⟩
    norm_num [eigenvalue_formula]

theorem positive_modes (l k : ℕ) : 10<eigenvalue l k ↔ 2≤l ∨ 2≤k := by
  constructor
  · intro h
    by_contra nh
    have h₁ : l≤1 := by omega
    have h₂ : k≤1 := by omega
    interval_cases l <;> interval_cases k <;> norm_num [eigenvalue_formula] at h
  · rintro (h|h)
    · exact first_high l k h
    · exact second_high l k h

abbrev Functions := Product 2 3→ℝ
abbrev Coefficients := ℝ × (Fin 3→ℝ) × (Fin 4→ℝ)

/-- Low modes really are functions on the actual two spheres,
not formal vectors with assigned multiplicities. -/
def constantMode : Functions := fun _=>1
def firstMode (i : Fin 3) : Functions := fun z=>z.1.val i
def secondMode (j : Fin 4) : Functions := fun z=>z.2.val j

def modeRead : Coefficients→ₗ[ℝ] Functions where
  toFun c := fun z=>c.1+(∑ i,c.2.1 i*z.1.val i)+(∑ j,c.2.2 j*z.2.val j)
  map_add' a b := by
    funext z
    change a.1+b.1+(∑ i,(a.2.1 i+b.2.1 i)*z.1.val i)+
      (∑ j,(a.2.2 j+b.2.2 j)*z.2.val j)=
      (a.1+(∑ i,a.2.1 i*z.1.val i)+(∑ j,a.2.2 j*z.2.val j))+
      (b.1+(∑ i,b.2.1 i*z.1.val i)+(∑ j,b.2.2 j*z.2.val j))
    simp only [add_mul,Finset.sum_add_distrib]
    ring
  map_smul' r c := by
    funext z
    change r*c.1+(∑ i,(r*c.2.1 i)*z.1.val i)+(∑ j,(r*c.2.2 j)*z.2.val j)=
      r*(c.1+(∑ i,c.2.1 i*z.1.val i)+(∑ j,c.2.2 j*z.2.val j))
    simp only [mul_add,mul_assoc,Finset.mul_sum]

def negPoint {m : ℕ} (x : UnitPoint m) : UnitPoint m :=
  ⟨-x.val,by rw [norm_neg,x.property]⟩

theorem negPoint_read {m : ℕ} (x : UnitPoint m) (i : Fin (m+1)) :
    (negPoint x).val i= -x.val i := rfl

theorem read_plus (c : Coefficients) (i : Fin 3) (j : Fin 4) :
    modeRead c (basisPoint 2 i,basisPoint 3 j)=c.1+c.2.1 i+c.2.2 j := by
  change c.1+(∑ a,c.2.1 a*(basisPoint 2 i).val a)+
    (∑ b,c.2.2 b*(basisPoint 3 j).val b)=_
  simp only [basisPoint_read,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem read_minus_first (c : Coefficients) (i : Fin 3) (j : Fin 4) :
    modeRead c (negPoint (basisPoint 2 i),basisPoint 3 j)=c.1-c.2.1 i+c.2.2 j := by
  change c.1+(∑ a,c.2.1 a*(negPoint (basisPoint 2 i)).val a)+
    (∑ b,c.2.2 b*(basisPoint 3 j).val b)=_
  simp only [negPoint_read,basisPoint_read,mul_neg,Finset.sum_neg_distrib,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem read_minus_second (c : Coefficients) (i : Fin 3) (j : Fin 4) :
    modeRead c (basisPoint 2 i,negPoint (basisPoint 3 j))=c.1+c.2.1 i-c.2.2 j := by
  change c.1+(∑ a,c.2.1 a*(basisPoint 2 i).val a)+
    (∑ b,c.2.2 b*(negPoint (basisPoint 3 j)).val b)=_
  simp only [negPoint_read,basisPoint_read,mul_neg,Finset.sum_neg_distrib,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem modeRead_eq_zero (c : Coefficients) (h : modeRead c=0) : c=0 := by
  have A (i : Fin 3) : c.2.1 i=0 := by
    have H := congrFun h (basisPoint 2 i,basisPoint 3 0)
    have H' := congrFun h (negPoint (basisPoint 2 i),basisPoint 3 0)
    change modeRead c (basisPoint 2 i,basisPoint 3 0)=0 at H
    change modeRead c (negPoint (basisPoint 2 i),basisPoint 3 0)=0 at H'
    rw [read_plus] at H
    rw [read_minus_first] at H'
    linarith
  have B (j : Fin 4) : c.2.2 j=0 := by
    have H := congrFun h (basisPoint 2 0,basisPoint 3 j)
    have H' := congrFun h (basisPoint 2 0,negPoint (basisPoint 3 j))
    change modeRead c (basisPoint 2 0,basisPoint 3 j)=0 at H
    change modeRead c (basisPoint 2 0,negPoint (basisPoint 3 j))=0 at H'
    rw [read_plus] at H
    rw [read_minus_second] at H'
    linarith
  have H := congrFun h (basisPoint 2 0,basisPoint 3 0)
  change modeRead c (basisPoint 2 0,basisPoint 3 0)=0 at H
  rw [read_plus,A,B,add_zero,add_zero] at H
  exact Prod.ext H (Prod.ext (funext A) (funext B))

theorem modeRead_injective : Function.Injective modeRead := by
  intro a b h
  apply sub_eq_zero.mp
  apply modeRead_eq_zero
  rw [map_sub,h,sub_self]

def constantSpace : Submodule ℝ Functions := Submodule.span ℝ {constantMode}
def firstSpace : Submodule ℝ Functions := Submodule.span ℝ (Set.range firstMode)
def secondSpace : Submodule ℝ Functions := Submodule.span ℝ (Set.range secondMode)

def negativeGenerators : Set Functions :=
  ({constantMode}:Set Functions) ∪ Set.range firstMode ∪ Set.range secondMode

def negativeSpace : Submodule ℝ Functions := Submodule.span ℝ negativeGenerators

theorem constant_read : modeRead (1,0,0)=constantMode := by
  funext z
  change (1:ℝ)+(∑ i : Fin 3,(0:ℝ)*z.1.val i)+(∑ j : Fin 4,(0:ℝ)*z.2.val j)=1
  simp

theorem first_read (i : Fin 3) : modeRead (0,Pi.single i 1,0)=firstMode i := by
  funext z
  change (0:ℝ)+(∑ a,(Pi.single i (1:ℝ) : Fin 3→ℝ) a*z.1.val a)+(∑ b : Fin 4,(0:ℝ)*z.2.val b)=z.1.val i
  simp [Pi.single_apply,ite_mul,Finset.sum_ite_eq,eq_comm]

theorem second_read (j : Fin 4) : modeRead (0,0,Pi.single j 1)=secondMode j := by
  funext z
  change (0:ℝ)+(∑ a : Fin 3,(0:ℝ)*z.1.val a)+(∑ b,(Pi.single j (1:ℝ) : Fin 4→ℝ) b*z.2.val b)=z.2.val j
  simp [Pi.single_apply,ite_mul,Finset.sum_ite_eq,eq_comm]

theorem read_combination (c : Coefficients) :
    modeRead c=c.1 • constantMode+(∑ i,c.2.1 i • firstMode i)+(∑ j,c.2.2 j • secondMode j) := by
  funext z
  simp [constantMode,firstMode,secondMode,modeRead,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem negativeSpace_range : negativeSpace=modeRead.range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro f hf
    rcases hf with (h|h)|h
    · rw [Set.mem_singleton_iff] at h
      subst f
      exact ⟨(1,0,0),constant_read⟩
    · obtain ⟨i,rfl⟩ := h
      exact ⟨(0,Pi.single i 1,0),first_read i⟩
    · obtain ⟨j,rfl⟩ := h
      exact ⟨(0,0,Pi.single j 1),second_read j⟩
  · rintro f ⟨c,rfl⟩
    rw [read_combination]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        exact Or.inl (Or.inl rfl)
      · apply Submodule.sum_mem
        intro i _
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact Or.inl (Or.inr ⟨i,rfl⟩)
    · apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Or.inr ⟨j,rfl⟩

theorem negativeSpace_dimension : finrank ℝ negativeSpace=8 := by
  rw [negativeSpace_range,←(LinearEquiv.ofInjective modeRead modeRead_injective).finrank_eq]
  simp [Coefficients,Module.finrank_prod]

theorem constantSpace_le : constantSpace≤negativeSpace := by
  apply Submodule.span_le.mpr
  intro f hf
  apply Submodule.subset_span
  exact Or.inl (Or.inl hf)

theorem firstSpace_le : firstSpace≤negativeSpace := by
  apply Submodule.span_le.mpr
  intro f hf
  apply Submodule.subset_span
  exact Or.inl (Or.inr hf)

theorem secondSpace_le : secondSpace≤negativeSpace := by
  apply Submodule.span_le.mpr
  intro f hf
  apply Submodule.subset_span
  exact Or.inr hf

/-- Given the actual sphere-harmonic spaces from the preceding
source spectral theorem, these are the true function spans of
the negative and zero eigenvalue-shift modes. -/
def negativeSpectralSpace (modes : ℕ→ℕ→Submodule ℝ Functions) : Submodule ℝ Functions :=
  Submodule.span ℝ {f|∃ l k,eigenvalue l k<10 ∧ f∈modes l k}

def zeroSpectralSpace (modes : ℕ→ℕ→Submodule ℝ Functions) : Submodule ℝ Functions :=
  Submodule.span ℝ {f|∃ l k,eigenvalue l k=10 ∧ f∈modes l k}

theorem negative_spectral_exact (modes : ℕ→ℕ→Submodule ℝ Functions)
    (h00 : modes 0 0=constantSpace) (h10 : modes 1 0=firstSpace)
    (h01 : modes 0 1=secondSpace) :
    negativeSpectralSpace modes=negativeSpace := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨l,k,hEig,hf⟩
    rcases (negative_modes l k).mp hEig with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact constantSpace_le (by simpa only [h00] using hf)
    · exact firstSpace_le (by simpa only [h10] using hf)
    · exact secondSpace_le (by simpa only [h01] using hf)
  · apply Submodule.span_le.mpr
    intro f hf
    apply Submodule.subset_span
    rcases hf with (h|h)|h
    · refine ⟨0,0,by norm_num [eigenvalue_formula],?_⟩
      rw [h00,constantSpace]
      exact Submodule.subset_span h
    · refine ⟨1,0,by norm_num [eigenvalue_formula],?_⟩
      rw [h10,firstSpace]
      exact Submodule.subset_span h
    · refine ⟨0,1,by norm_num [eigenvalue_formula],?_⟩
      rw [h01,secondSpace]
      exact Submodule.subset_span h

theorem zero_spectral_exact (modes : ℕ→ℕ→Submodule ℝ Functions)
    (h11 : modes 1 1=coordinateSpace 2 3) :
    zeroSpectralSpace modes=coordinateSpace 2 3 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨l,k,hEig,hf⟩
    obtain ⟨rfl,rfl⟩ := (zero_modes l k).mp hEig
    rwa [←h11]
  · intro f hf
    apply Submodule.subset_span
    refine ⟨1,1,by norm_num [eigenvalue_formula],?_⟩
    rwa [h11]

/-- Math Workspace anchor: h-4520a2689c69bbca
The five requested exact values and actual dimensions of the negative
and zero function spaces under the preceding source spectral theorem.
The low eigenspace identifications are the source's known inputs;
neither their dimensions nor the high-mode sign are assumed. -/
theorem original_exercise (modes : ℕ→ℕ→Submodule ℝ Functions)
    (h00 : modes 0 0=constantSpace) (h10 : modes 1 0=firstSpace)
    (h01 : modes 0 1=secondSpace) (h11 : modes 1 1=coordinateSpace 2 3) :
    eigenvalue 1 0=5 ∧ eigenvalue 0 1=5 ∧ eigenvalue 1 1=10 ∧
    eigenvalue 2 0=15 ∧ eigenvalue 0 2=40/3 ∧
    finrank ℝ (negativeSpectralSpace modes)=8 ∧ finrank ℝ (zeroSpectralSpace modes)=12 := by
  refine ⟨low_values.2.1,low_values.2.2.1,low_values.2.2.2.1,
    low_values.2.2.2.2.1,low_values.2.2.2.2.2,?_,?_⟩
  · rw [negative_spectral_exact modes h00 h10 h01]
    exact negativeSpace_dimension
  · rw [zero_spectral_exact modes h11,coordinateSpace_dimension]

end
end MathLibrary.DifferentialGeometry.CliffordIndex
