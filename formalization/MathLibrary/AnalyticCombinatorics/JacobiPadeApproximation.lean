import MathLibrary.AnalyticCombinatorics.JacobiGaussianQuadrature

namespace MathLibrary.AnalyticCombinatorics
open Matrix Finset
open scoped Matrix BigOperators
noncomputable section
local notation "PS" => PowerSeries ℝ
local notation "PR" => Polynomial ℝ

/-- The genuine finite matrix over real formal power series, and its
geometric matrix series with exactly the original real J powers. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
def motzkinPadeMatrix (a b:ℕ→ℝ) (h:ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) PS :=
  fun i j=>PowerSeries.C (motzkinJacobi a b h i j)

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
def motzkinPadeResolvent (a b:ℕ→ℝ) (h:ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) PS :=
  fun i j=>PowerSeries.mk fun n=>((motzkinJacobi a b h)^n) i j

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeResolvent_coeff (a b:ℕ→ℝ) (h n:ℕ) (i j:Fin (h+1)) :
    PowerSeries.coeff n (motzkinPadeResolvent a b h i j)=((motzkinJacobi a b h)^n) i j := by
  simp [motzkinPadeResolvent,PowerSeries.coeff_mk]

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeResolvent_mul_left_coeff (a b:ℕ→ℝ) (h n:ℕ) (i j:Fin (h+1)) :
    PowerSeries.coeff n ((motzkinPadeMatrix a b h*motzkinPadeResolvent a b h) i j)=
      ((motzkinJacobi a b h)^(n+1)) i j := by
  rw [Matrix.mul_apply,map_sum,pow_succ',Matrix.mul_apply]
  simp_rw [motzkinPadeMatrix,PowerSeries.coeff_C_mul,motzkinPadeResolvent_coeff]

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeResolvent_mul_right_coeff (a b:ℕ→ℝ) (h n:ℕ) (i j:Fin (h+1)) :
    PowerSeries.coeff n ((motzkinPadeResolvent a b h*motzkinPadeMatrix a b h) i j)=
      ((motzkinJacobi a b h)^(n+1)) i j := by
  rw [Matrix.mul_apply,map_sum,pow_succ,Matrix.mul_apply]
  simp_rw [motzkinPadeMatrix,PowerSeries.coeff_mul_C,motzkinPadeResolvent_coeff]

/-- Actual two-sided inverse of I-tJ over the formal power series ring. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeResolvent_left_inverse (a b:ℕ→ℝ) (h:ℕ) :
    (1-(PowerSeries.X:PS) • motzkinPadeMatrix a b h)*motzkinPadeResolvent a b h=1 := by
  rw [sub_mul,one_mul,Matrix.smul_mul]
  ext i j n
  simp only [Matrix.sub_apply,map_sub,Matrix.smul_apply,smul_eq_mul]
  rw [motzkinPadeResolvent_coeff]
  cases n with
  | zero=>
    rw [PowerSeries.coeff_zero_X_mul,sub_zero,pow_zero]
    by_cases hi:i=j <;> simp [Matrix.one_apply,hi]
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul,motzkinPadeResolvent_mul_left_coeff,sub_self]
    by_cases hi:i=j <;> simp [Matrix.one_apply,hi]

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeResolvent_right_inverse (a b:ℕ→ℝ) (h:ℕ) :
    motzkinPadeResolvent a b h*(1-(PowerSeries.X:PS) • motzkinPadeMatrix a b h)=1 := by
  rw [mul_sub,mul_one,Matrix.mul_smul]
  ext i j n
  simp only [Matrix.sub_apply,map_sub,Matrix.smul_apply,smul_eq_mul]
  rw [motzkinPadeResolvent_coeff]
  cases n with
  | zero=>
    rw [PowerSeries.coeff_zero_X_mul,sub_zero,pow_zero]
    by_cases hi:i=j <;> simp [Matrix.one_apply,hi]
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul,motzkinPadeResolvent_mul_right_coeff,sub_self]
    by_cases hi:i=j <;> simp [Matrix.one_apply,hi]

/-- Actual first coordinate of the inverse is precisely the previous
finite J fraction, by the true bounded path identity at every degree. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeResolvent_fraction (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    motzkinJFinite a b 0 h=motzkinPadeResolvent a b h 0 0 := by
  apply PowerSeries.ext
  intro n
  rw [motzkinJFinite_coeff,motzkinPadeResolvent_coeff,motzkinJacobi_bounded_moment a b hb]

/-- Geometric formal inverse of 1-lambda*t, including lambda=0. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
def motzkinPadeGeometric (l:ℝ) : PS := PowerSeries.mk fun n=>l^n

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeGeometric_inverse (l:ℝ) :
    (1-PowerSeries.C l*PowerSeries.X)*motzkinPadeGeometric l=1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul]
  simp only [motzkinPadeGeometric,PowerSeries.coeff_mk]
  cases n with
  | zero=>rw [PowerSeries.coeff_zero_X_mul]; simp
  | succ n=>rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk,pow_succ']; simp

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeGeometric_invOfUnit (l:ℝ) :
    motzkinPadeGeometric l=PowerSeries.invOfUnit (1-PowerSeries.C l*PowerSeries.X) 1 := by
  let D:PS:=1-PowerSeries.C l*PowerSeries.X
  have hD:PowerSeries.constantCoeff D=(1:ℝˣ):=by simp [D]
  have he:D*motzkinPadeGeometric l=1:=motzkinPadeGeometric_inverse l
  calc
    _=(PowerSeries.invOfUnit D 1*D)*motzkinPadeGeometric l:=by
      rw [PowerSeries.invOfUnit_mul D 1 hD,one_mul]
    _=_:=by rw [mul_assoc,he,mul_one]

/-- Actual spectral partial fraction expansion as a formal series, no
analytic convergence is invoked. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPade_partialFractions (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    motzkinJFinite a b 0 h=
      ∑ i:Fin (h+1),PowerSeries.C (motzkinGaussWeight a b h i)*
        PowerSeries.invOfUnit
          (1-PowerSeries.C (motzkinGaussNode a b h i)*PowerSeries.X) 1 := by
  rw [motzkinPadeResolvent_fraction a b hb]
  apply PowerSeries.ext
  intro n
  rw [motzkinPadeResolvent_coeff,motzkinGauss_power_entry,map_sum]
  simp_rw [PowerSeries.coeff_C_mul,←motzkinPadeGeometric_invOfUnit,
    motzkinPadeGeometric,PowerSeries.coeff_mk]

/-- True first lost coefficient and exact agreement through 2N-1. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPade_error (a b:ℕ→ℝ) (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    (∀ n<2*(h+1),PowerSeries.coeff n (motzkinSeries a b 0-motzkinJFinite a b 0 h)=0) ∧
    PowerSeries.coeff (2*(h+1)) (motzkinSeries a b 0-motzkinJFinite a b 0 h)=
      ∏ r∈range (h+1),b (r+1) := by
  constructor
  · intro n hn
    rw [map_sub,motzkinJFinite_stable a b h n hn,sub_self]
  · rw [map_sub,motzkinSeries_coeff,motzkinPadeResolvent_fraction a b hb,
        motzkinPadeResolvent_coeff,motzkinJacobi_mountain_error a b hb]

/-- Formal rational series represented by actual polynomials with
denominator normalized at zero. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
def motzkinPadeRational (p q:PR) : PS :=
  (p:PS)*PowerSeries.invOfUnit (q:PS) 1

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeRational_mul_den (p q:PR) (hq:q.coeff 0=1) :
    motzkinPadeRational p q*(q:PS)=(p:PS) := by
  unfold motzkinPadeRational
  rw [mul_assoc,PowerSeries.invOfUnit_mul _ 1 (by simpa using hq),mul_one]

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
def motzkinPadeFactor (l:ℝ) : PR := 1-Polynomial.C l*Polynomial.X

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeFactor_degree (l:ℝ) : (motzkinPadeFactor l).natDegree≤1 := by
  unfold motzkinPadeFactor
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeFactor_coe (l:ℝ) :
    (motzkinPadeFactor l:PS)=1-PowerSeries.C l*PowerSeries.X := by
  simp [motzkinPadeFactor]

/-- Actual denominator and numerator polynomials from the verified
spectral weights, valid even when some eigenvalue is zero. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
def motzkinPadeDenom (a b:ℕ→ℝ) (h:ℕ) : PR :=
  ∏ i:Fin (h+1),motzkinPadeFactor (motzkinGaussNode a b h i)

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
def motzkinPadeNumer (a b:ℕ→ℝ) (h:ℕ) : PR :=
  ∑ i:Fin (h+1),Polynomial.C (motzkinGaussWeight a b h i)*
    ∏ j∈(univ.erase i),motzkinPadeFactor (motzkinGaussNode a b h j)

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeDenom_constant (a b:ℕ→ℝ) (h:ℕ) :
    (motzkinPadeDenom a b h).coeff 0=1 := by
  rw [←Polynomial.constantCoeff_coe]
  change PowerSeries.constantCoeff
    (Polynomial.coeToPowerSeries.ringHom (motzkinPadeDenom a b h))=1
  unfold motzkinPadeDenom
  rw [map_prod,map_prod]
  simp [motzkinPadeFactor_coe]

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPade_product_degree {ι:Type*} (s:Finset ι) (f:ι→ℝ) :
    (∏ i∈s,motzkinPadeFactor (f i)).natDegree≤s.card := by
  calc
    _≤∑ i∈s,(motzkinPadeFactor (f i)).natDegree:=Polynomial.natDegree_prod_le s (fun i=>motzkinPadeFactor (f i))
    _≤∑ _i∈s,(1:ℕ):=Finset.sum_le_sum fun i _=>motzkinPadeFactor_degree (f i)
    _=s.card:=by simp

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeDenom_degree (a b:ℕ→ℝ) (h:ℕ) :
    (motzkinPadeDenom a b h).natDegree≤h+1 := by
  unfold motzkinPadeDenom
  simpa using motzkinPade_product_degree (univ:Finset (Fin (h+1))) (motzkinGaussNode a b h)

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeNumer_degree (a b:ℕ→ℝ) (h:ℕ) :
    (motzkinPadeNumer a b h).natDegree≤h := by
  unfold motzkinPadeNumer
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  have he:=motzkinPade_product_degree (univ.erase i) (motzkinGaussNode a b h)
  simpa using he

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeDenom_cancelFactor (a b:ℕ→ℝ) (h:ℕ) (i:Fin (h+1)) :
    (motzkinPadeDenom a b h:PS)*
      PowerSeries.invOfUnit
        (1-PowerSeries.C (motzkinGaussNode a b h i)*PowerSeries.X) 1=
      (((∏ j∈univ.erase i,motzkinPadeFactor (motzkinGaussNode a b h j)):PR):PS) := by
  let l:=motzkinGaussNode a b h i
  let q:PR:=∏ j∈univ.erase i,motzkinPadeFactor (motzkinGaussNode a b h j)
  have he:motzkinPadeDenom a b h=motzkinPadeFactor l*q:=by
    unfold motzkinPadeDenom q l
    symm
    exact Finset.mul_prod_erase univ (fun j=>motzkinPadeFactor (motzkinGaussNode a b h j)) (mem_univ i)
  rw [he,Polynomial.coe_mul,motzkinPadeFactor_coe]
  change ((1-PowerSeries.C l*PowerSeries.X)*(q:PS))*
    PowerSeries.invOfUnit (1-PowerSeries.C l*PowerSeries.X) 1=(q:PS)
  calc
    _=(q:PS)*((1-PowerSeries.C l*PowerSeries.X)*
      PowerSeries.invOfUnit (1-PowerSeries.C l*PowerSeries.X) 1):=by ring
    _=_:=by rw [PowerSeries.mul_invOfUnit _ 1 (by simp),mul_one]

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPadeDenom_mul_fraction (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    (motzkinPadeDenom a b h:PS)*motzkinJFinite a b 0 h=(motzkinPadeNumer a b h:PS) := by
  rw [motzkinPade_partialFractions a b hb,Finset.mul_sum]
  change _=Polynomial.coeToPowerSeries.ringHom (motzkinPadeNumer a b h)
  unfold motzkinPadeNumer
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,
    Polynomial.coeToPowerSeries.ringHom_apply]
  rw [show (motzkinPadeDenom a b h:PS)*
      (PowerSeries.C (motzkinGaussWeight a b h i)*
        PowerSeries.invOfUnit
          (1-PowerSeries.C (motzkinGaussNode a b h i)*PowerSeries.X) 1)=
      PowerSeries.C (motzkinGaussWeight a b h i)*
        ((motzkinPadeDenom a b h:PS)*
          PowerSeries.invOfUnit
            (1-PowerSeries.C (motzkinGaussNode a b h i)*PowerSeries.X) 1) by ring,
    motzkinPadeDenom_cancelFactor]

/-- Actual rational representation with degrees at most N-1 and N. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPade_fraction_rational (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) :
    motzkinJFinite a b 0 h=
      motzkinPadeRational (motzkinPadeNumer a b h) (motzkinPadeDenom a b h) := by
  let q:PS:=motzkinPadeDenom a b h
  have hq:PowerSeries.constantCoeff q=(1:ℝˣ):=by
    simpa [q] using motzkinPadeDenom_constant a b h
  unfold motzkinPadeRational
  calc
    _=(PowerSeries.invOfUnit q 1*q)*motzkinJFinite a b 0 h:=by
      rw [PowerSeries.invOfUnit_mul q 1 hq,one_mul]
    _=PowerSeries.invOfUnit q 1*(q*motzkinJFinite a b 0 h):=by ring
    _=_:=by rw [motzkinPadeDenom_mul_fraction a b hb]; exact mul_comm _ _

/-- Multiplying a formal series vanishing through order L-1 by an arbitrary
formal series preserves that exact order lower bound. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPade_lowzero_mul (f g:PS) (L:ℕ)
    (hf:∀ k<L,PowerSeries.coeff k f=0) (n:ℕ) (hn:n<L) :
    PowerSeries.coeff n (f*g)=0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have he:x.1+x.2=n:=Finset.mem_antidiagonal.mp hx
  rw [hf x.1 (by omega),zero_mul]

/-- Uniqueness of the represented rational function, without requiring
the chosen fraction to be reduced, or either degree to be attained. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPade_unique_cross (p q p' q':PR) (h:ℕ)
    (hp:p.natDegree≤h) (hq:q.natDegree≤h+1)
    (hp':p'.natDegree≤h) (hq':q'.natDegree≤h+1)
    (hc:q.coeff 0=1) (hc':q'.coeff 0=1)
    (hm:∀ n<2*(h+1),PowerSeries.coeff n (motzkinPadeRational p q)=
      PowerSeries.coeff n (motzkinPadeRational p' q')) :
    p*q'=p'*q := by
  let f:=motzkinPadeRational p q-motzkinPadeRational p' q'
  have hz:∀ n<2*(h+1),PowerSeries.coeff n f=0:=by
    intro n hn
    simp [f,hm n hn]
  have he:((p*q'-p'*q:PR):PS)=f*((q:PS)*(q':PS)):=by
    push_cast
    rw [←motzkinPadeRational_mul_den p q hc,
      ←motzkinPadeRational_mul_den p' q' hc']
    unfold f
    ring
  have hd:(p*q'-p'*q).natDegree≤2*h+1:=by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  apply sub_eq_zero.mp
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  by_cases hn:n<2*(h+1)
  · rw [←Polynomial.coeff_coe,he]
    exact motzkinPade_lowzero_mul f _ _ hz n hn
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPade_unique (p q p' q':PR) (h:ℕ)
    (hp:p.natDegree≤h) (hq:q.natDegree≤h+1)
    (hp':p'.natDegree≤h) (hq':q'.natDegree≤h+1)
    (hc:q.coeff 0=1) (hc':q'.coeff 0=1)
    (hm:∀ n<2*(h+1),PowerSeries.coeff n (motzkinPadeRational p q)=
      PowerSeries.coeff n (motzkinPadeRational p' q')) :
    motzkinPadeRational p q=motzkinPadeRational p' q' := by
  have he:=motzkinPade_unique_cross p q p' q' h hp hq hp' hq' hc hc' hm
  have hh:((p*q':PR):PS)=((p'*q:PR):PS):=congrArg (fun r:PR=>(r:PS)) he
  push_cast at hh
  have hz:(motzkinPadeRational p q-motzkinPadeRational p' q')*
      ((q:PS)*(q':PS))=0:=by
    calc
      _=((motzkinPadeRational p q)*(q:PS))*(q':PS)-
        ((motzkinPadeRational p' q')*(q':PS))*(q:PS):=by ring
      _=0:=by rw [motzkinPadeRational_mul_den p q hc,
        motzkinPadeRational_mul_den p' q' hc',hh,sub_self]
  have hn:(q:PS)*(q':PS)≠0:=by
    intro he
    have h0:=congrArg PowerSeries.constantCoeff he
    simp [hc,hc'] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)

/-- Full uniqueness among type (N-1,N) rational functions that agree
with the true original series through degree 2N-1. Math Workspace anchor: h-6bafe0901ddd6fd4 -/
theorem motzkinPade_unique_for_original (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h:ℕ) (p q:PR)
    (hp:p.natDegree≤h) (hq:q.natDegree≤h+1) (hc:q.coeff 0=1)
    (hm:∀ n<2*(h+1),PowerSeries.coeff n (motzkinPadeRational p q)=
      PowerSeries.coeff n (motzkinSeries a b 0)) :
    motzkinPadeRational p q=motzkinJFinite a b 0 h := by
  rw [motzkinPade_fraction_rational a b hb h]
  apply motzkinPade_unique p q _ _ h hp hq
    (motzkinPadeNumer_degree a b h) (motzkinPadeDenom_degree a b h)
    hc (motzkinPadeDenom_constant a b h)
  intro n hn
  rw [←motzkinPade_fraction_rational a b hb h,hm n hn,motzkinJFinite_stable a b h n hn]

end
end MathLibrary.AnalyticCombinatorics
