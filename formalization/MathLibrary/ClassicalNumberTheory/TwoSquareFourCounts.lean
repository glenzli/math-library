import MathLibrary.ClassicalNumberTheory.TwoSquareCount325
import MathLibrary.ClassicalNumberTheory.GaussianRationalPrimeClassification

namespace MathLibrary.ClassicalNumberTheory

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- A reducible view of the previously verified finite set for closed numeral
-- computations, not an alternative definition of representation counts.
private def countListView (n : ℕ) : List (ℤ × ℤ) :=
  ((List.range (2*n.sqrt+1)).flatMap fun (i : ℕ) =>
    (List.range (2*n.sqrt+1)).map fun (j : ℕ) =>
      ((i:ℤ)-(n.sqrt:ℤ),(j:ℤ)-(n.sqrt:ℤ))).filter
      (fun z => decide (z.1^2+z.2^2=(n:ℤ)))

private def primitiveCountListView (n : ℕ) : List (ℤ × ℤ) :=
  (countListView n).filter (fun z => decide (Nat.gcd z.1.natAbs z.2.natAbs=1))

private theorem countView_eq (n : ℕ) :
    twoSquarePoints n = (countListView n).toFinset := rfl
private theorem primitiveCountView_eq (n : ℕ) :
    primitiveTwoSquarePoints n = (primitiveCountListView n).toFinset := rfl

private theorem countView_card (n : ℕ) (h : (countListView n).Nodup) :
    (twoSquarePoints n).card=(countListView n).length := by
  rw [countView_eq,List.toFinset_card_of_nodup h]

private theorem primitiveCountView_card (n : ℕ) (h : (primitiveCountListView n).Nodup) :
    (primitiveTwoSquarePoints n).card=(primitiveCountListView n).length := by
  rw [primitiveCountView_eq,List.toFinset_card_of_nodup h]

/-- Exact true cardinalities of the already proved exhaustive signed
ordered lattice sets and the primitive subsets for the four given numbers.
Math Workspace anchor: h-b1cbec05d4779794 -/
theorem two_square_four_counts :
    (twoSquarePoints 2).card=4 ∧ (primitiveTwoSquarePoints 2).card=4 ∧
    (twoSquarePoints 8).card=4 ∧ (primitiveTwoSquarePoints 8).card=0 ∧
    (twoSquarePoints 225).card=12 ∧ (primitiveTwoSquarePoints 225).card=0 ∧
    (twoSquarePoints 65).card=16 ∧ (primitiveTwoSquarePoints 65).card=16 := by
  have h2 : Nat.sqrt 2=1 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have h8 : Nat.sqrt 8=2 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have h225 : Nat.sqrt 225=15 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have h65 : Nat.sqrt 65=8 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have c2 : (countListView 2).Nodup := by unfold countListView; rw [h2]; decide
  have c8 : (countListView 8).Nodup := by unfold countListView; rw [h8]; decide
  have c225 : (countListView 225).Nodup := by unfold countListView; rw [h225]; decide
  have c65 : (countListView 65).Nodup := by unfold countListView; rw [h65]; decide
  have p2 : (primitiveCountListView 2).Nodup := by unfold primitiveCountListView countListView; rw [h2]; decide
  have p8 : (primitiveCountListView 8).Nodup := by unfold primitiveCountListView countListView; rw [h8]; decide
  have p225 : (primitiveCountListView 225).Nodup := by unfold primitiveCountListView countListView; rw [h225]; decide
  have p65 : (primitiveCountListView 65).Nodup := by unfold primitiveCountListView countListView; rw [h65]; decide
  rw [countView_card _ c2,primitiveCountView_card _ p2,countView_card _ c8,primitiveCountView_card _ p8,
    countView_card _ c225,primitiveCountView_card _ p225,countView_card _ c65,primitiveCountView_card _ p65]
  unfold primitiveCountListView countListView
  rw [h2,h8,h225,h65]
  decide

/-- A rational inert prime dividing the norm forces a common coordinate
factor, unlike existence of a representation with even inert exponent.
Math Workspace anchor: h-b1cbec05d4779794 -/
theorem two_square_inert_common_factor (p n : ℕ) (hp : p.Prime) (hmod : p%4=3)
    (hd : p∣n) (x y : ℤ) (hxy : x^2+y^2=(n:ℤ)) :
    (p:ℤ)∣x ∧ (p:ℤ)∣y := by
  let z : GaussianInt := ⟨x,y⟩
  have hn : z.norm=(n:ℤ) := by rw [gaussian_coordinate_norm]; exact hxy
  have hprod : (n:GaussianInt)=z*star z := by
    have h := Zsqrtd.norm_eq_mul_conj z
    rw [hn] at h
    exact_mod_cast h
  have hd' : (p:GaussianInt)∣(n:GaussianInt) := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨(k:GaussianInt),by exact_mod_cast hk⟩
  have hp' : Prime (p:GaussianInt) := (gaussian_rational_prime_classification p hp).2.1 hmod
  rw [hprod] at hd'
  have hcoord (w : GaussianInt) (hw : (p:GaussianInt)∣w) :
      (p:ℤ)∣w.re ∧ (p:ℤ)∣w.im := by
    obtain ⟨q,hq⟩ := hw
    have hre := congrArg Zsqrtd.re hq
    have him := congrArg Zsqrtd.im hq
    exact ⟨⟨q.re,by simpa [Zsqrtd.re_mul] using hre⟩,
      ⟨q.im,by simpa [Zsqrtd.im_mul] using him⟩⟩
  rcases hp'.dvd_mul.mp hd' with hz|hz
  · exact hcoord z hz
  · have h := hcoord (star z) hz
    simpa [z] using h

/-- Divisibility of a squared norm by four forces both coordinates even.
Math Workspace anchor: h-b1cbec05d4779794 -/
theorem two_square_four_common_factor (x y : ℤ) (hd : 4∣x^2+y^2) :
    2∣x ∧ 2∣y := by
  have hm := Int.emod_eq_zero_of_dvd hd
  rw [pow_two,pow_two,Int.add_emod,Int.mul_emod x x 4,Int.mul_emod y y 4] at hm
  have hx : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  have hy : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
  rcases hx with hx|hx|hx|hx <;> rcases hy with hy|hy|hy|hy <;>
    norm_num [hx,hy] at hm <;> omega

/-- The four source factorizations and the standard existence criterion
show why total representations permit even inert exponents, but the
actual primitive requirement imposes common-factor obstructions above.
Math Workspace anchor: h-b1cbec05d4779794 -/
theorem two_square_four_counts_factor_explanation :
    (8:ℕ)=2^3 ∧ (225:ℕ)=3^2*5^2 ∧ (65:ℕ)=5*13 ∧
    (∀ n : ℕ, (∃ a b : ℕ,n=a^2+b^2) ↔
      ∀ q ∈ n.primeFactors, q%4=3 → Even (padicValNat q n)) := by
  exact ⟨by decide,by decide,by decide,fun _=>Nat.eq_sq_add_sq_iff⟩

end MathLibrary.ClassicalNumberTheory
