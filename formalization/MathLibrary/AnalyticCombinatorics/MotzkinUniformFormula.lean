import MathLibrary.AnalyticCombinatorics.MotzkinJFraction
import Mathlib.Combinatorics.Enumerative.DyckWord

namespace MathLibrary.AnalyticCombinatorics
open Finset MotzkinStep DyckStep
open scoped BigOperators
noncomputable section

/-- Delete exactly the horizontal steps from the actual Motzkin word. Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinDeleteFlat : List MotzkinStep→List DyckStep
  | []=>[]
  | up::w=>U::motzkinDeleteFlat w
  | flat::w=>motzkinDeleteFlat w
  | down::w=>D::motzkinDeleteFlat w

/-- Mark exactly where nonhorizontal steps were present. Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinNonflatMask : List MotzkinStep→List Bool
  | []=>[]
  | up::w=>true::motzkinNonflatMask w
  | flat::w=>false::motzkinNonflatMask w
  | down::w=>true::motzkinNonflatMask w

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinLift : DyckStep→MotzkinStep
  | U=>up
  | D=>down

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinValid_deleteFlat (k:ℕ) (w:List MotzkinStep) :
    motzkinValid k ((motzkinDeleteFlat w).map motzkinLift)=motzkinValid k w := by
  induction w generalizing k with
  | nil=>rfl
  | cons s w ih=>
    cases s with
    | up=>exact ih (k+1)
    | flat=>exact ih k
    | down=>cases k with
      | zero=>rfl
      | succ k=>exact ih k

/-- The exact prefix-count characterization of the actual legal walk,
in arbitrary starting relative height. Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinValid_lift_iff (k:ℕ) (w:List DyckStep) :
    motzkinValid k (w.map motzkinLift)=true ↔
      k+w.count U=w.count D ∧ ∀ i:ℕ,(w.take i).count D≤k+(w.take i).count U := by
  induction w generalizing k with
  | nil=>simp [motzkinValid]
  | cons s w ih=>
    cases s with
    | U=>
      change (motzkinValid (k+1) (w.map motzkinLift)=true) ↔ _
      rw [ih]
      constructor
      · rintro ⟨h,hh⟩
        constructor
        · simp
          omega
        · intro i
          cases i with
          | zero=>simp
          | succ i=>
            have hi:=hh i
            simp
            omega
      · rintro ⟨h,hh⟩
        constructor
        · simp at h
          omega
        · intro i
          have hi:=hh (i+1)
          simp at hi
          omega
    | D=>
      cases k with
      | zero=>
        constructor
        · simp [motzkinValid,motzkinLift]
        · rintro ⟨_,hh⟩
          have hi:=hh 1
          simp at hi
      | succ k=>
        change (motzkinValid k (w.map motzkinLift)=true) ↔ _
        rw [ih]
        constructor
        · rintro ⟨h,hh⟩
          constructor
          · simp
            omega
          · intro i
            cases i with
            | zero=>simp
            | succ i=>
              have hi:=hh i
              simp
              omega
        · rintro ⟨h,hh⟩
          constructor
          · simp at h
            omega
          · intro i
            have hi:=hh (i+1)
            simp at hi
            omega

/-- The actual Dyck word obtained by removing horizontal steps. Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinErasedDyck (w:List MotzkinStep) (hw:motzkinValid 0 w=true) : DyckWord := by
  have hh:motzkinValid 0 ((motzkinDeleteFlat w).map motzkinLift)=true:=
    (motzkinValid_deleteFlat 0 w).trans hw
  have h:=(motzkinValid_lift_iff 0 _).mp hh
  exact ⟨motzkinDeleteFlat w,by simpa using h.1,by simpa using h.2⟩

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinNonflatMask_length (w:List MotzkinStep) :
    (motzkinNonflatMask w).length=w.length := by
  induction w with
  | nil=>rfl
  | cons s w ih=>cases s <;> simp [motzkinNonflatMask,ih]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinNonflatMask_count (w:List MotzkinStep) :
    (motzkinNonflatMask w).count true=(motzkinDeleteFlat w).length := by
  induction w with
  | nil=>rfl
  | cons s w ih=>cases s <;> simp [motzkinNonflatMask,motzkinDeleteFlat,ih]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinDeleteFlat_count_down (w:List MotzkinStep) :
    (motzkinDeleteFlat w).count D=w.count down := by
  induction w with
  | nil=>rfl
  | cons s w ih=>cases s <;> simp [motzkinDeleteFlat,ih]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinDeleteFlat_length_add_flat (w:List MotzkinStep) :
    (motzkinDeleteFlat w).length+w.count flat=w.length := by
  induction w with
  | nil=>rfl
  | cons s w ih=>
    cases s <;> simp [motzkinDeleteFlat] <;> omega

/-- Fill the nonflat positions from a Dyck list in the original order.
The exhausted branch is never used when the number of true bits matches. Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinInsertFlat : List Bool→List DyckStep→List MotzkinStep
  | [],_=>[]
  | false::m,w=>flat::motzkinInsertFlat m w
  | true::_,[]=>[]
  | true::m,s::w=>motzkinLift s::motzkinInsertFlat m w

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinInsertFlat_roundtrip (w:List MotzkinStep) :
    motzkinInsertFlat (motzkinNonflatMask w) (motzkinDeleteFlat w)=w := by
  induction w with
  | nil=>rfl
  | cons s w ih=>cases s <;> simp [motzkinInsertFlat,motzkinNonflatMask,motzkinDeleteFlat,motzkinLift,ih]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinInsertFlat_spec (m:List Bool) (w:List DyckStep)
    (hm:m.count true=w.length) :
    motzkinNonflatMask (motzkinInsertFlat m w)=m ∧
      motzkinDeleteFlat (motzkinInsertFlat m w)=w := by
  induction m generalizing w with
  | nil=>cases w <;> simp [motzkinInsertFlat,motzkinNonflatMask,motzkinDeleteFlat] at *
  | cons b m ih=>
    cases b with
    | false=>
      have h:m.count true=w.length:=by simpa using hm
      obtain ⟨h1,h2⟩:=ih w h
      simp [motzkinInsertFlat,motzkinNonflatMask,motzkinDeleteFlat,h1,h2]
    | true=>
      cases w with
      | nil=>simp at hm
      | cons s w=>
        have h:m.count true=w.length:=by simpa using hm
        obtain ⟨h1,h2⟩:=ih w h
        cases s <;> simp [motzkinInsertFlat,motzkinLift,motzkinNonflatMask,motzkinDeleteFlat,h1,h2]

/-- Actual finite masks (all bit lists of length n). Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinMaskWords : ℕ→Finset (List Bool)
  | 0=>{[]}
  | n+1=>(motzkinMaskWords n).image (fun m=>false::m) ∪
      (motzkinMaskWords n).image (fun m=>true::m)

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem mem_motzkinMaskWords (n:ℕ) (m:List Bool) :
    m∈motzkinMaskWords n ↔ m.length=n := by
  induction n generalizing m with
  | zero=>cases m <;> simp [motzkinMaskWords]
  | succ n ih=>cases m with
    | nil=>simp [motzkinMaskWords]
    | cons b m=>cases b <;> simp [motzkinMaskWords,ih]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinMaskSet (n k:ℕ) : Finset (List Bool) :=
  (motzkinMaskWords n).filter (fun m=>m.count true=k)

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem mem_motzkinMaskSet (n k:ℕ) (m:List Bool) :
    m∈motzkinMaskSet n k ↔ m.length=n ∧ m.count true=k := by
  rw [motzkinMaskSet,Finset.mem_filter,mem_motzkinMaskWords]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinMaskSet_zero (k:ℕ) :
    motzkinMaskSet 0 k=if k=0 then {[]} else ∅ := by
  by_cases hk:k=0
  · subst k
    ext m
    cases m <;> simp [mem_motzkinMaskSet]
  · ext m
    cases m <;> simp [mem_motzkinMaskSet,hk,Ne.symm hk]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinMaskSet_succ_zero (n:ℕ) :
    motzkinMaskSet (n+1) 0=(motzkinMaskSet n 0).image (fun m=>false::m) := by
  ext m
  cases m with
  | nil=>simp [mem_motzkinMaskSet]
  | cons b m=>cases b <;> simp [mem_motzkinMaskSet]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinMaskSet_succ_succ (n k:ℕ) :
    motzkinMaskSet (n+1) (k+1) =
      (motzkinMaskSet n (k+1)).image (fun m=>false::m) ∪
      (motzkinMaskSet n k).image (fun m=>true::m) := by
  ext m
  cases m with
  | nil=>simp [mem_motzkinMaskSet]
  | cons b m=>cases b <;> simp [mem_motzkinMaskSet]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinMaskSet_card (n k:ℕ) : (motzkinMaskSet n k).card=n.choose k := by
  induction n generalizing k with
  | zero=>
    cases k <;> simp [motzkinMaskSet_zero]
  | succ n ih=>
    have htrue:Function.Injective (fun m:List Bool=>true::m):=fun _ _ h=>(List.cons.inj h).2
    have hfalse:Function.Injective (fun m:List Bool=>false::m):=fun _ _ h=>(List.cons.inj h).2
    cases k with
    | zero=>rw [motzkinMaskSet_succ_zero,Finset.card_image_of_injective _ hfalse,ih,Nat.choose_zero_right,Nat.choose_zero_right]
    | succ k=>
      have hd:Disjoint ((motzkinMaskSet n (k+1)).image (fun m=>false::m))
          ((motzkinMaskSet n k).image (fun m=>true::m)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hx
        obtain ⟨q,_,he⟩:=Finset.mem_image.mp hy
        cases he
      rw [motzkinMaskSet_succ_succ,Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ hfalse,Finset.card_image_of_injective _ htrue,
        ih,ih,Nat.choose_succ_succ,add_comm]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
abbrev MotzkinUniformPieces (n:ℕ) :=
  Σ j:Fin (n/2+1),↥(motzkinMaskSet n (2*j.val)) × {d:DyckWord // d.semilength=j.val}

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinUniformEncode (n:ℕ) (p:MotzkinSized n) : MotzkinUniformPieces n := by
  have hp:=(mem_motzkinExcursions _ _).mp p.prop
  let d:=motzkinErasedDyck p.val hp.2
  have hd:2*d.semilength=(motzkinDeleteFlat p.val).length:=d.two_mul_semilength_eq_length
  have he:=motzkinDeleteFlat_length_add_flat p.val
  have hl:=hp.1
  let j:Fin (n/2+1):=⟨d.semilength,by omega⟩
  exact ⟨j,⟨⟨motzkinNonflatMask p.val,(mem_motzkinMaskSet _ _ _).mpr
    ⟨(motzkinNonflatMask_length p.val).trans hp.1,(motzkinNonflatMask_count p.val).trans hd.symm⟩⟩,
      ⟨d,rfl⟩⟩⟩

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinUniformDecode (n:ℕ) (x:MotzkinUniformPieces n) : MotzkinSized n := by
  have hm:=(mem_motzkinMaskSet _ _ _).mp x.2.1.prop
  let d:=x.2.2.val
  have hd:d.toList.length=2*x.1.val:=by rw [←d.two_mul_semilength_eq_length,x.2.2.prop]
  have hcount:x.2.1.val.count true=d.toList.length:=hm.2.trans hd.symm
  let w:=motzkinInsertFlat x.2.1.val d.toList
  have hw:=motzkinInsertFlat_spec x.2.1.val d.toList hcount
  have hlen:w.length=n:=
    (motzkinNonflatMask_length w).symm.trans ((congrArg List.length hw.1).trans hm.1)
  have hv:motzkinValid 0 (d.toList.map motzkinLift)=true:=
    (motzkinValid_lift_iff 0 _).mpr ⟨by simpa using d.count_U_eq_count_D,
      by simpa using d.count_D_le_count_U⟩
  have hvalid:motzkinValid 0 w=true:=by
    rw [←motzkinValid_deleteFlat 0 w,hw.2]
    exact hv
  exact ⟨w,(mem_motzkinExcursions _ _).mpr ⟨hlen,hvalid⟩⟩

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinUniformDecode_encode (n:ℕ) (p:MotzkinSized n) :
    motzkinUniformDecode n (motzkinUniformEncode n p)=p := by
  apply Subtype.ext
  exact motzkinInsertFlat_roundtrip p.val

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinUniformEncode_decode (n:ℕ) (x:MotzkinUniformPieces n) :
    motzkinUniformEncode n (motzkinUniformDecode n x)=x := by
  rcases x with ⟨j,m,d⟩
  have hm:=(mem_motzkinMaskSet _ _ _).mp m.prop
  have hd:d.val.toList.length=2*j.val:=by rw [←d.val.two_mul_semilength_eq_length,d.prop]
  have hw:=motzkinInsertFlat_spec m.val d.val.toList (hm.2.trans hd.symm)
  let z:=motzkinUniformEncode n (motzkinUniformDecode n ⟨j,m,d⟩)
  have hdyck:z.2.2.val=d.val:=by
    apply DyckWord.ext
    exact hw.2
  have hj:z.1=j:=by
    apply Fin.ext
    exact z.2.2.prop.symm.trans ((congrArg DyckWord.semilength hdyck).trans d.prop)
  have hmask:z.2.1.val=m.val:=hw.1
  change z=⟨j,m,d⟩
  rcases z with ⟨i,m',d'⟩
  change i=j at hj
  subst i
  have hm':m'=m:=Subtype.ext hmask
  have hd':d'=d:=Subtype.ext hdyck
  subst m'
  subst d'
  rfl

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
def motzkinUniformEquiv (n:ℕ) : MotzkinSized n ≃ MotzkinUniformPieces n where
  toFun:=motzkinUniformEncode n
  invFun:=motzkinUniformDecode n
  left_inv:=motzkinUniformDecode_encode n
  right_inv:=motzkinUniformEncode_decode n

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinWordWeight_const {R:Type*} [CommSemiring R] (a b:R)
    (k:ℕ) (w:List MotzkinStep) :
    motzkinWordWeight (fun _=>a) (fun _=>b) k w=
      a^(w.count flat)*b^(w.count down) := by
  induction w generalizing k with
  | nil=>simp [motzkinWordWeight]
  | cons s w ih=>
    cases s <;> simp [motzkinWordWeight,ih,pow_succ] <;> ring

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinUniformDecode_weight {R:Type*} [CommSemiring R]
    (a b:R) (h n:ℕ) (p:MotzkinUniformPieces n) :
    motzkinWordWeight (fun _=>a) (fun _=>b) h (motzkinUniformDecode n p).val=
      a^(n-2*p.1.val)*b^p.1.val := by
  have hm:=(mem_motzkinMaskSet _ _ _).mp p.2.1.prop
  have hd:p.2.2.val.toList.length=2*p.1.val:=by
    rw [←p.2.2.val.two_mul_semilength_eq_length,p.2.2.prop]
  let w:=(motzkinUniformDecode n p).val
  have hp:=motzkinInsertFlat_spec p.2.1.val p.2.2.val.toList (hm.2.trans hd.symm)
  have hproj:motzkinDeleteFlat w=p.2.2.val.toList:=hp.2
  have hlen:w.length=n:=((mem_motzkinExcursions _ _).mp (motzkinUniformDecode n p).prop).1
  have hf:=motzkinDeleteFlat_length_add_flat w
  rw [hproj,hd,hlen] at hf
  have hflat:w.count flat=n-2*p.1.val:=by omega
  have hdown:w.count down=p.1.val:=by
    rw [←motzkinDeleteFlat_count_down,hproj,←p.2.2.val.semilength_eq_count_D,p.2.2.prop]
  rw [motzkinWordWeight_const]
  change a^w.count flat*b^w.count down=_
  rw [hflat,hdown]

/-- Formula (30.3) computed by transporting genuine path weights through
deletion/reinsertion of exactly the nonhorizontal slots. Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinUniformMoment_formula {R:Type*} [CommSemiring R] (a b:R)
    (h n:ℕ) :
    motzkinMoment (fun _=>a) (fun _=>b) h n =
      ∑ j∈range (n/2+1),(n.choose (2*j):R)*(catalan j:R)*a^(n-2*j)*b^j := by
  classical
  calc
    _ = ∑ w:MotzkinSized n,motzkinWordWeight (fun _=>a) (fun _=>b) h w.val :=
      motzkinMoment_sum_sized _ _ h n
    _ = ∑ p:MotzkinUniformPieces n,a^(n-2*p.1.val)*b^p.1.val := by
      symm
      apply Fintype.sum_equiv (motzkinUniformEquiv n).symm
      intro p
      exact (motzkinUniformDecode_weight a b h n p).symm
    _ = _ := by
      rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
        Nat.cast_mul,Fintype.card_coe,motzkinMaskSet_card,DyckWord.card_dyckWord_semilength_eq_catalan]
      ac_rfl

/-- The central binomial quotient is the ordinary integer Catalan number. Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinUniformMoment_choose_formula {R:Type*} [CommSemiring R]
    (a b:R) (h n:ℕ) :
    motzkinMoment (fun _=>a) (fun _=>b) h n=
      ∑ j∈range (n/2+1),(n.choose (2*j):R)*
        (((2*j).choose j/(j+1):ℕ):R)*a^(n-2*j)*b^j := by
  rw [motzkinUniformMoment_formula]
  simp only [catalan_eq_centralBinom_div,Nat.centralBinom]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinUniformSeries_height {R:Type*} [CommRing R] (a b:R) (h:ℕ) :
    motzkinSeries (fun _=>a) (fun _=>b) h=motzkinSeries (fun _=>a) (fun _=>b) 0 := by
  apply PowerSeries.ext
  intro n
  simp only [motzkinSeries_coeff,motzkinUniformMoment_formula]

/-- Math Workspace anchor: h-b5b3eb6072dda222 -/
theorem motzkinUniformSeries_quadratic {R:Type*} [CommRing R] (a b:R) :
    let F:=motzkinSeries (fun _=>a) (fun _=>b) 0
    F=1+PowerSeries.C a*(PowerSeries.X*F)+
      PowerSeries.C b*(PowerSeries.X^2*F^2) := by
  dsimp
  have e:=motzkinSeries_equation (fun _=>a) (fun _=>b) 0
  rw [motzkinUniformSeries_height a b 1] at e
  simpa [pow_two] using e

end
end MathLibrary.AnalyticCombinatorics
