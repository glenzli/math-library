import MathLibrary.ApproximationTheory.ChebyshevExtremal
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter InnerProductSpace Module
open scoped BigOperators Topology Matrix Polynomial InnerProductSpace
noncomputable section

def fkVand {n : ℕ} (z : Fin n→ℂ) : ℝ := ‖(Matrix.vandermonde z).det‖

theorem fk_vand_prod {n : ℕ} (z : Fin n→ℂ) :
    fkVand z=∏ i : Fin n,∏ j∈Finset.Ioi i,‖z j-z i‖ := by
  rw [fkVand,Matrix.det_vandermonde,norm_prod]
  simp_rw [norm_prod]

theorem fk_vand_nonneg {n : ℕ} (z : Fin n→ℂ) : 0≤fkVand z := norm_nonneg _
theorem fk_vand_pos_iff {n : ℕ} (z : Fin n→ℂ) : 0<fkVand z ↔ Function.Injective z :=
  norm_pos_iff.trans Matrix.det_vandermonde_ne_zero_iff

def fkV (E : Set ℂ) (n : ℕ) : ℝ := sSup (Set.range fun z : Fin n→E => fkVand (fun i => (z i).val))

theorem fk_vand_cont (n : ℕ) : Continuous (fkVand (n:=n)) := by
  change Continuous (fun z : Fin n→ℂ => fkVand z)
  simp_rw [fk_vand_prod]
  exact continuous_finset_prod _ fun i _ => continuous_finset_prod _ fun j _ =>
    ((continuous_apply j).sub (continuous_apply i)).norm

theorem fk_v_max {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (n : ℕ) :
    ∃ z : Fin n→E, fkVand (fun i => (z i).val)=fkV E n ∧
      ∀ w : Fin n→E, fkVand (fun i => (w i).val)≤fkV E n := by
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  obtain ⟨x,hx⟩ := hne
  letI : Nonempty E := ⟨⟨x,hx⟩⟩
  let f : (Fin n→E)→ℝ := fun z => fkVand (fun i => (z i).val)
  have hf : Continuous f := (fk_vand_cont n).comp (continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i)))
  obtain ⟨z,hz,hm⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set (Fin n→E)).Nonempty) hf.continuousOn
  have hme : f z=fkV E n := by
    apply le_antisymm
    · exact le_csSup ⟨f z,by rintro _ ⟨w,rfl⟩; exact hm (Set.mem_univ w)⟩ ⟨z,rfl⟩
    · apply csSup_le (Set.range_nonempty f)
      rintro _ ⟨w,rfl⟩
      exact hm (Set.mem_univ w)
  exact ⟨z,hme,fun w => (hm (Set.mem_univ w)).trans_eq hme⟩

theorem fk_v_nonneg {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (n : ℕ) : 0≤fkV E n := by
  obtain ⟨z,hz,_⟩ := fk_v_max hE hne n
  exact hz ▸ fk_vand_nonneg (fun i => (z i).val)

theorem fk_v_pos {E : Set ℂ} (hE : IsCompact E) (hI : E.Infinite) (n : ℕ) : 0<fkV E n := by
  letI : Infinite E := hI.to_subtype
  let z : Fin n→E := fun i => (Infinite.natEmbedding E) i.val
  have hz : Function.Injective (fun i => (z i).val) := by
    intro i j hij
    exact Fin.ext ((Infinite.natEmbedding E).injective (Subtype.ext hij))
  obtain ⟨w,hw,hmax⟩ := fk_v_max hE hI.nonempty n
  exact ((fk_vand_pos_iff (fun i => (z i).val)).mpr hz).trans_le (hmax z)

def fkFull {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι→ℂ) : ℝ :=
  ∏ i,∏ j, if i=j then 1 else ‖z j-z i‖

theorem fk_full_square {n : ℕ} (z : Fin n→ℂ) : fkFull z=(fkVand z)^2 := by
  let F (i j : Fin n) := ‖z j-z i‖
  have hsplit (i j : Fin n) : (if i=j then (1:ℝ) else F i j)=
      (if i < j then F i j else 1)*(if j < i then F i j else 1) := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [hij,hij.ne,not_lt_of_gt hij]
    · simp
    · simp [hji,hji.ne.symm,not_lt_of_gt hji]
  have h1 : (∏ i : Fin n,∏ j : Fin n, if i < j then F i j else 1) = fkVand z := by
    rw [fk_vand_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [←Finset.prod_filter]
    have he : ((Finset.univ : Finset (Fin n)).filter (fun j => i < j))=Finset.Ioi i := by
      ext j; simp
    rw [he]
  have h2 : (∏ i : Fin n,∏ j : Fin n, if j < i then F i j else 1) = fkVand z := by
    rw [Finset.prod_comm]
    calc
      _ = (∏ i : Fin n,∏ j : Fin n, if i < j then F i j else 1) := by
        apply Finset.prod_congr rfl; intro i _
        apply Finset.prod_congr rfl; intro j _
        simp [F,norm_sub_rev]
      _ = _ := h1
  change (∏ i : Fin n, ∏ j : Fin n, if i=j then 1 else F i j)=_
  simp only [hsplit,Finset.prod_mul_distrib]
  rw [h1,h2,pow_two]

theorem fk_full_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ≃ι) (z : ι→ℂ) : fkFull (z∘e)=fkFull z := by
  unfold fkFull
  rw [← e.prod_comp (fun i => ∏ j, if i=j then 1 else ‖z j-z i‖)]
  apply Finset.prod_congr rfl
  intro i _
  rw [←e.prod_comp (fun j => if e i=j then 1 else ‖z j-z (e i)‖)]
  apply Finset.prod_congr rfl
  intro j _
  simp [e.injective.eq_iff]

def fkDeleted {n : ℕ} (z : Fin (n+1)→ℂ) (i : Fin (n+1)) : Fin n→ℂ :=
  fun j => z (i.succAbove j)

theorem fk_prod_delete {n : ℕ} {M : Type*} [CommMonoid M] (i : Fin (n+1)) (f : Fin (n+1)→M) :
    (∏ j : Fin n, f (i.succAbove j))=∏ j∈Finset.univ.erase i,f j := by
  refine Finset.prod_bij (fun a _ => i.succAbove a) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i a,Finset.mem_univ _⟩
  · intro a _ b _ h
    exact Fin.succAbove_right_injective h
  · intro b hb
    obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hb).1
    exact ⟨a,Finset.mem_univ _,ha⟩
  · intro a _; rfl

theorem fk_full_delete {n : ℕ} (z : Fin (n+1)→ℂ) (i : Fin (n+1)) :
    fkFull (fkDeleted z i) =
      ∏ a ∈ Finset.univ.erase i, ∏ b ∈ Finset.univ.erase i, if a=b then 1 else ‖z b-z a‖ := by
  let F (a b : Fin (n+1)) := if a=b then (1:ℝ) else ‖z b-z a‖
  calc
    fkFull (fkDeleted z i) = ∏ a : Fin n, ∏ b : Fin n, F (i.succAbove a) (i.succAbove b) := by
      unfold fkFull
      apply Finset.prod_congr rfl
      intro a _
      apply Finset.prod_congr rfl
      intro b _
      simp [F,fkDeleted]
    _ = ∏ a : Fin n, ∏ b∈Finset.univ.erase i,F (i.succAbove a) b := by
      apply Finset.prod_congr rfl
      intro a _
      exact fk_prod_delete i (F (i.succAbove a))
    _ = _ := fk_prod_delete i (fun a => ∏ b∈Finset.univ.erase i,F a b)


theorem fk_deleted_full_product {n : ℕ} (z : Fin (n+1)→ℂ) :
    (∏ i : Fin (n+1), fkFull (fkDeleted z i))=fkFull z^(n-1) := by
  let F (a b : Fin (n+1)) := if a=b then (1:ℝ) else ‖z b-z a‖
  simp_rw [fk_full_delete]
  change (∏ i : Fin (n+1),∏ a∈Finset.univ.erase i,∏ b∈Finset.univ.erase i,F a b)=_
  rw [Finset.prod_comm' (t':=Finset.univ) (s':=fun a => Finset.univ.erase a)
      (fun (i a : Fin (n+1)) => by simp [ne_comm])]
  unfold fkFull
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro a _
  rw [Finset.prod_comm' (t':=Finset.univ) (s':=fun b => (Finset.univ.erase a).erase b)
    (fun (i b : Fin (n+1)) => by simp [and_comm,ne_comm])]
  change (∏ b : Fin (n+1),∏ i∈(Finset.univ.erase a).erase b,F a b) =
    (∏ b : Fin (n+1),F a b)^(n-1)
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro b _
  rw [Finset.prod_const]
  by_cases h : a=b
  · simp [F,h]
  · have hb : b∈(Finset.univ : Finset (Fin (n+1))).erase a := Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]

theorem fk_v_deletion_bound {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (n : ℕ) :
    fkV E (n+1)^(n-1)≤fkV E n^(n+1) := by
  obtain ⟨z,hz,_⟩ := fk_v_max hE hne (n+1)
  obtain ⟨w,hw,hmax⟩ := fk_v_max hE hne n
  let v : Fin (n+1)→ℂ := fun i => (z i).val
  have hprod := fk_deleted_full_product v
  rw [fk_full_square] at hprod
  simp_rw [fk_full_square] at hprod
  have hb : ∏ i : Fin (n+1),(fkVand (fkDeleted v i))^2 ≤ ∏ _ : Fin (n+1),(fkV E n)^2 := by
    apply Finset.prod_le_prod
    · intro i _; positivity
    · intro i _
      have hh := hmax (fun j => z (i.succAbove j))
      exact pow_le_pow_left₀ (fk_vand_nonneg _) hh 2
  rw [hprod,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul,←pow_mul] at hb
  have hV1 : fkVand v = fkV E (n+1) := hz
  rw [hV1,mul_comm 2 (n-1),mul_comm 2 (n+1),pow_mul,pow_mul] at hb
  exact (sq_le_sq₀ (pow_nonneg (fk_v_nonneg hE hne _) _) (pow_nonneg (fk_v_nonneg hE hne _) _)).mp hb

def fkD (E : Set ℂ) (n : ℕ) : ℝ := (fkV E n)^(2/((n:ℝ)*(n-1)))

theorem fk_d_nonneg {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (n : ℕ) :
    0≤fkD E n := Real.rpow_nonneg (fk_v_nonneg hE hne n) _

/-- Math Workspace anchor: h-fd7e8355d20529f5
非空复平面紧集实际 Vandermonde 极大值、Fekete 点互异性、归一化 d_n 非增以及非负极限；包含与相似变换单调/尺度性质，有限集超限直径零。 -/
theorem fk_d_succ_le {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) {n : ℕ} (hn : 2≤n) :
    fkD E (n+1)≤fkD E n := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  let r := 2/((n:ℝ)*(n-1)*(n+1))
  have hr : 0≤r := by
    have h := sub_nonneg.mpr hn1.le
    dsimp [r]; positivity
  have h := Real.rpow_le_rpow (pow_nonneg (fk_v_nonneg hE hne _) _) (fk_v_deletion_bound hE hne n) hr
  rw [←Real.rpow_natCast,←Real.rpow_mul (fk_v_nonneg hE hne _),
      ←Real.rpow_natCast,←Real.rpow_mul (fk_v_nonneg hE hne _)] at h
  unfold fkD
  have hcast : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  rw [hcast,Nat.cast_succ] at h
  have h1' : (n:ℝ)-1≠0 := sub_ne_zero.mpr hn1.ne'
  have h2' : (n:ℝ)+1≠0 := by positivity
  have e1 : ((n:ℝ)-1)*r=2/(((n:ℝ)+1)*n) := by
    dsimp [r]
    field_simp [hn0.ne',h1',h2']
  have e2 : ((n:ℝ)+1)*r=2/((n:ℝ)*(n-1)) := by
    dsimp [r]
    field_simp [hn0.ne',h1',h2']
  rw [e1,e2] at h
  simpa using h

def fkDiameter (E : Set ℂ) : ℝ := sInf (Set.range (fun n : ℕ => fkD E (n+2)))

theorem fk_d_tendsto {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) :
    Tendsto (fun n : ℕ => fkD E (n+2)) atTop (𝓝 (fkDiameter E)) := by
  apply tendsto_atTop_ciInf
  · exact antitone_nat_of_succ_le (fun n => fk_d_succ_le hE hne (by omega))
  · exact ⟨0,by rintro _ ⟨n,rfl⟩; exact fk_d_nonneg hE hne _⟩


theorem fk_diam_nonneg {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) : 0≤fkDiameter E :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact fk_d_nonneg hE hne _)

theorem fk_v_mono {E F : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (hF : IsCompact F)
    (hEF : E⊆F) (n : ℕ) : fkV E n≤fkV F n := by
  obtain ⟨z,hz,_⟩ := fk_v_max hE hne n
  obtain ⟨w,hw,hmax⟩ := fk_v_max hF (hne.mono hEF) n
  rw [←hz]
  exact hmax (fun i => ⟨(z i).val,hEF (z i).property⟩)

theorem fk_d_mono {E F : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (hF : IsCompact F)
    (hEF : E⊆F) (n : ℕ) : fkD E n≤fkD F n := by
  apply Real.rpow_le_rpow (fk_v_nonneg hE hne _) (fk_v_mono hE hne hF hEF n)
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    positivity

theorem fk_diam_mono {E F : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (hF : IsCompact F)
    (hEF : E⊆F) : fkDiameter E≤fkDiameter F :=
  le_of_tendsto_of_tendsto (fk_d_tendsto hE hne) (fk_d_tendsto hF (hne.mono hEF))
    (Eventually.of_forall (fun n => fk_d_mono hE hne hF hEF (n+2)))

def fkNorm (E : Set ℂ) [CompactSpace E] (p : ℂ[X]) : ℝ := ‖p.toContinuousMapOn E‖

theorem fk_norm_upper {E : Set ℂ} [CompactSpace E] (p : ℂ[X]) {M : ℝ} (hM : 0≤M)
    (h : ∀ x∈E,‖p.eval x‖≤M) : fkNorm E p≤M :=
  (ContinuousMap.norm_le _ hM).mpr (fun x => h x.val x.property)

theorem fk_norm_eval {E : Set ℂ} [CompactSpace E] (p : ℂ[X]) (x : E) :
    ‖p.eval x.val‖≤fkNorm E p := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn E) x

theorem fk_norm_nonneg {E : Set ℂ} [CompactSpace E] (p : ℂ[X]) : 0≤fkNorm E p := norm_nonneg _

def fkT (E : Set ℂ) [CompactSpace E] (n : ℕ) : ℝ :=
  sInf {v | ∃ p : ℂ[X], p.Monic ∧ p.natDegree=n ∧ v=fkNorm E p}

theorem fk_t_bdd {E : Set ℂ} [CompactSpace E] (n : ℕ) :
    BddBelow {v | ∃ p : ℂ[X], p.Monic ∧ p.natDegree=n ∧ v=fkNorm E p} :=
  ⟨0,by rintro _ ⟨p,_,_,rfl⟩; exact fk_norm_nonneg p⟩

theorem fk_t_nonempty {E : Set ℂ} [CompactSpace E] (n : ℕ) :
    {v | ∃ p : ℂ[X], p.Monic ∧ p.natDegree=n ∧ v=fkNorm E p}.Nonempty :=
  ⟨_,X^n,monic_X_pow n,by simp,rfl⟩

theorem fk_t_nonneg {E : Set ℂ} [CompactSpace E] (n : ℕ) : 0≤fkT E n :=
  le_csInf (fk_t_nonempty n) (by rintro _ ⟨p,_,_,rfl⟩; exact fk_norm_nonneg p)

theorem fk_t_le_norm {E : Set ℂ} [CompactSpace E] {n : ℕ} (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    fkT E n≤fkNorm E p := csInf_le (fk_t_bdd n) ⟨p,hp,hd,rfl⟩

theorem fk_t_zero_degree {E : Set ℂ} [CompactSpace E] (hne : E.Nonempty) : fkT E 0=1 := by
  letI : Nonempty E := hne.to_subtype
  apply le_antisymm
  · have h := fk_t_le_norm (E:=E) (1:ℂ[X]) monic_one natDegree_one
    simpa [fkNorm,show (1:ℂ[X]).toContinuousMapOn E=1 by ext x; simp,norm_one] using h
  · apply le_csInf (fk_t_nonempty 0)
    rintro _ ⟨p,hp,hd,rfl⟩
    have h : p=1 := by
      have hc : p.coeff 0=1 := by rw [←hd,hp.coeff_natDegree]
      rw [eq_C_of_natDegree_eq_zero hd,hc,C_1]
    simp [h,fkNorm,show (1:ℂ[X]).toContinuousMapOn E=1 by ext x; simp]

def fkPolySpace (E : Set ℂ) (n : ℕ) : Submodule ℂ C(E,ℂ) :=
  (degreeLE ℂ n).map (Polynomial.toContinuousMapOnAlgHom E).toLinearMap

theorem fk_mem_space {E : Set ℂ} {n : ℕ} {g : C(E,ℂ)} :
    g∈fkPolySpace E n ↔ ∃ p : ℂ[X], p.natDegree≤n ∧ p.toContinuousMapOn E=g := by
  change (∃ p : ℂ[X], p∈degreeLE ℂ n ∧ p.toContinuousMapOn E=g) ↔ _
  simp only [mem_degreeLE,←natDegree_le_iff_degree_le]

theorem fk_finite_space (E : Set ℂ) (n : ℕ) : FiniteDimensional ℂ (fkPolySpace E n) := by
  haveI : FiniteDimensional ℂ (degreeLE ℂ n) := by
    rw [degreeLE_eq_span_X_pow]
    exact FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  unfold fkPolySpace
  infer_instance

theorem fk_monic_sub_Xpow {n : ℕ} (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n+1) :
    ((X:ℂ[X])^(n+1)-p).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub,coeff_X_pow]
  by_cases h : j=n+1
  · subst j
    rw [←hd,hp.coeff_natDegree]
    simp [hd]
  · have hj' : p.natDegree<j := by omega
    rw [coeff_eq_zero_of_natDegree_lt hj']
    simp [h]

theorem fk_monic_Xpow_sub {n : ℕ} (p : ℂ[X]) (hd : p.natDegree≤n) :
    ((X:ℂ[X])^(n+1)-p).Monic ∧ ((X:ℂ[X])^(n+1)-p).natDegree=n+1 := by
  have hdeg : ((X:ℂ[X])^(n+1)-p).natDegree≤n+1 :=
    (natDegree_sub_le _ _).trans (by simp; omega)
  have hc : ((X:ℂ[X])^(n+1)-p).coeff (n+1)=1 := by
    rw [coeff_sub,coeff_X_pow,coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  have hD := natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hc]; norm_num)
  exact ⟨by rw [Monic,leadingCoeff,hD,hc],hD⟩

theorem fk_t_min {E : Set ℂ} [CompactSpace E] (hne : E.Nonempty) (n : ℕ) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree=n ∧ fkNorm E p=fkT E n := by
  cases n with
  | zero =>
    letI : Nonempty E := hne.to_subtype
    refine ⟨1,monic_one,natDegree_one,?_⟩
    rw [fk_t_zero_degree hne]
    simp [fkNorm,show (1:ℂ[X]).toContinuousMapOn E=1 by ext x; simp]
  | succ n =>
    let Y := fkPolySpace E n
    haveI : FiniteDimensional ℂ Y := fk_finite_space E n
    let f := ((X:ℂ[X])^(n+1)).toContinuousMapOn E
    let B := Metric.closedBall (0:Y) (2*‖f‖)
    have hB : IsCompact B := isCompact_closedBall _ _
    have hz : (0:Y)∈B := by simp [B]
    let err (g : Y) := ‖f-(g:C(E,ℂ))‖
    have hcont : Continuous err := (continuous_const.sub continuous_subtype_val).norm
    obtain ⟨g,hgB,hmin⟩ := hB.exists_isMinOn ⟨0,hz⟩ hcont.continuousOn
    have hgz : err g≤‖f‖ := by have h := hmin hz; simpa [err] using h
    have hall (u : Y) : err g≤err u := by
      by_cases hu : u∈B
      · exact hmin hu
      · have hu' : 2*‖f‖<‖(u:C(E,ℂ))‖ := by
          simpa only [B,Metric.mem_closedBall,dist_zero_right,not_le,Submodule.coe_norm] using hu
        have htri : ‖(u:C(E,ℂ))‖≤‖f‖+err u := by
          calc
            _=‖f-(f-(u:C(E,ℂ)))‖ := by rw [sub_sub_cancel]
            _≤_ := norm_sub_le _ _
        linarith
    obtain ⟨q,hq,hqm⟩ := fk_mem_space.mp g.property
    let p := (X:ℂ[X])^(n+1)-q
    have hp := fk_monic_Xpow_sub q hq
    have he : fkNorm E p=err g := by
      dsimp [fkNorm,p,err,f]; rw [show ((X:ℂ[X])^(n+1)-q).toContinuousMapOn E =
        ((X:ℂ[X])^(n+1)).toContinuousMapOn E-q.toContinuousMapOn E by ext x; simp,hqm]
    refine ⟨p,hp.1,hp.2,le_antisymm ?_ (fk_t_le_norm p hp.1 hp.2)⟩
    apply le_csInf (fk_t_nonempty _)
    rintro _ ⟨r,hr,hd,rfl⟩
    let u : Y := ⟨((X:ℂ[X])^(n+1)-r).toContinuousMapOn E,fk_mem_space.mpr ⟨_,fk_monic_sub_Xpow r hr hd,rfl⟩⟩
    rw [he]
    have hh := hall u
    have he' : err u=fkNorm E r := by
      dsimp [err,u,f,fkNorm]
      congr 1
      ext x
      simp
    exact hh.trans_eq he'

theorem fk_t_pos {E : Set ℂ} [CompactSpace E] (hI : E.Infinite) (n : ℕ) : 0<fkT E n := by
  obtain ⟨p,hp,hd,he⟩ := fk_t_min hI.nonempty n
  rw [←he]
  by_contra! h
  have hzero : p.toContinuousMapOn E=0 := norm_eq_zero.mp (le_antisymm h (fk_norm_nonneg p))
  have hroots : E⊆{x | p.IsRoot x} := by
    intro x hx
    have hh := congrArg (fun f : C(E,ℂ) => f ⟨x,hx⟩) hzero
    exact hh
  exact (p.finite_setOf_isRoot hp.ne_zero).not_infinite (hI.mono hroots)

theorem fk_t_submultiplicative {E : Set ℂ} [CompactSpace E] (hne : E.Nonempty) (m n : ℕ) :
    fkT E (m+n)≤fkT E m*fkT E n := by
  obtain ⟨p,hp,hd,hpE⟩ := fk_t_min hne m
  obtain ⟨q,hq,he,hqE⟩ := fk_t_min hne n
  rw [←hpE,←hqE]
  apply (fk_t_le_norm (p*q) (hp.mul hq) (by rw [natDegree_mul hp.ne_zero hq.ne_zero,hd,he])).trans
  have hm : (p*q).toContinuousMapOn E=p.toContinuousMapOn E*q.toContinuousMapOn E := by ext x; simp
  rw [fkNorm,hm]
  exact norm_mul_le _ _


def fkRoot (E : Set ℂ) [CompactSpace E] (n : ℕ) : ℝ := (fkT E n)^((n:ℝ)⁻¹)
def fkCheb (E : Set ℂ) [CompactSpace E] : ℝ := sInf (Set.range (fun n : ℕ => fkRoot E (n+1)))

theorem fk_root_nonneg {E : Set ℂ} [CompactSpace E] (n : ℕ) : 0≤fkRoot E n :=
  Real.rpow_nonneg (fk_t_nonneg n) _

theorem fk_cheb_le_root {E : Set ℂ} [CompactSpace E] (n : ℕ) (hn : 0<n) : fkCheb E≤fkRoot E n := by
  apply csInf_le ⟨0,by rintro _ ⟨j,rfl⟩; exact fk_root_nonneg _⟩
  exact ⟨n-1,congrArg (fkRoot E) (Nat.sub_add_cancel (by omega : 1≤n))⟩

theorem fk_cheb_nonneg {E : Set ℂ} [CompactSpace E] : 0≤fkCheb E :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨j,rfl⟩; exact fk_root_nonneg _)

theorem fk_t_pow_root {E : Set ℂ} [CompactSpace E] {n : ℕ} (hn : 0<n) :
    (fkRoot E n)^n=fkT E n := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [fkRoot,←Real.rpow_natCast,←Real.rpow_mul (fk_t_nonneg _),inv_mul_cancel₀ h,Real.rpow_one]

theorem fk_root_eventually_lt {E : Set ℂ} [CompactSpace E] (hI : E.Infinite) (B : ℝ)
    (hB : fkCheb E<B) : ∀ᶠ n : ℕ in atTop, fkRoot E n<B := by
  have hBp : 0<B := fk_cheb_nonneg.trans_lt hB
  obtain ⟨x,⟨k,hk⟩,hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hB
  have hk' : fkRoot E (k+1)<B := (show fkRoot E (k+1)=x from hk).trans_lt hx
  let u := fun n : ℕ => Real.log (fkT E n)
  have hu : Subadditive u := by
    intro m n
    exact (Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (fk_t_pos hI _))
      (Set.mem_Ioi.mpr (mul_pos (fk_t_pos hI _) (fk_t_pos hI _))) (fk_t_submultiplicative hI.nonempty m n)).trans_eq
        (Real.log_mul (fk_t_pos hI _).ne' (fk_t_pos hI _).ne')
  have hklog : u (k+1)/(k+1:ℕ) < Real.log B := by
    have hh : Real.log (fkRoot E (k+1))<Real.log B := Real.strictMonoOn_log (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (fk_t_pos hI _) _)) (Set.mem_Ioi.mpr hBp) hk'
    rw [fkRoot,Real.log_rpow (fk_t_pos hI _)] at hh
    simpa [u,div_eq_mul_inv,mul_comm] using hh
  filter_upwards [hu.eventually_div_lt_of_div_lt (Nat.succ_ne_zero k) hklog,eventually_ne_atTop (0:ℕ)] with n hn hn0
  have hlog : Real.log (fkRoot E n)<Real.log B := by
    rw [fkRoot,Real.log_rpow (fk_t_pos hI _)]
    simpa [u,div_eq_mul_inv,mul_comm] using hn
  exact (Real.strictMonoOn_log.lt_iff_lt (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (fk_t_pos hI _) _)) (Set.mem_Ioi.mpr hBp)).mp hlog

/-- Math Workspace anchor: h-18ddda0a3040e664
真实复首一多项式一致范数的下确界 t_n 可达，任意无限复紧集 t_n>0、次乘性，根范数极限为正次数下确界（允许零）。原点圆和圆盘 t_n=R^n、t=R，含零半径边界。 -/
theorem fk_t_tendsto_infinite {E : Set ℂ} [CompactSpace E] (hI : E.Infinite) :
    Tendsto (fkRoot E) atTop (𝓝 (fkCheb E)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact hl.trans_le (fk_cheb_le_root n hn)
  · exact fk_root_eventually_lt hI

theorem fk_t_finite_zero {E : Set ℂ} [CompactSpace E] (hfin : E.Finite)
    (n : ℕ) (hn : hfin.toFinset.card≤n) : fkT E n=0 := by
  classical
  let p : ℂ[X] := (X:ℂ[X])^(n-hfin.toFinset.card)*∏ x∈hfin.toFinset, (X-Polynomial.C x)
  have hprod : (∏ x∈hfin.toFinset, (X-Polynomial.C x)).Monic :=
    monic_prod_of_monic hfin.toFinset (fun x => X-Polynomial.C x) (fun x _ => monic_X_sub_C x)
  have hmon : p.Monic := (monic_X_pow _).mul hprod
  have hdeg : p.natDegree=n := by
    unfold p
    rw [natDegree_mul (monic_X_pow _).ne_zero hprod.ne_zero,natDegree_X_pow,
      natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)]
    simp
    omega
  have hnorm : fkNorm E p=0 := by
    apply le_antisymm (fk_norm_upper p le_rfl ?_) (fk_norm_nonneg p)
    intro x hx
    have hp : p.eval x=0 := by
      unfold p
      rw [eval_mul,eval_prod]
      have hz : ∏ y∈hfin.toFinset, (X-Polynomial.C y).eval x=0 :=
        Finset.prod_eq_zero (hfin.mem_toFinset.mpr hx) (by simp)
      rw [hz,mul_zero]
    simp [hp]
  exact le_antisymm ((fk_t_le_norm p hmon hdeg).trans_eq hnorm) (fk_t_nonneg _)

theorem fk_v_finite_zero {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (hfin : E.Finite)
    (n : ℕ) (hn : hfin.toFinset.card<n) : fkV E n=0 := by
  classical
  obtain ⟨z,hz,_⟩ := fk_v_max hE hne n
  have hninj : ¬ Function.Injective (fun i => (z i).val) := by
    intro hi
    have hs : (Finset.univ.image (fun i => (z i).val))⊆hfin.toFinset := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hfin.mem_toFinset.mpr (z i).property
    have h := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at h
    omega
  rw [←hz,fkVand,norm_eq_zero]
  exact not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hninj)

theorem fk_finite_limits {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty) (hfin : E.Finite) :
    fkDiameter E=0 ∧ fkCheb E=0 ∧ Tendsto (fkRoot E) atTop (𝓝 0) := by
  have hroot (n : ℕ) (hn : hfin.toFinset.card≤n) (hn' : 0<n) : fkRoot E n=0 := by
    rw [fkRoot,fk_t_finite_zero hfin n hn,Real.zero_rpow (inv_ne_zero (by exact_mod_cast hn'.ne'))]
  have hd : fkDiameter E=0 := by
    apply le_antisymm
    · let n := hfin.toFinset.card+2
      have hv : fkD E n=0 := by
        rw [fkD,fk_v_finite_zero hE hne hfin n (by omega),Real.zero_rpow]
        have h : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
        have hn0 : (0:ℝ)<n := by linarith
        exact ne_of_gt (div_pos (by norm_num) (mul_pos hn0 (sub_pos.mpr h)))
      have h := csInf_le (s:=Set.range (fun n : ℕ => fkD E (n+2)))
        ⟨0,by rintro _ ⟨m,rfl⟩; exact fk_d_nonneg hE hne _⟩ ⟨hfin.toFinset.card,rfl⟩
      exact h.trans_eq hv
    · exact fk_diam_nonneg hE hne
  have ht : fkCheb E=0 := by
    apply le_antisymm
    · exact (fk_cheb_le_root (n:=hfin.toFinset.card+1) (by omega)).trans_eq (hroot _ (by omega) (by omega))
    · exact fk_cheb_nonneg
  refine ⟨hd,ht,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (hfin.toFinset.card+1)] with n hn
  exact (hroot n (by omega) (by omega)).symm


def fkNodeFactor {n : ℕ} (z : Fin n→ℂ) (i : Fin n) : ℂ[X] :=
  ∏ j∈Finset.univ.erase i, (X-Polynomial.C (z j))

theorem fk_node_factor_monic {n : ℕ} (z : Fin n→ℂ) (i : Fin n) :
    (fkNodeFactor z i).Monic ∧ (fkNodeFactor z i).natDegree=n-1 := by
  refine ⟨monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (z j)),?_⟩
  rw [fkNodeFactor,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (z j))]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

theorem fk_node_factor_eval {n : ℕ} (z : Fin n→ℂ) (i : Fin n) (x : ℂ) :
    ‖(fkNodeFactor z i).eval x‖=∏ j∈Finset.univ.erase i,‖x-z j‖ := by
  rw [fkNodeFactor,eval_prod,norm_prod]
  simp

theorem fk_node_factor_nonzero {n : ℕ} (z : Fin n→ℂ) (hi : Function.Injective z) (i : Fin n) :
    (fkNodeFactor z i).eval (z i)≠0 := by
  rw [fkNodeFactor,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hi h).symm)

theorem fk_full_split {n : ℕ} (z : Fin (n+1)→ℂ) (i : Fin (n+1)) :
    fkFull z=fkFull (fkDeleted z i)*‖(fkNodeFactor z i).eval (z i)‖^2 := by
  let F (a b : Fin (n+1)) := if a=b then (1:ℝ) else ‖z b-z a‖
  have hrow (a : Fin (n+1)) :
      (∏ b : Fin (n+1),F a b) = F a i *∏ b∈Finset.univ.erase i,F a b :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [fk_full_delete,fk_node_factor_eval]
  change (∏ a : Fin (n+1),∏ b : Fin (n+1),F a b)=_
  simp_rw [hrow,Finset.prod_mul_distrib]
  have hc : (∏ a : Fin (n+1),F a i)=∏ j∈Finset.univ.erase i,‖z i-z j‖ := by
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [F,if_pos rfl,one_mul]
    apply Finset.prod_congr rfl
    intro j hj; rw [if_neg (Finset.mem_erase.mp hj).1]
  have hr : (∏ b∈Finset.univ.erase i,F i b)=∏ j∈Finset.univ.erase i,‖z i-z j‖ := by
    apply Finset.prod_congr rfl; intro j hj
    rw [show F i j=‖z j-z i‖ by simp [F,Ne.symm (Finset.mem_erase.mp hj).1],norm_sub_rev]
  rw [hc,←Finset.mul_prod_erase _ _ (Finset.mem_univ i),hr]
  ring

theorem fk_update_deleted {n : ℕ} (z : Fin (n+1)→ℂ) (i : Fin (n+1)) (x : ℂ) :
    fkDeleted (Function.update z i x) i=fkDeleted z i := by
  funext j
  simp [fkDeleted]

theorem fk_update_factor {n : ℕ} (z : Fin n→ℂ) (i : Fin n) (x : ℂ) :
    fkNodeFactor (Function.update z i x) i=fkNodeFactor z i := by
  unfold fkNodeFactor
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem fk_fekete_factor_max {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) {n : ℕ}
    (z : Fin (n+1)→E) (hmax : fkVand (fun j => (z j).val)=fkV E (n+1))
    (hinj : Function.Injective (fun j => (z j).val)) (i : Fin (n+1)) (x : E) :
    ‖(fkNodeFactor (fun j => (z j).val) i).eval x.val‖≤
      ‖(fkNodeFactor (fun j => (z j).val) i).eval (z i).val‖ := by
  let v : Fin (n+1)→ℂ := fun j => (z j).val
  let w := Function.update z i x
  have hw : (fun j => (w j).val)=Function.update v i x.val := by
    funext j
    by_cases hj : j=i
    · subst j; simp [w,v]
    · simp [w,v,Function.update_of_ne hj]
  obtain ⟨a,ha,hbound⟩ := fk_v_max hE hne (n+1)
  have hb : fkVand (Function.update v i x.val)≤fkVand v := by
    rw [←hw,show fkVand v=fkV E (n+1) from hmax]
    exact hbound w
  have hsq := pow_le_pow_left₀ (fk_vand_nonneg _) hb 2
  rw [←fk_full_square,←fk_full_square,fk_full_split (Function.update v i x.val) i,
      fk_full_split v i,fk_update_deleted,fk_update_factor,Function.update_self] at hsq
  have hdel : 0<fkFull (fkDeleted v i) := by
    rw [fk_full_square]
    exact sq_pos_of_pos ((fk_vand_pos_iff _).mpr (hinj.comp Fin.succAbove_right_injective))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((mul_le_mul_iff_of_pos_left hdel).mp hsq)

theorem fk_node_factor_fullprod {n : ℕ} (z : Fin n→ℂ) :
    ∏ i,‖(fkNodeFactor z i).eval (z i)‖=fkFull z := by
  unfold fkFull
  apply Finset.prod_congr rfl
  intro i _
  rw [fk_node_factor_eval]
  have h : ((Finset.univ : Finset (Fin n)).filter (fun j => ¬i=j))=Finset.univ.erase i := by
    ext j; simp [ne_comm]
  simp_rw [show (fun j : Fin n => if i=j then (1:ℝ) else ‖z j-z i‖) =
    (fun j => if ¬i=j then ‖z i-z j‖ else 1) by funext j; by_cases hj : i=j <;> simp [hj,norm_sub_rev]]
  rw [←Finset.prod_filter,h]

def fkLagrange {n : ℕ} (z : Fin n→ℂ) (i : Fin n) : ℂ[X] :=
  Polynomial.C ((fkNodeFactor z i).eval (z i))⁻¹*fkNodeFactor z i

theorem fk_lagrange_max {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty)
    {n : ℕ} (z : Fin (n+1)→E) (hmax : fkVand (fun j => (z j).val)=fkV E (n+1))
    (hinj : Function.Injective (fun j => (z j).val)) (i : Fin (n+1)) :
    fkNorm E (fkLagrange (fun j => (z j).val) i)=1 ∧
      (fkLagrange (fun j => (z j).val) i).eval (z i).val=1 := by
  let v := fun j => (z j).val
  let p := fkNodeFactor v i
  have hp0 : p.eval (v i)≠0 := fk_node_factor_nonzero v hinj i
  have he : (fkLagrange v i).eval (v i)=1 := by
    simp [fkLagrange,p,hp0]
  refine ⟨le_antisymm (fk_norm_upper _ (by norm_num) ?_) ?_,he⟩
  · intro x hx
    have h := fk_fekete_factor_max hE hne z hmax hinj i ⟨x,hx⟩
    change ‖p.eval x‖≤‖p.eval (v i)‖ at h
    change ‖(fkLagrange v i).eval x‖≤1
    simp only [fkLagrange,eval_mul,eval_C,norm_mul,norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hp0)).mpr (by simpa using h)
  · have h := fk_norm_eval (fkLagrange v i) (z i)
    rw [he,norm_one] at h
    exact h


theorem fk_t_fekete_bound {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hI : E.Infinite) {n : ℕ}
    (hn : 0<n) :
    fkRoot E n≤fkD E (n+1) := by
  obtain ⟨z,hz,hmax⟩ := fk_v_max hE hI.nonempty (n+1)
  let v : Fin (n+1)→ℂ := fun j => (z j).val
  have hv : 0<fkVand v := by rw [show fkVand v=fkV E (n+1) from hz]; exact fk_v_pos hE hI _
  have hi : Function.Injective v := (fk_vand_pos_iff _).mp hv
  have ht (i : Fin (n+1)) : fkT E n≤‖(fkNodeFactor v i).eval (v i)‖ := by
    have h := fk_node_factor_monic v i
    exact (fk_t_le_norm _ h.1 (by simpa using h.2)).trans
      (fk_norm_upper _ (norm_nonneg _) (fun x hx => fk_fekete_factor_max hE hI.nonempty z hz hi i ⟨x,hx⟩))
  have hprod : (fkT E n)^(n+1)≤(fkV E (n+1))^2 := by
    have h := Finset.prod_le_prod (s:=Finset.univ) (fun i (_ : i∈Finset.univ) => fk_t_nonneg (E:=E) n) (fun i _ => ht i)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,fk_node_factor_fullprod,fk_full_square,show fkVand v=fkV E (n+1) from hz] at h
    exact h
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  let r := 1/((n:ℝ)*(n+1))
  have hr : 0≤r := by dsimp [r]; positivity
  have h := Real.rpow_le_rpow (pow_nonneg (fk_t_nonneg (E:=E) _) _) hprod hr
  rw [←Real.rpow_natCast,←Real.rpow_mul (fk_t_nonneg (E:=E) _),
      ←Real.rpow_natCast,←Real.rpow_mul (fk_v_nonneg hE hI.nonempty _)] at h
  rw [Nat.cast_succ] at h
  have hnp : (n:ℝ)+1≠0 := by positivity
  have he1 : ((n:ℝ)+1)*r=(n:ℝ)⁻¹ := by dsimp [r]; field_simp [hn0.ne',hnp]
  have he2 : (2:ℝ)*r=2/(((n:ℝ)+1)*n) := by dsimp [r]; ring
  rw [he1,show ((2:ℕ):ℝ)=2 by norm_num,he2] at h
  simpa [fkRoot,fkD] using h

theorem fk_vand_monic_det_bound {E : Set ℂ} [CompactSpace E] (hne : E.Nonempty) {n : ℕ} (z : Fin n→E) :
    fkVand (fun i => (z i).val)≤(n.factorial:ℝ)*∏ i : Fin n, fkT E i.val := by
  choose p hp hd he using (fun i : Fin n => fk_t_min hne i.val)
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => (p j).eval (z i).val)
  have hdet : (Matrix.vandermonde (fun i => (z i).val)).det=A.det :=
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ p hd hp
  rw [fkVand,hdet,Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖(Equiv.Perm.sign σ : ℂ)*∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, fkT E i.val := by
      apply Finset.sum_le_sum
      intro σ _
      have hsg : ‖(Equiv.Perm.sign σ:ℂ)‖=1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> rw [h] <;> norm_num
      rw [norm_mul,hsg,one_mul,norm_prod]
      apply Finset.prod_le_prod
      · intro i _; positivity
      · intro i _
        change ‖(p i).eval (z (σ i)).val‖≤_
        exact (fk_norm_eval _ (z (σ i))).trans_eq (he _)
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul]


theorem fk_v_monic_det_bound {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty) (n : ℕ) :
    fkV E n≤(n.factorial:ℝ)*∏ i : Fin n, fkT E i.val := by
  obtain ⟨z,hz,_⟩ := fk_v_max hE hne n
  rw [←hz]
  exact fk_vand_monic_det_bound hne z


theorem fk_sum_indices (n : ℕ) : (∑ i : Fin n, (i.val:ℝ))=(n:ℝ)*(n-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ))]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem fk_log_t_constant {E : Set ℂ} [CompactSpace E] (hI : E.Infinite) (B : ℝ)
    (hB : fkCheb E<B) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ, Real.log (fkT E n)≤n*Real.log B+C := by
  have hBp : 0<B := fk_cheb_nonneg.trans_lt hB
  obtain ⟨N,hN⟩ := eventually_atTop.mp (fk_root_eventually_lt hI B hB)
  let C := ∑ j∈Finset.range (N+1), |Real.log (fkT E j)-(j:ℝ)*Real.log B|
  have hc : 0≤C := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  refine ⟨C,hc,fun n => ?_⟩
  by_cases hn : n≤N
  · have h := Finset.single_le_sum (f:=fun j => |Real.log (fkT E j)-(j:ℝ)*Real.log B|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (show n<N+1 by omega))
    change |Real.log (fkT E n)-(n:ℝ)*Real.log B|≤C at h
    linarith [(abs_le.mp h).2]
  · have hn0 : 0<n := by omega
    have hn' := hN n (by omega)
    have hnr : 0<(n:ℝ) := by exact_mod_cast hn0
    have hp : 0<fkRoot E n := Real.rpow_pos_of_pos (fk_t_pos hI n) _
    have hh := Real.log_le_log hp hn'.le
    rw [fkRoot,Real.log_rpow (fk_t_pos hI n)] at hh
    have hh' : Real.log (fkT E n) / n ≤ Real.log B := by simpa [div_eq_mul_inv,mul_comm] using hh
    have hb := (div_le_iff₀ hnr).mp hh'
    nlinarith

theorem fk_log_d_upper {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hI : E.Infinite)
    (B C : ℝ) (hC : ∀ n : ℕ,Real.log (fkT E n)≤n*Real.log B+C)
    {n : ℕ} (hn : 2≤n) :
    Real.log (fkD E n)≤Real.log B+2*(Real.log n+C)/((n:ℝ)-1) := by
  have hV := fk_v_pos hE hI n
  have hdet := Real.log_le_log hV (fk_v_monic_det_bound hE hI.nonempty n)
  have hfp : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : 0<∏ i : Fin n,fkT E i.val := Finset.prod_pos (fun i _ => fk_t_pos hI _) 
  rw [Real.log_mul hfp.ne' hp.ne',Real.log_prod (fun i _ => (fk_t_pos hI _).ne')] at hdet
  have hfac : Real.log (n.factorial:ℝ)≤n*Real.log n := by
    have hh : (n.factorial:ℝ)≤(n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    exact (Real.log_le_log hfp hh).trans_eq (Real.log_pow _ _)
  have hsum : ∑ i : Fin n,Real.log (fkT E i.val)≤(n:ℝ)*((n:ℝ)-1)/2*Real.log B+n*C := by
    calc
      _≤∑ i : Fin n, ((i.val:ℝ)*Real.log B+C) := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin n))) (fun i _ => hC i.val)
      _=_ := by rw [Finset.sum_add_distrib,←Finset.sum_mul,fk_sum_indices,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hd : 0<(n:ℝ)*(n-1) := mul_pos hn0 (sub_pos.mpr hn1)
  rw [fkD,Real.log_rpow hV]
  calc
    _ ≤ (2/((n:ℝ)*(n-1)))*((n:ℝ)*Real.log n+(n:ℝ)*((n:ℝ)-1)/2*Real.log B+n*C) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hd.le)
    _ = _ := by
      have h1 : (n:ℝ)-1≠0 := sub_ne_zero.mpr hn1.ne'
      field_simp [hn0.ne',h1]
      ring

theorem fk_shift_nat (k : ℕ) : Tendsto (fun n : ℕ => n+k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  omega

theorem fk_log_ratio_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ => 2*(Real.log ((n+2:ℕ):ℝ)+C)/(((n+2:ℕ):ℝ)-1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x/(x-1)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => (x-1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h3 := h1.add (tendsto_const_nhds.mul h2 : Tendsto (fun x : ℝ => C*(x-1)⁻¹) atTop (𝓝 (C*0)))
  have h4 : Tendsto (fun x : ℝ => 2*(Real.log x+C)/(x-1)) atTop (𝓝 0) := by
    convert tendsto_const_nhds.mul h3 using 1
    · funext x
      field_simp
    · simp
  exact h4.comp (tendsto_natCast_atTop_atTop.comp (fk_shift_nat 2))

theorem fk_diam_eq_cheb_infinite {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hI : E.Infinite) :
    fkDiameter E=fkCheb E := by
  apply le_antisymm
  · by_contra! h
    let B := (fkDiameter E+fkCheb E)/2
    have hB : fkCheb E<B := by dsimp [B]; linarith
    have hBd : B<fkDiameter E := by dsimp [B]; linarith
    have hBp : 0<B := fk_cheb_nonneg.trans_lt hB
    have hd : 0<fkDiameter E := hBp.trans hBd
    obtain ⟨C,hC,hCbound⟩ := fk_log_t_constant hI B hB
    have hlog : Tendsto (fun n : ℕ => Real.log (fkD E (n+2))) atTop (𝓝 (Real.log (fkDiameter E))) :=
      (Real.continuousAt_log hd.ne').tendsto.comp (fk_d_tendsto hE hI.nonempty)
    have hbound : Tendsto (fun n : ℕ => Real.log B+2*(Real.log ((n+2:ℕ):ℝ)+C)/(((n+2:ℕ):ℝ)-1)) atTop (𝓝 (Real.log B)) := by
      simpa using tendsto_const_nhds.add (fk_log_ratio_tendsto C)
    have hle := le_of_tendsto_of_tendsto hlog hbound (Eventually.of_forall (fun n => fk_log_d_upper hE hI B C hCbound (by omega)))
    exact (not_le_of_gt (Real.strictMonoOn_log (Set.mem_Ioi.mpr hBp) (Set.mem_Ioi.mpr hd) hBd)) hle
  · have hroot : Tendsto (fun n : ℕ => fkRoot E (n+1)) atTop (𝓝 (fkCheb E)) :=
      (fk_t_tendsto_infinite hI).comp (fk_shift_nat 1)
    exact le_of_tendsto_of_tendsto hroot (fk_d_tendsto hE hI.nonempty)
      (Eventually.of_forall (fun n => fk_t_fekete_bound hE hI (n:=n+1) (by omega)))

/-- Math Workspace anchor: h-52fa5676c1e5683a
对任意非空复紧集，真实超限直径 d(E) 等于真实首一多项式 Chebyshev 常数 t(E)，含有限及无限紧集、零容量情形。 -/
theorem fk_diam_eq_cheb {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty) :
    fkDiameter E=fkCheb E ∧ Tendsto (fkRoot E) atTop (𝓝 (fkCheb E)) := by
  by_cases hI : E.Infinite
  · exact ⟨fk_diam_eq_cheb_infinite hE hI,fk_t_tendsto_infinite hI⟩
  · obtain ⟨hd,ht,hlim⟩ := fk_finite_limits hE hne (Set.not_infinite.mp hI)
    exact ⟨hd.trans ht.symm,ht ▸ hlim⟩


def fkSimilarity (a b : ℂ) (E : Set ℂ) : Set ℂ := (fun z => a+b*z) '' E

theorem fk_full_similarity {n : ℕ} (a b : ℂ) (z : Fin n→ℂ) :
    fkFull (fun i => a+b*z i)=‖b‖^(n*(n-1))*fkFull z := by
  let F (i j : Fin n) := if i=j then (1:ℝ) else ‖b‖
  let D (i j : Fin n) := if i=j then (1:ℝ) else ‖z j-z i‖
  have he (i j : Fin n) : (if i=j then (1:ℝ) else ‖(a+b*z j)-(a+b*z i)‖)=F i j*D i j := by
    by_cases h : i=j
    · simp [F,D,h]
    · simp [F,D,h,show a+b*z j-(a+b*z i)=b*(z j-z i) by ring]
  have hrow (i : Fin n) : ∏ j,F i j=‖b‖^(n-1) := by
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [F,if_pos rfl,one_mul]
    calc
      _ = ∏ j∈Finset.univ.erase i,‖b‖ := by
        apply Finset.prod_congr rfl; intro j hj
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
      _ = _ := by rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  unfold fkFull
  simp only [he,Finset.prod_mul_distrib,hrow,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]
  rw [mul_comm (n-1) n]

theorem fk_v_similarity_sq {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (a b : ℂ) (n : ℕ) :
    fkV (fkSimilarity a b E) n^2=‖b‖^(n*(n-1))*(fkV E n)^2 := by
  have hF : IsCompact (fkSimilarity a b E) := hE.image (continuous_const.add (continuous_const.mul continuous_id))
  have hnF := hne.image (fun z => a+b*z)
  obtain ⟨z,hz,hzmax⟩ := fk_v_max hE hne n
  obtain ⟨w,hw,hwmax⟩ := fk_v_max hF hnF n
  let v : Fin n→fkSimilarity a b E := fun i => ⟨a+b*(z i).val,⟨(z i).val,(z i).property,rfl⟩⟩
  have h1 := pow_le_pow_left₀ (fk_vand_nonneg _) (hwmax v) 2
  rw [←fk_full_square,fk_full_similarity,fk_full_square,hz] at h1
  have hpre (i : Fin n) : ∃ x : E, a+b*x.val=(w i).val := by
    obtain ⟨x,hx,he⟩ := (w i).property
    exact ⟨⟨x,hx⟩,he⟩
  choose u hu using hpre
  have h2 := pow_le_pow_left₀ (fk_vand_nonneg _) (hzmax u) 2
  have hs : (fun i => (w i).val)=(fun i => a+b*(u i).val) := by funext i; exact (hu i).symm
  have h3 := fk_full_similarity a b (fun i => (u i).val)
  rw [←hs,fk_full_square,fk_full_square,hw] at h3
  exact le_antisymm (h3.trans_le (mul_le_mul_of_nonneg_left h2 (by positivity))) h1

theorem fk_d_square_root {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) {n : ℕ} (_hn : 2≤n) :
    fkD E n=((fkV E n)^2)^((n*(n-1):ℝ)⁻¹) := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (fk_v_nonneg hE hne _)]
  unfold fkD
  norm_num [div_eq_mul_inv]

theorem fk_d_similarity {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (a b : ℂ) {n : ℕ} (hn : 2≤n) :
    fkD (fkSimilarity a b E) n=‖b‖*fkD E n := by
  have hF : IsCompact (fkSimilarity a b E) := hE.image (continuous_const.add (continuous_const.mul continuous_id))
  have hnF := hne.image (fun z => a+b*z)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn2 : (n:ℝ)*(n-1)≠0 := (mul_pos hn0 (sub_pos.mpr hn1)).ne'
  rw [fk_d_square_root hF hnF hn,fk_v_similarity_sq hE hne,Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (sq_nonneg _),
    ←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),fk_d_square_root hE hne hn]
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤n),Nat.cast_one,mul_inv_cancel₀ hn2,Real.rpow_one]

theorem fk_diam_similarity {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (a b : ℂ) :
    fkDiameter (fkSimilarity a b E)=‖b‖*fkDiameter E := by
  have hF : IsCompact (fkSimilarity a b E) := hE.image (continuous_const.add (continuous_const.mul continuous_id))
  have hnF := hne.image (fun z => a+b*z)
  have h : Tendsto (fun n : ℕ => ‖b‖*fkD E (n+2)) atTop (𝓝 (‖b‖*fkDiameter E)) := tendsto_const_nhds.mul (fk_d_tendsto hE hne)
  exact tendsto_nhds_unique (fk_d_tendsto hF hnF) (h.congr (fun n => (fk_d_similarity hE hne a b (by omega : 2≤n+2)).symm))

def fkAffine (a b : ℂ) : ℂ[X] := Polynomial.C a+Polynomial.C b*X
def fkInvAffine (a b : ℂ) : ℂ[X] := Polynomial.C b⁻¹*(X-Polynomial.C a)
def fkScalePoly (a b : ℂ) (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  Polynomial.C (b^n)*(p.comp (fkInvAffine a b))

theorem fk_affine_eval (a b z : ℂ) : (fkAffine a b).eval z=a+b*z := by simp [fkAffine]
theorem fk_inv_affine_eval (a b z : ℂ) : (fkInvAffine a b).eval z=b⁻¹*(z-a) := by simp [fkInvAffine]

theorem fk_scale_poly_monic (a b : ℂ) (hb : b≠0) {n : ℕ} (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    (fkScalePoly a b n p).Monic ∧ (fkScalePoly a b n p).natDegree=n := by
  have hbi : b⁻¹≠0 := inv_ne_zero hb
  have hD : (fkInvAffine a b).natDegree=1 := by simp [fkInvAffine,hbi,natDegree_C_mul]
  have hL : (fkInvAffine a b).leadingCoeff=b⁻¹ := by
    rw [fkInvAffine,(monic_X_sub_C a).leadingCoeff_C_mul]
  have hcompD : (p.comp (fkInvAffine a b)).natDegree=n := by rw [natDegree_comp,hd,hD,mul_one]
  have hcompL : (p.comp (fkInvAffine a b)).leadingCoeff=(b⁻¹)^n := by
    rw [leadingCoeff_comp (by rw [hD]; norm_num),hp.leadingCoeff,hd,hL,one_mul]
  have hc : b^n≠0 := pow_ne_zero _ hb
  refine ⟨?_,by rw [fkScalePoly,natDegree_C_mul hc,hcompD]⟩
  rw [fkScalePoly,Monic,leadingCoeff_mul,leadingCoeff_C,hcompL,←mul_pow,mul_inv_cancel₀ hb,one_pow]

theorem fk_scale_poly_eval (a b : ℂ) (hb : b≠0) (n : ℕ) (p : ℂ[X]) (z : ℂ) :
    (fkScalePoly a b n p).eval (a+b*z)=b^n*p.eval z := by
  simp only [fkScalePoly,eval_mul,eval_C,eval_comp,fk_inv_affine_eval]
  rw [show a+b*z-a=b*z by ring,←mul_assoc,inv_mul_cancel₀ hb,one_mul]

theorem fk_norm_similarity {E : Set ℂ} [CompactSpace E] (a b : ℂ) [CompactSpace (fkSimilarity a b E)] (hb : b≠0) (n : ℕ) (p : ℂ[X]) :
    fkNorm (fkSimilarity a b E) (fkScalePoly a b n p)=‖b‖^n*fkNorm E p := by
  apply le_antisymm
  · apply fk_norm_upper _ (mul_nonneg (pow_nonneg (norm_nonneg _) _) (fk_norm_nonneg p))
    rintro x ⟨z,hz,rfl⟩
    rw [fk_scale_poly_eval _ _ hb,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (fk_norm_eval p ⟨z,hz⟩) (by positivity)
  · have hbp : 0<‖b‖^n := pow_pos (norm_pos_iff.mpr hb) _
    rw [mul_comm]
    apply (le_div_iff₀ hbp).mp
    -- use the real reverse inequality through a norm bound
    apply fk_norm_upper _ (div_nonneg (norm_nonneg _) hbp.le)
    intro z hz
    apply (le_div_iff₀ hbp).mpr
    have hh := fk_norm_eval (fkScalePoly a b n p) (⟨a+b*z,⟨z,hz,rfl⟩⟩ : fkSimilarity a b E)
    rw [fk_scale_poly_eval _ _ hb,norm_mul,norm_pow] at hh
    simpa [mul_comm] using hh


theorem fk_t_similarity {E : Set ℂ} [CompactSpace E] (hne : E.Nonempty) (a b : ℂ)
    [CompactSpace (fkSimilarity a b E)] (hb : b≠0) (n : ℕ) :
    fkT (fkSimilarity a b E) n=‖b‖^n*fkT E n := by
  obtain ⟨p,hp,hd,he⟩ := fk_t_min hne n
  have hFne : (fkSimilarity a b E).Nonempty := hne.image _
  obtain ⟨q,hq,hqd,hqe⟩ := fk_t_min hFne n
  have hm := fk_scale_poly_monic a b hb p hp hd
  apply le_antisymm
  · have h := fk_t_le_norm (E:=fkSimilarity a b E) (fkScalePoly a b n p) hm.1 hm.2
    rwa [fk_norm_similarity a b hb,he] at h
  · let P := fkScalePoly (-b⁻¹*a) b⁻¹ n q
    have hP := fk_scale_poly_monic (-b⁻¹*a) b⁻¹ (inv_ne_zero hb) q hq hqd
    have hpn : fkNorm E P≤(‖b‖^n)⁻¹*fkNorm (fkSimilarity a b E) q := by
      apply fk_norm_upper _ (mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) (fk_norm_nonneg q))
      intro x hx
      let y := a+b*x
      have hy : y∈fkSimilarity a b E := ⟨x,hx,rfl⟩
      have hxy : x= -b⁻¹*a+b⁻¹*y := by dsimp [y]; field_simp [hb]; ring
      have hEval : P.eval x=(b⁻¹)^n*q.eval y := by
        dsimp [P]
        nth_rw 1 [hxy]
        exact fk_scale_poly_eval _ _ (inv_ne_zero hb) n q y
      rw [hEval,norm_mul,norm_pow,norm_inv,inv_pow]
      exact mul_le_mul_of_nonneg_left (fk_norm_eval q ⟨y,hy⟩) (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
    have ht := (fk_t_le_norm (E:=E) P hP.1 hP.2).trans hpn
    have h := mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg b) n)
    rwa [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (norm_pos_iff.mpr hb).ne'),one_mul,hqe] at h

-- The norm of the determinant is bounded by the product of actual complex Euclidean row norms.
abbrev fkEuclid (n : ℕ) := EuclideanSpace ℂ (Fin n)

def fkBasisMat {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (fkEuclid n)) (x : Fin n→fkEuclid n) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => ⟪b j,x i⟫_ℂ

theorem fk_basis_mat_det {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (fkEuclid n)) (x : Fin n→fkEuclid n) :
    (fkBasisMat b x).det=b.toBasis.det x := by
  rw [b.toBasis.det_apply,←Matrix.det_transpose]
  congr 1
  ext i j
  exact (b.repr_apply_apply _ _).symm

theorem fk_ortho_det_norm {n : ℕ} (b c : OrthonormalBasis (Fin n) ℂ (fkEuclid n)) (x : Fin n→fkEuclid n) :
    ‖(fkBasisMat b x).det‖=‖(fkBasisMat c x).det‖ := by
  rw [fk_basis_mat_det,fk_basis_mat_det]
  have he := congrArg (fun (F : (fkEuclid n) [⋀^Fin n]→ₗ[ℂ] ℂ) => F x)
    (b.toBasis.det.eq_smul_basis_det c.toBasis)
  change b.toBasis.det x=b.toBasis.det c • c.toBasis.det x at he
  rw [he,smul_eq_mul,norm_mul,b.det_to_matrix_orthonormalBasis c,one_mul]

theorem fk_hadamard_rows {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (fkEuclid n)) (x : Fin n→fkEuclid n) :
    ‖(fkBasisMat b x).det‖≤∏ i,‖x i‖ := by
  let h : Module.finrank ℂ (fkEuclid n)=Fintype.card (Fin n) := by simp [fkEuclid]
  let c := gramSchmidtOrthonormalBasis h x
  rw [fk_ortho_det_norm b c,fk_basis_mat_det]
  change ‖(gramSchmidtOrthonormalBasis h x).toBasis.det x‖≤_
  rw [gramSchmidtOrthonormalBasis_det,norm_prod]
  apply Finset.prod_le_prod
  · intro i _; exact norm_nonneg _
  · intro i _
    have hh := norm_inner_le_norm (𝕜:=ℂ) (c i) (x i)
    rwa [c.orthonormal.norm_eq_one i,one_mul] at hh

theorem fk_basisFun_mat {n : ℕ} (x : Fin n→fkEuclid n) :
    fkBasisMat (EuclideanSpace.basisFun (Fin n) ℂ) x = fun i j => (x i).ofLp j := by
  ext i j
  unfold fkBasisMat
  rw [← OrthonormalBasis.repr_apply_apply]
  rfl

theorem fk_hadamard_square {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖^2≤∏ i : Fin n,∑ j : Fin n,‖A i j‖^2 := by
  let x (i : Fin n) : fkEuclid n := WithLp.toLp 2 (fun j => A i j)
  have he : fkBasisMat (EuclideanSpace.basisFun (Fin n) ℂ) x=A := by rw [fk_basisFun_mat]
  have hh := fk_hadamard_rows (EuclideanSpace.basisFun (Fin n) ℂ) x
  rw [he] at hh
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun i _ => norm_nonneg (x i)))).mpr hh
  rw [←Finset.prod_pow] at hsq
  simpa only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp,x] using hsq

theorem fk_unit_disk_v_bound {n : ℕ} (z : Fin n→ℂ) (hz : ∀ i,‖z i‖≤1) :
    fkVand z^2≤(n:ℝ)^n := by
  have h := fk_hadamard_square (Matrix.vandermonde z)
  change fkVand z^2≤_ at *
  apply h.trans
  have hrow (i : Fin n) : ∑ j : Fin n, ‖(Matrix.vandermonde z) i j‖^2≤n := by
    calc
      _≤∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum (fun j _ => by
        rw [Matrix.vandermonde_apply,norm_pow]
        exact pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hz i)))
      _=_ := by simp
  exact (Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)) (fun i _ => hrow i)).trans_eq (by simp)

def fkCircle (R : ℝ) : Set ℂ := Metric.sphere 0 R
def fkDisk (R : ℝ) : Set ℂ := Metric.closedBall 0 R

theorem fk_circle_compact (R : ℝ) : IsCompact (fkCircle R) := isCompact_sphere 0 R
theorem fk_disk_compact (R : ℝ) : IsCompact (fkDisk R) := isCompact_closedBall 0 R

instance fkCircleCompactSpace (R : ℝ) : CompactSpace (fkCircle R) := isCompact_iff_compactSpace.mp (fk_circle_compact R)
instance fkDiskCompactSpace (R : ℝ) : CompactSpace (fkDisk R) := isCompact_iff_compactSpace.mp (fk_disk_compact R)

theorem fk_circle_mem {R : ℝ} {z : ℂ} : z ∈ fkCircle R ↔ ‖z‖=R := by simp [fkCircle]
theorem fk_disk_mem {R : ℝ} {z : ℂ} : z ∈ fkDisk R ↔ ‖z‖≤R := by simp [fkDisk,Metric.mem_closedBall,dist_zero_right]

theorem fk_circle_nonempty {R : ℝ} (hR : 0≤R) : (fkCircle R).Nonempty :=
  ⟨(R:ℂ),fk_circle_mem.mpr (by simp [Complex.norm_real,abs_of_nonneg hR])⟩

theorem fk_disk_nonempty {R : ℝ} (hR : 0≤R) : (fkDisk R).Nonempty :=
  ⟨0,fk_disk_mem.mpr (by simpa using hR)⟩

theorem fk_circle_subset_disk (R : ℝ) : fkCircle R ⊆ fkDisk R :=
  fun _ h => fk_disk_mem.mpr (fk_circle_mem.mp h).le

def fkRootUnity (n : ℕ) (i : Fin n) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I/n)^i.val

theorem fk_rootunity_inj {n : ℕ} (hn : n≠0) : Function.Injective (fkRootUnity n) := by
  intro i j hij
  exact Fin.ext ((Complex.isPrimitiveRoot_exp n hn).pow_inj i.isLt j.isLt hij)

theorem fk_rootunity_pow {n : ℕ} (hn : n≠0) (i : Fin n) : fkRootUnity n i ^ n=1 := by
  calc
    _=(Complex.exp (2*Real.pi*Complex.I/n)^n)^i.val := by rw [fkRootUnity,←pow_mul,←pow_mul,Nat.mul_comm i.val n]
    _=1 := by rw [(Complex.isPrimitiveRoot_exp n hn).pow_eq_one,one_pow]

theorem fk_rootunity_norm (n : ℕ) (i : Fin n) : ‖fkRootUnity n i‖=1 := by
  have hn : n≠0 := Nat.ne_of_gt (Fin.pos i)
  have h := congrArg norm (fk_rootunity_pow hn i)
  rw [norm_pow,norm_one] at h
  exact ((pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp (by simpa using h))

theorem fk_rootunity_polynomial {n : ℕ} (hn : n≠0) :
    ∏ i : Fin n, (X-C (fkRootUnity n i)) = (X:ℂ[X])^n-1 := by
  let p : ℂ[X] := ∏ i : Fin n, (X-C (fkRootUnity n i))
  have hp : p.Monic := monic_prod_X_sub_C _ _
  have hd : p.natDegree=n := by simp [p]
  let q : ℂ[X] := X^n-1
  have hq : q.Monic := by simpa [q,C_1] using (monic_X_pow_sub_C (1:ℂ) hn)
  have hqd : q.natDegree=n := by
    simpa [q,C_1] using (natDegree_X_pow_sub_C (R:=ℂ) (n:=n) (r:=1))
  have hpdeg : p.degree=(n:WithBot ℕ) := by rw [degree_eq_natDegree hp.ne_zero,hd]
  have hqdeg : q.degree=(n:WithBot ℕ) := by rw [degree_eq_natDegree hq.ne_zero,hqd]
  change p=q
  apply Polynomial.eq_of_degree_le_of_eval_index_eq (Finset.univ) (v:=fkRootUnity n)
    (fk_rootunity_inj hn).injOn
  · simp [hpdeg]
  · rw [hpdeg,hqdeg]
  · rw [hp, hq]
  · intro i _
    have he : p.eval (fkRootUnity n i)=0 := by
      dsimp [p]
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [he]
    simp [q,fk_rootunity_pow hn i]

theorem fk_rootunity_factor {n : ℕ} (hn : n≠0) (i : Fin n) :
    (fkNodeFactor (fkRootUnity n) i).eval (fkRootUnity n i) =
      (n:ℂ)*(fkRootUnity n i)^(n-1) := by
  have hp := fk_rootunity_polynomial hn
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hp
  change (X-C (fkRootUnity n i))*fkNodeFactor (fkRootUnity n) i=X^n-1 at hp
  have hd := congrArg (fun (p:ℂ[X]) => p.derivative.eval (fkRootUnity n i)) hp
  simpa [derivative_mul,derivative_X_pow,mul_comm] using hd

theorem fk_rootunity_factor_norm {n : ℕ} (hn : n≠0) (i : Fin n) :
    ‖(fkNodeFactor (fkRootUnity n) i).eval (fkRootUnity n i)‖=n := by
  rw [fk_rootunity_factor hn i,norm_mul,norm_pow,fk_rootunity_norm,one_pow,mul_one]
  simp

theorem fk_rootunity_vand_sq {n : ℕ} (hn : n≠0) : fkVand (fkRootUnity n)^2=(n:ℝ)^n := by
  rw [←fk_full_square,←fk_node_factor_fullprod]
  simp [fk_rootunity_factor_norm hn]

theorem fk_unit_v_sq {E : Set ℂ} (hE : IsCompact E)
    (hC : fkCircle 1 ⊆ E) (hD : E ⊆ fkDisk 1) {n : ℕ} (hn : n≠0) :
    (fkV E n)^2=(n:ℝ)^n := by
  obtain ⟨z,hz,hmax⟩ := fk_v_max hE ((fk_circle_nonempty (by norm_num)).mono hC) n
  let u : Fin n→E := fun i => ⟨fkRootUnity n i,hC (fk_circle_mem.mpr (fk_rootunity_norm n i))⟩
  apply le_antisymm
  · rw [←hz]
    exact fk_unit_disk_v_bound _ (fun i => fk_disk_mem.mp (hD (z i).property))
  · rw [←fk_rootunity_vand_sq hn]
    exact pow_le_pow_left₀ (fk_vand_nonneg _) (hmax u) 2

theorem fk_unit_d {E : Set ℂ} (hE : IsCompact E)
    (hC : fkCircle 1 ⊆ E) (hD : E ⊆ fkDisk 1) {n : ℕ} (hn : 2≤n) :
    fkD E n=(n:ℝ)^(1/((n:ℝ)-1)) := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hn1 : (n:ℝ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (show n≠1 by omega))
  rw [fk_d_square_root hE ((fk_circle_nonempty (by norm_num)).mono hC) hn,
    fk_unit_v_sq hE hC hD (by omega),←Real.rpow_natCast,
    ←Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp

theorem fk_unit_t {E : Set ℂ} [CompactSpace E]
    (hC : fkCircle 1 ⊆ E) (hD : E ⊆ fkDisk 1) (n : ℕ) :
    fkT E n=1 := by
  apply le_antisymm
  · refine (fk_t_le_norm (X^n) (monic_X_pow _) (natDegree_X_pow _)).trans ?_
    apply fk_norm_upper _ zero_le_one
    intro z hz
    simpa only [eval_pow,eval_X,norm_pow] using pow_le_one₀ (norm_nonneg z) (fk_disk_mem.mp (hD hz))
  · apply le_csInf (fk_t_nonempty n)
    rintro _ ⟨p,hp,hd,rfl⟩
    let u := fkRootUnity (n+1)
    have hdeg : p.degree<(Finset.univ : Finset (Fin (n+1))).card := by
      rw [degree_eq_natDegree hp.ne_zero,hd,Finset.card_univ,Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_self n
    have hc := Lagrange.coeff_eq_sum (s:=Finset.univ) (v:=u) (fk_rootunity_inj (by omega : n+1≠0)).injOn hdeg
    have hc' : (1:ℂ)=∑ i : Fin (n+1),p.eval (u i)/(fkNodeFactor u i).eval (u i) := by
      simpa only [Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel,←hd,hp.coeff_natDegree,
        fkNodeFactor,eval_prod,eval_sub,eval_X,eval_C] using hc
    have h := congrArg norm hc'
    rw [norm_one] at h
    rw [h]
    calc
      _≤∑ i : Fin (n+1),‖p.eval (u i)/(fkNodeFactor u i).eval (u i)‖ := norm_sum_le _ _
      _≤∑ _ : Fin (n+1),fkNorm E p/((n:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_div,fk_rootunity_factor_norm (by omega),Nat.cast_succ]
        exact div_le_div_of_nonneg_right (fk_norm_eval p ⟨u i,hC (fk_circle_mem.mpr (fk_rootunity_norm _ _))⟩) (by positivity)
      _=fkNorm E p := by
        simp [Finset.sum_const,nsmul_eq_mul]
        field_simp

theorem fk_unit_cheb {E : Set ℂ} [CompactSpace E]
    (hC : fkCircle 1 ⊆ E) (hD : E ⊆ fkDisk 1) : fkCheb E=1 := by
  simp [fkCheb,fkRoot,fk_unit_t hC hD,Set.range_const]

theorem fk_circle_scale {R : ℝ} (hR : 0<R) : fkCircle R=fkSimilarity 0 (R:ℂ) (fkCircle 1) := by
  have hR' : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  ext z
  constructor
  · intro hz
    refine ⟨z/(R:ℂ),fk_circle_mem.mpr ?_,?_⟩
    · rw [norm_div,fk_circle_mem.mp hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,div_self hR.ne']
    · field_simp
      exact zero_add z
  · rintro ⟨y,hy,rfl⟩
    apply fk_circle_mem.mpr
    simp [fk_circle_mem.mp hy,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]

theorem fk_disk_scale {R : ℝ} (hR : 0<R) : fkDisk R=fkSimilarity 0 (R:ℂ) (fkDisk 1) := by
  have hR' : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  ext z
  constructor
  · intro hz
    refine ⟨z/(R:ℂ),fk_disk_mem.mpr ?_,?_⟩
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
      exact (div_le_one hR).mpr (fk_disk_mem.mp hz)
    · field_simp
      exact zero_add z
  · rintro ⟨y,hy,rfl⟩
    apply fk_disk_mem.mpr
    change ‖0+(R:ℂ)*y‖≤R
    rw [zero_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    simpa using mul_le_mul_of_nonneg_left (fk_disk_mem.mp hy) hR.le

theorem fk_t_set_congr {E F : Set ℂ} [CompactSpace E] [CompactSpace F] (h : E=F) (n : ℕ) : fkT E n=fkT F n := by
  subst F
  rfl

theorem fk_circle_t {R : ℝ} (hR : 0<R) (n : ℕ) : fkT (fkCircle R) n=R^n := by
  letI : CompactSpace (fkSimilarity 0 (R:ℂ) (fkCircle 1)) := isCompact_iff_compactSpace.mp
    ((fk_circle_scale hR) ▸ fk_circle_compact R)
  have h := fk_t_similarity (fk_circle_nonempty (by norm_num : (0:ℝ)≤1)) 0 (R:ℂ) (by exact_mod_cast hR.ne') n
  rw [←fk_t_set_congr (fk_circle_scale hR) n,fk_unit_t Subset.rfl (fk_circle_subset_disk 1),mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hR] at h
  exact h

theorem fk_disk_t {R : ℝ} (hR : 0<R) (n : ℕ) : fkT (fkDisk R) n=R^n := by
  letI : CompactSpace (fkSimilarity 0 (R:ℂ) (fkDisk 1)) := isCompact_iff_compactSpace.mp
    ((fk_disk_scale hR) ▸ fk_disk_compact R)
  have h := fk_t_similarity (fk_disk_nonempty (by norm_num : (0:ℝ)≤1)) 0 (R:ℂ) (by exact_mod_cast hR.ne') n
  rw [←fk_t_set_congr (fk_disk_scale hR) n,fk_unit_t (fk_circle_subset_disk 1) Subset.rfl,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hR] at h
  exact h

/-- Math Workspace anchor: h-a097594295886daa
单位及任意正半径圆周/圆盘真实有限点 Vandermonde 极值平方为 n^n（单位半径），d_n=R n^(1/(n−1))；极限为 R，含正半径，零半径极限单点。 -/
theorem fk_circle_d {R : ℝ} (hR : 0<R) {n : ℕ} (hn : 2≤n) :
    fkD (fkCircle R) n=R*(n:ℝ)^(1/((n:ℝ)-1)) := by
  rw [fk_circle_scale hR,fk_d_similarity (fk_circle_compact 1) (fk_circle_nonempty (by norm_num)) _ _ hn,
    fk_unit_d (fk_circle_compact 1) Subset.rfl (fk_circle_subset_disk 1) hn,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hR]

theorem fk_disk_d {R : ℝ} (hR : 0<R) {n : ℕ} (hn : 2≤n) :
    fkD (fkDisk R) n=R*(n:ℝ)^(1/((n:ℝ)-1)) := by
  rw [fk_disk_scale hR,fk_d_similarity (fk_disk_compact 1) (fk_disk_nonempty (by norm_num)) _ _ hn,
    fk_unit_d (fk_disk_compact 1) (fk_circle_subset_disk 1) Subset.rfl hn,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hR]

theorem fk_circle_diameter {R : ℝ} (hR : 0<R) : fkDiameter (fkCircle R)=R := by
  rw [fk_circle_scale hR,fk_diam_similarity (fk_circle_compact 1) (fk_circle_nonempty (by norm_num)),
      (fk_diam_eq_cheb (fk_circle_compact 1) (fk_circle_nonempty (by norm_num))).1,
      fk_unit_cheb Subset.rfl (fk_circle_subset_disk 1),mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]

theorem fk_disk_diameter {R : ℝ} (hR : 0<R) : fkDiameter (fkDisk R)=R := by
  rw [fk_disk_scale hR,fk_diam_similarity (fk_disk_compact 1) (fk_disk_nonempty (by norm_num)),
      (fk_diam_eq_cheb (fk_disk_compact 1) (fk_disk_nonempty (by norm_num))).1,
      fk_unit_cheb (fk_circle_subset_disk 1) Subset.rfl,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]

theorem fk_zero_radius : fkCircle 0={0} ∧ fkDisk 0={0} := by
  constructor
  · ext z; simp [fk_circle_mem]
  · ext z; simp [fk_disk_mem]

theorem fk_zero_radius_values {n : ℕ} (hn : 0<n) :
    fkT (fkCircle 0) n=0 ∧ fkT (fkDisk 0) n=0 ∧
      fkDiameter (fkCircle 0)=0 ∧ fkDiameter (fkDisk 0)=0 := by
  have hc : (fkCircle 0).Finite := fk_zero_radius.1 ▸ Set.finite_singleton 0
  have hd : (fkDisk 0).Finite := fk_zero_radius.2 ▸ Set.finite_singleton 0
  have hc1 : hc.toFinset.card=1 := by
    have he : hc.toFinset={0} := by ext z; rw [hc.mem_toFinset,fk_zero_radius.1]; simp
    simp [he]
  have hd1 : hd.toFinset.card=1 := by
    have he : hd.toFinset={0} := by ext z; rw [hd.mem_toFinset,fk_zero_radius.2]; simp
    simp [he]
  exact ⟨fk_t_finite_zero hc n (by omega),fk_t_finite_zero hd n (by omega),
    (fk_finite_limits (fk_circle_compact 0) (fk_circle_nonempty le_rfl) hc).1,
    (fk_finite_limits (fk_disk_compact 0) (fk_disk_nonempty le_rfl) hd).1⟩

def fkInterval (a b : ℝ) : Set ℂ := (fun x : ℝ => (x:ℂ)) '' Set.Icc a b

theorem fk_interval_compact (a b : ℝ) : IsCompact (fkInterval a b) := isCompact_Icc.image Complex.continuous_ofReal

instance fkIntervalCompactSpace (a b : ℝ) : CompactSpace (fkInterval a b) := isCompact_iff_compactSpace.mp (fk_interval_compact a b)

theorem fk_interval_nonempty {a b : ℝ} (hab : a≤b) : (fkInterval a b).Nonempty :=
  ⟨(a:ℂ),⟨a,⟨le_rfl,hab⟩,rfl⟩⟩

theorem fk_interval_infinite {a b : ℝ} (hab : a<b) : (fkInterval a b).Infinite :=
  (Set.Icc_infinite hab).image Complex.ofReal_injective.injOn

def fkRealPart (p : ℂ[X]) : ℝ[X] :=
  ∑ i∈Finset.range (p.natDegree+1), Polynomial.C (p.coeff i).re*X^i

theorem fk_realpart_monic (p : ℂ[X]) (hp : p.Monic) :
    (fkRealPart p).Monic ∧ (fkRealPart p).natDegree=p.natDegree := by
  have hd : (fkRealPart p).natDegree≤p.natDegree := by
    unfold fkRealPart
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hc : (fkRealPart p).coeff p.natDegree=1 := by
    rw [fkRealPart,finset_sum_coeff,Finset.sum_eq_single p.natDegree]
    · simp [coeff_X_pow,hp.coeff_natDegree]
    · intro i _ hi
      simp [coeff_C_mul,coeff_X_pow,Ne.symm hi]
    · simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd hc,natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; norm_num)⟩

theorem fk_realpart_eval (p : ℂ[X]) (x : ℝ) :
    (fkRealPart p).eval x=(p.eval (x:ℂ)).re := by
  rw [fkRealPart,eval_finset_sum,eval_eq_sum_range]
  simp [eval_mul,Complex.mul_re,←Complex.ofReal_pow]

theorem fk_map_eval (p : ℝ[X]) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x:ℂ) = (↑(p.eval x):ℂ) := by
  rw [eval_map]
  exact eval₂_hom (p:=p) Complex.ofRealHom x

theorem fk_re_cheb_norm_le (p : ℂ[X]) :
    cheb_norm (fkRealPart p)≤fkNorm (fkInterval (-1) 1) p := by
  apply (ContinuousMap.norm_le _ (fk_norm_nonneg p)).mpr
  intro x
  change ‖(fkRealPart p).eval x.val‖≤_
  rw [Real.norm_eq_abs,fk_realpart_eval]
  exact (Complex.abs_re_le_norm _).trans (fk_norm_eval p (⟨(x.val:ℂ),⟨x.val,x.property,rfl⟩⟩ : fkInterval (-1) 1))

theorem fk_map_cheb_norm (p : ℝ[X]) :
    fkNorm (fkInterval (-1) 1) (p.map Complex.ofRealHom)=cheb_norm p := by
  apply le_antisymm
  · apply fk_norm_upper _ (norm_nonneg _)
    rintro z ⟨x,hx,rfl⟩
    rw [fk_map_eval,Complex.norm_real]
    exact ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc (-1:ℝ) 1)) ⟨x,hx⟩
  · apply (ContinuousMap.norm_le _ (fk_norm_nonneg _)).mpr
    intro x
    have h := fk_norm_eval (p.map Complex.ofRealHom) (⟨(x.val:ℂ),⟨x.val,x.property,rfl⟩⟩ : fkInterval (-1) 1)
    rwa [fk_map_eval,Complex.norm_real] at h

theorem fk_interval_unit_t {n : ℕ} (hn : 0<n) :
    fkT (fkInterval (-1) 1) n=cheb_scale n := by
  obtain ⟨hp,hd,_,hNorm,_,hmin⟩ := cheb_monic_minimum hn
  apply le_antisymm
  · refine (fk_t_le_norm (E:=fkInterval (-1) 1) ((monic_cheb n).map Complex.ofRealHom) (hp.map _) ?_).trans_eq ?_
    · rwa [natDegree_map]
    · rw [fk_map_cheb_norm,hNorm]
  · apply le_csInf (fk_t_nonempty n)
    rintro _ ⟨q,hq,hqd,rfl⟩
    obtain ⟨hr,hrd⟩ := fk_realpart_monic q hq
    exact (hmin _ hr (hrd.trans hqd)).trans (fk_re_cheb_norm_le q)

/-- Math Workspace anchor: h-b5a67fd05a2ebac7
真实实区间作为复平面子集，首一复多项式最优范数 t_n([-1,1])=2^(1−n)，d=t=1/2；任意非退化 [a,b] 的 d=t=(b−a)/4。 -/
theorem fk_interval_unit_t_zpow {n : ℕ} (hn : 0<n) :
    fkT (fkInterval (-1) 1) n=(2:ℝ)^(1-(n:ℤ)) := by
  rw [fk_interval_unit_t hn,(cheb_monic_minimum hn).2.2.1]

theorem fk_interval_unit_diameter : fkDiameter (fkInterval (-1) 1)=1/2 := by
  rw [(fk_diam_eq_cheb (fk_interval_compact _ _) (fk_interval_nonempty (by norm_num))).1]
  have hlim := fk_t_tendsto_infinite (fk_interval_infinite (by norm_num : (-1:ℝ)<1))
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => (2:ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa using (Real.continuousAt_const_rpow (a:=2) (b:=0) (by norm_num)).tendsto.comp hcast
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^((n:ℝ)⁻¹)/2) atTop (𝓝 (1/2)) := hc.div_const 2
  apply tendsto_nhds_unique hlim
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [fkRoot,fk_interval_unit_t_zpow hn,←Real.rpow_intCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  have he : (((1-(n:ℤ):ℤ):ℝ)*(n:ℝ)⁻¹)= (n:ℝ)⁻¹-1 := by
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  rw [he,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]

theorem fk_interval_scale {a b : ℝ} (hab : a<b) :
    fkInterval a b=fkSimilarity (((a+b)/2:ℝ):ℂ) (((b-a)/2:ℝ):ℂ) (fkInterval (-1) 1) := by
  have hpos : 0<(b-a)/2 := by linarith
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    let y := (x-(a+b)/2)/((b-a)/2)
    refine ⟨(y:ℂ),⟨y,⟨?_,?_⟩,rfl⟩,?_⟩
    · apply (le_div_iff₀ hpos).mpr
      linarith [hx.1]
    · apply (div_le_iff₀ hpos).mpr
      linarith [hx.2]
    · push_cast
      dsimp [y]
      push_cast
      have hb' : (b:ℂ)-(a:ℂ)≠0 := sub_ne_zero.mpr (fun h => hab.ne (Complex.ofReal_injective h.symm))
      field_simp
      ring
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨(a+b)/2+(b-a)/2*y,⟨?_,?_⟩,by push_cast; ring⟩
    · have h := mul_le_mul_of_nonneg_left hy.1 hpos.le
      linarith
    · have h := mul_le_mul_of_nonneg_left hy.2 hpos.le
      linarith

theorem fk_interval_diameter {a b : ℝ} (hab : a<b) : fkDiameter (fkInterval a b)=(b-a)/4 := by
  rw [fk_interval_scale hab,fk_diam_similarity (fk_interval_compact _ _) (fk_interval_nonempty (by norm_num)),
      fk_interval_unit_diameter,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<(b-a)/2)]
  ring

theorem fk_interval_t {a b : ℝ} (hab : a<b) {n : ℕ} (hn : 0<n) :
    fkT (fkInterval a b) n=((b-a)/2)^n*cheb_scale n := by
  let c : ℂ := (((a+b)/2:ℝ):ℂ)
  let d : ℂ := (((b-a)/2:ℝ):ℂ)
  letI : CompactSpace (fkSimilarity c d (fkInterval (-1) 1)) := isCompact_iff_compactSpace.mp
    ((fk_interval_scale hab) ▸ fk_interval_compact a b)
  have hd : d≠0 := by
    dsimp [d]
    exact_mod_cast (show (b-a)/2≠0 by linarith)
  have h := fk_t_similarity (fk_interval_nonempty (by norm_num : (-1:ℝ)≤1)) c d hd n
  change fkT (fkSimilarity (((a+b)/2:ℝ):ℂ) (((b-a)/2:ℝ):ℂ) _) n= _ at h
  rw [←fk_t_set_congr (fk_interval_scale hab) n,fk_interval_unit_t hn] at h
  have hdN : ‖d‖=(b-a)/2 := by
    change ‖(((b-a)/2:ℝ):ℂ)‖=_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<(b-a)/2)]
  rwa [hdN] at h

theorem fk_interval_cheb {a b : ℝ} (hab : a<b) : fkCheb (fkInterval a b)=(b-a)/4 := by
  rw [←(fk_diam_eq_cheb (fk_interval_compact _ _) (fk_interval_nonempty hab.le)).1,fk_interval_diameter hab]

theorem fk_vand_two (z : Fin 2→ℂ) : fkVand z=‖z 1-z 0‖ := by
  rw [fkVand,Matrix.det_fin_two]
  simp [Matrix.vandermonde]

theorem fk_vand_three (z : Fin 3→ℂ) :
    fkVand z=‖z 1-z 0‖*‖z 2-z 0‖*‖z 2-z 1‖ := by
  rw [fkVand,Matrix.det_fin_three]
  have he : (Matrix.vandermonde z) 0 0 * (Matrix.vandermonde z) 1 1 * (Matrix.vandermonde z) 2 2 -
    (Matrix.vandermonde z) 0 0 * (Matrix.vandermonde z) 1 2 * (Matrix.vandermonde z) 2 1 -
    (Matrix.vandermonde z) 0 1 * (Matrix.vandermonde z) 1 0 * (Matrix.vandermonde z) 2 2 +
    (Matrix.vandermonde z) 0 1 * (Matrix.vandermonde z) 1 2 * (Matrix.vandermonde z) 2 0 +
    (Matrix.vandermonde z) 0 2 * (Matrix.vandermonde z) 1 0 * (Matrix.vandermonde z) 2 1 -
    (Matrix.vandermonde z) 0 2 * (Matrix.vandermonde z) 1 1 * (Matrix.vandermonde z) 2 0 =
      (z 1-z 0)*(z 2-z 0)*(z 2-z 1) := by
    norm_num [Matrix.vandermonde]
    ring
  rw [he,norm_mul,norm_mul]

theorem fk_interval_diff_bound {x y : ℝ} (hx : x∈Set.Icc (-1:ℝ) 1) (hy : y∈Set.Icc (-1:ℝ) 1) :
    |y-x|≤2 := abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩

theorem fk_ordered_triple_bound {x y z : ℝ} (hx : -1≤x) (hz : z≤1) (hxy : x≤y) (hyz : y≤z) :
    (y-x)*(z-x)*(z-y)≤2 := by
  have h0 : 0≤z-x := by linarith
  have h1 : z-x≤2 := by linarith
  have h2 : (y-x)*(z-y)≤(z-x)^2/4 := by nlinarith [sq_nonneg (y-x-(z-y))]
  have h3 := mul_le_mul_of_nonneg_right h2 h0
  have h4 := pow_le_pow_left₀ h0 h1 3
  nlinarith

theorem fk_triple_bound {x y z : ℝ} (hx : x∈Set.Icc (-1:ℝ) 1) (hy : y∈Set.Icc (-1:ℝ) 1)
    (hz : z∈Set.Icc (-1:ℝ) 1) : |y-x| * |z-x| * |z-y|≤2 := by
  rcases le_total x y with hxy|hyx <;> rcases le_total y z with hyz|hzy <;>
    rcases le_total x z with hxz|hzx
  all_goals
    have hab (a b : ℝ) (h : a≤b) : |b-a|=b-a := abs_of_nonneg (sub_nonneg.mpr h)
    have hba (a b : ℝ) (h : a≤b) : |a-b|=b-a := by rw [abs_sub_comm,hab a b h]
  · rw [hab x y hxy,hab x z hxz,hab y z hyz]
    exact fk_ordered_triple_bound hx.1 hz.2 hxy hyz
  · have h := fk_ordered_triple_bound hx.1 hz.2 hxy hyz
    rw [hab x y hxy,hab x z (hxy.trans hyz),hab y z hyz]
    exact h
  · rw [hab x y hxy,hab x z hxz,hba z y hzy]
    have h := fk_ordered_triple_bound hx.1 hy.2 hxz hzy
    convert h using 1
    ring
  · rw [hab x y hxy,hba z x hzx,hba z y hzy]
    have h := fk_ordered_triple_bound hz.1 hy.2 hzx hxy
    convert h using 1
    ring
  · rw [hba y x hyx,hab x z hxz,hab y z hyz]
    have h := fk_ordered_triple_bound hy.1 hz.2 hyx hxz
    convert h using 1
    ring
  · rw [hba y x hyx,hba z x hzx,hab y z hyz]
    have h := fk_ordered_triple_bound hy.1 hx.2 hyz hzx
    convert h using 1
    ring
  · have h := fk_ordered_triple_bound hz.1 hx.2 hzy hyx
    rw [hba y x hyx,hba z x (hzy.trans hyx),hba z y hzy]
    convert h using 1
    ring
  · rw [hba y x hyx,hba z x hzx,hba z y hzy]
    have h := fk_ordered_triple_bound hz.1 hx.2 hzy hyx
    convert h using 1
    ring

theorem fk_interval_coord {a b : ℝ} (z : fkInterval a b) : (z.val.re∈Set.Icc a b) ∧ (z.val.re:ℂ)=z.val := by
  obtain ⟨x,hx,he⟩ := z.property
  rw [←he]
  simpa using hx

theorem fk_interval_v2 : fkV (fkInterval (-1) 1) 2=2 := by
  obtain ⟨z,hz,hm⟩ := fk_v_max (fk_interval_compact _ _) (fk_interval_nonempty (by norm_num : (-1:ℝ)≤1)) 2
  apply le_antisymm
  · rw [←hz,fk_vand_two]
    rw [←(fk_interval_coord (z 1)).2,←(fk_interval_coord (z 0)).2,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact fk_interval_diff_bound (fk_interval_coord (z 0)).1 (fk_interval_coord (z 1)).1
  · let w : Fin 2→fkInterval (-1) 1 := ![⟨-1,⟨-1,by norm_num,by norm_num⟩⟩,⟨1,⟨1,by norm_num,by norm_num⟩⟩]
    have h := hm w
    rw [fk_vand_two] at h
    norm_num [w] at h
    exact h

theorem fk_interval_v3 : fkV (fkInterval (-1) 1) 3=2 := by
  obtain ⟨z,hz,hm⟩ := fk_v_max (fk_interval_compact _ _) (fk_interval_nonempty (by norm_num : (-1:ℝ)≤1)) 3
  apply le_antisymm
  · rw [←hz,fk_vand_three]
    have he (i j : Fin 3) : ‖(z j).val-(z i).val‖=|(z j).val.re-(z i).val.re| := by
      nth_rw 1 [←(fk_interval_coord (z j)).2,←(fk_interval_coord (z i)).2]
      rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simp only [he]
    exact fk_triple_bound (fk_interval_coord (z 0)).1 (fk_interval_coord (z 1)).1 (fk_interval_coord (z 2)).1
  · let w : Fin 3→fkInterval (-1) 1 :=
      ![⟨-1,⟨-1,by norm_num,by norm_num⟩⟩,⟨0,⟨0,by norm_num,by norm_num⟩⟩,⟨1,⟨1,by norm_num,by norm_num⟩⟩]
    have h := hm w
    rw [fk_vand_three] at h
    change ‖(0:ℂ)-(-1)‖*‖(1:ℂ)-(-1)‖*‖(1:ℂ)-0‖≤_ at h
    norm_num at h
    exact h

/-- Math Workspace anchor: h-062a0c36748d6ed8
真实 [-1,1] 的 d₂=2、d₃=2^(1/3)，两者严格大于 d=1/2。 -/
theorem fk_ex_interval_d23 :
    fkD (fkInterval (-1) 1) 2=2 ∧
      fkD (fkInterval (-1) 1) 3=(2:ℝ)^(1/3:ℝ) ∧ fkDiameter (fkInterval (-1) 1)=1/2 := by
  rw [fkD,fk_interval_v2]
  constructor
  · norm_num
  · rw [fkD,fk_interval_v3]
    exact ⟨by norm_num,fk_interval_unit_diameter⟩

theorem fk_ex_disk_three (n : ℕ) :
    fkT (fkDisk 3) n=3^n ∧ fkD (fkDisk 3) 4=3*(4:ℝ)^(1/3:ℝ) ∧ fkDiameter (fkDisk 3)=3 ∧
      fkT (fkDisk 3) 4≠fkD (fkDisk 3) 4 := by
  refine ⟨fk_disk_t (by norm_num) _,by rw [fk_disk_d (by norm_num) (by omega)]; norm_num,
    fk_disk_diameter (by norm_num),?_⟩
  rw [fk_disk_t (by norm_num),fk_disk_d (by norm_num) (by omega)]
  have h : (4:ℝ)^(1/((4:ℝ)-1))≤4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(4:ℝ)) (show 1/((4:ℝ)-1)≤1 by norm_num)
    simpa using hh
  intro he
  norm_num at he
  nlinarith

def fkThree : Set ℂ := {0,1,2}

theorem fk_three_finite : fkThree.Finite := by
  unfold fkThree
  exact Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))

instance fkThreeCompactSpace : CompactSpace fkThree := isCompact_iff_compactSpace.mp fk_three_finite.isCompact

theorem fk_three_card : fk_three_finite.toFinset.card=3 := by
  classical
  have h : fk_three_finite.toFinset=({0,1,2}:Finset ℂ) := by
    ext z
    simp [fkThree]
  rw [h]
  norm_num

theorem fk_three_nonempty : fkThree.Nonempty := ⟨0,by simp [fkThree]⟩

theorem fk_three_subset_interval : fkThree ⊆ fkInterval 0 2 := by
  intro z hz
  have h : z=0 ∨ z=1 ∨ z=2 := by simpa [fkThree] using hz
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by norm_num,by norm_num⟩
  · exact ⟨1,by norm_num,by norm_num⟩
  · exact ⟨2,by norm_num,by norm_num⟩

theorem fk_three_v2 : fkV fkThree 2=2 := by
  have he : fkV (fkInterval 0 2) 2=2 := by
    have hs := fk_v_similarity_sq (fk_interval_compact _ _) (fk_interval_nonempty (by norm_num : (-1:ℝ)≤1)) 1 1 2
    have hscale : fkInterval 0 2=fkSimilarity 1 1 (fkInterval (-1) 1) := by
      convert fk_interval_scale (by norm_num : (0:ℝ)<2) using 1
      norm_num
    rw [←hscale,fk_interval_v2] at hs
    norm_num at hs
    nlinarith [fk_v_nonneg (fk_interval_compact 0 2) (fk_interval_nonempty (by norm_num)) 2]
  apply le_antisymm ((fk_v_mono fk_three_finite.isCompact fk_three_nonempty (fk_interval_compact _ _) fk_three_subset_interval _).trans_eq he)
  obtain ⟨z,hz,hm⟩ := fk_v_max fk_three_finite.isCompact fk_three_nonempty 2
  let w : Fin 2→fkThree := ![⟨0,by simp [fkThree]⟩,⟨2,by simp [fkThree]⟩]
  have h := hm w
  rw [fk_vand_two] at h
  norm_num [w] at h
  exact h

theorem fk_three_v3 : fkV fkThree 3=2 := by
  have he : fkV (fkInterval 0 2) 3=2 := by
    have hs := fk_v_similarity_sq (fk_interval_compact _ _) (fk_interval_nonempty (by norm_num : (-1:ℝ)≤1)) 1 1 3
    have hscale : fkInterval 0 2=fkSimilarity 1 1 (fkInterval (-1) 1) := by
      convert fk_interval_scale (by norm_num : (0:ℝ)<2) using 1
      norm_num
    rw [←hscale,fk_interval_v3] at hs
    norm_num at hs
    nlinarith [fk_v_nonneg (fk_interval_compact 0 2) (fk_interval_nonempty (by norm_num)) 3]
  apply le_antisymm ((fk_v_mono fk_three_finite.isCompact fk_three_nonempty (fk_interval_compact _ _) fk_three_subset_interval _).trans_eq he)
  obtain ⟨z,hz,hm⟩ := fk_v_max fk_three_finite.isCompact fk_three_nonempty 3
  let w : Fin 3→fkThree := ![⟨0,by simp [fkThree]⟩,⟨1,by simp [fkThree]⟩,⟨2,by simp [fkThree]⟩]
  have h := hm w
  rw [fk_vand_three] at h
  change ‖(1:ℂ)-0‖*‖(2:ℂ)-0‖*‖(2:ℂ)-1‖≤_ at h
  norm_num at h
  exact h

theorem fk_ex_three_values :
    fkD fkThree 2=2 ∧ fkD fkThree 3=(2:ℝ)^(1/3:ℝ) ∧ fkD fkThree 4=0 ∧
      fkCheb fkThree=0 ∧ fkDiameter fkThree=0 := by
  have hh := fk_finite_limits fk_three_finite.isCompact fk_three_nonempty fk_three_finite
  have h4 := fk_v_finite_zero fk_three_finite.isCompact fk_three_nonempty fk_three_finite 4 (by rw [fk_three_card]; omega)
  refine ⟨?_,?_,?_,hh.2.1,hh.1⟩
  · norm_num [fkD,fk_three_v2]
  · norm_num [fkD,fk_three_v3]
  · norm_num [fkD,h4,Real.zero_rpow]

/-- Math Workspace anchor: h-c68adaaf6eab5410
实际复有限集 {0,1,2} 的 d₂=2,d₃=2^(1/3),d₄=0 且后续均零，d=t=0；最小首一零范数次数3，由 X(X−1)(X−2) 达到。 -/
theorem fk_ex_three_monic :
    let p : ℂ[X] := X*(X-1)*(X-C 2)
    p.Monic ∧ p.natDegree=3 ∧ fkNorm fkThree p=0 ∧ fkT fkThree 3=0 ∧
      ∀ q : ℂ[X], q.Monic → fkNorm fkThree q=0 → 3≤q.natDegree := by
  dsimp only
  let p : ℂ[X] := X*(X-1)*(X-C 2)
  have hM : p.Monic := ((monic_X : (X:ℂ[X]).Monic).mul (by simpa using monic_X_sub_C (1:ℂ))).mul (monic_X_sub_C 2)
  have hd : p.natDegree=3 := by
    dsimp [p]
    rw [natDegree_mul (((monic_X : (X:ℂ[X]).Monic).mul (by simpa using monic_X_sub_C (1:ℂ))).ne_zero) (monic_X_sub_C (2:ℂ)).ne_zero,
      natDegree_mul X_ne_zero (by simpa using (monic_X_sub_C (1:ℂ)).ne_zero)]
    have he : ((X:ℂ[X])-1).natDegree=1 := by simpa only [C_1] using (natDegree_X_sub_C (1:ℂ))
    rw [he]
    norm_num
  have hnorm : fkNorm fkThree p=0 := by
    apply le_antisymm (fk_norm_upper p le_rfl ?_) (fk_norm_nonneg p)
    intro z hz
    have h : z=0 ∨ z=1 ∨ z=2 := by simpa [fkThree] using hz
    rcases h with rfl|rfl|rfl <;> norm_num [p]
  refine ⟨hM,hd,hnorm,fk_t_finite_zero fk_three_finite 3 (by rw [fk_three_card]),?_⟩
  intro q hq hnormq
  by_contra! hlt
  let u : Fin 3→ℂ := ![0,1,2]
  have hi : Function.Injective u := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [u]
  have hv : ∀ i : Fin 3, u i∈fkThree := by intro i; fin_cases i <;> simp [u,fkThree]
  have hz : ∀ i : Fin 3, q.eval (u i)=0 := by
    intro i
    have h := fk_norm_eval q (⟨u i,hv i⟩ : fkThree)
    rw [hnormq] at h
    exact norm_le_zero_iff.mp h
  have hdeg : q.degree < ((Finset.univ : Finset (Fin 3)).card:WithBot ℕ) := by
    rw [degree_eq_natDegree hq.ne_zero,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast hlt
  exact hq.ne_zero (eq_zero_of_degree_lt_of_eval_index_eq_zero _ hi.injOn hdeg (fun i _ => hz i))

theorem fk_norm_set_congr {E F : Set ℂ} [CompactSpace E] [CompactSpace F] (h : E=F) (p : ℂ[X]) : fkNorm E p=fkNorm F p := by
  subst F
  rfl

/-- Math Workspace anchor: h-274ce7a68fe637f7
真实 [2,6] 对任意 n≥1，t_n=2、d=t=1；真实首一多项式 P_n(x)=2 T_n((x−4)/2) 的次数 n、一致范数2。 -/
theorem fk_ex_interval_26 {n : ℕ} (hn : 0<n) :
    let p := fkScalePoly 4 2 n ((monic_cheb n).map Complex.ofRealHom)
    fkT (fkInterval 2 6) n=2 ∧ fkDiameter (fkInterval 2 6)=1 ∧ p.Monic ∧
      p.natDegree=n ∧ fkNorm (fkInterval 2 6) p=2 ∧
      ∀ x : ℂ, p.eval x=2*((Polynomial.Chebyshev.T ℝ n).map Complex.ofRealHom).eval ((x-4)/2) := by
  have hscale : (2:ℝ)^n*cheb_scale n=2 := by
    have h : n=n-1+1 := by omega
    rw [cheb_scale]
    nth_rw 1 [h]
    rw [pow_succ]
    field_simp
  have ht : fkT (fkInterval 2 6) n=2 := by
    rw [fk_interval_t (by norm_num) hn]
    convert hscale using 1
    norm_num
  have hset : fkInterval 2 6=fkSimilarity 4 2 (fkInterval (-1) 1) := by
    convert fk_interval_scale (by norm_num : (2:ℝ)<6) using 1; norm_num
  letI : CompactSpace (fkSimilarity 4 2 (fkInterval (-1) 1)) := isCompact_iff_compactSpace.mp
    (hset ▸ fk_interval_compact 2 6)
  obtain ⟨hm,hd,_,hN,_,_⟩ := cheb_monic_minimum hn
  have hM := fk_scale_poly_monic 4 2 (by norm_num) (n:=n) ((monic_cheb n).map Complex.ofRealHom) (hm.map _)
    (by rw [natDegree_map,hd])
  dsimp only
  refine ⟨ht,by rw [fk_interval_diameter (by norm_num)]; norm_num,hM.1,hM.2,?_,?_⟩
  · have hnorm := fk_norm_similarity (E:=fkInterval (-1) 1) 4 2 (by norm_num) n ((monic_cheb n).map Complex.ofRealHom)
    rw [fk_map_cheb_norm,hN] at hnorm
    have hnorm' : fkNorm (fkInterval 2 6) (fkScalePoly 4 2 n ((monic_cheb n).map Complex.ofRealHom))=
        fkNorm (fkSimilarity 4 2 (fkInterval (-1) 1)) (fkScalePoly 4 2 n ((monic_cheb n).map Complex.ofRealHom)) := by
      exact fk_norm_set_congr hset _
    rw [hnorm',hnorm]
    simpa using hscale
  · intro x
    rw [fkScalePoly,eval_mul,eval_C,eval_comp,fk_inv_affine_eval,monic_cheb,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C]
    rw [←mul_assoc]
    change (2:ℂ)^n*((cheb_scale n:ℝ):ℂ)*_ = _
    have hc : (2:ℂ)^n*((cheb_scale n:ℝ):ℂ)=2 := by exact_mod_cast hscale
    rw [hc]
    congr 2
    ring

theorem fk_circle_cheb {R : ℝ} (hR : 0≤R) : fkCheb (fkCircle R)=R := by
  rcases eq_or_lt_of_le hR with rfl|h
  · rw [←(fk_diam_eq_cheb (fk_circle_compact 0) (fk_circle_nonempty le_rfl)).1]
    exact (fk_zero_radius_values (n:=1) (by omega)).2.2.1
  · rw [←(fk_diam_eq_cheb (fk_circle_compact R) (fk_circle_nonempty hR)).1,fk_circle_diameter h]

theorem fk_disk_cheb {R : ℝ} (hR : 0≤R) : fkCheb (fkDisk R)=R := by
  rcases eq_or_lt_of_le hR with rfl|h
  · rw [←(fk_diam_eq_cheb (fk_disk_compact 0) (fk_disk_nonempty le_rfl)).1]
    exact (fk_zero_radius_values (n:=1) (by omega)).2.2.2
  · rw [←(fk_diam_eq_cheb (fk_disk_compact R) (fk_disk_nonempty hR)).1,fk_disk_diameter h]

theorem fk_ex_interval_comparison :
    fkDiameter (fkInterval (-1) 1)<fkD (fkInterval (-1) 1) 2 ∧
      fkDiameter (fkInterval (-1) 1)<fkD (fkInterval (-1) 1) 3 := by
  rw [fk_interval_unit_diameter,fk_ex_interval_d23.1,fk_ex_interval_d23.2.1]
  refine ⟨by norm_num,?_⟩
  exact (by norm_num : (1:ℝ)/2<1).trans_le (Real.one_le_rpow (by norm_num) (by norm_num))

/-- Math Workspace anchor: h-52fee2781c515012
任意非空紧集 n+1 个互异实际 Fekete 点的对应 Lagrange 基在全域模≤1、节点取1、一致范数恰为1。 -/
theorem fk_ex_lagrange {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty)
    {n : ℕ} (z : Fin (n+1)→E) (hmax : fkVand (fun j => (z j).val)=fkV E (n+1))
    (hinj : Function.Injective (fun j => (z j).val)) (i : Fin (n+1)) :
    (∀ x∈E,‖(fkLagrange (fun j => (z j).val) i).eval x‖≤1) ∧
      fkNorm E (fkLagrange (fun j => (z j).val) i)=1 ∧
      (fkLagrange (fun j => (z j).val) i).eval (z i).val=1 := by
  have h := fk_lagrange_max hE hne z hmax hinj i
  refine ⟨?_,h⟩
  intro x hx
  exact (fk_norm_eval _ (⟨x,hx⟩ : E)).trans_eq h.1

/-- Math Workspace anchor: h-892dcc481cf29330
真实闭半径3圆盘 t_n=3^n、d₄=3·4^(1/3)、d=t=3，有限根范数 t₃^(1/3)=3 严格小于 d₄。 -/
theorem fk_ex_disk_root_comparison :
    fkRoot (fkDisk 3) 3=3 ∧ fkRoot (fkDisk 3) 3<fkD (fkDisk 3) 4 ∧ fkCheb (fkDisk 3)=3 := by
  have h : fkRoot (fkDisk 3) 3=3 := by
    rw [fkRoot,fk_disk_t (by norm_num),←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(3:ℝ))]
    norm_num
  refine ⟨h,?_,fk_disk_cheb (by norm_num)⟩
  rw [h,(fk_ex_disk_three 3).2.1]
  have h4 : 1<(4:ℝ)^(1/3:ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

theorem fk_ex_three_eventual_zero (n : ℕ) (hn : 4≤n) : fkD fkThree n=0 := by
  rw [fkD,fk_v_finite_zero fk_three_finite.isCompact fk_three_nonempty fk_three_finite n (by rw [fk_three_card]; omega),Real.zero_rpow]
  have h0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h1 : (0:ℝ)<(n:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  exact ne_of_gt (div_pos (by norm_num) (mul_pos h0 h1))

theorem fk_ex_interval_26_cheb : fkCheb (fkInterval 2 6)=1 := by
  rw [fk_interval_cheb (by norm_num)]
  norm_num

end
end MathLibrary.ApproximationTheory
