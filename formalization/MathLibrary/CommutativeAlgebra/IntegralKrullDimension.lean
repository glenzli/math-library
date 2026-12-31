import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace MathLibrary.CommutativeAlgebra.IntegralKrullDimension

open Order Polynomial

section IntegralDimension

variable {A B : Type*} [CommRing A] [CommRing B]

private theorem strict_mono_comap (f : A →+* B) (hf : f.IsIntegral) :
    StrictMono (PrimeSpectrum.comap f) := by
  letI : Algebra A B := f.toAlgebra
  letI : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp hf
  intro p q hpq
  have hideals : p.asIdeal < q.asIdeal := hpq
  obtain ⟨_, x, hxq, hxp⟩ := SetLike.lt_iff_le_and_exists.mp hideals
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hideals.le ⟨hxq, hxp⟩
    (Algebra.IsIntegral.isIntegral (R := A) x)

private theorem lift_prime_chain (f : A →+* B) (hf : f.IsIntegral)
    (hinj : Function.Injective f) (s : LTSeries (PrimeSpectrum A)) :
    ∃ t : LTSeries (PrimeSpectrum B), t.length = s.length ∧
      PrimeSpectrum.comap f t.last = s.last ∧
      List.map (PrimeSpectrum.comap f) t.toList = s.toList := by
  letI : Algebra A B := f.toAlgebra
  letI : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp hf
  induction s using RelSeries.inductionOn' with
  | singleton p =>
    obtain ⟨q, hq⟩ := hf.comap_surjective hinj p
    exact ⟨RelSeries.singleton _ q, by simp [hq]⟩
  | snoc s p hsp ih =>
    obtain ⟨t, hlen, hlast, hlist⟩ := ih
    have hasIdeal : t.last.asIdeal.comap (algebraMap A B) = s.last.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hlast
    obtain ⟨q, htq, hqprime, hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
      p.asIdeal t.last.asIdeal (hasIdeal.trans_le hsp.le)
    let next : PrimeSpectrum B := ⟨q, hqprime⟩
    have hnext : PrimeSpectrum.comap f next = p := PrimeSpectrum.ext hq
    have hlt : t.last < next := lt_of_le_of_ne htq fun heq =>
      hsp.ne (hlast.symm.trans ((congrArg (PrimeSpectrum.comap f) heq).trans hnext))
    exact ⟨t.snoc next hlt, by simp [hlen, hnext, RelSeries.toList_snoc, hlist]⟩

/-- Math Workspace anchor: h-b9f742f4f90c9360
An injective integral ring homomorphism preserves Krull dimension. -/
theorem krull_dim_eq_of_integral_injective (f : A →+* B) (hf : f.IsIntegral)
    (hinj : Function.Injective f) : ringKrullDim B = ringKrullDim A := by
  apply le_antisymm
  · exact krullDim_le_of_strictMono (PrimeSpectrum.comap f) (strict_mono_comap f hf)
  · change (⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞)) ≤
      krullDim (PrimeSpectrum B)
    refine iSup_le fun s => ?_
    obtain ⟨t, hlen, _, _⟩ := lift_prime_chain f hf hinj s
    rw [← hlen]
    exact t.length_le_krullDim

/-- Math Workspace anchor: h-b9f742f4f90c9360
The dimension of the target of an integral ring map is the dimension of the source
quotiented by its kernel. The result includes trivial rings and unbounded dimensions. -/
theorem krull_dim_eq_of_integral (f : A →+* B) (hf : f.IsIntegral) :
    ringKrullDim B = ringKrullDim (A ⧸ RingHom.ker f) := by
  have hcomp : f.kerLift.comp (Ideal.Quotient.mk (RingHom.ker f)) = f :=
    RingHom.ext fun _ => rfl
  have hIntegral : f.kerLift.IsIntegral := RingHom.IsIntegral.tower_top
    (Ideal.Quotient.mk (RingHom.ker f)) f.kerLift (hcomp.symm ▸ hf)
  exact krull_dim_eq_of_integral_injective f.kerLift hIntegral f.kerLift_injective

/-- Math Workspace anchor: h-af42f38d4a78d5e0
Contraction bounds prime height from above, while the two prime quotients have the
same Krull dimension. -/
theorem height_le_and_quotient_dim (f : A →+* B) (hf : f.IsIntegral)
    (q : PrimeSpectrum B) :
    q.asIdeal.height ≤ (q.asIdeal.comap f).height ∧
      ringKrullDim (B ⧸ q.asIdeal) = ringKrullDim (A ⧸ q.asIdeal.comap f) := by
  constructor
  · rw [Ideal.height_eq_primeHeight, Ideal.height_eq_primeHeight]
    change Order.height q ≤ Order.height (PrimeSpectrum.comap f q)
    apply Order.height_le
    intro s hs
    let t := s.map (PrimeSpectrum.comap f) (strict_mono_comap f hf)
    simpa [t, hs] using (Order.length_le_height_last (p := t))
  · exact krull_dim_eq_of_integral_injective (Ideal.quotientMap q.asIdeal f le_rfl)
      hf.quotient Ideal.quotientMap_injective

end IntegralDimension

section EvaluationProduct

variable (k : Type*) [Field k]

/-- The actual algebra map in the example, sending a polynomial to itself and its value at zero. -/
noncomputable def eval_product_map : Polynomial k →+* Polynomial k × k :=
  (RingHom.id (Polynomial k)).prod (Polynomial.evalRingHom 0)

private theorem eval_zero_ker :
    RingHom.ker (Polynomial.evalRingHom (0 : k)) = Ideal.span {(X : Polynomial k)} := by
  ext f
  simp [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero]

private theorem origin_maximal : (Ideal.span {(X : Polynomial k)}).IsMaximal := by
  rw [← eval_zero_ker k]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c, by simp⟩)

/-- The prime `(X)` in the base polynomial ring. -/
def origin : PrimeSpectrum (Polynomial k) :=
  ⟨Ideal.span {X}, (origin_maximal k).isPrime⟩

/-- The prime `k[X] × (0)` in the target product ring. -/
noncomputable def vertical_prime : PrimeSpectrum (Polynomial k × k) :=
  ⟨RingHom.ker (RingHom.snd (Polynomial k) k), RingHom.ker_isPrime _⟩

private theorem comap_vertical_prime :
    PrimeSpectrum.comap (eval_product_map k) (vertical_prime k) = origin k := by
  apply PrimeSpectrum.ext
  exact eval_zero_ker k

private theorem eval_product_map_finite : (eval_product_map k).Finite := by
  classical
  letI : Algebra (Polynomial k) (Polynomial k × k) := (eval_product_map k).toAlgebra
  change Module.Finite (Polynomial k) (Polynomial k × k)
  let e₁ : Polynomial k × k := (1, 0)
  let e₂ : Polynomial k × k := (0, 1)
  refine .of_fg_top ⟨{e₁, e₂}, Submodule.eq_top_iff'.2 ?_⟩
  rintro ⟨f, c⟩
  have hdecomp : f • e₁ + C c • e₂ = (f, c) := by
    change eval_product_map k f * e₁ + eval_product_map k (C c) * e₂ = (f, c)
    simp [eval_product_map, e₁, e₂]
  rw [← hdecomp]
  have he₁ : e₁ ∈ Submodule.span (Polynomial k) (↑({e₁, e₂} : Finset _) : Set _) :=
    Submodule.subset_span (by simp)
  have he₂ : e₂ ∈ Submodule.span (Polynomial k) (↑({e₁, e₂} : Finset _) : Set _) :=
    Submodule.subset_span (by simp)
  exact Submodule.add_mem _ (Submodule.smul_mem _ f he₁) (Submodule.smul_mem _ (C c) he₂)

private theorem vertical_prime_is_min : IsMin (vertical_prime k) := by
  intro r hr
  have he₂ : ((0, 1) : Polynomial k × k) ∉ r.asIdeal :=
    fun h => one_ne_zero (show (1 : k) = 0 from hr h)
  have hmul : ((1, 0) : Polynomial k × k) * (0, 1) ∈ r.asIdeal := by
    rw [show ((1, 0) : Polynomial k × k) * (0, 1) = 0 by apply Prod.ext <;> simp]
    exact r.asIdeal.zero_mem
  have he₁ := (r.isPrime.mem_or_mem hmul).resolve_right he₂
  rintro ⟨f, c⟩ hc
  change c = 0 at hc
  subst c
  simpa using r.asIdeal.mul_mem_left ((f, 0) : Polynomial k × k) he₁

private theorem bot_lt_origin : (⊥ : PrimeSpectrum (Polynomial k)) < origin k := by
  change (⊥ : Ideal (Polynomial k)) < Ideal.span {X}
  refine bot_lt_iff_ne_bot.mpr fun heq => X_ne_zero (R := k) ?_
  have hx : (X : Polynomial k) ∈ Ideal.span {X} := Ideal.subset_span (Set.mem_singleton _)
  rwa [heq, Ideal.mem_bot] at hx

/-- Math Workspace anchor: h-44cc5ea53aa7eb4a
The product example is finite and injective. Its prime above `(X)` is minimal, so there
is no prime below that specified prime over zero. The first factor supplies a different
prime above `(X)`, together with a lower prime over zero. -/
theorem eval_product_going_up :
    (eval_product_map k).Finite ∧ Function.Injective (eval_product_map k) ∧
    Nonempty ((Polynomial k × k) ⧸ (vertical_prime k).asIdeal ≃+* k) ∧
    (vertical_prime k).asIdeal.IsMaximal ∧
    PrimeSpectrum.comap (eval_product_map k) (vertical_prime k) = origin k ∧
    IsMin (vertical_prime k) ∧
    (¬ ∃ r : PrimeSpectrum (Polynomial k × k), r < vertical_prime k ∧
      PrimeSpectrum.comap (eval_product_map k) r = ⊥) ∧
    (∃ (r₀ r₁ : PrimeSpectrum (Polynomial k × k)), r₀ < r₁ ∧
      PrimeSpectrum.comap (eval_product_map k) r₀ = ⊥ ∧
      PrimeSpectrum.comap (eval_product_map k) r₁ = origin k) := by
  let fst : Polynomial k × k →+* Polynomial k := RingHom.fst _ _
  let snd : Polynomial k × k →+* k := RingHom.snd _ _
  have hmin := vertical_prime_is_min k
  refine ⟨eval_product_map_finite k, fun _ _ h => congrArg Prod.fst h,
    ⟨RingHom.quotientKerEquivOfSurjective (f := snd) Prod.snd_surjective⟩,
    RingHom.ker_isMaximal_of_surjective snd Prod.snd_surjective,
    comap_vertical_prime k, hmin, ?_, ?_⟩
  · rintro ⟨r, hlt, _⟩
    exact hlt.not_ge (hmin hlt.le)
  · let r₀ := PrimeSpectrum.comap fst (⊥ : PrimeSpectrum (Polynomial k))
    let r₁ := PrimeSpectrum.comap fst (origin k)
    have hcomp : fst.comp (eval_product_map k) = RingHom.id (Polynomial k) := rfl
    have hf : StrictMono (PrimeSpectrum.comap fst) :=
      RingHom.strictMono_comap_of_surjective (f := fst) Prod.fst_surjective
    refine ⟨r₀, r₁, hf (bot_lt_origin k), ?_, ?_⟩
    · simp only [r₀, ← PrimeSpectrum.comap_comp_apply, hcomp, PrimeSpectrum.comap_id]
    · simp only [r₁, ← PrimeSpectrum.comap_comp_apply, hcomp, PrimeSpectrum.comap_id]

/-- Math Workspace anchor: h-af42f38d4a78d5e0
The product prime has height zero, and its contraction is the height-one ideal `(X)`. -/
theorem eval_product_strict_height :
    (vertical_prime k).asIdeal.height = 0 ∧
      ((vertical_prime k).asIdeal.comap (eval_product_map k)).height = 1 ∧
      (vertical_prime k).asIdeal.height <
        ((vertical_prime k).asIdeal.comap (eval_product_map k)).height := by
  have h₀ : (vertical_prime k).asIdeal.height = 0 := by
    rw [Ideal.height_eq_primeHeight]
    exact (vertical_prime_is_min k).height_eq_zero
  have h₁ : ((vertical_prime k).asIdeal.comap (eval_product_map k)).height = 1 := by
    rw [show (vertical_prime k).asIdeal.comap (eval_product_map k) = (origin k).asIdeal from
      congrArg PrimeSpectrum.asIdeal (comap_vertical_prime k)]
    letI : (origin k).asIdeal.IsMaximal := origin_maximal k
    exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _ (Polynomial.not_isField k)
  exact ⟨h₀, h₁, by simp [h₀, h₁]⟩

end EvaluationProduct

end MathLibrary.CommutativeAlgebra.IntegralKrullDimension
