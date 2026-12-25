import MathLibrary.InformationTheory.FiniteMarkov

/-! Compose a finite joint law with a transition that reads only the observed coordinate. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {θ α β : Type*}

/-- Draw `(y,x)` from the input law, then sample from the transition at `y`. -/
def appendObservedKernel (q : PMF (θ × α)) (k : θ → PMF β) : PMF (θ × (α × β)) :=
  q.bind fun yx => (k yx.1).map fun z => (yx.1, (yx.2, z))

/-- Every cell in the extended joint law is the input cell times its transition probability. -/
theorem appendObservedKernel_mass [Fintype θ] [Fintype α] [Fintype β]
    (q : PMF (θ × α)) (k : θ → PMF β) (y : θ) (x : α) (z : β) :
    appendObservedKernel q k (y, (x, z)) = q (y, x) * k y z := by
  classical
  simp only [appendObservedKernel, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single (y, x)]
  · congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single z]
    · simp
    · intro z' _ hz'
      simp [Ne.symm hz']
    · simp
  · intro yx _ hne
    have hn (z' : β) : (y, (x, z)) ≠ (yx.1, (yx.2, z')) := by
      intro h
      exact hne (congrArg (fun a : θ × (α × β) => (a.1, a.2.1)) h).symm
    simp [hn]
  · simp

/-- Appending a transition preserves the input joint law. -/
theorem appendObservedKernel_pair (q : PMF (θ × α)) (k : θ → PMF β) :
    (appendObservedKernel q k).map (fun a => (a.1, a.2.1)) = q := by
  rw [appendObservedKernel, PMF.map_bind]
  calc
    _ = q.bind PMF.pure := by
      congr 1
      funext yx
      rw [PMF.map_comp]
      exact PMF.map_const (k yx.1) yx
    _ = q := PMF.bind_pure q

/-- The mass of a source-output pair sums over observations. -/
theorem appendObservedKernel_source_output_mass [Fintype θ] [Fintype α] [Fintype β]
    (q : PMF (θ × α)) (k : θ → PMF β) (x : α) (z : β) :
    (appendObservedKernel q k).map Prod.snd (x, z) = ∑ y, q (y, x) * k y z := by
  rw [snd_mass]
  exact Finset.sum_congr rfl fun y _ => appendObservedKernel_mass q k y x z

/-- The same marginal formula with the output as the observing coordinate. -/
theorem appendObservedKernel_output_source_mass [Fintype θ] [Fintype α] [Fintype β]
    (q : PMF (θ × α)) (k : θ → PMF β) (z : β) (x : α) :
    (appendObservedKernel q k).map (fun a => (a.2.2, a.2.1)) (z, x) = ∑ y, q (y, x) * k y z := by
  classical
  let r := (appendObservedKernel q k).map Prod.snd
  have h : r.map Prod.swap (z, x) = r (x, z) := by
    rw [PMF.map_apply, tsum_eq_single (x, z)]
    · simp [Prod.swap]
    · rintro ⟨x', z'⟩ hne
      have hrev : (z, x) ≠ (z', x') := fun e => hne (congrArg Prod.swap e).symm
      simp [Prod.swap, hrev]
  change ((appendObservedKernel q k).map Prod.snd).map Prod.swap (z, x) =
    (appendObservedKernel q k).map Prod.snd (x, z) at h
  rw [PMF.map_comp] at h
  exact h.trans (appendObservedKernel_source_output_mass q k x z)

/-- The supported observation rows are products, hence this construction satisfies Markov. -/
theorem appendObservedKernel_markov [Fintype θ] [Fintype α] [Fintype β]
    (q : PMF (θ × α)) (k : θ → PMF β) : FiniteMarkov (appendObservedKernel q k) := by
  have hm : (appendObservedKernel q k).map Prod.fst = q.map Prod.fst := by
    have hp : ((appendObservedKernel q k).map fun a => (a.1, a.2.1)).map Prod.fst =
        q.map Prod.fst :=
      congrArg (fun p : PMF (θ × α) => p.map Prod.fst) (appendObservedKernel_pair q k)
    rwa [PMF.map_comp] at hp
  intro y hy x z
  have hy' : q.map Prod.fst y ≠ 0 := hm ▸ hy
  have hrow : conditionalRow (appendObservedKernel q k) y hy =
      productLaw (conditionalRow q y hy') (k y) := by
    ext xz
    rcases xz with ⟨x', z'⟩
    rw [conditionalRow_mass, appendObservedKernel_mass, productLaw_mass, conditionalRow_mass]
    have hmass : (appendObservedKernel q k).map Prod.fst y = q.map Prod.fst y :=
      congrArg (fun p : PMF θ => p y) hm
    rw [hmass, div_eq_mul_inv, div_eq_mul_inv]
    ac_rfl
  rw [hrow, productLaw_fst, productLaw_snd, productLaw_mass]

end

end MathLibrary.InformationTheory
