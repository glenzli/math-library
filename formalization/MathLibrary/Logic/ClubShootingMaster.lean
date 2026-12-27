import MathLibrary.Logic.ClubShootingCap

namespace MathLibrary.Logic.ClubShootingMaster

open Set Ordinal Order
open MathLibrary.Logic.ClubShootingUnion
  (Condition EndExt ClosedBelow UnboundedBelow DenseOn Tail AppendClosed tail_dense)
open MathLibrary.Logic.ClubShootingCap
  (end_trans LocalCap chain chain_meets chosenCap chosenCap_start chosenCap_stronger prior)
universe u
variable {θ : Ordinal.{u}} {S : Set Ordinal.{u}}
variable {P H : Set (Condition θ S)}
variable {𝒟 : Set (Set (Condition θ S))}

/-- Genuine compatibility among the allowed old conditions. -/
def CompatibleOn (P : Set (Condition θ S)) (r b : Condition θ S) : Prop :=
  ∃ t ∈ P, EndExt t r ∧ EndExt t b

/-- Source relative predensity: every stronger allowed condition has an
actual common allowed extension with a member of the designated set. -/
def PredenseOn (P : Set (Condition θ S)) (B : Set (Condition θ S))
    (q : Condition θ S) : Prop :=
  ∀ r ∈ P, EndExt r q → ∃ b ∈ B, b ∈ P ∧ CompatibleOn P r b

/-- The hull condition set H and its dense-requirement family are kept
explicit; no assertion of full elementary substructure semantics. -/
def MasterOn (P H : Set (Condition θ S)) (𝒟 : Set (Set (Condition θ S)))
    (q : Condition θ S) : Prop :=
  ∀ D ∈ 𝒟, DenseOn P D → PredenseOn P (D ∩ H) q

/-- Strengthen a member of each hull dense set, and hence every further
strengthening can use that actual member as its compatibility witness. -/
theorem master_of_witnesses (q : Condition θ S)
    (h : ∀ D ∈ 𝒟, DenseOn P D → ∃ b ∈ D, b ∈ H ∧ b ∈ P ∧ EndExt q b) :
    MasterOn P H 𝒟 q := by
  intro D hD hd r hr hrq
  obtain ⟨b,hb,hH,hP,hqb⟩ := h D hD hd
  exact ⟨b,⟨hb,hH⟩,hP,r,hr,MathLibrary.Logic.ClubShootingCap.end_refl r,end_trans hrq hqb⟩

theorem master_stronger (q r : Condition θ S) (h : MasterOn P H 𝒟 q)
    (hrq : EndExt r q) : MasterOn P H 𝒟 r := by
  intro D hD hd t ht htr
  exact h D hD hd t ht (end_trans htr hrq)

/-- Positive source construction: reuse the real cap proof, no openness
assumption on the individual dense sets. The exact cap is an allowed
condition and extends each selected hull witness. -/
theorem cap_master {p : Condition θ S} {D : ℕ → Set (Condition θ S)}
    (C : LocalCap P D p) (hSmall : C.small ⊆ H)
    (hAll : ∀ E ∈ 𝒟, DenseOn P E → ∃ n, D n = E)
    (hCap : chosenCap C ∈ P) :
    chosenCap C ∈ P ∧ EndExt (chosenCap C) p ∧ MasterOn P H 𝒟 (chosenCap C) := by
  refine ⟨hCap,chosenCap_start C,master_of_witnesses (chosenCap C) ?_⟩
  intro E hE hDense
  obtain ⟨n,hn⟩ := hAll E hE hDense
  have hc : chain C n ∈ C.small := (prior C (n+1)).2
  exact ⟨chain C n,hn ▸ chain_meets C n,hSmall hc,C.smallOld hc,chosenCap_stronger C n⟩

/-- A direct initial-segment form of the converse, dispensing with a
choice of generic: choose a real stronger condition above δ, use the
master predicate for each tail requirement, and read the witnesses in
its already fixed initial segment. -/
theorem master_forces_cap (δ : Ordinal.{u}) (hδθ : δ < θ) (hδlim : IsSuccLimit δ)
    (hS : S ⊆ Iio θ) (hub : UnboundedBelow θ S) (hP : AppendClosed P)
    (hHBound : ∀ b ∈ H, ∀ a ∈ b.carrier, a < δ)
    (hTail : ∀ α < δ, Tail (θ := θ) (S := S) α ∈ 𝒟)
    (q : Condition θ S) (hq : q ∈ P) (hMaster : MasterOn P H 𝒟 q) : δ ∈ S := by
  obtain ⟨r,hr,hTailR,hrq⟩ := tail_dense hS hub P hP hδθ q hq
  obtain ⟨z,hz,hδz⟩ := hTailR
  have hcof : ∀ α < δ, ∃ a ∈ r.carrier, α < a ∧ a < δ := by
    intro α hα
    have hd := tail_dense hS hub P hP (hα.trans hδθ)
    obtain ⟨b,hb,_,t,_,htr,htb⟩ := hMaster (Tail α) (hTail α hα) hd r hr hrq
    obtain ⟨a,ha,haa⟩ := hb.1
    have haδ := hHBound b hb.2 a ha
    have hat : a ∈ t.carrier := htb.1 ha
    have har : a ∈ r.carrier := htr.2 z hz a hat (haδ.trans hδz).le
    exact ⟨a,har,haa,haδ⟩
  exact r.subsetS (r.closed δ hδθ hδlim hcof)

/-- Local old information for the positive direction. The source's
countable enumeration of hull dense sets and elementary-substructure
one-step closure are represented by a chosen enumeration and LocalCap,
with old membership of the exact cap explicit. -/
structure PositiveData (P H : Set (Condition θ S))
    (𝒟 : Set (Set (Condition θ S))) (p : Condition θ S) (δ : Ordinal.{u}) where
  D : ℕ → Set (Condition θ S)
  C : LocalCap P D p
  capPoint : C.δ = δ
  hullSmall : C.small ⊆ H
  enumerate : ∀ E ∈ 𝒟, DenseOn P E → ∃ n, D n = E
  capOld : chosenCap C ∈ P

/-- Math Workspace anchor: h-e89e71c4b1288613

Source 28.3, its real ordered-condition boundary under local old
hull and tail data. We do not derive elementary hull existence or old
stationarity assumptions, and we do not claim full internal properness. -/
theorem master_condition_boundary (δ : Ordinal.{u}) (hδθ : δ < θ) (hδlim : IsSuccLimit δ)
    (hS : S ⊆ Iio θ) (hub : UnboundedBelow θ S) (hP : AppendClosed P)
    (hHBound : ∀ b ∈ H, ∀ a ∈ b.carrier, a < δ)
    (hTail : ∀ α < δ, Tail (θ := θ) (S := S) α ∈ 𝒟)
    (p : Condition θ S) (_hp : p ∈ P ∩ H)
    (hLocal : δ ∈ S → Nonempty (PositiveData P H 𝒟 p δ)) :
    (∃ q ∈ P, EndExt q p ∧ MasterOn P H 𝒟 q) ↔ δ ∈ S := by
  constructor
  · rintro ⟨q,hq,hqp,hMaster⟩
    exact master_forces_cap δ hδθ hδlim hS hub hP hHBound hTail q hq hMaster
  · intro hδS
    obtain ⟨W⟩ := hLocal hδS
    exact ⟨chosenCap W.C,cap_master W.C W.hullSmall W.enumerate W.capOld⟩

end MathLibrary.Logic.ClubShootingMaster
