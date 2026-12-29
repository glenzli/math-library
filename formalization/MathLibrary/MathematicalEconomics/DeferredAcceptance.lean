import MathLibrary.MathematicalEconomics.ManyFixedFirms
open Set Finset
namespace MathLibrary.MathematicalEconomics

structure StrictMarket (P H : Type*) where
  allowed : P→H→Bool
  pRank : P→H→ℕ
  hRank : H→P→ℕ
  pPositive : ∀ p h, allowed p h=true→0<pRank p h
  hPositive : ∀ p h, allowed p h=true→0<hRank h p
  pStrict : ∀ p h h', allowed p h=true→allowed p h'=true→pRank p h=pRank p h'→h=h'
  hStrict : ∀ p p' h, allowed p h=true→allowed p' h=true→hRank h p=hRank h p'→p=p'

def held_matching {P H : Type*} (M:StrictMarket P H) (u:H→Option P) : Prop :=
  (∀ h p,u h=some p→M.allowed p h=true) ∧
  (∀ p h h',u h=some p→u h'=some p→h=h')

def applicant_unheld {P H : Type*} (u:H→Option P) (p:P) : Prop :=
  ∀ h,u h≠some p

def receiver_score {P H : Type*} (M:StrictMarket P H) (u:H→Option P) (h:H) : ℕ :=
  (u h).elim 0 (M.hRank h)

def applicant_strictly_prefers {P H : Type*} (M:StrictMarket P H) (u:H→Option P) (p:P) (h:H) : Prop :=
  ∀ h',u h'=some p→M.pRank p h'<M.pRank p h

def blocking_edge {P H : Type*} (M:StrictMarket P H) (u:H→Option P) (p:P) (h:H) : Prop :=
  M.allowed p h=true ∧ applicant_strictly_prefers M u p h ∧
    receiver_score M u h<M.hRank h p

def stable_held_matching {P H : Type*} (M:StrictMarket P H) (u:H→Option P) : Prop :=
  held_matching M u ∧ ∀ p h, ¬ blocking_edge M u p h

/-- Math Workspace anchor: h-2833ada06368c100 — matching_mutual_first. -/
theorem matching_mutual_first {P H : Type*} (M:StrictMarket P H) (u:H→Option P)
    (p:P) (h:H) (hs:stable_held_matching M u) (ha:M.allowed p h=true)
    (hp:∀ h', M.allowed p h'=true→h'≠h→M.pRank p h'<M.pRank p h)
    (hh:∀ p', M.allowed p' h=true→p'≠p→M.hRank h p'<M.hRank h p) :
    u h=some p := by
  by_contra hn
  apply hs.2 p h
  refine ⟨ha,?_,?_⟩
  · intro h' hh'
    exact hp h' (hs.1.1 h' p hh') (by rintro rfl; exact hn hh')
  · unfold receiver_score
    cases hu:u h with
    | none => exact M.hPositive p h ha
    | some p' =>
      exact hh p' (hs.1.1 h p' hu) (by rintro rfl; exact hn hu)

structure DAState (P H : Type*) where
  held : H→Option P
  tried : Finset (P×H)

def da_legal {P H : Type*} (M:StrictMarket P H) (s:DAState P H) (p:P) (h:H) : Prop :=
  applicant_unheld s.held p ∧ M.allowed p h=true ∧ (p,h)∉s.tried ∧
  ∀ h', M.allowed p h'=true→(p,h')∉s.tried→M.pRank p h'≤M.pRank p h

def da_initial (P H:Type*) : DAState P H := ⟨fun _=>none,∅⟩

noncomputable def da_step {P H : Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (p:P) (h:H) : DAState P H :=
  ⟨if receiver_score M s.held h<M.hRank h p then Function.update s.held h (some p)
      else s.held, insert (p,h) s.tried⟩

def da_invariant {P H : Type*} (M:StrictMarket P H) (s:DAState P H) : Prop :=
  held_matching M s.held ∧
  (∀ p h,s.held h=some p→(p,h)∈s.tried) ∧
  (∀ p h,(p,h)∈s.tried→M.allowed p h=true) ∧
  (∀ p h,(p,h)∈s.tried→∀ h',M.allowed p h'=true→M.pRank p h<M.pRank p h'→(p,h')∈s.tried) ∧
  (∀ p h,(p,h)∈s.tried→s.held h≠some p→ receiver_score M s.held h>M.hRank h p)

theorem da_initial_invariant {P H:Type*} (M:StrictMarket P H) : da_invariant M (da_initial P H) := by
  simp [da_invariant,held_matching,da_initial]

theorem receiver_score_some {P H:Type*} (M:StrictMarket P H) (u:H→Option P) (h:H) (p:P)
    (he:u h=some p) : receiver_score M u h=M.hRank h p := by
  simp [receiver_score,he]

theorem receiver_current_or_score_ne {P H:Type*} (M:StrictMarket P H) (u:H→Option P)
    (hm:held_matching M u) (p:P) (h:H) (ha:M.allowed p h=true)
    (hne:u h≠some p) : receiver_score M u h≠M.hRank h p := by
  cases hh:u h with
  | none => simpa [receiver_score,hh] using (M.hPositive p h ha).ne
  | some q =>
    rw [receiver_score_some M u h q hh]
    intro he
    have HE := M.hStrict q p h (hm.1 h q hh) ha he
    exact hne (HE ▸ hh)

theorem da_step_score_mono {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (p:P) (h k:H) :
    receiver_score M s.held k≤receiver_score M (da_step M s p h).held k := by
  by_cases H:receiver_score M s.held h<M.hRank h p
  · have he : (da_step M s p h).held=Function.update s.held h (some p) := by simp [da_step,H]
    rw [he]
    by_cases hk:k=h
    · subst k
      have hh : Function.update s.held h (some p) h=some p := by simp
      rw [receiver_score_some M _ h p hh]
      exact H.le
    · unfold receiver_score
      rw [Function.update_of_ne hk]
  · have he : (da_step M s p h).held=s.held := by simp [da_step,H]
    rw [he]

theorem da_step_preserves {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (p:P) (h:H)
    (hs:da_invariant M s) (hl:da_legal M s p h) :
    da_invariant M (da_step M s p h) := by
  obtain ⟨hm,ht,ha,hpre,hr⟩ := hs
  obtain ⟨hun,hallow,hnew,hfirst⟩ := hl
  have hne : s.held h≠some p := hun h
  have heq := receiver_current_or_score_ne M s.held hm p h hallow hne
  by_cases H:receiver_score M s.held h<M.hRank h p
  · have hstep : (da_step M s p h).held=Function.update s.held h (some p) := by simp [da_step,H]
    have htr : (da_step M s p h).tried=insert (p,h) s.tried := rfl
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    · intro k q hk
      rw [hstep] at hk
      by_cases he:k=h
      · subst k
        simp at hk
        simpa [←hk] using hallow
      · rw [Function.update_of_ne he] at hk
        exact hm.1 k q hk
    · intro q k k' hk hk'
      rw [hstep] at hk hk'
      by_cases he:k=h <;> by_cases he':k'=h
      · exact he.trans he'.symm
      · subst k
        simp at hk
        rw [Function.update_of_ne he'] at hk'
        exact False.elim (hun k' (hk ▸ hk'))
      · subst k'
        simp at hk'
        rw [Function.update_of_ne he] at hk
        exact False.elim (hun k (hk' ▸ hk))
      · rw [Function.update_of_ne he] at hk
        rw [Function.update_of_ne he'] at hk'
        exact hm.2 q k k' hk hk'
    · intro q k hk
      rw [hstep] at hk
      rw [htr]
      by_cases he:k=h
      · subst k
        simp at hk
        simp [←hk]
      · rw [Function.update_of_ne he] at hk
        exact Finset.mem_insert_of_mem (ht q k hk)
    · intro q k hk
      rw [htr,Finset.mem_insert,Prod.mk.injEq] at hk
      rcases hk with ⟨rfl,rfl⟩|hk
      · exact hallow
      · exact ha q k hk
    · intro q k hk k' hk' hrank
      rw [htr,Finset.mem_insert,Prod.mk.injEq] at hk ⊢
      rcases hk with ⟨rfl,rfl⟩|hk
      · right
        by_contra hn
        exact (not_le_of_gt hrank) (hfirst k' hk' hn)
      · exact Or.inr (hpre q k hk k' hk' hrank)
    · intro q k hk hnot
      rw [htr,Finset.mem_insert,Prod.mk.injEq] at hk
      rcases hk with ⟨rfl,rfl⟩|hk
      · exfalso
        apply hnot
        simp [hstep]
      · by_cases hold:s.held k=some q
        · by_cases he:k=h
          · subst k
            have hq : receiver_score M s.held h=M.hRank h q := receiver_score_some M s.held h q hold
            have hnew' : receiver_score M (da_step M s p h).held h=M.hRank h p := by simp [hstep,receiver_score]
            rw [hnew',←hq]
            exact H
          · exfalso
            apply hnot
            simpa [hstep,Function.update_of_ne he] using hold
        · exact (hr q k hk hold).trans_le (da_step_score_mono M s p h k)
  · have hstep : (da_step M s p h).held=s.held := by simp [da_step,H]
    have htr : (da_step M s p h).tried=insert (p,h) s.tried := rfl
    refine ⟨by rw [hstep]; exact hm,?_,?_,?_,?_⟩
    · intro q k hk
      rw [hstep] at hk
      rw [htr]
      exact Finset.mem_insert_of_mem (ht q k hk)
    · intro q k hk
      rw [htr,Finset.mem_insert,Prod.mk.injEq] at hk
      rcases hk with ⟨rfl,rfl⟩|hk
      · exact hallow
      · exact ha q k hk
    · intro q k hk k' hk' hrank
      rw [htr,Finset.mem_insert,Prod.mk.injEq] at hk ⊢
      rcases hk with ⟨rfl,rfl⟩|hk
      · right
        by_contra hn
        exact (not_le_of_gt hrank) (hfirst k' hk' hn)
      · exact Or.inr (hpre q k hk k' hk' hrank)
    · intro q k hk hnot
      rw [hstep] at hnot ⊢
      rw [htr,Finset.mem_insert,Prod.mk.injEq] at hk
      rcases hk with ⟨rfl,rfl⟩|hk
      · exact lt_of_le_of_ne (le_of_not_gt H) (Ne.symm heq)
      · exact hr q k hk hnot


inductive DARun {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) : ℕ→DAState P H→Prop
  | initial : DARun M 0 (da_initial P H)
  | next {k:ℕ} {s:DAState P H} (p:P) (h:H) :
      DARun M k s→da_legal M s p h→DARun M (k+1) (da_step M s p h)

theorem da_run_invariant {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) {k:ℕ} {s:DAState P H} (hr:DARun M k s) :
    da_invariant M s := by
  induction hr with
  | initial => exact da_initial_invariant M
  | next p h _ hl hi => exact da_step_preserves M _ p h hi hl

theorem da_run_exact_count {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) {k:ℕ} {s:DAState P H} (hr:DARun M k s) : s.tried.card=k := by
  induction hr with
  | initial => rfl
  | @next k s p h _ hl hi =>
    change (insert (p,h) s.tried).card=k+1
    rw [Finset.card_insert_of_notMem hl.2.2.1,hi]

def acceptable_edge_set {P H:Type*} [Fintype P] [Fintype H] (M:StrictMarket P H) :
    Finset (P×H) := Finset.univ.filter fun e=>M.allowed e.1 e.2=true

theorem da_invariant_tried_subset {P H:Type*} [Fintype P] [Fintype H]
    (M:StrictMarket P H) (s:DAState P H) (hs:da_invariant M s) :
    s.tried⊆acceptable_edge_set M := by
  rintro ⟨p,h⟩ he
  simp [acceptable_edge_set,hs.2.2.1 p h he]

theorem da_run_bound {P H:Type*} [Fintype P] [Fintype H] [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) {k:ℕ} {s:DAState P H} (hr:DARun M k s) :
    k≤(acceptable_edge_set M).card := by
  rw [←da_run_exact_count M hr]
  exact Finset.card_le_card (da_invariant_tried_subset M s (da_run_invariant M hr))

def da_terminal {P H:Type*} (M:StrictMarket P H) (s:DAState P H) : Prop :=
  ∀ p,applicant_unheld s.held p→∀ h,M.allowed p h=true→(p,h)∈s.tried

theorem da_terminal_no_legal {P H:Type*} [Fintype H] [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) :
    da_terminal M s ↔ ¬∃ p h,da_legal M s p h := by
  constructor
  · intro ht
    rintro ⟨p,h,h⟩
    exact h.2.2.1 (ht p h.1 _ h.2.1)
  · intro H p hu h ha
    by_contra hn
    let options := Finset.univ.filter fun h'=>M.allowed p h'=true ∧ (p,h')∉s.tried
    have hnon:options.Nonempty := ⟨h,by simp [options,ha,hn]⟩
    obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image options (M.pRank p) hnon
    have hz': M.allowed p z=true ∧ (p,z)∉s.tried := by simpa [options] using hz
    refine H ⟨p,z,hu,hz'.1,hz'.2,?_⟩
    intro z' ha' hn'
    exact hmax z' (by simp [options,ha',hn'])

theorem da_terminal_is_stable {P H:Type*} (M:StrictMarket P H) (s:DAState P H)
    (hi:da_invariant M s) (ht:da_terminal M s) : stable_held_matching M s.held := by
  refine ⟨hi.1,?_⟩
  intro p h hblock
  obtain ⟨ha,hpref,hrec⟩ := hblock
  have hn : s.held h≠some p := by
    intro H
    exact (lt_irrefl _) (hpref h H)
  have htr : (p,h)∈s.tried := by
    by_cases hnone:applicant_unheld s.held p
    · exact ht p hnone h ha
    · have Hex : ∃ h',s.held h'=some p := by
        by_contra! H
        exact hnone H
      obtain ⟨h',hh'⟩ := Hex
      exact hi.2.2.2.1 p h' (hi.2.1 p h' hh') h ha (hpref h' hh')
  have H := hi.2.2.2.2 p h htr hn
  exact (not_lt_of_ge H.le) hrec

theorem da_terminal_exists_of_run {P H:Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (M:StrictMarket P H)
    {k:ℕ} {s:DAState P H} (hr:DARun M k s) :
    ∃ j≥k,∃ t, DARun M j t ∧ da_terminal M t := by
  have general : ∀ m:ℕ,∀ k s,(acceptable_edge_set M).card-k=m→DARun M k s→
      ∃ j≥k,∃ t,DARun M j t ∧ da_terminal M t := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k s hm hr
      by_cases ht:da_terminal M s
      · exact ⟨k,le_rfl,s,hr,ht⟩
      · have hex:∃ p h,da_legal M s p h := by
          by_contra hn
          exact ht ((da_terminal_no_legal M s).mpr hn)
        obtain ⟨p,h,hl⟩ := hex
        have hr' : DARun M (k+1) (da_step M s p h) := DARun.next p h hr hl
        have hb := da_run_bound M hr'
        have hd : (acceptable_edge_set M).card-(k+1)<m := by omega
        obtain ⟨j,hj,t,htRun,htTerm⟩ := ih _ hd (k+1) _ rfl hr'
        exact ⟨j,(Nat.le_succ k).trans hj,t,htRun,htTerm⟩
  exact general _ _ _ rfl hr

inductive DAContinuation {P H:Type*} [DecidableEq P] [DecidableEq H] (M:StrictMarket P H) :
    DAState P H→DAState P H→Prop
  | here (s:DAState P H) : DAContinuation M s s
  | next {s t:DAState P H} (p:P) (h:H) :
      da_legal M s p h→DAContinuation M (da_step M s p h) t→DAContinuation M s t

theorem da_continue_actual_run {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) {s t:DAState P H} (hc:DAContinuation M s t)
    {k:ℕ} (hr:DARun M k s) : ∃ j≥k,DARun M j t := by
  induction hc generalizing k with
  | here s => exact ⟨k,le_rfl,hr⟩
  | next p h hl _ ih =>
    obtain ⟨j,hj,hr'⟩ := ih (DARun.next p h hr hl)
    exact ⟨j,(Nat.le_succ k).trans hj,hr'⟩

theorem da_terminal_actual_extension {P H:Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (M:StrictMarket P H)
    {k:ℕ} {s:DAState P H} (hr:DARun M k s) :
    ∃ t,DAContinuation M s t ∧ da_terminal M t := by
  have general : ∀ m:ℕ,∀ k s,(acceptable_edge_set M).card-k=m→DARun M k s→
      ∃ t,DAContinuation M s t ∧ da_terminal M t := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k s hm hr
      by_cases ht:da_terminal M s
      · exact ⟨s,DAContinuation.here s,ht⟩
      · have hex:∃ p h,da_legal M s p h := by
          by_contra hn
          exact ht ((da_terminal_no_legal M s).mpr hn)
        obtain ⟨p,h,hl⟩ := hex
        have hr' : DARun M (k+1) (da_step M s p h) := DARun.next p h hr hl
        have hb:=da_run_bound M hr'
        have hd:(acceptable_edge_set M).card-(k+1)<m := by omega
        obtain ⟨t,hcont,hterm⟩ := ih _ hd (k+1) _ rfl hr'
        exact ⟨t,DAContinuation.next p h hl hcont,hterm⟩
  exact general _ _ _ rfl hr

/-- Math Workspace anchor: h-63ae2116fed89460 — deferred_acceptance_termination_stability. -/
theorem deferred_acceptance_termination_stability {P H:Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (M:StrictMarket P H) :
    (∀ k s,DARun M k s→k≤(acceptable_edge_set M).card) ∧
    (∃ k s,DARun M k s ∧ da_terminal M s ∧ stable_held_matching M s.held) ∧
    (∀ k s,DARun M k s→da_terminal M s→stable_held_matching M s.held) := by
  have stab : ∀ k s,DARun M k s→da_terminal M s→stable_held_matching M s.held :=
    fun _ s hr ht=>da_terminal_is_stable M s (da_run_invariant M hr) ht
  obtain ⟨k,_,s,hr,ht⟩ := da_terminal_exists_of_run M (DARun.initial (M:=M))
  exact ⟨fun _ _ hr'=>da_run_bound M hr',⟨k,s,hr,ht,stab k s hr ht⟩,stab⟩


def da_no_rejected_stable {P H:Type*} (ν:H→Option P) (s:DAState P H) : Prop :=
  ∀ p h,ν h=some p→(p,h)∈s.tried→s.held h=some p

theorem da_challenger_prefers_stable {P H:Type*} (M:StrictMarket P H) (s:DAState P H)
    (ν:H→Option P) (hstable:stable_held_matching M ν) (hnr:da_no_rejected_stable ν s)
    (p:P) (h:H) (hl:da_legal M s p h) (hne:ν h≠some p) :
    applicant_strictly_prefers M ν p h := by
  intro k hk
  have hallow:=hstable.1.1 k p hk
  rcases lt_trichotomy (M.pRank p k) (M.pRank p h) with hlt|he|hgt
  · exact hlt
  · have H:=M.pStrict p k h hallow hl.2.1 he
    exact False.elim (hne (H ▸ hk))
  · have ht:(p,k)∈s.tried := by
      by_contra hn
      exact (not_le_of_gt hgt) (hl.2.2.2 k hallow hn)
    exact False.elim (hl.1 k (hnr p k hk ht))

theorem da_incumbent_prefers_stable {P H:Type*} (M:StrictMarket P H) (s:DAState P H)
    (ν:H→Option P) (hstable:stable_held_matching M ν) (hi:da_invariant M s)
    (hnr:da_no_rejected_stable ν s) (p:P) (h:H)
    (hh:s.held h=some p) (hne:ν h≠some p) :
    applicant_strictly_prefers M ν p h := by
  intro k hk
  have hallow:=hstable.1.1 k p hk
  rcases lt_trichotomy (M.pRank p k) (M.pRank p h) with hlt|he|hgt
  · exact hlt
  · have H:=M.pStrict p k h hallow (hi.1.1 h p hh) he
    exact False.elim (hne (H ▸ hk))
  · have ht := hi.2.2.2.1 p h (hi.2.1 p h hh) k hallow hgt
    have hhold:=hnr p k hk ht
    have H:=hi.1.2 p k h hhold hh
    exact False.elim (hne (H ▸ hk))

theorem da_step_no_rejected_stable {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (ν:H→Option P)
    (hstable:stable_held_matching M ν) (hi:da_invariant M s) (hnr:da_no_rejected_stable ν s)
    (p:P) (h:H) (hl:da_legal M s p h) :
    da_no_rejected_stable ν (da_step M s p h) := by
  have htr : (da_step M s p h).tried=insert (p,h) s.tried := rfl
  have hne := receiver_current_or_score_ne M s.held hi.1 p h hl.2.1 (hl.1 h)
  by_cases H:receiver_score M s.held h<M.hRank h p
  · have hstep:(da_step M s p h).held=Function.update s.held h (some p) := by simp [da_step,H]
    intro q k hkν hk
    rw [htr,Finset.mem_insert,Prod.mk.injEq] at hk
    rw [hstep]
    rcases hk with ⟨rfl,rfl⟩|hk
    · simp
    · have hold:=hnr q k hkν hk
      by_cases he:k=h
      · subst k
        have Hq:receiver_score M s.held h=M.hRank h q := receiver_score_some M s.held h q hold
        rw [Hq] at H
        have hnq:q≠p := fun e=>lt_irrefl _ (e ▸ H)
        have hnν:ν h≠some p := by
          intro hh
          exact hnq (Option.some.inj (hkν.symm.trans hh))
        have hblock : blocking_edge M ν p h :=
          ⟨hl.2.1,da_challenger_prefers_stable M s ν hstable hnr p h hl hnν,
            by rw [receiver_score_some M ν h q hkν]; exact H⟩
        exact False.elim (hstable.2 p h hblock)
      · rw [Function.update_of_ne he]
        exact hold
  · have hstep:(da_step M s p h).held=s.held := by simp [da_step,H]
    intro q k hkν hk
    rw [htr,Finset.mem_insert,Prod.mk.injEq] at hk
    rw [hstep]
    rcases hk with ⟨hea,heb⟩|hk
    · subst q
      subst k
      have hgt : M.hRank h p<receiver_score M s.held h := lt_of_le_of_ne (le_of_not_gt H) (Ne.symm hne)
      cases hh:s.held h with
      | none =>
        have hz : receiver_score M s.held h=0 := by simp [receiver_score,hh]
        rw [hz] at hgt
        exact False.elim (Nat.not_lt_zero _ hgt)
      | some q =>
        have he:=receiver_score_some M s.held h q hh
        rw [he] at hgt
        have hpq:p≠q := fun e=>lt_irrefl _ (e ▸ hgt)
        have hnν:ν h≠some q := by
          intro hν
          exact hpq (Option.some.inj (hkν.symm.trans hν))
        have hblock : blocking_edge M ν q h :=
          ⟨hi.1.1 h q hh,da_incumbent_prefers_stable M s ν hstable hi hnr q h hh hnν,
            by rw [receiver_score_some M ν h p hkν]; exact hgt⟩
        exact False.elim (hstable.2 q h hblock)
    · exact hnr q k hkν hk

theorem da_run_no_rejected_stable {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (ν:H→Option P) (hstable:stable_held_matching M ν)
    {k:ℕ} {s:DAState P H} (hr:DARun M k s) : da_no_rejected_stable ν s := by
  induction hr with
  | initial => simp [da_no_rejected_stable,da_initial]
  | next p h hr hl ih =>
    exact da_step_no_rejected_stable M _ ν hstable (da_run_invariant M hr) ih p h hl

def applicant_weakly_better {P H:Type*} (M:StrictMarket P H) (u ν:H→Option P) : Prop :=
  ∀ p h,ν h=some p→∃ k,u k=some p ∧ M.pRank p h≤M.pRank p k

theorem da_terminal_applicant_optimal {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (ν:H→Option P) (hstable:stable_held_matching M ν)
    {k:ℕ} {s:DAState P H} (hr:DARun M k s) (ht:da_terminal M s) :
    applicant_weakly_better M s.held ν := by
  have hi := da_run_invariant M hr
  have hnr := da_run_no_rejected_stable M ν hstable hr
  intro p h hh
  have ha := hstable.1.1 h p hh
  by_cases hnone:applicant_unheld s.held p
  · exact ⟨h,hnr p h hh (ht p hnone h ha),le_rfl⟩
  · have hex:∃ k,s.held k=some p := by
      by_contra! H
      exact hnone H
    obtain ⟨z,hz⟩ := hex
    by_cases H:M.pRank p h≤M.pRank p z
    · exact ⟨z,hz,H⟩
    · have ht' := hi.2.2.2.1 p z (hi.2.1 p z hz) h ha (lt_of_not_ge H)
      exact ⟨h,hnr p h hh ht',le_rfl⟩

theorem mutual_applicant_dominance_eq {P H:Type*} (M:StrictMarket P H) (u ν:H→Option P)
    (hu:held_matching M u) (hν:held_matching M ν)
    (h₁:applicant_weakly_better M u ν) (h₂:applicant_weakly_better M ν u) : u=ν := by
  have aux : ∀ p h,u h=some p→ν h=some p := by
    intro p h hh
    obtain ⟨z,hz,hzrank⟩ := h₂ p h hh
    obtain ⟨w,hw,hwrank⟩ := h₁ p z hz
    have he:=hu.2 p w h hw hh
    subst w
    have H:=M.pStrict p h z (hu.1 h p hh) (hν.1 z p hz) (le_antisymm hzrank hwrank)
    exact H.symm ▸ hz
  funext h
  cases hh:u h with
  | some p => exact (aux p h hh).symm
  | none =>
    cases hh':ν h with
    | none => rfl
    | some p =>
      obtain ⟨z,hz,_⟩ := h₁ p h hh'
      have he:=hν.2 p z h (aux p z hz) hh'
      subst z
      rw [hh] at hz
      contradiction

theorem applicant_optimal_receiver_worst {P H:Type*} (M:StrictMarket P H)
    (u ν:H→Option P) (hu:held_matching M u) (hν:stable_held_matching M ν)
    (hbetter:applicant_weakly_better M u ν) : ∀ h,receiver_score M u h≤receiver_score M ν h := by
  intro h
  by_contra! H
  cases hh:u h with
  | none =>
    have hz : receiver_score M u h=0 := by simp [receiver_score,hh]
    rw [hz] at H
    exact Nat.not_lt_zero _ H
  | some p =>
    have huScore:=receiver_score_some M u h p hh
    rw [huScore] at H
    have hn:ν h≠some p := by
      intro hh'
      rw [receiver_score_some M ν h p hh'] at H
      exact (lt_irrefl _) H
    apply hν.2 p h
    refine ⟨hu.1 h p hh,?_,H⟩
    intro z hz
    obtain ⟨w,hw,hwrank⟩ := hbetter p z hz
    have he:=hu.2 p w h hw hh
    subst w
    have hne : M.pRank p z≠M.pRank p h := by
      intro H'
      have hzh := M.pStrict p z h (hν.1.1 z p hz) (hu.1 h p hh) H'
      exact hn (hzh ▸ hz)
    exact lt_of_le_of_ne hwrank hne

/-- Math Workspace anchor: h-dd195da39dbb84d2 — deferred_acceptance_side_optimality. -/
theorem deferred_acceptance_side_optimality {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) :
    (∀ k s,DARun M k s→da_terminal M s→∀ ν,stable_held_matching M ν→
      applicant_weakly_better M s.held ν ∧ ∀ h,receiver_score M s.held h≤receiver_score M ν h) ∧
    (∀ k₁ k₂ s₁ s₂,DARun M k₁ s₁→DARun M k₂ s₂→da_terminal M s₁→da_terminal M s₂→s₁.held=s₂.held) := by
  constructor
  · intro k s hr ht ν hs
    have HB:=da_terminal_applicant_optimal M ν hs hr ht
    exact ⟨HB,applicant_optimal_receiver_worst M s.held ν (da_run_invariant M hr).1 hs HB⟩
  · intro k₁ k₂ s₁ s₂ hr₁ hr₂ ht₁ ht₂
    have hi₁:=da_run_invariant M hr₁
    have hi₂:=da_run_invariant M hr₂
    have hs₁:=da_terminal_is_stable M s₁ hi₁ ht₁
    have hs₂:=da_terminal_is_stable M s₂ hi₂ ht₂
    exact mutual_applicant_dominance_eq M s₁.held s₂.held hi₁.1 hi₂.1
      (da_terminal_applicant_optimal M s₂.held hs₂ hr₁ ht₁)
      (da_terminal_applicant_optimal M s₁.held hs₁ hr₂ ht₂)


def reverse_strict_market {P H:Type*} (M:StrictMarket P H) : StrictMarket H P where
  allowed h p:=M.allowed p h
  pRank:=M.hRank
  hRank:=M.pRank
  pPositive:=fun h p=>M.hPositive p h
  hPositive:=fun h p=>M.pPositive p h
  pStrict:=fun h p p'=>M.hStrict p p' h
  hStrict:=fun h h' p=>M.pStrict p h h'

def two_market : StrictMarket (Fin 2) (Fin 2) where
  allowed _ _:=true
  pRank p h:=if p=h then 2 else 1
  hRank h p:=if p=h then 1 else 2
  pPositive:=by decide
  hPositive:=by decide
  pStrict:=by decide
  hStrict:=by decide

def two_identity_matching : Fin 2→Option (Fin 2) := fun h=>some h
def two_swap_matching : Fin 2→Option (Fin 2) := fun h=>some (1-h)

theorem two_market_stable_exact :
    ∀ u:Fin 2→Option (Fin 2), stable_held_matching two_market u ↔
      u=two_identity_matching ∨ u=two_swap_matching := by
  unfold stable_held_matching held_matching blocking_edge applicant_strictly_prefers
    receiver_score two_market two_identity_matching two_swap_matching
  decide

noncomputable def two_market_after_a : DAState (Fin 2) (Fin 2) :=
  da_step two_market (da_initial (Fin 2) (Fin 2)) 0 0
noncomputable def two_market_after_b : DAState (Fin 2) (Fin 2) :=
  da_step two_market two_market_after_a 1 1
noncomputable def two_market_reverse_after_x : DAState (Fin 2) (Fin 2) :=
  da_step (reverse_strict_market two_market) (da_initial (Fin 2) (Fin 2)) 0 1
noncomputable def two_market_reverse_after_y : DAState (Fin 2) (Fin 2) :=
  da_step (reverse_strict_market two_market) two_market_reverse_after_x 1 0

theorem two_market_run_forward : DARun two_market 2 two_market_after_b ∧
    da_terminal two_market two_market_after_b ∧ two_market_after_b.held=two_identity_matching := by
  have h1 : da_legal two_market (da_initial (Fin 2) (Fin 2)) 0 0 := by
    unfold da_legal applicant_unheld da_initial two_market
    decide
  have h2 : da_legal two_market two_market_after_a 1 1 := by
    unfold da_legal applicant_unheld two_market_after_a da_step da_initial receiver_score two_market
    decide
  refine ⟨DARun.next 1 1 (DARun.next 0 0 DARun.initial h1) h2,?_,?_⟩
  · unfold da_terminal applicant_unheld two_market_after_b two_market_after_a da_step da_initial receiver_score two_market
    decide
  · funext i
    fin_cases i <;> rfl

theorem two_market_run_reverse : DARun (reverse_strict_market two_market) 2 two_market_reverse_after_y ∧
    da_terminal (reverse_strict_market two_market) two_market_reverse_after_y ∧
    two_market_reverse_after_y.held=two_swap_matching := by
  have h1 : da_legal (reverse_strict_market two_market) (da_initial (Fin 2) (Fin 2)) 0 1 := by
    unfold da_legal applicant_unheld da_initial reverse_strict_market two_market
    decide
  have h2 : da_legal (reverse_strict_market two_market) two_market_reverse_after_x 1 0 := by
    unfold da_legal applicant_unheld two_market_reverse_after_x da_step da_initial receiver_score reverse_strict_market two_market
    decide
  refine ⟨DARun.next 1 0 (DARun.next 0 1 DARun.initial h1) h2,?_,?_⟩
  · unfold da_terminal applicant_unheld two_market_reverse_after_y two_market_reverse_after_x da_step da_initial receiver_score reverse_strict_market two_market
    decide
  · funext i
    fin_cases i <;> rfl

/-- Math Workspace anchor: h-d39f497ad68bfd1a — deferred_acceptance_exercise_14_1. -/
theorem deferred_acceptance_exercise_14_1 :
    (∀ u:Fin 2→Option (Fin 2),stable_held_matching two_market u ↔
      u=two_identity_matching ∨ u=two_swap_matching) ∧
    DARun two_market 2 two_market_after_b ∧ da_terminal two_market two_market_after_b ∧
    two_market_after_b.held=two_identity_matching ∧
    DARun (reverse_strict_market two_market) 2 two_market_reverse_after_y ∧
    da_terminal (reverse_strict_market two_market) two_market_reverse_after_y ∧
    (∀ p h:Fin 2,two_market_reverse_after_y.held p=some h ↔ two_swap_matching h=some p) := by
  refine ⟨two_market_stable_exact,two_market_run_forward.1,two_market_run_forward.2.1,
    two_market_run_forward.2.2,two_market_run_reverse.1,two_market_run_reverse.2.1,?_⟩
  rw [two_market_run_reverse.2.2]
  unfold two_swap_matching
  decide

def sparse_market : StrictMarket (Fin 3) (Fin 2) where
  allowed p h:= (p=0 ∧ h=0) || (p=1 ∧ h=0) || (p=2 ∧ h=1)
  pRank _ _:=1
  hRank _ p:=if p=0 then 2 else 1
  pPositive:=by decide
  hPositive:=by decide
  pStrict:=by decide
  hStrict:=by decide

noncomputable def sparse_after_b : DAState (Fin 3) (Fin 2) :=
  da_step sparse_market (da_initial (Fin 3) (Fin 2)) 1 0
noncomputable def sparse_after_a : DAState (Fin 3) (Fin 2) :=
  da_step sparse_market sparse_after_b 0 0
noncomputable def sparse_after_c : DAState (Fin 3) (Fin 2) :=
  da_step sparse_market sparse_after_a 2 1

def sparse_matching : Fin 2→Option (Fin 3) := fun h=>if h=0 then some 0 else some 2

theorem sparse_actual_run : DARun sparse_market 3 sparse_after_c ∧
    da_terminal sparse_market sparse_after_c ∧ sparse_after_b.held 0=some 1 ∧
    sparse_after_a.held 0=some 0 ∧ sparse_after_c.held=sparse_matching ∧
    applicant_unheld sparse_after_c.held 1 := by
  have h1 : da_legal sparse_market (da_initial (Fin 3) (Fin 2)) 1 0 := by
    unfold da_legal applicant_unheld da_initial sparse_market
    decide
  have h2 : da_legal sparse_market sparse_after_b 0 0 := by
    unfold da_legal applicant_unheld sparse_after_b da_step da_initial receiver_score sparse_market
    decide
  have h3 : da_legal sparse_market sparse_after_a 2 1 := by
    unfold da_legal applicant_unheld sparse_after_a sparse_after_b da_step da_initial receiver_score sparse_market
    decide
  refine ⟨DARun.next 2 1 (DARun.next 0 0 (DARun.next 1 0 DARun.initial h1) h2) h3,?_,rfl,rfl,?_,?_⟩
  · unfold da_terminal applicant_unheld sparse_after_c sparse_after_a sparse_after_b da_step da_initial receiver_score sparse_market
    decide
  · funext h
    fin_cases h <;> rfl
  · unfold applicant_unheld sparse_after_c sparse_after_a sparse_after_b da_step da_initial receiver_score sparse_market
    decide

theorem sparse_matching_unique :
    ∀ u:Fin 2→Option (Fin 3), stable_held_matching sparse_market u ↔ u=sparse_matching := by
  unfold stable_held_matching held_matching blocking_edge applicant_strictly_prefers
    receiver_score sparse_market sparse_matching
  decide

/-- Math Workspace anchor: h-c4919d4aaa630fb8 — deferred_acceptance_exercise_14_2. -/
theorem deferred_acceptance_exercise_14_2 :
    DARun sparse_market 3 sparse_after_c ∧ da_terminal sparse_market sparse_after_c ∧
    sparse_after_b.held 0=some 1 ∧ sparse_after_a.held 0=some 0 ∧
    sparse_after_c.held=sparse_matching ∧ applicant_unheld sparse_after_c.held 1 ∧
    (∀ u:Fin 2→Option (Fin 3), stable_held_matching sparse_market u ↔ u=sparse_matching) :=
  ⟨sparse_actual_run.1,sparse_actual_run.2.1,sparse_actual_run.2.2.1,sparse_actual_run.2.2.2.1,
    sparse_actual_run.2.2.2.2.1,sparse_actual_run.2.2.2.2.2,sparse_matching_unique⟩

def competing_market : StrictMarket (Fin 2) (Fin 2) where
  allowed _ _:=true
  pRank _ h:=if h=0 then 2 else 1
  hRank h p:=if p=h then 1 else 2
  pPositive:=by decide
  hPositive:=by decide
  pStrict:=by decide
  hStrict:=by decide

noncomputable def competing_after_a : DAState (Fin 2) (Fin 2) :=
  da_step competing_market (da_initial (Fin 2) (Fin 2)) 0 0
noncomputable def competing_after_b : DAState (Fin 2) (Fin 2) :=
  da_step competing_market competing_after_a 1 0
noncomputable def competing_after_y : DAState (Fin 2) (Fin 2) :=
  da_step competing_market competing_after_b 0 1

theorem competing_actual_run : DARun competing_market 3 competing_after_y ∧
    da_terminal competing_market competing_after_y ∧ competing_after_a.held 0=some 0 ∧
    competing_after_b.held 0=some 1 ∧ competing_after_y.held=two_swap_matching := by
  have h1 : da_legal competing_market (da_initial (Fin 2) (Fin 2)) 0 0 := by
    unfold da_legal applicant_unheld da_initial competing_market
    decide
  have h2 : da_legal competing_market competing_after_a 1 0 := by
    unfold da_legal applicant_unheld competing_after_a da_step da_initial receiver_score competing_market
    decide
  have h3 : da_legal competing_market competing_after_b 0 1 := by
    unfold da_legal applicant_unheld competing_after_b competing_after_a da_step da_initial receiver_score competing_market
    decide
  refine ⟨DARun.next 0 1 (DARun.next 1 0 (DARun.next 0 0 DARun.initial h1) h2) h3,?_,rfl,rfl,?_⟩
  · unfold da_terminal applicant_unheld competing_after_y competing_after_b competing_after_a da_step da_initial receiver_score competing_market
    decide
  · funext h
    fin_cases h <;> rfl

def irrevocable_first_choice {P H:Type*} (M:StrictMarket P H) (u:H→Option P) (p:P) (h:H) : Prop :=
  applicant_unheld u p ∧ u h=none ∧ M.allowed p h=true ∧
  ∀ k,u k=none→M.allowed p k=true→M.pRank p k≤M.pRank p h

def competing_fcfs_after_a : Fin 2→Option (Fin 2) :=
  Function.update (fun _=>none) 0 (some 0)

theorem competing_irrevocable_run :
    irrevocable_first_choice competing_market (fun _=>none) 0 0 ∧
    irrevocable_first_choice competing_market competing_fcfs_after_a 1 1 ∧
    Function.update competing_fcfs_after_a 1 (some 1)=two_identity_matching := by
  refine ⟨?_,?_,?_⟩
  · unfold irrevocable_first_choice applicant_unheld competing_market
    decide
  · unfold irrevocable_first_choice applicant_unheld competing_fcfs_after_a competing_market
    decide
  · funext h
    fin_cases h <;> rfl

/-- Math Workspace anchor: h-dac9910426e2ca57 — deferred_acceptance_exercise_14_5. -/
theorem deferred_acceptance_exercise_14_5 :
    held_matching competing_market two_identity_matching ∧
    (∀ h:Fin 2,competing_market.allowed 0 h=true→
      competing_market.pRank 0 h≤competing_market.pRank 0 0) ∧
    two_identity_matching 0=some 0 ∧ two_identity_matching 1=some 1 ∧
    blocking_edge competing_market two_identity_matching 1 0 ∧
    ¬stable_held_matching competing_market two_identity_matching ∧
    DARun competing_market 3 competing_after_y ∧ da_terminal competing_market competing_after_y ∧
    competing_after_a.held 0=some 0 ∧ competing_after_b.held 0=some 1 ∧
    competing_after_y.held=two_swap_matching ∧ stable_held_matching competing_market competing_after_y.held := by
  have hb : blocking_edge competing_market two_identity_matching 1 0 := by
    unfold blocking_edge applicant_strictly_prefers receiver_score competing_market two_identity_matching
    decide
  have hm : held_matching competing_market two_identity_matching := by
    unfold held_matching competing_market two_identity_matching
    decide
  have htop : ∀ h:Fin 2,competing_market.allowed 0 h=true→
      competing_market.pRank 0 h≤competing_market.pRank 0 0 := by
    unfold competing_market
    decide
  obtain ⟨hr,ht,ha,hb',he⟩ := competing_actual_run
  exact ⟨hm,htop,rfl,rfl,hb,fun h=>h.2 1 0 hb,hr,ht,ha,hb',he,
    da_terminal_is_stable competing_market _ (da_run_invariant competing_market hr) ht⟩


def da_batch_legal {P H:Type*} (M:StrictMarket P H) (s:DAState P H) (todo:List (P×H)) : Prop :=
    (todo.map Prod.fst).Nodup ∧ ∀ e∈todo,da_legal M s e.1 e.2

noncomputable def da_batch {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) : List (P×H)→DAState P H
  | []=>s
  | (p,h)::todo=>da_batch M (da_step M s p h) todo

theorem da_legal_preserved_other {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (p q:P) (h k:H)
    (hne:q≠p) (hl:da_legal M s q k) : da_legal M (da_step M s p h) q k := by
  obtain ⟨hun,ha,hn,hbest⟩ := hl
  refine ⟨?_,ha,?_,?_⟩
  · intro z
    by_cases H:receiver_score M s.held h<M.hRank h p
    · have he : (da_step M s p h).held=Function.update s.held h (some p) := by simp [da_step,H]
      rw [he]
      by_cases hz:z=h
      · subst z; simpa using Ne.symm hne
      · rw [Function.update_of_ne hz]
        exact hun z
    · have he : (da_step M s p h).held=s.held := by simp [da_step,H]
      rw [he]
      exact hun z
  · change (q,k)∉insert (p,h) s.tried
    simp [hne,hn]
  · intro z hz hnot
    exact hbest z hz (fun hh=>hnot (Finset.mem_insert_of_mem hh))

theorem da_batch_tail_legal {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (p:P) (h:H) (todo:List (P×H))
    (hb:da_batch_legal M s ((p,h)::todo)) :
    da_legal M s p h ∧ da_batch_legal M (da_step M s p h) todo := by
  have hnd := List.nodup_cons.mp (show (p::todo.map Prod.fst).Nodup from hb.1)
  refine ⟨hb.2 (p,h) (by simp),hnd.2,?_⟩
  rintro ⟨q,k⟩ he
  have hne:q≠p := by
    intro hh
    subst q
    exact hnd.1 (List.mem_map.mpr ⟨(p,k),he,rfl⟩)
  exact da_legal_preserved_other M s p q h k hne (hb.2 (q,k) (List.mem_cons_of_mem _ he))

theorem da_batch_serializes {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (todo:List (P×H)) (s:DAState P H) (k:ℕ)
    (hr:DARun M k s) (hb:da_batch_legal M s todo) :
    DARun M (k+todo.length) (da_batch M s todo) := by
  induction todo generalizing s k with
  | nil => simpa [da_batch] using hr
  | cons e es ih =>
    obtain ⟨p,h⟩ := e
    obtain ⟨hl,ht⟩ := da_batch_tail_legal M s p h es hb
    have H := ih (da_step M s p h) (k+1) (DARun.next p h hr hl) ht
    simpa [da_batch,Nat.add_assoc,Nat.add_comm 1] using H

theorem da_batch_tried_union {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (todo:List (P×H)) (s:DAState P H) :
    (da_batch M s todo).tried=s.tried∪todo.toFinset := by
  induction todo generalizing s with
  | nil => simp [da_batch]
  | cons e es ih =>
    obtain ⟨p,h⟩ := e
    rw [da_batch,ih]
    change insert (p,h) s.tried ∪ es.toFinset=s.tried∪((p,h)::es).toFinset
    rw [List.toFinset_cons]
    ext z
    simp

def simultaneous_receiver_winner {P H:Type*} (M:StrictMarket P H)
    (s:DAState P H) (todo:List (P×H)) (u:H→Option P) (h:H) : Prop :=
    (u h=s.held h ∨ ∃ p,(p,h)∈todo ∧ u h=some p) ∧
    receiver_score M s.held h≤receiver_score M u h ∧
    ∀ p,(p,h)∈todo→M.hRank h p≤receiver_score M u h

theorem da_step_candidate_bound {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (p:P) (h:H) :
    M.hRank h p≤receiver_score M (da_step M s p h).held h := by
  by_cases H:receiver_score M s.held h<M.hRank h p
  · have he : (da_step M s p h).held h=some p := by simp [da_step,H]
    rw [receiver_score_some M _ h p he]
  · simp [da_step,H]
    exact le_of_not_gt H

theorem da_step_winner_membership {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (p:P) (h k:H) :
    (da_step M s p h).held k=s.held k ∨
      (k=h ∧ (da_step M s p h).held k=some p) := by
  by_cases H:receiver_score M s.held h<M.hRank h p
  · by_cases hk:k=h
    · right
      subst k
      simp [da_step,H]
    · left
      simp [da_step,H,Function.update_of_ne hk]
  · left
    simp [da_step,H]

theorem da_batch_winner {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (todo:List (P×H)) (s:DAState P H) (h:H) :
    simultaneous_receiver_winner M s todo (da_batch M s todo).held h := by
  induction todo generalizing s with
  | nil => simp [simultaneous_receiver_winner,da_batch]
  | cons e es ih =>
    obtain ⟨p,k⟩ := e
    let t:=da_step M s p k
    obtain ⟨hm,ho,hall⟩ := ih t
    change simultaneous_receiver_winner M s ((p,k)::es) (da_batch M t es).held h
    refine ⟨?_,(da_step_score_mono M s p k h).trans ho,?_⟩
    · rcases hm with hm|⟨q,hq,he⟩
      · have HH:=da_step_winner_membership M s p k h
        rcases HH with he|⟨he1,he2⟩
        · exact Or.inl (hm.trans he)
        · refine Or.inr ⟨p,?_,hm.trans he2⟩
          simp [he1]
      · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,he⟩
    · intro q hq
      rcases List.mem_cons.mp hq with hh|hh
      · obtain ⟨e₁,e₂⟩ := Prod.mk.inj hh
        subst q
        subst h
        exact (da_step_candidate_bound M s p k).trans ho
      · exact hall q hh

theorem receiver_score_injective_on_allowed {P H:Type*}
    (M:StrictMarket P H) (h:H) (u v:Option P)
    (hu:∀ p,u=some p→M.allowed p h=true) (hv:∀ p,v=some p→M.allowed p h=true)
    (he:u.elim 0 (M.hRank h)=v.elim 0 (M.hRank h)) : u=v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some p =>
      change 0=M.hRank h p at he
      exact False.elim ((M.hPositive p h (hv p rfl)).ne' he.symm)
  | some p =>
    cases v with
    | none =>
      change M.hRank h p=0 at he
      exact False.elim ((M.hPositive p h (hu p rfl)).ne' he)
    | some q =>
      change M.hRank h p=M.hRank h q at he
      rw [M.hStrict p q h (hu p rfl) (hv q rfl) he]

theorem simultaneous_winners_unique {P H:Type*} (M:StrictMarket P H) (s:DAState P H)
    (todo:List (P×H)) (hs:held_matching M s.held)
    (hb:∀ e∈todo,M.allowed e.1 e.2=true) (u v:H→Option P) (h:H)
    (hu:simultaneous_receiver_winner M s todo u h)
    (hv:simultaneous_receiver_winner M s todo v h) : u h=v h := by
  have allowed (f:H→Option P) (hf:simultaneous_receiver_winner M s todo f h) :
      ∀ p,f h=some p→M.allowed p h=true := by
    intro p hp
    rcases hf.1 with he|⟨q,hq,hq'⟩
    · exact hs.1 h p (he.symm.trans hp)
    · have he':p=q := Option.some.inj (hp.symm.trans hq')
      exact he'.symm ▸ hb (q,h) hq
  have le (f g:H→Option P) (hf:simultaneous_receiver_winner M s todo f h)
      (hg:simultaneous_receiver_winner M s todo g h) : receiver_score M f h≤receiver_score M g h := by
    rcases hf.1 with he|⟨p,hp,hh⟩
    · unfold receiver_score
      rw [he]
      exact hg.2.1
    · rw [receiver_score_some M f h p hh]
      exact hg.2.2 p hp
  exact receiver_score_injective_on_allowed M h (u h) (v h) (allowed u hu) (allowed v hv)
    (le_antisymm (le u v hu hv) (le v u hv hu))

def da_parallel_round {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (todo:List (P×H)) (t:DAState P H) : Prop :=
  da_batch_legal M s todo ∧
  (∀ p h,applicant_unheld s.held p→M.allowed p h=true→(p,h)∉s.tried→
    ∃ k,(p,k)∈todo) ∧
  t.tried=s.tried∪todo.toFinset ∧
  ∀ h,simultaneous_receiver_winner M s todo t.held h

theorem da_parallel_round_serializes {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s t:DAState P H) (todo:List (P×H)) (k:ℕ)
    (hr:DARun M k s) (hp:da_parallel_round M s todo t) :
    t=da_batch M s todo ∧ DARun M (k+todo.length) t := by
  have hi:=da_run_invariant M hr
  have ha:∀ e∈todo,M.allowed e.1 e.2=true := fun e he=>(hp.1.2 e he).2.1
  have he : t.held=(da_batch M s todo).held := by
    funext h
    exact simultaneous_winners_unique M s todo hi.1 ha _ _ h (hp.2.2.2 h)
      (da_batch_winner M todo s h)
  have htr : t.tried=(da_batch M s todo).tried := hp.2.2.1.trans (da_batch_tried_union M todo s).symm
  have hstate : t=da_batch M s todo := by
    cases t
    cases hBatch:da_batch M s todo
    simp_all
  exact ⟨hstate,hstate.symm ▸ da_batch_serializes M todo s k hr hp.1⟩

inductive DAParallelRun {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) : DAState P H→Prop
  | initial : DAParallelRun M (da_initial P H)
  | next {s t:DAState P H} {todo:List (P×H)} :
      DAParallelRun M s→da_parallel_round M s todo t→DAParallelRun M t

theorem da_parallel_run_serializable {P H:Type*} [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) {s:DAState P H} (hp:DAParallelRun M s) : ∃ k,DARun M k s := by
  induction hp with
  | initial => exact ⟨0,DARun.initial⟩
  | next _ h ih =>
    obtain ⟨k,hr⟩ := ih
    exact ⟨_,(da_parallel_round_serializes M _ _ _ k hr h).2⟩

theorem da_applicant_top_exists {P H:Type*} [Fintype H] [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) (s:DAState P H) (p:P) (h:H)
    (hu:applicant_unheld s.held p) (ha:M.allowed p h=true) (hn:(p,h)∉s.tried) :
    ∃ z,da_legal M s p z := by
  let choices:=Finset.univ.filter fun k=>M.allowed p k=true ∧ (p,k)∉s.tried
  have hnon:choices.Nonempty := ⟨h,by simp [choices,ha,hn]⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image choices (M.pRank p) hnon
  have hz':M.allowed p z=true ∧ (p,z)∉s.tried := by simpa [choices] using hz
  exact ⟨z,hu,hz'.1,hz'.2,fun w hw hw'=>hmax w (by simp [choices,hw,hw'])⟩

theorem da_parallel_round_exists {P H:Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (M:StrictMarket P H) (s:DAState P H) :
    ∃ todo,da_parallel_round M s todo (da_batch M s todo) := by
  classical
  let fs : Finset P := Finset.univ.filter fun p=>∃ h,da_legal M s p h
  have ha (p:{p // p∈fs}) : ∃ h,da_legal M s p.1 h := by
    exact (Finset.mem_filter.mp p.2).2
  let top (p:{p // p∈fs}) : H := Classical.choose (ha p)
  have htop (p:{p // p∈fs}) : da_legal M s p.1 (top p) := Classical.choose_spec (ha p)
  let todo := fs.attach.toList.map fun p=>(p.1,top p)
  have hn:(todo.map Prod.fst).Nodup := by
    unfold todo
    rw [List.map_map]
    exact (Finset.nodup_toList _).map Subtype.val_injective
  have hlegal : ∀ e∈todo,da_legal M s e.1 e.2 := by
    intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact htop p
  have hcomplete : ∀ p h,applicant_unheld s.held p→M.allowed p h=true→(p,h)∉s.tried→
       ∃ k,(p,k)∈todo := by
    intro p h hu hh hn'
    have hp : p∈fs := by simp [fs,da_applicant_top_exists M s p h hu hh hn']
    let pp : {p // p∈fs}:=⟨p,hp⟩
    exact ⟨top pp,List.mem_map.mpr ⟨pp,by simp,rfl⟩⟩
  exact ⟨todo,⟨hn,hlegal⟩,hcomplete,da_batch_tried_union M todo s,da_batch_winner M todo s⟩

theorem da_parallel_nonempty_round {P H:Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (M:StrictMarket P H) (s:DAState P H)
    (hnt:¬da_terminal M s) :
    ∃ todo, todo≠[] ∧ da_parallel_round M s todo (da_batch M s todo) := by
  obtain ⟨todo,hp⟩ := da_parallel_round_exists M s
  refine ⟨todo,?_,hp⟩
  intro he
  subst todo
  apply hnt
  intro p hu h ha
  by_contra hn
  obtain ⟨k,hk⟩ := hp.2.1 p h hu ha hn
  exact List.not_mem_nil hk

theorem da_parallel_terminal_exists_from {P H:Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (M:StrictMarket P H) (s:DAState P H) (hp:DAParallelRun M s) :
    ∃ t,DAParallelRun M t∧da_terminal M t := by
  have general:∀ m:ℕ,∀ s,(acceptable_edge_set M).card-s.tried.card=m→DAParallelRun M s→
      ∃ t,DAParallelRun M t∧da_terminal M t := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hm hr
      by_cases ht:da_terminal M s
      · exact ⟨s,hr,ht⟩
      · obtain ⟨todo,hne,htodo⟩ := da_parallel_nonempty_round M s ht
        have hr': DAParallelRun M (da_batch M s todo) := DAParallelRun.next hr htodo
        obtain ⟨k,hsRun⟩ := da_parallel_run_serializable M hr
        have hsRun': DARun M (k+todo.length) (da_batch M s todo) :=
          (da_parallel_round_serializes M s _ todo k hsRun htodo).2
        have hc:=da_run_exact_count M hsRun
        have hc':=da_run_exact_count M hsRun'
        have hb:=da_run_bound M hsRun'
        have hlen:0<todo.length := List.length_pos_iff.mpr hne
        have hd:(acceptable_edge_set M).card-(da_batch M s todo).tried.card<m := by omega
        exact ih _ hd _ rfl hr'
  exact general _ _ rfl hp

/-- Math Workspace anchor: h-8fd103cfc0b76389 — deferred_acceptance_exercise_14_3. -/
theorem deferred_acceptance_exercise_14_3 {P H:Type*} [Fintype P] [Fintype H] [DecidableEq P] [DecidableEq H]
    (M:StrictMarket P H) :
    (∀ k s t todo,DARun M k s→da_parallel_round M s todo t→
      t=da_batch M s todo ∧ DARun M (k+todo.length) t) ∧
    (∃ t,DAParallelRun M t ∧ da_terminal M t) ∧
    (∀ k s t,DARun M k s→da_terminal M s→DAParallelRun M t→da_terminal M t→s.held=t.held) := by
  refine ⟨fun k s t todo hr hp=>da_parallel_round_serializes M s t todo k hr hp,
    da_parallel_terminal_exists_from M _ DAParallelRun.initial,?_⟩
  intro k s t hr ht hp ht'
  obtain ⟨j,hr'⟩ := da_parallel_run_serializable M hp
  exact (deferred_acceptance_side_optimality M).2 k j s t hr hr' ht ht'

end MathLibrary.MathematicalEconomics
