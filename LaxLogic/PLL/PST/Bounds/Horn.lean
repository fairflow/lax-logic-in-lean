import LaxLogic.PLL.PST.Bounds.Cells

/-!
# PST, stage 5, task 6: intensional completeness on the fragment `horn Ps Q` (B4)

2026-12-19.  `hornComplete`: for `◯P₁ ↠ … ↠ ◯Pₙ ↠ ◯Q` (lists of atoms read
as conjunctions, the `Pᵢ` pairwise distinct) and every uniformly valid bound
`c`, a `BND` derivation whose extracted bound is `⊑ c`.

The derivation: after the implications, for each `q ∈ Q` a *race* over all
hypotheses `◯Pᵢ` with `q ∈ Pᵢ` (each: eliminate `◯Pᵢ`, project `q`,
introduce `◯`), then a *join* over `Q`.  Its delay is
`max_{q ∈ Q} min_{i : q ∈ Pᵢ} sᵢ`.  Below every valid bound (`horn_sem`): if
the delay `m` of `c` is below every `sᵢ` with `q ∈ Pᵢ`, the execution with
`q` from `m + 1` and every other signal constantly true satisfies the
hypotheses and not the conclusion.
-/

open PLLFormula

namespace PLLND.PST.Bounds
open PLLND.Circuits

/-! ## Contexts, environments and the application of a bound -/

/-- The context after the implications of `hornF Ps`, on top of `Γ`. -/
def envCtx : List (List String) → List PLLFormula → List PLLFormula
  | [], Γ => Γ
  | P :: Ps, Γ => envCtx Ps (.somehow (conjA P) :: Γ)

def impIntros {C : PLLFormula} :
    (Ps : List (List String)) → (Γ : List PLLFormula) → BND (envCtx Ps Γ) C → BND Γ (hornF Ps C)
  | [], _, d => d
  | P :: Ps, Γ, d => .impIntro (impIntros Ps (.somehow (conjA P) :: Γ) d)

/-- The part of an environment that belongs to `Γ`. -/
def base : (Ps : List (List String)) → (Γ : List PLLFormula) → Env (envCtx Ps Γ) → Env Γ
  | [], _, e => e
  | P :: Ps, Γ, e => (base Ps (.somehow (conjA P) :: Γ) e).2

/-- A bound of `hornF Ps C` applied to the bounds the environment holds. -/
def capp {C : PLLFormula} : (Ps : List (List String)) → (Γ : List PLLFormula) →
    LSol (hornF Ps C) → Env (envCtx Ps Γ) → LSol C
  | [], _, c, _ => c
  | P :: Ps, Γ, c, e =>
      capp Ps (.somehow (conjA P) :: Γ) (c (base Ps (.somehow (conjA P) :: Γ) e).1) e

def dfltEnv : (Γ : List PLLFormula) → Env Γ
  | [] => ()
  | φ :: Γ => (dflt φ, dfltEnv Γ)

theorem le_impIntros {C : PLLFormula} : ∀ (Ps : List (List String)) (Γ : List PLLFormula)
    (core : BND (envCtx Ps Γ) C) (e₀ : Env Γ) (c : LSol (hornF Ps C)),
    (∀ e : Env (envCtx Ps Γ), base Ps Γ e = e₀ → Le C (bext core e) (capp Ps Γ c e)) →
      Le (hornF Ps C) (bext (impIntros Ps Γ core) e₀) c
  | [], _, _, e₀, _, H => H e₀ rfl
  | P :: Ps, Γ, core, e₀, c, H => fun x =>
      le_impIntros Ps _ core (x, e₀) (c x) fun e he => by
        have h1 : base (P :: Ps) Γ e = e₀ := by
          show (base Ps _ e).2 = e₀
          rw [he]
        have := H e h1
        have h2 : capp (P :: Ps) Γ c e = capp Ps _ (c x) e := by
          show capp Ps _ (c (base Ps _ e).1) e = _
          rw [he]
        rwa [h2] at this

theorem holds_base {S : Type} {lit : Reading S} : ∀ (Ps : List (List String))
    (Γ : List PLLFormula) (e : Env (envCtx Ps Γ)) (V : Exec S),
    Holds lit (envCtx Ps Γ) e V → Holds lit Γ (base Ps Γ e) V
  | [], _, _, _, h => h
  | _ :: Ps, _, e, V, h => (holds_base Ps _ e V h).2

theorem holds_capp {S : Type} {lit : Reading S} {C : PLLFormula} : ∀ (Ps : List (List String))
    (Γ : List PLLFormula) (c : LSol (hornF Ps C)) (e : Env (envCtx Ps Γ)) (V : Exec S),
    LSolves lit (hornF Ps C) c V → Holds lit (envCtx Ps Γ) e V → LSolves lit C (capp Ps Γ c e) V
  | [], _, _, _, _, hc, _ => hc
  | _ :: Ps, _, _, e, V, hc, hH =>
      holds_capp Ps _ _ e V (hc 0 _ (holds_base Ps _ e V hH).1) hH

/-! ## Conjunctions of atoms -/

theorem lsolves_conjA {S : Type} {lit : Reading S} : ∀ (P : List String) (b : LSol (conjA P))
    (W : Exec S), LSolves lit (conjA P) b W ↔ ∀ r ∈ P, ∀ y, W (lit r).1 y = (lit r).2
  | [], b, W => by
      show (∀ t d, LSolves lit .falsePLL d (shift W t) → LSolves lit .falsePLL (b d) (shift W t)) ↔ _
      exact ⟨fun _ r hr => absurd hr List.not_mem_nil, fun _ _ _ h => h⟩
  | [q], b, W => by
      show (∀ y, W (lit q).1 y = (lit q).2) ↔ _
      simp
  | q :: r :: rs, b, W => by
      show (∀ y, W (lit q).1 y = (lit q).2) ∧ LSolves lit (conjA (r :: rs)) b.2 W ↔ _
      rw [lsolves_conjA (r :: rs)]
      simp

theorem le_conjA : ∀ (Q : List String) (a b : LSol (conjA Q)), Le (conjA Q) a b
  | [], _, _ => fun _ => trivial
  | [_], _, _ => trivial
  | _ :: r :: rs, _, _ => ⟨trivial, le_conjA (r :: rs) _ _⟩

theorem conjA_inj : ∀ {P P' : List String}, conjA P = conjA P' → P = P'
  | [], [], _ => rfl
  | [], [_], h => by simp [conjA, top] at h
  | [], _ :: _ :: _, h => by simp [conjA, top] at h
  | [_], [], h => by simp [conjA, top] at h
  | [_], [_], h => by simp only [conjA, PLLFormula.prop.injEq] at h; rw [h]
  | [_], _ :: _ :: _, h => by simp [conjA] at h
  | _ :: _ :: _, [], h => by simp [conjA, top] at h
  | _ :: _ :: _, [_], h => by simp [conjA] at h
  | _ :: _ :: _, _ :: _ :: _, h => by
      simp only [conjA, PLLFormula.and.injEq, PLLFormula.prop.injEq] at h
      rw [h.1, conjA_inj h.2]

theorem envCtx_eq : ∀ (Ps : List (List String)) (Γ : List PLLFormula),
    envCtx Ps Γ = (Ps.map fun P => PLLFormula.somehow (conjA P)).reverse ++ Γ
  | [], _ => rfl
  | P :: Ps, Γ => by
      rw [envCtx, envCtx_eq Ps]
      simp

theorem mem_envCtx {Ps : List (List String)} {φ : PLLFormula} :
    φ ∈ envCtx Ps [] ↔ ∃ P ∈ Ps, φ = .somehow (conjA P) := by
  rw [envCtx_eq]
  simp [eq_comm]

theorem nodup_envCtx {Ps : List (List String)} (hN : Ps.Nodup) : (envCtx Ps []).Nodup := by
  rw [envCtx_eq, List.append_nil, List.nodup_reverse]
  exact hN.map fun P P' h => conjA_inj (PLLFormula.somehow.inj h)

theorem holds_of_look {S : Type} {lit : Reading S} : ∀ (Γ : List PLLFormula), Γ.Nodup →
    ∀ (e : Env Γ) (V : Exec S), (∀ φ (h : φ ∈ Γ), LSolves lit φ (look Γ φ h e) V) →
      Holds lit Γ e V
  | [], _, _, _, _ => trivial
  | ψ :: Γ, hN, e, V, H => by
      refine ⟨?_, holds_of_look Γ (List.nodup_cons.1 hN).2 e.2 V fun φ h => ?_⟩
      · have := H ψ (List.mem_cons_self ..)
        unfold look at this
        rw [dif_pos rfl] at this
        exact this
      · have hne : ψ ≠ φ := fun he => (List.nodup_cons.1 hN).1 (he ▸ h)
        have := H φ (List.mem_cons_of_mem _ h)
        unfold look at this
        rwa [dif_neg hne] at this

/-! ## Below every valid bound -/

theorem horn_sem (Ps : List (List String)) (Q : List String) (hN : Ps.Nodup)
    (c : LSol (horn Ps Q)) (hc : UValid (horn Ps Q) c) (e : Env (envCtx Ps [])) (q : String)
    (hq : q ∈ Q) : ∃ P ∈ Ps, q ∈ P ∧ ∀ h : PLLFormula.somehow (conjA P) ∈ envCtx Ps [],
      (look _ _ h e).1 ≤ (capp (C := .somehow (conjA Q)) Ps [] c e).1 := by
  by_contra H
  push Not at H
  let m := (capp (C := .somehow (conjA Q)) Ps [] c e).1
  let V : Exec String := fun σ y => if σ = q then decide (m + 1 ≤ y) else true
  have hH : Holds pos (envCtx Ps []) e V := by
    refine holds_of_look _ (nodup_envCtx hN) e V fun φ hφ => ?_
    obtain ⟨P, hP, rfl⟩ := mem_envCtx.1 hφ
    show LSolves pos (conjA P) (look _ _ hφ e).2 (shift V (look _ _ hφ e).1)
    rw [lsolves_conjA]
    intro r hr y
    simp only [pos, shift, V]
    by_cases hrq : r = q
    · subst hrq
      obtain ⟨h', hlt⟩ := H P hP hr
      have e' : look _ _ h' e = look _ _ hφ e := rfl
      rw [e'] at hlt
      simp
      omega
    · simp [hrq]
  have h1 := holds_capp Ps [] c e V (hc String pos V) hH
  have h2 := (lsolves_conjA Q _ _).1 h1 q hq 0
  simp [pos, shift, V] at h2
  exact Nat.lt_irrefl _ h2

/-! ## The derivation -/

/-- From a derivation of `conjA P`, one of `q ∈ P`. -/
def proj (q : String) {Γ : List PLLFormula} :
    (P : List String) → q ∈ P → BND Γ (conjA P) → BND Γ (.prop q)
  | [], h, _ => absurd h List.not_mem_nil
  | [_], h, d => by rw [List.mem_singleton.1 h]; exact d
  | r :: s :: rs, h, d =>
      if hq : q = r then by rw [hq]; exact BND.andElim1 d
      else proj q (s :: rs) ((List.mem_cons.1 h).resolve_left hq) (BND.andElim2 d)

/-- `◯q` from the hypothesis `◯P`, `q ∈ P`. -/
def getQ (q : String) {Γ : List PLLFormula} (P : List String) (hq : q ∈ P)
    (h : .somehow (conjA P) ∈ Γ) : BND Γ (.somehow (.prop q)) :=
  .laxElim (.iden h) (.laxIntro (proj q P hq (.iden (List.mem_cons_self ..))))

theorem getQ_delay (q : String) {Γ : List PLLFormula} (P : List String) (hq : q ∈ P)
    (h : .somehow (conjA P) ∈ Γ) (e : Env Γ) :
    (bext (getQ q P hq h) e).1 = (look Γ (.somehow (conjA P)) h e).1 := rfl

theorem exists_race (q : String) (Γ : List PLLFormula) : ∀ (L : List (List String)), L ≠ [] →
    (∀ P ∈ L, q ∈ P ∧ .somehow (conjA P) ∈ Γ) →
    ∃ d : BND Γ (.somehow (.prop q)), ∀ e, ∀ P ∈ L, ∀ h : .somehow (conjA P) ∈ Γ,
      (bext d e).1 ≤ (look Γ (.somehow (conjA P)) h e).1
  | [], hne, _ => absurd rfl hne
  | [P], _, hL => by
      refine ⟨getQ q P (hL P (by simp)).1 (hL P (by simp)).2, fun e P' hP' h => ?_⟩
      rw [List.mem_singleton] at hP'
      subst hP'
      exact Nat.le_of_eq (getQ_delay _ _ _ _ e)
  | P :: P' :: L, _, hL => by
      obtain ⟨d, hd⟩ := exists_race q Γ (P' :: L) (by simp)
        (fun P'' h => hL P'' (List.mem_cons_of_mem _ h))
      refine ⟨.race (getQ q P (hL P (by simp)).1 (hL P (by simp)).2) d,
        fun e P'' hP'' h => ?_⟩
      have g := getQ_delay q P (hL P (by simp)).1 (hL P (by simp)).2 e
      simp only [bext]
      rcases List.mem_cons.1 hP'' with rfl | hP''
      · split
        · exact Nat.le_of_eq g
        · omega
      · have := hd e P'' hP'' h
        split
        · omega
        · exact this

theorem exists_join (Γ : List PLLFormula) (T : Env Γ → Nat) : ∀ (Q : List String),
    (∀ q ∈ Q, ∃ d : BND Γ (.somehow (.prop q)), ∀ e, (bext d e).1 ≤ T e) →
    ∃ d : BND Γ (.somehow (conjA Q)), ∀ e, (bext d e).1 ≤ T e
  | [], _ => ⟨.laxIntro (.impIntro (.iden (List.mem_cons_self ..))), fun _ => Nat.zero_le _⟩
  | [q], H => H q (List.mem_singleton_self _)
  | q :: r :: rs, H => by
      obtain ⟨d₁, h₁⟩ := H q (List.mem_cons_self ..)
      obtain ⟨d₂, h₂⟩ := exists_join Γ T (r :: rs) fun q' hq' => H q' (List.mem_cons_of_mem _ hq')
      exact ⟨.join d₁ d₂, fun e => Nat.max_le.2 ⟨h₁ e, h₂ e⟩⟩

/-! ## B4: intensional completeness on the fragment -/

theorem hornComplete : HornComplete := by
  intro Ps Q hN c hc
  let T : Env (envCtx Ps []) → Nat := fun e => (capp (C := .somehow (conjA Q)) Ps [] c e).1
  have hcov : ∀ q ∈ Q, ∃ d : BND (envCtx Ps []) (.somehow (.prop q)), ∀ e, (bext d e).1 ≤ T e := by
    intro q hq
    have hne : Ps.filter (fun P => decide (q ∈ P)) ≠ [] := by
      obtain ⟨P, hP, hqP, _⟩ := horn_sem Ps Q hN c hc (dfltEnv _) q hq
      intro h
      have := List.filter_eq_nil_iff.1 h P hP
      simp [hqP] at this
    obtain ⟨d, hd⟩ := exists_race q (envCtx Ps []) _ hne fun P hP => by
      rw [List.mem_filter] at hP
      exact ⟨by simpa using hP.2, mem_envCtx.2 ⟨P, hP.1, rfl⟩⟩
    refine ⟨d, fun e => ?_⟩
    obtain ⟨P, hP, hqP, hle⟩ := horn_sem Ps Q hN c hc e q hq
    have hmem : PLLFormula.somehow (conjA P) ∈ envCtx Ps [] := mem_envCtx.2 ⟨P, hP, rfl⟩
    exact Nat.le_trans (hd e P (List.mem_filter.2 ⟨hP, by simpa using hqP⟩) hmem) (hle hmem)
  obtain ⟨core, hcore⟩ := exists_join (envCtx Ps []) T Q hcov
  exact ⟨impIntros Ps [] core,
    le_impIntros Ps [] core () c fun e _ => ⟨hcore e, le_conjA Q _ _⟩⟩

end PLLND.PST.Bounds

#axioms_within_file [propext, Classical.choice, Quot.sound]
