import LaxLogic.PLL.CircuitPLL.Basic
import LaxLogic.PLL.PST.Run.Stated

/-!
# Circuit-PLL, `◯`-free fragment: E1 to E5

2026-12-19.  Stage 5, task 5 of the campaign `LaxLogic/PLL/PST/campaign/`
(brief `brief-5-5.md`).  The statements are in `Statements.lean`; the
basic facts of the word semantics in `Basic.lean`; the designed cells in
`Cells.lean`.

* **E1** `ipcSound : IPCSound`, `laxIPLSound : LaxIPLSound`: by induction on
  the derivation (`holds_of_IPLND`), with persistence (`holds_mono`).
* **E2** `gdjValid : GdJValid`: a shortest word where the antecedent holds
  and `L ∨ M ∨ N` fails has three proper factors, one with `L` and neither
  `M` nor `N`, and so on; each is a factor of `w.tail` or `w.dropLast`, where
  `L ∨ M ∨ N` holds by minimality; each of the nine cases has a factor that
  lacks the disjunct at `w.tail` and the one at `w.dropLast`.
  `scottValid : ScottValid`: where `¬M ∨ ¬¬M` fails, two adjacent states
  `c`, `d` differ on `M` (`M` at `[c]` and not at `[d]`, or the other way);
  at `[c, d]` the antecedent fails.  `nnAtomValid : NNAtomValid`.
* **E3** `splitFails`, `splitNotValid`; **E4** `nnOrFails`,
  `notSubstClosed`: `decide +kernel` on `holdsB`, through `holdsB_iff`.
* **E5** `incomparable : Incomparable`: `decide +kernel` on `Run.validB`,
  through `Run.validB_iff` and `PST.stComplete`.
-/

open PLLFormula

namespace PLLND.CircuitPLL.Results
open PLLND.CircuitPLL

/-! ## E1: soundness of IPC -/

/-- An `IPLND` derivation is sound at every non-empty word. -/
theorem holds_of_IPLND {Γ : List PLLFormula} {φ : PLLFormula} (d : IPLND Γ φ) :
    ∀ w : Word, w ≠ [] → (∀ ψ ∈ Γ, Holds ψ w) → Holds φ w := by
  induction d with
  | iden h => exact fun _ _ hΓ => hΓ _ h
  | falsoElim _ _ ih => exact fun w hw hΓ => (ih w hw hΓ).elim
  | impIntro _ ih =>
      intro w _ hΓ u hu hinf hA
      refine ih u hu fun ψ hψ => ?_
      rcases List.mem_cons.1 hψ with rfl | hψ
      · exact hA
      · exact holds_mono (hΓ ψ hψ) hinf
  | impElim _ _ ih₁ ih₂ =>
      intro w hw hΓ
      exact ih₁ w hw hΓ w hw (List.infix_refl _) (ih₂ w hw hΓ)
  | andIntro _ _ ih₁ ih₂ => exact fun w hw hΓ => ⟨ih₁ w hw hΓ, ih₂ w hw hΓ⟩
  | andElim1 _ ih => exact fun w hw hΓ => (ih w hw hΓ).1
  | andElim2 _ ih => exact fun w hw hΓ => (ih w hw hΓ).2
  | orIntro1 _ ih => exact fun w hw hΓ => .inl (ih w hw hΓ)
  | orIntro2 _ ih => exact fun w hw hΓ => .inr (ih w hw hΓ)
  | orElim _ _ _ ih₀ ih₁ ih₂ =>
      intro w hw hΓ
      rcases ih₀ w hw hΓ with h | h
      · refine ih₁ w hw fun ψ hψ => ?_
        rcases List.mem_cons.1 hψ with rfl | hψ
        · exact h
        · exact hΓ ψ hψ
      · refine ih₂ w hw fun ψ hψ => ?_
        rcases List.mem_cons.1 hψ with rfl | hψ
        · exact h
        · exact hΓ ψ hψ

/-- **E1.** -/
theorem ipcSound : IPCSound := fun _ _ d w hw => holds_of_IPLND d w hw (by simp)

/-- **E1, with `LaxND`.** -/
theorem laxIPLSound : LaxIPLSound := fun _ hφ ⟨d⟩ =>
  ipcSound _ hφ (conservativity_IPL hφ (by simp) d)

/-! ## E2: Gabbay and de Jongh -/

/-- From `(A ↠ B ∨ C) ↠ B ∨ C` at `x`, where `B` and `C` fail: a factor of `x`
where `A` holds and `B`, `C` fail. -/
theorem witness {A B C : PLLFormula} {x : Word} (hx : x ≠ [])
    (h : Holds (.ifThen (.ifThen A (.or B C)) (.or B C)) x) (hB : ¬ Holds B x)
    (hC : ¬ Holds C x) :
    ∃ y : Word, y ≠ [] ∧ y <:+: x ∧ Holds A y ∧ ¬ Holds B y ∧ ¬ Holds C y := by
  by_contra hno
  have hAB : Holds (.ifThen A (.or B C)) x := by
    intro y hy hyx hA
    by_contra hBC
    simp only [Holds, not_or] at hBC
    exact hno ⟨y, hy, hyx, hA, hBC.1, hBC.2⟩
  rcases h x hx (List.infix_refl _) hAB with h' | h'
  · exact hB h'
  · exact hC h'

/-- A factor `y` of `T` or `D`, where `P` holds at `T` and `Q` at `D`, cannot
lack both `P` and `Q`. -/
theorem kill {P Q : PLLFormula} {T D y : Word} (hy : y <:+: T ∨ y <:+: D)
    (hP : Holds P T) (hQ : Holds Q D) (hnP : ¬ Holds P y) (hnQ : ¬ Holds Q y) : False := by
  rcases hy with hy | hy
  · exact hnP (holds_mono hP hy)
  · exact hnQ (holds_mono hQ hy)

/-- A proper non-empty factor `y` of `x` is a factor of `x.tail` or of
`x.dropLast`, and both are non-empty and shorter. -/
theorem proper_factor_facts {x y : Word} (hy : y ≠ []) (hyx : y <:+: x) (hne : y ≠ x) :
    x.tail ≠ [] ∧ x.dropLast ≠ [] ∧ x.tail.length < x.length ∧ x.dropLast.length < x.length := by
  have h1 : y.length ≤ x.length := hyx.length_le
  have h2 : y.length ≠ x.length := fun h => hne (hyx.eq_of_length h)
  have h3 : y.length ≠ 0 := by simpa using hy
  have h4 : 2 ≤ x.length := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp only [List.length_tail, List.length_nil] at this
    omega
  · intro h
    have := congrArg List.length h
    simp only [List.length_dropLast, List.length_nil] at this
    omega
  · simp only [List.length_tail]; omega
  · simp only [List.length_dropLast]; omega

/-- The Gabbay and de Jongh formula, by induction on the length of the word. -/
theorem gdj_core (L M N : PLLFormula) : ∀ (n : Nat) (x : Word), x.length ≤ n → x ≠ [] →
    Holds (.ifThen (.ifThen L (.or M N)) (.or M N)) x →
    Holds (.ifThen (.ifThen M (.or L N)) (.or L N)) x →
    Holds (.ifThen (.ifThen N (.or L M)) (.or L M)) x →
    Holds L x ∨ Holds M x ∨ Holds N x := by
  intro n
  induction n with
  | zero =>
      intro x hlen hx
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hx
  | succ n ih =>
      intro x hlen hx h1 h2 h3
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨hL, hM, hN⟩ := hcon
      obtain ⟨y1, hy1, hy1x, hLy1, hMy1, hNy1⟩ := witness hx h1 hM hN
      obtain ⟨y2, hy2, hy2x, hMy2, hLy2, hNy2⟩ := witness hx h2 hL hN
      obtain ⟨y3, hy3, hy3x, hNy3, hLy3, hMy3⟩ := witness hx h3 hL hM
      have hne1 : y1 ≠ x := fun h => hL (h ▸ hLy1)
      have hne2 : y2 ≠ x := fun h => hM (h ▸ hMy2)
      have hne3 : y3 ≠ x := fun h => hN (h ▸ hNy3)
      obtain ⟨hT, hD, hTl, hDl⟩ := proper_factor_facts hy1 hy1x hne1
      have hTx : x.tail <:+: x := (List.tail_suffix x).isInfix
      have hDx : x.dropLast <:+: x := (List.dropLast_prefix x).isInfix
      have ihT := ih x.tail (by omega) hT (holds_mono h1 hTx) (holds_mono h2 hTx)
        (holds_mono h3 hTx)
      have ihD := ih x.dropLast (by omega) hD (holds_mono h1 hDx) (holds_mono h2 hDx)
        (holds_mono h3 hDx)
      have l1 := factor_proper hy1x hne1
      have l2 := factor_proper hy2x hne2
      have l3 := factor_proper hy3x hne3
      rcases ihT with hT' | hT' | hT' <;> rcases ihD with hD' | hD' | hD' <;>
        first
        | exact kill l1 hT' hD' (by assumption) (by assumption)
        | exact kill l2 hT' hD' (by assumption) (by assumption)
        | exact kill l3 hT' hD' (by assumption) (by assumption)

/-- **E2, Gabbay and de Jongh.** -/
theorem gdjValid : GdJValid := by
  intro L M N _ _ _
  rw [gdj, cvalid_ifThen_iff]
  intro u hu hA
  exact gdj_core L M N u.length u le_rfl hu hA.1 hA.2.1 hA.2.2

/-! ## E2, Scott's axiom -/

/-- Two adjacent members of a list differ on `f`, if some member satisfies
`f` and some does not. -/
theorem adjacent {α : Type} (f : α → Prop) :
    ∀ {w : List α} {a b : α}, a ∈ w → f a → b ∈ w → ¬ f b →
      ∃ c d, [c, d] <:+: w ∧ ((f c ∧ ¬ f d) ∨ (¬ f c ∧ f d))
  | [], _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | [e], a, b, ha, hfa, hb, hfb => by
      simp only [List.mem_singleton] at ha hb
      subst ha hb
      exact absurd hfa hfb
  | e :: e' :: w, a, b, ha, hfa, hb, hfb => by
      by_cases h : (f e ∧ ¬ f e') ∨ (¬ f e ∧ f e')
      · exact ⟨e, e', ⟨[], w, rfl⟩, h⟩
      · have hiff : f e ↔ f e' := by tauto
        have ha' : ∃ a', a' ∈ e' :: w ∧ f a' := by
          rcases List.mem_cons.1 ha with rfl | ha
          · exact ⟨e', List.mem_cons_self .., hiff.1 hfa⟩
          · exact ⟨a, ha, hfa⟩
        have hb' : ∃ b', b' ∈ e' :: w ∧ ¬ f b' := by
          rcases List.mem_cons.1 hb with rfl | hb
          · exact ⟨e', List.mem_cons_self .., fun h => hfb (hiff.2 h)⟩
          · exact ⟨b, hb, hfb⟩
        obtain ⟨a', ha', hfa'⟩ := ha'
        obtain ⟨b', hb', hfb'⟩ := hb'
        obtain ⟨c, d, hcd, h⟩ := adjacent f ha' hfa' hb' hfb'
        exact ⟨c, d, List.infix_cons hcd, h⟩

/-- The non-empty factors of a two-state word. -/
theorem factor_pair {c d : State} {u : Word} (hu : u ≠ []) (h : u <:+: [c, d]) :
    u = [c] ∨ u = [d] ∨ u = [c, d] := by
  have := mem_factors.2 ⟨hu, h⟩
  simp [factors, List.tails, List.inits] at this
  tauto

/-- Scott's axiom at a word. -/
theorem scott_core (M : PLLFormula) (x : Word)
    (hA : Holds (.ifThen (.ifThen (notPLL (notPLL M)) M) (.or M (notPLL M))) x) :
    Holds (notPLL M) x ∨ Holds (notPLL (notPLL M)) x := by
  by_contra hcon
  rw [not_or, holds_not_iff, holds_notnot_iff] at hcon
  push Not at hcon
  obtain ⟨⟨a, ha, hMa⟩, ⟨b, hb, hMb⟩⟩ := hcon
  obtain ⟨c, d, hcd, hdiff⟩ := adjacent (fun s => Holds M [s]) ha hMa hb hMb
  have hA' := holds_mono hA hcd
  have key : Holds (.ifThen (notPLL (notPLL M)) M) [c, d] := by
    intro u hu hucd hnn
    rw [holds_notnot_iff] at hnn
    rcases factor_pair hu hucd with rfl | rfl | rfl
    · exact hnn c (List.mem_singleton_self c)
    · exact hnn d (List.mem_singleton_self d)
    · exfalso
      rcases hdiff with ⟨_, h⟩ | ⟨h, _⟩
      · exact h (hnn d (by simp))
      · exact h (hnn c (by simp))
  rcases hA' [c, d] (by simp) (List.infix_refl _) key with hM | hnM
  · rcases hdiff with ⟨_, h⟩ | ⟨h, _⟩
    · exact h (holds_mono hM (singleton_factor (by simp)))
    · exact h (holds_mono hM (singleton_factor (by simp)))
  · rw [holds_not_iff] at hnM
    rcases hdiff with ⟨h, _⟩ | ⟨_, h⟩
    · exact hnM c (by simp) h
    · exact hnM d (by simp) h

/-- **E2, Scott's axiom.** -/
theorem scottValid : ScottValid := by
  intro M _
  rw [scott, cvalid_ifThen_iff]
  intro u _ hA
  exact scott_core M u hA

/-! ## E2, `¬¬p ↠ p` -/

/-- **E2, `¬¬p ↠ p` for atoms.** -/
theorem nnAtomValid : NNAtomValid := by
  intro p
  rw [nnAtom, cvalid_ifThen_iff]
  intro u _ hnn
  rw [holds_notnot_iff] at hnn
  intro s hs
  exact hnn s hs s (List.mem_singleton_self s)

/-! ## E3, E4 -/

/-- **E3.** -/
theorem splitFails : SplitFails := by
  rw [SplitFails, ← holdsB_iff]
  decide +kernel

/-- **E3.** -/
theorem splitNotValid : SplitNotValid := fun h => splitFails (h _ (by simp))

/-- **E4.** -/
theorem nnOrFails : NNOrFails := by
  rw [NNOrFails, ← holdsB_iff]
  decide +kernel

/-- **E4.** -/
theorem notSubstClosed : NotSubstClosed :=
  ⟨nnAtomValid "p", fun h => nnOrFails (h _ (by simp))⟩

/-! ## E5: incomparable with the `◯`-free fragment of St -/

theorem nnAtom_validB : PST.Run.validB (nnAtom "p") = false := by decide +kernel

theorem splitPQR_validB : PST.Run.validB splitPQR = true := by decide +kernel

/-- `¬¬p ↠ p` is not derivable in St. -/
theorem nnAtom_not_St : ¬ PST.StD ∅ (nnAtom "p") := by
  intro h
  have h2 := (PST.Run.validB_iff _).2 ((PST.stComplete _).1 h)
  rw [nnAtom_validB] at h2
  exact Bool.false_ne_true h2

/-- The instance of *split* is derivable in St. -/
theorem splitPQR_St : PST.StD ∅ splitPQR :=
  (PST.stComplete _).2 ((PST.Run.validB_iff _).1 splitPQR_validB)

/-- **E5.** -/
theorem incomparable : Incomparable :=
  ⟨⟨nnAtomValid "p", nnAtom_not_St⟩, ⟨splitPQR_St, splitNotValid⟩⟩

end PLLND.CircuitPLL.Results

#axioms_within PLLND.CircuitPLL.Results.ipcSound [propext, Quot.sound]
#axioms_within PLLND.CircuitPLL.Results.laxIPLSound [propext, Quot.sound]
#axioms_within PLLND.CircuitPLL.Results.gdjValid [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.CircuitPLL.Results.scottValid [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.CircuitPLL.Results.nnAtomValid [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.CircuitPLL.Results.splitFails [propext, Quot.sound]
#axioms_within PLLND.CircuitPLL.Results.splitNotValid [propext, Quot.sound]
#axioms_within PLLND.CircuitPLL.Results.nnOrFails [propext, Quot.sound]
#axioms_within PLLND.CircuitPLL.Results.notSubstClosed [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.CircuitPLL.Results.incomparable [propext, Classical.choice, Quot.sound]
#axioms_within_file [propext, Classical.choice, Quot.sound]
