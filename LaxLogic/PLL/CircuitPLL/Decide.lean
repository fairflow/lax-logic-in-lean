import LaxLogic.PLL.CircuitPLL.Basic
import LeanCertify

/-!
# Circuit-PLL, `◯`-free fragment: E6, a bound on refuting words, and decidability

2026-12-19.  Stage 5, task 5 of the campaign `LaxLogic/PLL/PST/campaign/`
(brief `brief-5-5.md`).  The statements `ShortRefutation`, `Decides` are in
`Statements.lean`.

**The argument.**  Fix `φ` and let `Φ = subs φ`, its subformulas.  The
*profile* `prof φ u` of a word `u` records which members of `Φ` hold at `u`.
For a word `w` of length at least two:

* (`holds_congr2`) the profile of `w` is determined by the profiles of
  `w.tail` and `w.dropLast`, since a factor of `w` is `w` or a factor of one
  of them;
* (`holds_absorb`) if every member of `Φ` true at `w.tail` is true at
  `w.dropLast`, the profile of `w` is that of `w.tail`.

The *state* `S φ u` of a word is the set of the profiles of its non-empty
suffixes.  By persistence the profiles of the suffixes form a chain, longer
suffixes lower.  Then (`prof_snoc`, by induction on the suffixes, with
absorption where two consecutive suffixes have the same profile) equal states
give equal profiles after a state `a` is appended, hence (`S_snoc`,
`S_append`) equal states after any word is appended; and the profile of `u`
is the least member of `S φ u` (`prof_eq_of_S`).  So if two prefixes of a
refuting word have the same state, the part between them can be cut out
(`shorten`): a shortest refuting word has length at most the number of sets
of profiles,

    bound φ = 2 ^ 2 ^ |subs φ|.

States are cut down to the atoms of `φ` first (`holds_map`).

* `shortRefutation : ShortRefutation bound`.
* `decides : Decides cvalidB`, with `cvalidB φ` the check of `holdsB φ` at
  every non-empty word of length at most `bound φ` over the alphabet of the
  sublists of `atoms φ`.  The bound is a tower of exponentials and
  `cvalidB` is not meant to be run: it shows decidability, nothing about
  complexity.

`bound` and `cvalidB` are definitions that use no choice: their pins are
`[propext, Quot.sound]` at the end of the file.
-/

open PLLFormula

namespace PLLND.CircuitPLL.Decide
open PLLND.CircuitPLL

/-! ## 1. Subformulas -/

/-- The subformulas of a formula, itself included. -/
def subs : PLLFormula → List PLLFormula
  | .prop a => [.prop a]
  | .falsePLL => [.falsePLL]
  | .and M N => .and M N :: (subs M ++ subs N)
  | .or M N => .or M N :: (subs M ++ subs N)
  | .ifThen M N => .ifThen M N :: (subs M ++ subs N)
  | .somehow M => .somehow M :: subs M

theorem self_mem_subs (φ : PLLFormula) : φ ∈ subs φ := by
  cases φ <;> simp [subs]

theorem subs_trans {K M : PLLFormula} (hK : K ∈ subs M) :
    ∀ {φ : PLLFormula}, M ∈ subs φ → K ∈ subs φ := by
  intro φ hM
  induction φ with
  | prop a =>
      simp only [subs, List.mem_singleton] at hM
      subst hM
      exact hK
  | falsePLL =>
      simp only [subs, List.mem_singleton] at hM
      subst hM
      exact hK
  | and A B ihA ihB =>
      simp only [subs, List.mem_cons, List.mem_append] at hM ⊢
      rcases hM with rfl | hM | hM
      · simpa [subs] using hK
      · exact .inr (.inl (ihA hM))
      · exact .inr (.inr (ihB hM))
  | or A B ihA ihB =>
      simp only [subs, List.mem_cons, List.mem_append] at hM ⊢
      rcases hM with rfl | hM | hM
      · simpa [subs] using hK
      · exact .inr (.inl (ihA hM))
      · exact .inr (.inr (ihB hM))
  | ifThen A B ihA ihB =>
      simp only [subs, List.mem_cons, List.mem_append] at hM ⊢
      rcases hM with rfl | hM | hM
      · simpa [subs] using hK
      · exact .inr (.inl (ihA hM))
      · exact .inr (.inr (ihB hM))
  | somehow A ih =>
      simp only [subs, List.mem_cons] at hM ⊢
      rcases hM with rfl | hM
      · simpa [subs] using hK
      · exact .inr (ih hM)

/-! ## 2. A word and its two immediate successors -/

theorem tail_infix (w : Word) : w.tail <:+: w := (List.tail_suffix w).isInfix

theorem dropLast_infix (w : Word) : w.dropLast <:+: w := (List.dropLast_prefix w).isInfix

theorem ne_nil_of_two_le {w : Word} (hw : 2 ≤ w.length) : w ≠ [] := by
  rintro rfl
  simp at hw

theorem tail_ne_nil_of_two_le {w : Word} (hw : 2 ≤ w.length) : w.tail ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [List.length_tail, List.length_nil] at this
  omega

theorem mem_tail_or_dropLast {w : Word} (hw : 2 ≤ w.length) {s : State} (hs : s ∈ w) :
    s ∈ w.tail ∨ s ∈ w.dropLast := by
  match w, hw with
  | c :: d :: v, _ =>
      rcases List.mem_cons.1 hs with rfl | hs
      · right
        simp
      · left
        exact hs

theorem holds_prop_decomp {a : String} {w : Word} (hw : 2 ≤ w.length) :
    Holds (.prop a) w ↔ (Holds (.prop a) w.tail ∧ Holds (.prop a) w.dropLast) := by
  constructor
  · intro h
    exact ⟨holds_mono h (tail_infix w), holds_mono h (dropLast_infix w)⟩
  · rintro ⟨hT, hD⟩ s hs
    rcases mem_tail_or_dropLast hw hs with hs | hs
    · exact hT s hs
    · exact hD s hs

theorem holds_ifThen_decomp {M N : PLLFormula} {w : Word} (hw : 2 ≤ w.length) :
    Holds (.ifThen M N) w ↔
      ((Holds M w → Holds N w) ∧ Holds (.ifThen M N) w.tail ∧
        Holds (.ifThen M N) w.dropLast) := by
  constructor
  · intro h
    exact ⟨h w (ne_nil_of_two_le hw) (List.infix_refl _), holds_mono h (tail_infix w),
      holds_mono h (dropLast_infix w)⟩
  · rintro ⟨h0, hT, hD⟩ u hu huw hM
    by_cases he : u = w
    · subst he
      exact h0 hM
    · rcases factor_proper huw he with h | h
      · exact hT u hu h hM
      · exact hD u hu h hM

/-- Truth at `w` is determined by truth at `w.tail` and `w.dropLast`. -/
theorem holds_congr2 (M : PLLFormula) {w w' : Word} (hw : 2 ≤ w.length)
    (hw' : 2 ≤ w'.length) :
    (∀ K ∈ subs M, (Holds K w.tail ↔ Holds K w'.tail)) →
    (∀ K ∈ subs M, (Holds K w.dropLast ↔ Holds K w'.dropLast)) →
    (Holds M w ↔ Holds M w') := by
  induction M with
  | prop a =>
      intro hT hD
      rw [holds_prop_decomp hw, holds_prop_decomp hw', hT _ (self_mem_subs _),
        hD _ (self_mem_subs _)]
  | falsePLL => intro _ _; exact Iff.rfl
  | and A B ihA ihB =>
      intro hT hD
      have hA := ihA (fun K hK => hT K (by simp [subs, hK]))
        (fun K hK => hD K (by simp [subs, hK]))
      have hB := ihB (fun K hK => hT K (by simp [subs, hK]))
        (fun K hK => hD K (by simp [subs, hK]))
      exact and_congr hA hB
  | or A B ihA ihB =>
      intro hT hD
      have hA := ihA (fun K hK => hT K (by simp [subs, hK]))
        (fun K hK => hD K (by simp [subs, hK]))
      have hB := ihB (fun K hK => hT K (by simp [subs, hK]))
        (fun K hK => hD K (by simp [subs, hK]))
      exact or_congr hA hB
  | ifThen A B ihA ihB =>
      intro hT hD
      have hA := ihA (fun K hK => hT K (by simp [subs, hK]))
        (fun K hK => hD K (by simp [subs, hK]))
      have hB := ihB (fun K hK => hT K (by simp [subs, hK]))
        (fun K hK => hD K (by simp [subs, hK]))
      rw [holds_ifThen_decomp hw, holds_ifThen_decomp hw', hT _ (self_mem_subs _),
        hD _ (self_mem_subs _), hA, hB]
  | somehow A _ => intro _ _; exact Iff.rfl

/-- Absorption: if truth at `w.tail` implies truth at `w.dropLast`, truth at
`w` is truth at `w.tail`. -/
theorem holds_absorb (M : PLLFormula) {w : Word} (hw : 2 ≤ w.length) :
    (∀ K ∈ subs M, Holds K w.tail → Holds K w.dropLast) →
    (Holds M w ↔ Holds M w.tail) := by
  induction M with
  | prop a =>
      intro hle
      rw [holds_prop_decomp hw]
      exact ⟨fun h => h.1, fun h => ⟨h, hle _ (self_mem_subs _) h⟩⟩
  | falsePLL => intro _; exact Iff.rfl
  | and A B ihA ihB =>
      intro hle
      exact and_congr (ihA fun K hK => hle K (by simp [subs, hK]))
        (ihB fun K hK => hle K (by simp [subs, hK]))
  | or A B ihA ihB =>
      intro hle
      exact or_congr (ihA fun K hK => hle K (by simp [subs, hK]))
        (ihB fun K hK => hle K (by simp [subs, hK]))
  | ifThen A B ihA ihB =>
      intro hle
      have hA := ihA fun K hK => hle K (by simp [subs, hK])
      have hB := ihB fun K hK => hle K (by simp [subs, hK])
      constructor
      · intro h
        exact holds_mono h (tail_infix w)
      · intro hT
        rw [holds_ifThen_decomp hw]
        refine ⟨fun hAw => ?_, hT, hle _ (self_mem_subs _) hT⟩
        exact hB.2 (hT w.tail (tail_ne_nil_of_two_le hw) (List.infix_refl _) (hA.1 hAw))
  | somehow A _ => intro _; exact Iff.rfl

/-! ## 3. Profiles -/

section Profiles

variable (φ : PLLFormula)

/-- The profile of a word: which subformulas of `φ` hold there. -/
def prof (u : Word) : Fin (subs φ).length → Bool := fun i => holdsB ((subs φ).get i) u

/-- `u` is below `v` in profile: every subformula of `φ` true at `u` is true
at `v`. -/
def PLe (u v : Word) : Prop := ∀ K ∈ subs φ, Holds K u → Holds K v

variable {φ}

theorem prof_eq_iff {u v : Word} :
    prof φ u = prof φ v ↔ ∀ K ∈ subs φ, (Holds K u ↔ Holds K v) := by
  constructor
  · intro h K hK
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hK
    rw [← holdsB_iff, ← holdsB_iff]
    exact Bool.eq_iff_iff.1 (congrFun h i)
  · intro h
    funext i
    show holdsB ((subs φ).get i) u = holdsB ((subs φ).get i) v
    rw [Bool.eq_iff_iff, holdsB_iff, holdsB_iff]
    exact h _ (List.get_mem _ _)

theorem prof_eq_of_ple {u v : Word} (h1 : PLe φ u v) (h2 : PLe φ v u) :
    prof φ u = prof φ v :=
  prof_eq_iff.2 fun K hK => ⟨h1 K hK, h2 K hK⟩

theorem ple_of_infix {u v : Word} (h : v <:+: u) : PLe φ u v :=
  fun _ _ hK => holds_mono hK h

theorem ple_congr {u u' v v' : Word} (hu : prof φ u = prof φ u') (hv : prof φ v = prof φ v') :
    PLe φ u v ↔ PLe φ u' v' := by
  rw [prof_eq_iff] at hu hv
  constructor
  · intro h K hK hK'
    exact (hv K hK).1 (h K hK ((hu K hK).2 hK'))
  · intro h K hK hK'
    exact (hv K hK).2 (h K hK ((hu K hK).1 hK'))

theorem prof_congr2 {w w' : Word} (hw : 2 ≤ w.length) (hw' : 2 ≤ w'.length)
    (hT : prof φ w.tail = prof φ w'.tail) (hD : prof φ w.dropLast = prof φ w'.dropLast) :
    prof φ w = prof φ w' := by
  rw [prof_eq_iff] at hT hD ⊢
  intro M hM
  exact holds_congr2 M hw hw' (fun K hK => hT K (subs_trans hK hM))
    (fun K hK => hD K (subs_trans hK hM))

theorem prof_absorb {w : Word} (hw : 2 ≤ w.length) (hle : PLe φ w.tail w.dropLast) :
    prof φ w = prof φ w.tail := by
  rw [prof_eq_iff]
  intro M hM
  exact holds_absorb M hw fun K hK => hle K (subs_trans hK hM)

end Profiles

/-! ## 4. Suffixes and states -/

/-- The non-empty suffixes of a word, longest first. -/
def sufs : Word → List Word
  | [] => []
  | c :: v => (c :: v) :: sufs v

theorem mem_sufs {t u : Word} : t ∈ sufs u ↔ t ≠ [] ∧ t <:+ u := by
  induction u with
  | nil =>
      simp only [sufs, List.not_mem_nil, false_iff, not_and]
      intro h1 h2
      exact h1 (List.suffix_nil.1 h2)
  | cons c v ih =>
      simp only [sufs, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨List.cons_ne_nil _ _, List.suffix_refl _⟩
        · exact ⟨h1, h2.trans (List.suffix_cons c v)⟩
      · rintro ⟨h1, h2⟩
        rcases List.suffix_cons_iff.1 h2 with h | h
        · exact .inl h
        · exact .inr ⟨h1, h⟩

theorem self_mem_sufs {u : Word} (hu : u ≠ []) : u ∈ sufs u :=
  mem_sufs.2 ⟨hu, List.suffix_refl _⟩

theorem sufs_snoc (u : Word) (a : State) :
    sufs (u ++ [a]) = (sufs u).map (· ++ [a]) ++ [[a]] := by
  induction u with
  | nil => rfl
  | cons c v ih => simp [sufs, ih]

section States

variable (φ : PLLFormula)

/-- The state of a word: the set of the profiles of its non-empty suffixes. -/
def S (u : Word) : Finset (Fin (subs φ).length → Bool) := ((sufs u).map (prof φ)).toFinset

variable {φ}

theorem mem_S {X : Fin (subs φ).length → Bool} {u : Word} :
    X ∈ S φ u ↔ ∃ t ∈ sufs u, prof φ t = X := by
  simp [S]

theorem S_cons (c : State) (v : Word) : S φ (c :: v) = insert (prof φ (c :: v)) (S φ v) := by
  simp [S, sufs]

theorem S_singleton (c : State) : S φ [c] = {prof φ [c]} := by
  simp [S, sufs]

theorem prof_mem_S {u : Word} (hu : u ≠ []) : prof φ u ∈ S φ u :=
  mem_S.2 ⟨u, self_mem_sufs hu, rfl⟩

/-- A profile in the state of `u'` is above the profile of `u'`. -/
theorem ple_of_mem_S {u u' : Word} (h : prof φ u ∈ S φ u') : PLe φ u' u := by
  obtain ⟨t, ht, he⟩ := mem_S.1 h
  have h1 : PLe φ u' t := ple_of_infix (mem_sufs.1 ht).2.isInfix
  exact (ple_congr rfl he).1 h1

/-- The profile of a word is determined by its state. -/
theorem prof_eq_of_S {u u' : Word} (hu : u ≠ []) (hu' : u' ≠ []) (h : S φ u = S φ u') :
    prof φ u = prof φ u' := by
  apply prof_eq_of_ple
  · exact ple_of_mem_S (h ▸ prof_mem_S hu')
  · exact ple_of_mem_S (h.symm ▸ prof_mem_S hu)

/-- The state of a suffix `s` of `u`: the profiles of suffixes of `u` above
the profile of `s`. -/
theorem mem_S_suffix {s u : Word} (hs : s ∈ sufs u) {X : Fin (subs φ).length → Bool} :
    X ∈ S φ s ↔ ∃ t ∈ sufs u, prof φ t = X ∧ PLe φ s t := by
  have hsu := (mem_sufs.1 hs).2
  constructor
  · intro hX
    obtain ⟨t, ht, rfl⟩ := mem_S.1 hX
    obtain ⟨htne, hts⟩ := mem_sufs.1 ht
    exact ⟨t, mem_sufs.2 ⟨htne, hts.trans hsu⟩, rfl, ple_of_infix hts.isInfix⟩
  · rintro ⟨t, ht, rfl, hle⟩
    obtain ⟨htne, htu⟩ := mem_sufs.1 ht
    rcases List.suffix_or_suffix_of_suffix htu hsu with h | h
    · exact mem_S.2 ⟨t, mem_sufs.2 ⟨htne, h⟩, rfl⟩
    · have he : prof φ s = prof φ t := prof_eq_of_ple hle (ple_of_infix h.isInfix)
      rw [← he]
      exact prof_mem_S (mem_sufs.1 hs).1

/-- Suffixes with the same profile, of words with the same state, have the
same state. -/
theorem S_suffix_eq {s u s' u' : Word} (hs : s ∈ sufs u) (hs' : s' ∈ sufs u')
    (hp : prof φ s = prof φ s') (hS : S φ u = S φ u') : S φ s = S φ s' := by
  ext X
  rw [mem_S_suffix hs, mem_S_suffix hs']
  constructor
  · rintro ⟨t, ht, rfl, hle⟩
    have : prof φ t ∈ S φ u' := hS ▸ mem_S.2 ⟨t, ht, rfl⟩
    obtain ⟨t', ht', he⟩ := mem_S.1 this
    exact ⟨t', ht', he, (ple_congr hp he.symm).1 hle⟩
  · rintro ⟨t', ht', rfl, hle⟩
    have : prof φ t' ∈ S φ u := hS.symm ▸ mem_S.2 ⟨t', ht', rfl⟩
    obtain ⟨t, ht, he⟩ := mem_S.1 this
    exact ⟨t, ht, he, (ple_congr hp.symm he.symm).1 hle⟩

/-- If the profile of `c :: v` differs from that of `v`, it is not in the
state of `v`. -/
theorem prof_not_mem_S {c : State} {v : Word} (hne : prof φ v ≠ prof φ (c :: v)) :
    prof φ (c :: v) ∉ S φ v := by
  intro h
  apply hne
  apply prof_eq_of_ple
  · exact ple_of_mem_S h
  · exact ple_of_infix (List.suffix_cons c v).isInfix

theorem two_le_snoc {s : Word} (hs : s ≠ []) (a : State) : 2 ≤ (s ++ [a]).length := by
  have : s.length ≠ 0 := by simpa using hs
  simp only [List.length_append, List.length_singleton]
  omega

/-- Equal states give equal profiles after a state `a` is appended. -/
theorem prof_snoc (a : State) : ∀ (n : Nat) (s s' : Word), s.length + s'.length ≤ n →
    s ≠ [] → s' ≠ [] → S φ s = S φ s' → prof φ (s ++ [a]) = prof φ (s' ++ [a]) := by
  intro n
  induction n with
  | zero =>
      intro s s' hn hs
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hs
  | succ n ih =>
      intro s s' hn hs hs' hS
      -- one step of absorption: `c :: v` with `prof v = prof (c :: v)`
      have absorb : ∀ (c : State) (v : Word), v ≠ [] → prof φ v = prof φ (c :: v) →
          prof φ ((c :: v) ++ [a]) = prof φ (v ++ [a]) ∧ S φ v = S φ (c :: v) := by
        intro c v hv hpv
        refine ⟨?_, ?_⟩
        · have hw : 2 ≤ ((c :: v) ++ [a]).length := two_le_snoc (List.cons_ne_nil _ _) a
          have h1 : PLe φ (v ++ [a]) v := ple_of_infix (List.prefix_append v [a]).isInfix
          have h2 : PLe φ v (c :: v) := (ple_congr (φ := φ) rfl hpv).1 (fun _ _ h => h)
          have hle : PLe φ ((c :: v) ++ [a]).tail ((c :: v) ++ [a]).dropLast := by
            rw [List.dropLast_concat]
            show PLe φ (v ++ [a]) (c :: v)
            intro K hK hK'
            exact h2 K hK (h1 K hK hK')
          exact prof_absorb hw hle
        · rw [S_cons, ← hpv, Finset.insert_eq_of_mem (prof_mem_S hv)]
      obtain ⟨c, s₀, rfl⟩ := List.exists_cons_of_ne_nil hs
      obtain ⟨c', s₀', rfl⟩ := List.exists_cons_of_ne_nil hs'
      by_cases hst : s₀ ≠ [] ∧ prof φ s₀ = prof φ (c :: s₀)
      · obtain ⟨h1, h2⟩ := absorb c s₀ hst.1 hst.2
        rw [h1]
        exact ih s₀ (c' :: s₀') (by simp at hn ⊢; omega) hst.1 hs' (h2.trans hS)
      by_cases hst' : s₀' ≠ [] ∧ prof φ s₀' = prof φ (c' :: s₀')
      · obtain ⟨h1, h2⟩ := absorb c' s₀' hst'.1 hst'.2
        rw [h1]
        exact ih (c :: s₀) s₀' (by simp at hn ⊢; omega) hs hst'.1 (hS.trans h2.symm)
      -- neither stutters
      have hpeq : prof φ (c :: s₀) = prof φ (c' :: s₀') := by
        apply prof_eq_of_ple
        · exact ple_of_mem_S (hS ▸ prof_mem_S hs')
        · exact ple_of_mem_S (hS.symm ▸ prof_mem_S hs)
      rcases eq_or_ne s₀ [] with rfl | h₀ <;> rcases eq_or_ne s₀' [] with rfl | h₀'
      · -- `[c]` and `[c']`
        apply prof_congr2 (two_le_snoc hs a) (two_le_snoc hs' a)
        · rfl
        · rw [List.dropLast_concat, List.dropLast_concat]
          exact hpeq
      · -- `[c]` against a non-stuttering `c' :: s₀'`
        exfalso
        apply hst' ⟨h₀', _⟩
        rw [S_singleton, S_cons] at hS
        have h1 : prof φ s₀' ∈ ({prof φ [c]} : Finset _) := by
          rw [hS]; exact Finset.mem_insert_of_mem (prof_mem_S h₀')
        rw [Finset.mem_singleton] at h1
        rw [h1, hpeq]
      · exfalso
        apply hst ⟨h₀, _⟩
        rw [S_singleton, S_cons] at hS
        have h1 : prof φ s₀ ∈ ({prof φ [c']} : Finset _) := by
          rw [← hS]; exact Finset.mem_insert_of_mem (prof_mem_S h₀)
        rw [Finset.mem_singleton] at h1
        rw [h1, ← hpeq]
      · have hn₀ : prof φ s₀ ≠ prof φ (c :: s₀) := fun h => hst ⟨h₀, h⟩
        have hn₀' : prof φ s₀' ≠ prof φ (c' :: s₀') := fun h => hst' ⟨h₀', h⟩
        have hS₀ : S φ s₀ = S φ s₀' := by
          have e1 : S φ s₀ = (S φ (c :: s₀)).erase (prof φ (c :: s₀)) := by
            rw [S_cons, Finset.erase_insert (prof_not_mem_S hn₀)]
          have e2 : S φ s₀' = (S φ (c' :: s₀')).erase (prof φ (c' :: s₀')) := by
            rw [S_cons, Finset.erase_insert (prof_not_mem_S hn₀')]
          rw [e1, e2, hS, hpeq]
        have ih' := ih s₀ s₀' (by simp at hn ⊢; omega) h₀ h₀' hS₀
        apply prof_congr2 (two_le_snoc hs a) (two_le_snoc hs' a)
        · exact ih'
        · rw [List.dropLast_concat, List.dropLast_concat]
          exact hpeq

/-- Equal states stay equal when a state is appended. -/
theorem S_snoc {u u' : Word} (hS : S φ u = S φ u')
    (a : State) : S φ (u ++ [a]) = S φ (u' ++ [a]) := by
  have key : ∀ {u u' : Word}, S φ u = S φ u' → ∀ s ∈ sufs u,
      ∃ s' ∈ sufs u', prof φ (s' ++ [a]) = prof φ (s ++ [a]) := by
    intro u u' hS s hs
    have : prof φ s ∈ S φ u' := hS ▸ mem_S.2 ⟨s, hs, rfl⟩
    obtain ⟨s', hs', he⟩ := mem_S.1 this
    have hSs := S_suffix_eq hs hs' he.symm hS
    exact ⟨s', hs', (prof_snoc a _ s s' le_rfl (mem_sufs.1 hs).1 (mem_sufs.1 hs').1 hSs).symm⟩
  ext X
  simp only [mem_S, sufs_snoc, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨t, ht | ht, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := ht
      obtain ⟨s', hs', he⟩ := key hS s hs
      exact ⟨s' ++ [a], .inl ⟨s', hs', rfl⟩, he⟩
    · exact ⟨t, .inr ht, rfl⟩
  · rintro ⟨t, ht | ht, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := ht
      obtain ⟨s', hs', he⟩ := key hS.symm s hs
      exact ⟨s' ++ [a], .inl ⟨s', hs', rfl⟩, he⟩
    · exact ⟨t, .inr ht, rfl⟩

/-- Equal states stay equal when a word is appended. -/
theorem S_append : ∀ (z : Word) {u u' : Word}, S φ u = S φ u' →
    S φ (u ++ z) = S φ (u' ++ z)
  | [], _, _, hS => by simpa using hS
  | a :: z, u, u', hS => by
      have h := S_append z (u := u ++ [a]) (u' := u' ++ [a]) (S_snoc hS a)
      simpa using h

end States

/-! ## 5. Cutting a refuting word short -/

/-- The bound: the number of sets of profiles. -/
def bound (φ : PLLFormula) : Nat := 2 ^ 2 ^ (subs φ).length

theorem card_states (φ : PLLFormula) :
    Fintype.card (Finset (Fin (subs φ).length → Bool)) = bound φ := by
  rw [Fintype.card_finset, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rfl

/-- Cutting out the part between two prefixes with the same state. -/
theorem cut {φ : PLLFormula} {w : Word} {i j : Nat} (hij : i < j) (hj : j < w.length)
    (hS : S φ (w.take (i + 1)) = S φ (w.take (j + 1))) :
    (w.take (i + 1) ++ w.drop (j + 1)) ≠ [] ∧
      (w.take (i + 1) ++ w.drop (j + 1)).length < w.length ∧
      (∀ s ∈ w.take (i + 1) ++ w.drop (j + 1), s ∈ w) ∧
      (Holds φ (w.take (i + 1) ++ w.drop (j + 1)) ↔ Holds φ w) := by
  have hx : w.take (i + 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    omega
  have hxy : w.take (j + 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    omega
  refine ⟨by simp [hx], ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact List.mem_of_mem_take hs
    · exact List.mem_of_mem_drop hs
  · have hw : w ≠ [] := by
      rintro rfl
      simp at hj
    have h1 := S_append (w.drop (j + 1)) hS
    rw [List.take_append_drop] at h1
    have h2 := prof_eq_of_S (by simp [hx]) hw h1
    exact (prof_eq_iff.1 h2) φ (self_mem_subs φ)

/-- A refuting word can be cut down to length at most `bound φ`, keeping its
states among those of the original. -/
theorem shorten (φ : PLLFormula) : ∀ (n : Nat) (w : Word), w.length ≤ n → w ≠ [] →
    ¬ Holds φ w →
    ∃ w' : Word, w' ≠ [] ∧ w'.length ≤ bound φ ∧ (∀ s ∈ w', s ∈ w) ∧ ¬ Holds φ w' := by
  intro n
  induction n with
  | zero =>
      intro w hn hw
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hw
  | succ n ih =>
      intro w hn hw hφ
      by_cases hb : w.length ≤ bound φ
      · exact ⟨w, hw, hb, fun _ h => h, hφ⟩
      have hcard : Fintype.card (Finset (Fin (subs φ).length → Bool)) <
          Fintype.card (Fin w.length) := by
        rw [card_states, Fintype.card_fin]
        omega
      obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin w.length => S φ (w.take (k.val + 1))) hcard
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      -- cut, with the smaller index first
      have go : ∀ (i j : Nat), i < j → j < w.length →
          S φ (w.take (i + 1)) = S φ (w.take (j + 1)) →
          ∃ w' : Word, w' ≠ [] ∧ w'.length ≤ bound φ ∧ (∀ s ∈ w', s ∈ w) ∧
            ¬ Holds φ w' := by
        intro i j hij hj hS
        obtain ⟨h1, h2, h3, h4⟩ := cut hij hj hS
        obtain ⟨w', hw', hb', hs', hφ'⟩ := ih _ (by omega) h1 (fun h => hφ (h4.1 h))
        exact ⟨w', hw', hb', fun s hs => h3 s (hs' s hs), hφ'⟩
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact go i.val j.val h j.isLt hij
      · exact go j.val i.val h i.isLt hij.symm

/-! ## 6. States cut down to the atoms of the formula -/

theorem holds_map (M : PLLFormula) (f : State → State)
    (hf : ∀ s, ∀ a ∈ Circuits.atoms M, (a ∈ f s ↔ a ∈ s)) :
    ∀ w : Word, Holds M (w.map f) ↔ Holds M w := by
  induction M with
  | prop a =>
      intro w
      simp only [Holds, List.forall_mem_map]
      exact forall₂_congr fun s _ => hf s a (by simp [Circuits.atoms])
  | falsePLL => intro w; exact Iff.rfl
  | and A B ihA ihB =>
      intro w
      exact and_congr (ihA (fun s a ha => hf s a (by simp [Circuits.atoms, ha])) w)
        (ihB (fun s a ha => hf s a (by simp [Circuits.atoms, ha])) w)
  | or A B ihA ihB =>
      intro w
      exact or_congr (ihA (fun s a ha => hf s a (by simp [Circuits.atoms, ha])) w)
        (ihB (fun s a ha => hf s a (by simp [Circuits.atoms, ha])) w)
  | ifThen A B ihA ihB =>
      intro w
      have hA := ihA (fun s a ha => hf s a (by simp [Circuits.atoms, ha]))
      have hB := ihB (fun s a ha => hf s a (by simp [Circuits.atoms, ha]))
      constructor
      · intro h u hu huw hAu
        exact (hB u).1 (h (u.map f) (by simpa using hu) (huw.map f) ((hA u).2 hAu))
      · intro h u' hu' huw hAu
        obtain ⟨u, hu, rfl⟩ := List.infix_map_iff.1 huw
        exact (hB u).2 (h u (by simpa using hu') hu ((hA u).1 hAu))
  | somehow A _ => intro w; exact Iff.rfl

/-! ## 7. E6 -/

/-- **E6, a bound.** -/
theorem shortRefutation : ShortRefutation bound := by
  intro φ _ hnv
  simp only [CValid, not_forall] at hnv
  obtain ⟨w, hw, hφ⟩ := hnv
  let g : State → State := fun s => s.filter fun a => decide (a ∈ Circuits.atoms φ)
  have hg : ∀ s, ∀ a ∈ Circuits.atoms φ, (a ∈ g s ↔ a ∈ s) := by
    intro s a ha
    simp [g, List.mem_filter, ha]
  have hφ₁ : ¬ Holds φ (w.map g) := fun h => hφ ((holds_map φ g hg w).1 h)
  obtain ⟨w', hw', hb, hs, hφ'⟩ :=
    shorten φ _ (w.map g) le_rfl (by simpa using hw) hφ₁
  refine ⟨w', hw', hb, ?_, hφ'⟩
  intro s hs' a ha
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 (hs s hs')
  exact (List.mem_filter.1 ha).2 |> of_decide_eq_true

/-- The non-empty words of length at most `n` over the alphabet `alph`. -/
def words (alph : List State) : Nat → List Word
  | 0 => []
  | n + 1 => alph.map (fun a => [a]) ++ (words alph n).flatMap fun w => alph.map fun a => a :: w

theorem ne_nil_of_mem_words {alph : List State} :
    ∀ {n : Nat} {w : Word}, w ∈ words alph n → w ≠ []
  | 0, _, h => by simp [words] at h
  | n + 1, w, h => by
      simp only [words, List.mem_append, List.mem_map, List.mem_flatMap] at h
      rcases h with ⟨a, _, rfl⟩ | ⟨v, _, a, _, rfl⟩ <;> simp

theorem mem_words {alph : List State} :
    ∀ {n : Nat} {w : Word}, w ≠ [] → w.length ≤ n → (∀ s ∈ w, s ∈ alph) → w ∈ words alph n
  | 0, w, hw, hn, _ => absurd (List.eq_nil_of_length_eq_zero (by omega)) hw
  | n + 1, a :: v, _, hn, hs => by
      simp only [words, List.mem_append, List.mem_map, List.mem_flatMap]
      rcases eq_or_ne v [] with rfl | hv
      · exact .inl ⟨a, hs a (by simp), rfl⟩
      · refine .inr ⟨v, mem_words hv (by simp at hn; omega) (fun s h => hs s (by simp [h])),
          a, hs a (by simp), rfl⟩

/-- The alphabet of `φ`: the sublists of its atoms. -/
def alphabet (φ : PLLFormula) : List State := (Circuits.atoms φ).sublists

/-- The decision: `φ` holds at every non-empty word of length at most
`bound φ` over the alphabet of `φ`. -/
def cvalidB (φ : PLLFormula) : Bool := (words (alphabet φ) (bound φ)).all (holdsB φ)

/-- **E6, the decision.** -/
theorem decides : Decides cvalidB := by
  intro φ hφ
  constructor
  · intro h
    by_contra hnv
    obtain ⟨w, hw, hb, _, hφw⟩ := shortRefutation φ hφ hnv
    let g : State → State := fun s => (Circuits.atoms φ).filter fun a => decide (a ∈ s)
    have hg : ∀ s, ∀ a ∈ Circuits.atoms φ, (a ∈ g s ↔ a ∈ s) := by
      intro s a ha
      simp [g, List.mem_filter, ha]
    have hmem : w.map g ∈ words (alphabet φ) (bound φ) := by
      apply mem_words (by simpa using hw) (by simpa using hb)
      intro s hs
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hs
      exact List.mem_sublists.2 List.filter_sublist
    have := (List.all_eq_true.1 h) _ hmem
    rw [holdsB_iff, holds_map φ g hg] at this
    exact hφw this
  · intro h
    apply List.all_eq_true.2
    intro w hw
    exact (holdsB_iff φ w).2 (h w (ne_nil_of_mem_words hw))

end PLLND.CircuitPLL.Decide

#certify_structural PLLND.CircuitPLL.Decide.cvalidB
#axioms_within PLLND.CircuitPLL.Decide.bound [propext, Quot.sound]
#axioms_within PLLND.CircuitPLL.Decide.cvalidB [propext, Quot.sound]
#axioms_within PLLND.CircuitPLL.Decide.shortRefutation [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.CircuitPLL.Decide.decides [propext, Classical.choice, Quot.sound]
#axioms_within_file [propext, Classical.choice, Quot.sound]
