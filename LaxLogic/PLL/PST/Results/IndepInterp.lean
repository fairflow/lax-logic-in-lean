import LaxLogic.PLL.PST.Statements

/-!
# PST: three schemas are independent of the other six, by interpretations of `◯`

`Independent .noFail`, `Independent .orDist`, `Independent .bounded`
(`Statements.lean`, §6).

The method.  For a map `m` on formulas, `interp m` replaces `◯` by `m`, from
the inside out, and commutes with everything else.  If `m` has the two rules
of `◯` (`LaxLike m`), `interp m` carries `LaxND` derivations to `LaxND`
derivations (`LaxLike.map`).  If moreover the image of every instance of the
six schemas other than `s` is derivable in `CirD ∅`, hence valid, and the
image of one instance of `s` is not valid, that instance is not derivable
without `s` (`independent_of_interp`).  The images of *split* and *linear* are
instances of *split* and *linear* again, for every `m` that keeps formulas
`∨`-free; the lemma takes care of them.

    schema     m X          the instance              its image, not valid
    noFail     ⊥ ↠ ⊥        ¬◯⊥                       ¬(⊥ ↠ ⊥)
    orDist     ¬¬X          ◯(p ∨ q) ↠ ◯p ∨ ◯q        ¬¬(p ∨ q) ↠ ¬¬p ∨ ¬¬q
    bounded    X            (std p ↠ δ) ↠ δ           ((¬¬p ↠ p) ↠ δ) ↠ δ,   δ := ¬¬p ↠ p

That the three images are not valid is proved from the definition of
`UnboundedValid`, with no evaluation.

The method does not reach *delay* or *wait* with a reading that sends flat
formulas to flat formulas, as these three do (§8).
-/

open PLLFormula

namespace PLLND.PST.IndepInterp
open PLLND.Circuits

/-! ## 1. Reinterpreting `◯` -/

/-- Replace `◯` by `m`, from the inside out. -/
def interp (m : PLLFormula → PLLFormula) : PLLFormula → PLLFormula
  | .prop a => .prop a
  | .falsePLL => .falsePLL
  | .and φ ψ => .and (interp m φ) (interp m ψ)
  | .or φ ψ => .or (interp m φ) (interp m ψ)
  | .ifThen φ ψ => .ifThen (interp m φ) (interp m ψ)
  | .somehow φ => m (interp m φ)

/-- A formula without `◯` is not changed. -/
theorem interp_of_isIPL (m : PLLFormula → PLLFormula) :
    ∀ φ : PLLFormula, isIPL φ → interp m φ = φ
  | .prop _, _ => rfl
  | .falsePLL, _ => rfl
  | .and φ ψ, h => by
      show PLLFormula.and _ _ = _
      rw [interp_of_isIPL m φ h.1, interp_of_isIPL m ψ h.2]
  | .or φ ψ, h => by
      show PLLFormula.or _ _ = _
      rw [interp_of_isIPL m φ h.1, interp_of_isIPL m ψ h.2]
  | .ifThen φ ψ, h => by
      show PLLFormula.ifThen _ _ = _
      rw [interp_of_isIPL m φ h.1, interp_of_isIPL m ψ h.2]
  | .somehow _, h => h.elim

/-- `∨`-free formulas stay `∨`-free, if `m` keeps them so. -/
theorem interp_orFree {m : PLLFormula → PLLFormula} (hm : ∀ X, OrFree X → OrFree (m X)) :
    ∀ φ : PLLFormula, OrFree φ → OrFree (interp m φ)
  | .prop _, _ => trivial
  | .falsePLL, _ => trivial
  | .and φ ψ, h => ⟨interp_orFree hm φ h.1, interp_orFree hm ψ h.2⟩
  | .or _ _, h => h.elim
  | .ifThen φ ψ, h => ⟨interp_orFree hm φ h.1, interp_orFree hm ψ h.2⟩
  | .somehow φ, h => hm _ (interp_orFree hm φ h)

/-- Flat formulas stay flat: they are not changed. -/
theorem interp_flat (m : PLLFormula → PLLFormula) {α : PLLFormula} (h : Flat α) :
    Flat (interp m α) := by
  rw [interp_of_isIPL m α h.2]; exact h

/-- `m` has the two rules of `◯`. -/
structure LaxLike (m : PLLFormula → PLLFormula) : Type where
  /-- `laxIntro` -/
  unit : ∀ {Γ : List PLLFormula} {X : PLLFormula}, LaxND Γ X → LaxND Γ (m X)
  /-- `laxElim` -/
  bind : ∀ {Γ : List PLLFormula} {X Y : PLLFormula},
    LaxND Γ (m X) → LaxND (X :: Γ) (m Y) → LaxND Γ (m Y)

/-- A derivation of PLL becomes a derivation of the images. -/
def LaxLike.map {m : PLLFormula → PLLFormula} (hm : LaxLike m) :
    {Γ : List PLLFormula} → {φ : PLLFormula} →
      LaxND Γ φ → LaxND (Γ.map (interp m)) (interp m φ)
  | _, _, .iden h => .iden (List.mem_map.mpr ⟨_, h, rfl⟩)
  | _, _, .falsoElim φ p => .falsoElim (interp m φ) (hm.map p)
  | _, _, .impIntro p => .impIntro (hm.map p)
  | _, _, .impElim p₁ p₂ => .impElim (hm.map p₁) (hm.map p₂)
  | _, _, .andIntro p₁ p₂ => .andIntro (hm.map p₁) (hm.map p₂)
  | _, _, .andElim1 p => .andElim1 (hm.map p)
  | _, _, .andElim2 p => .andElim2 (hm.map p)
  | _, _, .orIntro1 p => .orIntro1 (hm.map p)
  | _, _, .orIntro2 p => .orIntro2 (hm.map p)
  | _, _, .orElim p₀ p₁ p₂ => .orElim (hm.map p₀) (hm.map p₁) (hm.map p₂)
  | _, _, .laxIntro p => hm.unit (hm.map p)
  | _, _, .laxElim p₁ p₂ => hm.bind (hm.map p₁) (hm.map p₂)

/-! ## 2. The lemma -/

/-- **Independence by a map on formulas.**  If `τ` carries derivations of PLL
to derivations of PLL, the image of every instance of a schema other than `s`
is derivable in `CirD ∅` (hence valid), and the image of an instance `χ₀` of
`s` is not valid, then `χ₀` is not derivable from the other six schemas.  Only
the soundness of `CirD` is used. -/
theorem independent_of_map {s : Schema} (τ : PLLFormula → PLLFormula)
    (hτ : ∀ {Δ : List PLLFormula} {φ : PLLFormula}, LaxND Δ φ →
      Nonempty (LaxND (Δ.map τ) (τ φ)))
    (hax : ∀ {s' : Schema} {χ : PLLFormula}, InstOf s' χ → s' ≠ s → CirD ∅ (τ χ))
    {χ₀ : PLLFormula} (h₀ : InstOf s χ₀) (hnot : ¬ UnboundedValid (τ χ₀)) :
    Independent s := by
  refine ⟨χ₀, h₀, ?_⟩
  rintro ⟨Δ, hΔ, ⟨p⟩⟩
  obtain ⟨q⟩ := hτ p
  refine hnot (cirD_sound (CirD.nd q fun χ' hχ' => ?_))
  obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
  obtain ⟨s', hs', hi⟩ := hΔ χ hχ
  exact hax hi hs'

section Lemma
variable {s : Schema} {m : PLLFormula → PLLFormula}

/-- The image of an instance of a schema other than `s` is derivable: the
images of *split* and *linear* are instances again; the other four are the
hypothesis `hax`. -/
theorem image_derivable (hor : ∀ X, OrFree X → OrFree (m X))
    (hax : ∀ {s' : Schema} {χ : PLLFormula}, InstOf s' χ → s' ≠ s → s' ≠ .split →
      s' ≠ .linear → CirD ∅ (interp m χ))
    {s' : Schema} {χ : PLLFormula} (hi : InstOf s' χ) (hs' : s' ≠ s) :
    CirD ∅ (interp m χ) := by
  cases hi with
  | noFail => exact hax .noFail hs' (by decide) (by decide)
  | orDist φ ψ => exact hax (.orDist φ ψ) hs' (by decide) (by decide)
  | @split A φ ψ hA =>
      show CirD ∅ (.ifThen (.ifThen (interp m A) (.or (interp m φ) (interp m ψ)))
        (.or (.ifThen (interp m A) (interp m φ)) (.ifThen (interp m A) (interp m ψ))))
      exact CirD.ax (.split _ _ (interp_orFree hor A hA))
  | @linear α β D hα hβ hD =>
      show CirD ∅ (byCases' (.ifThen (interp m α) (interp m β))
        (.ifThen (interp m β) (interp m α)) (interp m D))
      exact CirD.ax (.linear (interp_flat m hα) (interp_flat m hβ) (interp_orFree hor D hD))
  | delay hα hβ hD => exact hax (.delay hα hβ hD) hs' (by decide) (by decide)
  | wait hA hC hD => exact hax (.wait hA hC hD) hs' (by decide) (by decide)
  | bounded hα hC => exact hax (.bounded hα hC) hs' (by decide) (by decide)

/-- **Independence by interpretation.**  Let `m` have the rules of `◯` and keep
formulas `∨`-free.  If the image under `interp m` of every instance of the
schemas other than `s` (and other than *split* and *linear*, whose images are
instances again) is derivable, and the image of an instance `χ₀` of `s` is not
valid, then `χ₀` is not derivable from the other six schemas. -/
theorem independent_of_interp (hm : LaxLike m) (hor : ∀ X, OrFree X → OrFree (m X))
    (hax : ∀ {s' : Schema} {χ : PLLFormula}, InstOf s' χ → s' ≠ s → s' ≠ .split →
      s' ≠ .linear → CirD ∅ (interp m χ))
    {χ₀ : PLLFormula} (h₀ : InstOf s χ₀) (hnot : ¬ UnboundedValid (interp m χ₀)) :
    Independent s :=
  independent_of_map (interp m) (fun p => ⟨hm.map p⟩) (image_derivable hor hax) h₀ hnot

end Lemma

/-! ## 3. What is not valid

From the definition of `UnboundedValid`.  A solution of `¬¬X` carries no
information (its type has one element), so a solution of `¬¬X ↠ …` is one fixed
value, to be tested on a designed execution. -/

/-- If `A ↠ B` and `A` are valid, so is `B`. -/
theorem valid_mp {A B : PLLFormula} (h : UnboundedValid (.ifThen A B))
    (hA : UnboundedValid A) : UnboundedValid B := fun S lit =>
  (h S lit).elim fun f hf => (hA S lit).elim fun a ha => ⟨f a, fun V => hf V 0 a (ha V)⟩

/-- `¬¬X` is solved when, from every time on, `X` is solved at some later time. -/
theorem solves_notNot {S : Type} {lit : Reading S} {X : PLLFormula} {V : Exec S}
    (e : LSol (notPLL (notPLL X)))
    (h : ∀ t, ∃ u c, LSolves lit X c (shift (shift V t) u)) :
    LSolves lit (notPLL (notPLL X)) e V :=
  fun t _ hd => (h t).elim fun u hu => hu.elim fun c hc => hd u c hc

/-- `¬¬X` is not solved when `X` is solved at no time. -/
theorem not_solves_notNot {S : Type} {lit : Reading S} {X : PLLFormula} {V : Exec S}
    (e : LSol (notPLL (notPLL X)))
    (h : ∀ u c, ¬ LSolves lit X c (shift (shift V 0) u)) :
    ¬ LSolves lit (notPLL (notPLL X)) e V :=
  fun he => he 0 (fun _ => ()) fun u c hc => h u c hc

/-- `¬(⊥ ↠ ⊥)` is not valid. -/
theorem not_valid_not_true : ¬ UnboundedValid (notPLL truePLL) := by
  intro h
  obtain ⟨d, hd⟩ := h Unit fun _ => ((), true)
  exact hd (fun _ _ => true) 0 (fun x => x) fun _ _ h => h

/-- Every signal is false at time 0 and true from time 1 on. -/
def lateExec : Exec String := fun _ x => decide (1 ≤ x)

/-- `¬¬p ↠ p` is not valid: in `lateExec`, `p` is true from time 1 on, and not
at time 0. -/
theorem not_valid_notNot_elim (p : String) :
    ¬ UnboundedValid (.ifThen (notPLL (notPLL (.prop p))) (.prop p)) := by
  intro h
  obtain ⟨d, hd⟩ := h String pos
  have e₀ : LSol (notPLL (notPLL (.prop p))) := fun _ => ()
  have h₁ : LSolves pos (notPLL (notPLL (.prop p))) e₀ (shift lateExec 0) :=
    solves_notNot e₀ fun t => ⟨1, (), fun x => decide_eq_true (by omega : 1 ≤ x + 1 + t + 0)⟩
  have h₂ : LSolves pos (.prop p) (d e₀) (shift lateExec 0) := hd lateExec 0 e₀ h₁
  have h₃ := h₂ 0
  simp [shift, lateExec] at h₃

/-- The signal `a` is true and every other signal is false, at all times. -/
def onlyExec (a : String) : Exec String := fun s _ => decide (s = a)

/-- `¬¬(p ∨ q) ↠ ¬¬p ∨ ¬¬q` is not valid, for two atoms `p`, `q`: a solution
picks a side for every execution at once; if it picks `¬¬p`, it fails where
`q` alone is true, and the other way round. -/
theorem not_valid_notNot_or {p q : String} (hpq : p ≠ q) :
    ¬ UnboundedValid (.ifThen (notPLL (notPLL (.or (.prop p) (.prop q))))
      (.or (notPLL (notPLL (.prop p))) (notPLL (notPLL (.prop q))))) := by
  intro h
  obtain ⟨d, hd⟩ := h String pos
  have e₀ : LSol (notPLL (notPLL (.or (.prop p) (.prop q)))) := fun _ => ()
  -- where `a` alone is true, `¬¬b` is not solved, for `b ≠ a`
  have no : ∀ a b : String, b ≠ a → ∀ e : LSol (notPLL (notPLL (.prop b))),
      ¬ LSolves pos (notPLL (notPLL (.prop b))) e (shift (onlyExec a) 0) :=
    fun a b hba e => not_solves_notNot e fun u c hc => by
      have h₀ := hc 0
      simp [shift, onlyExec, hba] at h₀
  -- the premise is solved where `p` alone is true, and where `q` alone is true
  have yes_p : LSolves pos (notPLL (notPLL (.or (.prop p) (.prop q)))) e₀
      (shift (onlyExec p) 0) :=
    solves_notNot e₀ fun t => ⟨0, .inl (), fun x => by simp [shift, onlyExec]⟩
  have yes_q : LSolves pos (notPLL (notPLL (.or (.prop p) (.prop q)))) e₀
      (shift (onlyExec q) 0) :=
    solves_notNot e₀ fun t => ⟨0, .inr (), fun x => by simp [shift, onlyExec]⟩
  -- the solution picks a side once
  rcases hside : d e₀ with e | e
  · have h₁ := hd (onlyExec q) 0 e₀ yes_q
    rw [hside] at h₁
    exact no q p hpq e h₁
  · have h₁ := hd (onlyExec p) 0 e₀ yes_p
    rw [hside] at h₁
    exact no p q hpq.symm e h₁

/-! ## 4. Derivations in `CirD` used below -/

theorem imp_self {Γ : Set PLLFormula} (A : PLLFormula) : CirD Γ (.ifThen A A) :=
  CirD.ded CirD.self

/-- `[¬¬α ↠ ¬¬β | (¬¬α ↠ ¬¬β) ↠ ¬¬α] D`, from *linear* at `α`, `¬α`: if
`α ↠ ¬α` then `¬α`, and the first case holds; if `¬α ↠ α` then `¬¬α`, and the
second holds. -/
theorem delay_notNot {α : PLLFormula} (β : PLLFormula) {D : PLLFormula} (hα : Flat α)
    (hD : OrFree D) :
    CirD ∅ (byCases' (.ifThen (notPLL (notPLL α)) (notPLL (notPLL β)))
      (.ifThen (.ifThen (notPLL (notPLL α)) (notPLL (notPLL β))) (notPLL (notPLL α))) D) := by
  have lin : CAx (byCases' (.ifThen α (notPLL α)) (.ifThen (notPLL α) α) D) :=
    .linear hα ⟨⟨hα.1, trivial⟩, hα.2, trivial⟩ hD
  refine CirD.ded (CirD.ded (((CirD.ax lin).mp ?_).mp ?_))
  · -- `(α ↠ ¬α) ↠ D`
    refine CirD.ded (CirD.self.wk.wk.mp (CirD.ded (CirD.exfalso (CirD.self.mp ?_))))
    exact CirD.ded ((CirD.self.wk.wk.mp CirD.self).mp CirD.self)
  · -- `(¬α ↠ α) ↠ D`
    refine CirD.ded (CirD.self.wk.mp (CirD.ded (CirD.ded ?_)))
    exact CirD.self.mp (CirD.self.wk.wk.mp CirD.self)

/-- `[α ↠ β | (α ↠ β) ↠ α] D`, from *linear* at `α ↠ β`, `α`: the first case of
*linear* is the second here, and `α ↠ (α ↠ β)` gives `α ↠ β`. -/
theorem delay_self {α β D : PLLFormula} (hα : Flat α) (hβ : Flat β) (hD : OrFree D) :
    CirD ∅ (byCases' (.ifThen α β) (.ifThen (.ifThen α β) α) D) := by
  have lin : CAx (byCases' (.ifThen (.ifThen α β) α) (.ifThen α (.ifThen α β)) D) :=
    .linear ⟨⟨hα.1, hβ.1⟩, hα.2, hβ.2⟩ hα hD
  refine CirD.ded (CirD.ded (((CirD.ax lin).mp CirD.self).mp ?_))
  exact CirD.ded (CirD.self.wk.wk.mp (CirD.ded ((CirD.self.wk.mp CirD.self).mp CirD.self)))

/-! ## 5. *noFail*: `◯` as truth -/

/-- `◯X` read as `⊥ ↠ ⊥`. -/
abbrev asTrue (_ : PLLFormula) : PLLFormula := truePLL

def laxLike_asTrue : LaxLike asTrue where
  unit _ := .impIntro (.iden (List.mem_cons_self ..))
  bind _ _ := .impIntro (.iden (List.mem_cons_self ..))

/-- The images of *orDist*, *delay*, *wait* and *bounded*: `◯` has become true. -/
theorem asTrue_image {s' : Schema} {χ : PLLFormula} (h : InstOf s' χ) (hs : s' ≠ .noFail)
    (hsp : s' ≠ .split) (hli : s' ≠ .linear) : CirD ∅ (interp asTrue χ) := by
  cases h with
  | noFail => exact absurd rfl hs
  | orDist φ ψ =>
      show CirD ∅ (.ifThen truePLL (.or truePLL truePLL))
      exact CirD.ded (CirD.or_left (imp_self _))
  | split φ ψ hA => exact absurd rfl hsp
  | linear hα hβ hD => exact absurd rfl hli
  | @delay α β D hα hβ hD =>
      show CirD ∅ (byCases' (.ifThen truePLL truePLL)
        (.ifThen (.ifThen truePLL truePLL) truePLL) (interp asTrue D))
      exact CirD.ded (CirD.ded (CirD.self.wk.mp (imp_self _)))
  | @wait A C D hA hC hD =>
      show CirD ∅ (.ifThen truePLL (byCases' (interp asTrue A)
        (.ifThen (notPLL (notPLL (interp asTrue C))) truePLL) (interp asTrue D)))
      exact CirD.ded (CirD.ded (CirD.ded (CirD.self.mp (CirD.ded (imp_self _)))))
  | @bounded α C hα hC =>
      show CirD ∅ (.ifThen (.ifThen (.ifThen (notPLL (notPLL (interp asTrue C))) truePLL)
        (interp asTrue α)) (interp asTrue α))
      exact CirD.ded (CirD.self.mp (CirD.ded (imp_self _)))

/-- The image of `¬◯⊥` is `¬(⊥ ↠ ⊥)`. -/
example : interp asTrue (notPLL (.somehow .falsePLL)) = notPLL truePLL := rfl

/-- **`¬◯⊥` is independent** of the other six schemas. -/
theorem independent_noFail : Independent .noFail :=
  independent_of_interp (m := asTrue) laxLike_asTrue (fun _ _ => ⟨trivial, trivial⟩)
    asTrue_image .noFail not_valid_not_true

/-! ## 6. *orDist*: `◯` as double negation -/

/-- `◯X` read as `¬¬X`. -/
abbrev asNotNot (X : PLLFormula) : PLLFormula := notPLL (notPLL X)

def laxLike_asNotNot : LaxLike asNotNot where
  unit p := .impIntro (.impElim (.iden (List.mem_cons_self ..)) (p.weaken _))
  bind p₁ p₂ := .impIntro (.impElim (p₁.weaken _) (.impIntro (.impElim
    (p₂.rename (LaxND.rename.consMono fun _ h => List.mem_cons_of_mem _ h))
    (.iden (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))

/-- The images of *noFail*, *delay*, *wait* and *bounded*. -/
theorem asNotNot_image {s' : Schema} {χ : PLLFormula} (h : InstOf s' χ) (hs : s' ≠ .orDist)
    (hsp : s' ≠ .split) (hli : s' ≠ .linear) : CirD ∅ (interp asNotNot χ) := by
  cases h with
  | noFail =>
      show CirD ∅ (notPLL (notPLL (notPLL .falsePLL)))
      exact CirD.ded (CirD.self.mp (imp_self _))
  | orDist φ ψ => exact absurd rfl hs
  | split φ ψ hA => exact absurd rfl hsp
  | linear hα hβ hD => exact absurd rfl hli
  | @delay α β D hα hβ hD =>
      show CirD ∅ (byCases'
        (.ifThen (notPLL (notPLL (interp asNotNot α))) (notPLL (notPLL (interp asNotNot β))))
        (.ifThen
          (.ifThen (notPLL (notPLL (interp asNotNot α))) (notPLL (notPLL (interp asNotNot β))))
          (notPLL (notPLL (interp asNotNot α))))
        (interp asNotNot D))
      exact delay_notNot _ (interp_flat _ hα)
        (interp_orFree (m := asNotNot) (fun _ h => ⟨⟨h, trivial⟩, trivial⟩) D hD)
  | @wait A C D hA hC hD =>
      show CirD ∅ (.ifThen (notPLL (notPLL (interp asNotNot A))) (byCases' (interp asNotNot A)
        (.ifThen (notPLL (notPLL (interp asNotNot C))) (notPLL (notPLL (interp asNotNot C))))
        (interp asNotNot D)))
      exact CirD.ded (CirD.ded (CirD.ded (CirD.self.mp (imp_self _))))
  | @bounded α C hα hC =>
      show CirD ∅ (.ifThen (.ifThen
        (.ifThen (notPLL (notPLL (interp asNotNot C))) (notPLL (notPLL (interp asNotNot C))))
        (interp asNotNot α)) (interp asNotNot α))
      exact CirD.ded (CirD.self.mp (imp_self _))

/-- The image of `◯(p ∨ q) ↠ ◯p ∨ ◯q` is `¬¬(p ∨ q) ↠ ¬¬p ∨ ¬¬q`. -/
example (p q : String) :
    interp asNotNot (.ifThen (.somehow (.or (.prop p) (.prop q)))
      (.or (.somehow (.prop p)) (.somehow (.prop q)))) =
    .ifThen (notPLL (notPLL (.or (.prop p) (.prop q))))
      (.or (notPLL (notPLL (.prop p))) (notPLL (notPLL (.prop q)))) := rfl

/-- **`◯(φ ∨ ψ) ↠ ◯φ ∨ ◯ψ` is independent** of the other six schemas.  The
instance: `φ := p`, `ψ := q`, two atoms. -/
theorem independent_orDist : Independent .orDist :=
  independent_of_interp (m := asNotNot) laxLike_asNotNot (fun _ h => ⟨⟨h, trivial⟩, trivial⟩)
    asNotNot_image (.orDist (.prop "p") (.prop "q")) (not_valid_notNot_or (by decide))

/-! ## 7. *bounded*: `◯` erased -/

/-- `◯X` read as `X`. -/
abbrev asSelf (X : PLLFormula) : PLLFormula := X

/-- `interp asSelf` is the erasure of `◯` (`erase`, `NDCore.lean`). -/
theorem interp_asSelf : ∀ φ : PLLFormula, interp asSelf φ = erase φ
  | .prop _ => rfl
  | .falsePLL => rfl
  | .and φ ψ => by
      show PLLFormula.and _ _ = PLLFormula.and _ _
      rw [interp_asSelf φ, interp_asSelf ψ]
  | .or φ ψ => by
      show PLLFormula.or _ _ = PLLFormula.or _ _
      rw [interp_asSelf φ, interp_asSelf ψ]
  | .ifThen φ ψ => by
      show PLLFormula.ifThen _ _ = PLLFormula.ifThen _ _
      rw [interp_asSelf φ, interp_asSelf ψ]
  | .somehow φ => interp_asSelf φ

def laxLike_asSelf : LaxLike asSelf where
  unit p := p
  bind p₁ p₂ := .impElim (.impIntro p₂) p₁

/-- The images of *noFail*, *orDist*, *delay* and *wait*. -/
theorem asSelf_image {s' : Schema} {χ : PLLFormula} (h : InstOf s' χ) (hs : s' ≠ .bounded)
    (hsp : s' ≠ .split) (hli : s' ≠ .linear) : CirD ∅ (interp asSelf χ) := by
  cases h with
  | noFail =>
      show CirD ∅ (notPLL .falsePLL)
      exact imp_self _
  | orDist φ ψ =>
      show CirD ∅ (.ifThen (.or (interp asSelf φ) (interp asSelf ψ))
        (.or (interp asSelf φ) (interp asSelf ψ)))
      exact imp_self _
  | split φ ψ hA => exact absurd rfl hsp
  | linear hα hβ hD => exact absurd rfl hli
  | @delay α β D hα hβ hD =>
      show CirD ∅ (byCases' (.ifThen (interp asSelf α) (interp asSelf β))
        (.ifThen (.ifThen (interp asSelf α) (interp asSelf β)) (interp asSelf α))
        (interp asSelf D))
      exact delay_self (interp_flat _ hα) (interp_flat _ hβ)
        (interp_orFree (m := asSelf) (fun _ h => h) D hD)
  | @wait A C D hA hC hD =>
      show CirD ∅ (.ifThen (interp asSelf A) (byCases' (interp asSelf A)
        (.ifThen (notPLL (notPLL (interp asSelf C))) (interp asSelf C)) (interp asSelf D)))
      exact CirD.ded (CirD.ded (CirD.ded (CirD.self.wk.mp CirD.self.wk.wk)))
  | bounded hα hC => exact absurd rfl hs

/-- `((¬¬p ↠ p) ↠ δ) ↠ δ` with `δ := ¬¬p ↠ p` is not valid: its premise is. -/
theorem not_valid_bounded_image (p : String) :
    ¬ UnboundedValid (.ifThen
      (.ifThen (.ifThen (notPLL (notPLL (.prop p))) (.prop p))
        (.ifThen (notPLL (notPLL (.prop p))) (.prop p)))
      (.ifThen (notPLL (notPLL (.prop p))) (.prop p))) := fun h =>
  not_valid_notNot_elim p (valid_mp h (cirD_sound (imp_self _)))

/-- The image of `(std p ↠ δ) ↠ δ` is `((¬¬p ↠ p) ↠ δ) ↠ δ`, for `δ := ¬¬p ↠ p`. -/
example (p : String) :
    interp asSelf (.ifThen
      (.ifThen (std (.prop p)) (.ifThen (notPLL (notPLL (.prop p))) (.prop p)))
      (.ifThen (notPLL (notPLL (.prop p))) (.prop p))) =
    .ifThen
      (.ifThen (.ifThen (notPLL (notPLL (.prop p))) (.prop p))
        (.ifThen (notPLL (notPLL (.prop p))) (.prop p)))
      (.ifThen (notPLL (notPLL (.prop p))) (.prop p)) := rfl

/-- **`(std C ↠ α) ↠ α` is independent** of the other six schemas.  The
instance: `C := p`, `α := ¬¬p ↠ p`. -/
theorem independent_bounded : Independent .bounded :=
  independent_of_interp (m := asSelf) laxLike_asSelf (fun _ h => h) asSelf_image
    (.bounded (α := .ifThen (notPLL (notPLL (.prop "p"))) (.prop "p")) (C := .prop "p")
      ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ trivial)
    (not_valid_bounded_image "p")

/-! ## 8. Where the method stops

The three readings above send flat formulas to flat formulas.  No such reading
separates *delay* or *wait*: the image of every instance of *delay* is
derivable from *linear*, and the image of every instance of *wait* is
derivable once the images of the instances of *bounded* are.  So for
`s := delay` and for `s := wait` the hypotheses of `independent_of_map` are not
met by `interp m` for any such `m`: a reading whose values contain `◯`, or
another method, is needed.  These three lemmas are not goals of the campaign. -/

/-- If `m` sends flat formulas to flat formulas, the image of a `∨`-free
formula is flat. -/
theorem interp_flat_of_orFree {m : PLLFormula → PLLFormula} (hm : ∀ X, Flat X → Flat (m X)) :
    ∀ φ : PLLFormula, OrFree φ → Flat (interp m φ)
  | .prop _, _ => ⟨trivial, trivial⟩
  | .falsePLL, _ => ⟨trivial, trivial⟩
  | .and φ ψ, h =>
      have hφ := interp_flat_of_orFree hm φ h.1
      have hψ := interp_flat_of_orFree hm ψ h.2
      ⟨⟨hφ.1, hψ.1⟩, hφ.2, hψ.2⟩
  | .or _ _, h => h.elim
  | .ifThen φ ψ, h =>
      have hφ := interp_flat_of_orFree hm φ h.1
      have hψ := interp_flat_of_orFree hm ψ h.2
      ⟨⟨hφ.1, hψ.1⟩, hφ.2, hψ.2⟩
  | .somehow φ, h => hm _ (interp_flat_of_orFree hm φ h)

/-- The image of every instance of *delay* is derivable, from *linear*
(`delay_self`). -/
theorem delay_image_of_flat {m : PLLFormula → PLLFormula} (hm : ∀ X, Flat X → Flat (m X))
    {χ : PLLFormula} (h : InstOf .delay χ) : CirD ∅ (interp m χ) := by
  cases h with
  | @delay α β D hα hβ hD =>
      show CirD ∅ (byCases' (.ifThen (m (interp m α)) (m (interp m β)))
        (.ifThen (.ifThen (m (interp m α)) (m (interp m β))) (m (interp m α))) (interp m D))
      exact delay_self (hm _ (interp_flat m hα)) (hm _ (interp_flat m hβ))
        (interp_flat_of_orFree hm D hD).1

/-- If the images of the instances of *bounded* are derivable, so is
`¬¬C ↠ m C` for flat `C` with `m C` flat: the image of *bounded* at `C` and
`α := ¬¬C ↠ m C` is `(α ↠ α) ↠ α`. -/
theorem std_image_of_bounded {m : PLLFormula → PLLFormula}
    (hb : ∀ {χ : PLLFormula}, InstOf .bounded χ → CirD ∅ (interp m χ))
    {C : PLLFormula} (hC : Flat C) (hmC : Flat (m C)) :
    CirD ∅ (.ifThen (notPLL (notPLL C)) (m C)) := by
  have hX : Flat (.ifThen (notPLL (notPLL C)) (m C)) :=
    ⟨⟨⟨⟨hC.1, trivial⟩, trivial⟩, hmC.1⟩, ⟨⟨hC.2, trivial⟩, trivial⟩, hmC.2⟩
  have h : CirD ∅ (.ifThen
      (.ifThen (.ifThen (notPLL (notPLL (interp m C))) (m (interp m C)))
        (interp m (.ifThen (notPLL (notPLL C)) (m C))))
      (interp m (.ifThen (notPLL (notPLL C)) (m C)))) := hb (.bounded hX hC.1)
  rw [interp_of_isIPL m C hC.2, interp_of_isIPL m _ hX.2] at h
  exact h.mp (imp_self _)

/-- The image of every instance of *wait* is derivable, if the images of the
instances of *bounded* are: the second case of *wait* is then derivable. -/
theorem wait_image_of_flat {m : PLLFormula → PLLFormula} (hm : ∀ X, Flat X → Flat (m X))
    (hb : ∀ {χ : PLLFormula}, InstOf .bounded χ → CirD ∅ (interp m χ))
    {χ : PLLFormula} (h : InstOf .wait χ) : CirD ∅ (interp m χ) := by
  cases h with
  | @wait A C D hA hC hD =>
      have hC' : Flat (interp m C) := interp_flat_of_orFree hm C hC
      have hX : CirD ∅ (.ifThen (notPLL (notPLL (interp m C))) (m (interp m C))) :=
        std_image_of_bounded hb hC' (hm _ hC')
      show CirD ∅ (.ifThen (m (interp m A)) (byCases' (interp m A)
        (.ifThen (notPLL (notPLL (interp m C))) (m (interp m C))) (interp m D)))
      exact CirD.ded (CirD.ded (CirD.ded (CirD.self.mp hX.wk.wk.wk)))

end PLLND.PST.IndepInterp

#axioms_within PLLND.PST.IndepInterp.independent_noFail [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.IndepInterp.independent_orDist [propext, Classical.choice, Quot.sound]
#axioms_within PLLND.PST.IndepInterp.independent_bounded [propext, Classical.choice, Quot.sound]
