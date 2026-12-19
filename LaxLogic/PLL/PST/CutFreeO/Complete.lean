import LaxLogic.PLL.PST.CutFreeO.Sound
import LaxLogic.PLL.PST.CutFree.Complete

/-!
# PST stage 5, task 2: completeness of the calculus `H` (D2), in part

A sequent derivable in St is derivable in `H` (with the comparison set and
the bound set of the end sequent), by the three stages of task 1
(`CutFree/Complete.lean`), now with `◯`:

* **The left stage** (`left_stage`): every context formula with `∨` is split
  by *Split*; the members of its normal form `dnf` are `∨`-free.
* **The right stage** (`right_stage`), by induction on the goal: `∧R`; `∨R`,
  the disjunct chosen by the disjunction property of `∨`-free contexts
  (`dp_orFree`, from *split* and the disjunction property of St); `↠R`, then
  *Split* on the antecedent if it has a `∨`; for a goal `◯D` with `D` not
  `∨`-free, `◯∨R` to the `◯α`, `α ∈ dnf D`, derivable by the disjunction
  property (`◯` distributes over `∨`: *orDist*, *noFail*).
* **The leaves.**  `F ⇒ C` with `F` `∨`-free.
  - `C` an atom or `⊥` (`flat_leaf`): *Bounded* on the bodies of the
    `◯`-subformulas of `F`; *Lin* on every pair of subformulas of the
    `nn`-images of `F ⇒ C` (`◯` written `¬¬`).  At each leaf, the canonical
    chain of task 1 (`chain_complete`) over the `nn`-images gives
    `IPC ⊢ Θ, nn F ⇒ C`: on a frame without waiting worlds, a formula and its
    `nn`-image are true at the same worlds (`tr_nn`).  In PLL,
    `std c` (for the bodies `c`) and `¬◯⊥` derive `f ↠ nn f` (`nn_equivL`);
    so `PLL ⊢ ¬◯⊥, Θ, std's, F ⇒ C`; cut elimination for G3iLL gives a
    cut-free derivation, and it is one of `H` once each `↠L` on `¬◯⊥` is read
    as *NoFail* (`sc_embed`).
  - `C = ◯D`, `D` `∨`-free: OPEN.  This file proves completeness from the
    obligation `OLeaf` for these leaves (`d2_of_oleaf`), and outright for the
    goals with no strictly positive `◯` (`d2_noPosO`).
-/

open PLLFormula

namespace PLLND.PST.CutFreeO
open PLLND.Circuits PLLND.PST.Fragment
open PLLND.PST.CutFree (dnf sub cl₀ orFreeB orFreeB_iff dnf_orFree dnf_ne set_cons
  mem_sub_self sub_trans sub_orFree sub_flat mem_cl₀_sub mem_cl₀_dnf mem_cl₀_root
  impChain conjL impChain_orFree chain_complete frame frame_isFrame Le mem_sub_left)

/-! ## 1. PLL derivations from lists -/

/-- Derivable in PLL (no axioms) from the list `T`. -/
abbrev LD (T : List PLLFormula) (φ : PLLFormula) : Prop := Nonempty (LaxND T φ)

namespace LD
variable {T : List PLLFormula} {A B φ : PLLFormula}

theorem hyp (h : φ ∈ T) : LD T φ := ⟨.iden h⟩
theorem self : LD (A :: T) A := hyp (List.mem_cons_self ..)
theorem wk (h : LD T B) : LD (A :: T) B :=
  Nonempty.elim h fun p => ⟨p.rename fun _ h => List.mem_cons_of_mem _ h⟩
theorem mp (h : LD T (.ifThen A B)) (h' : LD T A) : LD T B :=
  Nonempty.elim h fun p => Nonempty.elim h' fun q => ⟨.impElim p q⟩
theorem ded (h : LD (A :: T) B) : LD T (.ifThen A B) :=
  Nonempty.elim h fun p => ⟨.impIntro p⟩
theorem and_intro (h : LD T A) (h' : LD T B) : LD T (.and A B) :=
  Nonempty.elim h fun p => Nonempty.elim h' fun q => ⟨.andIntro p q⟩
theorem and_left (h : LD T (.and A B)) : LD T A := Nonempty.elim h fun p => ⟨.andElim1 p⟩
theorem and_right (h : LD T (.and A B)) : LD T B := Nonempty.elim h fun p => ⟨.andElim2 p⟩
theorem lax (h : LD T A) : LD T (.somehow A) := Nonempty.elim h fun p => ⟨.laxIntro p⟩
theorem bind (h : LD T (.somehow A)) (h' : LD (A :: T) (.somehow B)) : LD T (.somehow B) :=
  Nonempty.elim h fun p => Nonempty.elim h' fun q => ⟨.laxElim p q⟩

/-- Substitution of derivable premisses. -/
theorem subst : ∀ {Δ : List PLLFormula} {φ : PLLFormula}, LaxND Δ φ →
    (∀ χ ∈ Δ, LD T χ) → LD T φ
  | [], _, p, _ => ⟨p.rename fun _ h => absurd h List.not_mem_nil⟩
  | χ :: _, _, p, h => mp (subst (.impIntro p) fun _ hχ => h _ (List.mem_cons_of_mem _ hχ))
      (h χ (List.mem_cons_self ..))

end LD

/-- `¬◯⊥`. -/
abbrev nf : PLLFormula := notPLL (.somehow .falsePLL)

/-- **`◯` as `¬¬`, in PLL**: from `¬◯⊥` and `std c` for the bodies `c` of the
`◯`-subformulas, an `∨`-free formula and its `nn`-image derive each other. -/
theorem nn_equivL {T : List PLLFormula} (hnf : nf ∈ T) :
    ∀ A : PLLFormula, OrFree A → (∀ c, .somehow c ∈ sub A → std c ∈ T) →
      LD T (.ifThen A (nn A)) ∧ LD T (.ifThen (nn A) A) := by
  intro A
  induction A with
  | prop p => exact fun _ _ => ⟨LD.ded LD.self, LD.ded LD.self⟩
  | falsePLL => exact fun _ _ => ⟨LD.ded LD.self, LD.ded LD.self⟩
  | and φ ψ ihφ ihψ =>
      intro hA hs
      have hφ := ihφ hA.1 fun c h => hs c (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have hψ := ihψ hA.2 fun c h => hs c (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      exact ⟨LD.ded (LD.and_intro (LD.mp (LD.wk hφ.1) (LD.and_left LD.self))
          (LD.mp (LD.wk hψ.1) (LD.and_right LD.self))),
        LD.ded (LD.and_intro (LD.mp (LD.wk hφ.2) (LD.and_left LD.self))
          (LD.mp (LD.wk hψ.2) (LD.and_right LD.self)))⟩
  | or φ ψ => exact fun hA => hA.elim
  | ifThen φ ψ ihφ ihψ =>
      intro hA hs
      have hφ := ihφ hA.1 fun c h => hs c (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have hψ := ihψ hA.2 fun c h => hs c (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      exact ⟨LD.ded (LD.ded (LD.mp (LD.wk (LD.wk hψ.1))
          (LD.mp (LD.wk LD.self) (LD.mp (LD.wk (LD.wk hφ.2)) LD.self)))),
        LD.ded (LD.ded (LD.mp (LD.wk (LD.wk hψ.2))
          (LD.mp (LD.wk LD.self) (LD.mp (LD.wk (LD.wk hφ.1)) LD.self))))⟩
  | somehow φ ih =>
      intro hA hs
      have hφ := ih hA fun c h => hs c (List.mem_cons_of_mem _ h)
      have hstd : std φ ∈ T := hs φ (List.mem_cons_self ..)
      refine ⟨LD.ded (LD.ded (LD.mp (LD.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hnf)))
          (LD.bind (LD.wk LD.self) (LD.lax (LD.mp (LD.wk LD.self)
            (LD.mp (LD.wk (LD.wk (LD.wk hφ.1))) LD.self)))))), ?_⟩
      exact LD.ded (LD.mp (LD.wk (LD.hyp hstd)) (LD.ded (LD.mp (LD.wk LD.self)
        (LD.ded (LD.mp (LD.wk LD.self) (LD.mp (LD.wk (LD.wk (LD.wk hφ.2))) LD.self))))))

theorem nn_isIPL : ∀ {φ : PLLFormula}, isIPL φ → nn φ = φ
  | .prop _, _ => rfl
  | .falsePLL, _ => rfl
  | .and _ _, h => congrArg₂ PLLFormula.and (nn_isIPL h.1) (nn_isIPL h.2)
  | .or _ _, h => congrArg₂ PLLFormula.or (nn_isIPL h.1) (nn_isIPL h.2)
  | .ifThen _ _, h => congrArg₂ PLLFormula.ifThen (nn_isIPL h.1) (nn_isIPL h.2)
  | .somehow _, h => h.elim

theorem nn_impChain : ∀ (F : List PLLFormula) (C : PLLFormula),
    nn (impChain F C) = impChain (F.map nn) (nn C)
  | [], _ => rfl
  | γ :: F, C => congrArg (PLLFormula.ifThen (nn γ)) (nn_impChain F C)

/-! ## 2. Frames without waiting worlds -/

/-- On a frame with no waiting worlds, `◯` is `¬¬` at every world. -/
theorem tr_nn {𝒞 : Finset (Finset String)} (hF : IsFrame 𝒞 ∅) :
    ∀ (φ : PLLFormula) {X : Finset String}, X ∈ 𝒞 →
      (Tr 𝒞 ∅ φ true X ↔ Tr 𝒞 ∅ (nn φ) true X) := by
  intro φ
  induction φ with
  | prop _ => exact fun _ => Iff.rfl
  | falsePLL => exact fun _ => Iff.rfl
  | and φ ψ ihφ ihψ => exact fun hX => and_congr (ihφ hX) (ihψ hX)
  | or φ ψ ihφ ihψ => exact fun hX => or_congr (ihφ hX) (ihψ hX)
  | ifThen φ ψ ihφ ihψ =>
      intro X _
      constructor
      · rintro ⟨h, -⟩
        exact ⟨fun Y hY hXY hφ => (ihψ hY).1 (h Y hY hXY ((ihφ hY).2 hφ)),
          fun e => Bool.noConfusion e⟩
      · rintro ⟨h, -⟩
        exact ⟨fun Y hY hXY hφ => (ihψ hY).2 (h Y hY hXY ((ihφ hY).1 hφ)),
          fun e => Bool.noConfusion e⟩
  | somehow φ ih =>
      intro X hX
      constructor
      · rintro (⟨-, Y, hY, -, h⟩ | ⟨e, -⟩)
        · have h' := (ih hY).1 h
          refine ⟨fun Z hZ _ hn => ?_, fun e => Bool.noConfusion e⟩
          rcases hF.1 Y hY Z hZ with hYZ | hZY
          · exact hn.1 Z hZ (subset_refl _) (Tr.mono hF (nn φ) hYZ hZ (fun _ => rfl) h')
          · exact hn.1 Y hY hZY h'
        · exact Bool.noConfusion e
      · rintro ⟨h, -⟩
        by_contra hcon
        exact h X hX (subset_refl _) ⟨fun Y hY hXY hφ =>
          hcon (.inl ⟨rfl, Y, hY, hXY, (ih hY).2 hφ⟩), fun e => Bool.noConfusion e⟩

theorem cirD_close : ∀ (F : List PLLFormula) {S : Set PLLFormula} {C : PLLFormula},
    CirD (S ∪ {x | x ∈ F}) C → CirD S (impChain F C)
  | [], S, _, h => h.mono fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · exact absurd hx List.not_mem_nil
  | γ :: F, S, _, h => CirD.ded (cirD_close F (h.mono fun x hx => by
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons, Set.mem_insert_iff] at hx ⊢
      tauto))

/-- A sequent of `∨`-free formulas derivable in St holds in every frame. -/
theorem valid_of_cirD {F : List PLLFormula} {C : PLLFormula} (hF : ∀ f ∈ F, OrFree f)
    (hC : OrFree C) (h : CirD {x | x ∈ F} C) {𝒞 ℰ : Finset (Finset String)}
    (hFr : IsFrame 𝒞 ℰ) : TrueIn 𝒞 ℰ (impChain F C) :=
  trueIn_of_force (impChain_orFree hF hC)
    (cirD_force (cirD_close F (S := ∅) (h.mono Set.subset_union_right)) _
      fun χ hχ => absurd hχ (Set.notMem_empty χ)) hFr

/-! ## 3. The disjunction property of `∨`-free contexts -/

theorem cirD_conjL : ∀ (F : List PLLFormula), CirD {x | x ∈ F} (conjL F)
  | [] => CirD.ded CirD.self
  | _ :: F => CirD.and_intro (CirD.hyp (List.mem_cons_self ..))
      ((cirD_conjL F).mono fun _ hx => List.mem_cons_of_mem _ hx)

theorem cirD_conjL_proj : ∀ {F : List PLLFormula} {S : Set PLLFormula} {f : PLLFormula},
    CirD S (conjL F) → f ∈ F → CirD S f
  | [], _, _, _, hf => absurd hf List.not_mem_nil
  | _ :: _, _, _, h, hf => by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.and_left
      · exact cirD_conjL_proj h.and_right hf

theorem conjL_orFree : ∀ {F : List PLLFormula}, (∀ f ∈ F, OrFree f) → OrFree (conjL F)
  | [], _ => ⟨trivial, trivial⟩
  | _ :: _, h => ⟨h _ (List.mem_cons_self ..),
      conjL_orFree fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

theorem cirD_subst {A B : Set PLLFormula} {φ : PLLFormula} (h : CirD A φ)
    (h' : ∀ a ∈ A, CirD B a) : CirD B φ := by
  obtain ⟨Δ, hΔ, ⟨p⟩⟩ := h
  exact CirD.nd p fun χ hχ => (hΔ χ hχ).elim (h' χ) CirD.ax

/-- **The disjunction property of `∨`-free contexts.** -/
theorem dp_orFree {F : List PLLFormula} (hF : ∀ f ∈ F, OrFree f) {C₁ C₂ : PLLFormula}
    (h : CirD {x | x ∈ F} (.or C₁ C₂)) :
    CirD {x | x ∈ F} C₁ ∨ CirD {x | x ∈ F} C₂ := by
  have hc : CirD ∅ (.ifThen (conjL F) (.or C₁ C₂)) :=
    CirD.ded (cirD_subst h fun _ hf => cirD_conjL_proj CirD.self hf)
  have hs := (CirD.ax (CAx.split C₁ C₂ (conjL_orFree hF))).mp hc
  rcases PLLND.Circuits.disjunction_property ((cirD_iff _).1 hs) with hv | hv
  · exact .inl ((((cirD_iff _).2 hv).mono (Set.empty_subset _)).mp (cirD_conjL F))
  · exact .inr ((((cirD_iff _).2 hv).mono (Set.empty_subset _)).mp (cirD_conjL F))

theorem dp_bigOr {F : List PLLFormula} (hF : ∀ f ∈ F, OrFree f) :
    ∀ {l : List PLLFormula}, l ≠ [] → CirD {x | x ∈ F} (Circuits.bigOr l) →
      ∃ α ∈ l, CirD {x | x ∈ F} α
  | [], hne, _ => (hne rfl).elim
  | β :: βs, _, h => by
      rcases dp_orFree hF h with h | h
      · exact ⟨β, List.mem_cons_self .., h⟩
      · by_cases hβs : βs = []
        · subst hβs
          exact ⟨β, List.mem_cons_self .., CirD.exfalso h⟩
        · obtain ⟨α, hα, h⟩ := dp_bigOr hF hβs h
          exact ⟨α, List.mem_cons_of_mem _ hα, h⟩

theorem dnf_somehow {D : PLLFormula} (hD : ¬ OrFree D) :
    dnf (.somehow D) = (dnf D).map .somehow := by
  have : orFreeB D = false := by
    cases e : orFreeB D
    · rfl
    · exact (hD ((orFreeB_iff D).1 e)).elim
  simp [PLLND.PST.CutFree.dnf, this]

/-! ## 4. Rules on many pairs, and the embedding of G3iLL -/

/-- *Lin* on every pair of a list. -/
theorem lin_all {K K' : List PLLFormula} {C : PLLFormula} (hC : OrFree C) :
    ∀ (ps : List (PLLFormula × PLLFormula)),
      (∀ p ∈ ps, p.1 ∈ K ∧ p.2 ∈ K ∧ Flat p.1 ∧ Flat p.2) → ∀ Δ : List PLLFormula,
      (∀ Θ : List PLLFormula, (∀ x ∈ Θ, Flat x) →
        (∀ p ∈ ps, PLLFormula.ifThen p.1 p.2 ∈ Θ ∨ PLLFormula.ifThen p.2 p.1 ∈ Θ) →
        Nonempty (Der K K' (Θ ++ Δ) C)) →
      Nonempty (Der K K' Δ C)
  | [], _, _, h => h [] (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil)
  | p :: ps, hps, Δ, h => by
      obtain ⟨hα, hβ, hα', hβ'⟩ := hps p (List.mem_cons_self ..)
      have hps' := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      have side : ∀ x, Flat x →
          (x = PLLFormula.ifThen p.1 p.2 ∨ x = PLLFormula.ifThen p.2 p.1) →
          Nonempty (Der K K' (x :: Δ) C) := fun x hx hxe =>
        lin_all hC ps hps' (x :: Δ) fun Θ hΘ hor => by
          have := h (Θ ++ [x]) (by
              intro y hy
              rcases List.mem_append.1 hy with hy | hy
              · exact hΘ y hy
              · rw [List.mem_singleton.1 hy]; exact hx) (by
              intro q hq
              rcases List.mem_cons.1 hq with rfl | hq
              · rcases hxe with rfl | rfl
                · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
                · exact .inr (List.mem_append_right _ (List.mem_singleton_self _))
              · exact (hor q hq).imp (List.mem_append_left _) (List.mem_append_left _))
          rwa [List.append_assoc, List.singleton_append] at this
      obtain ⟨d₁⟩ := side (.ifThen p.1 p.2) ⟨⟨hα'.1, hβ'.1⟩, ⟨hα'.2, hβ'.2⟩⟩ (.inl rfl)
      obtain ⟨d₂⟩ := side (.ifThen p.2 p.1) ⟨⟨hβ'.1, hα'.1⟩, ⟨hβ'.2, hα'.2⟩⟩ (.inr rfl)
      exact ⟨.lin hα hβ hα' hβ' hC d₁ d₂⟩

/-- *Bounded* on every member of a list. -/
theorem bounded_all {K K' : List PLLFormula} {C : PLLFormula} (hC : Flat C) :
    ∀ (Bs Δ : List PLLFormula), (∀ c ∈ Bs, c ∈ K' ∧ OrFree c) →
      Nonempty (Der K K' (Bs.map std ++ Δ) C) → Nonempty (Der K K' Δ C)
  | [], _, _, h => h
  | c :: Bs, Δ, hB, ⟨d⟩ => by
      obtain ⟨hc, hc'⟩ := hB c (List.mem_cons_self ..)
      exact bounded_all hC Bs Δ (fun c' h => hB c' (List.mem_cons_of_mem _ h))
        ⟨.bounded hc hc' hC d⟩

theorem inv_cons {T Γ : List PLLFormula} {A : PLLFormula}
    (hT : ∀ x ∈ T, x = nf ∨ x ∈ Γ) : ∀ x ∈ A :: T, x = nf ∨ x ∈ A :: Γ := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact .inr (List.mem_cons_self ..)
  · exact (hT x hx).imp_right (List.mem_cons_of_mem _)

/-- **G3iLL into `H`**: a cut-free derivation from `¬◯⊥` and `Γ` is a
derivation of `H` from `Γ`; `↠L` on `¬◯⊥` becomes *NoFail*. -/
theorem sc_embed {K K' : List PLLFormula} {n : Nat} {T : List PLLFormula} {C : PLLFormula}
    (d : SCh n T C) : ∀ {Γ : List PLLFormula}, (∀ x ∈ T, x = nf ∨ x ∈ Γ) →
      Nonempty (Der K K' Γ C) := by
  induction d with
  | init h => exact fun hT => ⟨.ax ((hT _ h).resolve_left fun e => by cases e)⟩
  | botL h => exact fun hT => ⟨.botL ((hT _ h).resolve_left fun e => by cases e)⟩
  | andR _ _ ih₁ ih₂ =>
      intro Γ hT
      obtain ⟨d₁⟩ := ih₁ hT
      obtain ⟨d₂⟩ := ih₂ hT
      exact ⟨.andR d₁ d₂⟩
  | andL h _ ih =>
      intro Γ hT
      obtain ⟨d⟩ := ih (inv_cons (inv_cons hT))
      exact ⟨.andL ((hT _ h).resolve_left fun e => by cases e) d⟩
  | orR1 _ ih =>
      intro Γ hT
      obtain ⟨d⟩ := ih hT
      exact ⟨.orR₁ d⟩
  | orR2 _ ih =>
      intro Γ hT
      obtain ⟨d⟩ := ih hT
      exact ⟨.orR₂ d⟩
  | orL h _ _ ih₁ ih₂ =>
      intro Γ hT
      obtain ⟨d₁⟩ := ih₁ (inv_cons hT)
      obtain ⟨d₂⟩ := ih₂ (inv_cons hT)
      exact ⟨.orL ((hT _ h).resolve_left fun e => by cases e) d₁ d₂⟩
  | impR _ ih =>
      intro Γ hT
      obtain ⟨d⟩ := ih (inv_cons hT)
      exact ⟨.impR d⟩
  | impL h _ _ ih₁ ih₂ =>
      intro Γ hT
      rcases hT _ h with e | h'
      · cases e
        obtain ⟨d⟩ := ih₁ hT
        exact ⟨.noFail d⟩
      · obtain ⟨d₁⟩ := ih₁ hT
        obtain ⟨d₂⟩ := ih₂ (inv_cons hT)
        exact ⟨.impL h' d₁ d₂⟩
  | laxR _ ih =>
      intro Γ hT
      obtain ⟨d⟩ := ih hT
      exact ⟨.laxR d⟩
  | laxL h _ ih =>
      intro Γ hT
      obtain ⟨d⟩ := ih (inv_cons hT)
      exact ⟨.laxL ((hT _ h).resolve_left fun e => by cases e) d⟩

/-! ## 5. The leaves with an atom or `⊥` -/

/-- The bodies of the `◯`-subformulas. -/
def bodies (F : List PLLFormula) : List PLLFormula := (F.flatMap sub).filterMap body

theorem mem_bodies {F : List PLLFormula} {c : PLLFormula} :
    c ∈ bodies F ↔ ∃ f ∈ F, .somehow c ∈ sub f := by
  constructor
  · intro h
    obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 h
    obtain ⟨f, hf, hxf⟩ := List.mem_flatMap.1 hx
    cases x with
    | somehow y => cases e; exact ⟨f, hf, hxf⟩
    | prop _ => cases e
    | falsePLL => cases e
    | and _ _ => cases e
    | or _ _ => cases e
    | ifThen _ _ => cases e
  · rintro ⟨f, hf, h⟩
    exact List.mem_filterMap.2 ⟨_, List.mem_flatMap.2 ⟨f, hf, h⟩, rfl⟩

/-- **The flat leaves.**  `F ⇒ C`, `F` `∨`-free and `C` flat, derivable in
St, is derivable in `H` from any `Δ ⊇ F`, when `K` holds the subformulas of
the `nn`-images and `K'` the bodies of the `◯`-subformulas of `F`. -/
theorem flat_leaf {K K' F Δ : List PLLFormula} {C : PLLFormula}
    (hF : ∀ f ∈ F, OrFree f) (hC : Flat C)
    (hK : ∀ s ∈ (C :: F.map nn).flatMap sub, s ∈ K)
    (hK' : ∀ c ∈ bodies F, c ∈ K')
    (h : CirD {x | x ∈ F} C) (hFΔ : ∀ f ∈ F, f ∈ Δ) :
    Nonempty (Der K K' Δ C) := by
  have hB : ∀ c ∈ bodies F, c ∈ K' ∧ OrFree c := fun c hc => ⟨hK' c hc, by
    obtain ⟨f, hf, hs⟩ := mem_bodies.1 hc
    exact (sub_orFree (hF f hf) hs : OrFree (.somehow c))⟩
  refine bounded_all hC (bodies F) Δ hB ?_
  have hflat : ∀ x ∈ C :: F.map nn, Flat x := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hC
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      exact flat_nn (hF f hf)
  have hSflat : ∀ s ∈ (C :: F.map nn).flatMap sub, Flat s := fun s hs => by
    obtain ⟨x, hx, hs⟩ := List.mem_flatMap.1 hs
    exact sub_flat (hflat x hx) hs
  have hSsub : ∀ s ∈ (C :: F.map nn).flatMap sub, ∀ t ∈ sub s,
      t ∈ (C :: F.map nn).flatMap sub := fun s hs t ht => by
    obtain ⟨x, hx, hs⟩ := List.mem_flatMap.1 hs
    exact List.mem_flatMap.2 ⟨x, hx, sub_trans hs ht⟩
  refine lin_all hC.1 (((C :: F.map nn).flatMap sub).flatMap fun a =>
      ((C :: F.map nn).flatMap sub).map fun b => (a, b)) ?_ _ fun Θ _ hor => ?_
  · intro p hp
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    exact ⟨hK a ha, hK b hb, hSflat a ha, hSflat b hb⟩
  -- the canonical chain over the `nn`-images
  have htot : ∀ a ∈ (C :: F.map nn).flatMap sub, ∀ b ∈ (C :: F.map nn).flatMap sub,
      Le (Θ ++ F.map nn) a b ∨ Le (Θ ++ F.map nn) b a := fun a ha b hb =>
    (hor (a, b) (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩)).imp
      (fun h => ID.hyp (List.mem_append_left _ h)) (fun h => ID.hyp (List.mem_append_left _ h))
  have hFr := frame_isFrame htot
  have hv := valid_of_cirD hF hC.1 h hFr
  have hval : TrueIn (frame (Θ ++ F.map nn) ((C :: F.map nn).flatMap sub)) ∅
      (impChain (F.map nn) C) := by
    refine ⟨fun X hX => ?_, fun X hX => absurd hX (Finset.notMem_empty X)⟩
    have := (tr_nn hFr (impChain F C) hX).1 (hv.1 X hX)
    rwa [nn_impChain, nn_isIPL hC.2] at this
  have hd := chain_complete htot hSflat hSsub
    (fun f hf => List.mem_flatMap.2 ⟨f, List.mem_cons_of_mem _ hf, mem_sub_self f⟩)
    (fun f hf => List.mem_append_right _ hf)
    (List.mem_flatMap.2 ⟨C, List.mem_cons_self .., mem_sub_self C⟩) hval
  -- into PLL, with `¬◯⊥` and the `std c`
  obtain ⟨Δ', hΔ', p⟩ := hd
  obtain ⟨q⟩ := ipl_to_lax p
  have hT : LD (nf :: (Θ ++ ((bodies F).map std ++ Δ))) C := by
    refine LD.subst q fun χ hχ => ?_
    rcases hΔ' χ hχ with hχ | hχ
    · rcases List.mem_append.1 (show χ ∈ Θ ++ F.map nn from hχ) with hχ | hχ
      · exact LD.hyp (List.mem_cons_of_mem _ (List.mem_append_left _ hχ))
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hχ
        refine LD.mp (nn_equivL (List.mem_cons_self ..) f (hF f hf) fun c hc => ?_).1
          (LD.hyp (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_append_right _ (hFΔ f hf)))))
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.2 ⟨c, mem_bodies.2 ⟨f, hf, hc⟩, rfl⟩)))
    · exact hχ.elim
  obtain ⟨r⟩ := hT
  obtain ⟨n, d⟩ := cutElimination.mp ⟨r⟩
  exact sc_embed d fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl rfl
    · exact .inr hx

/-! ## 6. The stages -/

/-- Strictly positive `◯`: the goals whose right stage reaches a leaf `◯D`. -/
def PosO : PLLFormula → Prop
  | .prop _ => False
  | .falsePLL => False
  | .and φ ψ => PosO φ ∨ PosO ψ
  | .or φ ψ => PosO φ ∨ PosO ψ
  | .ifThen _ ψ => PosO ψ
  | .somehow _ => True

/-- **The obligation for the leaves `F ⇒ ◯D`** (OPEN): `F` and `D` `∨`-free. -/
def OLeafFor (K K' : List PLLFormula) (M : PLLFormula → Prop) : Prop :=
  ∀ (D : PLLFormula), OrFree D → M (.somehow D) → ∀ (F Δ : List PLLFormula),
    (∀ f ∈ F, OrFree f ∧ M f) → (∀ f ∈ F, f ∈ Δ) → CirD {x | x ∈ F} (.somehow D) →
    Nonempty (Der K K' Δ (.somehow D))

/-- What the stages need of the formulas they meet. -/
structure Inv (K K' : List PLLFormula) (M : PLLFormula → Prop) : Prop where
  hsub : ∀ φ, M φ → ∀ ψ ∈ sub φ, M ψ
  hdnf : ∀ φ, M φ → ¬ OrFree φ → ∀ α ∈ dnf φ, M α
  hcomp : ∀ φ, M φ → OrFree φ → ∀ s ∈ sub (nn φ), s ∈ K
  hbound : ∀ c, M (.somehow c) → OrFree c → c ∈ K'

section Stages
variable {K K' : List PLLFormula} {M : PLLFormula → Prop} (I : Inv K K' M)
include I

theorem atom_case {C : PLLFormula} (hC : M C) (hfl : Flat C) {F Δ : List PLLFormula}
    (hF : ∀ f ∈ F, OrFree f ∧ M f) (hFΔ : ∀ f ∈ F, f ∈ Δ)
    (h : CirD {x | x ∈ F} C) : Nonempty (Der K K' Δ C) := by
  refine flat_leaf (fun f hf => (hF f hf).1) hfl (fun s hs => ?_) (fun c hc => ?_) h hFΔ
  · obtain ⟨x, hx, hs⟩ := List.mem_flatMap.1 hs
    rcases List.mem_cons.1 hx with rfl | hx
    · exact I.hcomp _ hC hfl.1 s (by rwa [nn_isIPL hfl.2])
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      exact I.hcomp f (hF f hf).2 (hF f hf).1 s hs
  · obtain ⟨f, hf, hs⟩ := mem_bodies.1 hc
    exact I.hbound c (I.hsub f (hF f hf).2 _ hs)
      (sub_orFree (hF f hf).1 hs : OrFree (.somehow c))

/-- **The right stage**, by induction on the goal. -/
theorem right_stage : ∀ (C : PLLFormula), M C → (PosO C → OLeafFor K K' M) →
    ∀ (F Δ : List PLLFormula), (∀ f ∈ F, OrFree f ∧ M f) → (∀ f ∈ F, f ∈ Δ) →
    CirD {x | x ∈ F} C → Nonempty (Der K K' Δ C) := by
  intro C
  induction C with
  | prop _ => exact fun hC _ F Δ hF hFΔ h => atom_case I hC ⟨trivial, trivial⟩ hF hFΔ h
  | falsePLL => exact fun hC _ F Δ hF hFΔ h => atom_case I hC ⟨trivial, trivial⟩ hF hFΔ h
  | and a b iha ihb =>
      intro hC hO F Δ hF hFΔ h
      have ha := I.hsub _ hC a (mem_sub_left (a := a) (b := b)).2.2.1
      have hb := I.hsub _ hC b (mem_sub_left (a := a) (b := b)).2.2.2.1
      obtain ⟨d₁⟩ := iha ha (fun h => hO (.inl h)) F Δ hF hFΔ h.and_left
      obtain ⟨d₂⟩ := ihb hb (fun h => hO (.inr h)) F Δ hF hFΔ h.and_right
      exact ⟨.andR d₁ d₂⟩
  | or a b iha ihb =>
      intro hC hO F Δ hF hFΔ h
      have ha := I.hsub _ hC a (mem_sub_left (a := a) (b := b)).2.2.2.2.1
      have hb := I.hsub _ hC b (mem_sub_left (a := a) (b := b)).2.2.2.2.2
      rcases dp_orFree (fun f hf => (hF f hf).1) h with h | h
      · obtain ⟨d⟩ := iha ha (fun h => hO (.inl h)) F Δ hF hFΔ h
        exact ⟨.orR₁ d⟩
      · obtain ⟨d⟩ := ihb hb (fun h => hO (.inr h)) F Δ hF hFΔ h
        exact ⟨.orR₂ d⟩
  | ifThen a b _ ihb =>
      intro hC hO F Δ hF hFΔ h
      have ha := I.hsub _ hC a (mem_sub_left (a := a) (b := b)).1
      have hb := I.hsub _ hC b (mem_sub_left (a := a) (b := b)).2.1
      by_cases hA : OrFree a
      · obtain ⟨d⟩ := ihb hb hO (a :: F) (a :: Δ)
          (fun f hf => by
            rcases List.mem_cons.1 hf with rfl | hf
            · exact ⟨hA, ha⟩
            · exact hF f hf)
          (fun f hf => by
            rcases List.mem_cons.1 hf with rfl | hf
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hFΔ f hf))
          (by rw [set_cons]; exact h.wk.mp CirD.self)
        exact ⟨.impR d⟩
      · have hd : ∀ α ∈ dnf a, Nonempty (Der K K' (α :: a :: Δ) b) := fun α hα =>
          ihb hb hO (α :: F) (α :: a :: Δ)
            (fun f hf => by
              rcases List.mem_cons.1 hf with rfl | hf
              · exact ⟨dnf_orFree a f hα, I.hdnf _ ha hA f hα⟩
              · exact hF f hf)
            (fun f hf => by
              rcases List.mem_cons.1 hf with rfl | hf
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hFΔ f hf)))
            (by rw [set_cons]; exact h.wk.mp ((dnf_equivO a _).2 α hα CirD.self))
        exact ⟨.impR (.split (List.mem_cons_self ..) hA fun α hα => (hd α hα).some)⟩
  | somehow D _ =>
      intro hC hO F Δ hF hFΔ h
      by_cases hD : OrFree D
      · exact hO trivial D hD hC F Δ hF hFΔ h
      · have h' : CirD {x | x ∈ F} (Circuits.bigOr ((dnf D).map .somehow)) :=
          lax_bigOr _ _ (CirD.bind h (CirD.lax ((dnf_equivO D _).1 CirD.self)))
        obtain ⟨β, hβ, hβd⟩ := dp_bigOr (fun f hf => (hF f hf).1)
          (by simpa using dnf_ne D) h'
        obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hβ
        have hM : M (.somehow α) :=
          I.hdnf _ hC hD _ (by rw [dnf_somehow hD]; exact List.mem_map.2 ⟨α, hα, rfl⟩)
        obtain ⟨d⟩ := hO trivial α (dnf_orFree D α hα) hM F Δ hF hFΔ hβd
        exact ⟨.laxDnf hD hα d⟩

/-- **The left stage**: the formulas of `L` still to be split. -/
theorem left_stage {C : PLLFormula} (hC : M C) (hO : PosO C → OLeafFor K K' M) :
    ∀ (L F Δ : List PLLFormula),
    (∀ x ∈ L, M x ∧ x ∈ Δ) → (∀ f ∈ F, OrFree f ∧ M f) → (∀ f ∈ F, f ∈ Δ) →
    CirD {x | x ∈ L ++ F} C → Nonempty (Der K K' Δ C)
  | [], F, Δ, _, hF, hFΔ, h => right_stage I C hC hO F Δ hF hFΔ h
  | γ :: L, F, Δ, hL, hF, hFΔ, h => by
      have hγ := hL γ (List.mem_cons_self ..)
      have hL' : ∀ x ∈ L, M x ∧ x ∈ Δ := fun x hx => hL x (List.mem_cons_of_mem _ hx)
      by_cases hor : OrFree γ
      · refine left_stage hC hO L (γ :: F) Δ hL' (fun f hf => ?_) (fun f hf => ?_)
          (h.mono fun x hx => ?_)
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact ⟨hor, hγ.1⟩
          · exact hF f hf
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact hγ.2
          · exact hFΔ f hf
        · simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_append] at hx ⊢
          tauto
      · have hd : ∀ α ∈ dnf γ, Nonempty (Der K K' (α :: Δ) C) := fun α hα => by
          refine left_stage hC hO L (α :: F) (α :: Δ)
            (fun x hx => ⟨(hL' x hx).1, List.mem_cons_of_mem _ (hL' x hx).2⟩)
            (fun f hf => ?_) (fun f hf => ?_) ?_
          · rcases List.mem_cons.1 hf with rfl | hf
            · exact ⟨dnf_orFree γ f hα, I.hdnf _ hγ.1 hor f hα⟩
            · exact hF f hf
          · rcases List.mem_cons.1 hf with rfl | hf
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hFΔ f hf)
          · have hγd : CirD {x | x ∈ L ++ α :: F} γ :=
              (dnf_equivO γ _).2 α hα
                (CirD.hyp (List.mem_append_right _ (List.mem_cons_self ..)))
            refine CirD.cut hγd (h.mono fun x hx => ?_)
            simp only [Set.mem_setOf_eq, Set.mem_insert_iff, List.mem_cons,
              List.mem_append] at hx ⊢
            tauto
        exact ⟨.split hγ.2 hor fun α hα => (hd α hα).some⟩

end Stages

/-! ## 7. Completeness -/

theorem mem_compSet {Γ : List PLLFormula} {C φ s : PLLFormula} (h : φ ∈ cl₀ Γ C)
    (hφ : OrFree φ) (hs : s ∈ sub (nn φ)) : s ∈ compSet Γ C :=
  List.mem_flatMap.2 ⟨φ, List.mem_append_left _
    (List.mem_filter.2 ⟨h, (orFreeB_iff φ).2 hφ⟩), hs⟩

theorem mem_boundSet {Γ : List PLLFormula} {C c : PLLFormula} (h : .somehow c ∈ cl₀ Γ C)
    (hc : OrFree c) : c ∈ boundSet Γ C :=
  List.mem_append_left _ (List.mem_filterMap.2
    ⟨_, List.mem_filter.2 ⟨h, (orFreeB_iff (.somehow c)).2 hc⟩, rfl⟩)

theorem inv_cl₀ (Γ : List PLLFormula) (C : PLLFormula) :
    Inv (compSet Γ C) (boundSet Γ C) fun φ => φ ∈ cl₀ Γ C where
  hsub := fun _ hφ _ hψ => mem_cl₀_sub hφ hψ
  hdnf := fun _ hφ hor _ hα => mem_cl₀_dnf hφ hor hα
  hcomp := fun _ hφ hor _ hs => mem_compSet hφ hor hs
  hbound := fun _ hc hor => mem_boundSet hc hor

/-- The obligation `OLeafFor` for every end sequent, with its sets. -/
def OLeaf : Prop :=
  ∀ (Γ : List PLLFormula) (C : PLLFormula),
    OLeafFor (compSet Γ C) (boundSet Γ C) fun φ => φ ∈ cl₀ Γ C

theorem complete_of {Γ : List PLLFormula} {C : PLLFormula}
    (hO : PosO C → OLeafFor (compSet Γ C) (boundSet Γ C) fun φ => φ ∈ cl₀ Γ C)
    (h : StD {x | x ∈ Γ} C) : H Γ C := by
  refine left_stage (inv_cl₀ Γ C) (mem_cl₀_root (List.mem_cons_self ..)) hO Γ [] Γ
    (fun x hx => ⟨mem_cl₀_root (List.mem_cons_of_mem _ hx), hx⟩)
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) ?_
  rw [List.append_nil]
  exact (Wait.sixSchemas _ _).1 h

/-- **D2 from the obligation for the leaves `F ⇒ ◯D`.** -/
theorem d2_of_oleaf (hO : OLeaf) : D2 := fun Γ C h => complete_of (fun _ => hO Γ C) h

/-- **D2 for the goals with no strictly positive `◯`** (among them every
goal `⊥` and every `◯`-free goal, with any context). -/
theorem d2_noPosO {Γ : List PLLFormula} {C : PLLFormula} (hC : ¬ PosO C)
    (h : StD {x | x ∈ Γ} C) : H Γ C :=
  complete_of (fun h => (hC h).elim) h

end PLLND.PST.CutFreeO

#axioms_within_file [propext, Classical.choice, Quot.sound]
