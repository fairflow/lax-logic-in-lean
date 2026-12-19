import LaxLogic.PLL.PST.RunStatements
import LeanCertify
import ProofTools.Audit.FileBound

/-!
# PST, stage 3 (Run): the check of a certificate is sound, and the certifier

2026-12-18, stage 3 of the campaign `LaxLogic/PLL/PST/campaign/`.  The
statements are in `LaxLogic/PLL/PST/RunStatements.lean`.

* `Point.refutes_frame`: a world of a frame, given as data, at which `α` is
  false, gives a frame in which `α` is not true.
* `refutesSound : RefutesSound` (**R1**): a list of such worlds, one for each
  member of the normal form, shows `Refutable φ`.
* `no : Certify.Certifier PLLFormula (List Point) Refutable`: the certifier
  against validity, with its two lints.

Everything here is within `[propext, Quot.sound]`: the proofs unfold the
check, and use nothing of the semantics.  The file ends with that bound.
That `Refutable φ` is the failure of validity is `refutableIff`, in
`LaxLogic/PLL/PST/Run/Complete.lean`, where the classical axioms of the
completeness theorem enter.
-/

open PLLND PLLFormula PLLND.Circuits

namespace PLLND.PST.Run

/-! ## 1. Booleans, without `simp` -/

theorem band_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem band_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

/-- `of_decide_eq_true`, with the instance read off the hypothesis: the check
decides with `finDecEq`, and instance search would find Mathlib's equality of
finite sets. -/
theorem of_dec {p : Prop} {inst : Decidable p} (h : @decide p inst = true) : p :=
  @of_decide_eq_true p inst h

theorem not_of_bnot_dec {p : Prop} {inst : Decidable p} (h : (!@decide p inst) = true) : ¬ p :=
  fun hp => by
    rw [@decide_eq_true p inst hp] at h
    exact Bool.noConfusion h

/-- Every member of the first list has a partner in the second that passes. -/
theorem exists_of_all_zip {α β : Type} (f : α × β → Bool) :
    ∀ (l : List α) (m : List β), l.length = m.length → (l.zip m).all f = true →
      ∀ a ∈ l, ∃ b, f (a, b) = true
  | [], _, _, _, _, ha => absurd ha List.not_mem_nil
  | _ :: _, [], hlen, _, _, _ => absurd hlen (Nat.succ_ne_zero _)
  | a :: l, b :: m, hlen, h, x, hx => by
      have h' : (f (a, b) && (l.zip m).all f) = true := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, band_left h'⟩
      · exact exists_of_all_zip f l m (Nat.succ.inj hlen) (band_right h') x hx

/-! ## 2. One world -/

/-- A world of a frame at which `α` is false: the frame is `c.frameC`,
`c.frameE`, and `α` is not true in it. -/
theorem Point.refutes_frame {c : Point} {α : PLLFormula} (h : c.refutes α = true) :
    ∃ 𝒞 ℰ, IsFrame 𝒞 ℰ ∧ ¬ TrueIn 𝒞 ℰ α := by
  unfold Point.refutes at h
  have h1 := band_left (band_left h)
  have h2 := band_right (band_left h)
  have h3 : ¬ Tr c.frameC c.frameE α c.running c.world := not_of_bnot_dec (band_right h)
  refine ⟨c.frameC, c.frameE, of_dec h1, fun hT => h3 ?_⟩
  cases hr : c.running with
  | true =>
      rw [hr, if_pos rfl] at h2
      exact hT.1 _ (of_dec h2)
  | false =>
      rw [hr, if_neg Bool.false_ne_true] at h2
      exact hT.2 _ (of_dec h2)

/-! ## 3. R1, and the certifier -/

/-- **R1.**  The check of a certificate against validity is sound for
`Refutable`. -/
theorem refutesSound : RefutesSound := by
  intro φ cs h α hα
  unfold refutes at h
  have hlen : (nf φ).length = cs.length := of_dec (band_left h)
  obtain ⟨c, hc⟩ := exists_of_all_zip (fun p : PLLFormula × Point => p.2.refutes p.1)
    (nf φ) cs hlen (band_right h) α hα
  exact Point.refutes_frame hc

/-- **The certifier against validity.**  The certificate is a list of worlds
of frames, one for each member of the normal form of the formula; the check
is `refutes`; what it certifies is `Refutable`, a statement about frames. -/
def no : Certify.Certifier PLLFormula (List Point) Refutable where
  check := refutes
  sound := refutesSound

end PLLND.PST.Run

/-! ## Lean certify gates (R2, R3) -/

#certify_structural PLLND.PST.Run.no
#certify_statement PLLND.PST.Run.no

/-! ## The bound of the file -/

#axioms_within PLLND.PST.Run.refutesSound [propext, Quot.sound]
#axioms_within PLLND.PST.Run.no [propext, Quot.sound]
#axioms_within_file [propext, Quot.sound]
