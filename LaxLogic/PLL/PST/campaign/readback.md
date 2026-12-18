# PST: the reading back of the definitions and the statements

A cold reader (an agent started for this, which had seen nothing of the
campaign) was given one file, [readback-extract.txt](readback-extract.txt):
the Lean text of the definitions the goals are about and of the goals
themselves, with the docstrings and comments that explain them removed where
they say what is meant.  The extract was put together by the operator by
hand (`method-notes.md` has the note).  The reader was asked to write each
definition and statement in ordinary notation, from the Lean alone, and to
say what looked wrong or unusual.

Its report reached the operator on 2026-12-18 between clock readings of
15:50 and 15:55 GMT (duration as reported: 2,382 s; 223,960 tokens).  It
follows whole and unchanged, between the two rules.  The operator's
comparison is after it.

---

# Cold read-back of `_out/readback/extract.txt`

Only the extract was opened. Parts 1 and 2 transcribe. Every judgment in part 3 is my own hand calculation, not machine-checked.

Headline findings:
- **T14 at s = wait looks false**: every instance of `wait` is derivable from instances of `bounded` (derivation in 3.3).
- `CAx` and `InstOf` agree constructor by constructor; I found no differing side condition.
- T1, T2, T7, T11, T12, T13 look true by short arguments. T14 looks true for the other six schemas.
- T3, T6, T9 are the substantive claims and I have no verdict on them. T4, T5, T8, T10 reduce to them.

## 1. The definitions

**Formulas.** φ ::= p | ⊥ | φ∧ψ | φ∨ψ | φ⊃ψ | ◯φ, with p a string. ¬F := F ⊃ ⊥.
- `isIPL φ`: φ contains no ◯.
- `OrFree φ`: φ contains no ∨ (◯ allowed anywhere).
- `Flat φ` := OrFree φ ∧ isIPL φ: built from atoms and ⊥ by ∧ and ⊃ only.
- `std C` := ¬¬C ⊃ ◯C.
- `byCases' X Y D` := (X ⊃ D) ⊃ ((Y ⊃ D) ⊃ D).
- `atoms φ`: the list of atom names in φ, left to right, with repetitions.

**`LaxND Γ φ`** (Type-valued, so a derivation is a datum; Γ is a list and new hypotheses are consed at the front):

    iden       φ ∈ Γ  ⟹  Γ ⊢ φ
    falsoElim  Γ ⊢ ⊥  /  Γ ⊢ φ
    impIntro   φ,Γ ⊢ ψ  /  Γ ⊢ φ⊃ψ
    impElim    Γ ⊢ φ⊃ψ   Γ ⊢ φ  /  Γ ⊢ ψ
    andIntro   Γ ⊢ φ   Γ ⊢ ψ  /  Γ ⊢ φ∧ψ
    andElim1,2 Γ ⊢ φ∧ψ  /  Γ ⊢ φ ;  Γ ⊢ φ∧ψ  /  Γ ⊢ ψ
    orIntro1,2 Γ ⊢ φ  /  Γ ⊢ φ∨ψ ;  Γ ⊢ ψ  /  Γ ⊢ φ∨ψ
    orElim     Γ ⊢ φ∨ψ   φ,Γ ⊢ χ   ψ,Γ ⊢ χ  /  Γ ⊢ χ
    laxIntro   Γ ⊢ φ  /  Γ ⊢ ◯φ
    laxElim    Γ ⊢ ◯φ   φ,Γ ⊢ ◯ψ  /  Γ ⊢ ◯ψ

**`IPLND Γ φ`** (Prop-valued; given only by a comment): the first ten rules, without laxIntro and laxElim. It is still over all PLL formulas, so ◯-formulas may occur and behave as atoms.

**`CAx χ`**: χ is one of
- noFail: ¬◯⊥
- orDist: ◯(φ∨ψ) ⊃ (◯φ ∨ ◯ψ), any φ, ψ
- split: (A ⊃ (φ∨ψ)) ⊃ ((A⊃φ) ∨ (A⊃ψ)), A OrFree, any φ, ψ
- linear: ((α⊃β)⊃D) ⊃ (((β⊃α)⊃D) ⊃ D), α, β Flat, D OrFree
- delay: ((◯α⊃◯β)⊃D) ⊃ ((((◯α⊃◯β)⊃◯α)⊃D) ⊃ D), α, β Flat, D OrFree
- wait: ◯A ⊃ ((A⊃D) ⊃ (((¬¬C⊃◯C)⊃D) ⊃ D)), A, C, D OrFree
- bounded: ((¬¬C⊃◯C)⊃α) ⊃ α, α Flat, C OrFree

**`CirD Γ φ`** (Γ a set): there is a list Δ, each member in Γ or a CAx formula, with a LaxND derivation of φ from Δ.

**`Schema`**: seven names. **`InstOf s χ`**: χ is an instance of schema s, with the same seven formulas and side conditions as CAx.

**`CirND Γ φ`** (Type-valued; by comment): the twelve LaxND rules plus `ax`: if InstOf s φ then Γ ⊢ φ, for any Γ.

**Executions.**
- `Exec S` := S → ℕ → Bool: a Boolean stream for each signal in S.
- `shift V d` := the execution a, t ↦ V a (t+d).
- `Reading S` := String → S × Bool: lit q = (signal, value), so each atom is read as a literal.

**`LSol φ`**, the type of solutions:
- atom and ⊥: the one-element type
- φ∧ψ: pairs
- φ∨ψ: tagged disjoint sum
- φ⊃ψ: all functions LSol φ → LSol ψ
- ◯φ: pairs (n, x) with n ∈ ℕ and x ∈ LSol φ

**`LSolves lit φ d V`**, "d solves φ for V":
- atom q: V (lit q).1 x = (lit q).2 for all times x (the signal is constantly the prescribed value); the solution is ignored
- ⊥: never
- ∧: componentwise
- ∨: inl d solves φ∨ψ iff d solves φ; inr d iff d solves ψ
- f solves φ⊃ψ iff for all t ∈ ℕ and all d ∈ LSol φ, if d solves φ for shift V t then f d solves ψ for shift V t
- (n, x) solves ◯φ iff x solves φ for shift V n

**Validity.**
- `ValidFor lit φ` := ∃ d ∈ LSol φ, ∀ V ∈ Exec S, d solves φ for V.
- `UnboundedValid φ` := ∀ S : Type, ∀ lit : Reading S, ValidFor lit φ. The order is ∀S ∀lit ∃d ∀V.
- `Excl lit` := { ¬(p∧q) : (lit p).1 = (lit q).1 and (lit p).2 ≠ (lit q).2 }.
- `Same lit` := { p⊃q : lit p = lit q }. This includes every p⊃p.

**Part 3 axioms.**
- `IAx.split`: (A⊃(φ∨ψ)) ⊃ ((A⊃φ)∨(A⊃ψ)), A Flat, φ, ψ isIPL.
- `IAx.linear`: ((α⊃β)⊃D) ⊃ (((β⊃α)⊃D)⊃D), α, β, D Flat.
- `MAx.kp`: (γ⊃(φ∨ψ)) ⊃ ((γ⊃φ)∨(γ⊃ψ)), γ Flat, φ, ψ isIPL.
- `MAx.lin`: (((φ⊃ψ)⊃γ) ∧ ((ψ⊃φ)⊃γ)) ⊃ γ, γ Flat, φ, ψ isIPL.
- `IpcD Ax Γ φ`: there is a list Δ, each member in Γ or satisfying Ax, with IPLND Δ φ.

**`ConstraintModel`**: a type W; preorders Ri, Rm with Rm ⊆ Ri; F ⊆ W closed upward under Ri; V : String → sets of worlds, Ri-hereditary, with F ⊆ V a for every a.

**`force`**:
- w ⊩ a iff w ∈ V a
- w ⊩ ⊥ iff w ∈ F
- ∧, ∨ pointwise
- w ⊩ φ⊃ψ iff ∀v, w Ri v → v ⊩ φ → v ⊩ ψ
- w ⊩ ◯φ iff ∀v, w Ri v → ∃u, v Rm u ∧ u ⊩ φ

**`Tr 𝒞 ℰ φ m X`** (𝒞, ℰ finite families of finite sets of atom names; m a Boolean; X a finite set of names):
- p: p ∈ X
- ⊥: false
- ∧, ∨: pointwise, same m and X
- φ⊃ψ: [∀Y∈𝒞, X⊆Y → Tr φ true Y → Tr ψ true Y] ∧ [m = false → ∀Y∈ℰ, X⊆Y → Tr φ false Y → Tr ψ false Y]
- ◯φ: [m = true ∧ ∃Y∈𝒞, X⊆Y ∧ Tr φ true Y] ∨ [m = false ∧ Tr φ false X]

**Points and teams.**
- `IsFrame 𝒞 ℰ`: 𝒞 is a chain under ⊆, and ℰ ⊆ 𝒞.
- `Proper 𝒞 ℰ`: every X ∈ ℰ has a strict superset in 𝒞.
- `Pt 𝒱` (𝒱 a finite set of names): (𝒞, ℰ, run, X) with 𝒞, ℰ families of subsets of 𝒱, run a Boolean, X ⊆ 𝒱, IsFrame 𝒞 ℰ, X ∈ 𝒞, and run = false → X ∈ ℰ.
- Order on Pt: k ≤ l iff same 𝒞, same ℰ, k.X ⊆ l.X, and (k.run = true → l.run = true).
- `Pt.T α k` := Tr k.𝒞 k.ℰ α k.run k.X.
- `PPt 𝒱`: the points whose (𝒞, ℰ) is Proper.
- `IsUp U`: U is upward closed.
- `core U` := { k ∈ U : (∃ l ∈ U, l ≤ k, l.run = false) or k is maximal in all of PPt 𝒱 }.

**`upModel 𝒱 v hv`**, where v sends each atom to a ⊆-downward-closed family of sets of points:
- worlds: the nonempty upward-closed sets U of proper points
- U Ri V iff V ⊆ U
- U Rm V iff V = U or V = core U
- F = ∅
- U ∈ V a iff U ∈ v a

**`canonModel 𝒱`** := upModel with `canonVal`: U ⊩ a iff a ∈ k.X for every point k ∈ U. Concretely: worlds are nonempty up-sets of proper points, ordered by reverse inclusion; the modal step leaves U or passes to core U; there are no fallible worlds.

**`Over 𝒱 A`**: every atom of A lies in 𝒱.

**`DerivableWithout s φ`**: there is a list Δ, each member an instance of some schema s' ≠ s, with a LaxND derivation of φ from Δ.

## 2. The statements

    T1.  ∀χ.  CAx χ  ⟺  ∃s. InstOf s χ
    T2.  ∀Γ (list) ∀φ.  (a CirND derivation of φ from Γ exists)  ⟺  CirD {χ | χ ∈ Γ} φ
    T3.  ∀S ∀lit ∀φ.  CirD (Excl lit ∪ Same lit) φ  ⟺  ValidFor lit φ
    T4.  ∀S ∀lit.  lit injective  ⟹  ∀φ. ( CirD (Excl lit) φ  ⟺  ValidFor lit φ )
    T5.  ∀φ.  isIPL φ  ⟹  ( IpcD IAx ∅ φ  ⟺  UnboundedValid φ )
    T6.  ∀S ∀lit ∀φ.  isIPL φ  ⟹  ( IpcD IAx (Excl lit ∪ Same lit) φ  ⟺  ValidFor lit φ )
    T7.  ∀γ ∀φ ∀ψ.  Flat γ  ⟹  UnboundedValid( (((φ⊃ψ)⊃γ) ∧ ((ψ⊃φ)⊃γ)) ⊃ γ )
    T8.  ∀S ∀lit.  lit injective  ⟹  ∀φ. isIPL φ ⟹ ( IpcD MAx (Excl lit) φ  ⟺  ValidFor lit φ )
    T9.  ∀𝒱 ∀φ.  Over 𝒱 φ  ⟹  ( UnboundedValid φ  ⟺  ∀w ∈ (canonModel 𝒱).W. w ⊩ φ )
    T10. ∀φ.  ¬UnboundedValid φ  ⟹  ∃M. M.W finite ∧ (∀ψ. UnboundedValid ψ ⟹ ∀w. w ⊩ ψ) ∧ ∃w. w ⊮ φ
    T11. ∀φ.  UnboundedValid(◯φ)  ⟹  UnboundedValid φ
    T12. ∀φ.  CirD ∅ (◯φ ⊃ ¬¬φ)
    T13. ∀φ.  CirD {¬¬φ ⊃ φ} (◯φ ⊃ φ)
    T14(s).   ∃χ.  InstOf s χ  ∧  ¬DerivableWithout s χ

In T7, φ and ψ are arbitrary PLL formulas. T14 is seven statements, one per schema.

## 3. Remarks

### 3.1 Side conditions compared

- **CAx against InstOf.** I compared the seven constructors token by token. Formulas and side conditions are identical; the only difference is the schema index.
- **IAx against CAx.** IAx.split needs A Flat and φ, ψ isIPL, where CAx.split needs A OrFree and puts no condition on φ, ψ. IAx.linear needs D Flat, where CAx.linear needs D OrFree. So IAx χ ⟺ CAx χ ∧ isIPL χ: the other five CAx schemas all contain ◯.
- **IAx against MAx.** MAx.kp is IAx.split verbatim. MAx.lin differs from IAx.linear in shape (a conjunction of the two premises, not curried) and in side conditions (φ, ψ only isIPL, so ∨ is allowed; IAx.linear needs α, β Flat).
- **MAx.lin against T7.** T7 puts no condition at all on φ, ψ.

### 3.2 Judgments on T1 to T13

- **T1**: true by case analysis, given 3.1.
- **T2**: looks true and routine. Left to right, collect the axiom leaves into Δ, using weakening. Right to left, substitute `iden` or `ax` derivations for the hypotheses.
- **T3**: soundness and completeness for a fixed reading. No verdict. Soundness spot checks passed for noFail, orDist, linear, bounded, wait and laxElim.
- **T4**: follows from T3, since for injective lit, Same lit = {p⊃p}.
  - Injectivity is needed. Take S = Unit and lit q = ((), true) for all q. Then Excl lit = ∅ and p⊃q is ValidFor lit. It is not derivable: two-valued truth with ◯ read as identity validates CAx and LaxND and refutes p⊃q.
  - An injective lit forces S to be infinite.
- **T5**: follows from T6 by taking S = String, lit q = (q, true), where Excl = ∅ and Same = {p⊃p}.
- **T6**: no verdict; plausible. With IAx.split every ◯-free formula is a disjunction of Flat ones, a uniform solution picks a disjunct, and Flat validity is validity on linear Kripke models.
- **T7**: looks true.
  - For a fixed execution W and solution x, let τ(x) be the least s such that x solves the formula for shift W s. Solvability persists under shift.
  - φ⊃ψ is solvable at W iff ∀x ∃y τ_ψ(y) ≤ τ_φ(x). If both φ⊃ψ and ψ⊃φ failed, one would get τ_ψ(y₀) > τ_φ(x₀) > τ_ψ(y₀).
  - For Flat γ, solving does not depend on the solution, and LSol γ is inhabited. The argument uses classical logic and choice.
  - `Flat γ` cannot be dropped: γ = (p⊃q)∨(q⊃p) with φ = p, ψ = q is invalid.
  - It cannot be weakened to OrFree either: γ = ◯r, φ = ◯p, ψ = q is invalid. Take the executions where q and r stabilise at time m and p at 2m, with m unbounded.
- **T8**: MAx.lin instances are derivable from IAx by the disjunctive normal form above, and conversely. So T8 is the injective case of T6.
- **T9**: no verdict. One small check agreed: with p ∈ 𝒱, ¬¬p⊃◯p fails at the point 𝒞 = {∅,{p}}, ℰ = {∅}, run = false, X = ∅.
- **T10**: follows from T9 plus one more step. Atoms outside 𝒱 are false at every world of canonModel 𝒱, as is ⊥, so one needs that validity is preserved by replacing those atoms by ⊥. That holds: read them as a fresh signal that never stabilises.
- **T11**: true. Every execution W is shift V n for some V (delay W by n), so a solution (n, x) of ◯φ for all V gives x solving φ for all W. Note this is a rule, not the implication ◯φ⊃φ.
- **T12**: true, with Δ = [¬◯⊥]. From ◯φ and ¬φ, laxElim gives ◯⊥ (φ and ¬φ give ⊥, hence ◯⊥), and noFail gives ⊥.
- **T13**: immediate from T12.

### 3.3 T14, schema by schema

**wait: looks FALSE.** Every instance ◯A ⊃ ((A⊃D) ⊃ ((std C⊃D) ⊃ D)) is derivable in LaxND from `bounded` instances ((std C)⊃a)⊃a with a an atom or ⊥.

Claim, by induction on the OrFree formula D: if Γ ⊢ ◯A, Γ ⊢ A⊃D and Γ ⊢ std C⊃D, then Γ ⊢ D.
- D an atom or ⊥: by the bounded instance for D and the same C.
- D = D₁∧D₂: apply the hypothesis to each conjunct.
- D = E⊃D₂: assume E, apply the hypothesis to D₂, discharge.
- D = ◯D₁: laxElim on ◯A and A ⊢ ◯D₁. No axiom is needed.

So DerivableWithout wait χ holds for every instance χ, the schema `wait` is redundant in CAx, and "∀s, T14 s" fails.

**The other six look true.** Each countermodel validates the LaxND rules and all instances of the other schemas.
- **noFail**: two-valued truth with ◯χ := ⊤.
- **orDist**: worlds are the nonempty sets of classical valuations under ⊇, an atom holds at a set iff at each member, and ◯ := ¬¬. Then ◯(p∨q) ⊃ ◯p∨◯q fails at {p only, q only}.
- **split**: Kripke model w < u, v, x with ◯ := identity, p ↦ {x}, q ↦ {u}, r ↦ {v}. Then (¬p⊃(q∨r)) ⊃ ((¬p⊃q)∨(¬p⊃r)) fails at w. All ∨-free formulas get regular truth sets, so the other instances are classical tautologies there.
- **linear**: Kripke model w < d < y, z < t with ◯ := ¬¬, a ↦ {y,t}, b ↦ {z,t}, c ↦ {d,y,z,t}. Then ((a⊃b)⊃c) ⊃ (((b⊃a)⊃c)⊃c) fails at w. Every ∨-free truth set is empty or a principal up-set, which gives split.
- **bounded**: chain w < u with ◯ := identity and p, q ↦ {u}. Then ((¬¬p⊃◯p)⊃q)⊃q fails at w.
- **delay**: believed true; this model is checked less thoroughly than the others.
  - Run points ρ₀ < ρ₂ < ρ₁ < ρ_T carry the atom sets ∅ ⊂ {r} ⊂ {r,p} ⊂ {r,p,q}. Wait points n, n₂, n₁ carry ∅, {r}, {r,p}.
  - Order: n < n₁, n₂, ρ₀; n₂ < ρ₂; n₁ < ρ₁.
  - ◯ is identity at wait points and "at ρ_T" at run points. Worlds are the nonempty up-sets, with Rm as in `upModel`.
  - The instance with α = p, β = q, D = ◯r fails at the set of all points.

### 3.4 Other things that look unusual

- **Quantifier order.** ∃d ∀V (a uniform solution) is essential: for each single V, std C and one of α⊃β, β⊃α are solvable, but not uniformly. By contrast ∀lit ∃d against ∃d ∀lit makes no difference: a solution for S = String, lit q = (q, true) serves every reading.
- **Side conditions not forced by the semantics.** By my calculation ((¬¬C⊃◯C)⊃α)⊃α is valid for every C when α is Flat, since std C is solvable at each single execution. So `hC` in bounded and `hA`, `hC` in wait are not needed for soundness.
- **Names.**
  - `UnboundedValid` is validity under all readings; nothing in the extract is bounded or unbounded.
  - `isIPL` means ◯-free.
  - `IPLND` and `IpcD` run over formulas that may contain ◯.
  - `std` and the schema names are not explained by their definitions.
- **Missing statement.** No statement says CirD ∅ φ ⟺ UnboundedValid φ, though it follows from T3 or T4.
- **Solutions.** LSol ⊥ is the one-element type, not empty, so every LSol type is inhabited. The atom clause ignores the solution.
- **Mixed sorts.** LaxND and CirND are Type-valued (hence `Nonempty`), IPLND is Prop-valued. CirD takes a set, CirND a list. `S` ranges over `Type` only.
- **canonModel.** core U is always a world and core is idempotent. An atom outside 𝒱 is false everywhere. The maximality clause in `core` quantifies over all of PPt 𝒱, not over U.
- **Syntax I could not fully read.**
  - The `PartialOrder (Pt 𝒱)` instance shows only `le`, and 𝒱 is unbound there and in `Pt.T`.
  - The order on the subtype PPt 𝒱 is not shown; I assumed k ≤ l iff k.1 ≤ l.1.
  - I read `⊂` in `Proper` as strict inclusion; with ⊆ it would be trivial.
  - The proof arguments of `upModel` and `canonModel` and the constructor lists of IPLND and CirND are elided or given by comment.

---

## The operator's comparison

Compared with: Mendler's paper, §2.2 (the semantics) and §4.3 (the schemes
of the conjecture), as `record.md` §3 and `skeleton.md` have them; the
record's own account of the rules (`record.md` §2), there being no source
for them.

**The definitions.**  No difference found.

* Executions, readings, solutions, what solves what: the reader's clauses
  are those of `record.md` §3 one for one (an atom: the signal has the
  prescribed value at all times; `⊥`: never, with a one-element type of
  solutions; `∧`, `∨`; an implication: for every shift; `◯`: a delay and a
  solution for the shifted execution).  Validity is read as "for every type
  of signals and every reading there is one solution for all executions",
  which is what is meant.
* `Excl`, `Same`, `IAx`, `MAx`, `IpcD`: as meant.  The reader's remark that
  `IPLND` and `IpcD` run over formulas that may contain `◯` is right and is
  known (the fragment's results are stated for ◯-free hypotheses and
  conclusions; `Results/Fragment.lean` says so in its header).
* `CAx` against `InstOf`: the reader compared the seven constructors token
  by token and found the same formulas and side conditions.  That is the
  content of `InstOfIff`, since PROVED.
* Constraint models, forcing, `Tr`, frames, points, `upModel`,
  `canonModel`: as meant.

**The statements.**  One is false, and is now recorded as such.

* T14 at *wait* (`Independent .wait`, G6.7): REFUTED.  The reader's
  derivation of *wait* from *bounded* is the one the agent of task F found
  independently; it is `Wait.waitDerivable` in
  `LaxLogic/PLL/PST/Results/Wait.lean`, checked by the kernel.  The
  consequences are stated in `LaxLogic/PLL/PST/StatementsSix.lean` (the
  calculus has six schemas) and PROVED in the same results file.
* T14 at *delay* (G6.6): the reader gives a model.  The operator checked it
  by hand; it is the design of task H (`brief-2-3.md`).  Not yet checked by
  the kernel when this was written.
* The reader's "missing statement", `CirD ∅ φ ↔ UnboundedValid φ`, is
  `cirD_iff` of `CircuitComplete.lean`, proved before the campaign; the
  extract held the campaign's goals only.
* T4: the reader shows that injectivity of the reading cannot be dropped
  (one signal, every atom read alike: `p ↠ q` is valid and not derivable
  from `Excl`), and notes that an injective reading needs infinitely many
  signals.  Both agree with the statement as designed (`PSTComplete` has
  `Same` for readings that are not injective).
* T7 (`MendlerLinSound`): the reader claims that "flat" cannot be weakened
  to "∨-free" for `γ`: with `γ := ◯r`, `φ := ◯p`, `ψ := q` the scheme is not
  valid.  Screened by the decision procedure on 2026-12-18 (evaluated
  compiled: evidence, not a kernel check): that instance is not valid; the
  same with `γ := r` is valid; the same with `φ := p` and `γ := ◯r` is
  valid.  As the reader says.

**Side conditions.**  The reader's calculation that `(std C ↠ α) ↠ α` is
valid for every `C` when `α` is flat agrees with the operator's reading of
the proof `cax_sound`, which does not use that `C` is ∨-free in *bounded*
and in *wait*.  The schemas are kept as they are: a weaker axiom makes
completeness the stronger statement.

**Names.**  `UnboundedValid` is named for circuits with unbounded delays,
which the extract did not say; `isIPL` means ◯-free; `std C` is the formula
`¬¬C ↠ ◯C`, which says that `C`, if it comes to hold at all, holds after a
bounded delay.  The paper explains each where it is introduced.

**Not read back**: the proof system of the explorer and its statements S1
and S2 (they did not exist when the extract was made); the statements added
in stage 2 (`StatementsStandard.lean`, `StatementsSix.lean`).
