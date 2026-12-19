/-
# pstrun: the producer of stage 3 (Run) of the PST campaign

2026-12-18.  A program of its own in core Lean: it imports nothing of the
library (a module that imports `PLLFormula` imports Mathlib).  So it has its
own copy of the formulas, of the normal form `nf` (`CircuitComplete.lean`)
and of truth at a world of a frame (`Tr`, `CircuitFrames.lean`), and it
prints Lean text: formulas as `PLLFormula` terms, certificates as `Point`
literals (`LaxLogic/PLL/PST/RunStatements.lean`).

**Nothing here is trusted.**  Whatever this program gets wrong, the kernel
refuses: a fact of `Facts.lean` is checked by `refutes` through the certifier
`PLLND.PST.Run.no`, a fact of `FactsValid.lean` by the kernel's own
evaluation of `validB`.

What it does for a formula `φ`: for each member `α` of `nf φ`, it goes
through the frames on the atoms of `α` (a chain of states, a subset of them
with a waiting world), smallest first (fewest states, then fewest waiting
worlds), for a world at which `α` is false.  If every member has one, the
worlds are a certificate against validity.  If some member has none, `φ` is
valid.  A search cut off at its budget is a flag, never a verdict.

    lake build pstrun
    lake exe pstrun write                  -- writes Facts.lean and FactsValid.lean, prints the table
    lake exe pstrun write DIR --profile    -- the same files in DIR, with Lean's profiler on
    lake exe pstrun table                  -- the table only
    lake exe pstrun compare MIN MAX OUT    -- prints a Lean file that compares, for the formulas of
                                           -- MIN to MAX atoms, with `decide (UnboundedValid φ)`,
                                           -- compiled; each line of the comparison is appended to OUT
    lake exe pstrun families               -- the families that grow
    lake exe pstrun time FAMILY N          -- the producer on one member of a family, timed
    lake exe pstrun fact FAMILY N          -- a Lean file with the fact for that member

Option `--budget=N`: frames tried for one member of the normal form before a
flag (default 50000000).
-/

namespace PSTRun

/-! ## 1. Formulas -/

inductive F where
  | prop (p : String)
  | bot
  | and (a b : F)
  | or (a b : F)
  | imp (a b : F)
  | lax (a : F)
  deriving Inhabited, BEq

namespace F

def neg (a : F) : F := .imp a .bot
def std (c : F) : F := .imp (neg (neg c)) (.lax c)
def byCases (x y d : F) : F := .imp (.imp x d) (.imp (.imp y d) d)

/-- As Lean source: a term of type `PLLFormula`. -/
def term : F → String
  | .prop p => "(.prop \"" ++ p ++ "\")"
  | .bot => ".falsePLL"
  | .and a b => "(.and " ++ a.term ++ " " ++ b.term ++ ")"
  | .or a b => "(.or " ++ a.term ++ " " ++ b.term ++ ")"
  | .imp a b => "(.ifThen " ++ a.term ++ " " ++ b.term ++ ")"
  | .lax a => "(.somehow " ++ a.term ++ ")"

def paren (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

/-- In the notation of the calculus: `¬ ◯` bind closest, then `∧`, `∨`, `↠`
(each to the right). -/
partial def pp : F → Nat → String
  | .prop p, _ => p
  | .bot, _ => "⊥"
  | .imp a .bot, _ => "¬" ++ pp a 4
  | .lax a, _ => "◯" ++ pp a 4
  | .and a b, c => paren (c > 3) (pp a 4 ++ " ∧ " ++ pp b 3)
  | .or a b, c => paren (c > 2) (pp a 3 ++ " ∨ " ++ pp b 2)
  | .imp a b, c => paren (c > 1) (pp a 2 ++ " ↠ " ++ pp b 1)

def text (f : F) : String := pp f 0

def atomsAcc : F → List String → List String
  | .prop p, acc => if acc.contains p then acc else acc ++ [p]
  | .bot, acc => acc
  | .and a b, acc => atomsAcc b (atomsAcc a acc)
  | .or a b, acc => atomsAcc b (atomsAcc a acc)
  | .imp a b, acc => atomsAcc b (atomsAcc a acc)
  | .lax a, acc => atomsAcc a acc

/-- The atoms, each once, in the order of first occurrence. -/
def atoms (f : F) : List String := atomsAcc f []

/-- All conjunctions of `α ↠ g α`, `α ∈ αs`, for functions `g` into `βs`
(a copy of `PLLND.Circuits.choices`). -/
def choices : List F → List F → List F
  | [], _ => [.imp .bot .bot]
  | α :: αs, βs => βs.flatMap fun β => (choices αs βs).map fun γ => .and (.imp α β) γ

/-- The members of the normal form (a copy of `PLLND.Circuits.nf`). -/
def nf : F → List F
  | .prop p => [.prop p]
  | .bot => [.bot]
  | .and φ ψ => (nf φ).flatMap fun α => (nf ψ).map fun β => .and α β
  | .or φ ψ => nf φ ++ nf ψ
  | .imp φ ψ => choices (nf φ) (nf ψ)
  | .lax φ => (nf φ).map .lax

/-- The number of members of the normal form, without building it. -/
def nfSize : F → Nat
  | .prop _ => 1
  | .bot => 1
  | .and φ ψ => nfSize φ * nfSize ψ
  | .or φ ψ => nfSize φ + nfSize ψ
  | .imp φ ψ => nfSize ψ ^ nfSize φ
  | .lax φ => nfSize φ

end F

open F

/-! ## 2. Truth at the worlds of a frame

A frame on `n` atoms: a chain of states, each a set of atoms written as a
number (bit `i` for atom `i`), in increasing order, so that one state is
included in another exactly if it comes no later; and for each state whether
it has a waiting world. -/

structure Frame where
  chain : Array Nat
  wait : Array Bool

/-- `out[i] = ∀ j ≥ i, v[j]`. -/
def suffixAll (v : Array Bool) : Array Bool := Id.run do
  let mut out := v
  let mut acc := true
  for i in [0:v.size] do
    let j := v.size - 1 - i
    acc := acc && v[j]!
    out := out.set! j acc
  return out

/-- `out[i] = ∃ j ≥ i, v[j]`. -/
def suffixAny (v : Array Bool) : Array Bool := Id.run do
  let mut out := v
  let mut acc := false
  for i in [0:v.size] do
    let j := v.size - 1 - i
    acc := acc || v[j]!
    out := out.set! j acc
  return out

def zipB (f : Bool → Bool → Bool) (a b : Array Bool) : Array Bool :=
  Array.ofFn (n := a.size) fun i => f a[i] b[i.val]!

/-- The truth of a formula at the running worlds and at the waiting worlds,
by position in the chain (the clauses of `PLLND.Circuits.Tr`). -/
def evalT (ai : String → Nat) (fr : Frame) : F → Array Bool × Array Bool
  | .prop p => let r := fr.chain.map fun m => m.testBit (ai p); (r, r)
  | .bot => let r := fr.chain.map fun _ => false; (r, r)
  | .and a b =>
      let (ra, wa) := evalT ai fr a
      let (rb, wb) := evalT ai fr b
      (zipB (· && ·) ra rb, zipB (· && ·) wa wb)
  | .or a b =>
      let (ra, wa) := evalT ai fr a
      let (rb, wb) := evalT ai fr b
      (zipB (· || ·) ra rb, zipB (· || ·) wa wb)
  | .imp a b =>
      let (ra, wa) := evalT ai fr a
      let (rb, wb) := evalT ai fr b
      let run := suffixAll (zipB (fun x y => !x || y) ra rb)
      let wv := Array.ofFn (n := fr.chain.size) fun i =>
        !fr.wait[i.val]! || !wa[i.val]! || wb[i.val]!
      (run, zipB (· && ·) run (suffixAll wv))
  | .lax a =>
      let (ra, wa) := evalT ai fr a
      (suffixAny ra, wa)

/-! ## 3. The search -/

/-- A world of a frame. -/
structure World where
  frame : Frame
  running : Bool
  idx : Nat

inductive Res where
  | hit (w : World)
  | none
  | flag

instance : Inhabited Res := ⟨.none⟩

/-- The patterns of `k` Booleans with exactly `w` of them true. -/
def pats (k w : Nat) : Array (Array Bool) := Id.run do
  let mut out := #[]
  for b in [0:2 ^ k] do
    let v := Array.ofFn (n := k) fun i => b.testBit i.val
    if (v.foldl (fun c x => if x then c + 1 else c) 0) == w then out := out.push v
  return out

/-- All chains of `k` states that extend `chain`, each with the patterns `ps`
for its waiting worlds; `count` is the number of frames tried. -/
partial def dfs (ai : String → Nat) (α : F) (full k budget : Nat) (ps : Array (Array Bool))
    (chain : Array Nat) (count : Nat) : Res × Nat :=
  if chain.size == k then Id.run do
    let mut c := count
    for wv in ps do
      if c ≥ budget then return (.flag, c)
      c := c + 1
      let fr : Frame := ⟨chain, wv⟩
      let (r, w) := evalT ai fr α
      for i in [0:k] do
        if !r[i]! then return (.hit ⟨fr, true, i⟩, c)
      for i in [0:k] do
        if wv[i]! && !w[i]! then return (.hit ⟨fr, false, i⟩, c)
    return (.none, c)
  else
    let rec loop (m : Nat) (c : Nat) : Res × Nat :=
      if m > full then (.none, c)
      else
        let ok := match chain.back? with
          | none => true
          | some l => (l &&& m) == l && m != l
        if ok then
          match dfs ai α full k budget ps (chain.push m) c with
          | (.none, c') => loop (m + 1) c'
          | r => r
        else loop (m + 1) c
    loop 0 count

def indexOf (as : List String) (p : String) : Nat :=
  match as with
  | [] => 0
  | a :: as => if a == p then 0 else indexOf as p + 1

/-- A world at which `α` is false, in the smallest frame on the atoms of `α`
that has one. -/
def searchMember (α : F) (budget : Nat) : Res × Nat := Id.run do
  let as := atoms α
  let n := as.length
  let full := 2 ^ n - 1
  let mut c := 0
  for k in [1:n + 2] do
    for w in [0:k + 1] do
      let (r, c') := dfs (indexOf as) α full k budget (pats k w) #[] c
      c := c'
      match r with
      | .none => pure ()
      | r => return (r, c)
  return (.none, c)

/-! ## 4. The answer for a formula -/

/-- A world as the data of `PLLND.PST.Run.Point`. -/
structure PointData where
  states : List (List String)
  waiting : List (List String)
  running : Bool
  state : List String

def stateOf (as : List String) (m : Nat) : List String :=
  (as.zip (List.range as.length)).filterMap fun (a, i) => if m.testBit i then some a else none

def toData (α : F) (w : World) : PointData :=
  let as := atoms α
  let sts := w.frame.chain.toList.map (stateOf as)
  { states := sts
    waiting := (sts.zip w.frame.wait.toList).filterMap fun (s, b) => if b then some s else none
    running := w.running
    state := stateOf as (w.frame.chain[w.idx]!) }

def strList (l : List String) : String :=
  "[" ++ ", ".intercalate (l.map fun s => "\"" ++ s ++ "\"") ++ "]"

def strListList (l : List (List String)) : String :=
  "[" ++ ", ".intercalate (l.map strList) ++ "]"

/-- As Lean source: a term of type `PLLND.PST.Run.Point`. -/
def PointData.term (c : PointData) : String :=
  "{ states := " ++ strListList c.states ++ ", waiting := " ++ strListList c.waiting ++
    ", running := " ++ toString c.running ++ ", state := " ++ strList c.state ++ " }"

inductive Verdict where
  | valid | notValid | flag
  deriving BEq

def Verdict.text : Verdict → String
  | .valid => "valid"
  | .notValid => "not valid"
  | .flag => "flag"

structure Answer where
  verdict : Verdict
  members : Nat
  points : List PointData
  frames : Nat
  note : String

/-- The largest normal form that is built. -/
def memberCap : Nat := 200000

def solve (φ : F) (budget : Nat) : Answer :=
  let size := nfSize φ
  if size > memberCap then
    { verdict := .flag, members := size, points := [], frames := 0,
      note := s!"the normal form has {size} members, above the cap {memberCap}" }
  else Id.run do
    let mut pts : Array PointData := #[]
    let mut frames := 0
    let mut flagged := false
    for α in nf φ do
      let (r, c) := searchMember α budget
      frames := frames + c
      match r with
      | .none =>
          return { verdict := .valid, members := size, points := [], frames := frames, note := "" }
      | .flag => flagged := true
      | .hit w => pts := pts.push (toData α w)
    if flagged then
      return { verdict := .flag, members := size, points := [], frames := frames,
               note := s!"a member was cut off at the budget of {budget} frames" }
    return { verdict := .notValid, members := size, points := pts.toList, frames := frames,
             note := "" }

def Answer.states (a : Answer) : Nat := a.points.foldl (fun n c => n + c.states.length) 0
def Answer.waits (a : Answer) : Nat := a.points.foldl (fun n c => n + c.waiting.length) 0

/-! ## 5. The corpus -/

structure Entry where
  name : String
  formula : F
  /-- The status on record, if there is one: `some true` is valid. -/
  expect : Option Bool
  source : String

def p : F := .prop "p"
def q : F := .prop "q"
def r : F := .prop "r"
def s : F := .prop "s"

def pn (i : Nat) : F := .prop s!"p{i}"

def bigAnd : List F → F
  | [] => .imp .bot .bot
  | [a] => a
  | a :: l => .and a (bigAnd l)

/-- `◯p1 ∧ … ∧ ◯pn ↠ ◯(p1 ∧ … ∧ pn)`: valid, `n` atoms, one member. -/
def laxAnd (n : Nat) : F :=
  let ps := (List.range n).map fun i => pn (i + 1)
  .imp (bigAnd (ps.map .lax)) (.lax (bigAnd ps))

/-- `bd 1 = p1 ∨ ¬p1`, `bd (n+1) = p(n+1) ∨ (p(n+1) ↠ bd n)`: not valid,
`n` atoms, `n + 1` members.  Each member is false at a frame of one state
(measured 2026-12-18: the certificates have one state per world); what grows
is the search, which tries the states in the order of their numbers, so that
a member false only at a state with many atoms is reached after up to `2ⁿ`
frames. -/
def height : Nat → F
  | 0 => .bot
  | 1 => .or (pn 1) (neg (pn 1))
  | n + 1 => .or (pn (n + 1)) (.imp (pn (n + 1)) (height n))

/-- `(p ∨ q) ∧ … ∧ (p ∨ q)`, `n` times: not valid, two atoms, `2ⁿ` members. -/
def orPow (n : Nat) : F := bigAnd (List.replicate n (.or p q))

/-- `(p ∨ q) ∧ … ∧ (p ∨ q) ↠ p ∨ q`: valid, two atoms, `2^(2ⁿ)` members. -/
def orChoice (n : Nat) : F := .imp (orPow n) (.or p q)

/-- `nest 0 = p`, `nest (n+1) = ◯(nest n) ↠ ◯p`: one atom, one member,
`◯` and `↠` nested `n` deep. -/
def nest : Nat → F
  | 0 => p
  | n + 1 => .imp (.lax (nest n)) (.lax p)

def families : List (String × (Nat → F) × String) :=
  [("laxAnd", laxAnd, "◯p1 ∧ … ∧ ◯pn ↠ ◯(p1 ∧ … ∧ pn): atoms, valid"),
   ("height", height, "bd 1 = p1 ∨ ¬p1, bd (n+1) = p(n+1) ∨ (p(n+1) ↠ bd n): atoms, not valid"),
   ("orPow", orPow, "(p ∨ q) ∧ … ∧ (p ∨ q), n times: members of the normal form, not valid"),
   ("orChoice", orChoice, "(p ∨ q) ∧ … ∧ (p ∨ q) ↠ p ∨ q: members of the normal form, valid"),
   ("nest", nest, "nest 0 = p, nest (n+1) = ◯(nest n) ↠ ◯p: nesting of ◯ and ↠")]

def schemaSrc : String := "an instance of a schema of CAx (Statements.lean, InstOf)"
def exSrc : String := "Results/Examples.lean"
def briefSrc : String := "brief-3-1.md"

def corpus : List Entry :=
  [ -- the seven schemas, on atoms and with a compound formula in one place
    ⟨"axNoFail", neg (.lax .bot), some true, schemaSrc ++ ": noFail"⟩,
    ⟨"axOrDist", .imp (.lax (.or p q)) (.or (.lax p) (.lax q)), some true,
      schemaSrc ++ ": orDist; " ++ exSrc ++ ", validOrDist"⟩,
    ⟨"axOrDistC", .imp (.lax (.or (.imp p q) (.lax q))) (.or (.lax (.imp p q)) (.lax (.lax q))),
      some true, schemaSrc ++ ": orDist, φ := p ↠ q, ψ := ◯q"⟩,
    ⟨"axSplit", .imp (.imp p (.or q r)) (.or (.imp p q) (.imp p r)), some true,
      schemaSrc ++ ": split"⟩,
    ⟨"axSplitC", .imp (.imp (.imp p q) (.or q (.lax p)))
        (.or (.imp (.imp p q) q) (.imp (.imp p q) (.lax p))), some true,
      schemaSrc ++ ": split, A := p ↠ q, φ := q, ψ := ◯p"⟩,
    ⟨"axLinear", byCases (.imp p q) (.imp q p) r, some true, schemaSrc ++ ": linear"⟩,
    ⟨"axLinearC", byCases (.imp (neg p) q) (.imp q (neg p)) (.lax r), some true,
      schemaSrc ++ ": linear, α := ¬p, β := q, D := ◯r"⟩,
    ⟨"axDelay", byCases (.imp (.lax p) (.lax q)) (.imp (.imp (.lax p) (.lax q)) (.lax p)) r,
      some true, schemaSrc ++ ": delay"⟩,
    ⟨"axDelayC", byCases (.imp (.lax (neg p)) (.lax q))
        (.imp (.imp (.lax (neg p)) (.lax q)) (.lax (neg p))) (.lax q), some true,
      schemaSrc ++ ": delay, α := ¬p, β := q, D := ◯q"⟩,
    ⟨"axWait", .imp (.lax p) (byCases p (std q) r), some true, schemaSrc ++ ": wait"⟩,
    ⟨"axWaitC", .imp (.lax (.imp p q)) (byCases (.imp p q) (std p) (.lax q)), some true,
      schemaSrc ++ ": wait, A := p ↠ q, C := p, D := ◯q"⟩,
    ⟨"axBounded", .imp (.imp (std q) p) p, some true, schemaSrc ++ ": bounded"⟩,
    ⟨"axBoundedC", .imp (.imp (std (.imp p (.lax q))) (neg p)) (neg p), some true,
      schemaSrc ++ ": bounded, C := p ↠ ◯q, α := ¬p"⟩,
    -- the examples of Results/Examples.lean
    ⟨"exSomehowElim", .imp (.lax p) p, some false, exSrc ++ ", notValidSomehowElim"⟩,
    ⟨"exStd", std p, some false, exSrc ++ ", notValidStd"⟩,
    ⟨"exNotNotStd", neg (neg (std p)), some true, exSrc ++ ", validNotNotStd"⟩,
    ⟨"exSomehowNotNot", .imp (.lax p) (neg (neg p)), some true, exSrc ++ ", validSomehowNotNot"⟩,
    ⟨"exEM", .or p (neg p), some false, exSrc ++ ", notValidEM"⟩,
    ⟨"exDNE", .imp (neg (neg p)) p, some false, exSrc ++ ", notValidDNE"⟩,
    ⟨"exWEM", .or (neg p) (neg (neg p)), some false, exSrc ++ ", notValidWEM"⟩,
    ⟨"exLinearOr", .or (.imp p q) (.imp q p), some false, exSrc ++ ", notValidLinear"⟩,
    ⟨"exSomehowImp", .imp (.imp (.lax p) (.lax q)) (.lax (.imp p q)), some false,
      exSrc ++ ", notValidSomehowImp"⟩,
    ⟨"exLinModal", .imp (.and (.imp (.imp (.lax p) q) (.lax r)) (.imp (.imp q (.lax p)) (.lax r)))
        (.lax r), some false, exSrc ++ ", notValidLinModal"⟩,
    ⟨"exFm4", .imp (.and (.imp (.imp (.imp p (.lax q)) (.lax q)) (.lax r))
        (.imp (.imp p (.lax q)) (.lax r))) (.lax r), some true,
      exSrc ++ ", fm4: formula (4) of Fairtlough and Mendler 2003"⟩,
    -- not valid
    ⟨"nvPeirce", .imp (.imp (.imp p q) p) p, some false, briefSrc ++ ": Peirce's law"⟩,
    ⟨"nvSomehowImpElim", .imp (.lax (.imp p q)) (.imp p q), some false, briefSrc⟩,
    ⟨"nvSplitOr", .imp (.imp (.or p s) (.or q r)) (.or (.imp (.or p s) q) (.imp (.or p s) r)),
      none, briefSrc ++ ": split with a disjunction for the antecedent"⟩,
    -- valid, for contrast
    ⟨"vSomehowIdem", .imp (.lax (.lax p)) (.lax p), some true, briefSrc⟩,
    ⟨"vSomehowMap", .imp (.imp p q) (.imp (.lax p) (.lax q)), some true, briefSrc⟩,
    ⟨"vSomehowUnit", .imp p (.lax p), some true, "PLL"⟩,
    ⟨"vNotNotSomehow", .imp (neg (neg (.lax p))) (.lax (neg (neg p))), none,
      briefSrc ++ ": to find out"⟩,
    -- the families that grow
    ⟨"laxAnd1", laxAnd 1, some true, "family laxAnd"⟩,
    ⟨"laxAnd2", laxAnd 2, some true, "family laxAnd"⟩,
    ⟨"laxAnd3", laxAnd 3, some true, "family laxAnd"⟩,
    ⟨"height1", height 1, some false, "family height"⟩,
    ⟨"height2", height 2, some false, "family height"⟩,
    ⟨"height3", height 3, some false, "family height"⟩,
    ⟨"height4", height 4, some false, "family height"⟩,
    ⟨"orPow1", orPow 1, some false, "family orPow"⟩,
    ⟨"orPow2", orPow 2, some false, "family orPow"⟩,
    ⟨"orPow3", orPow 3, some false, "family orPow"⟩,
    ⟨"orPow4", orPow 4, some false, "family orPow"⟩,
    ⟨"orChoice1", orChoice 1, some true, "family orChoice"⟩,
    ⟨"orChoice2", orChoice 2, some true, "family orChoice"⟩,
    ⟨"nest1", nest 1, none, "family nest"⟩,
    ⟨"nest2", nest 2, none, "family nest"⟩,
    ⟨"nest3", nest 3, none, "family nest"⟩,
    ⟨"nest4", nest 4, none, "family nest"⟩,
    ⟨"nest5", nest 5, none, "family nest"⟩,
    ⟨"nest6", nest 6, none, "family nest"⟩ ]

/-! ## 6. What is printed -/

structure Row where
  entry : Entry
  answer : Answer
  micros : Nat

def run (e : Entry) (budget : Nat) : IO Row := do
  let t ← IO.monoNanosNow
  let a ← IO.lazyPure fun _ => solve e.formula budget
  let frames := a.frames
  let t' ← IO.monoNanosNow
  return { entry := e, answer := { a with frames := frames }, micros := (t' - t) / 1000 }

def Row.agrees (row : Row) : Bool :=
  match row.entry.expect, row.answer.verdict with
  | some true, .notValid => false
  | some false, .valid => false
  | _, _ => true

def tableHeader : String :=
  "| name | formula | atoms | members | verdict | points | states | waiting | frames tried | producer, µs |\n" ++
  "|---|---|---|---|---|---|---|---|---|---|"

def Row.line (row : Row) : String :=
  let a := row.answer
  let cert := if a.verdict == .notValid then
      s!"{a.points.length} | {a.states} | {a.waits}"
    else if a.verdict == .valid then "decision | |" else "| |"
  s!"| `{row.entry.name}` | `{row.entry.formula.text}` | {(atoms row.entry.formula).length} | " ++
  s!"{a.members} | {a.verdict.text}{if row.agrees then "" else " (AGAINST THE RECORD)"} | " ++
  s!"{cert} | {a.frames} | {row.micros} |"

def factsHeader (profile : Bool) : String :=
  "import LaxLogic.PLL.PST.Run.Refute\n\n" ++
  "/-!\n" ++
  "# PST, stage 3 (Run): the formulas of the corpus that are not valid\n\n" ++
  "GENERATED by `lake exe pstrun write` (`tools/PSTRun.lean`); do not edit.\n\n" ++
  "One theorem `Refutable φ` for each formula of the corpus that the producer\n" ++
  "found not valid.  The certificate is a list of worlds of frames, one for each\n" ++
  "member of the normal form of `φ`, in the order of the normal form; the kernel\n" ++
  "runs the check `refutes` on it (`Certifier.verdict`, `by decide +kernel`).\n" ++
  "`Refutable φ` is `¬ UnboundedValid φ` by `refutableIff`, and gives `¬ StD ∅ φ`\n" ++
  "by `refutesNoDerivation` (`LaxLogic/PLL/PST/Run/Complete.lean`).\n" ++
  "-/\n\n" ++
  "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n" ++
  (if profile then "set_option profiler true\nset_option profiler.threshold 1\n" else "") ++
  "\nnamespace PLLND.PST.Run.Corpus\n"

def validHeader (profile : Bool) : String :=
  "import LaxLogic.PLL.PST.Run.Decide\n\n" ++
  "/-!\n" ++
  "# PST, stage 3 (Run): the valid formulas of the corpus\n\n" ++
  "GENERATED by `lake exe pstrun write` (`tools/PSTRun.lean`); do not edit.\n\n" ++
  "One theorem `UnboundedValid φ` for each formula of the corpus that the\n" ++
  "producer found valid, by `fastDecision` and the kernel's evaluation of\n" ++
  "`validB φ` (`by decide +kernel`).  The producer gives no certificate on this\n" ++
  "side: the kernel runs the decision.\n" ++
  "-/\n\n" ++
  "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n" ++
  (if profile then "set_option profiler true\nset_option profiler.threshold 1\n" else "") ++
  "\nopen PLLND.Circuits\n\nnamespace PLLND.PST.Run.Corpus\n"

def defText (name : String) (e : Entry) (verdict : String) : String :=
  s!"\n/-- `{e.formula.text}`.  {verdict}.  Source: {e.source}. -/\n" ++
  s!"def {name} : PLLFormula :=\n  {e.formula.term}\n"

def refutableText (name : String) (a : Answer) : String :=
  s!"\n/-- {a.members} member(s) of the normal form; {a.points.length} world(s), " ++
  s!"{a.states} state(s) and {a.waits} waiting world(s) in their frames. -/\n" ++
  s!"theorem {name}_refutable : Refutable {name} :=\n  no.verdict {name}\n    [" ++
  ",\n     ".intercalate (a.points.map PointData.term) ++ "]\n"

def validText (name : String) (a : Answer) : String :=
  s!"\n/-- {a.members} member(s) of the normal form. -/\n" ++
  s!"theorem {name}_valid : UnboundedValid {name} :=\n" ++
  s!"  (fastDecision {name}).1 (by decide +kernel)\n"

def factsFooter : String :=
  "\nend PLLND.PST.Run.Corpus\n\n#axioms_within_file [propext, Quot.sound]\n"

def validFooter : String :=
  "\nend PLLND.PST.Run.Corpus\n\n#axioms_within_file [propext, Classical.choice, Quot.sound]\n"

/-- In a profiled copy, a line after each fact that names it, so that the
profiler's lines before it can be read as that fact's (check the copy with
`-DElab.async=false`, so that the facts are checked in the order of the file). -/
def markText (profile : Bool) (name : String) : String :=
  if profile then s!"#print \"MARK {name}\"\n" else ""

def factsFile (rows : List Row) (profile : Bool) : String :=
  factsHeader profile ++
  String.join ((rows.filter fun row => row.answer.verdict == .notValid).map fun row =>
    defText row.entry.name row.entry "Not valid" ++ markText profile (row.entry.name ++ " def") ++
    refutableText row.entry.name row.answer ++ markText profile row.entry.name) ++
  factsFooter

def validFile (rows : List Row) (profile : Bool) : String :=
  validHeader profile ++
  String.join ((rows.filter fun row => row.answer.verdict == .valid).map fun row =>
    defText row.entry.name row.entry "Valid" ++ markText profile (row.entry.name ++ " def") ++
    validText row.entry.name row.answer ++ markText profile row.entry.name) ++
  validFooter

/-- A Lean file that evaluates `decide (UnboundedValid φ)`, compiled, for the
entries of at most `maxAtoms` atoms, and appends one line for each to `out`. -/
def compareFile (rows : List Row) (minAtoms maxAtoms : Nat) (out : String) : String :=
  "import LaxLogic.PLL.PST.RunStatements\n\n" ++
  "open PLLND PLLFormula PLLND.Circuits\n\n" ++
  "def pstCompare (name producer : String) (φ : PLLFormula) : IO Unit := do\n" ++
  "  let t ← IO.monoMsNow\n" ++
  "  let b ← IO.lazyPure fun _ => decide (UnboundedValid φ)\n" ++
  "  let t' ← IO.monoMsNow\n" ++
  "  let d := if b then \"valid\" else \"not valid\"\n" ++
  "  let h ← IO.FS.Handle.mk \"" ++ out ++ "\" .append\n" ++
  "  h.putStrLn (s!\"{name}: producer {producer}, decide {d}: \" ++\n" ++
  "    s!\"{if d == producer then \"agree\" else \"DISAGREE\"}, {t' - t} ms\")\n" ++
  "  h.flush\n\n" ++
  String.join ((rows.filter fun row =>
      let n := (atoms row.entry.formula).length
      minAtoms ≤ n && n ≤ maxAtoms && row.answer.verdict != .flag).map fun row =>
    s!"#eval pstCompare \"{row.entry.name}\" \"{row.answer.verdict.text}\" {row.entry.formula.term}\n")

/-- A Lean file with the fact for one formula. -/
def probeFile (e : Entry) (a : Answer) : String :=
  match a.verdict with
  | .notValid =>
      "import LaxLogic.PLL.PST.Run.Refute\n\n" ++
      "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n" ++
      "set_option profiler true\nset_option profiler.threshold 1\n\n" ++
      "namespace PLLND.PST.Run.Probe\n" ++
      defText "probe" e "Not valid" ++ markText true "probe def" ++ refutableText "probe" a ++
      markText true "probe" ++ "\nend PLLND.PST.Run.Probe\n"
  | .valid =>
      "import LaxLogic.PLL.PST.Run.Decide\n\n" ++
      "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n" ++
      "set_option profiler true\nset_option profiler.threshold 1\n\n" ++
      "open PLLND.Circuits\n\nnamespace PLLND.PST.Run.Probe\n" ++
      defText "probe" e "Valid" ++ markText true "probe def" ++ validText "probe" a ++
      markText true "probe" ++ "\nend PLLND.PST.Run.Probe\n"
  | .flag => s!"-- flag: {a.note}\n"

def findFamily (name : String) : Option (Nat → F) :=
  (families.find? fun x => x.1 == name).map fun x => x.2.1

def usage : String :=
  "usage: pstrun write [DIR] [--profile] | table | compare MIN MAX OUT | families | " ++
  "time FAMILY N | fact FAMILY N    [--budget=N]"

end PSTRun

open PSTRun in
def main (args : List String) : IO UInt32 := do
  let budget := (args.filterMap fun a =>
    if a.startsWith "--budget=" then (a.drop 9).toNat? else none).head?.getD 50000000
  let profile := args.contains "--profile"
  let args := args.filter fun a => !a.startsWith "--"
  match args with
  | "write" :: rest =>
      let dir := rest.head?.getD "LaxLogic/PLL/PST/Run"
      let rows ← corpus.mapM fun e => run e budget
      IO.FS.writeFile (dir ++ "/Facts.lean") (factsFile rows profile)
      IO.FS.writeFile (dir ++ "/FactsValid.lean") (validFile rows profile)
      IO.println tableHeader
      for row in rows do IO.println row.line
      let bad := rows.filter fun row => !row.agrees
      let flags := rows.filter fun row => row.answer.verdict == .flag
      for row in flags do IO.eprintln s!"flag: {row.entry.name}: {row.answer.note}"
      for row in bad do IO.eprintln s!"AGAINST THE RECORD: {row.entry.name}"
      IO.eprintln s!"{rows.length} formulas: {(rows.filter fun row => row.answer.verdict == .valid).length} valid, {(rows.filter fun row => row.answer.verdict == .notValid).length} not valid, {flags.length} flagged; wrote {dir}/Facts.lean and {dir}/FactsValid.lean"
      return (if bad.isEmpty then 0 else 2)
  | ["table"] =>
      let rows ← corpus.mapM fun e => run e budget
      IO.println tableHeader
      for row in rows do IO.println row.line
      return 0
  | ["compare", lo, hi, out] =>
      let rows ← corpus.mapM fun e => run e budget
      IO.print (compareFile rows lo.toNat! hi.toNat! out)
      return 0
  | ["families"] =>
      for (name, _, doc) in families do IO.println s!"{name}: {doc}"
      return 0
  | ["time", fam, n] =>
      match findFamily fam with
      | none => IO.eprintln s!"no family {fam}"; return 2
      | some f =>
          let e : Entry := ⟨s!"{fam}{n}", f n.toNat!, none, s!"family {fam}"⟩
          let row ← run e budget
          IO.println row.line
          if row.answer.verdict == .flag then IO.eprintln s!"flag: {row.answer.note}"
          return (if row.answer.verdict == .flag then 3 else 0)
  | ["fact", fam, n] =>
      match findFamily fam with
      | none => IO.eprintln s!"no family {fam}"; return 2
      | some f =>
          let e : Entry := ⟨s!"{fam}{n}", f n.toNat!, none, s!"family {fam}"⟩
          let row ← run e budget
          IO.print (probeFile e row.answer)
          IO.eprintln row.line
          return (if row.answer.verdict == .flag then 3 else 0)
  | _ =>
      IO.eprintln usage
      return 2
