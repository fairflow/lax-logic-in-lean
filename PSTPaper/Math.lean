/-
The environment of the paper "An Axiomatisation of Propositional
Stabilisation Theory", for `{stmt}` and the tables: the shared notation table
(`PaperKit/Math.lean`; the sections set `paperkit.notation` to `"pst"`) and
the modules whose declarations the paper displays.  All are library modules:
the semantics, the calculus and its completeness
(`LaxLogic/PLL/Semantics/Circuit*.lean`), and the campaign's statements,
clauses and results (`LaxLogic/PLL/PST/`).  Version 0.4 (2026-12-19) adds
the cut-free calculi (`PST/CutFree/`, `PST/CutFreeO/`), the ingredients of
the complexity of validity (`PST/Complexity/`) and the `◯`-free fragment of
Circuit-PLL (`LaxLogic/PLL/CircuitPLL/`).  Version 0.5 (2026-12-19) adds
Mendler's bounds (`PST/Bounds/`), and `LaxLogic/PLL/PST/Bounds/Clauses.lean`, the
clauses of the definitions of `PST/Bounds/Statements.lean` that the section
"Bounds" prints, one lemma each: the one module of the paper that is not a
library module (see its header).  Version 0.8 (2026-12-19) adds the effective
versions and the tiling reduction as a program (`PST/Effective/Results.lean`).
-/
import PaperKit.Math
import LaxLogic.PLL.Semantics.CircuitSchematicFrames
import LaxLogic.PLL.PST.Statements
import LaxLogic.PLL.PST.Clauses
import LaxLogic.PLL.PST.Results
import LaxLogic.PLL.PST.Run.Complete
import LaxLogic.PLL.PST.Run.Decide
import LaxLogic.PLL.PST.Run.Facts
import LaxLogic.PLL.PST.Run.Stated
import LaxLogic.PLL.PST.CutFree.Results
import LaxLogic.PLL.PST.CutFree.Decide
import LaxLogic.PLL.PST.CutFreeO.Results2
import LaxLogic.PLL.PST.CutFreeO.DecideG
import LaxLogic.PLL.PST.CutFreeO.FlatCut
import LaxLogic.PLL.PST.Complexity.Small
import LaxLogic.PLL.PST.Complexity.Glivenko
import LaxLogic.PLL.PST.Complexity.Cells
import LaxLogic.PLL.CircuitPLL.Results
import LaxLogic.PLL.CircuitPLL.Decide
import LaxLogic.PLL.CircuitPLL.Cells
import LaxLogic.PLL.PST.Bounds.Horn
import LaxLogic.PLL.PST.Bounds.Conjecture
import LaxLogic.PLL.PST.Bounds.Realisers
import LaxLogic.PLL.PST.Bounds.Clauses
import LaxLogic.PLL.PST.Closure.Results
import LaxLogic.PLL.PST.Undecidability.Results
import LaxLogic.PLL.PST.Effective.Results
