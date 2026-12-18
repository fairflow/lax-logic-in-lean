/-
The environment of the paper "An Axiomatisation of Propositional
Stabilisation Theory", for `{stmt}` and the tables: the shared notation table
(`PaperKit/Math.lean`; the sections set `paperkit.notation` to `"pst"`) and
the modules whose declarations the paper displays.  All are library modules:
the semantics, the calculus and its completeness
(`LaxLogic/PLL/Semantics/Circuit*.lean`), and the campaign's statements,
clauses and results (`LaxLogic/PLL/PST/`).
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
