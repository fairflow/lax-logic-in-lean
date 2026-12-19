import VersoManual
import PSTAbstract.Paper

open Verso.Genre.Manual

/-- Vanilla Verso (Manual genre): HTML and TeX from one source.  Render with
`scripts/pst-abstract.sh`. -/
def main (args : List String) : IO UInt32 :=
  manualMain (%doc PSTAbstract.Paper) (options := args)
    (config := { sourceLink := some "https://github.com/fairflow/lax-logic-in-lean",
                 issueLink := some "https://github.com/fairflow/lax-logic-in-lean/issues" })
