/-
The presentation blocks of the stabilisation paper: those shared with the
other papers (`PaperKit/Blocks.lean`), over this paper's environment
(`PSTPaper/Math.lean`), and the letters that tell two works of one year
apart in the citations.
-/
import PaperKit.Blocks
import PSTPaper.Math
import CLPPaper.Cite

/-! Two works of Mendler from 2000 are cited: the paper in the Logic Journal
of the IGPL, which has the theory PST, reads "Mendler (2000a)", and the paper
in Formal Methods in System Design "Mendler (2000b)". -/

#cite_suffix "Mendler2000" "a"
#cite_suffix "Mendler2000a" "b"
