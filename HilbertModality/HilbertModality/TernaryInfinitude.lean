import HilbertModality.DefectReduced
import HilbertModality.TripleLower
import HilbertModality.PairResult
import HilbertModality.FrameResult

namespace HilbertModality.Rows

theorem ternaryInfinitude : Defect.TernaryCases := by
  intro H ha hf hn he h4 hh
  have hp := pos ha.wellFormed (by decide : 0 < 3) he
  rcases hh with ⟨h2,h3,h3'⟩|⟨h2,h3⟩|⟨h2,h3⟩
  · by_cases hc : coeff H 3 = 3
    · exact Triple.lower ⟨ha,hn,h2,hc⟩
    exact Mixed.lower ⟨ha,hn,he,by omega,h4⟩
  · by_cases hc : coeff H 3 ≤ 3
    · exact Frame.ternary ha hn h2 hp hc
    exact Mixed.lower ⟨ha,hn,he,by omega,h4⟩
  exact Pair.lower ha hf hn he h2 h3 h4

end HilbertModality.Rows
