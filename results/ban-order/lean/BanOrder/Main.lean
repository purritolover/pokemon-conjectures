import BanOrder.Sharp
import BanOrder.Packages
import BanOrder.Strongest

/-! All six statements together. -/

namespace BanOrder

theorem main : ZeroTolerance ∧ Gap ∧ GapSharp ∧ StrongestFirst ∧ SmallPackagesFail ∧ EndlessLoop :=
  ⟨zeroTolerance, gap, gapSharp, strongestFirst, smallPackagesFail, endlessLoop⟩

end BanOrder

#print axioms BanOrder.main
