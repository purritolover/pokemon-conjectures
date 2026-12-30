import Retest.Answer
import Retest.Same
import Retest.Tweak

namespace Retest

theorem main : AnswerCapsUsage ∧ AnswerExists ∧ SameTestOppositeTruth ∧
    TweakPaysOnlyAfterOvershoot :=
  ⟨answerCapsUsage, answerExists, sameTestOppositeTruth, tweakPaysOnlyAfterOvershoot⟩

end Retest

#print axioms Retest.main
