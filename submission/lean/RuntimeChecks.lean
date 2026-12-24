import Arena.WorkDecision
import Arena.WorkRobustDecision
import Arena.PaperExamples

/-! Small computations on the actual total functions. The general theorems
do not rely on these executions. Examples include an unstable raw table,
an infinite activated stripe with finite counts, and nonaxial periods. -/
namespace Arena.Tests
open Arena.Runtime Arena.Torus

def two : Input := (0,0,[[2]])
def three : Input := (0,0,[[3]])
def four : Input := (0,0,[[4]])
def stripe : Input := (0,1,[[3,0]])
def oblique : Skew.Data := (((1,1),(1,2)),[(O,3)])
def conflict : Skew.Data := (((1,1),(1,2)),[(O,3),((1,1),2)])

/-- info: [false, true, false] -/
#guard_msgs in
#eval [Runtime.levine two,Runtime.levine three,Runtime.levine stripe]

/-- info: [true, false, false, true, true, true, false] -/
#guard_msgs in
#eval [pc (three,[]),pc (three,[(O,1)]),pc (four,[]),
  pc (two,[(O,1),(O,2)]),pc (stripe,[(O,1)]),pc (three,[((1,0),0)]),
  pc (three,[((17,-23),0),((17,-23),1)])]

/-- info: [false, true, true] -/
#guard_msgs in
#eval [atSite ((stripe,[(O,1)]),(20,0)),atSite ((three,[(O,1)]),(-71,123)),
  atSite ((four,[]),O)]

/-- info: [true, false, true, false, false] -/
#guard_msgs in
#eval [levineBasis oblique,levineBasis conflict,pcBasis (oblique,[]),
  pcBasis (oblique,[(O,1)]),pcBasis (conflict,[])]

/-- info: [0, 1, 0] -/
#guard_msgs in
#eval [threshold two,threshold three,threshold stripe]

-- Call the point certificate search directly, bypassing early exits.
/-- info: true -/
#guard_msgs in
#eval Runtime.point (three,[]) ((Finite.screen_point_iff _).mp (by decide))

-- An unstable but stabilizable raw background retains all four incidences.
/-- info: true -/
#guard_msgs in
#eval pc ((0,1,[[4,0]]),[(O,3)])

-- Dimensions here are the actual periods, as in the two questions.
/-- info: [true, false, true, true, false, true] -/
#guard_msgs in
#eval [Questions.decideLevine LevineFigure.table,
  Questions.decideLevine (1,2,[[3,0]]),
  Questions.decidePC ((1,1,[[3]]),[]),
  Questions.decidePC ((1,2,[[4,0]]),[(O,3)]),
  Questions.decidePC ((1,1,[[4]]),[]),
  Questions.decideSite (((1,1,[[3]]),[((-4,9),1)]),(-111,37))]

end Arena.Tests

namespace Arena.Contrasts.Tests
open Questions

/-- info: [true, false, false, true] -/
#guard_msgs in
#eval [decidePC ((1,2,[[5,1]]),[]),
       decidePC ((1,2,[[5,1]]),[((-2,7),1)]),
       decidePC ((1,2,[[5,1]]),[((0,0),1)]),
       decidePC ((2,2,[[2,3],[3,2]]),[((0,0),1),((2,0),1)])]

end Arena.Contrasts.Tests

namespace Arena.Work.Tests
open Questions

-- The two rows of threes and zeroes give infinitely many first
-- firings with bounded visits. On five and one, the raw table
-- stabilizes immediately after a first round of infinite support.
/-- info: [true, true, false, false, false, true] -/
#guard_msgs in
#eval [decideWork ((1,1,[[3]]),[]),
       decideWork ((1,1,[[2]]),[((0,0),2)]),
       decideWork ((1,1,[[3]]),[((0,0),1)]),
       decideWork ((1,2,[[3,0]]),[((0,0),1)]),
       decideWork ((1,2,[[5,1]]),[]),
       decideWork ((2,2,[[2,3],[3,2]]),[((0,0),1),((2,0),1)])]

/-- info: [true, false, false] -/
#guard_msgs in
#eval [decideRobust (1,1,[[2]]), decideRobust (1,1,[[3]]), decideRobust (1,2,[[3,0]])]

-- Reject a seed with no firing and a displacement with no rise.
/-- info: [true, false, false] -/
#guard_msgs in
#eval [endless ((0,1,[[3,0]]),[(O,1)]) ([O],1,E O,0,E O,[O],0,1),
       endless ((0,1,[[3,0]]),[]) ([O],1,E O,0,E O,[O],0,1),
       endless ((0,1,[[3,0]]),[(O,1)]) ([O],1,E O,0,O,[O],0,1)]

end Arena.Work.Tests
