import Arena.Consequences

/-! Small evaluations of all six public functions. The second input
passes the precondition for finite-work search and fails both early
tests. A single visit at the origin is an insufficient upper bound. -/
namespace Arena.WorkedExample
open Arena Arena.Questions

def rows : Rectangle := (1, 2, [[3, 0]])
def grain : Request := (rows, [((0, 0), 1)])

/-- info: [false, true, false, false, false] -/
#guard_msgs in
#eval [decideLevine rows, decidePC grain, decideSite (grain, (1, 0)),
       decideWork grain, decideRobust rows]

/-- info: 1 -/
#guard_msgs in
#eval criticalMass (1, 1, [[3]])

def pairInput : Request := ((3, 2, [[3, 0], [0, 0], [3, 0]]), [(O, 1)])

/-- info: [true, false, false, false, true, true] -/
#guard_msgs in
#eval let z := indexRequest pairInput
      [Work.eligible z, Work.success z (Runtime.batch z), Work.ray z,
       Work.success z [(O, 1)], Work.success z [(W O, 1), (O, 1)],
       decideWork pairInput]

end Arena.WorkedExample
