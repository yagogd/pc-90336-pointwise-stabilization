# Article and Lean correspondence

The entries below refer to version 1.0 of the accompanying article. Each link opens the corresponding source. The number after the filename is its line in this release. Import the listed module as `import Arena.Answers`, for example, and use `#check Arena.Questions.pc_correct` to display a type. The names are fully qualified. The groups identify proof dependencies and useful entry points. A group can contain several results whose combination is used in the paper.

## Reading the statements

Start with [Questions.lean](Arena/Questions.lean), then [Answers.lean](Arena/Answers.lean). The public interface uses actual positive periods and lists of columns. It restricts the Levine question to heights from zero to three. Arbitrary natural table heights are retained in the other question. The internal indexed input stores dimensions minus one. The Boolean for PC-90336 means finiteness. The supplied-site Boolean means infinitude. See the [README](README.md) for reproduction.

## Reading the proofs

The text and the checked development share the two algorithms, their correctness criteria and the principal reductions. Some mathematical presentations differ.

- The conventional treatment of affine cells uses rational polyhedra and common denominators. The formal treatment works with scaled integer data and witnesses for the required extremal comparisons. The support notation in the article packages separate linear estimates. The identification of the genuine convex bodies via equality of their support functions is made in the article. The polygon estimate Pinned.hull concerns a fixed pinned envelope. PointSharp, the point test and the estimates in TiltLink provide the other comparisons.
- In the descent argument for an edge, the paper uses compactness to explain the limiting comparisons. The formal proof works with finite windows and simultaneous rational approximation. Its output is the obstruction needed by the finite tests.
- The strip decision can be described by a finite graph. The proof in Lean shortens repeated slices while protecting a request. The arithmetic tests on clipped data have explicit finite implementations. Both accounts use integer quantifier elimination. The formal elimination uses products of moduli and finite choices of slack instead of the least common multiples and extremal bounds used in the article.
- The game theorem on confinement in Lean is expressed for sets meeting the quotas. Bounded path constructions in its proof underlie the strategy description in the article. The two formal redirection lemmas cover the required simultaneous test and the simple test with the same final transverse form, respectively. The article explains the more general simple change of direction directly.
- At an uncertified trial gradient the implemented pair test is implied by validity on all physical cylinders and implies validity on cylinders within the trial bound. It need not decide the latter predicate exactly. Certified cylinder gradients give the required exact tests.
- The full polygon and segment rejection tests are used after the preliminary reductions. The genuine dimension, exact envelope and threshold at which a periodic tail begins are existence data in completeness proofs. Acceptance of a negative witness bounds physical competitors. The proposed function need neither be local nor equal the genuine envelope. A segment certificate only requires the weaker shape and end conditions in the segment section. In the general finite-change test the finite symmetric difference and the restriction on new sites are separate requirements. FiniteFinal specializes this test to pinned masks. The input need not include them.
- Both cofinality proofs use a finite backward cone to realize prescribed counts from a parallel round. The converse compares arbitrary finite legal words with the rounds. The separate finite simulation for the sublattice illustrates the lower bound. Lean checks a different finite witness for the same segment.
- The program uses certified early exits. The public least-mass theorem in Consequences applies to the actual positive periods. The underlying result in Threshold uses the internal stable table. The translated six-site example is centred at its source when this theorem is used.

- For finite work the statement refers to all lengths of finite legal words. It also gives the terminal-word and global-time versions with their respective hypotheses. The test for robustness has one bit for every stable table. The bound on work may depend on the addition. The Lean proof of an infinite seed uses positive growth in an integral polar direction. The article gives the equivalent argument by intersecting paths in the opposite direction with a finite section.
- The additional functions in the Questions namespace are declared with their proofs in the Consequences, WorkDecision and WorkRobustDecision modules. All distinct names in this index are checked by IndexChecks.lean. All modules in the index are imported transitively by `import Arena`.

## Locations

### Theorem A · Existence of a positive explosive mass

- [`Arena.Questions.levine`](Arena/Answers.lean#L59) — Answers.lean, line 59
- [`Arena.Questions.decideLevine_pr`](Arena/Answers.lean#L15) — Answers.lean, line 15
- [`Arena.Questions.levine_correct`](Arena/Answers.lean#L34) — Answers.lean, line 34
- [`Arena.Runtime.levine_eq`](Arena/RunPoint.lean#L52) — RunPoint.lean, line 52
- [`Arena.Runtime.levine_primrec`](Arena/RunPoint.lean#L55) — RunPoint.lean, line 55
- [`Arena.levine_original`](Arena/Original.lean#L13) — Original.lean, line 13

### Theorem B · Specified nonnegative input, finite at zero

- [`Arena.Questions.pc90336`](Arena/Answers.lean#L60) — Answers.lean, line 60
- [`Arena.Questions.decidePC_comp`](Arena/Answers.lean#L18) — Answers.lean, line 18
- [`Arena.Questions.pc_correct`](Arena/Answers.lean#L43) — Answers.lean, line 43
- [`Arena.Runtime.pc_correct`](Arena/Runtime.lean#L18) — Runtime.lean, line 18
- [`Arena.Runtime.pc_computable`](Arena/Runtime.lean#L16) — Runtime.lean, line 16
- [`Arena.Torus.pc_uniform`](Arena/Torus.lean#L535) — Torus.lean, line 535

### Theorem B · Complementary site question and uniform programs

- [`Arena.Questions.lupercio`](Arena/Answers.lean#L61) — Answers.lean, line 61
- [`Arena.Questions.decideSite_comp`](Arena/Answers.lean#L21) — Answers.lean, line 21
- [`Arena.Questions.site_correct`](Arena/Answers.lean#L53) — Answers.lean, line 53
- [`Arena.Questions.machines`](Arena/Answers.lean#L66) — Answers.lean, line 66
- [`Arena.lupercio_site_machine`](Arena/Original.lean#L93) — Original.lean, line 93
- [`Arena.lupercio_machine`](Arena/Lupercio.lean#L43) — Lupercio.lean, line 43
- [`Arena.Runtime.decisions`](Arena/Runtime.lean#L49) — Runtime.lean, line 49
- [`Arena.Runtime.machines`](Arena/Runtime.lean#L58) — Runtime.lean, line 58

### Theorem C · Least positive mass, zero for absence

- [`Arena.Runtime.threshold_computable`](Arena/Threshold.lean#L53) — Threshold.lean, line 53
- [`Arena.Runtime.threshold_positive`](Arena/Threshold.lean#L57) — Threshold.lean, line 57
- [`Arena.Runtime.threshold_exact`](Arena/Threshold.lean#L62) — Threshold.lean, line 62
- [`Arena.Questions.criticalMass_comp`](Arena/Consequences.lean#L13) — Consequences.lean, line 13
- [`Arena.Questions.criticalMass_positive`](Arena/Consequences.lean#L16) — Consequences.lean, line 16
- [`Arena.Questions.criticalMass_correct`](Arena/Consequences.lean#L20) — Consequences.lean, line 20
- [`Arena.Questions.criticalMass_least`](Arena/Consequences.lean#L34) — Consequences.lean, line 34
- [`Arena.Questions.criticalMass_machine`](Arena/Consequences.lean#L43) — Consequences.lean, line 43

### Section 2 · Public encoding and coverage

- [`Arena.Questions.raw_eq`](Arena/PaperInput.lean#L20) — PaperInput.lean, line 20
- [`Arena.Questions.stable_eq`](Arena/PaperInput.lean#L25) — PaperInput.lean, line 25
- [`Arena.Questions.deposit_sum`](Arena/PaperInput.lean#L31) — PaperInput.lean, line 31
- [`Arena.Questions.start_eq`](Arena/PaperInput.lean#L40) — PaperInput.lean, line 40
- [`Arena.Questions.covers`](Arena/PaperInput.lean#L46) — PaperInput.lean, line 46
- [`Arena.deposit_coverage`](Arena/Original.lean#L44) — Original.lean, line 44
- [`Arena.Runtime.basis_primrec`](Arena/Runtime.lean#L35) — Runtime.lean, line 35
- [`Arena.Runtime.basis_computable`](Arena/Runtime.lean#L38) — Runtime.lean, line 38
- [`Arena.Runtime.levineBasis_correct`](Arena/Runtime.lean#L42) — Runtime.lean, line 42
- [`Arena.Runtime.pcBasis_correct`](Arena/Runtime.lean#L45) — Runtime.lean, line 45

### Lemma 2.1 · Parallel rounds, words and fairness

- [`Arena.Questions.rounds_eq`](Arena/Rounds.lean#L31) — Rounds.lean, line 31
- [`Arena.Questions.finite_iff`](Arena/Rounds.lean#L53) — Rounds.lean, line 53
- [`Arena.Questions.infinite_iff`](Arena/Rounds.lean#L44) — Rounds.lean, line 44
- [`Arena.realize_count`](Arena/Words.lean#L186) — Words.lean, line 186
- [`Arena.words_iff_count`](Arena/Words.lean#L199) — Words.lean, line 199
- [`Arena.wordExplodes_iff`](Arena/Words.lean#L223) — Words.lean, line 223
- [`Arena.History.fair_iff_cofinal`](Arena/WordsFair.lean#L104) — WordsFair.lean, line 104
- [`Arena.squareHistory_fair`](Arena/WordsFair.lean#L222) — WordsFair.lean, line 222
- [`Arena.fair_histories_agree`](Arena/WordsFair.lean#L238) — WordsFair.lean, line 238
- [`Arena.fair_history_dichotomy`](Arena/WordsFair.lean#L288) — WordsFair.lean, line 288

### Lemma 2.3 · Least action, propagation, a zero

- [`Arena.least_action`](Arena/Dynamics.lean#L18) — Dynamics.lean, line 18
- [`Arena.propagates`](Arena/Dynamics.lean#L105) — Dynamics.lean, line 105
- [`Arena.odometer_of_not_explodes`](Arena/Dynamics.lean#L123) — Dynamics.lean, line 123
- [`Arena.Odometer.has_zero`](Arena/Dynamics.lean#L166) — Dynamics.lean, line 166
- [`Arena.levine_dichotomy`](Arena/Dynamics.lean#L184) — Dynamics.lean, line 184

### Proposition 2.4 · Initially unstable tables

- [`Arena.Torus.clocks`](Arena/Torus.lean#L61) — Torus.lean, line 61
- [`Arena.Torus.explosion_shift`](Arena/Torus.lean#L92) — Torus.lean, line 92
- [`Arena.Torus.odometer_shift`](Arena/Torus.lean#L97) — Torus.lean, line 97
- [`Arena.Torus.horizon_correct`](Arena/Torus.lean#L268) — Torus.lean, line 268
- [`Arena.Torus.reduce_none`](Arena/Torus.lean#L458) — Torus.lean, line 458
- [`Arena.Torus.reduce_some`](Arena/Torus.lean#L472) — Torus.lean, line 472
- [`Arena.Torus.reduced_odometer`](Arena/Torus.lean#L507) — Torus.lean, line 507
- [`Arena.Torus.pc_reduction`](Arena/Torus.lean#L527) — Torus.lean, line 527
- [`Arena.Torus.pc_uniform`](Arena/Torus.lean#L535) — Torus.lean, line 535

### Section 3 · Transport, gradient and capacity

- [`Arena.explosive_iff_drop`](Arena/Capacity.lean#L80) — Capacity.lean, line 80
- [`Arena.capacity_cut`](Arena/Capacity.lean#L117) — Capacity.lean, line 117
- [`Arena.drop_of_explosion`](Arena/Capacity.lean#L59) — Capacity.lean, line 59
- [`Arena.Slope.explosive_iff_cap`](Arena/TiltMax.lean#L193) — TiltMax.lean, line 193
- [`Arena.Slope.Cap.subadd`](Arena/TiltMax.lean#L172) — TiltMax.lean, line 172

### Lemma 3.2 · Local realizability and finite edits

- [`Arena.Slope.Physical.join`](Arena/TiltCore.lean#L121) — TiltCore.lean, line 121
- [`Arena.Slope.Local.join`](Arena/TiltCore.lean#L169) — TiltCore.lean, line 169
- [`Arena.Slope.Local.move`](Arena/TiltCore.lean#L176) — TiltCore.lean, line 176
- [`Arena.Slope.local_maximum`](Arena/TiltMax.lean#L35) — TiltMax.lean, line 35
- [`Arena.Slope.local_closure`](Arena/TiltMax.lean#L59) — TiltMax.lean, line 59
- [`Arena.Slope.Local.modify`](Arena/TiltMax.lean#L88) — TiltMax.lean, line 88
- [`Arena.Slope.Local.splice`](Arena/TiltMax.lean#L118) — TiltMax.lean, line 118

### Lemma 3.4 · Regularization of gradients

- [`Arena.Regular.lipschitz`](Arena/Regularization.lean#L83) — Regularization.lean, line 83
- [`Arena.regular_to_growth`](Arena/Regularization.lean#L145) — Regularization.lean, line 145
- [`Arena.regular_to_drop`](Arena/Regularization.lean#L162) — Regularization.lean, line 162

### Section 4 · Difference constraints and rounding

- [`Arena.Slope.Good.differences`](Arena/TiltTemplate.lean#L29) — TiltTemplate.lean, line 29
- [`Arena.Slope.Fits.floor`](Arena/TiltTemplate.lean#L71) — TiltTemplate.lean, line 71
- [`Arena.Slope.Fits.good_floor`](Arena/TiltTemplate.lean#L86) — TiltTemplate.lean, line 86
- [`Arena.Slope.IntegerCell.diameter`](Arena/TiltSpan.lean#L68) — TiltSpan.lean, line 68
- [`Arena.Slope.tangent_or_integral`](Arena/TiltOrbit.lean#L88) — TiltOrbit.lean, line 88

### Theorem 4.2 · Integral increments and crossing

- [`Arena.Slope.Mono.independent`](Arena/TiltColor.lean#L59) — TiltColor.lean, line 59
- [`Arena.Slope.Member.integer_ge`](Arena/TiltIntegral.lean#L23) — TiltIntegral.lean, line 23
- [`Arena.Slope.Member.integer`](Arena/TiltIntegral.lean#L53) — TiltIntegral.lean, line 53
- [`Arena.Slope.Member.integer_outside`](Arena/TiltIntegral.lean#L58) — TiltIntegral.lean, line 58

### Section 4.3 · Linked increments, transfer and support

- [`Arena.Slope.Linked.accessible`](Arena/TiltLink.lean#L44) — TiltLink.lean, line 44
- [`Arena.Slope.Linked.cross`](Arena/TiltLink.lean#L76) — TiltLink.lean, line 76
- [`Arena.Slope.Linked.under`](Arena/TiltLink.lean#L100) — TiltLink.lean, line 100
- [`Arena.Slope.Inner.transfer`](Arena/TiltInterior.lean#L50) — TiltInterior.lean, line 50
- [`Arena.Slope.flat_link`](Arena/TiltInterior.lean#L96) — TiltInterior.lean, line 96
- [`Arena.Slope.Linked.normal_exists`](Arena/TiltSurround.lean#L123) — TiltSurround.lean, line 123

### Section 5 · Rays, cylinders and growth

- [`Arena.Slope.ray_criterion`](Arena/TiltRay.lean#L108) — TiltRay.lean, line 108
- [`Arena.Slope.double_plane_iff`](Arena/TiltRay.lean#L126) — TiltRay.lean, line 126
- [`Arena.Slope.cylinder_slope_one`](Arena/TiltCylinder.lean#L32) — TiltCylinder.lean, line 32
- [`Arena.Slope.Setting.no_plane`](Arena/TiltLimit.lean#L33) — TiltLimit.lean, line 33
- [`Arena.Slope.Setting.no_ray`](Arena/TiltLimit.lean#L51) — TiltLimit.lean, line 51
- [`Arena.Slope.Setting.no_combo`](Arena/TiltLimit.lean#L66) — TiltLimit.lean, line 66

### Theorem 5.4 · Explicit search radius

- [`Arena.Slope.Linked.line_box`](Arena/TiltSmall.lean#L62) — TiltSmall.lean, line 62
- [`Arena.Slope.HasArea.basis`](Arena/TiltSmall.lean#L101) — TiltSmall.lean, line 101
- [`Arena.Alt.Radius.Data.hull`](Arena/AltRadiusHull.lean#L75) — AltRadiusHull.lean, line 75
- [`Arena.Alt.Radius.Data.gap`](Arena/AltRadiusGap.lean#L80) — AltRadiusGap.lean, line 80
- [`Arena.Slope.Linked.radius_bound`](Arena/TiltRadius.lean#L38) — TiltRadius.lean, line 38
- [`Arena.Slope.linked_list`](Arena/TiltRadius.lean#L43) — TiltRadius.lean, line 43

### Section 6 · Extension along a band and stopped rates

- [`Arena.Slope.Band.propagate`](Arena/TiltJoin.lean#L25) — TiltJoin.lean, line 25
- [`Arena.Slope.Band.engulf_local`](Arena/TiltJoin.lean#L97) — TiltJoin.lean, line 97
- [`Arena.Slope.Frame.rise`](Arena/TiltRise.lean#L97) — TiltRise.lean, line 97
- [`Arena.Slope.Pass.improve`](Arena/TiltStop.lean#L43) — TiltStop.lean, line 43
- [`Arena.Slope.EndRate.top`](Arena/TiltStop.lean#L111) — TiltStop.lean, line 111
- [`Arena.Slope.Frame.top_exists`](Arena/TiltTop.lean#L65) — TiltTop.lean, line 65
- [`Arena.Slope.Frame.sharp`](Arena/TiltTop.lean#L73) — TiltTop.lean, line 73
- [`Arena.Slope.TopRate.listed`](Arena/AltCheckTop.lean#L73) — AltCheckTop.lean, line 73

### Section 7 · Scalar and confined motion

- [`Arena.Alt.Game.scalar`](Arena/AltGame.lean#L222) — AltGame.lean, line 222
- [`Arena.Alt.Game.common_region`](Arena/AltPartition.lean#L148) — AltPartition.lean, line 148
- [`Arena.Alt.Game.confined_uniform`](Arena/AltConfined.lean#L171) — AltConfined.lean, line 171
- [`Arena.Alt.Game.confined`](Arena/AltConfined.lean#L206) — AltConfined.lean, line 206

### Section 8 · Front and strip alternatives

- [`Arena.Slope.front_labels`](Arena/TiltFront.lean#L22) — TiltFront.lean, line 22
- [`Arena.Slope.quota_mate`](Arena/TiltFront.lean#L103) — TiltFront.lean, line 103
- [`Arena.Alt.strip_of_noFront`](Arena/AltFront.lean#L39) — AltFront.lean, line 39
- [`Arena.Alt.stripAll_of_noHalfFort`](Arena/AltFront.lean#L48) — AltFront.lean, line 48
- [`Arena.Point.front_alternative`](Arena/PointFront.lean#L201) — PointFront.lean, line 201
- [`Arena.Point.recurrent_front`](Arena/PointFront.lean#L224) — PointFront.lean, line 224
- [`Arena.Finite.small_front`](Arena/FiniteFront.lean#L157) — FiniteFront.lean, line 157
- [`Arena.Finite.small_half`](Arena/FiniteFront.lean#L169) — FiniteFront.lean, line 169

### Theorem 8.5 · Point test and explicit bound

- [`Arena.Point.pointTest_iff`](Arena/Point.lean#L56) — Point.lean, line 56
- [`Arena.Point.pointTest_explicit`](Arena/Point.lean#L69) — Point.lean, line 69
- [`Arena.Point.pointTest_exact_bound`](Arena/Point.lean#L73) — Point.lean, line 73
- [`Arena.Point.not_point`](Arena/Point.lean#L149) — Point.lean, line 149

### Section 9 · Finite facet and continuation tests

- [`Arena.Alt.Face.faceTest_sound`](Arena/AltCheck.lean#L24) — AltCheck.lean, line 24
- [`Arena.Alt.Face.doubleTest_sound`](Arena/AltCheck.lean#L43) — AltCheck.lean, line 43
- [`Arena.Alt.Face.faceTest_positive`](Arena/AltCheck.lean#L55) — AltCheck.lean, line 55
- [`Arena.Alt.Face.doubleTest_positive`](Arena/AltCheck.lean#L60) — AltCheck.lean, line 60
- [`Arena.Alt.Face.faceTest_zero`](Arena/AltCheck.lean#L63) — AltCheck.lean, line 63
- [`Arena.Alt.Face.doubleTest_zero`](Arena/AltCheck.lean#L82) — AltCheck.lean, line 82
- [`Arena.Alt.Face.testBand_complete`](Arena/AltBandSearch.lean#L52) — AltBandSearch.lean, line 52
- [`Arena.Alt.Face.testBand_sound`](Arena/AltBandSearch.lean#L59) — AltBandSearch.lean, line 59

### Section 10 · Necessary conditions and phase selection

- [`Arena.Point.line_plane_split`](Arena/PointLine.lean#L62) — PointLine.lean, line 62
- [`Arena.Slope.Setting.segment_pass`](Arena/TiltLine.lean#L109) — TiltLine.lean, line 109
- [`Arena.Slope.face_complete`](Arena/TiltSimple.lean#L51) — TiltSimple.lean, line 51
- [`Arena.Slope.axis_complete`](Arena/TiltSimple.lean#L70) — TiltSimple.lean, line 70
- [`Arena.Point.Vertex.pair_of_double`](Arena/PointNecessary.lean#L57) — PointNecessary.lean, line 57
- [`Arena.Point.Vertex.pair_of_simple`](Arena/PointNecessary.lean#L70) — PointNecessary.lean, line 70

### Section 10.4 · Rises, redirection and joint exclusion of offers through the end of Section 10

- [`Arena.Point.local_mask`](Arena/PointLift.lean#L60) — PointLift.lean, line 60
- [`Arena.Point.local_double`](Arena/PointLift.lean#L96) — PointLift.lean, line 96
- [`Arena.Point.band_rise`](Arena/PointLift.lean#L161) — PointLift.lean, line 161
- [`Arena.Point.History.total`](Arena/PointHistory.lean#L190) — PointHistory.lean, line 190
- [`Arena.Point.redirect`](Arena/PointRedirect.lean#L98) — PointRedirect.lean, line 98
- [`Arena.Point.Pool.both`](Arena/PointCommon.lean#L92) — PointCommon.lean, line 92
- [`Arena.Point.select_disk`](Arena/PointSelection.lean#L43) — PointSelection.lean, line 43
- [`Arena.Point.select_band`](Arena/PointSelection.lean#L56) — PointSelection.lean, line 56
- [`Arena.Point.select_segment`](Arena/PointSelection.lean#L66) — PointSelection.lean, line 66
- [`Arena.Point.zero_normalize`](Arena/PointOrigin.lean#L78) — PointOrigin.lean, line 78
- [`Arena.Point.redirect_simple`](Arena/PointRedirect.lean#L124) — PointRedirect.lean, line 124

### Section 11 · Contacts and sector descent

- [`Arena.Point.reverse_offer`](Arena/PointOffers.lean#L167) — PointOffers.lean, line 167
- [`Arena.Point.no_strip_escape`](Arena/PointEscape.lean#L152) — PointEscape.lean, line 152
- [`Arena.Point.contact_arm`](Arena/PointArms.lean#L46) — PointArms.lean, line 46
- [`Arena.Point.corner_exclusion`](Arena/PointArms.lean#L130) — PointArms.lean, line 130
- [`Arena.Point.side_exclusion`](Arena/PointArms.lean#L146) — PointArms.lean, line 146
- [`Arena.Point.CornerPremise.decline`](Arena/PointSector.lean#L153) — PointSector.lean, line 153
- [`Arena.Point.SidePremise.decline`](Arena/PointSector.lean#L161) — PointSector.lean, line 161

### Theorem 12.1 · Descent on edges and obstruction

- [`Arena.Point.Entry.falls`](Arena/PointFalls.lean#L86) — PointFalls.lean, line 86
- [`Arena.Point.Entry.peak_bound`](Arena/PointFalls.lean#L105) — PointFalls.lean, line 105
- [`Arena.Alt.approximate`](Arena/AltApprox.lean#L63) — AltApprox.lean, line 63
- [`Arena.Alt.Face.violationD_of_falls`](Arena/AltResult.lean#L29) — AltResult.lean, line 29
- [`Arena.Alt.Face.violation_of_falls`](Arena/AltResult.lean#L42) — AltResult.lean, line 42

### Section 13 · Completeness and soundness of the finite decision

- [`Arena.Alt.solve_sound`](Arena/AltSolve.lean#L44) — AltSolve.lean, line 44
- [`Arena.Alt.solve_complete`](Arena/TiltComplete.lean#L10) — TiltComplete.lean, line 10
- [`Arena.Alt.solve_iff`](Arena/TiltComplete.lean#L21) — TiltComplete.lean, line 21
- [`Arena.levine_primrec`](Arena/Levine.lean#L13) — Levine.lean, line 13
- [`Arena.levine_machine`](Arena/Levine.lean#L25) — Levine.lean, line 25

### Corollary 13.1 · Support estimates for pins

- [`Arena.Point.Covers.wings`](Arena/PointSharp.lean#L16) — PointSharp.lean, line 16
- [`Arena.Point.pinned_lower`](Arena/PointSharp.lean#L50) — PointSharp.lean, line 50
- [`Arena.Point.SegmentTests.sharp`](Arena/PointSharp.lean#L68) — PointSharp.lean, line 68
- [`Arena.Pinned.hull_lower`](Arena/PinRoof.lean#L42) — PinRoof.lean, line 42
- [`Arena.Pinned.hull_upper`](Arena/PinRoof.lean#L95) — PinRoof.lean, line 95
- [`Arena.Pinned.hull`](Arena/PinRoof.lean#L120) — PinRoof.lean, line 120
- [`Arena.Slope.Linked.under`](Arena/TiltLink.lean#L100) — TiltLink.lean, line 100
- [`Arena.Point.pointTest_iff`](Arena/Point.lean#L56) — Point.lean, line 56

### Section 14 · Point branch and prescribed values

- [`Arena.Finite.pointPC`](Arena/FinitePC.lean#L129) — FinitePC.lean, line 129
- [`Arena.Runtime.point_iff`](Arena/RunPoint.lean#L33) — RunPoint.lean, line 33
- [`Arena.Finite.PinnedEnvelope.major_local`](Arena/FinitePins.lean#L77) — FinitePins.lean, line 77
- [`Arena.Finite.pins_iff`](Arena/FinitePins.lean#L136) — FinitePins.lean, line 136
- [`Arena.Finite.PinnedEnvelope.possible_iff`](Arena/FinitePinsOracle.lean#L65) — FinitePinsOracle.lean, line 65
- [`Arena.Finite.pinTables_iff`](Arena/FinitePinsOracle.lean#L69) — FinitePinsOracle.lean, line 69
- [`Arena.Finite.single_pin`](Arena/FinitePinsOracle.lean#L78) — FinitePinsOracle.lean, line 78
- [`Arena.Finite.gradient_of_pins`](Arena/FinitePinsOracle.lean#L99) — FinitePinsOracle.lean, line 99

### Theorem 15.1 · Clipped positive witnesses

- [`Arena.Alt.repair_recurrent`](Arena/AltAtlasRepair.lean#L18) — AltAtlasRepair.lean, line 18
- [`Arena.Alt.repair_controlled`](Arena/AltAtlasRepair.lean#L47) — AltAtlasRepair.lean, line 47
- [`Arena.Alt.repair_all`](Arena/AltAtlasResult.lean#L70) — AltAtlasResult.lean, line 70
- [`Arena.Alt.atlas_for_list`](Arena/AltAtlasResult.lean#L76) — AltAtlasResult.lean, line 76
- [`Arena.Finite.atlasYes_iff`](Arena/FiniteAtlasDecision.lean#L12) — FiniteAtlasDecision.lean, line 12

### Section 16 · Finite seams and strip tests

- [`Arena.Finite.PinnedEnvelope.shape`](Arena/FiniteShapeClosure.lean#L53) — FiniteShapeClosure.lean, line 53
- [`Arena.Finite.maskRequestTest_iff`](Arena/FiniteMaskTest.lean#L120) — FiniteMaskTest.lean, line 120
- [`Arena.Finite.stripAllTest_iff`](Arena/FiniteEscape.lean#L179) — FiniteEscape.lean, line 179

### Lemma 16.3 · Escape by repetition

- [`Arena.Point.Pump.advance`](Arena/PointPump.lean#L47) — PointPump.lean, line 47
- [`Arena.Point.section_grows`](Arena/PointTube.lean#L32) — PointTube.lean, line 32
- [`Arena.Point.LongTubes.shoots`](Arena/PointTube.lean#L46) — PointTube.lean, line 46
- [`Arena.Point.shoots_of_reach`](Arena/PointTubeEscape.lean#L126) — PointTubeEscape.lean, line 126
- [`Arena.Point.coneShot_either`](Arena/PointConeDone.lean#L83) — PointConeDone.lean, line 83

### Theorem 17.1 · Exclusion of finite changes

- [`Arena.Exterior.Burn.avoid`](Arena/PinBurn.lean#L96) — PinBurn.lean, line 96
- [`Arena.Exterior.Burn.make`](Arena/PinFinite.lean#L42) — PinFinite.lean, line 42
- [`Arena.Exterior.Escape.sound`](Arena/PinEscape.lean#L20) — PinEscape.lean, line 20
- [`Arena.Exterior.Chamber.escape`](Arena/PinEscape.lean#L46) — PinEscape.lean, line 46
- [`Arena.Exterior.Reject.sound`](Arena/PinReject.lean#L26) — PinReject.lean, line 26
- [`Arena.Exterior.Reject.complete`](Arena/PinReject.lean#L57) — PinReject.lean, line 57
- [`Arena.Finite.noChangeTest_sound`](Arena/FiniteMaskNo.lean#L37) — FiniteMaskNo.lean, line 37
- [`Arena.Finite.noChangeTest_complete`](Arena/FiniteMaskNo.lean#L47) — FiniteMaskNo.lean, line 47
- [`Arena.Finite.finalTest_sound`](Arena/FiniteFinal.lean#L73) — FiniteFinal.lean, line 73
- [`Arena.Finite.finalTest_complete`](Arena/FiniteFinal.lean#L83) — FiniteFinal.lean, line 83

### Section 18 · Slabs, trimming and ordered escapes

- [`Arena.Point.SideInfo.plateau`](Arena/PointPlateau.lean#L77) — PointPlateau.lean, line 77
- [`Arena.Point.strip_shape`](Arena/PointStripShape.lean#L65) — PointStripShape.lean, line 65
- [`Arena.Point.no_simple_fort`](Arena/PointStripTrim.lean#L66) — PointStripTrim.lean, line 66
- [`Arena.Point.first_fire`](Arena/PointStripTrim.lean#L100) — PointStripTrim.lean, line 100
- [`Arena.Point.second_fire`](Arena/PointStripTrim.lean#L109) — PointStripTrim.lean, line 109

### Proposition 18.4 · Segment rejection

- [`Arena.Point.StripNo.sound`](Arena/PointStripSound.lean#L137) — PointStripSound.lean, line 137
- [`Arena.Point.StripNo.complete`](Arena/PointStripDone.lean#L82) — PointStripDone.lean, line 82
- [`Arena.Point.strip_iff`](Arena/PointStripDone.lean#L89) — PointStripDone.lean, line 89
- [`Arena.Finite.stripNoTest_sound`](Arena/FiniteStripNoEffective.lean#L92) — FiniteStripNoEffective.lean, line 92
- [`Arena.Finite.stripNoTest_complete`](Arena/FiniteStripNoEffective.lean#L96) — FiniteStripNoEffective.lean, line 96
- [`Arena.Finite.stripNoTest_pr`](Arena/FiniteStripNoEffective.lean#L102) — FiniteStripNoEffective.lean, line 102

### Section 19 · Strict excess, arms and rigidity

- [`Arena.Pinned.cross_clear`](Arena/PinNoFront.lean#L11) — PinNoFront.lean, line 11
- [`Arena.Pinned.upper_arm`](Arena/PinEnds.lean#L22) — PinEnds.lean, line 22
- [`Arena.Pinned.protect_corner`](Arena/PinEnds.lean#L91) — PinEnds.lean, line 91
- [`Arena.Pinned.pull_outer`](Arena/PinPull.lean#L73) — PinPull.lean, line 73
- [`Arena.Pinned.protect_plain`](Arena/PinShield.lean#L44) — PinShield.lean, line 44
- [`Arena.Pinned.protect_wall_high`](Arena/PinShield.lean#L54) — PinShield.lean, line 54
- [`Arena.Pinned.rigid`](Arena/PinRigid.lean#L70) — PinRigid.lean, line 70
- [`Arena.Pinned.plane_shape`](Arena/PinFan.lean#L113) — PinFan.lean, line 113
- [`Arena.Pinned.Fixed.local`](Arena/PinTrue.lean#L21) — PinTrue.lean, line 21

### Lemma 20.1 · Finite windows and certified cylinder gradients

- [`Arena.Alt.Face.windowTest_sound`](Arena/AltTraceWindow.lean#L37) — AltTraceWindow.lean, line 37
- [`Arena.Alt.Face.windowTest_complete`](Arena/AltTraceWindow.lean#L27) — AltTraceWindow.lean, line 27
- [`Arena.Alt.Face.pairLimit_sound`](Arena/PinWindow.lean#L33) — PinWindow.lean, line 33
- [`Arena.Alt.Face.pairLimit_complete`](Arena/PinWindow.lean#L54) — PinWindow.lean, line 54
- [`Arena.Slope.exact_envelope`](Arena/PinRegular.lean#L31) — PinRegular.lean, line 31
- [`Arena.Alt.Face.cylTest_iff`](Arena/PinCylTest.lean#L51) — PinCylTest.lean, line 51

### Section 20.2 · Strict cylinder jumps

- [`Arena.Alt.Face.jumpTest_sound`](Arena/PinJump.lean#L18) — PinJump.lean, line 18
- [`Arena.Alt.Face.jumpTest_complete`](Arena/PinJump.lean#L34) — PinJump.lean, line 34
- [`Arena.Pinned.JumpProof.sound`](Arena/PinJumpProof.lean#L19) — PinJumpProof.lean, line 19
- [`Arena.Pinned.jump_proof`](Arena/PinJumpProof.lean#L47) — PinJumpProof.lean, line 47
- [`Arena.Pinned.axis_length`](Arena/PinJumpProof.lean#L13) — PinJumpProof.lean, line 13

### Proposition 20.3 · Periodic normalization and exact period

- [`Arena.Alt.Trace.flatTest_sound`](Arena/AltTraceFlat.lean#L75) — AltTraceFlat.lean, line 75
- [`Arena.Alt.Trace.flatTest_complete`](Arena/AltTraceFlat.lean#L88) — AltTraceFlat.lean, line 88
- [`Arena.Alt.Trace.primitive`](Arena/AltTracePrimitive.lean#L9) — AltTracePrimitive.lean, line 9
- [`Arena.Alt.Trace.challenge`](Arena/AltTraceChallenge.lean#L21) — AltTraceChallenge.lean, line 21
- [`Arena.Alt.Trace.capped_counterexample`](Arena/AltTraceCounter.lean#L56) — AltTraceCounter.lean, line 56

### Section 21 · Sector checks and patches

- [`Arena.Pinned.prepare_plain`](Arena/PinPrepare.lean#L12) — PinPrepare.lean, line 12
- [`Arena.Pinned.prepare_wall`](Arena/PinPrepare.lean#L50) — PinPrepare.lean, line 50
- [`Arena.Pinned.PlainData.raised`](Arena/PinPlain.lean#L32) — PinPlain.lean, line 32
- [`Arena.Pinned.PlainData.patch`](Arena/PinPlain.lean#L77) — PinPlain.lean, line 77
- [`Arena.Pinned.WallData.raised`](Arena/PointWallEntry.lean#L23) — PointWallEntry.lean, line 23
- [`Arena.Pinned.Raised.patch`](Arena/PinQuota.lean#L47) — PinQuota.lean, line 47

### Proposition 21.3 · Uniform wall choices

- [`Arena.Pinned.WallData.right_equiv`](Arena/PointWallHigh.lean#L68) — PointWallHigh.lean, line 68
- [`Arena.Pinned.strip_period`](Arena/PointWallLoop.lean#L48) — PointWallLoop.lean, line 48
- [`Arena.Pinned.Tail.box_eventual`](Arena/PointWallStable.lean#L79) — PointWallStable.lean, line 79
- [`Arena.Pinned.Tail.added`](Arena/PointWallStable.lean#L127) — PointWallStable.lean, line 127
- [`Arena.Pinned.WallData.consistent`](Arena/PointWallConsistent.lean#L28) — PointWallConsistent.lean, line 28

### Section 21.4 · Gluing at infinity

- [`Arena.Pinned.Fixed.finitePeak`](Arena/PointGuard.lean#L37) — PointGuard.lean, line 37
- [`Arena.Pinned.TailLocal.recover`](Arena/PinTail.lean#L60) — PinTail.lean, line 60
- [`Arena.Pinned.FinitePeak.tail`](Arena/PinTail.lean#L87) — PinTail.lean, line 87
- [`Arena.Pinned.Fits.local`](Arena/PointPanel.lean#L46) — PointPanel.lean, line 46
- [`Arena.Pinned.totalBits_local`](Arena/PointCatalog.lean#L103) — PointCatalog.lean, line 103
- [`Arena.Pinned.TailLocal.no_change`](Arena/PinQuota.lean#L66) — PinQuota.lean, line 66

### Section 22 · Ray choices and matching

- [`Arena.Alt.Trace.FanRays.coverLow`](Arena/AltTracePlans.lean#L51) — AltTracePlans.lean, line 51
- [`Arena.Alt.Trace.lane_constant`](Arena/AltTraceGenerate.lean#L45) — AltTraceGenerate.lean, line 45
- [`Arena.Alt.Trace.enumerate`](Arena/AltTraceGenerate.lean#L81) — AltTraceGenerate.lean, line 81
- [`Arena.Alt.Trace.matchTest_extract`](Arena/AltTraceTest.lean#L64) — AltTraceTest.lean, line 64
- [`Arena.Alt.Trace.Ready.use_window`](Arena/AltTraceAccept.lean#L20) — AltTraceAccept.lean, line 20
- [`Arena.Alt.Trace.Coded.glue`](Arena/AltTraceComplete.lean#L12) — AltTraceComplete.lean, line 12
- [`Arena.Alt.Trace.Coded.masks`](Arena/AltTraceComplete.lean#L62) — AltTraceComplete.lean, line 62
- [`Arena.Alt.Trace.Challenge.enumerate`](Arena/AltTraceChallenge.lean#L56) — AltTraceChallenge.lean, line 56

### Theorem 23.1 · Full polygon verification

- [`Arena.Pinned.select_active`](Arena/PointActive.lean#L29) — PointActive.lean, line 29
- [`Arena.Pinned.Active.change`](Arena/PinActive.lean#L55) — PinActive.lean, line 55
- [`Arena.Pinned.true_inner`](Arena/PinInner.lean#L37) — PinInner.lean, line 37
- [`Arena.Finite.PolygonNo.sound`](Arena/PinSound.lean#L10) — PinSound.lean, line 10
- [`Arena.Finite.PolygonNo.complete`](Arena/PinComplete.lean#L29) — PinComplete.lean, line 29
- [`Arena.Finite.polygonNoTest_iff`](Arena/FinitePolygonTest.lean#L80) — FinitePolygonTest.lean, line 80
- [`Arena.Finite.polygonNoTest_pr`](Arena/FinitePolygonEffective.lean#L46) — FinitePolygonEffective.lean, line 46

### Section 24 · Executable composition and termination

- [`Arena.Runtime.polygon_eq`](Arena/RunPolygon.lean#L37) — RunPolygon.lean, line 37
- [`Arena.Runtime.polygon_primrec`](Arena/RunPolygon.lean#L43) — RunPolygon.lean, line 43
- [`Arena.Runtime.halts`](Arena/RunSearch.lean#L27) — RunSearch.lean, line 27
- [`Arena.Runtime.race_iff`](Arena/RunSearch.lean#L40) — RunSearch.lean, line 40
- [`Arena.Runtime.Verifier.pinned_iff`](Arena/RunPins.lean#L51) — RunPins.lean, line 51
- [`Arena.Runtime.Verifier.hasFailure`](Arena/RunPins.lean#L60) — RunPins.lean, line 60
- [`Arena.Runtime.Verifier.gradient`](Arena/RunPins.lean#L68) — RunPins.lean, line 68
- [`Arena.Runtime.Verifier.residual_iff`](Arena/RunPins.lean#L81) — RunPins.lean, line 81
- [`Arena.Runtime.Verifier.raw_correct`](Arena/RunDecision.lean#L51) — RunDecision.lean, line 51
- [`Arena.Runtime.Verifier.effective`](Arena/RunDecision.lean#L61) — RunDecision.lean, line 61

### Section 25 · Word lengths, stabilizers of finite support and common time

- [`Arena.Work.longest`](Arena/WorkWords.lean#L32) — WorkWords.lean, line 32
- [`Arena.Work.finite_iff_certificate`](Arena/WorkWords.lean#L88) — WorkWords.lean, line 88
- [`Arena.Work.finite_iff_word`](Arena/WorkWords.lean#L95) — WorkWords.lean, line 95
- [`Arena.Work.finite_iff_small`](Arena/WorkWords.lean#L99) — WorkWords.lean, line 99
- [`Arena.Work.finite_pc`](Arena/WorkGround.lean#L16) — WorkGround.lean, line 16
- [`Arena.Work.stable_of_finite`](Arena/WorkGround.lean#L20) — WorkGround.lean, line 20
- [`Arena.Work.finite_round`](Arena/WorkGround.lean#L40) — WorkGround.lean, line 40
- [`Arena.Work.finite_iff_time`](Arena/WorkGround.lean#L68) — WorkGround.lean, line 68

### Lemma 25.2 · A finite pattern certifies infinite binary closure

- [`Arena.Work.thin`](Arena/WorkEscape.lean#L19) — WorkEscape.lean, line 19
- [`Arena.Work.axis`](Arena/WorkEscape.lean#L51) — WorkEscape.lean, line 51
- [`Arena.Work.cut`](Arena/WorkEscape.lean#L73) — WorkEscape.lean, line 73
- [`Arena.Work.escape`](Arena/WorkEscape.lean#L105) — WorkEscape.lean, line 105

### Corollary 25.1 · Highest infinite level and the tests for total work

- [`Arena.Work.first_level`](Arena/WorkLevels.lean#L17) — WorkLevels.lean, line 17
- [`Arena.Work.level`](Arena/WorkLevels.lean#L37) — WorkLevels.lean, line 37
- [`Arena.Work.highest`](Arena/WorkLevels.lean#L88) — WorkLevels.lean, line 88
- [`Arena.Work.infinite_iff_pump`](Arena/WorkLevels.lean#L109) — WorkLevels.lean, line 109
- [`Arena.Work.success_iff`](Arena/WorkTests.lean#L22) — WorkTests.lean, line 22
- [`Arena.Work.endless_iff`](Arena/WorkTests.lean#L52) — WorkTests.lean, line 52
- [`Arena.Work.success_pr`](Arena/WorkTests.lean#L83) — WorkTests.lean, line 83
- [`Arena.Work.endless_pr`](Arena/WorkTests.lean#L89) — WorkTests.lean, line 89

### Corollary 25.1 · Uniform program for total work

- [`Arena.Work.eligible_iff`](Arena/WorkDecision.lean#L18) — WorkDecision.lean, line 18
- [`Arena.Work.eligible_of_finite`](Arena/WorkDecision.lean#L22) — WorkDecision.lean, line 22
- [`Arena.Work.reject`](Arena/WorkDecision.lean#L26) — WorkDecision.lean, line 26
- [`Arena.Work.ray_sound`](Arena/WorkDecision.lean#L36) — WorkDecision.lean, line 36
- [`Arena.Work.total_iff`](Arena/WorkDecision.lean#L49) — WorkDecision.lean, line 49
- [`Arena.Work.total_comp`](Arena/WorkDecision.lean#L62) — WorkDecision.lean, line 62
- [`Arena.Questions.decideWork_comp`](Arena/WorkDecision.lean#L81) — WorkDecision.lean, line 81
- [`Arena.Questions.work_correct`](Arena/WorkDecision.lean#L84) — WorkDecision.lean, line 84
- [`Arena.Questions.work_machine`](Arena/WorkDecision.lean#L96) — WorkDecision.lean, line 96

### Corollary 25.3 · Open directions and robustness

- [`Arena.Work.polar_of_pump`](Arena/WorkRobust.lean#L21) — WorkRobust.lean, line 21
- [`Arena.Work.infinite_seed`](Arena/WorkRobust.lean#L41) — WorkRobust.lean, line 41
- [`Arena.Work.direction_iff`](Arena/WorkRobust.lean#L72) — WorkRobust.lean, line 72
- [`Arena.Work.robust_only`](Arena/WorkRobust.lean#L80) — WorkRobust.lean, line 80
- [`Arena.Work.all_lists`](Arena/WorkRobust.lean#L95) — WorkRobust.lean, line 95
- [`Arena.Work.robust_iff`](Arena/WorkRobust.lean#L105) — WorkRobust.lean, line 105
- [`Arena.Work.robust_lists`](Arena/WorkRobust.lean#L109) — WorkRobust.lean, line 109

### Corollary 25.3 · Primitive recursive test for all finite additions

- [`Arena.Work.direction_pr`](Arena/WorkRobustDecision.lean#L15) — WorkRobustDecision.lean, line 15
- [`Arena.Work.direction_iff_open`](Arena/WorkRobustDecision.lean#L19) — WorkRobustDecision.lean, line 19
- [`Arena.Work.robust_pr`](Arena/WorkRobustDecision.lean#L31) — WorkRobustDecision.lean, line 31
- [`Arena.Questions.decideRobust_pr`](Arena/WorkRobustDecision.lean#L46) — WorkRobustDecision.lean, line 46
- [`Arena.Questions.robust_correct`](Arena/WorkRobustDecision.lean#L48) — WorkRobustDecision.lean, line 48
- [`Arena.Questions.robust_machine`](Arena/Consequences.lean#L62) — Consequences.lean, line 62

### Section 26 · Parity and unstable rows

- [`Arena.Contrasts.separate`](Arena/Contrasts.lean#L11) — Contrasts.lean, line 11
- [`Arena.Contrasts.together`](Arena/Contrasts.lean#L30) — Contrasts.lean, line 30
- [`Arena.Contrasts.board_threshold`](Arena/Contrasts.lean#L100) — Contrasts.lean, line 100
- [`Arena.Contrasts.reversed_threshold`](Arena/Contrasts.lean#L127) — Contrasts.lean, line 127
- [`Arena.Contrasts.first_round`](Arena/Contrasts.lean#L59) — Contrasts.lean, line 59
- [`Arena.Contrasts.alternating_criterion`](Arena/Contrasts.lean#L70) — Contrasts.lean, line 70

### Section 26 · Six-site table and sublattice

- [`Arena.Six.exact_one`](Arena/SixOne.lean#L55) — SixOne.lean, line 55
- [`Arena.Six.double`](Arena/SixFront.lean#L112) — SixFront.lean, line 112
- [`Arena.Six.first_mass`](Arena/SixResult.lean#L58) — SixResult.lean, line 58
- [`Arena.Six.original_answers`](Arena/PaperExamples.lean#L51) — PaperExamples.lean, line 51
- [`Arena.LowerCertificate.Figure.checked`](Arena/FigureCheck.lean#L13) — FigureCheck.lean, line 13
- [`Arena.LowerCertificate.Figure.segment`](Arena/FigureCheck.lean#L15) — FigureCheck.lean, line 15
- [`Arena.LevineFigure.explosion`](Arena/Figure.lean#L62) — Figure.lean, line 62
- [`Arena.LevineFigure.figure_levine`](Arena/PaperExamples.lean#L23) — PaperExamples.lean, line 23
- [`Arena.LevineFigure.figure_pc`](Arena/PaperExamples.lean#L27) — PaperExamples.lean, line 27
- [`Arena.LevineFigure.figure_threshold`](Arena/PaperExamples.lean#L35) — PaperExamples.lean, line 35
