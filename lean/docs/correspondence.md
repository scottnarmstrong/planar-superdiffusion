# Correspondence with the paper

[Lean formalization](../README.md)

Every numbered result of the paper, with the statements in Lean which prove it or take its place, and their proofs. Where Lean proves another form of a result, the title says so and refers to the page on the [differences](differences.md).

- **Statement:** a definition `X.Stmt : Prop` in `PlanarASD/Statements`. A result of the paper can have several statements in Lean.
- **Proof:** the library contains a theorem `X.proof : X.Stmt` without further hypotheses. The link leads to the argument. If that is a theorem `X.proof_of` with other statements as hypotheses, a file in `Proofs/Closing` inserts their proofs.
- **Names:** `u.…`, `b.…` and similar names belong to steps inside a proof of the paper, `x.…` to definitions. They have no number in the paper and are used in the comments of the code.
- The [differences](differences.md) between Lean and the paper are on a separate page. The largest ones are at Lemma 5.5 and in Section 12.1.

## Main results

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Theorem A** · The power law, and the continuity of the exponent | [`TheoremA`](../PlanarASD/Statements/Main.lean#L19) | [`Main/TheoremA`](../PlanarASD/Proofs/Main/TheoremA.lean#L61) |
| **Theorem A** · D, F and the first zero of F | [`TheoremA`](../PlanarASD/Statements/Main.lean#L19) | [`Main/TheoremA`](../PlanarASD/Proofs/Main/TheoremA.lean#L61) |
| **Corollary 1.1** · Contours are bounded | [`ContourDimension`](../PlanarASD/Statements/Main.lean#L30) | [`Main/ContourDimension`](../PlanarASD/Proofs/Main/ContourDimension.lean#L317) |
| **Corollary 1.1** · The upper bound for all contours | [`ContourDimension`](../PlanarASD/Statements/Main.lean#L30) | [`Main/ContourDimension`](../PlanarASD/Proofs/Main/ContourDimension.lean#L317) |
| **Corollary 1.1** · A contour of dimension D | [`ContourDimension`](../PlanarASD/Statements/Main.lean#L30) | [`Main/ContourDimension`](../PlanarASD/Proofs/Main/ContourDimension.lean#L317) |
| **Theorem B** · The lower bound without loss | [`TheoremB`](../PlanarASD/Statements/Main.lean#L38) | [`Main/TheoremB`](../PlanarASD/Proofs/Main/TheoremB.lean#L63) |
| **Theorem B** · The exponent | [`TheoremB`](../PlanarASD/Statements/Main.lean#L38) | [`Main/TheoremB`](../PlanarASD/Proofs/Main/TheoremB.lean#L63) |
| **Theorem B** · Bounded if and only if F < 0 | [`TheoremB`](../PlanarASD/Statements/Main.lean#L38) | [`Main/TheoremB`](../PlanarASD/Proofs/Main/TheoremB.lean#L63) |
| **Theorem C** · Almost every path | [`TheoremC`](../PlanarASD/Statements/Main.lean#L55) | [`Main/TheoremC`](../PlanarASD/Proofs/Main/TheoremC.lean#L109) |
| **Theorem C** · The four quantities | [`TheoremC`](../PlanarASD/Statements/Main.lean#L55) | [`Main/TheoremC`](../PlanarASD/Proofs/Main/TheoremC.lean#L109) |
| **Theorem D** · The bounds for almost every stream function | [`TheoremD`](../PlanarASD/Statements/Main.lean#L62) | [`Main/TheoremD`](../PlanarASD/Proofs/Main/TheoremD.lean#L14) |
| **Theorem D** · The averaged second moment | [`TheoremD`](../PlanarASD/Statements/Main.lean#L62) | [`Main/TheoremD`](../PlanarASD/Proofs/Main/TheoremD.lean#L14) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.law` · The law of ψ: stationary increments, rotations, sign, scaling by 3 | §1.1 | [`StreamInvariance`](../PlanarASD/Statements/Background/Gauss/Field.lean#L93) | [`Gauss/Invariance/Main`](../PlanarASD/Proofs/Gauss/Invariance/Main.lean#L20) |

## Section 3: the propositions

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 3.1** · Moments: the unit square | [`KthLargestMoment`](../PlanarASD/Statements/Inverse/Moments.lean#L31)<br>[`ManyLargeTerms`](../PlanarASD/Statements/Inverse/Moments.lean#L43)<br>[`MomentRecursion`](../PlanarASD/Statements/Inverse/Moments.lean#L53)<br>[`Moments`](../PlanarASD/Statements/Section3/Moments.lean#L21)<br>[`SumOfLargest`](../PlanarASD/Statements/Inverse/Moments.lean#L24) | [`Inverse/AssemblyMoments`](../PlanarASD/Proofs/Inverse/AssemblyMoments.lean#L56)<br>[`Inverse/AssemblyRecursion`](../PlanarASD/Proofs/Inverse/AssemblyRecursion.lean#L41)<br>[`Inverse/AssemblyRecursion`](../PlanarASD/Proofs/Inverse/AssemblyRecursion.lean#L194)<br>[`Inverse/AssemblyRecursion`](../PlanarASD/Proofs/Inverse/AssemblyRecursion.lean#L356)<br>[`Inverse/AssemblyMoments`](../PlanarASD/Proofs/Inverse/AssemblyMoments.lean#L22) |
| **Proposition 3.1** · Moments: triadic squares of side at most one | [`Moments`](../PlanarASD/Statements/Section3/Moments.lean#L21) | [`Inverse/AssemblyRecursion`](../PlanarASD/Proofs/Inverse/AssemblyRecursion.lean#L356) |
| **Proposition 3.2(i)** · Counts: one square | [`CountOne`](../PlanarASD/Statements/Section3/Counts.lean#L23) | [`Counting/AssemblyCounts`](../PlanarASD/Proofs/Counting/AssemblyCounts.lean#L38) |
| **Proposition 3.2(ii)** · Counts: moments | [`CountMoments`](../PlanarASD/Statements/Section3/Counts.lean#L31) | [`Counting/AssemblyCounts`](../PlanarASD/Proofs/Counting/AssemblyCounts.lean#L49) |
| **Proposition 3.2(iii)** · Counts: all heights | [`CountUniform`](../PlanarASD/Statements/Section3/Counts.lean#L42) | [`Counting/AssemblyCounts`](../PlanarASD/Proofs/Counting/AssemblyCounts.lean#L351) |
| **Proposition 3.2(iv)** · Counts: the lower bound at an independent height | [`CountLower`](../PlanarASD/Statements/Section3/Counts.lean#L54) | [`Counting/AssemblyLower`](../PlanarASD/Proofs/Counting/AssemblyLower.lean#L357) |
| **Proposition 3.3** · The barrier: values, support and flux | [`Barrier`](../PlanarASD/Statements/Section3/Barrier.lean#L66)<br>[`BarrierValues`](../PlanarASD/Statements/Section3/Barrier.lean#L47) | [`Section3/Barrier`](../PlanarASD/Proofs/Section3/Barrier.lean#L44)<br>[`Barrier/Trial/Values`](../PlanarASD/Proofs/Barrier/Trial/Values.lean#L110) |
| **Proposition 3.3(i)** · The barrier: the expected cost | [`BarrierCost`](../PlanarASD/Statements/Section3/Barrier.lean#L58) | [`Barrier/AssemblyCost`](../PlanarASD/Proofs/Barrier/AssemblyCost.lean#L265) |
| **Proposition 3.3(i)** · The barrier: the place of the cost | [`BarrierPlace`](../PlanarASD/Statements/Section3/Barrier.lean#L53) | [`Barrier/Trial/Values`](../PlanarASD/Proofs/Barrier/Trial/Values.lean#L215) |
| **Proposition 3.3(ii)** · The barrier: the event 𝓡′ and the local bounds | [`BarrierLocal`](../PlanarASD/Statements/Section3/Barrier.lean#L62)<br>[`TrialLocal`](../PlanarASD/Statements/Barrier/Trial.lean#L58)<br>[`TrialStream`](../PlanarASD/Statements/Barrier/Trial.lean#L77) | [`Barrier/AssemblyLocal`](../PlanarASD/Proofs/Barrier/AssemblyLocal.lean#L297)<br>[`Barrier/Trial/Local`](../PlanarASD/Proofs/Barrier/Trial/Local.lean#L417)<br>[`Barrier/Trial/Stream`](../PlanarASD/Proofs/Barrier/Trial/Stream.lean#L206) |
| **Proposition 3.4** · If c is unbounded, there is a function carried by the contours | [`InnerSlope`](../PlanarASD/Statements/Contours/Selection.lean#L40)<br>[`Scalar`](../PlanarASD/Statements/Section3/Contours.lean#L28) | [`Contours/Selection/InnerSlope`](../PlanarASD/Proofs/Contours/Selection/InnerSlope.lean#L81)<br>[`Contours/AssemblyScalar`](../PlanarASD/Proofs/Contours/AssemblyScalar.lean#L218) |
| **Proposition 3.5** · There is no such function | [`Insertion`](../PlanarASD/Statements/Section3/Contours.lean#L38) | [`Insertion/AssemblyInsertion`](../PlanarASD/Proofs/Insertion/AssemblyInsertion.lean#L291) |
| **Proposition 3.6** · If c is bounded, then F < 0 | [`Equality`](../PlanarASD/Statements/Section3/Contours.lean#L43) | [`Borderline/AssemblyEquality`](../PlanarASD/Proofs/Borderline/AssemblyEquality.lean#L281) |
| **Proposition 3.7(i)** · Bounds without loss if c is bounded | [`MotionSharp`](../PlanarASD/Statements/Section3/Motion.lean#L41) | [`Density/AssemblySharp`](../PlanarASD/Proofs/Density/AssemblySharp.lean#L186) |
| **Proposition 3.7(ii)** · The particle does not move too fast | [`MomentsPolynomial`](../PlanarASD/Statements/Exits/Ring.lean#L97)<br>[`MotionExit`](../PlanarASD/Statements/Section3/Motion.lean#L47) | [`Exits/AssemblyMotionExit`](../PlanarASD/Proofs/Exits/AssemblyMotionExit.lean#L80)<br>[`Exits/AssemblyMotionExit`](../PlanarASD/Proofs/Exits/AssemblyMotionExit.lean#L154) |
| **Proposition 3.7(iii)** · The particle does not concentrate | [`MotionSpread`](../PlanarASD/Statements/Section3/Motion.lean#L58) | [`Exits/AssemblySpread`](../PlanarASD/Proofs/Exits/AssemblySpread.lean#L400) |
| **Proposition 3.7(iv)** · The particle does not come back | [`MotionOccupation`](../PlanarASD/Statements/Section3/Motion.lean#L68) | [`Exits/AssemblyOccupation`](../PlanarASD/Proofs/Exits/AssemblyOccupation.lean#L219) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.ringpos` · The ring event has positive probability | §3.1 | [`RingPositive`](../PlanarASD/Statements/Section3/Barrier.lean#L21) | [`Barrier/Trial/Ring`](../PlanarASD/Proofs/Barrier/Trial/Ring.lean#L48) |
| `u.carried` · d_ψ is a pseudometric; carried functions are continuous and constant on components of level sets | §3.1 | [`CarriedConstant`](../PlanarASD/Statements/Section3/Contours.lean#L18) | [`Contours/Selection/Carried`](../PlanarASD/Proofs/Contours/Selection/Carried.lean#L23) |

## Section 4: the Gaussian field

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Lemma 4.1** · Single shells: independence, stationarity, scaling, locality | [`IndependentParts`](../PlanarASD/Statements/Field/Shells.lean#L47)<br>[`ShellLocality`](../PlanarASD/Statements/Field/Shells.lean#L57)<br>[`ShellRestriction`](../PlanarASD/Statements/Field/Shells.lean#L66)<br>[`ShellsLaw`](../PlanarASD/Statements/Field/Shells.lean#L33) | [`Field/AssemblyFields`](../PlanarASD/Proofs/Field/AssemblyFields.lean#L75)<br>[`Field/AssemblyBasic`](../PlanarASD/Proofs/Field/AssemblyBasic.lean#L123)<br>[`Field/AssemblyStream`](../PlanarASD/Proofs/Field/AssemblyStream.lean#L33)<br>[`Field/AssemblyStream`](../PlanarASD/Proofs/Field/AssemblyStream.lean#L120) |
| **Lemma 4.1** · Single shells: the long shells are smooth | [`LongShells`](../PlanarASD/Statements/Background/Gauss/Field.lean#L150)<br>[`ShellSmooth`](../PlanarASD/Statements/Field/Shells.lean#L82) | [`Gauss/Kernels/LongShells`](../PlanarASD/Proofs/Gauss/Kernels/LongShells.lean#L199)<br>[`Field/Shells/ShellSmooth`](../PlanarASD/Proofs/Field/Shells/ShellSmooth.lean#L189) |
| **Lemma 4.2** · Tails of the Hölder norm of ψ and ψ̃ | [`FieldHolderTail`](../PlanarASD/Statements/Background/Gauss/Field.lean#L124) | [`Gauss/Kernels/HolderTail`](../PlanarASD/Proofs/Gauss/Kernels/HolderTail.lean#L21) |
| **Lemma 4.2** · Growth of ψ | [`StreamGrowth`](../PlanarASD/Statements/Background/Gauss/Field.lean#L139) | [`Gauss/Kernels/Growth`](../PlanarASD/Proofs/Gauss/Kernels/Growth.lean#L64) |
| **Lemma 4.3(i)** · Regularity: Hölder seminorms and oscillations | [`StreamHolder`](../PlanarASD/Statements/Field/Stream.lean#L22)<br>[`StreamOscMoments`](../PlanarASD/Statements/Field/Stream.lean#L34) | [`Field/AssemblyStream`](../PlanarASD/Proofs/Field/AssemblyStream.lean#L204)<br>[`Field/AssemblyStream`](../PlanarASD/Proofs/Field/AssemblyStream.lean#L296) |
| **Lemma 4.3(ii)** · Support: every smooth function is followed | [`StreamSupport`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L98) | [`Gauss/Support/Main`](../PlanarASD/Proofs/Gauss/Support/Main.lean#L160) |
| **Lemma 4.4(i)** · Shifts: adding a smooth function to ψ or to ψ̃ | [`SmoothShift`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L34) | [`Gauss/Shift/Smooth`](../PlanarASD/Proofs/Gauss/Shift/Smooth.lean#L236) |
| **Lemma 4.4(ii)** · Shifts: the norm of a sum of bumps | [`BumpSumNorm`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L46) | [`Gauss/Shift/BumpSum`](../PlanarASD/Proofs/Gauss/Shift/BumpSum.lean#L210) |
| **Lemma 4.4(iii)** · Shifts: independent Gaussian coordinates | [`IndependentCoordinates`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L84)<br>[`IndependentCoordinatesTilde`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L70) | [`Gauss/Decay/Coordinates`](../PlanarASD/Proofs/Gauss/Decay/Coordinates.lean#L107)<br>[`Gauss/Decay/Coordinates`](../PlanarASD/Proofs/Gauss/Decay/Coordinates.lean#L50) |
| **Lemma 4.4(iv)** · Shifts: localized in one shell | [`LocalShift`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L57) | [`Gauss/Shift/Local`](../PlanarASD/Proofs/Gauss/Shift/Local.lean#L24) |
| **Lemma 4.5** · Probabilities after a shift | [`FieldRelativeShift`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L21)<br>[`RelativeShift`](../PlanarASD/Statements/Background/Gauss/Noise.lean#L46)<br>[`StreamShift`](../PlanarASD/Statements/Field/Stream.lean#L46) | [`Field/AssemblyFields`](../PlanarASD/Proofs/Field/AssemblyFields.lean#L99)<br>[`Gauss/Isonormal/Targets`](../PlanarASD/Proofs/Gauss/Isonormal/Targets.lean#L31)<br>[`Field/AssemblyFields`](../PlanarASD/Proofs/Field/AssemblyFields.lean#L180) |
| **Lemma 4.6(i)** · Decay of correlations: a disk and an exterior region | [`DecayOfCorrelations`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L107) | [`Gauss/Decay/Decay`](../PlanarASD/Proofs/Gauss/Decay/Decay.lean#L159) |
| **Lemma 4.6(ii)** · Decay of correlations: two disks | [`DecayOfCorrelations`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L107) | [`Gauss/Decay/Decay`](../PlanarASD/Proofs/Gauss/Decay/Decay.lean#L159) |
| **Lemma 4.7** · Product inequality | [`ProductInequality`](../PlanarASD/Statements/Background/Gauss/Noise.lean#L57) | [`Gauss/Product/Inequality`](../PlanarASD/Proofs/Gauss/Product/Inequality.lean#L276) |
| **Lemma 4.7(i)** · Product inequality: concentric annuli | [`ProductAnnuli`](../PlanarASD/Statements/Field/Products.lean#L22) | [`Field/AssemblyProducts`](../PlanarASD/Proofs/Field/AssemblyProducts.lean#L94) |
| **Lemma 4.7(ii)** · Product inequality: squares | [`ProductSquares`](../PlanarASD/Statements/Field/Products.lean#L35) | [`Field/AssemblySquares`](../PlanarASD/Proofs/Field/AssemblySquares.lean#L152) |
| **Lemma 4.8** · Concentration | [`Concentration`](../PlanarASD/Statements/Background/Gauss/Noise.lean#L69)<br>[`FieldConcentration`](../PlanarASD/Statements/Field/Products.lean#L56) | [`Gauss/Product/Concentration`](../PlanarASD/Proofs/Gauss/Product/Concentration.lean#L342)<br>[`Field/AssemblyFields`](../PlanarASD/Proofs/Field/AssemblyFields.lean#L198) |
| **Lemma 4.8** · Change of an increment by a shift of one shell | [`ShellShift`](../PlanarASD/Statements/Field/Shells.lean#L98) | [`Field/Shells/ShellShift`](../PlanarASD/Proofs/Field/Shells/ShellShift.lean#L79) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.CM` · Cameron–Martin formula (4.3) | §4.1 | [`CameronMartin`](../PlanarASD/Statements/Background/Gauss/Noise.lean#L37) | [`Gauss/Isonormal/Targets`](../PlanarASD/Proofs/Gauss/Isonormal/Targets.lean#L26) |
| `u.chaining` · Hölder tail of a Gaussian field on a square (4.5) | Proof of Lemma 4.2 | [`GaussianChaining`](../PlanarASD/Statements/Background/Gauss/Field.lean#L107) | [`Gauss/Chaining/GaussianChaining`](../PlanarASD/Proofs/Gauss/Chaining/GaussianChaining.lean#L119) |
| `u.shellinc` · Increments of one shell (4.6) | Proof of Lemma 4.2 | [`KernelIncrement`](../PlanarASD/Statements/Background/Gauss/Field.lean#L20) | [`Gauss/Kernels/Increment`](../PlanarASD/Proofs/Gauss/Kernels/Increment.lean#L151) |
| `u.converge` · The series converge locally uniformly; ψ and ψ̃ are continuous (in Lean convergence in mean square, and a continuous version) | Proof of Lemma 4.2 | [`PartFieldExists`](../PlanarASD/Statements/Background/Gauss/Field.lean#L46)<br>[`ShellSum`](../PlanarASD/Statements/Background/Gauss/Field.lean#L58) | [`Gauss/Kernels/PartField`](../PlanarASD/Proofs/Gauss/Kernels/PartField.lean#L103)<br>[`Gauss/Kernels/ShellSum`](../PlanarASD/Proofs/Gauss/Kernels/ShellSum.lean#L20) |
| `u.increment` · Increments of ψ (4.7) | Proof of Lemma 4.2 | [`KernelIncrement`](../PlanarASD/Statements/Background/Gauss/Field.lean#L20) | [`Gauss/Kernels/Increment`](../PlanarASD/Proofs/Gauss/Kernels/Increment.lean#L151) |
| `u.shiftshell` · Change of a shell by a shift (4.8) | Proof of Lemma 4.4 | [`ShellShift`](../PlanarASD/Statements/Field/Shells.lean#L98) | [`Field/Shells/ShellShift`](../PlanarASD/Proofs/Field/Shells/ShellShift.lean#L79) |
| `u.longHS` · Long shells contribute little to a small disk (4.11) | Proof of Lemma 4.6 | [`DecayOfCorrelations`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L107) | [`Gauss/Decay/Decay`](../PlanarASD/Proofs/Gauss/Decay/Decay.lean#L159) |
| `u.centre` · The value at the center costs R^(-γ) (4.12) | Proof of Lemma 4.6 | [`DecayOfCorrelations`](../PlanarASD/Statements/Background/Gauss/Shift.lean#L107) | [`Gauss/Decay/Decay`](../PlanarASD/Proofs/Gauss/Decay/Decay.lean#L159) |

## Section 5: the coarse-grained inverse

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Lemma 5.1** · Replacement | [`Replacement`](../PlanarASD/Statements/Inverse/Variational.lean#L22) | [`Inverse/AssemblyVariational`](../PlanarASD/Proofs/Inverse/AssemblyVariational.lean#L46) |
| **Lemma 5.2** · A formula without the equation | [`Unconstrained`](../PlanarASD/Statements/Inverse/Variational.lean#L32) | [`Inverse/AssemblyVariational`](../PlanarASD/Proofs/Inverse/AssemblyVariational.lean#L151) |
| **Lemma 5.2** · Symmetry, monotonicity in ν, subadditivity | [`SignSymmetry`](../PlanarASD/Statements/Inverse/Variational.lean#L43)<br>[`Subadditive`](../PlanarASD/Statements/Inverse/Variational.lean#L59)<br>[`ViscosityMonotone`](../PlanarASD/Statements/Inverse/Variational.lean#L50) | [`Inverse/AssemblyVariational`](../PlanarASD/Proofs/Inverse/AssemblyVariational.lean#L206)<br>[`Inverse/AssemblyFixed`](../PlanarASD/Proofs/Inverse/AssemblyFixed.lean#L257)<br>[`Inverse/AssemblyVariational`](../PlanarASD/Proofs/Inverse/AssemblyVariational.lean#L232) |
| **Lemma 5.3** · Elementary properties for a fixed stream | [`CoarseNormBounds`](../PlanarASD/Statements/Inverse/Elementary.lean#L32)<br>[`ConstantInvariance`](../PlanarASD/Statements/Inverse/Elementary.lean#L20)<br>[`MeanResponse`](../PlanarASD/Statements/Inverse/Elementary.lean#L42)<br>[`ViscosityMonotone`](../PlanarASD/Statements/Inverse/Variational.lean#L50) | [`Inverse/AssemblyFixed`](../PlanarASD/Proofs/Inverse/AssemblyFixed.lean#L185)<br>[`Inverse/AssemblyFixed`](../PlanarASD/Proofs/Inverse/AssemblyFixed.lean#L174)<br>[`Inverse/AssemblyFixed`](../PlanarASD/Proofs/Inverse/AssemblyFixed.lean#L222)<br>[`Inverse/AssemblyVariational`](../PlanarASD/Proofs/Inverse/AssemblyVariational.lean#L232) |
| **Lemma 5.3** · Law and mean of the coarse-grained inverse | [`InverseLaw`](../PlanarASD/Statements/Inverse/Elementary.lean#L76)<br>[`InverseMean`](../PlanarASD/Statements/Inverse/Elementary.lean#L84)<br>[`InverseRotation`](../PlanarASD/Statements/Inverse/Elementary.lean#L68)<br>[`InverseScaling`](../PlanarASD/Statements/Inverse/Elementary.lean#L59) | [`Inverse/AssemblyLaw`](../PlanarASD/Proofs/Inverse/AssemblyLaw.lean#L89)<br>[`Inverse/AssemblyLaw`](../PlanarASD/Proofs/Inverse/AssemblyLaw.lean#L114)<br>[`Inverse/AssemblyScaling`](../PlanarASD/Proofs/Inverse/AssemblyScaling.lean#L350)<br>[`Inverse/AssemblyScaling`](../PlanarASD/Proofs/Inverse/AssemblyScaling.lean#L329) |
| **Lemma 5.4** · One constant for all squares | [`OneConstant`](../PlanarASD/Statements/Inverse/Moments.lean#L66) | [`Inverse/AssemblyRecursion`](../PlanarASD/Proofs/Inverse/AssemblyRecursion.lean#L445) |
| **Lemma 5.5(i)** · Multiscale Poincaré inequality in H^s (Lean proves another form, [V2](differences.md)) | [`CellsToLines`](../PlanarASD/Statements/Background/PDE/Means.lean#L45)<br>[`LinesToSquare`](../PlanarASD/Statements/Background/PDE/Means.lean#L56) | [`PDE/Means/CellsToLines`](../PlanarASD/Proofs/PDE/Means/CellsToLines.lean#L257)<br>[`PDE/Means/LinesToSquare`](../PlanarASD/Proofs/PDE/Means/LinesToSquare.lean#L459) |
| **Lemma 5.5(ii)** · Multiscale Poincaré inequality in L² (with other weights, [V1](differences.md)) | [`MultiscalePoincare`](../PlanarASD/Statements/Background/PDE/Means.lean#L21) | [`PDE/Means/Poincare`](../PlanarASD/Proofs/PDE/Means/Poincare.lean#L643) |
| **Lemma 5.6** · From squares to Sobolev norms | [`SquaresToSobolev`](../PlanarASD/Statements/Inverse/Sources.lean#L28) | [`Inverse/AssemblySobolev`](../PlanarASD/Proofs/Inverse/AssemblySobolev.lean#L60) |
| **Lemma 5.7** · Solutions with a source: the mean gradient | [`DualSize`](../PlanarASD/Statements/Inverse/Sources.lean#L55)<br>[`SourceGrad`](../PlanarASD/Statements/Inverse/Sources.lean#L69) | [`Inverse/AssemblySources`](../PlanarASD/Proofs/Inverse/AssemblySources.lean#L71)<br>[`Inverse/AssemblySources`](../PlanarASD/Proofs/Inverse/AssemblySources.lean#L233) |
| **Lemma 5.7** · Solutions with a source: the fluctuation | [`SourceOsc`](../PlanarASD/Statements/Inverse/Sources.lean#L80) | [`Inverse/AssemblySources`](../PlanarASD/Proofs/Inverse/AssemblySources.lean#L290) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.solve` · Existence and uniqueness of solutions with given boundary values | §5.1 | [`DirichletProblem`](../PlanarASD/Statements/Background/PDE/Equations.lean#L18) | [`PDE/Spaces/Equations`](../PlanarASD/Proofs/PDE/Spaces/Equations.lean#L57) |
| `u.CCmeas` · C_ν(S) is a measurable function of ψ on the closed square | §5.1 | [`InverseContinuous`](../PlanarASD/Statements/Inverse/Elementary.lean#L52)<br>[`InverseLocal`](../PlanarASD/Statements/Inverse/Elementary.lean#L26) | [`Inverse/AssemblyLaw`](../PlanarASD/Proofs/Inverse/AssemblyLaw.lean#L64)<br>[`Inverse/AssemblyFixed`](../PlanarASD/Proofs/Inverse/AssemblyFixed.lean#L178) |
| `u.cmono` · Monotonicity of c, and 0 < c(ν) ≤ 1/ν | §5.2 | [`MeanInvMonotone`](../PlanarASD/Statements/Inverse/Elementary.lean#L92) | [`Inverse/AssemblyLaw`](../PlanarASD/Proofs/Inverse/AssemblyLaw.lean#L180) |
| `u.means` · Means of the gradient on all scales (5.6) | §5.3 | [`CellMeans`](../PlanarASD/Statements/Inverse/Sources.lean#L20) | [`Inverse/AssemblyFixed`](../PlanarASD/Proofs/Inverse/AssemblyFixed.lean#L291) |
| `u.BK` · |C|^(1/2) ≤ B ≤ K ≤ (9/4)ν^(-1/2); the same for -ψ | §5.3 | [`BKBounds`](../PlanarASD/Statements/Inverse/Sources.lean#L41) | [`Inverse/AssemblyFixed`](../PlanarASD/Proofs/Inverse/AssemblyFixed.lean#L312) |

## Section 6: crossings

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 6.1(i)** · Crossing probabilities: quasi-multiplicative | [`QuasiLower`](../PlanarASD/Statements/Crossings/Power.lean#L22)<br>[`QuasiMult`](../PlanarASD/Statements/Crossings/Quasi.lean#L18) | [`Crossings/Compare/Lower`](../PlanarASD/Proofs/Crossings/Compare/Lower.lean#L527)<br>[`Crossings/AssemblyMult`](../PlanarASD/Proofs/Crossings/AssemblyMult.lean#L52) |
| **Proposition 6.1(i)** · Crossing probabilities: the power law, α>0 | [`CrossDecay`](../PlanarASD/Statements/Crossings/Power.lean#L30)<br>[`QuasiPower`](../PlanarASD/Statements/Crossings/Quasi.lean#L27) | [`Crossings/Power/Decay`](../PlanarASD/Proofs/Crossings/Power/Decay.lean#L63)<br>[`Crossings/AssemblyPower`](../PlanarASD/Proofs/Crossings/AssemblyPower.lean#L144) |
| **Proposition 6.1(i)** · Crossing probabilities: α is continuous in γ | [`CrossContinuous`](../PlanarASD/Statements/Crossings/Power.lean#L37)<br>[`QuasiCont`](../PlanarASD/Statements/Crossings/Quasi.lean#L36) | [`Crossings/Power/Continuity`](../PlanarASD/Proofs/Crossings/Power/Continuity.lean#L62)<br>[`Crossings/AssemblyPower`](../PlanarASD/Proofs/Crossings/AssemblyPower.lean#L190) |
| **Proposition 6.1(ii)** · Crossing probabilities: changes of height | [`QuasiHeights`](../PlanarASD/Statements/Crossings/Quasi.lean#L43) | [`Crossings/AssemblyHeights`](../PlanarASD/Proofs/Crossings/AssemblyHeights.lean#L31) |
| **Proposition 6.2** · Long excursions are deep | [`LongExcursions`](../PlanarASD/Statements/Crossings/Depth.lean#L105)<br>[`ShallowList`](../PlanarASD/Statements/Crossings/Depth.lean#L88) | [`Crossings/AssemblyDepth`](../PlanarASD/Proofs/Crossings/AssemblyDepth.lean#L201)<br>[`Crossings/Depth/List`](../PlanarASD/Proofs/Crossings/Depth/List.lean#L51) |
| **Lemma 6.3** · Counting shallow shifts | [`ShallowCount`](../PlanarASD/Statements/Crossings/Depth.lean#L29) | [`Crossings/Depth/Count`](../PlanarASD/Proofs/Crossings/Depth/Count.lean#L164) |
| **Lemma 6.4** · Thresholds have bounded densities | [`ThresholdDensity`](../PlanarASD/Statements/Crossings/Access.lean#L40) | [`Crossings/Compare/Threshold`](../PlanarASD/Proofs/Crossings/Compare/Threshold.lean#L27) |
| **Lemma 6.5** · Access to finitely many points | [`AccessList`](../PlanarASD/Statements/Crossings/Access.lean#L53) | [`Crossings/Compare/Access`](../PlanarASD/Proofs/Crossings/Compare/Access.lean#L294) |
| **Lemma 6.6** · Comparison with a product law | [`Comparison`](../PlanarASD/Statements/Background/Gauss/Noise.lean#L82)<br>[`FieldComparison`](../PlanarASD/Statements/Field/Products.lean#L76) | [`Gauss/Comparison/Main`](../PlanarASD/Proofs/Gauss/Comparison/Main.lean#L20)<br>[`Field/AssemblyComparison`](../PlanarASD/Proofs/Field/AssemblyComparison.lean#L49) |
| **Lemma 6.7** · Shifts along two curves | [`CurveShift`](../PlanarASD/Statements/Crossings/Ratio.lean#L23) | [`Crossings/Ratio/CurveShift`](../PlanarASD/Proofs/Crossings/Ratio/CurveShift.lean#L577) |
| **Proposition 6.8** · The ratio of crossing probabilities | [`CrossRatio`](../PlanarASD/Statements/Crossings/Ratio.lean#L86) | [`Crossings/AssemblyRatio`](../PlanarASD/Proofs/Crossings/AssemblyRatio.lean#L123) |
| **Lemma 6.9** · Norms on many annuli: the tail | [`NormTail`](../PlanarASD/Statements/Crossings/Ratio.lean#L51) | [`Crossings/Ratio/Norms`](../PlanarASD/Proofs/Crossings/Ratio/Norms.lean#L211) |
| **Lemma 6.9** · Number of families of integers | [`NormCount`](../PlanarASD/Statements/Crossings/Ratio.lean#L59) | [`Crossings/Ratio/Norms`](../PlanarASD/Proofs/Crossings/Ratio/Norms.lean#L136) |
| **Lemma 6.10** · The field near the end of a crossing | [`EndField`](../PlanarASD/Statements/Crossings/Compare.lean#L54) | [`Crossings/Compare/EndField`](../PlanarASD/Proofs/Crossings/Compare/EndField.lean#L52) |
| **Lemma 6.11** · Crossings and layers | [`CrossingLayers`](../PlanarASD/Statements/Crossings/Power.lean#L66) | [`Crossings/AssemblyHeights`](../PlanarASD/Proofs/Crossings/AssemblyHeights.lean#L195) |
| **Lemma 6.12** · Access to the outer circle | [`AccessOuter`](../PlanarASD/Statements/Crossings/Power.lean#L78) | [`Crossings/Compare/AccessOuter`](../PlanarASD/Proofs/Crossings/Compare/AccessOuter.lean#L111) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.beta` · Hölder exponent γ/2: the constants of the tail bound are uniform for γ in I | §6 | [`StreamHolder`](../PlanarASD/Statements/Field/Stream.lean#L22) | [`Field/AssemblyStream`](../PlanarASD/Proofs/Field/AssemblyStream.lean#L204) |
| `u.crossmono` · Crossing events: open, measurable, monotone; scaling of their probabilities (6.1) | §6.1 | [`CrossScaling`](../PlanarASD/Statements/Crossings/Access.lean#L31)<br>[`CrossingEvents`](../PlanarASD/Statements/Crossings/Access.lean#L21) | [`Crossings/Events`](../PlanarASD/Proofs/Crossings/Events.lean#L119)<br>[`Crossings/Events`](../PlanarASD/Proofs/Crossings/Events.lean#L61) |
| `u.pathcomp` · Components of relatively open subsets of B are connected by paths | §6.2 | [`RegionSpaces`](../PlanarASD/Statements/Background/Topology/Separation.lean#L23) | [`Topology/SeparationProofs`](../PlanarASD/Proofs/Topology/SeparationProofs.lean#L56) |
| `u.twopoints` · Two points of a shallow component (6.3); deterministic | Proof of Proposition 6.2 | [`TwoPoints`](../PlanarASD/Statements/Crossings/Depth.lean#L75) | [`Crossings/Depth/TwoPoints`](../PlanarASD/Proofs/Crossings/Depth/TwoPoints.lean#L40) |
| `u.shallowprob` · Probability that a random shift is shallow | Proof of Proposition 6.2 | [`LatticeGauss`](../PlanarASD/Statements/Crossings/Depth.lean#L51)<br>[`ShallowProbability`](../PlanarASD/Statements/Crossings/Depth.lean#L63) | [`Crossings/Depth/Lattice`](../PlanarASD/Proofs/Crossings/Depth/Lattice.lean#L114)<br>[`Crossings/Depth/Probability`](../PlanarASD/Proofs/Crossings/Depth/Probability.lean#L176) |
| `u.shallowborel` · The shallow shifts form a Borel set | Proof of Proposition 6.2 | [`ShallowMeasurable`](../PlanarASD/Statements/Crossings/Depth.lean#L43) | [`Crossings/Depth/Measurable`](../PlanarASD/Proofs/Crossings/Depth/Measurable.lean#L72) |
| `u.threshold` · Properties of the threshold: paths, constants, Lipschitz in g | §6.3 | [`Thresholds`](../PlanarASD/Statements/Background/Topology/Paths.lean#L52) | [`Topology/Thresholds`](../PlanarASD/Proofs/Topology/Thresholds.lean#L102) |
| `u.listevent` · Use of Lemma 6.5: longer annuli, and the event depends on ψ in K(1/3,1) only | §6.3 | [`AccessList`](../PlanarASD/Statements/Crossings/Access.lean#L53) | [`Crossings/Compare/Access`](../PlanarASD/Proofs/Crossings/Compare/Access.lean#L294) |
| `u.layers` · Separated concentric sets satisfy (6.4) | §6.4 | [`ConcentricComparison`](../PlanarASD/Statements/Crossings/Compare.lean#L24)<br>[`FieldComparison`](../PlanarASD/Statements/Field/Products.lean#L76) | [`Crossings/Compare/Concentric`](../PlanarASD/Proofs/Crossings/Compare/Concentric.lean#L118)<br>[`Field/AssemblyComparison`](../PlanarASD/Proofs/Field/AssemblyComparison.lean#L49) |
| `u.densityratio` · Density in a layer: ratio of two crossing probabilities (6.8) | §6.4 | [`CrossLayered`](../PlanarASD/Statements/Crossings/Compare.lean#L43)<br>[`FieldComparison`](../PlanarASD/Statements/Field/Products.lean#L76) | [`Crossings/Events`](../PlanarASD/Proofs/Crossings/Events.lean#L141)<br>[`Field/AssemblyComparison`](../PlanarASD/Proofs/Field/AssemblyComparison.lean#L49) |
| `u.joincurves` · The joining curves after rescaling, and the shift along them | §6.5 | [`CurveShift`](../PlanarASD/Statements/Crossings/Ratio.lean#L23) | [`Crossings/Ratio/CurveShift`](../PlanarASD/Proofs/Crossings/Ratio/CurveShift.lean#L577) |
| `u.Xj` · Law, measurability and use of X_j (6.12) | §6.6 | [`AnnulusNormFacts`](../PlanarASD/Statements/Crossings/Ratio.lean#L40) | [`Crossings/Ratio/Norms`](../PlanarASD/Proofs/Crossings/Ratio/Norms.lean#L74) |
| `u.firstlower` · First lower bound: p_m ≥ exp(-C_1 m) | Proof of Proposition 6.8 | [`FirstLower`](../PlanarASD/Statements/Crossings/Ratio.lean#L67) | [`Crossings/Ratio/FirstLower`](../PlanarASD/Proofs/Crossings/Ratio/FirstLower.lean#L177) |
| `u.extension` · Extension of a crossing at a maximal index (6.16) | Proof of Proposition 6.8 | [`CrossExtension`](../PlanarASD/Statements/Crossings/Ratio.lean#L76) | [`Crossings/Ratio/Extension`](../PlanarASD/Proofs/Crossings/Ratio/Extension.lean#L182) |
| `u.choiceg` · Choice of g; crossing events satisfy the hypotheses of the comparison (6.19) | §6.7 | [`ConcentricComparison`](../PlanarASD/Statements/Crossings/Compare.lean#L24) | [`Crossings/Compare/Concentric`](../PlanarASD/Proofs/Crossings/Compare/Concentric.lean#L118) |
| `u.heights` · Changes of height, induction (6.23) | Proof of Proposition 6.1 | [`HeightLoss`](../PlanarASD/Statements/Crossings/Power.lean#L45)<br>[`RemainingAnnuli`](../PlanarASD/Statements/Crossings/Power.lean#L56) | [`Crossings/Power/HeightLoss`](../PlanarASD/Proofs/Crossings/Power/HeightLoss.lean#L97)<br>[`Crossings/Power/Remaining`](../PlanarASD/Proofs/Crossings/Power/Remaining.lean#L73) |
| `u.margin` · p_n(b) and p_n are comparable for |b|≤b_0; crossings with a margin (6.27) | §6.8 | [`QuasiHeights`](../PlanarASD/Statements/Crossings/Quasi.lean#L43) | [`Crossings/AssemblyHeights`](../PlanarASD/Proofs/Crossings/AssemblyHeights.lean#L31) |
| `u.endall` · The field near the end of a crossing, for every index (6.28) | Proof of Lemma 6.12 | [`EndField`](../PlanarASD/Statements/Crossings/Compare.lean#L54) | [`Crossings/Compare/EndField`](../PlanarASD/Proofs/Crossings/Compare/EndField.lean#L52) |

## Section 7: counting

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 7.1** · The dimension is larger than one | [`DimensionGtOne`](../PlanarASD/Statements/Crossings/Quasi.lean#L51)<br>[`HeightContours`](../PlanarASD/Statements/Counting/Dimension.lean#L39) | [`Counting/AssemblyDimension`](../PlanarASD/Proofs/Counting/AssemblyDimension.lean#L318)<br>[`Counting/OneSquare/Contour`](../PlanarASD/Proofs/Counting/OneSquare/Contour.lean#L98) |
| **Proposition 7.1** · No level set contains a Lipschitz path | [`ManyScales`](../PlanarASD/Statements/Counting/Dimension.lean#L29)<br>[`NoLipschitzLevel`](../PlanarASD/Statements/Crossings/Quasi.lean#L56) | [`Counting/OneSquare/Scales`](../PlanarASD/Proofs/Counting/OneSquare/Scales.lean#L101)<br>[`Counting/AssemblyDimension`](../PlanarASD/Proofs/Counting/AssemblyDimension.lean#L102) |
| **Lemma 7.2** · Long contours are counted | [`LongContour`](../PlanarASD/Statements/Counting/OneSquare.lean#L20) | [`Counting/OneSquare/Pin`](../PlanarASD/Proofs/Counting/OneSquare/Pin.lean#L66) |
| **Lemma 7.3** · One square, for the larger events | [`OneSquare`](../PlanarASD/Statements/Counting/OneSquare.lean#L53) | [`Counting/OneSquare/Square`](../PlanarASD/Proofs/Counting/OneSquare/Square.lean#L138) |
| **Lemma 7.4** · Many squares at the same height | [`ManySquares`](../PlanarASD/Statements/Counting/Several.lean#L58) | [`Counting/Several/Many`](../PlanarASD/Proofs/Counting/Several/Many.lean#L307) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.crosspower` · Probability of a crossing with a small overlap (7.1) | §7.1 | [`CrossPower`](../PlanarASD/Statements/Counting/OneSquare.lean#L37) | [`Crossings/AssemblyPower`](../PlanarASD/Proofs/Crossings/AssemblyPower.lean#L244) |
| `u.pin` · Consequences of I*_Q(h): the height is close to ψ(z_Q), all annuli are crossed (7.2) | §7.1 | [`ArmsPin`](../PlanarASD/Statements/Counting/OneSquare.lean#L27) | [`Counting/OneSquare/Pin`](../PlanarASD/Proofs/Counting/OneSquare/Pin.lean#L138) |
| `u.omegatail` · Tail of ω_Q (7.3) | §7.1 | [`RoughnessTail`](../PlanarASD/Statements/Counting/OneSquare.lean#L45) | [`Counting/OneSquare/Tail`](../PlanarASD/Proofs/Counting/OneSquare/Tail.lean#L19) |
| `u.onescale` · One scale: θ(δ)→0 | Proof of Proposition 7.1 | [`OneScale`](../PlanarASD/Statements/Counting/Dimension.lean#L19) | [`Counting/OneSquare/Scale`](../PlanarASD/Proofs/Counting/OneSquare/Scale.lean#L464) |
| `u.unicoherent` · A compact set that separates two points of a closed square has a component that separates them | Proof of Corollary 1.1 | [`SeparatingComponent`](../PlanarASD/Statements/Background/Topology/Separation.lean#L39) | [`Topology/SeparationProofs`](../PlanarASD/Proofs/Topology/SeparationProofs.lean#L77) |
| `u.groups` · Groups of points (7.7), (7.8), the tree of the edges; deterministic | Proof of Lemma 7.4 | [`Groups`](../PlanarASD/Statements/Counting/Several.lean#L18) | [`Counting/Several/Groups`](../PlanarASD/Proofs/Counting/Several/Groups.lean#L534) |
| `u.allcross` · Probability that all annuli are crossed (7.10), (7.9) | Proof of Lemma 7.4 | [`GroupsCrossed`](../PlanarASD/Statements/Counting/Several.lean#L28) | [`Counting/Several/Crossed`](../PlanarASD/Proofs/Counting/Several/Crossed.lean#L334) |
| `u.agree` · Probability that the heights agree (7.11) | Proof of Lemma 7.4 | [`GroupsAgree`](../PlanarASD/Statements/Counting/Several.lean#L43) | [`Counting/Several/Agree`](../PlanarASD/Proofs/Counting/Several/Agree.lean#L413) |
| `u.countstar` · Moments of the count N*_r: (3.4) for N*_r | Proof of Proposition 3.2 | [`CountStar`](../PlanarASD/Statements/Counting/Several.lean#L71) | [`Counting/Several/Star`](../PlanarASD/Proofs/Counting/Several/Star.lean#L231) |
| `u.TQ` · One square is reached from two points with probability c r^α (7.14) | Proof of Proposition 3.2 | [`CurvesToPoints`](../PlanarASD/Statements/Counting/Lower.lean#L21)<br>[`ReachedSquare`](../PlanarASD/Statements/Counting/Lower.lean#L35) | [`Counting/Lower/Curves`](../PlanarASD/Proofs/Counting/Lower/Curves.lean#L240)<br>[`Counting/Lower/Reach`](../PlanarASD/Proofs/Counting/Lower/Reach.lean#L411) |
| `u.ergodic` · The shift W_l→W_{3l} is ergodic: an event of positive probability occurs for 3^(-γn)ψ(3^n·) for infinitely many n | Proof of Corollary 1.1 | [`StreamInvariance`](../PlanarASD/Statements/Background/Gauss/Field.lean#L93) | [`Gauss/Invariance/Main`](../PlanarASD/Proofs/Gauss/Invariance/Main.lean#L20) |

## Section 8: the barrier

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 8.1** · Lower bound | [`BarrierResponse`](../PlanarASD/Statements/Barrier/Lower.lean#L22)<br>[`LowerBound`](../PlanarASD/Statements/Section3/LowerBound.lean#L16) | [`Barrier/Trial/Response`](../PlanarASD/Proofs/Barrier/Trial/Response.lean#L94)<br>[`Barrier/AssemblyLower`](../PlanarASD/Proofs/Barrier/AssemblyLower.lean#L103) |
| **Lemma 8.2** · c is bounded from below if it is bounded | [`AffineResponse`](../PlanarASD/Statements/Barrier/Lower.lean#L40)<br>[`BoundedBelow`](../PlanarASD/Statements/Section3/LowerBound.lean#L21) | [`Barrier/Trial/Affine`](../PlanarASD/Proofs/Barrier/Trial/Affine.lean#L362)<br>[`Barrier/AssemblyBelow`](../PlanarASD/Proofs/Barrier/AssemblyBelow.lean#L221) |
| **Lemma 8.3** · The shores of the flood are contours | [`FloodShores`](../PlanarASD/Statements/Barrier/Flood.lean#L30) | [`Barrier/Flood/Sets`](../PlanarASD/Proofs/Barrier/Flood/Sets.lean#L191) |
| **Lemma 8.4(i)** · The function P: values | [`FloodHeightValues`](../PlanarASD/Statements/Barrier/Flood.lean#L46) | [`Barrier/Flood/Height`](../PlanarASD/Proofs/Barrier/Flood/Height.lean#L113) |
| **Lemma 8.4(ii)** · The function P: connected sets meet Γ_h | [`FloodHeightCross`](../PlanarASD/Statements/Barrier/Flood.lean#L55) | [`Barrier/Flood/Height`](../PlanarASD/Proofs/Barrier/Flood/Height.lean#L163) |
| **Lemma 8.4(iii)** · The function P: oscillation, continuity | [`FloodHeightOsc`](../PlanarASD/Statements/Barrier/Flood.lean#L64) | [`Barrier/Flood/Height`](../PlanarASD/Proofs/Barrier/Flood/Height.lean#L172) |
| **Lemma 8.5** · Variation of P and the events I_Q(h) | [`FloodArms`](../PlanarASD/Statements/Barrier/Flood.lean#L79) | [`Barrier/Flood/Height`](../PlanarASD/Proofs/Barrier/Flood/Height.lean#L252) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `l.P.stable` · The function P depends continuously on the stream | Lemma 8.4 | [`FloodHeightStable`](../PlanarASD/Statements/Barrier/Flood.lean#L71) | [`Barrier/Flood/Height`](../PlanarASD/Proofs/Barrier/Flood/Height.lean#L226) |
| `u.boundary` · The boundary of a component of the complement of a compact connected set in the sphere is connected | Proof of Lemma 8.3 | [`FrontierConnected`](../PlanarASD/Statements/Background/Topology/Separation.lean#L32) | [`Topology/SeparationProofs`](../PlanarASD/Proofs/Topology/SeparationProofs.lean#L72) |
| `u.Ptwo` · P and the sets U_h (8.3) | Proof of Lemma 8.4 | [`FloodHeightSets`](../PlanarASD/Statements/Barrier/Flood.lean#L40) | [`Barrier/Flood/Height`](../PlanarASD/Proofs/Barrier/Flood/Height.lean#L102) |
| `u.costP` · The cost density in terms of P (8.4) | Proof of Proposition 3.3 | [`TrialCost`](../PlanarASD/Statements/Barrier/Trial.lean#L21) | [`Barrier/AssemblyTrial`](../PlanarASD/Proofs/Barrier/AssemblyTrial.lean#L30) |
| `u.pointwise` · Pointwise bounds (8.5) | Proof of Proposition 3.3 | [`TrialPointwise`](../PlanarASD/Statements/Barrier/Trial.lean#L30) | [`Barrier/Trial/Pointwise`](../PlanarASD/Proofs/Barrier/Trial/Pointwise.lean#L99) |
| `u.costQ` · The cost of a mesh square (8.6) | Proof of Proposition 3.3 | [`TrialMeshCost`](../PlanarASD/Statements/Barrier/Trial.lean#L43) | [`Barrier/AssemblyCost`](../PlanarASD/Proofs/Barrier/AssemblyCost.lean#L154) |

## Section 9: functions on contours

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Lemma 9.1** · Solutions with a small dissipation | [`Selection`](../PlanarASD/Statements/Contours/Selection.lean#L25) | [`Contours/Selection/Selection`](../PlanarASD/Proofs/Contours/Selection/Selection.lean#L78) |
| **Proposition 9.2** · The variation on a narrow band | [`Narrow`](../PlanarASD/Statements/Contours/Narrow.lean#L33) | [`Contours/Lines/Narrow`](../PlanarASD/Proofs/Contours/Lines/Narrow.lean#L244) |
| **Lemma 9.3(i)** · Almost every line carries an H^s function | [`LineSlices`](../PlanarASD/Statements/Contours/Lines.lean#L23) | [`PDE/Means/LineSlices`](../PlanarASD/Proofs/PDE/Means/LineSlices.lean#L421) |
| **Lemma 9.3(ii)** · Sobolev inequality on an interval | [`LineOsc`](../PlanarASD/Statements/Contours/Lines.lean#L32) | [`PDE/Means/LineHolder`](../PlanarASD/Proofs/PDE/Means/LineHolder.lean#L578) |
| **Lemma 9.3(iii)** · Integration against a Hölder function | [`LineYoung`](../PlanarASD/Statements/Contours/Lines.lean#L40) | [`PDE/Means/LineHolder`](../PlanarASD/Proofs/PDE/Means/LineHolder.lean#L593) |
| **Lemma 9.4** · Cyclic order of disjoint paths | [`CyclicNeighbours`](../PlanarASD/Statements/Contours/Curves.lean#L31) | [`Contours/Lines/Groups`](../PlanarASD/Proofs/Contours/Lines/Groups.lean#L167) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.narrow.smooth` · Reduction of Proposition 9.2 to a smooth stream | Proof of Proposition 9.2 | [`NarrowSmooth`](../PlanarASD/Statements/Contours/Narrow.lean#L48) | [`Contours/Lines/NarrowSmooth`](../PlanarASD/Proofs/Contours/Lines/NarrowSmooth.lean#L140) |
| `u.conjugate` · The conjugate function v and its increments along an interval | Proof of Proposition 9.2 | [`TwoHeights`](../PlanarASD/Statements/Contours/Narrow.lean#L65) | [`Contours/Lines/TwoHeights`](../PlanarASD/Proofs/Contours/Lines/TwoHeights.lean#L243) |
| `u.level.curves` · Admissible levels: v is nearly constant along level curves of u | Proof of Proposition 9.2 | [`TwoHeights`](../PlanarASD/Statements/Contours/Narrow.lean#L65) | [`Contours/Lines/TwoHeights`](../PlanarASD/Proofs/Contours/Lines/TwoHeights.lean#L243) |
| `u.two.heights` · Few levels have a curve on which the stream varies by more than d | Proof of Proposition 9.2 | [`CurveGroups`](../PlanarASD/Statements/Contours/Curves.lean#L53)<br>[`TwoHeights`](../PlanarASD/Statements/Contours/Narrow.lean#L65) | [`Contours/Lines/CurveGroups`](../PlanarASD/Proofs/Contours/Lines/CurveGroups.lean#L201)<br>[`Contours/Lines/TwoHeights`](../PlanarASD/Proofs/Contours/Lines/TwoHeights.lean#L243) |
| `u.remaining` · Few levels of u(K) have only curves in a narrow band | Proof of Proposition 9.2 | [`RemainingLevels`](../PlanarASD/Statements/Contours/Narrow.lean#L81) | [`Contours/Lines/Remaining`](../PlanarASD/Proofs/Contours/Lines/Remaining.lean#L200) |

## Section 10: insertion

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 10.1** · Rare heights | [`MeetingSquares`](../PlanarASD/Statements/Insertion/Squares.lean#L60)<br>[`RareHeights`](../PlanarASD/Statements/Insertion/Sites.lean#L148) | [`Insertion/Stability/Meeting`](../PlanarASD/Proofs/Insertion/Stability/Meeting.lean#L26)<br>[`Insertion/AssemblyRare`](../PlanarASD/Proofs/Insertion/AssemblyRare.lean#L257) |
| **Lemma 10.2** · The contours that carry the function | [`CarryingContours`](../PlanarASD/Statements/Insertion/Shores.lean#L115) | [`Insertion/Shores/Carrying`](../PlanarASD/Proofs/Insertion/Shores/Carrying.lean#L263) |
| **Lemma 10.3** · A change in a stable square | [`ChangeOutside`](../PlanarASD/Statements/Insertion/Stable.lean#L31) | [`Insertion/AssemblyStable`](../PlanarASD/Proofs/Insertion/AssemblyStable.lean#L183) |
| **Lemma 10.4** · Most squares are stable | [`StableSquares`](../PlanarASD/Statements/Insertion/Squares.lean#L46) | [`Insertion/Stability/Stable`](../PlanarASD/Proofs/Insertion/Stability/Stable.lean#L86) |
| **Lemma 10.5** · A typical radius | [`TypicalRadius`](../PlanarASD/Statements/Insertion/Typical.lean#L96) | [`Insertion/AssemblyTypical`](../PlanarASD/Proofs/Insertion/AssemblyTypical.lean#L95) |
| **Lemma 10.6** · The pattern | [`Pattern`](../PlanarASD/Statements/Insertion/Disk.lean#L18) | [`Insertion/Sites/Pattern`](../PlanarASD/Proofs/Insertion/Sites/Pattern.lean#L695) |
| **Lemma 10.7** · Insertion | [`OneDisk`](../PlanarASD/Statements/Insertion/Disk.lean#L33) | [`Insertion/Disk/OneDisk`](../PlanarASD/Proofs/Insertion/Disk/OneDisk.lean#L100) |
| **Lemma 10.8** · Few squares and many sites | [`FewSites`](../PlanarASD/Statements/Insertion/Sites.lean#L93) | [`Insertion/Few/Sites`](../PlanarASD/Proofs/Insertion/Few/Sites.lean#L215) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.scales.order` · The order of the scales, uniformly for R in Θ_L | §10.1 | [`ScalesOrder`](../PlanarASD/Statements/Insertion/Stable.lean#L18) | [`Insertion/Shores/Scales`](../PlanarASD/Proofs/Insertion/Shores/Scales.lean#L30) |
| `u.sep.one` · A component of a separating compact set separates (unicoherence) | §10.2 | [`SeparatingComponent`](../PlanarASD/Statements/Background/Topology/Separation.lean#L39) | [`Topology/SeparationProofs`](../PlanarASD/Proofs/Topology/SeparationProofs.lean#L77) |
| `u.sep.two` · Two components of a compact set are separated by a connected set outside it | §10.2 | [`SeparatingContinuum`](../PlanarASD/Statements/Background/Topology/Separation.lean#L47) | [`Topology/SeparationProofs`](../PlanarASD/Proofs/Topology/SeparationProofs.lean#L89) |
| `u.components` · The stream has finitely many large components of {ψ ≠ b}, uniformly in b | §10.2 | [`FiniteComponents`](../PlanarASD/Statements/Insertion/Shores.lean#L135) | [`Insertion/AssemblyComponents`](../PlanarASD/Proofs/Insertion/AssemblyComponents.lean#L46) |
| `u.shore.order` · The sets Γ_v are disjoint and ordered | Proof of Lemma 10.2 | [`ShoreOrder`](../PlanarASD/Statements/Insertion/Shores.lean#L52) | [`Insertion/Shores/Sets`](../PlanarASD/Proofs/Insertion/Shores/Sets.lean#L215) |
| `u.shore.constant` · The stream is constant on Γ_v except for countably many v | Proof of Lemma 10.2 | [`ShoreConstant`](../PlanarASD/Statements/Insertion/Shores.lean#L64) | [`Insertion/Shores/Constant`](../PlanarASD/Proofs/Insertion/Shores/Constant.lean#L100) |
| `u.shore.finite` · Every height occurs for at most n_d+1 values v | Proof of Lemma 10.2 | [`ShoreFinite`](../PlanarASD/Statements/Insertion/Shores.lean#L71) | [`Insertion/Shores/Finite`](../PlanarASD/Proofs/Insertion/Shores/Finite.lean#L105) |
| `u.shore.near` · Γ_{v'} comes close to every point of Γ_v from both sides, except for countably many v | Proof of Lemma 10.2 | [`ShoreNear`](../PlanarASD/Statements/Insertion/Shores.lean#L79) | [`Insertion/Shores/Near`](../PlanarASD/Proofs/Insertion/Shores/Near.lean#L96) |
| `u.shore.sides` · One component of {ψ ≠ h(v)} on each side of Γ_v | Proof of Lemma 10.2 | [`ShoreSides`](../PlanarASD/Statements/Insertion/Shores.lean#L96) | [`Insertion/Shores/Sides`](../PlanarASD/Proofs/Insertion/Shores/Sides.lean#L123) |
| `u.shore.signs` · The two components have different signs, except for countably many v | Proof of Lemma 10.2 | [`ShoreSigns`](../PlanarASD/Statements/Insertion/Shores.lean#L104) | [`Insertion/Shores/Signs`](../PlanarASD/Proofs/Insertion/Shores/Signs.lean#L102) |
| `u.stable.net` · Almost surely the net condition holds in all squares of small side | Proof of Lemma 10.4 | [`StableNet`](../PlanarASD/Statements/Insertion/Squares.lean#L21) | [`Insertion/Stability/Net`](../PlanarASD/Proofs/Insertion/Stability/Net.lean#L185) |
| `u.unstable` · The saddle condition fails in j separated squares with small probability | Proof of Lemma 10.4 | [`Unstable`](../PlanarASD/Statements/Insertion/Squares.lean#L34) | [`Insertion/Stability/Unstable`](../PlanarASD/Proofs/Insertion/Stability/Unstable.lean#L216) |
| `u.entrance` · The entrance condition fails at one radius with a small probability | Proof of Lemma 10.5 | [`TypicalEntrance`](../PlanarASD/Statements/Insertion/Typical.lean#L46) | [`Insertion/Sites/Entrance`](../PlanarASD/Proofs/Insertion/Sites/Entrance.lean#L22) |
| `u.entrance.many` · The entrance condition fails at few radii | Proof of Lemma 10.5 | [`TypicalEntrance`](../PlanarASD/Statements/Insertion/Typical.lean#L46) | [`Insertion/Sites/Entrance`](../PlanarASD/Proofs/Insertion/Sites/Entrance.lean#L22) |
| `u.many.radii` · Concentration: a function of the noise that decays between the shells is large at few radii | Proof of Lemma 10.5 | [`ManyRadii`](../PlanarASD/Statements/Insertion/Typical.lean#L26) | [`Insertion/Sites/ManyRadii`](../PlanarASD/Proofs/Insertion/Sites/ManyRadii.lean#L92) |
| `u.typ.holder` · The Hölder condition fails at few radii | Proof of Lemma 10.5 | [`TypicalHolder`](../PlanarASD/Statements/Insertion/Typical.lean#L54) | [`Insertion/Sites/Holder`](../PlanarASD/Proofs/Insertion/Sites/Holder.lean#L178) |
| `u.typ.Y` · The replaced field is large at few radii | Proof of Lemma 10.5 | [`TypicalReplaced`](../PlanarASD/Statements/Insertion/Typical.lean#L65) | [`Insertion/Sites/Replaced`](../PlanarASD/Proofs/Insertion/Sites/Replaced.lean#L614) |
| `u.typ.smooth` · The smooth part is large at few radii | Proof of Lemma 10.5 | [`TypicalSmooth`](../PlanarASD/Statements/Insertion/Typical.lean#L78) | [`Insertion/Sites/Smooth`](../PlanarASD/Proofs/Insertion/Sites/Smooth.lean#L320) |
| `u.paths.measurable` · The events of Section 10 are measurable | §10.6 | [`PathEventsOpen`](../PlanarASD/Statements/Background/Topology/Paths.lean#L63) | [`Topology/Thresholds`](../PlanarASD/Proofs/Topology/Thresholds.lean#L114) |
| `u.number.sites` · The number of sites | §10.6 | [`SiteNumber`](../PlanarASD/Statements/Insertion/Sites.lean#L24) | [`Insertion/NewLaw/Number`](../PlanarASD/Proofs/Insertion/NewLaw/Number.lean#L55) |
| `u.new.law` · The new stream has the law of the old one | Proof of Lemma 10.8 | [`NewLaw`](../PlanarASD/Statements/Insertion/Sites.lean#L36) | [`Insertion/NewLaw/Law`](../PlanarASD/Proofs/Insertion/NewLaw/Law.lean#L68) |
| `u.in.out` · P[I_i] ≤ c_2^{-k} P[O_i] for every list | Proof of Lemma 10.8 | [`InOut`](../PlanarASD/Statements/Insertion/Sites.lean#L75) | [`Insertion/NewLaw/InOut`](../PlanarASD/Proofs/Insertion/NewLaw/InOut.lean#L58) |
| `u.new.paths` · The points on the disks remain joined to p_+ and p_- in the new stream | Proof of Lemma 10.8 | [`NewPaths`](../PlanarASD/Statements/Insertion/Sites.lean#L52) | [`Insertion/NewLaw/Paths`](../PlanarASD/Proofs/Insertion/NewLaw/Paths.lean#L206) |
| `u.fit` · Few lists fit to one stream: the sum of P[I_i] | Proof of Lemma 10.8 | [`FewSites`](../PlanarASD/Statements/Insertion/Sites.lean#L93) | [`Insertion/Few/Sites`](../PlanarASD/Proofs/Insertion/Few/Sites.lean#L215) |
| `u.ready.site` · Every stable square that meets the contour has a ready site | Proof of Proposition 10.1 | [`ReadySite`](../PlanarASD/Statements/Insertion/Sites.lean#L125) | [`Insertion/Ready/Site`](../PlanarASD/Proofs/Insertion/Ready/Site.lean#L158) |
| `u.rational` · A carried function gives one on a rational rectangle, with separated sides | Proof of Proposition 3.5 | [`RationalRectangle`](../PlanarASD/Statements/Insertion/Conclusion.lean#L25) | [`Insertion/Stability/Rational`](../PlanarASD/Proofs/Insertion/Stability/Rational.lean#L109) |
| `u.inner.contours` · Pieces of the contours in the interior of B | Proof of Proposition 3.5 | [`InnerContours`](../PlanarASD/Statements/Insertion/Conclusion.lean#L50) | [`Insertion/Stability/Inner`](../PlanarASD/Proofs/Insertion/Stability/Inner.lean#L209) |
| `u.bands` · Most of the outer measure lies in good bands: the sum of u_j^2 | Proof of Proposition 3.5 | [`BandSum`](../PlanarASD/Statements/Insertion/Conclusion.lean#L73) | [`Insertion/Stability/Bands`](../PlanarASD/Proofs/Insertion/Stability/Bands.lean#L21) |
| `u.osc.EQ` · The oscillation of U on a curve around a square | Proof of Proposition 3.5 | [`OscAround`](../PlanarASD/Statements/Insertion/Conclusion.lean#L85) | [`Insertion/Stability/Around`](../PlanarASD/Proofs/Insertion/Stability/Around.lean#L75) |
| `u.slices` · The sum of the squares of the oscillations on the edges of a grid | Proof of Proposition 3.5 | [`GridSum`](../PlanarASD/Statements/Insertion/Conclusion.lean#L97) | [`Insertion/Stability/Grid`](../PlanarASD/Proofs/Insertion/Stability/Grid.lean#L220) |

## Section 11: the borderline case

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 11.1** · Little energy near long contours | [`LittleEnergy`](../PlanarASD/Statements/Borderline/Solution.lean#L40) | [`Borderline/AssemblyLittle`](../PlanarASD/Proofs/Borderline/AssemblyLittle.lean#L151) |
| **Lemma 11.2(i)** · Poincaré inequality in the seminorm of cell means | [`CellNormPoincare`](../PlanarASD/Statements/Borderline/Means.lean#L18) | [`Borderline/Cells/Poincare`](../PlanarASD/Proofs/Borderline/Cells/Poincare.lean#L57) |
| **Lemma 11.2(ii)** · The skew form in the seminorm of cell means | [`CellNormSkew`](../PlanarASD/Statements/Borderline/Means.lean#L29) | [`Borderline/Cells/Skew`](../PlanarASD/Proofs/Borderline/Cells/Skew.lean#L182) |
| **Lemma 11.3** · Solutions with a rough source | [`RoughSource`](../PlanarASD/Statements/Borderline/Means.lean#L44) | [`Borderline/Cells/RoughSource`](../PlanarASD/Proofs/Borderline/Cells/RoughSource.lean#L166) |
| **Lemma 11.4** · Energy after a change | [`EnergyRetained`](../PlanarASD/Statements/Borderline/Amplitude.lean#L39) | [`Borderline/AssemblyRetained`](../PlanarASD/Proofs/Borderline/AssemblyRetained.lean#L308) |
| **Lemma 11.5** · Change of the law: bound by a second moment | [`LawChange`](../PlanarASD/Statements/Borderline/Depth.lean#L26) | [`Borderline/Cells/Law`](../PlanarASD/Proofs/Borderline/Cells/Law.lean#L135) |
| **Lemma 11.5** · Change of the law: bound by the mean, opposite sign | [`LawChange`](../PlanarASD/Statements/Borderline/Depth.lean#L26) | [`Borderline/Cells/Law`](../PlanarASD/Proofs/Borderline/Cells/Law.lean#L135) |
| **Lemma 11.6** · Good cells | [`GoodCells`](../PlanarASD/Statements/Borderline/Depth.lean#L66) | [`Borderline/Cells/GoodCells`](../PlanarASD/Proofs/Borderline/Cells/GoodCells.lean#L155) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.T.measurable` · u[ψ], m[ψ](E n T_n) are measurable functions of the stream | §11.1 | [`RingMassMeasurable`](../PlanarASD/Statements/Borderline/Solution.lean#L32) | [`Borderline/Cells/Measurable`](../PlanarASD/Proofs/Borderline/Cells/Measurable.lean#L171) |
| `u.cost.in.T` · The cost of the barrier lies in T_n | Proof of Proposition 3.6 | [`Equality`](../PlanarASD/Statements/Section3/Contours.lean#L43) | [`Borderline/AssemblyEquality`](../PlanarASD/Proofs/Borderline/AssemblyEquality.lean#L281) |
| `u.root.kappa` · The mean of κ^{1/2} on the ring event (in Lean another inequality, inside the proof of `Equality`) | Proof of Proposition 3.6 | [`Equality`](../PlanarASD/Statements/Section3/Contours.lean#L43) | [`Borderline/AssemblyEquality`](../PlanarASD/Proofs/Borderline/AssemblyEquality.lean#L281) |
| `u.telescope` · Integration by parts over the scales | Proof of Lemma 11.2 | [`CellNormSkew`](../PlanarASD/Statements/Borderline/Means.lean#L29) | [`Borderline/Cells/Skew`](../PlanarASD/Proofs/Borderline/Cells/Skew.lean#L182) |
| `u.wm.bounds` · The terms of the expansion in the amplitude | Proof of Lemma 11.4 | [`AmplitudeExpansion`](../PlanarASD/Statements/Borderline/Amplitude.lean#L22) | [`Borderline/Cells/Amplitude`](../PlanarASD/Proofs/Borderline/Cells/Amplitude.lean#L55) |
| `u.wm.radius` · The expansion converges for amplitudes up to δ | Proof of Lemma 11.4 | [`AmplitudeExpansion`](../PlanarASD/Statements/Borderline/Amplitude.lean#L22) | [`Borderline/Cells/Amplitude`](../PlanarASD/Proofs/Borderline/Cells/Amplitude.lean#L55) |
| `u.all.zeta` · The solution for all complex amplitudes near [-2,2] (in Lean for real amplitudes, [V13](differences.md)) | Proof of Lemma 11.4 | [`EnergyRetained`](../PlanarASD/Statements/Borderline/Amplitude.lean#L39) | [`Borderline/AssemblyRetained`](../PlanarASD/Proofs/Borderline/AssemblyRetained.lean#L308) |
| `u.montel` · A holomorphic function with f(0)=1 is not small on [1,2] in the mean | Proof of Lemma 11.4 | [`AnalyticLowerBound`](../PlanarASD/Statements/Background/PDE/Analysis.lean#L21) | [`PDE/Smooth/Analytic`](../PlanarASD/Proofs/PDE/Smooth/Analytic.lean#L239) |
| `u.split.Y` · The stream is an independent sum with a normal multiple of H_Q − H_Q(0) | §11.4 | [`LawChange`](../PlanarASD/Statements/Borderline/Depth.lean#L26) | [`Borderline/Cells/Law`](../PlanarASD/Proofs/Borderline/Cells/Law.lean#L135) |
| `u.one.cell` · Every cell is good with probability at least 1-η | Proof of Lemma 11.6 | [`OneCell`](../PlanarASD/Statements/Borderline/Depth.lean#L56) | [`Borderline/Cells/OneCell`](../PlanarASD/Proofs/Borderline/Cells/OneCell.lean#L109) |
| `u.around.point` · The cells around one point: more than half are not good with small probability | Proof of Lemma 11.6 | [`GoodCells`](../PlanarASD/Statements/Borderline/Depth.lean#L66) | [`Borderline/Cells/GoodCells`](../PlanarASD/Proofs/Borderline/Cells/GoodCells.lean#L155) |
| `u.now.separated` · After the change the points of a good cell are separated at its depth | Proof of Proposition 11.1 | [`DepthLoss`](../PlanarASD/Statements/Borderline/Depth.lean#L79) | [`Borderline/AssemblyLoss`](../PlanarASD/Proofs/Borderline/AssemblyLoss.lean#L298) |
| `u.depth` · The expected loss at one depth | Proof of Proposition 11.1 | [`DepthLoss`](../PlanarASD/Statements/Borderline/Depth.lean#L79) | [`Borderline/AssemblyLoss`](../PlanarASD/Proofs/Borderline/AssemblyLoss.lean#L298) |

## Section 12: the density of the particle

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Lemma 12.2** · Local maximum | [`LocalMaximum`](../PlanarASD/Statements/Background/PDE/Regularity.lean#L30) | [`PDE/Regularity/LocalMax`](../PlanarASD/Proofs/PDE/Regularity/LocalMax.lean#L210) |
| **Lemma 12.3** · Exit times for a fixed viscosity | [`FixedExit`](../PlanarASD/Statements/Density/FixedExit.lean#L19) | [`Density/AssemblyFixedExit`](../PlanarASD/Proofs/Density/AssemblyFixedExit.lean#L117) |
| **Proposition 12.4** · The diffusion: existence, uniqueness, no explosion, measurable dependence (uniqueness in Lean among processes which exist for all times, [V3](differences.md)) | [`DensityMeasurable`](../PlanarASD/Statements/Background/Process/Uniqueness.lean#L31)<br>[`Diffusion`](../PlanarASD/Statements/Density/Diffusion.lean#L69)<br>[`DiffusionExists`](../PlanarASD/Statements/Background/Process/TransitionKernels.lean#L33)<br>[`DiffusionExistsUnique`](../PlanarASD/Statements/Density/Diffusion.lean#L25)<br>[`StreamKernelExists`](../PlanarASD/Statements/Background/Process/Uniqueness.lean#L27) | [`Process/DensityMeasurable`](../PlanarASD/Proofs/Process/DensityMeasurable.lean#L138)<br>[`Density/AssemblyDiffusion`](../PlanarASD/Proofs/Density/AssemblyDiffusion.lean#L95)<br>[`Process/Whole/Targets`](../PlanarASD/Proofs/Process/Whole/Targets.lean#L49)<br>[`Density/AssemblyDiffusion`](../PlanarASD/Proofs/Density/AssemblyDiffusion.lean#L58)<br>[`Process/StreamMeasurable`](../PlanarASD/Proofs/Process/StreamMeasurable.lean#L592) |
| **Proposition 12.4(i)** · The density of the diffusion | [`DensityChapmanKolmogorov`](../PlanarASD/Statements/Background/Process/DensityAndExit.lean#L33)<br>[`DensityDuality`](../PlanarASD/Statements/Background/Process/DensityAndExit.lean#L25)<br>[`DiffusionDensity`](../PlanarASD/Statements/Background/Process/DensityAndExit.lean#L18)<br>[`DiffusionInvariant`](../PlanarASD/Statements/Background/Process/DensityAndExit.lean#L39) | [`Process/Density/Targets`](../PlanarASD/Proofs/Process/Density/Targets.lean#L128)<br>[`Process/Density/Targets`](../PlanarASD/Proofs/Process/Density/Targets.lean#L120)<br>[`Process/Density/Targets`](../PlanarASD/Proofs/Process/Density/Targets.lean#L107)<br>[`Process/Density/Targets`](../PlanarASD/Proofs/Process/Density/Targets.lean#L153) |
| **Proposition 12.4(ii)** · The density before the exit from a square | [`KilledDensity`](../PlanarASD/Statements/Background/Process/DensityAndExit.lean#L45) | [`Process/Density/Targets`](../PlanarASD/Proofs/Process/Density/Targets.lean#L184) |
| **Proposition 12.4(iii)** · The environment seen from the particle is stationary | [`DiffusionEnvironment`](../PlanarASD/Statements/Density/Diffusion.lean#L41)<br>[`EnvironmentInvariant`](../PlanarASD/Statements/Background/Process/Covariance.lean#L35) | [`Density/AssemblyDiffusion`](../PlanarASD/Proofs/Density/AssemblyDiffusion.lean#L85)<br>[`Process/Environment`](../PlanarASD/Proofs/Process/Environment.lean#L181) |
| **Proposition 12.4(iv)** · Scaling and translation of the diffusion | [`DiffusionScale`](../PlanarASD/Statements/Background/Process/Covariance.lean#L20)<br>[`DiffusionScaling`](../PlanarASD/Statements/Density/Diffusion.lean#L33)<br>[`DiffusionTranslate`](../PlanarASD/Statements/Background/Process/Covariance.lean#L27) | [`Process/Covariance`](../PlanarASD/Proofs/Process/Covariance.lean#L89)<br>[`Density/AssemblyDiffusion`](../PlanarASD/Proofs/Density/AssemblyDiffusion.lean#L65)<br>[`Process/Covariance`](../PlanarASD/Proofs/Process/Covariance.lean#L173) |
| **Lemma 12.5** · Local constants | [`LocalBoundMeasurable`](../PlanarASD/Statements/Density/LargeSquares.lean#L19)<br>[`LocalInverse`](../PlanarASD/Statements/Density/LargeSquares.lean#L30)<br>[`LocalSplitting`](../PlanarASD/Statements/Density/LargeSquares.lean#L40) | [`Density/Squares/Bound`](../PlanarASD/Proofs/Density/Squares/Bound.lean#L161)<br>[`Density/Squares/Moments`](../PlanarASD/Proofs/Density/Squares/Moments.lean#L202)<br>[`Density/Squares/Splitting`](../PlanarASD/Proofs/Density/Squares/Splitting.lean#L198) |
| **Proposition 12.6** · Exit from large squares | [`ExitDecay`](../PlanarASD/Statements/Density/LargeSquares.lean#L74)<br>[`ExitLarge`](../PlanarASD/Statements/Density/LargeSquares.lean#L95) | [`Density/Squares/Decay`](../PlanarASD/Proofs/Density/Squares/Decay.lean#L149)<br>[`Density/AssemblyExit`](../PlanarASD/Proofs/Density/AssemblyExit.lean#L170) |
| **Lemma 12.7** · Absorption of the energy | [`ExitAbsorb`](../PlanarASD/Statements/Density/LargeSquares.lean#L60) | [`Density/Squares/AbsorbMain`](../PlanarASD/Proofs/Density/Squares/AbsorbMain.lean#L26) |
| **Lemma 12.8** · The density at a random time | [`RandomTimeDensity`](../PlanarASD/Statements/Density/RandomTime.lean#L64) | [`Density/RandomTime/RandomTimes`](../PlanarASD/Proofs/Density/RandomTime/RandomTimes.lean#L110) |
| **Lemma 12.9** · Moments of the density at two random times | [`TwoTimesMoments`](../PlanarASD/Statements/Density/RandomTime.lean#L74) | [`Density/RandomTime/RandomTimes`](../PlanarASD/Proofs/Density/RandomTime/RandomTimes.lean#L189) |
| **Lemma 12.9** · Occupation is bounded by the density at two random times | [`TwoTimesOccupation`](../PlanarASD/Statements/Density/RandomTime.lean#L86) | [`Density/RandomTime/TwoTimes`](../PlanarASD/Proofs/Density/RandomTime/TwoTimes.lean#L24) |
| **Proposition 12.10(i)** · Occupation of disks when c is bounded | [`SmallBallsOccupation`](../PlanarASD/Statements/Density/SmallBalls.lean#L59) | [`Density/AssemblySmallBalls`](../PlanarASD/Proofs/Density/AssemblySmallBalls.lean#L162) |
| **Proposition 12.10(ii)** · Small balls when c is bounded | [`SmallBalls`](../PlanarASD/Statements/Density/SmallBalls.lean#L70) | [`Density/AssemblySmallBalls`](../PlanarASD/Proofs/Density/AssemblySmallBalls.lean#L57) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.heat` · Energy identity, bounds 0≤u≤1 and adjoint of the semigroup | §12.1 | [`EvolutionDuality`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L64)<br>[`EvolutionEnergy`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L30)<br>[`EvolutionMaximum`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L50)<br>[`ResolventDuality`](../PlanarASD/Statements/Background/Process/Resolvent.lean#L46)<br>[`ResolventMaximum`](../PlanarASD/Statements/Background/Process/Resolvent.lean#L30) | [`Process/Square/Dual`](../PlanarASD/Proofs/Process/Square/Dual.lean#L82)<br>[`Process/Square/Basics`](../PlanarASD/Proofs/Process/Square/Basics.lean#L36)<br>[`Process/Square/Order`](../PlanarASD/Proofs/Process/Square/Order.lean#L192)<br>[`PDE/Resolvent/Properties`](../PlanarASD/Proofs/PDE/Resolvent/Properties.lean#L245)<br>[`PDE/Resolvent/Properties`](../PlanarASD/Proofs/PDE/Resolvent/Properties.lean#L150) |
| `u.parabolic.holder` · Interior Hölder estimate; the continuous version | §12.1 | [`EvolutionContinuousVersion`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L107)<br>[`EvolutionSmoothing`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L86)<br>[`InteriorHolder`](../PlanarASD/Statements/Background/Process/InteriorHolder.lean#L20) | [`Process/Square/ContinuousVersion`](../PlanarASD/Proofs/Process/Square/ContinuousVersion.lean#L265)<br>[`Process/Square/Regular`](../PlanarASD/Proofs/Process/Square/Regular.lean#L44)<br>[`PDE/Interior/Holder`](../PlanarASD/Proofs/PDE/Interior/Holder.lean#L25) |
| `u.stability` · The semigroup depends continuously on the stream (in Lean the semigroups of a square, and measurable dependence) | §12.1 | [`EvolutionStability`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L96)<br>[`ResolventStability`](../PlanarASD/Statements/Background/Process/Resolvent.lean#L56) | [`Process/Square/Stability`](../PlanarASD/Proofs/Process/Square/Stability.lean#L121)<br>[`PDE/Resolvent/Properties`](../PlanarASD/Proofs/PDE/Resolvent/Properties.lean#L259) |
| `u.unique` · At most one strong Markov family has the generator; exhaustion (in Lean among processes which exist for all times, [V3](differences.md)) | §12.1 | [`DiffusionUnique`](../PlanarASD/Statements/Background/Process/Uniqueness.lean#L16)<br>[`EvolutionComparison`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L56)<br>[`ResolventComparison`](../PlanarASD/Statements/Background/Process/Resolvent.lean#L38) | [`Process/Unique`](../PlanarASD/Proofs/Process/Unique.lean#L106)<br>[`Process/Square/Order`](../PlanarASD/Proofs/Process/Square/Order.lean#L214)<br>[`PDE/Resolvent/Properties`](../PlanarASD/Proofs/PDE/Resolvent/Properties.lean#L192) |
| `u.laplace` · The Laplace transform of the exit time solves an equation | §12.1 | [`ExitLaplace`](../PlanarASD/Statements/Background/Process/DensityAndExit.lean#L54) | [`Process/ExitTransform`](../PlanarASD/Proofs/Process/ExitTransform.lean#L129) |
| `u.chebyshev` · Exit probabilities from the Laplace transform | §12.1 | [`ExitChebyshev`](../PlanarASD/Statements/Background/Process/DensityAndExit.lean#L65) | [`Process/ExitTransform`](../PlanarASD/Proofs/Process/ExitTransform.lean#L163) |
| `u.nash` · The bound of Nash | §12.1 | [`DiffusionDensity`](../PlanarASD/Statements/Background/Process/DensityAndExit.lean#L18)<br>[`EvolutionNash`](../PlanarASD/Statements/Background/Process/Estimates.lean#L64)<br>[`NashInequality`](../PlanarASD/Statements/Background/Process/Estimates.lean#L56) | [`Process/Density/Targets`](../PlanarASD/Proofs/Process/Density/Targets.lean#L107)<br>[`Process/Square/Nash`](../PlanarASD/Proofs/Process/Square/Nash.lean#L222)<br>[`PDE/Resolvent/Nash`](../PlanarASD/Proofs/PDE/Resolvent/Nash.lean#L16) |
| `u.fixed.decay` · Decay of the exit function in one square | Proof of Lemma 12.3 | [`ExitDecayAtCentre`](../PlanarASD/Statements/Background/Process/Estimates.lean#L47)<br>[`ExitEnergyDecay`](../PlanarASD/Statements/Background/Process/Estimates.lean#L36) | [`PDE/Resolvent/DecayAtCentre`](../PlanarASD/Proofs/PDE/Resolvent/DecayAtCentre.lean#L39)<br>[`PDE/Resolvent/Decay`](../PlanarASD/Proofs/PDE/Resolvent/Decay.lean#L124) |
| `u.limit.generator` · The limit has the generator; strong Markov property; no explosion | Proof of Proposition 12.4 | [`KilledGenerator`](../PlanarASD/Statements/Background/Process/KilledProcess.lean#L18)<br>[`PathKernelExists`](../PlanarASD/Statements/Background/Process/PathKernel.lean#L21)<br>[`StrongMarkovOfFeller`](../PlanarASD/Statements/Background/Process/PathKernel.lean#L33)<br>[`TransitionKernelsExist`](../PlanarASD/Statements/Background/Process/TransitionKernels.lean#L21) | [`Process/Whole/Targets`](../PlanarASD/Proofs/Process/Whole/Targets.lean#L45)<br>[`Process/PathKernelExists`](../PlanarASD/Proofs/Process/PathKernelExists.lean#L218)<br>[`Process/StrongMarkov`](../PlanarASD/Proofs/Process/StrongMarkov.lean#L265)<br>[`Process/Whole/Targets`](../PlanarASD/Proofs/Process/Whole/Targets.lean#L41) |
| `u.random.environment` · The environment at an independent random time | §12.1 | [`OccupationSwap`](../PlanarASD/Statements/Background/Process/Covariance.lean#L56)<br>[`RandomEnvironment`](../PlanarASD/Statements/Background/Process/Covariance.lean#L45) | [`Process/Covariance`](../PlanarASD/Proofs/Process/Covariance.lean#L234)<br>[`Process/Environment`](../PlanarASD/Proofs/Process/Environment.lean#L235) |
| `u.mean.start` · The mean over the starting point | Proof of Proposition 12.6 | [`ExitMeanStart`](../PlanarASD/Statements/Density/LargeSquares.lean#L85) | [`Density/MeanStart/MeanStart`](../PlanarASD/Proofs/Density/MeanStart/MeanStart.lean#L124) |
| `u.exit.one` · Exit in the time one when c is bounded | §12.3 | [`BoundedMoments`](../PlanarASD/Statements/Density/RandomTime.lean#L20)<br>[`ExitOne`](../PlanarASD/Statements/Density/RandomTime.lean#L26) | [`Density/RandomTime/Moments`](../PlanarASD/Proofs/Density/RandomTime/Moments.lean#L36)<br>[`Density/AssemblyExit`](../PlanarASD/Proofs/Density/AssemblyExit.lean#L313) |
| `u.resolvent` · The equation and the energy of the density at the k-th time | Proof of Lemma 12.8 | [`KilledTimeResolvent`](../PlanarASD/Statements/Density/RandomTime.lean#L35) | [`Density/RandomTime/KilledTime`](../PlanarASD/Proofs/Density/RandomTime/KilledTime.lean#L197) |
| `u.recursion.a` · The recursion for the L^2 norms | Proof of Lemma 12.8 | [`DensityRecursion`](../PlanarASD/Statements/Density/RandomTime.lean#L50) | [`Density/RandomTime/Recursion`](../PlanarASD/Proofs/Density/RandomTime/Recursion.lean#L185) |
| `u.unit.claims` · Reduction of Proposition 12.10 to ν ≤ 1 and 1/9 ≤ t ≤ 1 | Proof of Proposition 12.10 | [`SmallBallsUnit`](../PlanarASD/Statements/Density/SmallBalls.lean#L49) | [`Density/RandomTime/SmallBalls`](../PlanarASD/Proofs/Density/RandomTime/SmallBalls.lean#L86) |
| `u.fast.rare` · Fast streams are rare, also at the position of the particle | Proof of Proposition 12.10 | [`FastRare`](../PlanarASD/Statements/Density/SmallBalls.lean#L20) | [`Density/RandomTime/Fast`](../PlanarASD/Proofs/Density/RandomTime/Fast.lean#L22) |
| `u.stay` · If the stream is not fast, the particle stays | Proof of Proposition 12.10 | [`SlowStay`](../PlanarASD/Statements/Density/SmallBalls.lean#L34) | [`Density/RandomTime/Slow`](../PlanarASD/Proofs/Density/RandomTime/Slow.lean#L32) |

## Section 13: exit times

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Lemma 13.1** · Exit with a loss | [`ExitCrude`](../PlanarASD/Statements/Exits/Units.lean#L36) | [`Exits/Spread/Crude`](../PlanarASD/Proofs/Exits/Spread/Crude.lean#L90) |
| **Lemma 13.2** · Fluctuations on small squares | [`RelaxSquares`](../PlanarASD/Statements/Exits/Units.lean#L45) | [`Exits/Spread/Relax`](../PlanarASD/Proofs/Exits/Spread/Relax.lean#L77) |
| **Lemma 13.3** · The cost against the square of a function | [`CostTrace`](../PlanarASD/Statements/Exits/Ring.lean#L18) | [`Exits/Rings/Trace`](../PlanarASD/Proofs/Exits/Rings/Trace.lean#L121) |
| **Lemma 13.4** · One ring | [`RingExit`](../PlanarASD/Statements/Exits/Ring.lean#L40) | [`Exits/Rings/OneRing`](../PlanarASD/Proofs/Exits/Rings/OneRing.lean#L969) |
| **Lemma 13.5** · Many nested rings | [`Enclosure`](../PlanarASD/Statements/Exits/Ring.lean#L80)<br>[`EnclosureCrude`](../PlanarASD/Statements/Exits/Ring.lean#L75)<br>[`EnclosureRings`](../PlanarASD/Statements/Exits/Ring.lean#L69) | [`Exits/AssemblyDensity`](../PlanarASD/Proofs/Exits/AssemblyDensity.lean#L24)<br>[`Exits/Crude/Enclosure`](../PlanarASD/Proofs/Exits/Crude/Enclosure.lean#L137)<br>[`Exits/Somewhere/Enclosure`](../PlanarASD/Proofs/Exits/Somewhere/Enclosure.lean#L193) |
| **Lemma 13.6** · A barrier in every square | [`SquareTests`](../PlanarASD/Statements/Exits/Density.lean#L35)<br>[`TestsLarge`](../PlanarASD/Statements/Exits/Density.lean#L30) | [`Exits/AssemblyDensity`](../PlanarASD/Proofs/Exits/AssemblyDensity.lean#L42)<br>[`Exits/Tests/Large`](../PlanarASD/Proofs/Exits/Tests/Large.lean#L170) |
| **Proposition 13.7** · The density at every time | [`DensityDecay`](../PlanarASD/Statements/Exits/Density.lean#L81)<br>[`DensityEveryTime`](../PlanarASD/Statements/Exits/Density.lean#L88) | [`Exits/Deterministic/Decay`](../PlanarASD/Proofs/Exits/Deterministic/Decay.lean#L248)<br>[`Exits/AssemblyDensity`](../PlanarASD/Proofs/Exits/AssemblyDensity.lean#L65) |

Steps and facts without a number:

| Fact | Place | Statement in Lean | Proof in Lean |
|---|---|---|---|
| `u.CCH` · Moments of the coarse-grained inverses in normalized units | §13.1 | [`BandMoments`](../PlanarASD/Statements/Exits/Units.lean#L29) | [`Exits/Spread/Band`](../PlanarASD/Proofs/Exits/Spread/Band.lean#L110) |
| `u.moser.scaled` · Local maximum at the scale ρ | §13.1 | [`LocalMaximumScaled`](../PlanarASD/Statements/Background/Process/Estimates.lean#L24) | [`PDE/Resolvent/LocalMaximumScaled`](../PlanarASD/Proofs/PDE/Resolvent/LocalMaximumScaled.lean#L23) |
| `u.all.fail` · One barrier among many rings | Proof of Lemma 13.5 | [`RingSomewhere`](../PlanarASD/Statements/Exits/Ring.lean#L53) | [`Exits/Somewhere/Rings`](../PlanarASD/Proofs/Exits/Somewhere/Rings.lean#L75) |
| `u.exit.N` · Exit in physical units with any power, uniformly for |y|≤t^{1/z} | Proof of Proposition 3.7 | [`ExitPower`](../PlanarASD/Statements/Exits/Ring.lean#L86) | [`Exits/AssemblyMotionExit`](../PlanarASD/Proofs/Exits/AssemblyMotionExit.lean#L22) |
| `u.tests.small` · Test functions on squares of side less than r^{1-2 ζ} | Proof of Lemma 13.6 | [`TestsSmall`](../PlanarASD/Statements/Exits/Density.lean#L23) | [`Exits/Tests/Small`](../PlanarASD/Proofs/Exits/Tests/Small.lean#L151) |
| `u.halving` · Averages over h and over 2h | Proof of Proposition 13.7 | [`DensityHalving`](../PlanarASD/Statements/Exits/Density.lean#L63) | [`Exits/Decay/Halving`](../PlanarASD/Proofs/Exits/Decay/Halving.lean#L135) |
| `u.long.average` · The bound for the long average | Proof of Proposition 13.7 | [`DensityLongAverage`](../PlanarASD/Statements/Exits/Density.lean#L72) | [`Exits/LongAverage/LongAverage`](../PlanarASD/Proofs/Exits/LongAverage/LongAverage.lean#L187) |
| `u.far` · The particle does not leave the square of side 2 r_n^{-2} | §13.6 | [`FarExit`](../PlanarASD/Statements/Exits/Spreading.lean#L18) | [`Exits/Spread/Far`](../PlanarASD/Proofs/Exits/Spread/Far.lean#L58) |
| `u.mean.density` · The mean of the density by the mean of the square of its norm | §13.6 | [`MeanDensity`](../PlanarASD/Statements/Exits/Spreading.lean#L29) | [`Exits/Spread/MeanDensity`](../PlanarASD/Proofs/Exits/Spread/MeanDensity.lean#L117) |
| `u.mean.norm` · The mean of the square of the norm on the plane | §13.6 | [`MeanNorm`](../PlanarASD/Statements/Exits/Spreading.lean#L39) | [`Exits/Spread/MeanNorm`](../PlanarASD/Proofs/Exits/Spread/MeanNorm.lean#L118) |
| `u.tk` · Small balls at the times t_k | Proof of Proposition 3.7 | [`SpreadAtTimes`](../PlanarASD/Statements/Exits/Spreading.lean#L50) | [`Exits/Spread/Times`](../PlanarASD/Proofs/Exits/Spread/Times.lean#L70) |
| `u.between` · The particle does not move far between two times t_k | Proof of Proposition 3.7 | [`SpreadBetween`](../PlanarASD/Statements/Exits/Spreading.lean#L60) | [`Exits/Spread/Times`](../PlanarASD/Proofs/Exits/Spread/Times.lean#L158) |

## Definitions

| Object | Place | In Lean |
|---|---|---|
| `d.generator` · The generator of the particle | Definition 12.1 | [`GeneratorTimeForm`](../PlanarASD/Statements/Background/Process/KilledProcess.lean#L27), [`HasGenerator`](../PlanarASD/Defs/Particle.lean#L51) |
| `x.Hs` · The square Q, Q(a), solutions, seminorms and norms H^s on squares and intervals | §9 | [`innerSquare`](../PlanarASD/Defs/Narrow.lean#L21) |
| `x.narrow.hyp` · The two hypotheses of Proposition 9.2 on the stream | Proposition 9.2 | [`HasFewLongLevels`](../PlanarASD/Defs/Narrow.lean#L33) |
| `x.accessible` · Joined points, w=c_1 a^γ, accessible squares | §10.1 | [`IsAccessible`](../PlanarASD/Defs/Counting.lean#L48) |
| `x.scales` · The scales L, Θ_L, w, τ in terms of a and ω | §10.1 | [`ScalesOrder`](../PlanarASD/Statements/Insertion/Stable.lean#L18), [`saddleGap`](../PlanarASD/Defs/Scales.lean#L26), [`siteRadii`](../PlanarASD/Defs/Scales.lean#L23), [`siteScale`](../PlanarASD/Defs/Scales.lean#L20) |
| `x.separates` · A compact set separates two subsets of a rectangle | §10.2 | [`Separates`](../PlanarASD/Defs/Separation.lean#L36) |
| `x.shore` · The sets K_v, G_v and Γ_v of a function on a rectangle | Proof of Lemma 10.2 | [`ShoreSets`](../PlanarASD/Statements/Insertion/Shores.lean#L36) |
| `x.tilde` · The convention from Section 10.3 on: ψ is the stream with only the long shells centered | §10.3 | [`EveryTilde`](../PlanarASD/Defs/Sites.lean#L59) |
| `x.stable` · The annulus A_S, the net Λ_S, saddle heights, stable squares | §10.3 | [`IsStableAt`](../PlanarASD/Defs/Scales.lean#L56) |
| `x.separated` · Connected families and separated squares | §10.3 | [`IsSeparatedFamily`](../PlanarASD/Defs/Scales.lean#L37) |
| `x.typical` · The rescaled stream f_{y,R}, the replaced field Y_{y,R}, typical radii | §10.4 | [`IsTypical`](../PlanarASD/Defs/Sites.lean#L115) |
| `x.points` · The finite set Z on the circle of radius two, and the constants of Lemma 10.5 | §10.4 | [`CircleNet`](../PlanarASD/Statements/Insertion/Typical.lean#L87), [`SiteData`](../PlanarASD/Defs/Sites.lean#L83) |
| `x.pattern` · The sets of patterns P_r and P_r^κ, ι=1/27, the normal variable Z | §10.5 | [`patternCore`](../PlanarASD/Defs/Sites.lean#L141) |
| `x.site` · The length L_1, sites and ready sites | §10.6 | [`IsReady`](../PlanarASD/Defs/Sites.lean#L245) |
| `x.few` · The number N(b) of accessible squares and the threshold m | §10.6 | [`accessibleIn`](../PlanarASD/Defs/Sites.lean#L192) |
| `x.lists` · Lists of k sites and the events I_i and O_i | Proof of Lemma 10.8 | [`ShowsSites`](../PlanarASD/Defs/Sites.lean#L260) |
| `x.new.stream` · The new noise, the new stream and the rescaled fields g_j | Proof of Lemma 10.8 | [`newLocal`](../PlanarASD/Defs/Sites.lean#L268) |
| `x.exceptional` · The exceptional heights of a stream | Proof of Proposition 10.1 | [`ReadySite`](../PlanarASD/Statements/Insertion/Sites.lean#L125) |
| `x.carried.fn` · There is a carried function | §10.7 | [`HasCarried`](../PlanarASD/Defs/Carried.lean#L31) |
| `x.ringsol` · The ring Λ, the solution u[ψ], its energy κ and the normalized energy measure m | §11.1 | [`IsRingSolution`](../PlanarASD/Defs/CellsRing.lean#L24), [`RingSolution`](../PlanarASD/Statements/Borderline/Solution.lean#L19) |
| `x.T` · The annulus W, points separated at a depth, the sets T_n | §11.1 | [`unseparated`](../PlanarASD/Defs/CellsRing.lean#L53) |
| `x.cell.norm` · The exponent σ=(1+γ)/4, the means Π_i and the seminorm of cell means | §11.2 | [`cellNorm`](../PlanarASD/Defs/CellsRing.lean#L62) |
| `x.cells` · Cells of depth j, the added function H_Q, the squares B_{Q,k} and V_Q | §11.3 | [`IsRingShape`](../PlanarASD/Defs/CellsRing.lean#L76), [`ringBump`](../PlanarASD/Defs/CellsRing.lean#L86) |
| `x.local.bounds` · The local bounds for the coarse-grained inverses in a ring | §11.3 | [`HasCellBounds`](../PlanarASD/Defs/CellsRing.lean#L99) |
| `x.good` · Good cells | §11.4 | [`GoodCellEvent`](../PlanarASD/Statements/Borderline/Depth.lean#L45), [`IsGoodCell`](../PlanarASD/Defs/CellsRing.lean#L120) |
| `x.streams` · The classes S_{M,β} and S; almost every stream belongs to S | §12.1 | [`IsSublinear`](../PlanarASD/Defs/Evolution.lean#L23), [`StreamSublinear`](../PlanarASD/Statements/Density/Diffusion.lean#L19), [`SublinearMeasurable`](../PlanarASD/Statements/Background/Process/Uniqueness.lean#L21) |
| `x.semigroup` · The form and the semigroup of the equation in a square | §12.1 | [`EvolutionContinuous`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L40), [`EvolutionExists`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L17), [`EvolutionResolvent`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L73), [`EvolutionUnique`](../PlanarASD/Statements/Background/Process/SquareSemigroup.lean#L23), [`IsEvolution`](../PlanarASD/Defs/Evolution.lean#L31), [`ResolventExists`](../PlanarASD/Statements/Background/Process/Resolvent.lean#L17), [`ResolventUnique`](../PlanarASD/Statements/Background/Process/Resolvent.lean#L23) |
| `x.process` · Processes that may explode, exit times | §12.1 | [`exitTime`](../PlanarASD/Defs/Exit.lean#L22) |
| `x.short.stream` · The sum of the shells up to l | §12.2 | [`IsSplitBound`](../PlanarASD/Defs/LocalConstants.lean#L54) |
| `x.moment.hyp` · The common hypothesis (12.13) of Section 12.2 | Proposition 12.6 | [`HasInverseMoments`](../PlanarASD/Defs/LocalConstants.lean#L34) |
| `x.exit.setup` · The solution w for the exit from a large square, the energies E(ρ), the constant A | §12.2 | [`ExitEquation`](../PlanarASD/Statements/Density/LargeSquares.lean#L50), [`IsLocalConstant`](../PlanarASD/Defs/LocalConstants.lean#L62) |
| `x.random.time` · The random time θ and the density g | §12.3 | [`timeLaw`](../PlanarASD/Defs/RandomTime.lean#L27) |
| `x.two.times` · Two random times and the density h | §12.3 | [`timeDensity`](../PlanarASD/Defs/RandomTime.lean#L32) |
| `x.fast` · Fast streams, δ=γ/8 | Proof of Proposition 12.10 | [`FastRare`](../PlanarASD/Statements/Density/SmallBalls.lean#L20) |
| `x.units` · Normalized units: σ, the range of ν, H, T_l, and the meaning of "for all small r" | §13.1 | [`timeGap`](../PlanarASD/Defs/Units.lean#L18) |
| `x.scale.n` · Physical units: r_*, ψ^(n), ν_n, r_n, H_n | §13.1 | [`StreamRebase`](../PlanarASD/Statements/Exits/Units.lean#L20), [`unitScale`](../PlanarASD/Defs/Units.lean#L31) |
| `x.W` · The energy W(A) | §13.2 | [`exitEnergy`](../PlanarASD/Defs/LocalConstants.lean#L69) |
| `x.times` · The times t_k | Proof of Proposition 3.7 | [`spreadTimes`](../PlanarASD/Defs/RandomTime.lean#L50) |
| `x.stream` · Kernel φ, measure μ, white noises W_l, stream function ψ, probability P | §1.1 | [`FieldExists`](../PlanarASD/Statements/Background/Gauss/Field.lean#L34), [`FieldLaw`](../PlanarASD/Statements/Background/Gauss/Field.lean#L81), [`IsonormalExists`](../PlanarASD/Statements/Background/Gauss/Noise.lean#L18), [`NoiseCombine`](../PlanarASD/Statements/Background/Gauss/Noise.lean#L28), [`StreamExists`](../PlanarASD/Statements/Field/Shells.lean#L20), [`StreamGammaLimit`](../PlanarASD/Statements/Background/Gauss/Field.lean#L69) |
| `x.SDE` · The equation of motion (1.1), for smooth streams | §1.1 | [`DiffusionSmooth`](../PlanarASD/Statements/Background/Process/Covariance.lean#L66) |
| `x.operator` · The rotation J, the operator L_ν and its weak solutions | §1.1 | [`IsWeakSolution`](../PlanarASD/Defs/Sobolev.lean#L43) |
| `x.particle` · The particle: the laws P^{ψ,x} for a fixed stream | §1.1 | [`IsDiffusion`](../PlanarASD/Defs/Particle.lean#L60) |
| `x.cross` · Paths, crossings of an annulus, the events A_z(r,R;b), p_n(b) and p_n | §1.2 | [`crossProb`](../PlanarASD/Defs/Annulus.lean#L21), [`crossing`](../PlanarASD/Defs/Crossing.lean#L19), [`crossingAt`](../PlanarASD/Defs/Annulus.lean#L15) |
| `x.contour` · Contour lines; box dimension | §1.2 | [`IsContour`](../PlanarASD/Defs/Contour.lean#L17) |
| `x.CC` · Coarse-grained inverse C_ν(S) and the coefficient c(ν) | §1.3 | [`coarseInv`](../PlanarASD/Defs/Inverse.lean#L26) |
| `x.exponents` · The numbers α, D, F, F_+ of a given γ | Theorem A | [`IsCrossingExponent`](../PlanarASD/Defs/Crossing.lean#L43), [`excess`](../PlanarASD/Defs/Crossing.lean#L49) |
| `x.z` · The exponent z | §1.4 | [`walkExponent`](../PlanarASD/Defs/Parameters.lean#L17) |
| `x.mesh` · Mesh squares, z_Q, the events I_Q(h), ω_Q, the count N_r(S,h) | §3.1 | [`HasArms`](../PlanarASD/Defs/Counting.lean#L31), [`armCount`](../PlanarASD/Defs/Counting.lean#L42), [`meshSquare`](../PlanarASD/Defs/Square.lean#L31), [`roughness`](../PlanarASD/Defs/Counting.lean#L36) |
| `x.cost` · The squares Q_0 and 3Q_0, the cost E_ν(V,q) | §3.1 | [`IsBarrierPair`](../PlanarASD/Defs/Cost.lean#L30), [`costDensity`](../PlanarASD/Defs/Cost.lean#L20) |
| `x.ring` · The ring event R | §3.1 | [`ringEvent`](../PlanarASD/Defs/Cost.lean#L24) |
| `x.carried` · The pseudometric d_ψ; functions carried by the contours | §3.1 | [`IsCarried`](../PlanarASD/Defs/Carried.lean#L20), [`contourDist`](../PlanarASD/Defs/Carried.lean#L16) |
| `x.shells` · A_0, the shells ψ_l, the field ψ̃ | §4.1 | [`partKernel`](../PlanarASD/Defs/Shells.lean#L23), [`shells`](../PlanarASD/Defs/Shells.lean#L28), [`tildeKernel`](../PlanarASD/Defs/Shells.lean#L19) |
| `x.noise` · Physical points, the space H of shifts and its norm, W(h), the Gaussian space, shifts of the noise | §4.1 | [`noiseShift`](../PlanarASD/Defs/Noise.lean#L19), [`physicalPoint`](../PlanarASD/Defs/Shells.lean#L16) |
| `x.sobolev` · The norms of Ḣ^s and H^s in the plane | §4.2 | [`SobolevTools`](../PlanarASD/Statements/Field/Stream.lean#L76), [`homSobolevSq`](../PlanarASD/Defs/SobolevNorm.lean#L22) |
| `x.spaces` · The spaces G_z(K), measurability with respect to them, Cov, Hilbert–Schmidt norm, ρ | §4.3 | [`IncrementEvents`](../PlanarASD/Statements/Field/Stream.lean#L60), [`incSpace`](../PlanarASD/Defs/Shells.lean#L36), [`pathSigma`](../PlanarASD/Defs/Noise.lean#L22) |
| `x.partition` · Means (g)_S, the partitions D_j(S), the projections Π_j | §5.3 | [`cell`](../PlanarASD/Defs/Cells.lean#L19), [`cellMean`](../PlanarASD/Defs/Cells.lean#L24) |
| `x.hs.square` · The norm of H^s(S), 0≤s<1, S a square | §5.3 | [`MemHs`](../PlanarASD/Defs/SquareNorms.lean#L29), [`horizontalEnergy`](../PlanarASD/Defs/SquareNorms.lean#L37), [`hsNormSq`](../PlanarASD/Defs/SquareNorms.lean#L24), [`hsSeminormSq`](../PlanarASD/Defs/SquareNorms.lean#L20), [`lineSeminormSq`](../PlanarASD/Defs/SquareNorms.lean#L33), [`sideInterval`](../PlanarASD/Defs/SquareNorms.lean#L45), [`verticalEnergy`](../PlanarASD/Defs/SquareNorms.lean#L41) |
| `x.BK` · Solutions with a source; the numbers B_ν(S) and K_ν(S) | §5.3 | [`cellSumB`](../PlanarASD/Defs/Cells.lean#L39), [`cellSumK`](../PlanarASD/Defs/Cells.lean#L43), [`coarseNorm`](../PlanarASD/Defs/Cells.lean#L29), [`scaleWeight`](../PlanarASD/Defs/Cells.lean#L34) |
| `x.threshold` · The threshold T(g;E,E′) | §6.3 | [`threshold`](../PlanarASD/Defs/Separation.lean#L46) |
| `x.Xj` · The norms X_j of the stream on the annuli K(3^(j-1),3^j) | §6.6 | [`annulusNorm`](../PlanarASD/Defs/Layers.lean#L34) |
| `x.istar` · The larger events I*_Q(h) and the count N*_r(S,h) | §7.1 | [`HasArms`](../PlanarASD/Defs/Counting.lean#L31) |
| `x.trees` · The set T_m of trees | §7.3 | [`treeWeight`](../PlanarASD/Defs/Groups.lean#L20) |
| `x.flood` · The sets K_h, U_h, Γ_h of a stream that is low inside and high outside | §8.1 | [`FloodSets`](../PlanarASD/Statements/Barrier/Flood.lean#L20) |
| `x.P` · The function P | §8.1 | [`floodHeight`](../PlanarASD/Defs/Flood.lean#L45) |
| `x.barrier` · The number m, the functions P, P_r, V and the field q on the ring event | §8.2 | [`trialQ`](../PlanarASD/Defs/Trial.lean#L39), [`trialV`](../PlanarASD/Defs/Trial.lean#L35) |

## Background

Facts which the paper takes for granted. They are proved in Lean too, from Mathlib and the two libraries CoarseGraining and MarkovProcess.

| Statement in Lean | Proof in Lean |
|---|---|
| [`BoxDimension`](../PlanarASD/Statements/Background/Topology/Contours.lean#L49) | [`Topology/BoxDimension`](../PlanarASD/Proofs/Topology/BoxDimension.lean#L388) |
| [`CoarseInvChar`](../PlanarASD/Statements/Background/PDE/Response.lean#L40) | [`PDE/Spaces/Response`](../PlanarASD/Proofs/PDE/Spaces/Response.lean#L402) |
| [`CoarseInvForm`](../PlanarASD/Statements/Background/PDE/Response.lean#L29) | [`PDE/Spaces/Response`](../PlanarASD/Proofs/PDE/Spaces/Response.lean#L381) |
| [`ConnectedFamilies`](../PlanarASD/Statements/Background/Topology/Families.lean#L21) | [`Topology/MeshFamilies`](../PlanarASD/Proofs/Topology/MeshFamilies.lean#L38) |
| [`ConstantSkew`](../PlanarASD/Statements/Background/PDE/Spaces.lean#L61) | [`PDE/Spaces/Skew`](../PlanarASD/Proofs/PDE/Spaces/Skew.lean#L331) |
| [`ContourDistance`](../PlanarASD/Statements/Background/Topology/Contours.lean#L22) | [`Topology/ContourDistance`](../PlanarASD/Proofs/Topology/ContourDistance.lean#L65) |
| [`CrossingPart`](../PlanarASD/Statements/Background/Topology/Separation.lean#L67) | [`Topology/Visits`](../PlanarASD/Proofs/Topology/Visits.lean#L49) |
| [`CurlFreePotential`](../PlanarASD/Statements/Background/PDE/Regularity.lean#L49) | [`PDE/Smooth/Potential`](../PlanarASD/Proofs/PDE/Smooth/Potential.lean#L50) |
| [`DualPotential`](../PlanarASD/Statements/Background/PDE/Equations.lean#L43) | [`PDE/Spaces/Dual`](../PlanarASD/Proofs/PDE/Spaces/Dual.lean#L270) |
| [`EntranceCut`](../PlanarASD/Statements/Background/Topology/Separation.lean#L58) | [`Topology/Visits`](../PlanarASD/Proofs/Topology/Visits.lean#L93) |
| [`ExteriorConnected`](../PlanarASD/Statements/Background/Topology/Families.lean#L41) | [`Topology/SeparationProofs`](../PlanarASD/Proofs/Topology/SeparationProofs.lean#L95) |
| [`FinitelyManyComponents`](../PlanarASD/Statements/Background/Topology/Contours.lean#L43) | [`Topology/DeepComponents`](../PlanarASD/Proofs/Topology/DeepComponents.lean#L59) |
| [`H10Extend`](../PlanarASD/Statements/Background/PDE/Spaces.lean#L28) | [`PDE/Spaces/Facts`](../PlanarASD/Proofs/PDE/Spaces/Facts.lean#L23) |
| [`H10MeanGrad`](../PlanarASD/Statements/Background/PDE/Spaces.lean#L56) | [`PDE/Spaces/Skew`](../PlanarASD/Proofs/PDE/Spaces/Skew.lean#L327) |
| [`H1Cutoff`](../PlanarASD/Statements/Background/PDE/Spaces.lean#L34) | [`PDE/Spaces/Facts`](../PlanarASD/Proofs/PDE/Spaces/Facts.lean#L27) |
| [`H1Restrict`](../PlanarASD/Statements/Background/PDE/Spaces.lean#L23) | [`PDE/Spaces/Facts`](../PlanarASD/Proofs/PDE/Spaces/Facts.lean#L19) |
| [`H1Slices`](../PlanarASD/Statements/Background/PDE/Means.lean#L33) | [`PDE/Means/H1Slices`](../PlanarASD/Proofs/PDE/Means/H1Slices.lean#L210) |
| [`H1ToHs`](../PlanarASD/Statements/Background/PDE/Means.lean#L64) | [`PDE/Means/LinesToSquare`](../PlanarASD/Proofs/PDE/Means/LinesToSquare.lean#L466) |
| [`InteriorModulus`](../PlanarASD/Statements/Background/PDE/Regularity.lean#L20) | [`PDE/Regularity/Modulus`](../PlanarASD/Proofs/PDE/Regularity/Modulus.lean#L377) |
| [`InteriorSmooth`](../PlanarASD/Statements/Background/PDE/Regularity.lean#L41) | [`PDE/Smooth/Interior`](../PlanarASD/Proofs/PDE/Smooth/Interior.lean#L246) |
| [`LipschitzPaths`](../PlanarASD/Statements/Background/Topology/Paths.lean#L35) | [`Topology/LipschitzPaths`](../PlanarASD/Proofs/Topology/LipschitzPaths.lean#L234) |
| [`MollifyHolder`](../PlanarASD/Statements/Background/PDE/Analysis.lean#L29) | [`PDE/Smooth/Mollify`](../PlanarASD/Proofs/PDE/Smooth/Mollify.lean#L63) |
| [`PathNets`](../PlanarASD/Statements/Background/Topology/Paths.lean#L27) | [`Topology/ShortPaths`](../PlanarASD/Proofs/Topology/ShortPaths.lean#L280) |
| [`Poincare`](../PlanarASD/Statements/Background/PDE/Spaces.lean#L47) | [`PDE/Spaces/Facts`](../PlanarASD/Proofs/PDE/Spaces/Facts.lean#L35) |
| [`PositivePart`](../PlanarASD/Statements/Background/PDE/Spaces.lean#L40) | [`PDE/Spaces/Facts`](../PlanarASD/Proofs/PDE/Spaces/Facts.lean#L31) |
| [`ProjectionInterval`](../PlanarASD/Statements/Background/Topology/Paths.lean#L45) | [`Topology/Thresholds`](../PlanarASD/Proofs/Topology/Thresholds.lean#L132) |
| [`ResponseAttained`](../PlanarASD/Statements/Background/PDE/Response.lean#L19) | [`PDE/Spaces/Response`](../PlanarASD/Proofs/PDE/Spaces/Response.lean#L372) |
| [`ResponseContinuous`](../PlanarASD/Statements/Background/PDE/Response.lean#L53) | [`PDE/Spaces/Response`](../PlanarASD/Proofs/PDE/Spaces/Response.lean#L432) |
| [`ResponseMeasurable`](../PlanarASD/Statements/Background/PDE/Response.lean#L63) | [`PDE/Spaces/Response`](../PlanarASD/Proofs/PDE/Spaces/Response.lean#L440) |
| [`SeparatedFamilies`](../PlanarASD/Statements/Background/Topology/Families.lean#L27) | [`Topology/MeshFamilies`](../PlanarASD/Proofs/Topology/MeshFamilies.lean#L54) |
| [`ShortPaths`](../PlanarASD/Statements/Background/Topology/Paths.lean#L18) | [`Topology/ShortPaths`](../PlanarASD/Proofs/Topology/ShortPaths.lean#L182) |
| [`SkewParts`](../PlanarASD/Statements/Background/PDE/Spaces.lean#L66) | [`PDE/Spaces/Skew`](../PlanarASD/Proofs/PDE/Spaces/Skew.lean#L335) |
| [`SolutionStability`](../PlanarASD/Statements/Background/PDE/Equations.lean#L33) | [`PDE/Spaces/Equations`](../PlanarASD/Proofs/PDE/Spaces/Equations.lean#L113) |
| [`WeakGradUnique`](../PlanarASD/Statements/Background/PDE/Spaces.lean#L18) | [`PDE/Spaces/Facts`](../PlanarASD/Proofs/PDE/Spaces/Facts.lean#L15) |
| [`WeakMaximum`](../PlanarASD/Statements/Background/PDE/Equations.lean#L55) | [`PDE/Spaces/Equations`](../PlanarASD/Proofs/PDE/Spaces/Equations.lean#L172) |
| [`WeakMaximumPrinciple`](../PlanarASD/Statements/Background/Topology/Families.lean#L33) | [`Topology/MaximumPrinciple`](../PlanarASD/Proofs/Topology/MaximumPrinciple.lean#L173) |
