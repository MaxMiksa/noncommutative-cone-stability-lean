# Stability on Noncommutative Positive Cones

[![Lean verification](https://github.com/MaxMiksa/noncommutative-cone-stability-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/MaxMiksa/noncommutative-cone-stability-lean/actions/workflows/ci.yml)

Zheyuan Kong · Lean 4.19.0 · Mathlib v4.19.0

## Scope and coverage boundary

The two-dimensional bounds, noncommutative lower bound (also without a unit), rigidity results, incidence constructions, exterior projections and sequence-space counterexample are unconditional. The real infimum is used for lower bounds only with a feasibility proof. The extended coefficient assigns infinite cost to an empty feasible set.

The two by two upper bound is **4451/3353**. A simultaneous linear fit on pure rays gives **1.3132**, with the defect still measured on the full cone. In the diagonal case the first order with coefficient above one is either four or five. Order four lies in [1, 4/3]. The stronger upper bound of 7997/6000 is conditional on the explicitly stated window cover; this library does not certify that cover. Order five lies in [800437/799904, 173/105]. Its lower bound uses a six-ray relation and a piecewise linear background. Integer slope tests, pairwise separation and the complete subdivision certificate are verified by the kernel. Intersecting families give lower bounds of 739099/681125 and 1801297/1605875 in orders six and seven.

Orthogonal simplices yield strictly increasing witness values at orders 4, 8, 16, 32, 64 and 128. The first exceeds 1.161030 in every order at least four. The last gives the exact lower bound (1 + sqrt(2))/2 for every order at least 128. This does not assert strict increase of the optimal constants. For exterior powers of even degree r at least four with m at least four times r, the complementary certificate ceiling is 3 - 2r/m. This is an obstruction for homogeneous defect-one functions of the norm and joint statistics, not an upper bound on the unrestricted cone constant.

For every positive matrix order the four strict bounds are **unconditional**: 16.387098740 for the self-adjoint space, 27.643314 for the positive cone, 52.637976 for signed effects, and 78.387610 for states. [SharpBounds](NoncommutativeConeStability/SharpBounds.lean) gives feasible bounds and strict inequalities for the infima, including extended coefficients. Both the state formulation and approximation by density matrices are proved. The diagonal and matrix constants have limits at least three and strictly below 27.643314.

For complex matrices, [TracialDual](NoncommutativeConeStability/TracialDual.lean) supplies the dual isometry and the constant tower. The trace norm, spectral formulas, minimization and directional derivative are proved here. [Ramanujan](NoncommutativeConeStability/Ramanujan.lean) supplies the graph families for all four estimates. Independent finite-depth arguments give bounds of 17, 34, 69 and 82 up to matrix orders 511, 160529, 443 and 724 respectively.

For arbitrary algebras, [SharpBounds](NoncommutativeConeStability/SharpBounds.lean) uses supported dual isometries, tracial reduction and regular trace layers. The cone estimate in [SkewTower](NoncommutativeConeStability/SkewTower.lean) also uses local Jordan decompositions, truncation convergence and order preservation. The state theorem requires a nontrivial unital algebra. No additional graph hypotheses occur.

## Proof architecture

![Proof architecture](docs/proof-architecture.svg)

Finite relations yield approximation by linear maps. The lower constructions use perturbed chords in the Bloch ball, a positive retract onto two by two matrices, and intersecting block families. Exterior projections give a fixed-basis obstruction even after adding arbitrary homogeneous diagonal functions. The dimension-free argument uses a discrete Cayley transform estimate for the signed square root with coefficient 4 divided by the square root of 3. A centered potential, flow separation and binary grouping then control errors at all dyadic degrees starting at four.

The graph construction starts from the complete bipartite graph of degree d and doubles both sides at every lift. At stage m each side has size d times two to the power m. The uniform average of signed adjacency characteristic polynomials is the matching polynomial. Upper half-plane stability proves real-rootedness for biased mixtures; deletion estimates bound the largest matching root. Binary interlacing selection then yields a signing with a one-sided Rayleigh bound. The bipartition reverses the quadratic form and gives the two-sided estimate away from the two trivial modes. Vertex signs are what the signed-effect proof uses. Separately, Hall's theorem gives an edge partition into d perfect matchings, also for regular bipartite multigraphs.

## Reproduce the verification

With the pinned toolchain and Mathlib cache available:

```sh
lake exe cache get && lake build && lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks 207 principal declarations individually. Auxiliary lemmas are checked when building the modules.

### Offline verification

Use the pinned compiler with a local source checkout and matching compiled dependencies. No package update is required. Set `LEAN_PATH` to a fresh build directory followed by the Mathlib and dependency `.lake/build/lib/lean` directories, using the platform path separator. Keep the original cache read-only.

If the cache lacks some of the following modules, first mirror the cached `Mathlib` object tree into the build directory. Compile only the missing entries from the Mathlib checkout, in the order below. From the checkout root, use `lean -o <output> <source>`, replacing dots in the module name by directory separators and adding the respective `.olean` and `.lean` suffixes. Create the output parent directories first. Do not overwrite cached objects.

```text
Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
Mathlib.Analysis.Normed.Lp.lpSpace
Mathlib.Analysis.InnerProductSpace.l2Space
```

From the library root, compile the following modules by the same procedure, prefixing each name with `NoncommutativeConeStability.`:

```text
Base
Center
Factor
MatchingDeletion
PanelMasks
RetractSquare
Singular
Axis
Bridges
Constants
Effects
FiveRays
Incidence
Relations
Signing
SkewSeparation
SkewTowerTransfer
Spectral
MatchingRatio
PanelOverlap
SequenceSpace
EnvelopeMass
EnvelopeSpectral
RetractFrame
RetractOrder
Samples
Projections
Chart
IncidenceLeaves
SpikeFour
SpikeRays
Diagonal
Splitting
Barrier
Interlace
Pencil
Rayleigh
Resolvent
Cayley
Tracial
Matching
Averages
AxisModel
ChordsData
SimplexClifford
SimplexClip
SpinCore
WedgeFlat
IncidencePairs
IncidenceScales
SpikeBackground
CycleExcess
CycleTrees
Outer
Perturbation
Rigidity
Trees
EffectTrees
Transport
WeightedLoad
Contraction
SharpRoot
MatchedCost
ChordsClip
ChordsCross
ChordsFaces
SimplexFrame
SpinBounds
SpinFrame
TriangleClip
WedgeCancel
WedgeHodge
Hitting
IncidenceTail
SpikeExtension
SpikePanels
CycleMerge
Refinements
Separation
RigidityGeometry
RigiditySymmetry
RigidityTetrahedra
CliffordMatrix
FiniteDepth
RetractSection
SimplexMaps
Signed
TripleTree
ConeTransport
Expanders
Expectation
TracialSpace
MatchedPair
ChordsValues
SpinFaces
SpinGram
SimplexTriangle
WedgeBasis
HittingCost
SpikeFive
PanelBridge
SpikeSubdivision
CycleAverage
RigidityCycle
CliffordMaps
RetractCompression
SimplexCone
SimplexProjection
Capacity
Shift
State
Selection
UniformSigns
SkewRoot
TracialPower
EnvelopeBisector
EnvelopeCommon
MatchedAverage
PairingCost
ChordsDefect
ChordsRays
Opposite
SpinLaws
SimplexDefect
WedgeAlgebra
HittingBalance
SpikeRigidity
PanelData
SpikeBoxes
CycleFive
RigidityWeights
Clifford
Retract
SimplexCertificates
SimplexGeometry
SimplexOpposite
PortBudgets
ReverseRoot
SkewCriterion
SkewGap
FactorGraph
LiftGraph
SixLeaves
Density
Dyadic
Margins
Results
TripleVertex
Supply
TracialFormula
TracialLayer
EnvelopeMoments
EnvelopeLeaf
PairingLeaf
ChordsLimit
SpinGeometry
TriangleBase
WedgeEntries
WedgeJoint
HittingIntegral
HittingRegular
PanelSlopes
CycleFourTrees
RigidityLimits
CliffordGeometry
SimplexTable
SimplexValues
SkewTowerLayer
BalancedPorts
FactorSpectrum
Lift
Vertex
Budgets
Extended
FiniteDepthReal
IncidenceMatrix
Matched
TriplePorts
TracialDual
EnvelopeAverage
PairingAverage
ChordsScaled
TriangleValues
WedgeSlice
PanelRows0
PanelRows100
PanelRows150
PanelRows200
PanelRows250
PanelRows300
PanelRows50
CycleNear
RigidityChord
CliffordRays
SimplexLevels
SimplexFamily
LiftSimple
Translation
UniformState
SmallState
IncidenceCorner
PairingMass
Skew
Envelope
Chords
TriangleBarrier
WedgeExterior
PanelAssembly
CycleCosts
Ramanujan
UniformSigned
IncidenceResults
Pairing
EnvelopeTrees
ChordValue
TriangleDefect
FlagBudget
FlagCore
WedgeFin
PanelCode
CycleLong
PortTransfer
Triple
FiniteDepthMatrix
TraceBounds
Frontiers
HittingBounds
HittingCyclic
HittingWeighted
IncidenceField
IncidenceProjective
IncidenceTriple
MatrixBounds
SpikeBounds
EnvelopePure
FlagFrame
FlagPair
WedgeRange
PanelCorners
PanelTree
CyclePlan
PortCone
PortSigned
FiniteDepthShared
IncidenceExamples
Probe
AllOrders
CycleBounds
EnvelopeNearPure
WedgeCorner
PanelCell0
PanelCell1
PanelCell2
PanelCell3
PanelCell4
PanelCell5
PanelCell6
PanelCell7
PanelCell8
CycleThirds
Offset
PortInterval
SkewPrice
IncidenceFit
FlagTests
ProbeDistance
EnvelopeMatrix
SimplexFour
SimplexLower
SpinDistance
PanelRoots
CycleSmall
Packets
FlagSigns
ProbeExamples
SimplexLeaves
SpinWitness
CycleCover
IntervalBound
FlagLeaves
ExteriorDistance
SimplexDistance
SpinResults
CycleMiddle
SharpBounds
SkewTowerOrder
FlagSupport
SimplexBasis
CycleTransport
SkewTower
FlagRigid
SimplexResults
CycleFaces
SkewTowerMatrix
FlagAxes
CycleResults
FlagEscape
Flag
FlagGeometry
FlagRankOne
FlagSix
FlagComplex
FlagCAR
FlagProduct
FlagProjection
CutAxes
FlagSector
CutAction
FlagAvoid
CutGeometry
FlagSelection
CutSplit
FlagChain
CutBalance
FlagPaired
FlagCeiling
```

Compile `NoncommutativeConeStability.lean` into the build directory last. Run `lean Audit.lean` with the same environment. Check that all printed dependency lists match the names in order and use only `propext`, `Classical.choice` and `Quot.sound`. This dependency check does not discharge the hypotheses of a theorem.

## Results and declarations

| Result | Declaration | File |
|---|---|---|
| Bounds on ratios | `ConeStability.ratioBounds` | [Margins.lean:17](NoncommutativeConeStability/Margins.lean#L17) |
| Weighted relations | `ConeStability.relationCriterion` | [Relations.lean:55](NoncommutativeConeStability/Relations.lean#L55) |
| Diagonal plane | `ConeStability.Diagonal.exactTwo` | [Diagonal.lean:274](NoncommutativeConeStability/Diagonal.lean#L274) |
| Matrix bounds and strict gaps | `ConeStability.orderTwo` | [Results.lean:42](NoncommutativeConeStability/Results.lean#L42) |
| Order three | `ConeStability.orderThree` | [Results.lean:49](NoncommutativeConeStability/Results.lean#L49) |
| Order four | `ConeStability.orderFour` | [Results.lean:58](NoncommutativeConeStability/Results.lean#L58) |
| Full-cone witness | `ConeStability.FiveRays.Bloch.matrix_witness` | [Chart.lean:504](NoncommutativeConeStability/Chart.lean#L504) |
| One-sided scaling | `ConeStability.Two.Axis.ordered` | [Samples.lean:98](NoncommutativeConeStability/Samples.lean#L98) |
| Finite density bounds | `ConeStability.Effects.finite_density_bounds` | [Density.lean:308](NoncommutativeConeStability/Density.lean#L308) |
| Two bridges | `ConeStability.bridges` | [Results.lean:75](NoncommutativeConeStability/Results.lean#L75) |
| Projection lattice | `ConeStability.traceBridge` | [Extended.lean:85](NoncommutativeConeStability/Extended.lean#L85) |
| Extended coefficients | `ConeStability.fourBounds` | [Extended.lean:106](NoncommutativeConeStability/Extended.lean#L106) |
| Complex signed approximation | `ConeStability.complexSigned` | [Extended.lean:51](NoncommutativeConeStability/Extended.lean#L51) |
| Orthogonal obstruction | `ConeStability.Projections.no_projection_bound` | [Projections.lean:169](NoncommutativeConeStability/Projections.lean#L169) |
| Radial comparison | `ConeStability.Effects.ray_cross` | [Effects.lean:89](NoncommutativeConeStability/Effects.lean#L89) |
| Signed roots | `ConeStability.Center.Spectral.signedSquareRoot` | [Spectral.lean:296](NoncommutativeConeStability/Spectral.lean#L296) |
| Divergence | `ConeStability.Center.exactDivergence` | [Center.lean:539](NoncommutativeConeStability/Center.lean#L539) |
| Homogeneous compression | `ConeStability.compression` | [Results.lean:88](NoncommutativeConeStability/Results.lean#L88) |
| Signed compression | `ConeStability.Effects.nonunitalSignedCompression` | [Shift.lean:373](NoncommutativeConeStability/Shift.lean#L373) |
| State approximation | `ConeStability.Effects.general_state` | [State.lean:598](NoncommutativeConeStability/State.lean#L598) |
| Singular state | `ConeStability.Singular.sequenceCounterexample` | [SequenceSpace.lean:81](NoncommutativeConeStability/SequenceSpace.lean#L81) |
| Sharp signed root | `ConeStability.Center.Spectral.sharpRoot` | [SharpRoot.lean:96](NoncommutativeConeStability/SharpRoot.lean#L96) |
| Trace center | `ConeStability.Improved.sharpCenter` | [Capacity.lean:52](NoncommutativeConeStability/Capacity.lean#L52) |
| Self-adjoint constant | `ConeStability.Improved.realBound` | [Budgets.lean:49](NoncommutativeConeStability/Budgets.lean#L49) |
| Positive-cone constant | `ConeStability.Improved.positiveBound` | [Budgets.lean:57](NoncommutativeConeStability/Budgets.lean#L57) |
| Signed effect constant | `ConeStability.Dyadic.signedBound` | [UniformSigned.lean:37](NoncommutativeConeStability/UniformSigned.lean#L37) |
| State constant | `ConeStability.Dyadic.generalState` | [UniformState.lean:149](NoncommutativeConeStability/UniformState.lean#L149) |
| Two-dimensional interval | `ConeStability.Frontiers.orderTwo` | [Frontiers.lean:21](NoncommutativeConeStability/Frontiers.lean#L21) |
| Noncommutative algebras | `ConeStability.Frontiers.universalLower` | [Frontiers.lean:46](NoncommutativeConeStability/Frontiers.lean#L46) |
| Exact chord limit | `ConeStability.FiveRays.Bloch.Chords.optimal` | [ChordValue.lean:86](NoncommutativeConeStability/ChordValue.lean#L86) |
| Axial functions | `ConeStability.FiveRays.Bloch.Rigidity.axial` | [Rigidity.lean:98](NoncommutativeConeStability/Rigidity.lean#L98) |
| Degenerating chords | `ConeStability.FiveRays.Bloch.Rigidity.Sample.pureChord` | [RigidityChord.lean:60](NoncommutativeConeStability/RigidityChord.lean#L60) |
| Asymptotic lower bounds | `ConeStability.Incidence.extendedLimits` | [IncidenceResults.lean:61](NoncommutativeConeStability/IncidenceResults.lean#L61) |
| Exterior projections | `ConeStability.Wedge.exteriorFlat` | [WedgeExterior.lean:53](NoncommutativeConeStability/WedgeExterior.lean#L53) |
| Obstruction to diagonal correction | `ConeStability.Wedge.distanceLimit` | [ExteriorDistance.lean:51](NoncommutativeConeStability/ExteriorDistance.lean#L51) |
| Potential derivative | `ConeStability.Center.Tracial.derivative` | [TracialPower.lean:117](NoncommutativeConeStability/TracialPower.lean#L117) |
| Matrix trace reduction | `ConeStability.Center.Tracial.regularity` | [TracialDual.lean:115](NoncommutativeConeStability/TracialDual.lean#L115) |
| Real limits under a graph hypothesis | `ConeStability.MatrixBounds.limits` | [MatrixBounds.lean:40](NoncommutativeConeStability/MatrixBounds.lean#L40) |
| Finite real range | `ConeStability.FiniteDepth.realExtended` | [FiniteDepthReal.lean:57](NoncommutativeConeStability/FiniteDepthReal.lean#L57) |
| Finite cone range | `ConeStability.FiniteDepth.matrixExtended` | [FiniteDepthShared.lean:94](NoncommutativeConeStability/FiniteDepthShared.lean#L94) |
| Finite signed range | `ConeStability.FiniteDepth.signedExtended` | [FiniteDepthShared.lean:100](NoncommutativeConeStability/FiniteDepthShared.lean#L100) |
| Finite density range | `ConeStability.FiniteDepth.densityDirect` | [SmallState.lean:79](NoncommutativeConeStability/SmallState.lean#L79) |
| Signed cross-term estimate | `ConeStability.Two.Pairing.matrixKUpper` | [Pairing.lean:69](NoncommutativeConeStability/Pairing.lean#L69) |
| Six-dimensional example | `ConeStability.Hitting.sixBound` | [HittingBounds.lean:23](NoncommutativeConeStability/HittingBounds.lean#L23) |
| Seven-dimensional example | `ConeStability.Hitting.sevenBound` | [HittingBounds.lean:34](NoncommutativeConeStability/HittingBounds.lean#L34) |
| Noncommuting projections | `ConeStability.Spin.J_ray_not_commute` | [CliffordRays.lean:18](NoncommutativeConeStability/CliffordRays.lean#L18) |
| Full spin cone | `ConeStability.Spin.defect` | [TriangleDefect.lean:102](NoncommutativeConeStability/TriangleDefect.lean#L102) |
| Fixed-diagonal obstruction | `ConeStability.Spin.exact_error` | [SpinWitness.lean:53](NoncommutativeConeStability/SpinWitness.lean#L53) |
| Matrix lower bound from order four | `ConeStability.Spin.strict` | [SpinResults.lean:37](NoncommutativeConeStability/SpinResults.lean#L37) |
| Signed determinant mixture | `ConeStability.Ramanujan.pencil_mix` | [Pencil.lean:108](NoncommutativeConeStability/Pencil.lean#L108) |
| Stable determinant pencil | `ConeStability.Ramanujan.pencil_stable` | [Resolvent.lean:36](NoncommutativeConeStability/Resolvent.lean#L36) |
| Stability under contraction | `ConeStability.Ramanujan.preserve` | [Barrier.lean:70](NoncommutativeConeStability/Barrier.lean#L70) |
| Matching identity | `ConeStability.Ramanujan.average_matching` | [Expectation.lean:63](NoncommutativeConeStability/Expectation.lean#L63) |
| Uniform signed expectation | `ConeStability.Ramanujan.godsilGutman` | [UniformSigns.lean:39](NoncommutativeConeStability/UniformSigns.lean#L39) |
| Real-rooted mixtures | `ConeStability.Ramanujan.mixture_rooted` | [Expectation.lean:78](NoncommutativeConeStability/Expectation.lean#L78) |
| Interlacing selection | `ConeStability.Ramanujan.select` | [Interlace.lean:134](NoncommutativeConeStability/Interlace.lean#L134) |
| Matching positivity | `ConeStability.Ramanujan.matching_positive` | [Matching.lean:81](NoncommutativeConeStability/Matching.lean#L81) |
| Heilmann–Lieb bound | `ConeStability.Ramanujan.heilmannLieb` | [Selection.lean:23](NoncommutativeConeStability/Selection.lean#L23) |
| Conditional sign selection | `ConeStability.Ramanujan.selectSigns` | [Selection.lean:46](NoncommutativeConeStability/Selection.lean#L46) |
| Rayleigh bound | `ConeStability.Ramanujan.positive_above` | [Rayleigh.lean:34](NoncommutativeConeStability/Rayleigh.lean#L34) |
| Existence of a signing | `ConeStability.Ramanujan.supply` | [Supply.lean:29](NoncommutativeConeStability/Supply.lean#L29) |
| Lift estimate | `ConeStability.Ramanujan.liftedUpper` | [LiftGraph.lean:88](NoncommutativeConeStability/LiftGraph.lean#L88) |
| Two-sided estimate | `ConeStability.Ramanujan.twoSidedOfUpper` | [LiftGraph.lean:120](NoncommutativeConeStability/LiftGraph.lean#L120) |
| Nontrivial eigenvalues | `ConeStability.Ramanujan.eigenvalue_bound` | [FactorSpectrum.lean:61](NoncommutativeConeStability/FactorSpectrum.lean#L61) |
| Perfect matching decomposition | `ConeStability.Ramanujan.konig` | [Factor.lean:132](NoncommutativeConeStability/Factor.lean#L132) |
| Edge coloring | `ConeStability.Ramanujan.konigGraph` | [FactorGraph.lean:36](NoncommutativeConeStability/FactorGraph.lean#L36) |
| Unions of color classes | `ConeStability.Ramanujan.konigFactors` | [FactorGraph.lean:56](NoncommutativeConeStability/FactorGraph.lean#L56) |
| Simple balanced graphs at every stage | `ConeStability.Ramanujan.bipartite` | [Ramanujan.lean:14](NoncommutativeConeStability/Ramanujan.lean#L14) |
| Unbounded dyadic graph families | `ConeStability.Ramanujan.mss` | [Ramanujan.lean:28](NoncommutativeConeStability/Ramanujan.lean#L28) |
| Trace input: real | `ConeStability.TraceBounds.real` | [TraceBounds.lean:15](NoncommutativeConeStability/TraceBounds.lean#L15) |
| Trace input: cone | `ConeStability.TraceBounds.positive` | [TraceBounds.lean:19](NoncommutativeConeStability/TraceBounds.lean#L19) |
| Trace input: signed | `ConeStability.TraceBounds.signed` | [TraceBounds.lean:23](NoncommutativeConeStability/TraceBounds.lean#L23) |
| Trace input: states | `ConeStability.TraceBounds.state` | [TraceBounds.lean:30](NoncommutativeConeStability/TraceBounds.lean#L30) |
| All orders: self-adjoint | `ConeStability.AllOrders.real` | [AllOrders.lean:11](NoncommutativeConeStability/AllOrders.lean#L11) |
| All orders: positive cone | `ConeStability.AllOrders.positive` | [AllOrders.lean:16](NoncommutativeConeStability/AllOrders.lean#L16) |
| All orders: signed effects | `ConeStability.AllOrders.signed` | [AllOrders.lean:21](NoncommutativeConeStability/AllOrders.lean#L21) |
| All positive orders: states | `ConeStability.AllOrders.state` | [AllOrders.lean:27](NoncommutativeConeStability/AllOrders.lean#L27) |
| All positive orders: density matrices | `ConeStability.AllOrders.density` | [AllOrders.lean:33](NoncommutativeConeStability/AllOrders.lean#L33) |
| Four strict inequalities | `ConeStability.AllOrders.four` | [AllOrders.lean:38](NoncommutativeConeStability/AllOrders.lean#L38) |
| Four extended coefficients | `ConeStability.AllOrders.extended` | [AllOrders.lean:49](NoncommutativeConeStability/AllOrders.lean#L49) |
| Unconditional asymptotic interval | `ConeStability.AllOrders.limits` | [AllOrders.lean:64](NoncommutativeConeStability/AllOrders.lean#L64) |
| Trace layers: self-adjoint | `ConeStability.SharpBounds.realBound` | [SharpBounds.lean:13](NoncommutativeConeStability/SharpBounds.lean#L13) |
| Ordered trace layers: positive cone | `ConeStability.SkewTower.positiveBound` | [SkewTower.lean:90](NoncommutativeConeStability/SkewTower.lean#L90) |
| Matrix order compatibility | `ConeStability.SkewTower.matrixCompatible` | [SkewTowerMatrix.lean:63](NoncommutativeConeStability/SkewTowerMatrix.lean#L63) |
| Trace layers: signed effects | `ConeStability.SharpBounds.signedBound` | [SharpBounds.lean:25](NoncommutativeConeStability/SharpBounds.lean#L25) |
| Trace layers: states | `ConeStability.SharpBounds.stateBound` | [SharpBounds.lean:33](NoncommutativeConeStability/SharpBounds.lean#L33) |
| Self-adjoint below 16.387098740 | `ConeStability.SharpBounds.real` | [SharpBounds.lean:44](NoncommutativeConeStability/SharpBounds.lean#L44) |
| Positive cone below 27.643314 | `ConeStability.SharpBounds.positive` | [SharpBounds.lean:49](NoncommutativeConeStability/SharpBounds.lean#L49) |
| Signed effects below 52.637976 | `ConeStability.SharpBounds.signed` | [SharpBounds.lean:55](NoncommutativeConeStability/SharpBounds.lean#L55) |
| States below 78.387610 | `ConeStability.SharpBounds.state` | [SharpBounds.lean:61](NoncommutativeConeStability/SharpBounds.lean#L61) |
| Density matrices below 78.387610 | `ConeStability.SharpBounds.density` | [SharpBounds.lean:67](NoncommutativeConeStability/SharpBounds.lean#L67) |
| Four bounds for every positive order | `ConeStability.SharpBounds.four` | [SharpBounds.lean:73](NoncommutativeConeStability/SharpBounds.lean#L73) |
| Extended matrix coefficients | `ConeStability.SharpBounds.extended` | [SharpBounds.lean:84](NoncommutativeConeStability/SharpBounds.lean#L84) |
| Improved asymptotic interval | `ConeStability.SharpBounds.limits` | [SharpBounds.lean:100](NoncommutativeConeStability/SharpBounds.lean#L100) |
| Order two: at most 4451/3353 | `ConeStability.Two.Envelope.matrixKUpper` | [Envelope.lean:77](NoncommutativeConeStability/Envelope.lean#L77) |
| Full cone in order two | `ConeStability.Two.Envelope.matrixUpper` | [Envelope.lean:61](NoncommutativeConeStability/Envelope.lean#L61) |
| Simultaneous pure projection approximation | `ConeStability.Two.Envelope.matrixPureUpper` | [EnvelopeMatrix.lean:72](NoncommutativeConeStability/EnvelopeMatrix.lean#L72) |
| Pure rays at most 1.3132 | `ConeStability.Two.Envelope.pureConstantUpper` | [EnvelopeMatrix.lean:93](NoncommutativeConeStability/EnvelopeMatrix.lean#L93) |
| Near-pure pairs and triples | `ConeStability.Two.Envelope.matrixNearPure` | [EnvelopeMatrix.lean:104](NoncommutativeConeStability/EnvelopeMatrix.lean#L104) |
| Order four: unconditional interval | `ConeStability.Diagonal.fourInterval` | [CycleBounds.lean:6](NoncommutativeConeStability/CycleBounds.lean#L6) |
| Order four: sharper conditional interval | `ConeStability.Diagonal.fourIntervalOfCover` | [CycleResults.lean:6](NoncommutativeConeStability/CycleResults.lean#L6) |
| Soundness of the subdivision checker | `ConeStability.Spike.Data.Tree.sound` | [PanelTree.lean:73](NoncommutativeConeStability/PanelTree.lean#L73) |
| Concrete envelope and full background estimates | `ConeStability.Spike.Data.certifiedBackground` | [PanelRoots.lean:27](NoncommutativeConeStability/PanelRoots.lean#L27) |
| Order five: both rational bounds | `ConeStability.Diagonal.sharpFive` | [PanelRoots.lean:36](NoncommutativeConeStability/PanelRoots.lean#L36) |
| First order above one | `ConeStability.Diagonal.criticalOrder` | [PanelRoots.lean:40](NoncommutativeConeStability/PanelRoots.lean#L40) |
| Ranks of the simplex projections | `ConeStability.SimplexFamily.leaf_rank` | [SimplexLeaves.lean:29](NoncommutativeConeStability/SimplexLeaves.lean#L29) |
| Noncommutation of the simplex projections | `ConeStability.SimplexFamily.leaf_not_commute` | [SimplexLeaves.lean:32](NoncommutativeConeStability/SimplexLeaves.lean#L32) |
| Strict increase of the six witness values | `ConeStability.SimplexFamily.increasingLevels` | [SimplexLevels.lean:20](NoncommutativeConeStability/SimplexLevels.lean#L20) |
| Exact simplex bounds | `ConeStability.SimplexFamily.sixExactBounds` | [SimplexResults.lean:44](NoncommutativeConeStability/SimplexResults.lean#L44) |
| Six strict truncations | `ConeStability.SimplexFamily.sixLowerBounds` | [SimplexResults.lean:58](NoncommutativeConeStability/SimplexResults.lean#L58) |
| All orders at least four | `ConeStability.SimplexFamily.strictFour` | [SimplexResults.lean:16](NoncommutativeConeStability/SimplexResults.lean#L16) |
| All orders at least 128 | `ConeStability.SimplexFamily.endpoint` | [SimplexResults.lean:40](NoncommutativeConeStability/SimplexResults.lean#L40) |
| Complement leaf estimate | `ConeStability.Flag.complementBound` | [FlagComplex.lean:88](NoncommutativeConeStability/FlagComplex.lean#L88) |
| Positive leaf decomposition | `ConeStability.Flag.positiveSplit` | [CutSplit.lean:13](NoncommutativeConeStability/CutSplit.lean#L13) |
| Two orthogonal flags | `ConeStability.Flag.paired` | [FlagPaired.lean:13](NoncommutativeConeStability/FlagPaired.lean#L13) |
| Exterior certificate ceiling and equal sums | `ConeStability.Flag.ceiling` | [FlagCeiling.lean:12](NoncommutativeConeStability/FlagCeiling.lean#L12) |

## AI assistance disclosure

AI tools assisted with proof design, Lean implementation, and verification. The statements and their explicit hypotheses determine the scope of each result.

## Citation and license

See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE).
