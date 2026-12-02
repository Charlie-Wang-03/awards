import JSP000404Research.SharpCentre
import JSP000404Research.WeightedHansel

import JSP000404Research.OneMissingHansel

import JSP000404Research.AtMostOneFullHansel

import JSP000404Research.FullBoundaryCount

import JSP000404Research.FullGapExponent
import JSP000404Research.WeightedDefect
import JSP000404Research.ZeroCarry
import JSP000404Research.KraftBridge
import JSP000404Research.OrderedDirections
import JSP000404Research.OrderedCapacityBases
import JSP000404Research.OrderedBandCode
import JSP000404Research.SharpDeficit
import JSP000404Research.GapRemainder
import JSP000404Research.MergeGain
import JSP000404Research.UniqueGap

import JSP000404Research.SingleSupportDeficit

import JSP000404Research.SingleSupportWidth

import JSP000404Research.GapArc

import JSP000404Research.OrderedEdgeColor

import JSP000404Research.BinaryEdgePartition

import JSP000404Research.ProjectiveInterval

import JSP000404Research.SignedGapCap

import JSP000404Research.StrictExposure

import JSP000404Research.SignedRayMonodromy

import JSP000404Research.BoolSignPath

import JSP000404Research.SignTransitionBudget

import JSP000404Research.LowDeficitSupport

import JSP000404Research.LinearizedGap

import JSP000404Research.CompensatedDeletion

import JSP000404Research.GainCore

import JSP000404Research.MergeExponent

import JSP000404Research.MergeCarry

import JSP000404Research.DeletionAveraging

import JSP000404Research.DeletionThreshold

import JSP000404Research.DeletionDichotomy

import JSP000404Research.DyadicCollision

import JSP000404Research.RestrictedDeletion

import JSP000404Research.MergeGainCases

import JSP000404Research.MergeZeroGain

import JSP000404Research.StableMergeRemainder

import JSP000404Research.StableCounterexampleData

import JSP000404Research.WrapLocal

import JSP000404Research.WrapSymmetric

import JSP000404Research.WrapGraph

import JSP000404Research.WrapSwitch

import JSP000404Research.CycleParity

import JSP000404Research.WrapBipartite

import JSP000404Research.WrapCapacity

import JSP000404Research.WrapObstructionWidth

import JSP000404Research.CriticalPhaseInterval

import JSP000404Research.CriticalPhaseDomination

import JSP000404Research.CriticalTurnBudget

import JSP000404Research.CriticalBadMass

import JSP000404Research.CriticalAngleExcess

import JSP000404Research.ShortArcTransition

import JSP000404Research.PhaseArithmetic

import JSP000404Research.PhaseObstruction

import JSP000404Research.BoundaryExcess

import JSP000404Research.BoundaryDominance

import JSP000404Research.BoundaryFailureStructure

import JSP000404Research.BoundaryFailureDistribution

import JSP000404Research.BoundaryExcessBalance

import JSP000404Research.BudgetObstructionWidth

import JSP000404Research.BoundaryIntervalCount

import JSP000404Research.HullTurnBudget

import JSP000404Research.PhaseTurnClosure

import JSP000404Research.GlobalTurnSlots

import JSP000404Research.AdaptiveDirectionColor

import JSP000404Research.DeficitTwo

import JSP000404Research.ClusterCoverArithmetic

import JSP000404Research.ResidualRecolor

import JSP000404Research.StandardBandColor

import JSP000404Research.StandardResidual

import JSP000404Research.ResidualSafeTarget

import JSP000404Research.ResidualLists

import JSP000404Research.ResidualBipartite

import JSP000404Research.ResidualTwoChoice

import JSP000404Research.RetainedOrientation

import JSP000404Research.ResidualBudget

/-
Research-only formalization for the still-incomplete JSP-000404 proof.

Only closed lemmas are exported here. The general geometric construction
linking Sendov gap data to the weighted Hansel code is intentionally not
stated as proved.
-/

import JSP000404Research.ResidualBitMerge

import JSP000404Research.ResidualVerticalPairs

import JSP000404Research.ResidualFreeNeighbour

import JSP000404Research.ResidualCommonInactive


import JSP000404Research.ResidualHoleInjection


import JSP000404Research.BinaryMissingDefect


import JSP000404Research.ResidualListCapacity


import JSP000404Research.ResidualListCounterexample


import JSP000404Research.ResidualComponentFlip


import JSP000404Research.MissingDefectBalance


import JSP000404Research.DirectionRestriction


import JSP000404Research.ResidualBlocker


import JSP000404Research.CriticalFiberBalance


import JSP000404Research.MinimalPhaseCover


import JSP000404Research.CriticalMinimalCover


import JSP000404Research.StableDeletionReduction


import JSP000404Research.TransitionCutExposure


import JSP000404Research.BoolSignShape


import JSP000404Research.UniqueTransitionGap


import JSP000404Research.LinearizedTransitionExposure


import JSP000404Research.TransitionRotation


import JSP000404Research.SupportListBridge


import JSP000404Research.TransitionGapAlignment


import JSP000404Research.CanonicalProjectiveRay


import JSP000404Research.FiniteProjectiveRays


import JSP000404Research.SortedProjectiveRays


import JSP000404Research.CyclicProjectiveGaps


import JSP000404Research.CentreProjectiveCycle


import JSP000404Research.CentreQuotientData


import JSP000404Research.CentreExponent
import JSP000404Research.SignedRayAngle


import JSP000404Research.SignPathAppend

import JSP000404Research.CanonicalSignGap

import JSP000404Research.CentreSignPath


import JSP000404Research.ConcreteHighExponentTransition


import JSP000404Research.TransitionRaySplit


import JSP000404Research.TransitionSplitExposure


import JSP000404Research.ConcreteHighExponentExposure


import JSP000404Research.DyadicTurnCost


import JSP000404Research.OneSupportTransitionCost


import JSP000404Research.OneSupportTurnPacking


import JSP000404Research.StrictSupportCone


import JSP000404Research.CompensatedDeletionHardStop


import JSP000404Research.LinearArcPacking


import JSP000404Research.OneSupportGlobalBound


import JSP000404Research.SupportTwoDeletion


import JSP000404Research.SupportTwoStable


import JSP000404Research.CanonicalRayReversal


import JSP000404Research.BinaryKraftTree


import JSP000404Research.AdaptiveDeficitCapacity


import JSP000404Research.BoundaryCellCertificate


import JSP000404Research.TriangleSignParity


import JSP000404Research.TriangleGapTransfer


import JSP000404Research.LocalPaletteCertificate


import JSP000404Research.LabeledBinaryKraftTree


import JSP000404Research.BinaryGainSplit


import JSP000404Research.BinarySplitHardStopResolution


import JSP000404Research.SupportTwoTriangleRecursion


import JSP000404Research.CentreExponentBounds


import JSP000404Research.ConcreteSharpCentre


import JSP000404Research.ThreeCentreTerminal


import JSP000404Research.AggregateBinarySplit


import JSP000404Research.AggregateSplitTree


import JSP000404Research.AggregateSplitHardStopResolution


import JSP000404Research.TwoCentreTerminal


import JSP000404Research.AggregateSplitExistenceHardStop


import JSP000404Research.SharpOuterAngles


import JSP000404Research.ConcreteTransitionInterval


import JSP000404Research.HighExponentTransitionPacking


import JSP000404Research.MergedBandMap


import JSP000404Research.CriticalSupportArcBudget


import JSP000404Research.SupportTwoThreeCycle


import JSP000404Research.SmallSameSignGapAngle


import JSP000404Research.FourCentreTerminalArithmetic


import JSP000404Research.FourCentreArithmetic


import JSP000404Research.FourCentreTransitionCases


import JSP000404Research.MinimalPhaseTurnClosure


import JSP000404Research.CriticalObstructionRefinement


import JSP000404Research.MinimumDominatingPhaseCover


import JSP000404Research.AdjacentTransitionDominator


import JSP000404Research.FiniteTerminalDominator


import JSP000404Research.FourCentreMixedInteriorArithmetic


import JSP000404Research.IrredundantIntervalMultiplicity


import JSP000404Research.SupportIntervalCertificate


import JSP000404Research.FourCentreMixedExteriorOutlet


import JSP000404Research.FourCentreSupportTwoSmallAngle


import JSP000404Research.FourCentreSupportTwoContradiction


import JSP000404Research.FourCentreSharpReduction


import JSP000404Research.FourPointConvexSeparation


import JSP000404Research.OneTransitionSupportInterval


import JSP000404Research.ExposedSupportIntervalFinFour


import JSP000404Research.FourCentreMixedExteriorContradiction


import JSP000404Research.FourCentreMixedInteriorShort


import JSP000404Research.TriangleConvexCone


import JSP000404Research.FourCentreMixedInteriorReduction


import JSP000404Research.TransitionCertificateFromDecomposition


import JSP000404Research.FourCentreMixedTransitionWitness


import JSP000404Research.ThreeStepTransitionShape


import JSP000404Research.ThreeRayNontransitionPayment


import JSP000404Research.FinFourOtherPairs


import JSP000404Research.FourCentreMixedInteriorHiddenAngle


import JSP000404Research.FourCentreMixedInteriorContradiction


import JSP000404Research.FourCentreSharpTerminal


import JSP000404Research.FourCentreCapacity


import JSP000404Research.WeightedBadPhaseCapacity


import JSP000404Research.OrderedBadPhaseCapacity


import JSP000404Research.BadPhasePositiveExponent


import JSP000404Research.ResidualHighExponentPairRepair


import JSP000404Research.ResidualActiveDrop


import JSP000404Research.PermutedDeficitCapacity


import JSP000404Research.TailMajorizationCapacity


import JSP000404Research.OneLayerProfileLoss


import JSP000404Research.ResidualProjectionLoss


import JSP000404Research.ResidualInactiveUniqueCode


import JSP000404Research.BoundaryFreeProfile


import JSP000404Research.MergedBandTailCapacity


import JSP000404Research.AdjacentLevelChargeCapacity


import JSP000404Research.BoundarySupportExchange


import JSP000404Research.TopExponentMultiplicity


import JSP000404Research.OneSupportHighMultiplicity


import JSP000404Research.HiddenSameSignQuotient


import JSP000404Research.GeneralNontransitionPayment


import JSP000404Research.HiddenLargeAngleTriangle


import JSP000404Research.SupportTwoIndexedCertificate


import JSP000404Research.ListZeroGapMass


import JSP000404Research.SupportTwoZeroClusterBudget


import JSP000404Research.SupportTwoPinnedCycle


import JSP000404Research.ZeroClusterAngle


import JSP000404Research.GeneralZeroGapActualAngle


import JSP000404Research.GeneralSharpAvoidsZeroGap


import JSP000404Research.AdjacentZeroGapActualAngle


import JSP000404Research.PinnedCycleRotation


import JSP000404Research.PinnedSupportTwoClusterBudget


import JSP000404Research.ZeroBlockSignRigidity


import JSP000404Research.AnglePath


import JSP000404Research.CyclicActualAngles


import JSP000404Research.CyclicEdgeRotation


import JSP000404Research.GeneralSupportTwoMultiplicity


import JSP000404Research.SharpPinnedSupportTwoCluster


import JSP000404Research.SharpSupportTwoMultiplicity


import JSP000404Research.SharpSecondLayerMultiplicity


import JSP000404Research.TopTwoTailMultiplicity


import JSP000404Research.SharpSupportTwoLargeAngle


import JSP000404Research.ExposedSupportIntervalGeneral


import JSP000404Research.SupportIntervalRestriction


import JSP000404Research.GeneralMixedInteriorContradiction


import JSP000404Research.GeneralMixedExteriorContradiction


import JSP000404Research.GeneralMixedContradiction


import JSP000404Research.SharpSecondLayerFourPlus


import JSP000404Research.DeficitThree


import JSP000404Research.FullQuotientZeroAngleMass


import JSP000404Research.ConcreteDeficitThree


import JSP000404Research.SupportThreePinnedCycle


import JSP000404Research.SharpPinnedSupportThreeShape


import JSP000404Research.SupportThreeZeroAngleBlocks


import JSP000404Research.SharpSupportThreeTwoClusters


import JSP000404Research.SupportLeTwoTransitionInterval


import JSP000404Research.DeficitThreeSupportTwoHidden


import JSP000404Research.ThirdLayerTransitionPacking


import JSP000404Research.PinnedCyclicDeletionGain


import JSP000404Research.GeneralProjectiveGapDeletion


import JSP000404Research.SupportThreeTransitionDichotomy
-- Kernel-checked two nonexposed three-transition minima in the mixed six-centre branch.
import JSP000404Research.MixedSupportThreeNonExposed
-- Kernel-checked distinguished transition costs in support-one/support-two mixed minima.
import JSP000404Research.SixPointMixedSupportTransitionBudget


import JSP000404Research.AlternativeKraftExtremizer


import JSP000404Research.WeightedProfileRepair


import JSP000404Research.WeightedOneLayerCharge


import JSP000404Research.BinaryWeightedProfileRepair


import JSP000404Research.CriticalTransitionActualAngle


import JSP000404Research.CriticalIrredundantOrder


import JSP000404Research.ResidualSameCodeOrientation


import JSP000404Research.ResidualLightFibreDyadic


import JSP000404Research.ResidualBlockerDensity


import JSP000404Research.ResidualDuplicateBudget


import JSP000404Research.HardResidualNoAbsorption


import JSP000404Research.ResidualDuplicateOrder


import JSP000404Research.ResidualBlockerIncoming


import JSP000404Research.CriticalUnitQuotient


import JSP000404Research.ResidualCompletionIntersection


import JSP000404Research.ResidualUnitDefectFibre


import JSP000404Research.ResidualCompletionMultiplicity


import JSP000404Research.ResidualProjectionAccounting


import JSP000404Research.ResidualCompletionAccounting


import JSP000404Research.ResidualOverlapWitness


import JSP000404Research.ResidualLossWords


import JSP000404Research.ResidualSliceSeparation


import JSP000404Research.ResidualSliceAccounting


import JSP000404Research.ResidualUnsafeEdgeBudget


import JSP000404Research.ResidualUnsafeOverlap


import JSP000404Research.ResidualOverlapDichotomy


import JSP000404Research.ResidualOverlapCube


import JSP000404Research.ResidualOverlapSurplus


import JSP000404Research.ResidualOverlapPairDecomposition


import JSP000404Research.ResidualSaturationBridge


import JSP000404Research.ResidualStrictOverlapPayment


import JSP000404Research.ResidualSideWidthReduction


import JSP000404Research.ResidualBinaryRecursion


import JSP000404Research.ResidualChildColoring


import JSP000404Research.ResidualChildMass


import JSP000404Research.RankOneBlockCapacity


import JSP000404Research.ResidualExactBudget


import JSP000404Research.ResidualChildWidthHardStop


import JSP000404Research.ResidualUnsafeWitnessCount


import JSP000404Research.ResidualHardRemainder


import JSP000404Research.ResidualUnsafeOverlapOrientation


import JSP000404Research.PlanarDirectionBridge


import JSP000404Research.ProjectionOrderedVertices


import JSP000404Research.ProjectionHalfPlaneAngle


import JSP000404Research.RightHalfPlaneArg


import JSP000404Research.ProjectionAngleBetweenness


import JSP000404Research.ProjectionPolarReconstruction


import JSP000404Research.GenericForwardAngleLift


import JSP000404Research.LinearBandGapCapacity


import JSP000404Research.LocalDirectionCycle


import JSP000404Research.ProjectionCanonicalRayBridge


import JSP000404Research.CyclicQuotientRotation


import JSP000404Research.StandardResidualThroughPromotion


import JSP000404Research.StandardResidualOuterSplit


import JSP000404Research.StandardResidualHardPairSplit


import JSP000404Research.OverweightDeletionInduction


import JSP000404Research.ResidualMixedOverlapRigidity


import JSP000404Research.ResidualMixedOverlapPayment


import JSP000404Research.ResidualMixedOverlapForest


import JSP000404Research.ResidualMixedOverlapGlobal


import JSP000404Research.ResidualHardPairSafe


import JSP000404Research.ResidualSameCodeExactOrientation


import JSP000404Research.ProjectionLocalDirectionValue


import JSP000404Research.CentreStandardBandBudget


import JSP000404Research.AffineCyclicGapScaling


import JSP000404Research.ProjectiveGapCutRotation


import JSP000404Research.ProjectionCutLocalCycle


import JSP000404Research.PlanarStandardResidualBudget


import JSP000404Research.PlanarResidualHardRemainder


import JSP000404Research.LinearBandSaturation


import JSP000404Research.ResidualLocalSaturation


import JSP000404Research.ProjectionStandardBandBudget


import JSP000404Research.ProjectionResidualHardRemainder


import JSP000404Research.ResidualSaturatedOverlapDecomposition


import JSP000404Research.LinearBandGapEquality


import JSP000404Research.ProjectionSaturatedBandEquality


import JSP000404Research.LinearBandGapStepTight


import JSP000404Research.ResidualSaturatedDimensionIdentity


import JSP000404Research.ProjectionSaturatedOverlapRigidity


import JSP000404Research.ProjectionSaturatedStepRigidity


import JSP000404Research.SaturatedWrapDescent


import JSP000404Research.ProjectionSaturatedEndpointDichotomy


import JSP000404Research.LocalZeroUnitStep


import JSP000404Research.StableCyclicSupport


import JSP000404Research.StableCyclicMerge


import JSP000404Research.OverweightStableMax


import JSP000404Research.ConcreteDeletionStableSplit


import JSP000404Research.UnitGainDeletionBonus


import JSP000404Research.ListCyclicSupportBridge


import JSP000404Research.MaxStableCentre


import JSP000404Research.ConcreteCentreDeletionMonotone


import JSP000404Research.ConcreteStableCentre


import JSP000404Research.ConcreteMaxStableCentre


import JSP000404Research.ResidualPairLocalHall


import JSP000404Research.ResidualPairLocalFlip


import JSP000404Research.ResidualPairFlipBlocker


import JSP000404Research.BoundaryWeightedRepair


import JSP000404Research.ResidualUnsafeEdgeOrder


import JSP000404Research.ResidualThroughLadder


import JSP000404Research.ResidualOverlapRigidity


import JSP000404Research.ResidualOverlapDimension


import JSP000404Research.ResidualOverlapEdgeSum


import JSP000404Research.ResidualOverlapFlip


import JSP000404Research.ResidualOverlapSlackPayment


import JSP000404Research.StableDeletionExcess


import JSP000404Research.ConcreteOverweightStableReduction


import JSP000404Research.MinimalOverweightDyadicRigidity


import JSP000404Research.ConcreteMinimumOverweightRigidity


import JSP000404Research.MinimalOverweightKraftProfile


import JSP000404Research.ExactAngleWitnessRestriction


import JSP000404Research.GeneralZeroGapSmallAngle


import JSP000404Research.ResidualThroughDensity


import JSP000404Research.ResidualUnsafeOverlapBudget


import JSP000404Research.SecondDeletionSlack


import JSP000404Research.TwoStepMergeRigidity


import JSP000404Research.ExactMinimumDeletionCandidate


import JSP000404Research.SecondDeletionTwoStableMinima


import JSP000404Research.DeletedMinimumLayer


import JSP000404Research.AdjacentDoubleMergeList


import JSP000404Research.ExactMinimumLayerReduction


import JSP000404Research.ExactWitnessProjectiveDistance


import JSP000404Research.ExactWitnessShortArc


import JSP000404Research.StandardResidualInterval


import JSP000404Research.StandardResidualNestedRepair


import JSP000404Research.ResidualUnsafeOverlapMatching


import JSP000404Research.ResidualUnsafeSaturatedBlock


import JSP000404Research.ResidualUnsafeSaturatedWrap


import JSP000404Research.LinearBandInteriorSaturation


import JSP000404Research.ZeroWrapFirstBand


import JSP000404Research.StandardResidualCrossingRepair


import JSP000404Research.ResidualOrientationBlock


import JSP000404Research.TwoMinimumZeroIncidence


import JSP000404Research.InteriorDoubleDeletionRigidity


import JSP000404Research.ConcreteDoubleDeletionRestriction


import JSP000404Research.ConcreteAdjacentDoubleDeletionRigidity


import JSP000404Research.MinimumAdjacentDoubleDeletion


import JSP000404Research.ResidualUnsafeFlipDescent


import JSP000404Research.AdjacentMinimumRayRigidity


import JSP000404Research.SixPointThirdLayerTerminal


import JSP000404Research.SixPointSupportThreeShape


import JSP000404Research.SixPointExactWitnessTerminal


import JSP000404Research.SixPointExactWitnessSupportThree


import JSP000404Research.TransitionQuotientOccurrence


import JSP000404Research.ExactWitnessTransitionPosition


import JSP000404Research.ExactWitnessTransitionOccurrence


import JSP000404Research.ExactWitnessSupportTwoTransition


import JSP000404Research.ExactWitnessSupportThreeTransition


import JSP000404Research.TransitionPositiveExactAlignment


import JSP000404Research.CentreAdjacentTransitionOccurrence


import JSP000404Research.ExactWitnessTransitionQuotient


import JSP000404Research.ExactWitnessUniqueTransition


import JSP000404Research.ThirdLayerSaturatedResidual


import JSP000404Research.SixPointExactWitnessSupportTwoTransition


import JSP000404Research.ResidualUnsafeCarrierMatchingCard


import JSP000404Research.SixPointPhaseGapArithmetic


import JSP000404Research.GlobalProjectiveDirectionCount


import JSP000404Research.SixPointCriticalPhaseCover


import JSP000404Research.SixPointUnitGapBudget


import JSP000404Research.SixPointUnitPhaseCover


import JSP000404Research.SixPointUnitGapSlots


import JSP000404Research.SixPointNFourEquality


import JSP000404Research.SixPointNFourExactWitness


import JSP000404Research.SixPointNFourPhaseCover


import JSP000404Research.UnitSameSignOccurrence


import JSP000404Research.SameSignUnitGapSlot


import JSP000404Research.SixPointNFourAllThreeTransitions


import JSP000404Research.FarthestStrictExposure


import JSP000404Research.SixPointNFourNoCover


import JSP000404Research.SixPointUnitPhaseCoverAllN


import JSP000404Research.CentreTransitionRefinement


import JSP000404Research.TransitionUnitGapSlot


import JSP000404Research.TriangleCriticalTransitionSeed


import JSP000404Research.TriangleCriticalUnitSlot


import JSP000404Research.TransitionSameSignDisjoint


import JSP000404Research.OrdinaryCriticalUnitObstruction


import JSP000404Research.TriangleCriticalUnitDomination


import JSP000404Research.OrdinaryCriticalHalfGrid
-- Kernel-certified finite-period obstruction without a postulated cover bound.
import JSP000404Research.SixPointHalfGridFinitePeriodNoCover
-- Kernel-verified genuine finite-period phase avoiding all ordinary short triangle arcs.
import JSP000404Research.SixPointHalfGridTriangleAvoidance


import JSP000404Research.SixPointTrianglePhaseTerminal


import JSP000404Research.CyclicTransitionUnitGapSlot


import JSP000404Research.CutProjectiveBandPartition


import JSP000404Research.CutProjectiveBandOccupancy


import JSP000404Research.CutProjectiveBandBudget


import JSP000404Research.CutCentreTransitionPath


import JSP000404Research.CutCentreRayCycle


import JSP000404Research.CutCentreTransitionRefinement


import JSP000404Research.CyclicTransitionUnitGapBridge


import JSP000404Research.CutAdjacentUnitGapBridge


import JSP000404Research.CyclicCriticalUnitPhase


import JSP000404Research.CutTransitionSeedCriticalSlot


import JSP000404Research.CutTriangleCriticalSlot


import JSP000404Research.BoundaryCutShift


import JSP000404Research.UncoveredBoundaryColoring


import JSP000404Research.SixPointMergedOneExceptionCapacity


import JSP000404Research.PositiveGapSlots


import JSP000404Research.TurnUnitSlots


import JSP000404Research.PositiveGapPhaseInterval


import JSP000404Research.TurnUnitPhaseInterval


import JSP000404Research.CutMergedOneExceptionTerminal


import JSP000404Research.CutSaturationTurnSlotBridge


import JSP000404Research.CutSaturationGlobalTurnSlot


import JSP000404Research.SixPointResidualUnsafeSaturated


import JSP000404Research.WeightedHanselEquality


import JSP000404Research.SixPointMergedTwoExceptionEquality


import JSP000404Research.SixPointMergedEqualityRoot


import JSP000404Research.LastMergeActiveExact


import JSP000404Research.CutMergedTwoBadRigidity


import JSP000404Research.ElevenPhaseCut


import JSP000404Research.ElevenCutHardDichotomy


import JSP000404Research.CyclicFiniteSampling


import JSP000404Research.SixPointTopSafeLargeN


import JSP000404Research.SixPointNoTwoSupportOneMinima


import JSP000404Research.WeightedHanselSlice


import JSP000404Research.SixPointMergedTwoBadActiveSet


import JSP000404Research.CutMergedTwoBadActiveRigidity


import JSP000404Research.MergeLastPalettePullback


import JSP000404Research.CutMergedTwoBadOldPaletteRigidity


import JSP000404Research.CutSupportInvariant


import JSP000404Research.SaturatedBandJumpMismatch


import JSP000404Research.CutSaturatedSupportMismatch


import JSP000404Research.CutSupportThreeBadSmallAngle


import JSP000404Research.CutTwoBadSupportThreeSharedColour


import JSP000404Research.CutSupportThreeBadSameBand


import JSP000404Research.CutSupportTwoBadSmallAngle


import JSP000404Research.TwoScaledSmallAngleContradiction


-- Omitted nonexistent research module: CutSupportThreeBadSameBandAngle


import JSP000404Research.CutSupportOneBadPalette


-- Omitted nonexistent research module: CutSupportOneBadConsecutivePalette


import JSP000404Research.CutBadOrdinaryMismatchShape


import JSP000404Research.CutSupportTwoBandLocal


import JSP000404Research.CutMergedCrossCentreFibre


import JSP000404Research.CrossCentreCutBandCloseness


import JSP000404Research.TwoBadSupportCaseSplit


import JSP000404Research.TwoBadSmallPairIncidence


import JSP000404Research.CutActiveFloorEquiv


import JSP000404Research.CutBadFourConsecutiveStepShape


import JSP000404Research.CutEqualPaletteSpanTransfer


import JSP000404Research.CutMixedSupportEqualPalette


import JSP000404Research.CutQuotientRotation


import JSP000404Research.CutMixedSupportOneTwoEqualPalette


import JSP000404Research.SixPointOrdinaryInsideBadPalette


import JSP000404Research.CutTwoBadOrdinaryPaletteWitness


import JSP000404Research.CutMergedSameColourSmallAngle


import JSP000404Research.SupportTwoZeroAngleAverage


import JSP000404Research.SixPointSupportTwoSmallAngle


import JSP000404Research.FiveMinimaColourGraph


import JSP000404Research.FiveMinimaC4Extremal


import JSP000404Research.SixPointMergedMonochromaticC4


import JSP000404Research.FourBandIntervalRigidity


import JSP000404Research.CutMixedSupportBoundarySwapExact


import JSP000404Research.CutSpanNMinusOneQuotientShape


import JSP000404Research.CutBoundarySwapWrapQuotient


import JSP000404Research.CutBoundarySwapQuotientShape


import JSP000404Research.SupportOneExposureBudget


import JSP000404Research.ExactWitnessUnitGapMass


import JSP000404Research.DeficitThreeSupportThreeRemainder


import JSP000404Research.ExactWitnessCanonicalUnitGap


import JSP000404Research.SixPointExactWitnessPinnedExactGap


import JSP000404Research.CutMonochromaticC4Angles


import JSP000404Research.TwoBadMonochromaticC4Incidence


import JSP000404Research.ExactWitnessSupportThreeRemainder


import JSP000404Research.SixPointBadActiveC4


import JSP000404Research.FiveMinimaPendantRepeatedSmallAngle


import JSP000404Research.TwoBadEachSmallAngle


import JSP000404Research.SixPointTopDeletionWeight


import JSP000404Research.ThirdLayerSupportOneMultiplicity


import JSP000404Research.SixPointConcreteTopDeletion


import JSP000404Research.SixPointSupportMultiplicityReduction


import JSP000404Research.SupportThreeNonTopGainPosition

import JSP000404Research.SixPointSupportThreeOutletDichotomy
import JSP000404Research.SixPointSupportThreeActualDeletionOutlet
import JSP000404Research.SixPointExposedOrTwoHalfCapBridgesOrGain
import JSP000404Research.SixPointIrreducibleHalfCapBridgeTerminal

import JSP000404Research.ThreeFiveSaturatedUnitQuotients

import JSP000404Research.ThreeFiveTwoExactUnitDoubleCentres


import JSP000404Research.LinearCyclicDeletionGain


import JSP000404Research.CutValueDeletionGain


import JSP000404Research.CutRestrictionValueList


import JSP000404Research.SixPointMinimumDeletionWeight


import JSP000404Research.CyclicPositiveRayDeletionGain


import JSP000404Research.SupportThreeLeftHiddenDeletionGain


import JSP000404Research.SupportThreeRightHiddenDeletionGain


import JSP000404Research.SupportThreeMiddleOrDeletionGain


import JSP000404Research.SixPointSupportThreeMinimumDeletion


import JSP000404Research.SixPointHardSupportReduction
-- Kernel-checked mixed six-centre hard residual: two pinned hidden triple-transition minima.
import JSP000404Research.SixPointMixedHardTerminal

-- Focused kernel-certified four-gain top deletion compensation.
import JSP000404Research.SixPointMixedTopDeletion


import JSP000404Research.SixPointTwoNonGainers


import JSP000404Research.SixPointHardLowSupportGeometry


import JSP000404Research.MixedSupportTwoHiddenLargeAngle


import JSP000404Research.MixedSupportThreeSmallMatchings


import JSP000404Research.TwoSmallMatchingSharedEdgeContradiction


import JSP000404Research.SourceAssemblyRepairs

import JSP000404Research.SmallAngleOuterBounds

import JSP000404Research.HamiltonianResidualSeparation

import JSP000404Research.HamiltonianResidualConsequences

import JSP000404Research.HamiltonianResidualBaseTriangle

import JSP000404Research.HamiltonianResidualBudget


import JSP000404Research.MixedSupportOneMiddleHiddenRankBand


import JSP000404Research.PlanarLowerBranchResidualClosure


import JSP000404Research.ResidualUnsafeOverlapGlobalCard


import JSP000404Research.ResidualSaturatedSafeUnsafeSplit


import JSP000404Research.PlanarLowerBranchHardWordInjection


import JSP000404Research.PlanarUpperBranchHardDefect


import JSP000404Research.HardWordHallOutlet


import JSP000404Research.ResidualUnsafeSymmetricFlipDescent


import JSP000404Research.ResidualUnsafeSaturatedWordClassification


import JSP000404Research.ResidualUnsafeZeroZeroRigidity


import JSP000404Research.ResidualUnsafeZeroZeroBlockerStar


import JSP000404Research.ZeroExponentMinimalDeletionRigidity


import JSP000404Research.MinimalOverweightResidualDefect


import JSP000404Research.RefinedResidualHardRemainder


import JSP000404Research.RefinedHardWordHallOutlet


import JSP000404Research.MinimalHallObstruction


import JSP000404Research.NearPerfectRefinedHardMatching


import JSP000404Research.ResidualUniqueBlocker
import JSP000404Research.ResidualSafeFlipTransition


import JSP000404Research.ResidualSafeDeterministicTransition


import JSP000404Research.ResidualPairReplacement


import JSP000404Research.ProjectionLossZeroUnitStep


import JSP000404Research.ProjectionLossFlipCoordinate


import JSP000404Research.ResidualLossTranslatedBlock


import JSP000404Research.ResidualCarrierBipartite

import JSP000404Research.ResidualSingleFibreTransition

import JSP000404Research.ResidualAugmentingState

import JSP000404Research.ResidualSingleFibreBranching

import JSP000404Research.ProjectionLossAugmentingTransition

import JSP000404Research.PlanarLowerBranchHallOutlet

import JSP000404Research.WeightedHallOutlet

import JSP000404Research.ResidualLocalCandidateCapacity

import JSP000404Research.ProjectionLocalCandidateCapacity

import JSP000404Research.BoundedLoadHall

import JSP000404Research.ResidualLossTranslatedConflict

import JSP000404Research.ResidualLossCoordinateSlices

import JSP000404Research.ResidualLossCrossSliceConflict

import JSP000404Research.ResidualLossCrossSliceCarrier

import JSP000404Research.ResidualLossFibreRigidity

import JSP000404Research.ResidualLossFibreGlobal

import JSP000404Research.ResidualLossFibreEdgeClassification

import JSP000404Research.ResidualLossBlockerEdge

import JSP000404Research.ResidualLossTriangularBlock

import JSP000404Research.ResidualLossDirectionalWitness

import JSP000404Research.ResidualLossDirectedFibre

import JSP000404Research.ResidualLossExtremeReduction

import JSP000404Research.ResidualLossExtremeExchange

import JSP000404Research.ResidualLossTwoExitAvoidance

import JSP000404Research.ResidualLossExtremeInward

import JSP000404Research.ResidualLossExtremeTerminal

import JSP000404Research.ResidualLossExtremeStructural

import JSP000404Research.ResidualSaturatedGlobalTransition

import JSP000404Research.ResidualSafeSaturatedTransition

import JSP000404Research.ResidualNetCollisionElevenCentreDoubleHit

-- Kernel-checked unconditional n=4 equality same-sign slot and nine-slot cap.
import JSP000404Research.SixPointNFourUnconditionalSameSignSlot

-- Kernel-checked indexed n=4 exact-witness slot and conditional nine-slot branch.
import JSP000404Research.SixPointNFourActualSameSignSlot

-- Kernel-verified direct n4 conditional phase-cover contradiction.
import JSP000404Research.SixPointNFourDirectNoCover

-- Kernel-checked phase-dependent n4 ordinary-transition cover conditional reduction.
import JSP000404Research.SixPointNFourOrdinaryTransitionNoCover

-- Verified finite-period [0,t) conditional slot obstruction (not full-real cover).
import JSP000404Research.FinitePeriodTransitionPhaseCover

-- Kernel-checked same-witness five-angle hard mixed-branch squeeze.
import JSP000404Research.SixPointMixedFiveAngleSqueeze

-- Kernel-checked n4 six-centre phase-cover exclusion without unit equality.
import JSP000404Research.SixPointNFourNoCoverWithoutEquality

-- Kernel-verified all-centre/all-cut cyclic critical gap avoidance (n >= 5),
-- including exact in-period phase. NOT a global dyadic Boolean-hole payment.
import JSP000404Research.SixPointCyclicCutCriticalAvoidance

-- Kernel-verified n >= 5 common original safe cut with sign-uniform short bands.
import JSP000404Research.SixPointSafeCutSignUniformity

-- Kernel-verified n >= 8 periodic avoidance for ALL positive quotient gaps q >= 1.
-- This is not a non-reusing TRUE-hole or dyadic payment.
import JSP000404Research.PositiveGapSeventeenPhase

-- Kernel-verified non-gaining separated support-two minimum in uncompensated top deletion.
import JSP000404Research.SixPointSeparatedSupportTwo

-- Kernel-checked delta < 1/3 sharp-endpoint exclusion for a separated support-two minimum.
-- This is not the global six-source Boolean-hole / unreserved-surplus payment.
import JSP000404Research.SeparatedSupportTwoResidualBudget
-- Actual short-angle triangle propagation for separated support-two minima.
import JSP000404Research.SeparatedSupportTwoTrianglePropagation
import JSP000404Research.SmallTriangleApexUniqueness
import JSP000404Research.SmallPairHardBranchDistinctSupports

-- Kernel-verified original-plane AngleCap geometry and its one-third endpoint corollary.
-- These are genuine sharp six-centre obstructions, NOT global dyadic payment.
import JSP000404Research.AngleCapNoncollinear
import JSP000404Research.ZeroAngleMassStrictPos
import JSP000404Research.SeparatedSupportTwoThirdStrict

-- Verified: sharp-top support-two double-zero endpoint impossibility uniformly
-- at >= 6 original centres for every 0 <= delta <= 1/3. Not global NET payment.
import JSP000404Research.SeparatedSupportTwoSixPlusStrict
import JSP000404Research.SeparatedSupportTwoAtMostThird

-- Kernel-verified: positive AngleCap forces strict (rather than weak)
-- canonical projective gap positivity at every original centre.
import JSP000404Research.AngleCapStrictProjectiveTheta

-- Kernel checked under genuine crossing-diagonal convexity: no two
-- distinct strict sub-lambda quadrilateral interior angles (opposite/adjacent).
-- This does NOT assert graph-theoretic monochromatic C4 is convex.
import JSP000404Research.ConvexFourCycleTwoSmallCap


-- Verified October 2026 source-native frontier: exact n=3 overweight
-- profile and all-n genuine terminal-payment necessary cardinality gate.
-- These are sound necessary conditions, NOT a completed root proof.
import JSP000404Research.PlanarTruePaymentCardinalityHardStop
import JSP000404Research.PlanarThreeTruePaymentProfileHardStop

-- Verified original strict-transition geometry: support-one exponent cost
-- and consequent three high-support centres around any n=3 top at N>=7.
-- No original TRUE exterior Boolean-hole credit is inferred.
import JSP000404Research.PlanarWeightedLowSupportPacking
import JSP000404Research.PlanarThreeTopForcesHighSupportMultiplicity
import JSP000404Research.PlanarExactTransitionCostPacking

-- Certified source-native n=3 frontier: an exact-nine original AngleCap
-- test is equivalent to the uniform no-overcrowding conclusion.  The
-- nine-point geometric exclusion ITSELF remains an explicit open premise.
import JSP000404Research.PlanarNineCentreGeometryReduction

-- Certified n=3 top/next support-one case: all but at most three
-- ORIGINAL centres have quotient support three; no true-hole credit asserted.
import JSP000404Research.PlanarThreeTopNextSupportOnePacking

-- Canonical geometric order is the concrete generic projection order.
-- These wrappers preserve that order in every dependent colouring binder.
import JSP000404Research.ResidualQTTTCanonicalOrderRigidity
import JSP000404Research.ProjectionQTTTCanonicalOrderRigidity
import JSP000404Research.ProjectionWholeCubeTQCanonicalOutwardOrder

-- Complete original statement plus attributed all-N ordinary sharpness.
-- The unconditional all-N lower bound remains unproved; OriginalProblem
-- is a proposition to be proved, not an admitted theorem or a custom axiom.
import JSP000404Research.OriginalUpperBound

-- Local geometric bounds from one or two narrow observers.
import JSP000404Research.TwoObserverGeometry
import JSP000404Research.IntervalPrivateDirections
import JSP000404Research.AffineTraceBound

-- Cyclic projection wires prove the first unconditional threshold family.
-- The second threshold family and the complete original lower bound remain open.
import JSP000404Research.MobiusReturnOrder
import JSP000404Research.CyclicHalfGrid
import JSP000404Research.OriginalFirstBranch

-- Small odd-phase capacities complete every original lower bound through N=20.
import JSP000404Research.OriginalSmallCases

-- Triple coherence excludes saturation of the nine-phase cover, completing N<=40.
import JSP000404Research.OriginalFortyCases

-- The weighted eleven-phase cover and coherence certificate complete N<=80.
import JSP000404Research.OriginalEightyCases

-- Two coherent thirteen-phase row groups complete the original formula through N=160.
import JSP000404Research.OriginalOneSixtyResult

-- The fifteen-phase weighted cover proves 169<=N<=256; the gap 161..168 remains open.
import JSP000404Research.OriginalFifteenPartialResult
