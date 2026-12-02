import JSP000404Research.ThirteenPhaseCounterData
import JSP000404Research.ThirteenPhaseClauseReferences
import JSP000404Research.ThirteenPhaseOtherRefutation
open JSP000404Research
open JSP000404Research.ThirteenPhase
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false
def localRefs : List (ClauseReference 130) := [
.counter 2489,
.counter 2490,
.counter 2491,
.counter 2492,
.counter 2493,
.counter 2494,
.counter 2495,
.counter 2496,
.counter 2497,
.counter 2498,
.counter 2499,
.counter 2500,
.counter 2501,
.counter 2502,
.counter 2503,
.counter 2504,
.counter 2505,
.counter 2506,
.counter 2507,
.counter 2508,
.counter 2509,
.counter 2510,
.counter 2511,
.counter 2512,
.counter 2513,
.counter 2514,
.counter 2515,
.counter 2516,
.counter 2517,
.counter 2518,
.counter 2519,
.counter 2520,
.counter 2521,
.counter 2523,
.counter 2524,
.counter 2525,
.counter 2526,
.counter 2527,
.counter 2528,
.counter 2529,
.counter 2530,
.counter 2531,
.counter 2533,
.counter 2534,
.counter 2535,
.counter 2536,
.counter 2537,
.counter 2538,
.counter 2539,
.counter 2540,
.counter 2541,
.counter 2542,
.counter 2543,
.counter 2545,
.counter 2546,
.counter 2547,
.counter 2548,
.counter 2549,
.counter 2550,
.counter 2554,
.counter 2555,
.counter 2556,
.counter 2557,
.counter 2558,
.counter 2559]
theorem local_alignment :
    ThirteenPhaseSAT.other_refutation.node_8195_8260 =
      localRefs.map (interpretReference (by decide : 0 < 260) []
        (Finset.univ \ eightRows) otherCounterSlots otherCounterInput 4) := by
  rfl
#print axioms local_alignment
