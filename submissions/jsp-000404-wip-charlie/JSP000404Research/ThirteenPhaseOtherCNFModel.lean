import JSP000404Research.ThirteenPhaseClauseReferences
import JSP000404Research.ThirteenPhaseCounterData
import JSP000404Research.ThirteenPhaseProjectedCertificates
import JSP000404Research.ThirteenPhaseOtherRefutation

/-! Exact semantic interpretation of the retained initial CNFs; generated, kernel checked. -/

namespace JSP000404Research.ThirteenPhase

set_option maxRecDepth 262144
set_option maxHeartbeats 0
set_option Elab.async false

def otherInterpret : ClauseReference 130 → Sat.Clause :=
  interpretReference (by decide : 0 < 260) Projected.certificateBatches
    (Finset.univ \ eightRows) otherCounterSlots otherCounterInput 4

def otherRefs_0_65 : List (ClauseReference 130) := [
  .projected 159 115,
  .projected 159 116,
  .projected 159 117,
  .projected 159 118,
  .projected 159 119,
  .projected 159 120,
  .projected 159 121,
  .projected 159 122,
  .projected 159 123,
  .projected 159 124,
  .projected 159 125,
  .projected 159 126,
  .projected 159 127,
  .projected 160 0,
  .projected 160 1,
  .projected 160 2,
  .projected 160 3,
  .projected 160 4,
  .projected 160 5,
  .projected 160 6,
  .projected 160 7,
  .projected 160 8,
  .projected 160 9,
  .projected 160 10,
  .projected 160 11,
  .projected 160 12,
  .projected 160 13,
  .projected 160 14,
  .projected 160 15,
  .projected 160 16,
  .projected 160 17,
  .projected 160 18,
  .projected 160 19,
  .projected 160 20,
  .projected 160 21,
  .projected 160 22,
  .projected 160 23,
  .projected 160 24,
  .projected 160 25,
  .projected 160 26,
  .projected 160 27,
  .projected 160 28,
  .projected 160 29,
  .projected 160 30,
  .projected 160 31,
  .projected 160 32,
  .projected 160 33,
  .projected 160 34,
  .projected 160 35,
  .projected 160 36,
  .projected 160 37,
  .projected 160 38,
  .projected 160 39,
  .projected 160 40,
  .projected 160 41,
  .projected 160 42,
  .projected 160 43,
  .projected 160 44,
  .projected 160 45,
  .projected 160 46,
  .projected 160 47,
  .projected 160 48,
  .projected 160 49,
  .projected 160 50,
  .projected 160 51]

def otherModel_0_65 : Sat.Fmla := otherRefs_0_65.map otherInterpret

theorem otherMap_0_65 : otherRefs_0_65.map otherInterpret = otherModel_0_65 := rfl

theorem otherEq_0_65 : otherModel_0_65 = ThirteenPhaseSAT.other_refutation.node_0_65 := by
  rfl

def otherRefs_65_130 : List (ClauseReference 130) := [
  .projected 160 52,
  .projected 160 53,
  .projected 160 54,
  .projected 160 55,
  .projected 160 56,
  .projected 160 57,
  .projected 160 58,
  .projected 160 59,
  .projected 160 60,
  .projected 160 61,
  .projected 160 62,
  .projected 160 63,
  .projected 160 64,
  .projected 160 65,
  .projected 160 66,
  .projected 160 67,
  .projected 160 68,
  .projected 160 69,
  .projected 160 70,
  .projected 160 71,
  .projected 160 72,
  .projected 160 73,
  .projected 160 74,
  .projected 160 75,
  .projected 160 76,
  .projected 160 77,
  .projected 160 78,
  .projected 160 79,
  .projected 160 80,
  .projected 160 81,
  .projected 160 82,
  .projected 160 83,
  .projected 160 84,
  .projected 160 85,
  .projected 160 86,
  .projected 160 87,
  .projected 160 88,
  .projected 160 89,
  .projected 160 90,
  .projected 160 91,
  .projected 160 92,
  .projected 160 93,
  .projected 160 94,
  .projected 160 95,
  .projected 160 96,
  .projected 160 97,
  .projected 160 98,
  .projected 160 99,
  .projected 160 100,
  .projected 160 101,
  .projected 160 102,
  .projected 160 103,
  .projected 160 104,
  .projected 160 105,
  .projected 160 106,
  .projected 160 107,
  .projected 160 108,
  .projected 160 109,
  .projected 160 110,
  .projected 160 111,
  .projected 160 112,
  .projected 160 113,
  .projected 160 114,
  .projected 160 115,
  .projected 160 116]

def otherModel_65_130 : Sat.Fmla := otherRefs_65_130.map otherInterpret

theorem otherMap_65_130 : otherRefs_65_130.map otherInterpret = otherModel_65_130 := rfl

theorem otherEq_65_130 : otherModel_65_130 = ThirteenPhaseSAT.other_refutation.node_65_130 := by
  rfl

def otherRefs_0_130 : List (ClauseReference 130) := otherRefs_0_65 ++ otherRefs_65_130

def otherModel_0_130 : Sat.Fmla := otherModel_0_65 ++ otherModel_65_130

theorem otherMap_0_130 : otherRefs_0_130.map otherInterpret = otherModel_0_130 := by
  change (otherRefs_0_65 ++ otherRefs_65_130).map otherInterpret = otherModel_0_65 ++ otherModel_65_130
  rw [List.map_append, otherMap_0_65, otherMap_65_130]

theorem otherEq_0_130 : otherModel_0_130 = ThirteenPhaseSAT.other_refutation.node_0_130 := by
  change otherModel_0_65 ++ otherModel_65_130 =
    ThirteenPhaseSAT.other_refutation.node_0_65 ++
      ThirteenPhaseSAT.other_refutation.node_65_130
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_0_65 otherEq_65_130

def otherRefs_130_195 : List (ClauseReference 130) := [
  .projected 160 117,
  .projected 160 118,
  .projected 160 119,
  .projected 160 120,
  .projected 160 121,
  .projected 160 122,
  .projected 160 123,
  .projected 160 124,
  .projected 160 125,
  .projected 160 126,
  .projected 160 127,
  .projected 161 0,
  .projected 161 1,
  .projected 161 2,
  .projected 161 3,
  .projected 161 4,
  .projected 161 5,
  .projected 161 6,
  .projected 161 7,
  .projected 161 8,
  .projected 161 9,
  .projected 161 10,
  .projected 161 11,
  .projected 161 12,
  .projected 161 13,
  .projected 161 14,
  .projected 161 15,
  .projected 161 16,
  .projected 161 17,
  .projected 161 18,
  .projected 161 19,
  .projected 161 20,
  .projected 161 21,
  .projected 161 22,
  .projected 161 23,
  .projected 161 24,
  .projected 161 25,
  .projected 161 26,
  .projected 161 27,
  .projected 161 28,
  .projected 161 29,
  .projected 161 30,
  .projected 161 31,
  .projected 161 32,
  .projected 161 33,
  .projected 161 34,
  .projected 161 35,
  .projected 161 36,
  .projected 161 37,
  .projected 161 38,
  .projected 161 39,
  .projected 161 40,
  .projected 161 41,
  .projected 161 42,
  .projected 161 43,
  .projected 161 44,
  .projected 161 45,
  .projected 161 46,
  .projected 161 47,
  .projected 161 48,
  .projected 161 49,
  .projected 161 50,
  .projected 161 51,
  .projected 161 52,
  .projected 161 53]

def otherModel_130_195 : Sat.Fmla := otherRefs_130_195.map otherInterpret

theorem otherMap_130_195 : otherRefs_130_195.map otherInterpret = otherModel_130_195 := rfl

theorem otherEq_130_195 : otherModel_130_195 = ThirteenPhaseSAT.other_refutation.node_130_195 := by
  rfl

def otherRefs_195_260 : List (ClauseReference 130) := [
  .projected 161 54,
  .projected 161 55,
  .projected 161 56,
  .projected 161 57,
  .projected 161 58,
  .projected 161 59,
  .projected 161 60,
  .projected 161 61,
  .projected 161 62,
  .projected 161 63,
  .projected 161 64,
  .projected 161 65,
  .projected 161 66,
  .projected 161 67,
  .projected 161 68,
  .projected 161 69,
  .projected 161 70,
  .projected 161 71,
  .projected 161 72,
  .projected 161 73,
  .projected 161 74,
  .projected 161 75,
  .projected 161 76,
  .projected 161 77,
  .projected 161 78,
  .projected 161 79,
  .projected 161 80,
  .projected 161 81,
  .projected 161 82,
  .projected 161 83,
  .projected 161 84,
  .projected 161 85,
  .projected 161 86,
  .projected 161 87,
  .projected 161 88,
  .projected 161 89,
  .projected 161 90,
  .projected 161 91,
  .projected 161 92,
  .projected 161 93,
  .projected 161 94,
  .projected 161 95,
  .projected 161 96,
  .projected 161 97,
  .projected 161 98,
  .projected 161 99,
  .projected 161 100,
  .projected 161 101,
  .projected 161 102,
  .projected 161 103,
  .projected 161 104,
  .projected 161 105,
  .projected 161 106,
  .projected 161 107,
  .projected 161 108,
  .projected 161 109,
  .projected 161 110,
  .projected 161 111,
  .projected 161 112,
  .projected 161 113,
  .projected 161 114,
  .projected 161 115,
  .projected 161 116,
  .projected 161 117,
  .projected 161 118]

def otherModel_195_260 : Sat.Fmla := otherRefs_195_260.map otherInterpret

theorem otherMap_195_260 : otherRefs_195_260.map otherInterpret = otherModel_195_260 := rfl

theorem otherEq_195_260 : otherModel_195_260 = ThirteenPhaseSAT.other_refutation.node_195_260 := by
  rfl

def otherRefs_130_260 : List (ClauseReference 130) := otherRefs_130_195 ++ otherRefs_195_260

def otherModel_130_260 : Sat.Fmla := otherModel_130_195 ++ otherModel_195_260

theorem otherMap_130_260 : otherRefs_130_260.map otherInterpret = otherModel_130_260 := by
  change (otherRefs_130_195 ++ otherRefs_195_260).map otherInterpret = otherModel_130_195 ++ otherModel_195_260
  rw [List.map_append, otherMap_130_195, otherMap_195_260]

theorem otherEq_130_260 : otherModel_130_260 = ThirteenPhaseSAT.other_refutation.node_130_260 := by
  change otherModel_130_195 ++ otherModel_195_260 =
    ThirteenPhaseSAT.other_refutation.node_130_195 ++
      ThirteenPhaseSAT.other_refutation.node_195_260
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_130_195 otherEq_195_260

def otherRefs_0_260 : List (ClauseReference 130) := otherRefs_0_130 ++ otherRefs_130_260

def otherModel_0_260 : Sat.Fmla := otherModel_0_130 ++ otherModel_130_260

theorem otherMap_0_260 : otherRefs_0_260.map otherInterpret = otherModel_0_260 := by
  change (otherRefs_0_130 ++ otherRefs_130_260).map otherInterpret = otherModel_0_130 ++ otherModel_130_260
  rw [List.map_append, otherMap_0_130, otherMap_130_260]

theorem otherEq_0_260 : otherModel_0_260 = ThirteenPhaseSAT.other_refutation.node_0_260 := by
  change otherModel_0_130 ++ otherModel_130_260 =
    ThirteenPhaseSAT.other_refutation.node_0_130 ++
      ThirteenPhaseSAT.other_refutation.node_130_260
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_0_130 otherEq_130_260

def otherRefs_260_325 : List (ClauseReference 130) := [
  .projected 161 119,
  .projected 161 120,
  .projected 161 121,
  .projected 161 122,
  .projected 161 123,
  .projected 161 124,
  .projected 161 125,
  .projected 161 126,
  .projected 161 127,
  .projected 162 0,
  .projected 162 1,
  .projected 162 2,
  .projected 162 3,
  .projected 162 4,
  .projected 162 5,
  .projected 162 6,
  .projected 162 7,
  .projected 162 8,
  .projected 162 9,
  .projected 162 10,
  .projected 162 11,
  .projected 162 12,
  .projected 162 13,
  .projected 162 14,
  .projected 162 15,
  .projected 162 16,
  .projected 162 17,
  .projected 162 18,
  .projected 162 19,
  .projected 162 20,
  .projected 162 21,
  .projected 162 22,
  .projected 162 23,
  .projected 162 24,
  .projected 162 25,
  .projected 162 26,
  .projected 162 27,
  .projected 162 28,
  .projected 162 29,
  .projected 162 30,
  .projected 162 31,
  .projected 162 32,
  .projected 162 33,
  .projected 162 34,
  .projected 162 35,
  .projected 162 36,
  .projected 162 37,
  .projected 162 38,
  .projected 162 39,
  .projected 162 40,
  .projected 162 41,
  .projected 162 42,
  .projected 162 43,
  .projected 162 44,
  .projected 162 45,
  .projected 162 46,
  .projected 162 47,
  .projected 162 48,
  .projected 162 49,
  .projected 162 50,
  .projected 162 51,
  .projected 162 52,
  .projected 162 53,
  .projected 162 54,
  .projected 162 55]

def otherModel_260_325 : Sat.Fmla := otherRefs_260_325.map otherInterpret

theorem otherMap_260_325 : otherRefs_260_325.map otherInterpret = otherModel_260_325 := rfl

theorem otherEq_260_325 : otherModel_260_325 = ThirteenPhaseSAT.other_refutation.node_260_325 := by
  rfl

def otherRefs_325_390 : List (ClauseReference 130) := [
  .projected 162 56,
  .projected 162 57,
  .projected 162 58,
  .projected 162 59,
  .projected 162 60,
  .projected 162 61,
  .projected 162 62,
  .projected 162 63,
  .projected 162 64,
  .projected 162 65,
  .projected 162 66,
  .projected 162 67,
  .projected 162 68,
  .projected 162 69,
  .projected 162 70,
  .projected 162 71,
  .projected 162 72,
  .projected 162 73,
  .projected 162 74,
  .projected 162 75,
  .projected 162 76,
  .projected 162 77,
  .projected 162 78,
  .projected 162 79,
  .projected 162 80,
  .projected 162 81,
  .projected 162 82,
  .projected 162 83,
  .projected 162 84,
  .projected 162 85,
  .projected 162 86,
  .projected 162 87,
  .projected 162 88,
  .projected 162 89,
  .projected 162 90,
  .projected 162 91,
  .projected 162 92,
  .projected 162 93,
  .projected 162 94,
  .projected 162 95,
  .projected 162 96,
  .projected 162 97,
  .projected 162 98,
  .projected 162 99,
  .projected 162 100,
  .projected 162 101,
  .projected 162 102,
  .projected 162 103,
  .projected 162 104,
  .projected 162 105,
  .projected 162 106,
  .projected 162 107,
  .projected 162 108,
  .projected 162 109,
  .projected 162 110,
  .projected 162 111,
  .projected 162 112,
  .projected 162 113,
  .projected 162 114,
  .projected 162 115,
  .projected 162 116,
  .projected 162 117,
  .projected 162 118,
  .projected 162 119,
  .projected 162 120]

def otherModel_325_390 : Sat.Fmla := otherRefs_325_390.map otherInterpret

theorem otherMap_325_390 : otherRefs_325_390.map otherInterpret = otherModel_325_390 := rfl

theorem otherEq_325_390 : otherModel_325_390 = ThirteenPhaseSAT.other_refutation.node_325_390 := by
  rfl

def otherRefs_260_390 : List (ClauseReference 130) := otherRefs_260_325 ++ otherRefs_325_390

def otherModel_260_390 : Sat.Fmla := otherModel_260_325 ++ otherModel_325_390

theorem otherMap_260_390 : otherRefs_260_390.map otherInterpret = otherModel_260_390 := by
  change (otherRefs_260_325 ++ otherRefs_325_390).map otherInterpret = otherModel_260_325 ++ otherModel_325_390
  rw [List.map_append, otherMap_260_325, otherMap_325_390]

theorem otherEq_260_390 : otherModel_260_390 = ThirteenPhaseSAT.other_refutation.node_260_390 := by
  change otherModel_260_325 ++ otherModel_325_390 =
    ThirteenPhaseSAT.other_refutation.node_260_325 ++
      ThirteenPhaseSAT.other_refutation.node_325_390
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_260_325 otherEq_325_390

def otherRefs_390_455 : List (ClauseReference 130) := [
  .projected 162 121,
  .projected 162 122,
  .projected 162 123,
  .projected 162 124,
  .projected 162 125,
  .projected 162 126,
  .projected 162 127,
  .projected 163 0,
  .projected 163 1,
  .projected 163 2,
  .projected 163 3,
  .projected 163 4,
  .projected 163 5,
  .projected 163 6,
  .projected 163 7,
  .projected 163 8,
  .projected 163 9,
  .projected 163 10,
  .projected 163 11,
  .projected 163 12,
  .projected 163 13,
  .projected 163 14,
  .projected 163 15,
  .projected 163 16,
  .projected 163 17,
  .projected 163 18,
  .projected 163 19,
  .projected 163 20,
  .projected 163 21,
  .projected 163 22,
  .projected 163 23,
  .projected 163 24,
  .projected 163 25,
  .projected 163 26,
  .projected 163 27,
  .projected 163 28,
  .projected 163 29,
  .projected 163 30,
  .projected 163 31,
  .projected 163 32,
  .projected 163 33,
  .projected 163 34,
  .projected 163 35,
  .projected 163 36,
  .projected 163 37,
  .projected 163 38,
  .projected 163 39,
  .projected 163 40,
  .projected 163 41,
  .projected 163 42,
  .projected 163 43,
  .projected 163 44,
  .projected 163 45,
  .projected 163 46,
  .projected 163 47,
  .projected 163 48,
  .projected 163 49,
  .projected 163 50,
  .projected 163 51,
  .projected 163 52,
  .projected 163 53,
  .projected 163 54,
  .projected 163 55,
  .projected 163 56,
  .projected 163 57]

def otherModel_390_455 : Sat.Fmla := otherRefs_390_455.map otherInterpret

theorem otherMap_390_455 : otherRefs_390_455.map otherInterpret = otherModel_390_455 := rfl

theorem otherEq_390_455 : otherModel_390_455 = ThirteenPhaseSAT.other_refutation.node_390_455 := by
  rfl

def otherRefs_455_520 : List (ClauseReference 130) := [
  .projected 163 58,
  .projected 163 59,
  .projected 163 60,
  .projected 163 61,
  .projected 163 62,
  .projected 163 63,
  .projected 163 64,
  .projected 163 65,
  .projected 163 66,
  .projected 163 67,
  .projected 163 68,
  .projected 163 69,
  .projected 163 70,
  .projected 163 71,
  .projected 163 72,
  .projected 163 73,
  .projected 163 74,
  .projected 163 75,
  .projected 163 76,
  .projected 163 77,
  .projected 163 78,
  .projected 163 79,
  .projected 163 80,
  .projected 163 81,
  .projected 163 82,
  .projected 163 83,
  .projected 163 84,
  .projected 163 85,
  .projected 163 86,
  .projected 163 87,
  .projected 163 88,
  .projected 163 89,
  .projected 163 90,
  .projected 163 91,
  .projected 163 92,
  .projected 163 93,
  .projected 163 94,
  .projected 163 95,
  .projected 163 96,
  .projected 163 97,
  .projected 163 98,
  .projected 163 99,
  .projected 163 100,
  .projected 163 101,
  .projected 163 102,
  .projected 163 103,
  .projected 163 104,
  .projected 163 105,
  .projected 163 106,
  .projected 163 107,
  .projected 163 108,
  .projected 163 109,
  .projected 163 110,
  .projected 163 111,
  .projected 163 112,
  .projected 163 113,
  .projected 163 114,
  .projected 163 115,
  .projected 163 116,
  .projected 163 117,
  .projected 163 118,
  .projected 163 119,
  .projected 163 120,
  .projected 163 121,
  .projected 163 122]

def otherModel_455_520 : Sat.Fmla := otherRefs_455_520.map otherInterpret

theorem otherMap_455_520 : otherRefs_455_520.map otherInterpret = otherModel_455_520 := rfl

theorem otherEq_455_520 : otherModel_455_520 = ThirteenPhaseSAT.other_refutation.node_455_520 := by
  rfl

def otherRefs_390_520 : List (ClauseReference 130) := otherRefs_390_455 ++ otherRefs_455_520

def otherModel_390_520 : Sat.Fmla := otherModel_390_455 ++ otherModel_455_520

theorem otherMap_390_520 : otherRefs_390_520.map otherInterpret = otherModel_390_520 := by
  change (otherRefs_390_455 ++ otherRefs_455_520).map otherInterpret = otherModel_390_455 ++ otherModel_455_520
  rw [List.map_append, otherMap_390_455, otherMap_455_520]

theorem otherEq_390_520 : otherModel_390_520 = ThirteenPhaseSAT.other_refutation.node_390_520 := by
  change otherModel_390_455 ++ otherModel_455_520 =
    ThirteenPhaseSAT.other_refutation.node_390_455 ++
      ThirteenPhaseSAT.other_refutation.node_455_520
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_390_455 otherEq_455_520

def otherRefs_260_520 : List (ClauseReference 130) := otherRefs_260_390 ++ otherRefs_390_520

def otherModel_260_520 : Sat.Fmla := otherModel_260_390 ++ otherModel_390_520

theorem otherMap_260_520 : otherRefs_260_520.map otherInterpret = otherModel_260_520 := by
  change (otherRefs_260_390 ++ otherRefs_390_520).map otherInterpret = otherModel_260_390 ++ otherModel_390_520
  rw [List.map_append, otherMap_260_390, otherMap_390_520]

theorem otherEq_260_520 : otherModel_260_520 = ThirteenPhaseSAT.other_refutation.node_260_520 := by
  change otherModel_260_390 ++ otherModel_390_520 =
    ThirteenPhaseSAT.other_refutation.node_260_390 ++
      ThirteenPhaseSAT.other_refutation.node_390_520
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_260_390 otherEq_390_520

def otherRefs_0_520 : List (ClauseReference 130) := otherRefs_0_260 ++ otherRefs_260_520

def otherModel_0_520 : Sat.Fmla := otherModel_0_260 ++ otherModel_260_520

theorem otherMap_0_520 : otherRefs_0_520.map otherInterpret = otherModel_0_520 := by
  change (otherRefs_0_260 ++ otherRefs_260_520).map otherInterpret = otherModel_0_260 ++ otherModel_260_520
  rw [List.map_append, otherMap_0_260, otherMap_260_520]

theorem otherEq_0_520 : otherModel_0_520 = ThirteenPhaseSAT.other_refutation.node_0_520 := by
  change otherModel_0_260 ++ otherModel_260_520 =
    ThirteenPhaseSAT.other_refutation.node_0_260 ++
      ThirteenPhaseSAT.other_refutation.node_260_520
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_0_260 otherEq_260_520

def otherRefs_520_585 : List (ClauseReference 130) := [
  .projected 163 123,
  .projected 163 124,
  .projected 163 125,
  .projected 163 126,
  .projected 163 127,
  .projected 164 0,
  .projected 164 1,
  .projected 164 2,
  .projected 164 3,
  .projected 164 4,
  .projected 164 5,
  .projected 164 6,
  .projected 164 7,
  .projected 164 8,
  .projected 164 9,
  .projected 164 10,
  .projected 164 11,
  .projected 164 12,
  .projected 164 13,
  .projected 164 14,
  .projected 164 15,
  .projected 164 16,
  .projected 164 17,
  .projected 164 18,
  .projected 164 19,
  .projected 164 20,
  .projected 164 21,
  .projected 164 22,
  .projected 164 23,
  .projected 164 24,
  .projected 164 25,
  .projected 164 26,
  .projected 164 27,
  .projected 164 28,
  .projected 164 29,
  .projected 164 30,
  .projected 164 31,
  .projected 164 32,
  .projected 164 33,
  .projected 164 34,
  .projected 164 35,
  .projected 164 36,
  .projected 164 37,
  .projected 164 38,
  .projected 164 39,
  .projected 164 40,
  .projected 164 41,
  .projected 164 42,
  .projected 164 43,
  .projected 164 44,
  .projected 164 45,
  .projected 164 46,
  .projected 164 47,
  .projected 164 48,
  .projected 164 49,
  .projected 164 50,
  .projected 164 51,
  .projected 164 52,
  .projected 164 53,
  .projected 164 54,
  .projected 164 55,
  .projected 164 56,
  .projected 164 57,
  .projected 164 58,
  .projected 164 59]

def otherModel_520_585 : Sat.Fmla := otherRefs_520_585.map otherInterpret

theorem otherMap_520_585 : otherRefs_520_585.map otherInterpret = otherModel_520_585 := rfl

theorem otherEq_520_585 : otherModel_520_585 = ThirteenPhaseSAT.other_refutation.node_520_585 := by
  rfl

def otherRefs_585_650 : List (ClauseReference 130) := [
  .projected 164 60,
  .projected 164 61,
  .projected 164 62,
  .projected 164 63,
  .projected 164 64,
  .projected 164 65,
  .projected 164 66,
  .projected 164 67,
  .projected 164 68,
  .projected 164 69,
  .projected 164 70,
  .projected 164 71,
  .projected 164 72,
  .projected 164 73,
  .projected 164 74,
  .projected 164 75,
  .projected 164 76,
  .projected 164 77,
  .projected 164 78,
  .projected 164 79,
  .projected 164 80,
  .projected 164 81,
  .projected 164 82,
  .projected 164 83,
  .projected 164 84,
  .projected 164 85,
  .projected 164 86,
  .projected 164 87,
  .projected 164 88,
  .projected 164 89,
  .projected 164 90,
  .projected 164 91,
  .projected 164 92,
  .projected 164 93,
  .projected 164 94,
  .projected 164 95,
  .projected 164 96,
  .projected 164 97,
  .projected 164 98,
  .projected 164 99,
  .projected 164 100,
  .projected 164 101,
  .projected 164 102,
  .projected 164 103,
  .projected 164 104,
  .projected 164 105,
  .projected 164 106,
  .projected 164 107,
  .projected 164 108,
  .projected 164 109,
  .projected 164 110,
  .projected 164 111,
  .projected 164 112,
  .projected 164 113,
  .projected 164 114,
  .projected 164 115,
  .projected 164 116,
  .projected 164 117,
  .projected 164 118,
  .projected 164 119,
  .projected 164 120,
  .projected 164 121,
  .projected 164 122,
  .projected 164 123,
  .projected 164 124]

def otherModel_585_650 : Sat.Fmla := otherRefs_585_650.map otherInterpret

theorem otherMap_585_650 : otherRefs_585_650.map otherInterpret = otherModel_585_650 := rfl

theorem otherEq_585_650 : otherModel_585_650 = ThirteenPhaseSAT.other_refutation.node_585_650 := by
  rfl

def otherRefs_520_650 : List (ClauseReference 130) := otherRefs_520_585 ++ otherRefs_585_650

def otherModel_520_650 : Sat.Fmla := otherModel_520_585 ++ otherModel_585_650

theorem otherMap_520_650 : otherRefs_520_650.map otherInterpret = otherModel_520_650 := by
  change (otherRefs_520_585 ++ otherRefs_585_650).map otherInterpret = otherModel_520_585 ++ otherModel_585_650
  rw [List.map_append, otherMap_520_585, otherMap_585_650]

theorem otherEq_520_650 : otherModel_520_650 = ThirteenPhaseSAT.other_refutation.node_520_650 := by
  change otherModel_520_585 ++ otherModel_585_650 =
    ThirteenPhaseSAT.other_refutation.node_520_585 ++
      ThirteenPhaseSAT.other_refutation.node_585_650
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_520_585 otherEq_585_650

def otherRefs_650_715 : List (ClauseReference 130) := [
  .projected 164 125,
  .projected 164 126,
  .projected 164 127,
  .projected 165 0,
  .projected 165 1,
  .projected 165 2,
  .projected 165 3,
  .projected 165 4,
  .projected 165 5,
  .projected 165 6,
  .projected 165 7,
  .projected 165 8,
  .projected 165 9,
  .projected 165 10,
  .projected 165 11,
  .projected 165 12,
  .projected 165 13,
  .projected 165 14,
  .projected 165 15,
  .projected 165 16,
  .projected 165 17,
  .projected 165 18,
  .projected 165 19,
  .projected 165 20,
  .projected 165 21,
  .projected 165 22,
  .projected 165 23,
  .projected 165 24,
  .projected 165 25,
  .projected 165 26,
  .projected 165 27,
  .projected 165 28,
  .projected 165 29,
  .projected 165 30,
  .projected 165 31,
  .projected 165 32,
  .projected 165 33,
  .projected 165 34,
  .projected 165 35,
  .projected 165 36,
  .projected 165 37,
  .projected 165 38,
  .projected 165 39,
  .projected 165 40,
  .projected 165 41,
  .projected 165 42,
  .projected 165 43,
  .projected 165 44,
  .projected 165 45,
  .projected 165 46,
  .projected 165 47,
  .projected 165 48,
  .projected 165 49,
  .projected 165 50,
  .projected 165 51,
  .projected 165 52,
  .projected 165 53,
  .projected 165 54,
  .projected 165 55,
  .projected 165 56,
  .projected 165 57,
  .projected 165 58,
  .projected 165 59,
  .projected 165 60,
  .projected 165 61]

def otherModel_650_715 : Sat.Fmla := otherRefs_650_715.map otherInterpret

theorem otherMap_650_715 : otherRefs_650_715.map otherInterpret = otherModel_650_715 := rfl

theorem otherEq_650_715 : otherModel_650_715 = ThirteenPhaseSAT.other_refutation.node_650_715 := by
  rfl

def otherRefs_715_780 : List (ClauseReference 130) := [
  .projected 165 62,
  .projected 165 63,
  .projected 165 64,
  .projected 165 65,
  .projected 165 66,
  .projected 165 67,
  .projected 165 68,
  .projected 165 69,
  .projected 165 70,
  .projected 165 71,
  .projected 165 72,
  .projected 165 73,
  .projected 165 74,
  .projected 165 75,
  .projected 165 76,
  .projected 165 77,
  .projected 165 78,
  .projected 165 79,
  .projected 165 80,
  .projected 165 81,
  .projected 165 82,
  .projected 165 83,
  .projected 165 84,
  .projected 165 85,
  .projected 165 86,
  .projected 165 87,
  .projected 165 88,
  .projected 165 89,
  .projected 165 90,
  .projected 165 91,
  .projected 165 92,
  .projected 165 93,
  .projected 165 94,
  .projected 165 95,
  .projected 165 96,
  .projected 165 97,
  .projected 165 98,
  .projected 165 99,
  .projected 165 100,
  .projected 165 101,
  .projected 165 102,
  .projected 165 103,
  .projected 165 104,
  .projected 165 105,
  .projected 165 106,
  .projected 165 107,
  .projected 165 108,
  .projected 165 109,
  .projected 165 110,
  .projected 165 111,
  .projected 165 112,
  .projected 165 113,
  .projected 165 114,
  .projected 165 115,
  .projected 165 116,
  .projected 165 117,
  .projected 165 118,
  .projected 165 119,
  .projected 165 120,
  .projected 165 121,
  .projected 165 122,
  .projected 165 123,
  .projected 165 124,
  .projected 165 125,
  .projected 165 126]

def otherModel_715_780 : Sat.Fmla := otherRefs_715_780.map otherInterpret

theorem otherMap_715_780 : otherRefs_715_780.map otherInterpret = otherModel_715_780 := rfl

theorem otherEq_715_780 : otherModel_715_780 = ThirteenPhaseSAT.other_refutation.node_715_780 := by
  rfl

def otherRefs_650_780 : List (ClauseReference 130) := otherRefs_650_715 ++ otherRefs_715_780

def otherModel_650_780 : Sat.Fmla := otherModel_650_715 ++ otherModel_715_780

theorem otherMap_650_780 : otherRefs_650_780.map otherInterpret = otherModel_650_780 := by
  change (otherRefs_650_715 ++ otherRefs_715_780).map otherInterpret = otherModel_650_715 ++ otherModel_715_780
  rw [List.map_append, otherMap_650_715, otherMap_715_780]

theorem otherEq_650_780 : otherModel_650_780 = ThirteenPhaseSAT.other_refutation.node_650_780 := by
  change otherModel_650_715 ++ otherModel_715_780 =
    ThirteenPhaseSAT.other_refutation.node_650_715 ++
      ThirteenPhaseSAT.other_refutation.node_715_780
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_650_715 otherEq_715_780

def otherRefs_520_780 : List (ClauseReference 130) := otherRefs_520_650 ++ otherRefs_650_780

def otherModel_520_780 : Sat.Fmla := otherModel_520_650 ++ otherModel_650_780

theorem otherMap_520_780 : otherRefs_520_780.map otherInterpret = otherModel_520_780 := by
  change (otherRefs_520_650 ++ otherRefs_650_780).map otherInterpret = otherModel_520_650 ++ otherModel_650_780
  rw [List.map_append, otherMap_520_650, otherMap_650_780]

theorem otherEq_520_780 : otherModel_520_780 = ThirteenPhaseSAT.other_refutation.node_520_780 := by
  change otherModel_520_650 ++ otherModel_650_780 =
    ThirteenPhaseSAT.other_refutation.node_520_650 ++
      ThirteenPhaseSAT.other_refutation.node_650_780
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_520_650 otherEq_650_780

def otherRefs_780_845 : List (ClauseReference 130) := [
  .projected 165 127,
  .projected 166 0,
  .projected 166 1,
  .projected 166 2,
  .projected 166 3,
  .projected 166 4,
  .projected 166 5,
  .projected 166 6,
  .projected 166 7,
  .projected 166 8,
  .projected 166 9,
  .projected 166 10,
  .projected 166 11,
  .projected 166 12,
  .projected 166 13,
  .projected 166 14,
  .projected 166 15,
  .projected 166 16,
  .projected 166 17,
  .projected 166 18,
  .projected 166 19,
  .projected 166 20,
  .projected 166 21,
  .projected 166 22,
  .projected 166 23,
  .projected 166 24,
  .projected 166 25,
  .projected 166 26,
  .projected 166 27,
  .projected 166 28,
  .projected 166 29,
  .projected 166 30,
  .projected 166 31,
  .projected 166 32,
  .projected 166 33,
  .projected 166 34,
  .projected 166 35,
  .projected 166 36,
  .projected 166 37,
  .projected 166 38,
  .projected 166 39,
  .projected 166 40,
  .projected 166 41,
  .projected 166 42,
  .projected 166 43,
  .projected 166 44,
  .projected 166 45,
  .projected 166 46,
  .projected 166 47,
  .projected 166 48,
  .projected 166 49,
  .projected 166 50,
  .projected 166 51,
  .projected 166 52,
  .projected 166 53,
  .projected 166 54,
  .projected 166 55,
  .projected 166 56,
  .projected 166 57,
  .projected 166 58,
  .projected 166 59,
  .projected 166 60,
  .projected 166 61,
  .projected 166 62,
  .projected 166 63]

def otherModel_780_845 : Sat.Fmla := otherRefs_780_845.map otherInterpret

theorem otherMap_780_845 : otherRefs_780_845.map otherInterpret = otherModel_780_845 := rfl

theorem otherEq_780_845 : otherModel_780_845 = ThirteenPhaseSAT.other_refutation.node_780_845 := by
  rfl

def otherRefs_845_910 : List (ClauseReference 130) := [
  .projected 166 64,
  .projected 166 65,
  .projected 166 66,
  .projected 166 67,
  .projected 166 68,
  .projected 166 69,
  .projected 166 70,
  .projected 166 71,
  .projected 166 72,
  .projected 166 73,
  .projected 166 74,
  .projected 166 75,
  .projected 166 76,
  .projected 166 77,
  .projected 166 78,
  .projected 166 79,
  .projected 166 80,
  .projected 166 81,
  .projected 166 82,
  .projected 166 83,
  .projected 166 84,
  .projected 166 85,
  .projected 166 86,
  .projected 166 87,
  .projected 166 88,
  .projected 166 89,
  .projected 166 90,
  .projected 166 91,
  .projected 166 92,
  .projected 166 93,
  .projected 166 94,
  .projected 166 95,
  .projected 166 96,
  .projected 166 97,
  .projected 166 98,
  .projected 166 99,
  .projected 166 100,
  .projected 166 101,
  .projected 166 102,
  .projected 166 103,
  .projected 166 104,
  .projected 166 105,
  .projected 166 106,
  .projected 166 107,
  .projected 166 108,
  .projected 166 109,
  .projected 166 110,
  .projected 166 111,
  .projected 166 112,
  .projected 166 113,
  .projected 166 114,
  .projected 166 115,
  .projected 166 116,
  .projected 166 117,
  .projected 166 118,
  .projected 166 119,
  .projected 166 120,
  .projected 166 121,
  .projected 166 122,
  .projected 166 123,
  .projected 166 124,
  .projected 166 125,
  .projected 166 126,
  .projected 166 127,
  .projected 167 0]

def otherModel_845_910 : Sat.Fmla := otherRefs_845_910.map otherInterpret

theorem otherMap_845_910 : otherRefs_845_910.map otherInterpret = otherModel_845_910 := rfl

theorem otherEq_845_910 : otherModel_845_910 = ThirteenPhaseSAT.other_refutation.node_845_910 := by
  rfl

def otherRefs_780_910 : List (ClauseReference 130) := otherRefs_780_845 ++ otherRefs_845_910

def otherModel_780_910 : Sat.Fmla := otherModel_780_845 ++ otherModel_845_910

theorem otherMap_780_910 : otherRefs_780_910.map otherInterpret = otherModel_780_910 := by
  change (otherRefs_780_845 ++ otherRefs_845_910).map otherInterpret = otherModel_780_845 ++ otherModel_845_910
  rw [List.map_append, otherMap_780_845, otherMap_845_910]

theorem otherEq_780_910 : otherModel_780_910 = ThirteenPhaseSAT.other_refutation.node_780_910 := by
  change otherModel_780_845 ++ otherModel_845_910 =
    ThirteenPhaseSAT.other_refutation.node_780_845 ++
      ThirteenPhaseSAT.other_refutation.node_845_910
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_780_845 otherEq_845_910

def otherRefs_910_975 : List (ClauseReference 130) := [
  .projected 167 1,
  .projected 167 2,
  .projected 167 3,
  .projected 167 4,
  .projected 167 5,
  .projected 167 6,
  .projected 167 7,
  .projected 167 8,
  .projected 167 9,
  .projected 167 10,
  .projected 167 11,
  .projected 167 12,
  .projected 167 13,
  .projected 167 14,
  .projected 167 15,
  .projected 167 16,
  .projected 167 17,
  .projected 167 18,
  .projected 167 19,
  .projected 167 20,
  .projected 167 21,
  .projected 167 22,
  .projected 167 23,
  .projected 167 24,
  .projected 167 25,
  .projected 167 26,
  .projected 167 27,
  .projected 167 28,
  .projected 167 29,
  .projected 167 30,
  .projected 167 31,
  .projected 167 32,
  .projected 167 33,
  .projected 167 34,
  .projected 167 35,
  .projected 167 36,
  .projected 167 37,
  .projected 167 38,
  .projected 167 39,
  .projected 167 40,
  .projected 167 41,
  .projected 167 42,
  .projected 167 43,
  .projected 167 44,
  .projected 167 45,
  .projected 167 46,
  .projected 167 47,
  .projected 167 48,
  .projected 167 49,
  .projected 167 50,
  .projected 167 51,
  .projected 167 52,
  .projected 167 53,
  .projected 167 54,
  .projected 167 55,
  .projected 167 56,
  .projected 167 57,
  .projected 167 58,
  .projected 167 59,
  .projected 167 60,
  .projected 167 61,
  .projected 167 62,
  .projected 167 63,
  .projected 167 64,
  .projected 167 65]

def otherModel_910_975 : Sat.Fmla := otherRefs_910_975.map otherInterpret

theorem otherMap_910_975 : otherRefs_910_975.map otherInterpret = otherModel_910_975 := rfl

theorem otherEq_910_975 : otherModel_910_975 = ThirteenPhaseSAT.other_refutation.node_910_975 := by
  rfl

def otherRefs_975_1040 : List (ClauseReference 130) := [
  .projected 167 66,
  .projected 167 67,
  .projected 167 68,
  .projected 167 69,
  .projected 167 70,
  .projected 167 71,
  .projected 167 72,
  .projected 167 73,
  .projected 167 74,
  .projected 167 75,
  .projected 167 76,
  .projected 167 77,
  .projected 167 78,
  .projected 167 79,
  .projected 167 80,
  .projected 167 81,
  .projected 167 82,
  .projected 167 83,
  .projected 167 84,
  .projected 167 85,
  .projected 167 86,
  .projected 167 87,
  .projected 167 88,
  .projected 167 89,
  .projected 167 90,
  .projected 167 91,
  .projected 167 92,
  .projected 167 93,
  .projected 167 94,
  .projected 167 95,
  .projected 167 96,
  .projected 167 97,
  .projected 167 98,
  .projected 167 99,
  .projected 167 100,
  .projected 167 101,
  .projected 167 102,
  .projected 167 103,
  .projected 167 104,
  .projected 167 105,
  .projected 167 106,
  .projected 167 107,
  .projected 167 108,
  .projected 167 109,
  .projected 167 110,
  .projected 167 111,
  .projected 167 112,
  .projected 167 113,
  .projected 167 114,
  .projected 167 115,
  .projected 167 116,
  .projected 167 117,
  .projected 167 118,
  .projected 167 119,
  .projected 167 120,
  .projected 167 121,
  .projected 167 122,
  .projected 167 123,
  .projected 167 124,
  .projected 167 125,
  .projected 167 126,
  .projected 167 127,
  .projected 168 0,
  .projected 168 1,
  .projected 168 2]

def otherModel_975_1040 : Sat.Fmla := otherRefs_975_1040.map otherInterpret

theorem otherMap_975_1040 : otherRefs_975_1040.map otherInterpret = otherModel_975_1040 := rfl

theorem otherEq_975_1040 : otherModel_975_1040 = ThirteenPhaseSAT.other_refutation.node_975_1040 := by
  rfl

def otherRefs_910_1040 : List (ClauseReference 130) := otherRefs_910_975 ++ otherRefs_975_1040

def otherModel_910_1040 : Sat.Fmla := otherModel_910_975 ++ otherModel_975_1040

theorem otherMap_910_1040 : otherRefs_910_1040.map otherInterpret = otherModel_910_1040 := by
  change (otherRefs_910_975 ++ otherRefs_975_1040).map otherInterpret = otherModel_910_975 ++ otherModel_975_1040
  rw [List.map_append, otherMap_910_975, otherMap_975_1040]

theorem otherEq_910_1040 : otherModel_910_1040 = ThirteenPhaseSAT.other_refutation.node_910_1040 := by
  change otherModel_910_975 ++ otherModel_975_1040 =
    ThirteenPhaseSAT.other_refutation.node_910_975 ++
      ThirteenPhaseSAT.other_refutation.node_975_1040
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_910_975 otherEq_975_1040

def otherRefs_780_1040 : List (ClauseReference 130) := otherRefs_780_910 ++ otherRefs_910_1040

def otherModel_780_1040 : Sat.Fmla := otherModel_780_910 ++ otherModel_910_1040

theorem otherMap_780_1040 : otherRefs_780_1040.map otherInterpret = otherModel_780_1040 := by
  change (otherRefs_780_910 ++ otherRefs_910_1040).map otherInterpret = otherModel_780_910 ++ otherModel_910_1040
  rw [List.map_append, otherMap_780_910, otherMap_910_1040]

theorem otherEq_780_1040 : otherModel_780_1040 = ThirteenPhaseSAT.other_refutation.node_780_1040 := by
  change otherModel_780_910 ++ otherModel_910_1040 =
    ThirteenPhaseSAT.other_refutation.node_780_910 ++
      ThirteenPhaseSAT.other_refutation.node_910_1040
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_780_910 otherEq_910_1040

def otherRefs_520_1040 : List (ClauseReference 130) := otherRefs_520_780 ++ otherRefs_780_1040

def otherModel_520_1040 : Sat.Fmla := otherModel_520_780 ++ otherModel_780_1040

theorem otherMap_520_1040 : otherRefs_520_1040.map otherInterpret = otherModel_520_1040 := by
  change (otherRefs_520_780 ++ otherRefs_780_1040).map otherInterpret = otherModel_520_780 ++ otherModel_780_1040
  rw [List.map_append, otherMap_520_780, otherMap_780_1040]

theorem otherEq_520_1040 : otherModel_520_1040 = ThirteenPhaseSAT.other_refutation.node_520_1040 := by
  change otherModel_520_780 ++ otherModel_780_1040 =
    ThirteenPhaseSAT.other_refutation.node_520_780 ++
      ThirteenPhaseSAT.other_refutation.node_780_1040
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_520_780 otherEq_780_1040

def otherRefs_0_1040 : List (ClauseReference 130) := otherRefs_0_520 ++ otherRefs_520_1040

def otherModel_0_1040 : Sat.Fmla := otherModel_0_520 ++ otherModel_520_1040

theorem otherMap_0_1040 : otherRefs_0_1040.map otherInterpret = otherModel_0_1040 := by
  change (otherRefs_0_520 ++ otherRefs_520_1040).map otherInterpret = otherModel_0_520 ++ otherModel_520_1040
  rw [List.map_append, otherMap_0_520, otherMap_520_1040]

theorem otherEq_0_1040 : otherModel_0_1040 = ThirteenPhaseSAT.other_refutation.node_0_1040 := by
  change otherModel_0_520 ++ otherModel_520_1040 =
    ThirteenPhaseSAT.other_refutation.node_0_520 ++
      ThirteenPhaseSAT.other_refutation.node_520_1040
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_0_520 otherEq_520_1040

def otherRefs_1040_1105 : List (ClauseReference 130) := [
  .projected 168 3,
  .projected 168 4,
  .projected 168 5,
  .projected 168 6,
  .projected 168 7,
  .projected 168 8,
  .projected 168 9,
  .projected 168 10,
  .projected 168 11,
  .projected 168 12,
  .projected 168 13,
  .projected 168 14,
  .projected 168 15,
  .projected 168 16,
  .projected 168 17,
  .projected 168 18,
  .projected 168 19,
  .projected 168 20,
  .projected 168 21,
  .projected 168 22,
  .projected 168 23,
  .projected 168 24,
  .projected 168 25,
  .projected 168 26,
  .projected 168 27,
  .projected 168 28,
  .projected 168 29,
  .projected 168 30,
  .projected 168 31,
  .projected 168 32,
  .projected 168 33,
  .projected 168 34,
  .projected 168 35,
  .projected 168 36,
  .projected 168 37,
  .projected 168 38,
  .projected 168 39,
  .projected 168 40,
  .projected 168 41,
  .projected 168 42,
  .projected 168 43,
  .projected 168 44,
  .projected 168 45,
  .projected 168 46,
  .projected 168 47,
  .projected 168 48,
  .projected 168 49,
  .projected 168 50,
  .projected 168 51,
  .projected 168 52,
  .projected 168 53,
  .projected 168 54,
  .projected 168 55,
  .projected 168 56,
  .projected 168 57,
  .projected 168 58,
  .projected 168 59,
  .projected 168 60,
  .projected 168 61,
  .projected 168 62,
  .projected 168 63,
  .projected 168 64,
  .projected 168 65,
  .projected 168 66,
  .projected 168 67]

def otherModel_1040_1105 : Sat.Fmla := otherRefs_1040_1105.map otherInterpret

theorem otherMap_1040_1105 : otherRefs_1040_1105.map otherInterpret = otherModel_1040_1105 := rfl

theorem otherEq_1040_1105 : otherModel_1040_1105 = ThirteenPhaseSAT.other_refutation.node_1040_1105 := by
  rfl

def otherRefs_1105_1170 : List (ClauseReference 130) := [
  .projected 168 68,
  .projected 168 69,
  .projected 168 70,
  .projected 168 71,
  .projected 168 72,
  .projected 168 73,
  .projected 168 74,
  .projected 168 75,
  .projected 168 76,
  .projected 168 77,
  .projected 168 78,
  .projected 168 79,
  .projected 168 80,
  .projected 168 81,
  .projected 168 82,
  .projected 168 83,
  .projected 168 84,
  .projected 168 85,
  .projected 168 86,
  .projected 168 87,
  .projected 168 88,
  .projected 168 89,
  .projected 168 90,
  .projected 168 91,
  .projected 168 92,
  .projected 168 93,
  .projected 168 94,
  .projected 168 95,
  .projected 168 96,
  .projected 168 97,
  .projected 168 98,
  .projected 168 99,
  .projected 168 100,
  .projected 168 101,
  .projected 168 102,
  .projected 168 103,
  .projected 168 104,
  .projected 168 105,
  .projected 168 106,
  .projected 168 107,
  .projected 168 108,
  .projected 168 109,
  .projected 168 110,
  .projected 168 111,
  .projected 168 112,
  .projected 168 113,
  .projected 168 114,
  .projected 168 115,
  .projected 168 116,
  .projected 168 117,
  .projected 168 118,
  .projected 168 119,
  .projected 168 120,
  .projected 168 121,
  .projected 168 122,
  .projected 168 123,
  .projected 168 124,
  .projected 168 125,
  .projected 168 126,
  .projected 168 127,
  .projected 169 0,
  .projected 169 1,
  .projected 169 2,
  .projected 169 3,
  .projected 169 4]

def otherModel_1105_1170 : Sat.Fmla := otherRefs_1105_1170.map otherInterpret

theorem otherMap_1105_1170 : otherRefs_1105_1170.map otherInterpret = otherModel_1105_1170 := rfl

theorem otherEq_1105_1170 : otherModel_1105_1170 = ThirteenPhaseSAT.other_refutation.node_1105_1170 := by
  rfl

def otherRefs_1040_1170 : List (ClauseReference 130) := otherRefs_1040_1105 ++ otherRefs_1105_1170

def otherModel_1040_1170 : Sat.Fmla := otherModel_1040_1105 ++ otherModel_1105_1170

theorem otherMap_1040_1170 : otherRefs_1040_1170.map otherInterpret = otherModel_1040_1170 := by
  change (otherRefs_1040_1105 ++ otherRefs_1105_1170).map otherInterpret = otherModel_1040_1105 ++ otherModel_1105_1170
  rw [List.map_append, otherMap_1040_1105, otherMap_1105_1170]

theorem otherEq_1040_1170 : otherModel_1040_1170 = ThirteenPhaseSAT.other_refutation.node_1040_1170 := by
  change otherModel_1040_1105 ++ otherModel_1105_1170 =
    ThirteenPhaseSAT.other_refutation.node_1040_1105 ++
      ThirteenPhaseSAT.other_refutation.node_1105_1170
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1040_1105 otherEq_1105_1170

def otherRefs_1170_1235 : List (ClauseReference 130) := [
  .projected 169 5,
  .projected 169 6,
  .projected 169 7,
  .projected 169 8,
  .projected 169 9,
  .projected 169 10,
  .projected 169 11,
  .projected 169 12,
  .projected 169 13,
  .projected 169 14,
  .projected 169 15,
  .projected 169 16,
  .projected 169 17,
  .projected 169 18,
  .projected 169 19,
  .projected 169 20,
  .projected 169 21,
  .projected 169 22,
  .projected 169 23,
  .projected 169 24,
  .projected 169 25,
  .projected 169 26,
  .projected 169 27,
  .projected 169 28,
  .projected 169 29,
  .projected 169 30,
  .projected 169 31,
  .projected 169 32,
  .projected 169 33,
  .projected 169 34,
  .projected 169 35,
  .projected 169 36,
  .projected 169 37,
  .projected 169 38,
  .projected 169 39,
  .projected 169 40,
  .projected 169 41,
  .projected 169 42,
  .projected 169 43,
  .projected 169 44,
  .projected 169 45,
  .projected 169 46,
  .projected 169 47,
  .projected 169 48,
  .projected 169 49,
  .projected 169 50,
  .projected 169 51,
  .projected 169 52,
  .projected 169 53,
  .projected 169 54,
  .projected 169 55,
  .projected 169 56,
  .projected 169 57,
  .projected 169 58,
  .projected 169 59,
  .projected 169 60,
  .projected 169 61,
  .projected 169 62,
  .projected 169 63,
  .projected 169 64,
  .projected 169 65,
  .projected 169 66,
  .projected 169 67,
  .projected 169 68,
  .projected 169 69]

def otherModel_1170_1235 : Sat.Fmla := otherRefs_1170_1235.map otherInterpret

theorem otherMap_1170_1235 : otherRefs_1170_1235.map otherInterpret = otherModel_1170_1235 := rfl

theorem otherEq_1170_1235 : otherModel_1170_1235 = ThirteenPhaseSAT.other_refutation.node_1170_1235 := by
  rfl

def otherRefs_1235_1300 : List (ClauseReference 130) := [
  .projected 169 70,
  .projected 169 71,
  .projected 169 72,
  .projected 169 73,
  .projected 169 74,
  .projected 169 75,
  .projected 169 76,
  .projected 169 77,
  .projected 169 78,
  .projected 169 79,
  .projected 169 80,
  .projected 169 81,
  .projected 169 82,
  .projected 169 83,
  .projected 169 84,
  .projected 169 85,
  .projected 169 86,
  .projected 169 87,
  .projected 169 88,
  .projected 169 89,
  .projected 169 90,
  .projected 169 91,
  .projected 169 92,
  .projected 169 93,
  .projected 169 94,
  .projected 169 95,
  .projected 169 96,
  .projected 169 97,
  .projected 169 98,
  .projected 169 99,
  .projected 169 100,
  .projected 169 101,
  .projected 169 102,
  .projected 169 103,
  .projected 169 104,
  .projected 169 105,
  .projected 169 106,
  .projected 169 107,
  .projected 169 108,
  .projected 169 109,
  .projected 169 110,
  .projected 169 111,
  .projected 169 112,
  .projected 169 113,
  .projected 169 114,
  .projected 169 115,
  .projected 169 116,
  .projected 169 117,
  .projected 169 118,
  .projected 169 119,
  .projected 169 120,
  .projected 169 121,
  .projected 169 122,
  .projected 169 123,
  .projected 169 124,
  .projected 169 125,
  .projected 169 126,
  .projected 169 127,
  .projected 170 0,
  .projected 170 1,
  .projected 170 2,
  .projected 170 3,
  .projected 170 4,
  .projected 170 5,
  .projected 170 6]

def otherModel_1235_1300 : Sat.Fmla := otherRefs_1235_1300.map otherInterpret

theorem otherMap_1235_1300 : otherRefs_1235_1300.map otherInterpret = otherModel_1235_1300 := rfl

theorem otherEq_1235_1300 : otherModel_1235_1300 = ThirteenPhaseSAT.other_refutation.node_1235_1300 := by
  rfl

def otherRefs_1170_1300 : List (ClauseReference 130) := otherRefs_1170_1235 ++ otherRefs_1235_1300

def otherModel_1170_1300 : Sat.Fmla := otherModel_1170_1235 ++ otherModel_1235_1300

theorem otherMap_1170_1300 : otherRefs_1170_1300.map otherInterpret = otherModel_1170_1300 := by
  change (otherRefs_1170_1235 ++ otherRefs_1235_1300).map otherInterpret = otherModel_1170_1235 ++ otherModel_1235_1300
  rw [List.map_append, otherMap_1170_1235, otherMap_1235_1300]

theorem otherEq_1170_1300 : otherModel_1170_1300 = ThirteenPhaseSAT.other_refutation.node_1170_1300 := by
  change otherModel_1170_1235 ++ otherModel_1235_1300 =
    ThirteenPhaseSAT.other_refutation.node_1170_1235 ++
      ThirteenPhaseSAT.other_refutation.node_1235_1300
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1170_1235 otherEq_1235_1300

def otherRefs_1040_1300 : List (ClauseReference 130) := otherRefs_1040_1170 ++ otherRefs_1170_1300

def otherModel_1040_1300 : Sat.Fmla := otherModel_1040_1170 ++ otherModel_1170_1300

theorem otherMap_1040_1300 : otherRefs_1040_1300.map otherInterpret = otherModel_1040_1300 := by
  change (otherRefs_1040_1170 ++ otherRefs_1170_1300).map otherInterpret = otherModel_1040_1170 ++ otherModel_1170_1300
  rw [List.map_append, otherMap_1040_1170, otherMap_1170_1300]

theorem otherEq_1040_1300 : otherModel_1040_1300 = ThirteenPhaseSAT.other_refutation.node_1040_1300 := by
  change otherModel_1040_1170 ++ otherModel_1170_1300 =
    ThirteenPhaseSAT.other_refutation.node_1040_1170 ++
      ThirteenPhaseSAT.other_refutation.node_1170_1300
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1040_1170 otherEq_1170_1300

def otherRefs_1300_1365 : List (ClauseReference 130) := [
  .projected 170 7,
  .projected 170 8,
  .projected 170 9,
  .projected 170 10,
  .projected 170 11,
  .projected 170 12,
  .projected 170 13,
  .projected 170 14,
  .projected 170 15,
  .projected 170 16,
  .projected 170 17,
  .projected 170 18,
  .projected 170 19,
  .projected 170 20,
  .projected 170 21,
  .projected 170 22,
  .projected 170 23,
  .projected 170 24,
  .projected 170 25,
  .projected 170 26,
  .projected 170 27,
  .projected 170 28,
  .projected 170 29,
  .projected 170 30,
  .projected 170 31,
  .projected 170 32,
  .projected 170 33,
  .projected 170 34,
  .projected 170 35,
  .projected 170 36,
  .projected 170 37,
  .projected 170 38,
  .projected 170 39,
  .projected 170 40,
  .projected 170 41,
  .projected 170 42,
  .projected 170 43,
  .projected 170 44,
  .projected 170 45,
  .projected 170 46,
  .projected 170 47,
  .projected 170 48,
  .projected 170 49,
  .projected 170 50,
  .projected 170 51,
  .projected 170 52,
  .projected 170 53,
  .projected 170 54,
  .projected 170 55,
  .projected 170 56,
  .projected 170 57,
  .projected 170 58,
  .projected 170 59,
  .projected 170 60,
  .projected 170 61,
  .projected 170 62,
  .projected 170 63,
  .projected 170 64,
  .projected 170 65,
  .projected 170 66,
  .projected 170 67,
  .projected 170 68,
  .projected 170 69,
  .projected 170 70,
  .projected 170 71]

def otherModel_1300_1365 : Sat.Fmla := otherRefs_1300_1365.map otherInterpret

theorem otherMap_1300_1365 : otherRefs_1300_1365.map otherInterpret = otherModel_1300_1365 := rfl

theorem otherEq_1300_1365 : otherModel_1300_1365 = ThirteenPhaseSAT.other_refutation.node_1300_1365 := by
  rfl

def otherRefs_1365_1430 : List (ClauseReference 130) := [
  .projected 170 72,
  .projected 170 73,
  .projected 170 74,
  .projected 170 75,
  .projected 170 76,
  .projected 170 77,
  .projected 170 78,
  .projected 170 79,
  .projected 170 80,
  .projected 170 81,
  .projected 170 82,
  .projected 170 83,
  .projected 170 84,
  .projected 170 85,
  .projected 170 86,
  .projected 170 87,
  .projected 170 88,
  .projected 170 89,
  .projected 170 90,
  .projected 170 91,
  .projected 170 92,
  .projected 170 93,
  .projected 170 94,
  .projected 170 95,
  .projected 170 96,
  .projected 170 97,
  .projected 170 98,
  .projected 170 99,
  .projected 170 100,
  .projected 170 101,
  .projected 170 102,
  .projected 170 103,
  .projected 170 104,
  .projected 170 105,
  .projected 170 106,
  .projected 170 107,
  .projected 170 108,
  .projected 170 109,
  .projected 170 110,
  .projected 170 111,
  .projected 170 112,
  .projected 170 113,
  .projected 170 114,
  .projected 170 115,
  .projected 170 116,
  .projected 170 117,
  .projected 170 118,
  .projected 170 119,
  .projected 170 120,
  .projected 170 121,
  .projected 170 122,
  .projected 170 123,
  .projected 170 124,
  .projected 170 125,
  .projected 170 126,
  .projected 170 127,
  .projected 171 0,
  .projected 171 1,
  .projected 171 2,
  .projected 171 3,
  .projected 171 4,
  .projected 171 5,
  .projected 171 6,
  .projected 171 7,
  .projected 171 8]

def otherModel_1365_1430 : Sat.Fmla := otherRefs_1365_1430.map otherInterpret

theorem otherMap_1365_1430 : otherRefs_1365_1430.map otherInterpret = otherModel_1365_1430 := rfl

theorem otherEq_1365_1430 : otherModel_1365_1430 = ThirteenPhaseSAT.other_refutation.node_1365_1430 := by
  rfl

def otherRefs_1300_1430 : List (ClauseReference 130) := otherRefs_1300_1365 ++ otherRefs_1365_1430

def otherModel_1300_1430 : Sat.Fmla := otherModel_1300_1365 ++ otherModel_1365_1430

theorem otherMap_1300_1430 : otherRefs_1300_1430.map otherInterpret = otherModel_1300_1430 := by
  change (otherRefs_1300_1365 ++ otherRefs_1365_1430).map otherInterpret = otherModel_1300_1365 ++ otherModel_1365_1430
  rw [List.map_append, otherMap_1300_1365, otherMap_1365_1430]

theorem otherEq_1300_1430 : otherModel_1300_1430 = ThirteenPhaseSAT.other_refutation.node_1300_1430 := by
  change otherModel_1300_1365 ++ otherModel_1365_1430 =
    ThirteenPhaseSAT.other_refutation.node_1300_1365 ++
      ThirteenPhaseSAT.other_refutation.node_1365_1430
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1300_1365 otherEq_1365_1430

def otherRefs_1430_1495 : List (ClauseReference 130) := [
  .projected 171 9,
  .projected 171 10,
  .projected 171 11,
  .projected 171 12,
  .projected 171 13,
  .projected 171 14,
  .projected 171 15,
  .projected 171 16,
  .projected 171 17,
  .projected 171 18,
  .projected 171 19,
  .projected 171 20,
  .projected 171 21,
  .projected 171 22,
  .projected 171 23,
  .projected 171 24,
  .projected 171 25,
  .projected 171 26,
  .projected 171 27,
  .projected 171 28,
  .projected 171 29,
  .projected 171 30,
  .projected 171 31,
  .projected 171 32,
  .projected 171 33,
  .projected 171 34,
  .projected 171 35,
  .projected 171 36,
  .projected 171 37,
  .projected 171 38,
  .projected 171 39,
  .projected 171 40,
  .projected 171 41,
  .projected 171 42,
  .projected 171 43,
  .projected 171 44,
  .projected 171 45,
  .projected 171 46,
  .projected 171 47,
  .projected 171 48,
  .projected 171 49,
  .projected 171 50,
  .projected 171 51,
  .projected 171 52,
  .projected 171 53,
  .projected 171 54,
  .projected 171 55,
  .projected 171 56,
  .projected 171 57,
  .projected 171 58,
  .projected 171 59,
  .projected 171 60,
  .projected 171 61,
  .projected 171 62,
  .projected 171 63,
  .projected 171 64,
  .projected 171 65,
  .projected 171 66,
  .projected 171 67,
  .projected 171 68,
  .projected 171 69,
  .projected 171 70,
  .projected 171 71,
  .projected 171 72,
  .projected 171 73]

def otherModel_1430_1495 : Sat.Fmla := otherRefs_1430_1495.map otherInterpret

theorem otherMap_1430_1495 : otherRefs_1430_1495.map otherInterpret = otherModel_1430_1495 := rfl

theorem otherEq_1430_1495 : otherModel_1430_1495 = ThirteenPhaseSAT.other_refutation.node_1430_1495 := by
  rfl

def otherRefs_1495_1560 : List (ClauseReference 130) := [
  .projected 171 74,
  .projected 171 75,
  .projected 171 76,
  .projected 171 77,
  .projected 171 78,
  .projected 171 79,
  .projected 171 80,
  .projected 171 81,
  .projected 171 82,
  .projected 171 83,
  .projected 171 84,
  .projected 171 85,
  .projected 171 86,
  .projected 171 87,
  .projected 171 88,
  .projected 171 89,
  .projected 171 90,
  .projected 171 91,
  .projected 171 92,
  .projected 171 93,
  .projected 171 94,
  .projected 171 95,
  .projected 171 96,
  .projected 171 97,
  .projected 171 98,
  .projected 171 99,
  .projected 171 100,
  .projected 171 101,
  .projected 171 102,
  .projected 171 103,
  .projected 171 104,
  .projected 171 105,
  .projected 171 106,
  .projected 171 107,
  .projected 171 108,
  .projected 171 109,
  .projected 171 110,
  .projected 171 111,
  .projected 171 112,
  .projected 171 113,
  .projected 171 114,
  .projected 171 115,
  .projected 171 116,
  .projected 171 117,
  .projected 171 118,
  .projected 171 119,
  .projected 171 120,
  .projected 171 121,
  .projected 171 122,
  .projected 171 123,
  .projected 171 124,
  .projected 171 125,
  .projected 171 126,
  .projected 171 127,
  .projected 172 0,
  .projected 172 1,
  .projected 172 2,
  .projected 172 3,
  .projected 172 4,
  .projected 172 5,
  .projected 172 6,
  .projected 172 7,
  .projected 172 8,
  .projected 172 9,
  .projected 172 10]

def otherModel_1495_1560 : Sat.Fmla := otherRefs_1495_1560.map otherInterpret

theorem otherMap_1495_1560 : otherRefs_1495_1560.map otherInterpret = otherModel_1495_1560 := rfl

theorem otherEq_1495_1560 : otherModel_1495_1560 = ThirteenPhaseSAT.other_refutation.node_1495_1560 := by
  rfl

def otherRefs_1430_1560 : List (ClauseReference 130) := otherRefs_1430_1495 ++ otherRefs_1495_1560

def otherModel_1430_1560 : Sat.Fmla := otherModel_1430_1495 ++ otherModel_1495_1560

theorem otherMap_1430_1560 : otherRefs_1430_1560.map otherInterpret = otherModel_1430_1560 := by
  change (otherRefs_1430_1495 ++ otherRefs_1495_1560).map otherInterpret = otherModel_1430_1495 ++ otherModel_1495_1560
  rw [List.map_append, otherMap_1430_1495, otherMap_1495_1560]

theorem otherEq_1430_1560 : otherModel_1430_1560 = ThirteenPhaseSAT.other_refutation.node_1430_1560 := by
  change otherModel_1430_1495 ++ otherModel_1495_1560 =
    ThirteenPhaseSAT.other_refutation.node_1430_1495 ++
      ThirteenPhaseSAT.other_refutation.node_1495_1560
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1430_1495 otherEq_1495_1560

def otherRefs_1300_1560 : List (ClauseReference 130) := otherRefs_1300_1430 ++ otherRefs_1430_1560

def otherModel_1300_1560 : Sat.Fmla := otherModel_1300_1430 ++ otherModel_1430_1560

theorem otherMap_1300_1560 : otherRefs_1300_1560.map otherInterpret = otherModel_1300_1560 := by
  change (otherRefs_1300_1430 ++ otherRefs_1430_1560).map otherInterpret = otherModel_1300_1430 ++ otherModel_1430_1560
  rw [List.map_append, otherMap_1300_1430, otherMap_1430_1560]

theorem otherEq_1300_1560 : otherModel_1300_1560 = ThirteenPhaseSAT.other_refutation.node_1300_1560 := by
  change otherModel_1300_1430 ++ otherModel_1430_1560 =
    ThirteenPhaseSAT.other_refutation.node_1300_1430 ++
      ThirteenPhaseSAT.other_refutation.node_1430_1560
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1300_1430 otherEq_1430_1560

def otherRefs_1040_1560 : List (ClauseReference 130) := otherRefs_1040_1300 ++ otherRefs_1300_1560

def otherModel_1040_1560 : Sat.Fmla := otherModel_1040_1300 ++ otherModel_1300_1560

theorem otherMap_1040_1560 : otherRefs_1040_1560.map otherInterpret = otherModel_1040_1560 := by
  change (otherRefs_1040_1300 ++ otherRefs_1300_1560).map otherInterpret = otherModel_1040_1300 ++ otherModel_1300_1560
  rw [List.map_append, otherMap_1040_1300, otherMap_1300_1560]

theorem otherEq_1040_1560 : otherModel_1040_1560 = ThirteenPhaseSAT.other_refutation.node_1040_1560 := by
  change otherModel_1040_1300 ++ otherModel_1300_1560 =
    ThirteenPhaseSAT.other_refutation.node_1040_1300 ++
      ThirteenPhaseSAT.other_refutation.node_1300_1560
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1040_1300 otherEq_1300_1560

def otherRefs_1560_1625 : List (ClauseReference 130) := [
  .projected 172 11,
  .projected 172 12,
  .projected 172 13,
  .projected 172 14,
  .projected 172 15,
  .projected 172 16,
  .projected 172 17,
  .projected 172 18,
  .projected 172 19,
  .projected 172 20,
  .projected 172 21,
  .projected 172 22,
  .projected 172 23,
  .projected 172 24,
  .projected 172 25,
  .projected 172 26,
  .projected 172 27,
  .projected 172 28,
  .projected 172 29,
  .projected 172 30,
  .projected 172 31,
  .projected 172 32,
  .projected 172 33,
  .projected 172 34,
  .projected 172 35,
  .projected 172 36,
  .projected 172 37,
  .projected 172 38,
  .projected 172 39,
  .projected 172 40,
  .projected 172 41,
  .projected 172 42,
  .projected 172 43,
  .projected 172 44,
  .projected 172 45,
  .projected 172 46,
  .projected 172 47,
  .projected 172 48,
  .projected 172 49,
  .projected 172 50,
  .projected 172 51,
  .projected 172 52,
  .projected 172 53,
  .projected 172 54,
  .projected 172 55,
  .projected 172 56,
  .projected 172 57,
  .projected 172 58,
  .projected 172 59,
  .projected 172 60,
  .projected 172 61,
  .projected 172 62,
  .projected 172 63,
  .projected 172 64,
  .projected 172 65,
  .projected 172 66,
  .projected 172 67,
  .projected 172 68,
  .projected 172 69,
  .projected 172 70,
  .projected 172 71,
  .projected 172 72,
  .projected 172 73,
  .projected 172 74,
  .projected 172 75]

def otherModel_1560_1625 : Sat.Fmla := otherRefs_1560_1625.map otherInterpret

theorem otherMap_1560_1625 : otherRefs_1560_1625.map otherInterpret = otherModel_1560_1625 := rfl

theorem otherEq_1560_1625 : otherModel_1560_1625 = ThirteenPhaseSAT.other_refutation.node_1560_1625 := by
  rfl

def otherRefs_1625_1690 : List (ClauseReference 130) := [
  .projected 172 76,
  .projected 172 77,
  .projected 172 78,
  .projected 172 79,
  .projected 172 80,
  .projected 172 81,
  .projected 172 82,
  .projected 172 83,
  .projected 172 84,
  .projected 172 85,
  .projected 172 86,
  .projected 172 87,
  .projected 172 88,
  .projected 172 89,
  .projected 172 90,
  .projected 172 91,
  .projected 172 92,
  .projected 172 93,
  .projected 172 94,
  .projected 172 95,
  .projected 172 96,
  .projected 172 97,
  .projected 172 98,
  .projected 172 99,
  .projected 172 100,
  .projected 172 101,
  .projected 172 102,
  .projected 172 103,
  .projected 172 104,
  .projected 172 105,
  .projected 172 106,
  .projected 172 107,
  .projected 172 108,
  .projected 172 109,
  .projected 172 110,
  .projected 172 111,
  .projected 172 112,
  .projected 172 113,
  .projected 172 114,
  .projected 172 115,
  .projected 172 116,
  .projected 172 117,
  .projected 172 118,
  .projected 172 119,
  .projected 172 120,
  .projected 172 121,
  .projected 172 122,
  .projected 172 123,
  .projected 172 124,
  .projected 172 125,
  .projected 172 126,
  .projected 172 127,
  .projected 173 0,
  .projected 173 1,
  .projected 173 2,
  .projected 173 3,
  .projected 173 4,
  .projected 173 5,
  .projected 173 6,
  .projected 173 7,
  .projected 173 8,
  .projected 173 9,
  .projected 173 10,
  .projected 173 11,
  .projected 173 12]

def otherModel_1625_1690 : Sat.Fmla := otherRefs_1625_1690.map otherInterpret

theorem otherMap_1625_1690 : otherRefs_1625_1690.map otherInterpret = otherModel_1625_1690 := rfl

theorem otherEq_1625_1690 : otherModel_1625_1690 = ThirteenPhaseSAT.other_refutation.node_1625_1690 := by
  rfl

def otherRefs_1560_1690 : List (ClauseReference 130) := otherRefs_1560_1625 ++ otherRefs_1625_1690

def otherModel_1560_1690 : Sat.Fmla := otherModel_1560_1625 ++ otherModel_1625_1690

theorem otherMap_1560_1690 : otherRefs_1560_1690.map otherInterpret = otherModel_1560_1690 := by
  change (otherRefs_1560_1625 ++ otherRefs_1625_1690).map otherInterpret = otherModel_1560_1625 ++ otherModel_1625_1690
  rw [List.map_append, otherMap_1560_1625, otherMap_1625_1690]

theorem otherEq_1560_1690 : otherModel_1560_1690 = ThirteenPhaseSAT.other_refutation.node_1560_1690 := by
  change otherModel_1560_1625 ++ otherModel_1625_1690 =
    ThirteenPhaseSAT.other_refutation.node_1560_1625 ++
      ThirteenPhaseSAT.other_refutation.node_1625_1690
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1560_1625 otherEq_1625_1690

def otherRefs_1690_1755 : List (ClauseReference 130) := [
  .projected 173 13,
  .projected 173 14,
  .projected 173 15,
  .projected 173 16,
  .projected 173 17,
  .projected 173 18,
  .projected 173 19,
  .projected 173 20,
  .projected 173 21,
  .projected 173 22,
  .projected 173 23,
  .projected 173 24,
  .projected 173 25,
  .projected 173 26,
  .projected 173 27,
  .projected 173 28,
  .projected 173 29,
  .projected 173 30,
  .projected 173 31,
  .projected 173 32,
  .projected 173 33,
  .projected 173 34,
  .projected 173 35,
  .projected 173 36,
  .projected 173 37,
  .projected 173 38,
  .projected 173 39,
  .projected 173 40,
  .projected 173 41,
  .projected 173 42,
  .projected 173 43,
  .projected 173 44,
  .projected 173 45,
  .projected 173 46,
  .projected 173 47,
  .projected 173 48,
  .projected 173 49,
  .projected 173 50,
  .projected 173 51,
  .projected 173 52,
  .projected 173 53,
  .projected 173 54,
  .projected 173 55,
  .projected 173 56,
  .projected 173 57,
  .projected 173 58,
  .projected 173 59,
  .projected 173 60,
  .projected 173 61,
  .projected 173 62,
  .projected 173 63,
  .projected 173 64,
  .projected 173 65,
  .projected 173 66,
  .projected 173 67,
  .projected 173 68,
  .projected 173 69,
  .projected 173 70,
  .projected 173 71,
  .projected 173 72,
  .projected 173 73,
  .projected 173 74,
  .projected 173 75,
  .projected 173 76,
  .projected 173 77]

def otherModel_1690_1755 : Sat.Fmla := otherRefs_1690_1755.map otherInterpret

theorem otherMap_1690_1755 : otherRefs_1690_1755.map otherInterpret = otherModel_1690_1755 := rfl

theorem otherEq_1690_1755 : otherModel_1690_1755 = ThirteenPhaseSAT.other_refutation.node_1690_1755 := by
  rfl

def otherRefs_1755_1820 : List (ClauseReference 130) := [
  .projected 173 78,
  .projected 173 79,
  .projected 173 80,
  .projected 173 81,
  .projected 173 82,
  .projected 173 83,
  .projected 173 84,
  .projected 173 85,
  .projected 173 86,
  .projected 173 87,
  .projected 173 88,
  .projected 173 89,
  .projected 173 90,
  .projected 173 91,
  .projected 173 92,
  .projected 173 93,
  .projected 173 94,
  .projected 173 95,
  .projected 173 96,
  .projected 173 97,
  .projected 173 98,
  .projected 173 99,
  .projected 173 100,
  .projected 173 101,
  .projected 173 102,
  .projected 173 103,
  .projected 173 104,
  .projected 173 105,
  .projected 173 106,
  .projected 173 107,
  .projected 173 108,
  .projected 173 109,
  .projected 173 110,
  .projected 173 111,
  .projected 173 112,
  .projected 173 113,
  .projected 173 114,
  .projected 173 115,
  .projected 173 116,
  .projected 173 117,
  .projected 173 118,
  .projected 173 119,
  .projected 173 120,
  .projected 173 121,
  .projected 173 122,
  .projected 173 123,
  .projected 173 124,
  .projected 173 125,
  .projected 173 126,
  .projected 173 127,
  .projected 174 0,
  .projected 174 1,
  .projected 174 2,
  .projected 174 3,
  .projected 174 4,
  .projected 174 5,
  .projected 174 6,
  .projected 174 7,
  .projected 174 8,
  .projected 174 9,
  .projected 174 10,
  .projected 174 11,
  .projected 174 12,
  .projected 174 13,
  .projected 174 14]

def otherModel_1755_1820 : Sat.Fmla := otherRefs_1755_1820.map otherInterpret

theorem otherMap_1755_1820 : otherRefs_1755_1820.map otherInterpret = otherModel_1755_1820 := rfl

theorem otherEq_1755_1820 : otherModel_1755_1820 = ThirteenPhaseSAT.other_refutation.node_1755_1820 := by
  rfl

def otherRefs_1690_1820 : List (ClauseReference 130) := otherRefs_1690_1755 ++ otherRefs_1755_1820

def otherModel_1690_1820 : Sat.Fmla := otherModel_1690_1755 ++ otherModel_1755_1820

theorem otherMap_1690_1820 : otherRefs_1690_1820.map otherInterpret = otherModel_1690_1820 := by
  change (otherRefs_1690_1755 ++ otherRefs_1755_1820).map otherInterpret = otherModel_1690_1755 ++ otherModel_1755_1820
  rw [List.map_append, otherMap_1690_1755, otherMap_1755_1820]

theorem otherEq_1690_1820 : otherModel_1690_1820 = ThirteenPhaseSAT.other_refutation.node_1690_1820 := by
  change otherModel_1690_1755 ++ otherModel_1755_1820 =
    ThirteenPhaseSAT.other_refutation.node_1690_1755 ++
      ThirteenPhaseSAT.other_refutation.node_1755_1820
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1690_1755 otherEq_1755_1820

def otherRefs_1560_1820 : List (ClauseReference 130) := otherRefs_1560_1690 ++ otherRefs_1690_1820

def otherModel_1560_1820 : Sat.Fmla := otherModel_1560_1690 ++ otherModel_1690_1820

theorem otherMap_1560_1820 : otherRefs_1560_1820.map otherInterpret = otherModel_1560_1820 := by
  change (otherRefs_1560_1690 ++ otherRefs_1690_1820).map otherInterpret = otherModel_1560_1690 ++ otherModel_1690_1820
  rw [List.map_append, otherMap_1560_1690, otherMap_1690_1820]

theorem otherEq_1560_1820 : otherModel_1560_1820 = ThirteenPhaseSAT.other_refutation.node_1560_1820 := by
  change otherModel_1560_1690 ++ otherModel_1690_1820 =
    ThirteenPhaseSAT.other_refutation.node_1560_1690 ++
      ThirteenPhaseSAT.other_refutation.node_1690_1820
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1560_1690 otherEq_1690_1820

def otherRefs_1820_1885 : List (ClauseReference 130) := [
  .projected 174 15,
  .projected 174 16,
  .projected 174 17,
  .projected 174 18,
  .projected 174 19,
  .projected 174 20,
  .projected 174 21,
  .projected 174 22,
  .projected 174 23,
  .projected 174 24,
  .projected 174 25,
  .projected 174 26,
  .projected 174 27,
  .projected 174 28,
  .projected 174 29,
  .projected 174 30,
  .projected 174 31,
  .projected 174 32,
  .projected 174 33,
  .projected 174 34,
  .projected 174 35,
  .projected 174 36,
  .projected 174 37,
  .projected 174 38,
  .projected 174 39,
  .projected 174 40,
  .projected 174 41,
  .projected 174 42,
  .projected 174 43,
  .projected 174 44,
  .projected 174 45,
  .projected 174 46,
  .projected 174 47,
  .projected 174 48,
  .projected 174 49,
  .projected 174 50,
  .projected 174 51,
  .projected 174 52,
  .projected 174 53,
  .projected 174 54,
  .projected 174 55,
  .projected 174 56,
  .projected 174 57,
  .projected 174 58,
  .projected 174 59,
  .projected 174 60,
  .projected 174 61,
  .projected 174 62,
  .projected 174 63,
  .projected 174 64,
  .projected 174 65,
  .projected 174 66,
  .projected 174 67,
  .projected 174 68,
  .projected 174 69,
  .projected 174 70,
  .projected 174 71,
  .projected 174 72,
  .projected 174 73,
  .projected 174 74,
  .projected 174 75,
  .projected 174 76,
  .projected 174 77,
  .projected 174 78,
  .projected 174 79]

def otherModel_1820_1885 : Sat.Fmla := otherRefs_1820_1885.map otherInterpret

theorem otherMap_1820_1885 : otherRefs_1820_1885.map otherInterpret = otherModel_1820_1885 := rfl

theorem otherEq_1820_1885 : otherModel_1820_1885 = ThirteenPhaseSAT.other_refutation.node_1820_1885 := by
  rfl

def otherRefs_1885_1950 : List (ClauseReference 130) := [
  .projected 174 80,
  .projected 174 81,
  .projected 174 82,
  .projected 174 83,
  .projected 174 84,
  .projected 174 85,
  .projected 174 86,
  .projected 174 87,
  .projected 174 88,
  .projected 174 89,
  .projected 174 90,
  .projected 174 91,
  .projected 174 92,
  .projected 174 93,
  .projected 174 94,
  .projected 174 95,
  .projected 174 96,
  .projected 174 97,
  .projected 174 98,
  .projected 174 99,
  .projected 174 100,
  .projected 174 101,
  .projected 174 102,
  .projected 174 103,
  .projected 174 104,
  .projected 174 105,
  .projected 174 106,
  .projected 174 107,
  .projected 174 108,
  .projected 174 109,
  .projected 174 110,
  .projected 174 111,
  .projected 174 112,
  .projected 174 113,
  .projected 174 114,
  .projected 174 115,
  .projected 174 116,
  .projected 174 117,
  .projected 174 118,
  .projected 174 119,
  .projected 174 120,
  .projected 174 121,
  .projected 174 122,
  .projected 174 123,
  .projected 174 124,
  .projected 174 125,
  .projected 174 126,
  .projected 174 127,
  .projected 175 0,
  .projected 175 1,
  .projected 175 2,
  .projected 175 3,
  .projected 175 4,
  .projected 175 5,
  .projected 175 6,
  .projected 175 7,
  .projected 175 8,
  .projected 175 9,
  .projected 175 10,
  .projected 175 11,
  .projected 175 12,
  .projected 175 13,
  .projected 175 14,
  .projected 175 15,
  .projected 175 16]

def otherModel_1885_1950 : Sat.Fmla := otherRefs_1885_1950.map otherInterpret

theorem otherMap_1885_1950 : otherRefs_1885_1950.map otherInterpret = otherModel_1885_1950 := rfl

theorem otherEq_1885_1950 : otherModel_1885_1950 = ThirteenPhaseSAT.other_refutation.node_1885_1950 := by
  rfl

def otherRefs_1820_1950 : List (ClauseReference 130) := otherRefs_1820_1885 ++ otherRefs_1885_1950

def otherModel_1820_1950 : Sat.Fmla := otherModel_1820_1885 ++ otherModel_1885_1950

theorem otherMap_1820_1950 : otherRefs_1820_1950.map otherInterpret = otherModel_1820_1950 := by
  change (otherRefs_1820_1885 ++ otherRefs_1885_1950).map otherInterpret = otherModel_1820_1885 ++ otherModel_1885_1950
  rw [List.map_append, otherMap_1820_1885, otherMap_1885_1950]

theorem otherEq_1820_1950 : otherModel_1820_1950 = ThirteenPhaseSAT.other_refutation.node_1820_1950 := by
  change otherModel_1820_1885 ++ otherModel_1885_1950 =
    ThirteenPhaseSAT.other_refutation.node_1820_1885 ++
      ThirteenPhaseSAT.other_refutation.node_1885_1950
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1820_1885 otherEq_1885_1950

def otherRefs_1950_2015 : List (ClauseReference 130) := [
  .projected 175 17,
  .projected 175 18,
  .projected 175 19,
  .projected 175 20,
  .projected 175 21,
  .projected 175 22,
  .projected 175 23,
  .projected 175 24,
  .projected 175 25,
  .projected 175 26,
  .projected 175 27,
  .projected 175 28,
  .projected 175 29,
  .projected 175 30,
  .projected 175 31,
  .projected 175 32,
  .projected 175 33,
  .projected 175 34,
  .projected 175 35,
  .projected 175 36,
  .projected 175 37,
  .projected 175 38,
  .projected 175 39,
  .projected 175 40,
  .projected 175 41,
  .projected 175 42,
  .projected 175 43,
  .projected 175 44,
  .projected 175 45,
  .projected 175 46,
  .projected 175 47,
  .projected 175 48,
  .projected 175 49,
  .projected 175 50,
  .projected 175 51,
  .projected 175 52,
  .projected 175 53,
  .projected 175 54,
  .projected 175 55,
  .projected 175 56,
  .projected 175 57,
  .projected 175 58,
  .projected 175 59,
  .projected 175 60,
  .projected 175 61,
  .projected 175 62,
  .projected 175 63,
  .projected 175 64,
  .projected 175 65,
  .projected 175 66,
  .projected 175 67,
  .projected 175 68,
  .projected 175 69,
  .projected 175 70,
  .projected 175 71,
  .projected 175 72,
  .projected 175 73,
  .projected 175 74,
  .projected 175 75,
  .projected 175 76,
  .projected 175 77,
  .projected 175 78,
  .projected 175 79,
  .projected 175 80,
  .projected 175 81]

def otherModel_1950_2015 : Sat.Fmla := otherRefs_1950_2015.map otherInterpret

theorem otherMap_1950_2015 : otherRefs_1950_2015.map otherInterpret = otherModel_1950_2015 := rfl

theorem otherEq_1950_2015 : otherModel_1950_2015 = ThirteenPhaseSAT.other_refutation.node_1950_2015 := by
  rfl

def otherRefs_2015_2081 : List (ClauseReference 130) := [
  .projected 175 82,
  .projected 175 83,
  .projected 175 84,
  .projected 175 85,
  .projected 175 86,
  .projected 175 87,
  .projected 175 88,
  .projected 175 89,
  .projected 175 90,
  .projected 175 91,
  .projected 175 92,
  .projected 175 93,
  .projected 175 94,
  .projected 175 95,
  .projected 175 96,
  .projected 175 97,
  .projected 175 98,
  .projected 175 99,
  .projected 175 100,
  .projected 175 101,
  .projected 175 102,
  .projected 175 103,
  .projected 175 104,
  .projected 175 105,
  .projected 175 106,
  .projected 175 107,
  .projected 175 108,
  .projected 175 109,
  .projected 175 110,
  .projected 175 111,
  .projected 175 112,
  .projected 175 113,
  .projected 175 114,
  .projected 175 115,
  .projected 175 116,
  .projected 175 117,
  .projected 175 118,
  .projected 175 119,
  .projected 175 120,
  .projected 175 121,
  .projected 175 122,
  .projected 175 123,
  .projected 175 124,
  .projected 175 125,
  .projected 175 126,
  .projected 175 127,
  .projected 176 0,
  .projected 176 1,
  .projected 176 2,
  .projected 176 3,
  .projected 176 4,
  .projected 176 5,
  .projected 176 6,
  .projected 176 7,
  .projected 176 8,
  .projected 176 9,
  .projected 176 10,
  .projected 176 11,
  .projected 176 12,
  .projected 176 13,
  .projected 176 14,
  .projected 176 15,
  .projected 176 16,
  .projected 176 17,
  .projected 176 18,
  .projected 176 19]

def otherModel_2015_2081 : Sat.Fmla := otherRefs_2015_2081.map otherInterpret

theorem otherMap_2015_2081 : otherRefs_2015_2081.map otherInterpret = otherModel_2015_2081 := rfl

theorem otherEq_2015_2081 : otherModel_2015_2081 = ThirteenPhaseSAT.other_refutation.node_2015_2081 := by
  rfl

def otherRefs_1950_2081 : List (ClauseReference 130) := otherRefs_1950_2015 ++ otherRefs_2015_2081

def otherModel_1950_2081 : Sat.Fmla := otherModel_1950_2015 ++ otherModel_2015_2081

theorem otherMap_1950_2081 : otherRefs_1950_2081.map otherInterpret = otherModel_1950_2081 := by
  change (otherRefs_1950_2015 ++ otherRefs_2015_2081).map otherInterpret = otherModel_1950_2015 ++ otherModel_2015_2081
  rw [List.map_append, otherMap_1950_2015, otherMap_2015_2081]

theorem otherEq_1950_2081 : otherModel_1950_2081 = ThirteenPhaseSAT.other_refutation.node_1950_2081 := by
  change otherModel_1950_2015 ++ otherModel_2015_2081 =
    ThirteenPhaseSAT.other_refutation.node_1950_2015 ++
      ThirteenPhaseSAT.other_refutation.node_2015_2081
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1950_2015 otherEq_2015_2081

def otherRefs_1820_2081 : List (ClauseReference 130) := otherRefs_1820_1950 ++ otherRefs_1950_2081

def otherModel_1820_2081 : Sat.Fmla := otherModel_1820_1950 ++ otherModel_1950_2081

theorem otherMap_1820_2081 : otherRefs_1820_2081.map otherInterpret = otherModel_1820_2081 := by
  change (otherRefs_1820_1950 ++ otherRefs_1950_2081).map otherInterpret = otherModel_1820_1950 ++ otherModel_1950_2081
  rw [List.map_append, otherMap_1820_1950, otherMap_1950_2081]

theorem otherEq_1820_2081 : otherModel_1820_2081 = ThirteenPhaseSAT.other_refutation.node_1820_2081 := by
  change otherModel_1820_1950 ++ otherModel_1950_2081 =
    ThirteenPhaseSAT.other_refutation.node_1820_1950 ++
      ThirteenPhaseSAT.other_refutation.node_1950_2081
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1820_1950 otherEq_1950_2081

def otherRefs_1560_2081 : List (ClauseReference 130) := otherRefs_1560_1820 ++ otherRefs_1820_2081

def otherModel_1560_2081 : Sat.Fmla := otherModel_1560_1820 ++ otherModel_1820_2081

theorem otherMap_1560_2081 : otherRefs_1560_2081.map otherInterpret = otherModel_1560_2081 := by
  change (otherRefs_1560_1820 ++ otherRefs_1820_2081).map otherInterpret = otherModel_1560_1820 ++ otherModel_1820_2081
  rw [List.map_append, otherMap_1560_1820, otherMap_1820_2081]

theorem otherEq_1560_2081 : otherModel_1560_2081 = ThirteenPhaseSAT.other_refutation.node_1560_2081 := by
  change otherModel_1560_1820 ++ otherModel_1820_2081 =
    ThirteenPhaseSAT.other_refutation.node_1560_1820 ++
      ThirteenPhaseSAT.other_refutation.node_1820_2081
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1560_1820 otherEq_1820_2081

def otherRefs_1040_2081 : List (ClauseReference 130) := otherRefs_1040_1560 ++ otherRefs_1560_2081

def otherModel_1040_2081 : Sat.Fmla := otherModel_1040_1560 ++ otherModel_1560_2081

theorem otherMap_1040_2081 : otherRefs_1040_2081.map otherInterpret = otherModel_1040_2081 := by
  change (otherRefs_1040_1560 ++ otherRefs_1560_2081).map otherInterpret = otherModel_1040_1560 ++ otherModel_1560_2081
  rw [List.map_append, otherMap_1040_1560, otherMap_1560_2081]

theorem otherEq_1040_2081 : otherModel_1040_2081 = ThirteenPhaseSAT.other_refutation.node_1040_2081 := by
  change otherModel_1040_1560 ++ otherModel_1560_2081 =
    ThirteenPhaseSAT.other_refutation.node_1040_1560 ++
      ThirteenPhaseSAT.other_refutation.node_1560_2081
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_1040_1560 otherEq_1560_2081

def otherRefs_0_2081 : List (ClauseReference 130) := otherRefs_0_1040 ++ otherRefs_1040_2081

def otherModel_0_2081 : Sat.Fmla := otherModel_0_1040 ++ otherModel_1040_2081

theorem otherMap_0_2081 : otherRefs_0_2081.map otherInterpret = otherModel_0_2081 := by
  change (otherRefs_0_1040 ++ otherRefs_1040_2081).map otherInterpret = otherModel_0_1040 ++ otherModel_1040_2081
  rw [List.map_append, otherMap_0_1040, otherMap_1040_2081]

theorem otherEq_0_2081 : otherModel_0_2081 = ThirteenPhaseSAT.other_refutation.node_0_2081 := by
  change otherModel_0_1040 ++ otherModel_1040_2081 =
    ThirteenPhaseSAT.other_refutation.node_0_1040 ++
      ThirteenPhaseSAT.other_refutation.node_1040_2081
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_0_1040 otherEq_1040_2081

def otherRefs_2081_2146 : List (ClauseReference 130) := [
  .projected 176 20,
  .projected 176 21,
  .projected 176 22,
  .projected 176 23,
  .projected 176 24,
  .projected 176 25,
  .projected 176 26,
  .projected 176 27,
  .projected 176 28,
  .projected 176 29,
  .projected 176 30,
  .projected 176 31,
  .projected 176 32,
  .projected 176 33,
  .projected 176 34,
  .projected 176 35,
  .projected 176 36,
  .projected 176 37,
  .projected 176 38,
  .projected 176 39,
  .projected 176 40,
  .projected 176 41,
  .projected 176 42,
  .projected 176 43,
  .projected 176 44,
  .projected 176 45,
  .projected 176 46,
  .projected 176 47,
  .projected 176 48,
  .projected 176 49,
  .projected 176 50,
  .projected 176 51,
  .projected 176 52,
  .projected 176 53,
  .projected 176 54,
  .projected 176 55,
  .projected 176 56,
  .projected 176 57,
  .projected 176 58,
  .projected 176 59,
  .projected 176 60,
  .projected 176 61,
  .projected 176 62,
  .projected 176 63,
  .projected 176 64,
  .projected 176 65,
  .projected 176 66,
  .projected 176 67,
  .projected 176 68,
  .projected 176 69,
  .projected 176 70,
  .projected 176 71,
  .projected 176 72,
  .projected 176 73,
  .projected 176 74,
  .projected 176 75,
  .projected 176 76,
  .projected 176 77,
  .projected 176 78,
  .projected 176 79,
  .projected 176 80,
  .projected 176 81,
  .projected 176 82,
  .projected 176 83,
  .projected 176 84]

def otherModel_2081_2146 : Sat.Fmla := otherRefs_2081_2146.map otherInterpret

theorem otherMap_2081_2146 : otherRefs_2081_2146.map otherInterpret = otherModel_2081_2146 := rfl

theorem otherEq_2081_2146 : otherModel_2081_2146 = ThirteenPhaseSAT.other_refutation.node_2081_2146 := by
  rfl

def otherRefs_2146_2211 : List (ClauseReference 130) := [
  .projected 176 85,
  .projected 176 86,
  .projected 176 87,
  .projected 176 88,
  .projected 176 89,
  .projected 176 90,
  .projected 176 91,
  .projected 176 92,
  .projected 176 93,
  .projected 176 94,
  .projected 176 95,
  .projected 176 96,
  .projected 176 97,
  .projected 176 98,
  .projected 176 99,
  .projected 176 100,
  .projected 176 101,
  .projected 176 102,
  .projected 176 103,
  .projected 176 104,
  .projected 176 105,
  .projected 176 106,
  .projected 176 107,
  .projected 176 108,
  .projected 176 109,
  .projected 176 110,
  .projected 176 111,
  .projected 176 112,
  .projected 176 113,
  .projected 176 114,
  .projected 176 115,
  .projected 176 116,
  .projected 176 117,
  .projected 176 118,
  .projected 176 119,
  .projected 176 120,
  .projected 176 121,
  .projected 176 122,
  .projected 176 123,
  .projected 176 124,
  .projected 176 125,
  .projected 176 126,
  .projected 176 127,
  .projected 177 0,
  .projected 177 1,
  .projected 177 2,
  .projected 177 3,
  .projected 177 4,
  .projected 177 5,
  .projected 177 6,
  .projected 177 7,
  .projected 177 8,
  .projected 177 9,
  .projected 177 10,
  .projected 177 11,
  .projected 177 12,
  .projected 177 13,
  .projected 177 14,
  .projected 177 15,
  .projected 177 16,
  .projected 177 17,
  .projected 177 18,
  .projected 177 19,
  .projected 177 20,
  .projected 177 21]

def otherModel_2146_2211 : Sat.Fmla := otherRefs_2146_2211.map otherInterpret

theorem otherMap_2146_2211 : otherRefs_2146_2211.map otherInterpret = otherModel_2146_2211 := rfl

theorem otherEq_2146_2211 : otherModel_2146_2211 = ThirteenPhaseSAT.other_refutation.node_2146_2211 := by
  rfl

def otherRefs_2081_2211 : List (ClauseReference 130) := otherRefs_2081_2146 ++ otherRefs_2146_2211

def otherModel_2081_2211 : Sat.Fmla := otherModel_2081_2146 ++ otherModel_2146_2211

theorem otherMap_2081_2211 : otherRefs_2081_2211.map otherInterpret = otherModel_2081_2211 := by
  change (otherRefs_2081_2146 ++ otherRefs_2146_2211).map otherInterpret = otherModel_2081_2146 ++ otherModel_2146_2211
  rw [List.map_append, otherMap_2081_2146, otherMap_2146_2211]

theorem otherEq_2081_2211 : otherModel_2081_2211 = ThirteenPhaseSAT.other_refutation.node_2081_2211 := by
  change otherModel_2081_2146 ++ otherModel_2146_2211 =
    ThirteenPhaseSAT.other_refutation.node_2081_2146 ++
      ThirteenPhaseSAT.other_refutation.node_2146_2211
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2081_2146 otherEq_2146_2211

def otherRefs_2211_2276 : List (ClauseReference 130) := [
  .projected 177 22,
  .projected 177 23,
  .projected 177 24,
  .projected 177 25,
  .projected 177 26,
  .projected 177 27,
  .projected 177 28,
  .projected 177 29,
  .projected 177 30,
  .projected 177 31,
  .projected 177 32,
  .projected 177 33,
  .projected 177 34,
  .projected 177 35,
  .projected 177 36,
  .projected 177 37,
  .projected 177 38,
  .projected 177 39,
  .projected 177 40,
  .projected 177 41,
  .projected 177 42,
  .projected 177 43,
  .projected 177 44,
  .projected 177 45,
  .projected 177 46,
  .projected 177 47,
  .projected 177 48,
  .projected 177 49,
  .projected 177 50,
  .projected 177 51,
  .projected 177 52,
  .projected 177 53,
  .projected 177 54,
  .projected 177 55,
  .projected 177 56,
  .projected 177 57,
  .projected 177 58,
  .projected 177 59,
  .projected 177 60,
  .projected 177 61,
  .projected 177 62,
  .projected 177 63,
  .projected 177 64,
  .projected 177 65,
  .projected 177 66,
  .projected 177 67,
  .projected 177 68,
  .projected 177 69,
  .projected 177 70,
  .projected 177 71,
  .projected 177 72,
  .projected 177 73,
  .projected 177 74,
  .projected 177 75,
  .projected 177 76,
  .projected 177 77,
  .projected 177 78,
  .projected 177 79,
  .projected 177 80,
  .projected 177 81,
  .projected 177 82,
  .projected 177 83,
  .projected 177 84,
  .projected 177 85,
  .projected 177 86]

def otherModel_2211_2276 : Sat.Fmla := otherRefs_2211_2276.map otherInterpret

theorem otherMap_2211_2276 : otherRefs_2211_2276.map otherInterpret = otherModel_2211_2276 := rfl

theorem otherEq_2211_2276 : otherModel_2211_2276 = ThirteenPhaseSAT.other_refutation.node_2211_2276 := by
  rfl

def otherRefs_2276_2341 : List (ClauseReference 130) := [
  .projected 177 87,
  .projected 177 88,
  .projected 177 89,
  .projected 177 90,
  .projected 177 91,
  .projected 177 92,
  .projected 177 93,
  .projected 177 94,
  .projected 177 95,
  .projected 177 96,
  .projected 177 97,
  .projected 177 98,
  .projected 177 99,
  .projected 177 100,
  .projected 177 101,
  .projected 177 102,
  .projected 177 103,
  .projected 177 104,
  .projected 177 105,
  .projected 177 106,
  .projected 177 107,
  .projected 177 108,
  .projected 177 109,
  .projected 177 110,
  .projected 177 111,
  .projected 177 112,
  .projected 177 113,
  .projected 177 114,
  .projected 177 115,
  .projected 177 116,
  .projected 177 117,
  .projected 177 118,
  .projected 177 119,
  .projected 177 120,
  .projected 177 121,
  .projected 177 122,
  .projected 177 123,
  .projected 177 124,
  .projected 177 125,
  .projected 177 126,
  .projected 177 127,
  .projected 178 0,
  .projected 178 1,
  .projected 178 2,
  .projected 178 3,
  .projected 178 4,
  .projected 178 5,
  .projected 178 6,
  .projected 178 7,
  .projected 178 8,
  .projected 178 9,
  .projected 178 10,
  .projected 178 11,
  .projected 178 12,
  .projected 178 13,
  .projected 178 14,
  .projected 178 15,
  .projected 178 16,
  .projected 178 17,
  .projected 178 18,
  .projected 178 19,
  .projected 178 20,
  .projected 178 21,
  .projected 178 22,
  .projected 178 23]

def otherModel_2276_2341 : Sat.Fmla := otherRefs_2276_2341.map otherInterpret

theorem otherMap_2276_2341 : otherRefs_2276_2341.map otherInterpret = otherModel_2276_2341 := rfl

theorem otherEq_2276_2341 : otherModel_2276_2341 = ThirteenPhaseSAT.other_refutation.node_2276_2341 := by
  rfl

def otherRefs_2211_2341 : List (ClauseReference 130) := otherRefs_2211_2276 ++ otherRefs_2276_2341

def otherModel_2211_2341 : Sat.Fmla := otherModel_2211_2276 ++ otherModel_2276_2341

theorem otherMap_2211_2341 : otherRefs_2211_2341.map otherInterpret = otherModel_2211_2341 := by
  change (otherRefs_2211_2276 ++ otherRefs_2276_2341).map otherInterpret = otherModel_2211_2276 ++ otherModel_2276_2341
  rw [List.map_append, otherMap_2211_2276, otherMap_2276_2341]

theorem otherEq_2211_2341 : otherModel_2211_2341 = ThirteenPhaseSAT.other_refutation.node_2211_2341 := by
  change otherModel_2211_2276 ++ otherModel_2276_2341 =
    ThirteenPhaseSAT.other_refutation.node_2211_2276 ++
      ThirteenPhaseSAT.other_refutation.node_2276_2341
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2211_2276 otherEq_2276_2341

def otherRefs_2081_2341 : List (ClauseReference 130) := otherRefs_2081_2211 ++ otherRefs_2211_2341

def otherModel_2081_2341 : Sat.Fmla := otherModel_2081_2211 ++ otherModel_2211_2341

theorem otherMap_2081_2341 : otherRefs_2081_2341.map otherInterpret = otherModel_2081_2341 := by
  change (otherRefs_2081_2211 ++ otherRefs_2211_2341).map otherInterpret = otherModel_2081_2211 ++ otherModel_2211_2341
  rw [List.map_append, otherMap_2081_2211, otherMap_2211_2341]

theorem otherEq_2081_2341 : otherModel_2081_2341 = ThirteenPhaseSAT.other_refutation.node_2081_2341 := by
  change otherModel_2081_2211 ++ otherModel_2211_2341 =
    ThirteenPhaseSAT.other_refutation.node_2081_2211 ++
      ThirteenPhaseSAT.other_refutation.node_2211_2341
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2081_2211 otherEq_2211_2341

def otherRefs_2341_2406 : List (ClauseReference 130) := [
  .projected 178 24,
  .projected 178 25,
  .projected 178 26,
  .projected 178 27,
  .projected 178 28,
  .projected 178 29,
  .projected 178 30,
  .projected 178 31,
  .projected 178 32,
  .projected 178 33,
  .projected 178 34,
  .projected 178 35,
  .projected 178 36,
  .projected 178 37,
  .projected 178 38,
  .projected 178 39,
  .projected 178 40,
  .projected 178 41,
  .projected 178 42,
  .projected 178 43,
  .projected 178 44,
  .projected 178 45,
  .projected 178 46,
  .projected 178 47,
  .projected 178 48,
  .projected 178 49,
  .projected 178 50,
  .projected 178 51,
  .projected 178 52,
  .projected 178 53,
  .projected 178 54,
  .projected 178 55,
  .projected 178 56,
  .projected 178 57,
  .projected 178 58,
  .projected 178 59,
  .projected 178 60,
  .projected 178 61,
  .projected 178 62,
  .projected 178 63,
  .projected 178 64,
  .projected 178 65,
  .projected 178 66,
  .projected 178 67,
  .projected 178 68,
  .projected 178 69,
  .projected 178 70,
  .projected 178 71,
  .projected 178 72,
  .projected 178 73,
  .projected 178 74,
  .projected 178 75,
  .projected 178 76,
  .projected 178 77,
  .projected 178 78,
  .projected 178 79,
  .projected 178 80,
  .projected 178 81,
  .projected 178 82,
  .projected 178 83,
  .projected 178 84,
  .projected 178 85,
  .projected 178 86,
  .projected 178 87,
  .projected 178 88]

def otherModel_2341_2406 : Sat.Fmla := otherRefs_2341_2406.map otherInterpret

theorem otherMap_2341_2406 : otherRefs_2341_2406.map otherInterpret = otherModel_2341_2406 := rfl

theorem otherEq_2341_2406 : otherModel_2341_2406 = ThirteenPhaseSAT.other_refutation.node_2341_2406 := by
  rfl

def otherRefs_2406_2471 : List (ClauseReference 130) := [
  .projected 178 89,
  .projected 178 90,
  .projected 178 91,
  .projected 178 92,
  .projected 178 93,
  .projected 178 94,
  .projected 178 95,
  .projected 178 96,
  .projected 178 97,
  .projected 178 98,
  .projected 178 99,
  .projected 178 100,
  .projected 178 101,
  .projected 178 102,
  .projected 178 103,
  .projected 178 104,
  .projected 178 105,
  .projected 178 106,
  .projected 178 107,
  .projected 178 108,
  .projected 178 109,
  .projected 178 110,
  .projected 178 111,
  .projected 178 112,
  .projected 178 113,
  .projected 178 114,
  .projected 178 115,
  .projected 178 116,
  .projected 178 117,
  .projected 178 118,
  .projected 178 119,
  .projected 178 120,
  .projected 178 121,
  .projected 178 122,
  .projected 178 123,
  .projected 178 124,
  .projected 178 125,
  .projected 178 126,
  .projected 178 127,
  .projected 179 0,
  .projected 179 1,
  .projected 179 2,
  .projected 179 3,
  .projected 179 4,
  .projected 179 5,
  .projected 179 6,
  .projected 179 7,
  .projected 179 8,
  .projected 179 9,
  .projected 179 10,
  .projected 179 11,
  .projected 179 12,
  .projected 179 13,
  .projected 179 14,
  .projected 179 15,
  .projected 179 16,
  .projected 179 17,
  .projected 179 18,
  .projected 179 19,
  .projected 179 20,
  .projected 179 21,
  .projected 179 22,
  .projected 179 23,
  .projected 179 24,
  .projected 179 25]

def otherModel_2406_2471 : Sat.Fmla := otherRefs_2406_2471.map otherInterpret

theorem otherMap_2406_2471 : otherRefs_2406_2471.map otherInterpret = otherModel_2406_2471 := rfl

theorem otherEq_2406_2471 : otherModel_2406_2471 = ThirteenPhaseSAT.other_refutation.node_2406_2471 := by
  rfl

def otherRefs_2341_2471 : List (ClauseReference 130) := otherRefs_2341_2406 ++ otherRefs_2406_2471

def otherModel_2341_2471 : Sat.Fmla := otherModel_2341_2406 ++ otherModel_2406_2471

theorem otherMap_2341_2471 : otherRefs_2341_2471.map otherInterpret = otherModel_2341_2471 := by
  change (otherRefs_2341_2406 ++ otherRefs_2406_2471).map otherInterpret = otherModel_2341_2406 ++ otherModel_2406_2471
  rw [List.map_append, otherMap_2341_2406, otherMap_2406_2471]

theorem otherEq_2341_2471 : otherModel_2341_2471 = ThirteenPhaseSAT.other_refutation.node_2341_2471 := by
  change otherModel_2341_2406 ++ otherModel_2406_2471 =
    ThirteenPhaseSAT.other_refutation.node_2341_2406 ++
      ThirteenPhaseSAT.other_refutation.node_2406_2471
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2341_2406 otherEq_2406_2471

def otherRefs_2471_2536 : List (ClauseReference 130) := [
  .projected 179 26,
  .projected 179 27,
  .projected 179 28,
  .projected 179 29,
  .projected 179 30,
  .projected 179 31,
  .projected 179 32,
  .projected 179 33,
  .projected 179 34,
  .projected 179 35,
  .projected 179 36,
  .projected 179 37,
  .projected 179 38,
  .projected 179 39,
  .projected 179 40,
  .projected 179 41,
  .projected 179 42,
  .projected 179 43,
  .projected 179 44,
  .projected 179 45,
  .projected 179 46,
  .projected 179 47,
  .projected 179 48,
  .projected 179 49,
  .projected 179 50,
  .projected 179 51,
  .projected 179 52,
  .projected 179 53,
  .projected 179 54,
  .projected 179 55,
  .projected 179 56,
  .projected 179 57,
  .projected 179 58,
  .projected 179 59,
  .projected 179 60,
  .projected 179 61,
  .projected 179 62,
  .projected 179 63,
  .projected 179 64,
  .projected 179 65,
  .projected 179 66,
  .projected 179 67,
  .projected 179 68,
  .projected 179 69,
  .projected 179 70,
  .projected 179 71,
  .projected 179 72,
  .projected 179 73,
  .projected 179 74,
  .projected 179 75,
  .projected 179 76,
  .projected 179 77,
  .projected 179 78,
  .projected 179 79,
  .projected 179 80,
  .projected 179 81,
  .projected 179 82,
  .projected 179 83,
  .projected 179 84,
  .projected 179 85,
  .projected 179 86,
  .projected 179 87,
  .projected 179 88,
  .projected 179 89,
  .projected 179 90]

def otherModel_2471_2536 : Sat.Fmla := otherRefs_2471_2536.map otherInterpret

theorem otherMap_2471_2536 : otherRefs_2471_2536.map otherInterpret = otherModel_2471_2536 := rfl

theorem otherEq_2471_2536 : otherModel_2471_2536 = ThirteenPhaseSAT.other_refutation.node_2471_2536 := by
  rfl

def otherRefs_2536_2601 : List (ClauseReference 130) := [
  .projected 179 91,
  .projected 179 92,
  .projected 179 93,
  .projected 179 94,
  .projected 179 95,
  .projected 179 96,
  .projected 179 97,
  .projected 179 98,
  .projected 179 99,
  .projected 179 100,
  .projected 179 101,
  .projected 179 102,
  .projected 179 103,
  .projected 179 104,
  .projected 179 105,
  .projected 179 106,
  .projected 179 107,
  .projected 179 108,
  .projected 179 109,
  .projected 179 110,
  .projected 179 111,
  .projected 179 112,
  .projected 179 113,
  .projected 179 114,
  .projected 179 115,
  .projected 179 116,
  .projected 179 117,
  .projected 179 118,
  .projected 179 119,
  .projected 179 120,
  .projected 179 121,
  .projected 179 122,
  .projected 179 123,
  .projected 179 124,
  .projected 179 125,
  .projected 179 126,
  .projected 179 127,
  .projected 180 0,
  .projected 180 1,
  .projected 180 2,
  .projected 180 3,
  .projected 180 4,
  .projected 180 5,
  .projected 180 6,
  .projected 180 7,
  .projected 180 8,
  .projected 180 9,
  .projected 180 10,
  .projected 180 11,
  .projected 180 12,
  .projected 180 13,
  .projected 180 14,
  .projected 180 15,
  .projected 180 16,
  .projected 180 17,
  .projected 180 18,
  .projected 180 19,
  .projected 180 20,
  .projected 180 21,
  .projected 180 22,
  .projected 180 23,
  .projected 180 24,
  .projected 180 25,
  .projected 180 26,
  .projected 180 27]

def otherModel_2536_2601 : Sat.Fmla := otherRefs_2536_2601.map otherInterpret

theorem otherMap_2536_2601 : otherRefs_2536_2601.map otherInterpret = otherModel_2536_2601 := rfl

theorem otherEq_2536_2601 : otherModel_2536_2601 = ThirteenPhaseSAT.other_refutation.node_2536_2601 := by
  rfl

def otherRefs_2471_2601 : List (ClauseReference 130) := otherRefs_2471_2536 ++ otherRefs_2536_2601

def otherModel_2471_2601 : Sat.Fmla := otherModel_2471_2536 ++ otherModel_2536_2601

theorem otherMap_2471_2601 : otherRefs_2471_2601.map otherInterpret = otherModel_2471_2601 := by
  change (otherRefs_2471_2536 ++ otherRefs_2536_2601).map otherInterpret = otherModel_2471_2536 ++ otherModel_2536_2601
  rw [List.map_append, otherMap_2471_2536, otherMap_2536_2601]

theorem otherEq_2471_2601 : otherModel_2471_2601 = ThirteenPhaseSAT.other_refutation.node_2471_2601 := by
  change otherModel_2471_2536 ++ otherModel_2536_2601 =
    ThirteenPhaseSAT.other_refutation.node_2471_2536 ++
      ThirteenPhaseSAT.other_refutation.node_2536_2601
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2471_2536 otherEq_2536_2601

def otherRefs_2341_2601 : List (ClauseReference 130) := otherRefs_2341_2471 ++ otherRefs_2471_2601

def otherModel_2341_2601 : Sat.Fmla := otherModel_2341_2471 ++ otherModel_2471_2601

theorem otherMap_2341_2601 : otherRefs_2341_2601.map otherInterpret = otherModel_2341_2601 := by
  change (otherRefs_2341_2471 ++ otherRefs_2471_2601).map otherInterpret = otherModel_2341_2471 ++ otherModel_2471_2601
  rw [List.map_append, otherMap_2341_2471, otherMap_2471_2601]

theorem otherEq_2341_2601 : otherModel_2341_2601 = ThirteenPhaseSAT.other_refutation.node_2341_2601 := by
  change otherModel_2341_2471 ++ otherModel_2471_2601 =
    ThirteenPhaseSAT.other_refutation.node_2341_2471 ++
      ThirteenPhaseSAT.other_refutation.node_2471_2601
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2341_2471 otherEq_2471_2601

def otherRefs_2081_2601 : List (ClauseReference 130) := otherRefs_2081_2341 ++ otherRefs_2341_2601

def otherModel_2081_2601 : Sat.Fmla := otherModel_2081_2341 ++ otherModel_2341_2601

theorem otherMap_2081_2601 : otherRefs_2081_2601.map otherInterpret = otherModel_2081_2601 := by
  change (otherRefs_2081_2341 ++ otherRefs_2341_2601).map otherInterpret = otherModel_2081_2341 ++ otherModel_2341_2601
  rw [List.map_append, otherMap_2081_2341, otherMap_2341_2601]

theorem otherEq_2081_2601 : otherModel_2081_2601 = ThirteenPhaseSAT.other_refutation.node_2081_2601 := by
  change otherModel_2081_2341 ++ otherModel_2341_2601 =
    ThirteenPhaseSAT.other_refutation.node_2081_2341 ++
      ThirteenPhaseSAT.other_refutation.node_2341_2601
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2081_2341 otherEq_2341_2601

def otherRefs_2601_2666 : List (ClauseReference 130) := [
  .projected 180 28,
  .projected 180 29,
  .projected 180 30,
  .projected 180 31,
  .projected 180 32,
  .projected 180 33,
  .projected 180 34,
  .projected 180 35,
  .projected 180 36,
  .projected 180 37,
  .projected 180 38,
  .projected 180 39,
  .projected 180 40,
  .projected 180 41,
  .projected 180 42,
  .projected 180 43,
  .projected 180 44,
  .projected 180 45,
  .projected 180 46,
  .projected 180 47,
  .projected 180 48,
  .projected 180 49,
  .projected 180 50,
  .projected 180 51,
  .projected 180 52,
  .projected 180 53,
  .projected 180 54,
  .projected 180 55,
  .projected 180 56,
  .projected 180 57,
  .projected 180 58,
  .projected 180 59,
  .projected 180 60,
  .projected 180 61,
  .projected 180 62,
  .projected 180 63,
  .projected 180 64,
  .projected 180 65,
  .projected 180 66,
  .projected 180 67,
  .projected 180 68,
  .projected 180 69,
  .projected 180 70,
  .projected 180 71,
  .projected 180 72,
  .projected 180 73,
  .projected 180 74,
  .projected 180 75,
  .projected 180 76,
  .projected 180 77,
  .projected 180 78,
  .projected 180 79,
  .projected 180 80,
  .projected 180 81,
  .projected 180 82,
  .projected 180 83,
  .projected 180 84,
  .projected 180 85,
  .projected 180 86,
  .projected 180 87,
  .projected 180 88,
  .projected 180 89,
  .projected 180 90,
  .projected 180 91,
  .projected 180 92]

def otherModel_2601_2666 : Sat.Fmla := otherRefs_2601_2666.map otherInterpret

theorem otherMap_2601_2666 : otherRefs_2601_2666.map otherInterpret = otherModel_2601_2666 := rfl

theorem otherEq_2601_2666 : otherModel_2601_2666 = ThirteenPhaseSAT.other_refutation.node_2601_2666 := by
  rfl

def otherRefs_2666_2731 : List (ClauseReference 130) := [
  .projected 180 93,
  .projected 180 94,
  .projected 180 95,
  .projected 180 96,
  .projected 180 97,
  .projected 180 98,
  .projected 180 99,
  .projected 180 100,
  .projected 180 101,
  .projected 180 102,
  .projected 180 103,
  .projected 180 104,
  .projected 180 105,
  .projected 180 106,
  .projected 180 107,
  .projected 180 108,
  .projected 180 109,
  .projected 180 110,
  .projected 180 111,
  .projected 180 112,
  .projected 180 113,
  .projected 180 114,
  .projected 180 115,
  .projected 180 116,
  .projected 180 117,
  .projected 180 118,
  .projected 180 119,
  .projected 180 120,
  .projected 180 121,
  .projected 180 122,
  .projected 180 123,
  .projected 180 124,
  .projected 180 125,
  .projected 180 126,
  .projected 180 127,
  .projected 181 0,
  .projected 181 1,
  .projected 181 2,
  .projected 181 3,
  .projected 181 4,
  .projected 181 5,
  .projected 181 6,
  .projected 181 7,
  .projected 181 8,
  .projected 181 9,
  .projected 181 10,
  .projected 181 11,
  .projected 181 12,
  .projected 181 13,
  .projected 181 14,
  .projected 181 15,
  .projected 181 16,
  .projected 181 17,
  .projected 181 18,
  .projected 181 19,
  .projected 181 20,
  .projected 181 21,
  .projected 181 22,
  .projected 181 23,
  .projected 181 24,
  .projected 181 25,
  .projected 181 26,
  .projected 181 27,
  .projected 181 28,
  .projected 181 29]

def otherModel_2666_2731 : Sat.Fmla := otherRefs_2666_2731.map otherInterpret

theorem otherMap_2666_2731 : otherRefs_2666_2731.map otherInterpret = otherModel_2666_2731 := rfl

theorem otherEq_2666_2731 : otherModel_2666_2731 = ThirteenPhaseSAT.other_refutation.node_2666_2731 := by
  rfl

def otherRefs_2601_2731 : List (ClauseReference 130) := otherRefs_2601_2666 ++ otherRefs_2666_2731

def otherModel_2601_2731 : Sat.Fmla := otherModel_2601_2666 ++ otherModel_2666_2731

theorem otherMap_2601_2731 : otherRefs_2601_2731.map otherInterpret = otherModel_2601_2731 := by
  change (otherRefs_2601_2666 ++ otherRefs_2666_2731).map otherInterpret = otherModel_2601_2666 ++ otherModel_2666_2731
  rw [List.map_append, otherMap_2601_2666, otherMap_2666_2731]

theorem otherEq_2601_2731 : otherModel_2601_2731 = ThirteenPhaseSAT.other_refutation.node_2601_2731 := by
  change otherModel_2601_2666 ++ otherModel_2666_2731 =
    ThirteenPhaseSAT.other_refutation.node_2601_2666 ++
      ThirteenPhaseSAT.other_refutation.node_2666_2731
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2601_2666 otherEq_2666_2731

def otherRefs_2731_2796 : List (ClauseReference 130) := [
  .projected 181 30,
  .projected 181 31,
  .projected 181 32,
  .projected 181 33,
  .projected 181 34,
  .projected 181 35,
  .projected 181 36,
  .projected 181 37,
  .projected 181 38,
  .projected 181 39,
  .projected 181 40,
  .projected 181 41,
  .projected 181 42,
  .projected 181 43,
  .projected 181 44,
  .projected 181 45,
  .projected 181 46,
  .projected 181 47,
  .projected 181 48,
  .projected 181 49,
  .projected 181 50,
  .projected 181 51,
  .projected 181 52,
  .projected 181 53,
  .projected 181 54,
  .projected 181 55,
  .projected 181 56,
  .projected 181 57,
  .projected 181 58,
  .projected 181 59,
  .projected 181 60,
  .projected 181 61,
  .projected 181 62,
  .projected 181 63,
  .projected 181 64,
  .projected 181 65,
  .projected 181 66,
  .projected 181 67,
  .projected 181 68,
  .projected 181 69,
  .projected 181 70,
  .projected 181 71,
  .projected 181 72,
  .projected 181 73,
  .projected 181 74,
  .projected 181 75,
  .projected 181 76,
  .projected 181 77,
  .projected 181 78,
  .projected 181 79,
  .projected 181 80,
  .projected 181 81,
  .projected 181 82,
  .projected 181 83,
  .projected 181 84,
  .projected 181 85,
  .projected 181 86,
  .projected 181 87,
  .projected 181 88,
  .projected 181 89,
  .projected 181 90,
  .projected 181 91,
  .projected 181 92,
  .projected 181 93,
  .projected 181 94]

def otherModel_2731_2796 : Sat.Fmla := otherRefs_2731_2796.map otherInterpret

theorem otherMap_2731_2796 : otherRefs_2731_2796.map otherInterpret = otherModel_2731_2796 := rfl

theorem otherEq_2731_2796 : otherModel_2731_2796 = ThirteenPhaseSAT.other_refutation.node_2731_2796 := by
  rfl

def otherRefs_2796_2861 : List (ClauseReference 130) := [
  .projected 181 95,
  .projected 181 96,
  .projected 181 97,
  .projected 181 98,
  .projected 181 99,
  .projected 181 100,
  .projected 181 101,
  .projected 181 102,
  .projected 181 103,
  .projected 181 104,
  .projected 181 105,
  .projected 181 106,
  .projected 181 107,
  .projected 181 108,
  .projected 181 109,
  .projected 181 110,
  .projected 181 111,
  .projected 181 112,
  .projected 181 113,
  .projected 181 114,
  .projected 181 115,
  .projected 181 116,
  .projected 181 117,
  .projected 181 118,
  .projected 181 119,
  .projected 181 120,
  .projected 181 121,
  .projected 181 122,
  .projected 181 123,
  .projected 181 124,
  .projected 181 125,
  .projected 181 126,
  .projected 181 127,
  .projected 182 0,
  .projected 182 1,
  .projected 182 2,
  .projected 182 3,
  .projected 182 4,
  .projected 182 5,
  .projected 182 6,
  .projected 182 7,
  .projected 182 8,
  .projected 182 9,
  .projected 182 10,
  .projected 182 11,
  .projected 182 12,
  .projected 182 13,
  .projected 182 14,
  .projected 182 15,
  .projected 182 16,
  .projected 182 17,
  .projected 182 18,
  .projected 182 19,
  .projected 182 20,
  .projected 182 21,
  .projected 182 22,
  .projected 182 23,
  .projected 182 24,
  .projected 182 25,
  .projected 182 26,
  .projected 182 27,
  .projected 182 28,
  .projected 182 29,
  .projected 182 30,
  .projected 182 31]

def otherModel_2796_2861 : Sat.Fmla := otherRefs_2796_2861.map otherInterpret

theorem otherMap_2796_2861 : otherRefs_2796_2861.map otherInterpret = otherModel_2796_2861 := rfl

theorem otherEq_2796_2861 : otherModel_2796_2861 = ThirteenPhaseSAT.other_refutation.node_2796_2861 := by
  rfl

def otherRefs_2731_2861 : List (ClauseReference 130) := otherRefs_2731_2796 ++ otherRefs_2796_2861

def otherModel_2731_2861 : Sat.Fmla := otherModel_2731_2796 ++ otherModel_2796_2861

theorem otherMap_2731_2861 : otherRefs_2731_2861.map otherInterpret = otherModel_2731_2861 := by
  change (otherRefs_2731_2796 ++ otherRefs_2796_2861).map otherInterpret = otherModel_2731_2796 ++ otherModel_2796_2861
  rw [List.map_append, otherMap_2731_2796, otherMap_2796_2861]

theorem otherEq_2731_2861 : otherModel_2731_2861 = ThirteenPhaseSAT.other_refutation.node_2731_2861 := by
  change otherModel_2731_2796 ++ otherModel_2796_2861 =
    ThirteenPhaseSAT.other_refutation.node_2731_2796 ++
      ThirteenPhaseSAT.other_refutation.node_2796_2861
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2731_2796 otherEq_2796_2861

def otherRefs_2601_2861 : List (ClauseReference 130) := otherRefs_2601_2731 ++ otherRefs_2731_2861

def otherModel_2601_2861 : Sat.Fmla := otherModel_2601_2731 ++ otherModel_2731_2861

theorem otherMap_2601_2861 : otherRefs_2601_2861.map otherInterpret = otherModel_2601_2861 := by
  change (otherRefs_2601_2731 ++ otherRefs_2731_2861).map otherInterpret = otherModel_2601_2731 ++ otherModel_2731_2861
  rw [List.map_append, otherMap_2601_2731, otherMap_2731_2861]

theorem otherEq_2601_2861 : otherModel_2601_2861 = ThirteenPhaseSAT.other_refutation.node_2601_2861 := by
  change otherModel_2601_2731 ++ otherModel_2731_2861 =
    ThirteenPhaseSAT.other_refutation.node_2601_2731 ++
      ThirteenPhaseSAT.other_refutation.node_2731_2861
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2601_2731 otherEq_2731_2861

def otherRefs_2861_2926 : List (ClauseReference 130) := [
  .projected 182 32,
  .projected 182 33,
  .projected 182 34,
  .projected 182 35,
  .projected 182 36,
  .projected 182 37,
  .projected 182 38,
  .projected 182 39,
  .projected 182 40,
  .projected 182 41,
  .projected 182 42,
  .projected 182 43,
  .projected 182 44,
  .projected 182 45,
  .projected 182 46,
  .projected 182 47,
  .projected 182 48,
  .projected 182 49,
  .projected 182 50,
  .projected 182 51,
  .projected 182 52,
  .projected 182 53,
  .projected 182 54,
  .projected 182 55,
  .projected 182 56,
  .projected 182 57,
  .projected 182 58,
  .projected 182 59,
  .projected 182 60,
  .projected 182 61,
  .projected 182 62,
  .projected 182 63,
  .projected 182 64,
  .projected 182 65,
  .projected 182 66,
  .projected 182 67,
  .projected 182 68,
  .projected 182 69,
  .projected 182 70,
  .projected 182 71,
  .projected 182 72,
  .projected 182 73,
  .projected 182 74,
  .projected 182 75,
  .projected 182 76,
  .projected 182 77,
  .projected 182 78,
  .projected 182 79,
  .projected 182 80,
  .projected 182 81,
  .projected 182 82,
  .projected 182 83,
  .projected 182 84,
  .projected 182 85,
  .projected 182 86,
  .projected 182 87,
  .projected 182 88,
  .projected 182 89,
  .projected 182 90,
  .projected 182 91,
  .projected 182 92,
  .projected 182 93,
  .projected 182 94,
  .projected 182 95,
  .projected 182 96]

def otherModel_2861_2926 : Sat.Fmla := otherRefs_2861_2926.map otherInterpret

theorem otherMap_2861_2926 : otherRefs_2861_2926.map otherInterpret = otherModel_2861_2926 := rfl

theorem otherEq_2861_2926 : otherModel_2861_2926 = ThirteenPhaseSAT.other_refutation.node_2861_2926 := by
  rfl

def otherRefs_2926_2991 : List (ClauseReference 130) := [
  .projected 182 97,
  .projected 182 98,
  .projected 182 99,
  .projected 182 100,
  .projected 182 101,
  .projected 182 102,
  .projected 182 103,
  .projected 182 104,
  .projected 182 105,
  .projected 182 106,
  .projected 182 107,
  .projected 182 108,
  .projected 182 109,
  .projected 182 110,
  .projected 182 111,
  .projected 182 112,
  .projected 182 113,
  .projected 182 114,
  .projected 182 115,
  .projected 182 116,
  .projected 182 117,
  .projected 182 118,
  .projected 182 119,
  .projected 182 120,
  .projected 182 121,
  .projected 182 122,
  .projected 182 123,
  .projected 182 124,
  .projected 182 125,
  .projected 182 126,
  .projected 182 127,
  .projected 183 0,
  .projected 183 1,
  .projected 183 2,
  .projected 183 3,
  .projected 183 4,
  .projected 183 5,
  .projected 183 6,
  .projected 183 7,
  .projected 183 8,
  .projected 183 9,
  .projected 183 10,
  .projected 183 11,
  .projected 183 12,
  .projected 183 13,
  .projected 183 14,
  .projected 183 15,
  .projected 183 16,
  .projected 183 17,
  .projected 183 18,
  .projected 183 19,
  .projected 183 20,
  .projected 183 21,
  .projected 183 22,
  .projected 183 23,
  .projected 183 24,
  .projected 183 25,
  .projected 183 26,
  .projected 183 27,
  .projected 183 28,
  .projected 183 29,
  .projected 183 30,
  .projected 183 31,
  .projected 183 32,
  .projected 183 33]

def otherModel_2926_2991 : Sat.Fmla := otherRefs_2926_2991.map otherInterpret

theorem otherMap_2926_2991 : otherRefs_2926_2991.map otherInterpret = otherModel_2926_2991 := rfl

theorem otherEq_2926_2991 : otherModel_2926_2991 = ThirteenPhaseSAT.other_refutation.node_2926_2991 := by
  rfl

def otherRefs_2861_2991 : List (ClauseReference 130) := otherRefs_2861_2926 ++ otherRefs_2926_2991

def otherModel_2861_2991 : Sat.Fmla := otherModel_2861_2926 ++ otherModel_2926_2991

theorem otherMap_2861_2991 : otherRefs_2861_2991.map otherInterpret = otherModel_2861_2991 := by
  change (otherRefs_2861_2926 ++ otherRefs_2926_2991).map otherInterpret = otherModel_2861_2926 ++ otherModel_2926_2991
  rw [List.map_append, otherMap_2861_2926, otherMap_2926_2991]

theorem otherEq_2861_2991 : otherModel_2861_2991 = ThirteenPhaseSAT.other_refutation.node_2861_2991 := by
  change otherModel_2861_2926 ++ otherModel_2926_2991 =
    ThirteenPhaseSAT.other_refutation.node_2861_2926 ++
      ThirteenPhaseSAT.other_refutation.node_2926_2991
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2861_2926 otherEq_2926_2991

def otherRefs_2991_3056 : List (ClauseReference 130) := [
  .projected 183 34,
  .projected 183 35,
  .projected 183 36,
  .projected 183 37,
  .projected 183 38,
  .projected 183 39,
  .projected 183 40,
  .projected 183 41,
  .projected 183 42,
  .projected 183 43,
  .projected 183 44,
  .projected 183 45,
  .projected 183 46,
  .projected 183 47,
  .projected 183 48,
  .projected 183 49,
  .projected 183 50,
  .projected 183 51,
  .projected 183 52,
  .projected 183 53,
  .projected 183 54,
  .projected 183 55,
  .projected 183 56,
  .projected 183 57,
  .projected 183 58,
  .projected 183 59,
  .projected 183 60,
  .projected 183 61,
  .projected 183 62,
  .projected 183 63,
  .projected 183 64,
  .projected 183 65,
  .projected 183 66,
  .projected 183 67,
  .projected 183 68,
  .projected 183 69,
  .projected 183 70,
  .projected 183 71,
  .projected 183 72,
  .projected 183 73,
  .projected 183 74,
  .projected 183 75,
  .projected 183 76,
  .projected 183 77,
  .projected 183 78,
  .projected 183 79,
  .projected 183 80,
  .projected 183 81,
  .projected 183 82,
  .projected 183 83,
  .projected 183 84,
  .projected 183 85,
  .projected 183 86,
  .projected 183 87,
  .projected 183 88,
  .projected 183 89,
  .projected 183 90,
  .projected 183 91,
  .projected 183 92,
  .projected 183 93,
  .projected 183 94,
  .projected 183 95,
  .projected 183 96,
  .projected 183 97,
  .projected 183 98]

def otherModel_2991_3056 : Sat.Fmla := otherRefs_2991_3056.map otherInterpret

theorem otherMap_2991_3056 : otherRefs_2991_3056.map otherInterpret = otherModel_2991_3056 := rfl

theorem otherEq_2991_3056 : otherModel_2991_3056 = ThirteenPhaseSAT.other_refutation.node_2991_3056 := by
  rfl

def otherRefs_3056_3122 : List (ClauseReference 130) := [
  .projected 183 99,
  .projected 183 100,
  .projected 183 101,
  .projected 183 102,
  .projected 183 103,
  .projected 183 104,
  .projected 183 105,
  .projected 183 106,
  .projected 183 107,
  .projected 183 108,
  .projected 183 109,
  .projected 183 110,
  .projected 183 111,
  .projected 183 112,
  .projected 183 113,
  .projected 183 114,
  .projected 183 115,
  .projected 183 116,
  .projected 183 117,
  .projected 183 118,
  .projected 183 119,
  .projected 183 120,
  .projected 183 121,
  .projected 183 122,
  .projected 183 123,
  .projected 183 124,
  .projected 183 125,
  .projected 183 126,
  .projected 183 127,
  .projected 184 0,
  .projected 184 1,
  .projected 184 2,
  .projected 184 3,
  .projected 184 4,
  .projected 184 5,
  .projected 184 6,
  .projected 184 7,
  .projected 184 8,
  .projected 184 9,
  .projected 184 10,
  .projected 184 11,
  .projected 184 12,
  .projected 184 13,
  .projected 184 14,
  .projected 184 15,
  .projected 184 16,
  .projected 184 17,
  .projected 184 18,
  .projected 184 19,
  .projected 184 20,
  .projected 184 21,
  .projected 184 22,
  .projected 184 23,
  .projected 184 24,
  .projected 184 25,
  .projected 184 26,
  .projected 184 27,
  .projected 184 28,
  .projected 184 29,
  .projected 184 30,
  .projected 184 31,
  .projected 184 32,
  .projected 184 33,
  .projected 184 34,
  .projected 184 35,
  .projected 184 36]

def otherModel_3056_3122 : Sat.Fmla := otherRefs_3056_3122.map otherInterpret

theorem otherMap_3056_3122 : otherRefs_3056_3122.map otherInterpret = otherModel_3056_3122 := rfl

theorem otherEq_3056_3122 : otherModel_3056_3122 = ThirteenPhaseSAT.other_refutation.node_3056_3122 := by
  rfl

def otherRefs_2991_3122 : List (ClauseReference 130) := otherRefs_2991_3056 ++ otherRefs_3056_3122

def otherModel_2991_3122 : Sat.Fmla := otherModel_2991_3056 ++ otherModel_3056_3122

theorem otherMap_2991_3122 : otherRefs_2991_3122.map otherInterpret = otherModel_2991_3122 := by
  change (otherRefs_2991_3056 ++ otherRefs_3056_3122).map otherInterpret = otherModel_2991_3056 ++ otherModel_3056_3122
  rw [List.map_append, otherMap_2991_3056, otherMap_3056_3122]

theorem otherEq_2991_3122 : otherModel_2991_3122 = ThirteenPhaseSAT.other_refutation.node_2991_3122 := by
  change otherModel_2991_3056 ++ otherModel_3056_3122 =
    ThirteenPhaseSAT.other_refutation.node_2991_3056 ++
      ThirteenPhaseSAT.other_refutation.node_3056_3122
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2991_3056 otherEq_3056_3122

def otherRefs_2861_3122 : List (ClauseReference 130) := otherRefs_2861_2991 ++ otherRefs_2991_3122

def otherModel_2861_3122 : Sat.Fmla := otherModel_2861_2991 ++ otherModel_2991_3122

theorem otherMap_2861_3122 : otherRefs_2861_3122.map otherInterpret = otherModel_2861_3122 := by
  change (otherRefs_2861_2991 ++ otherRefs_2991_3122).map otherInterpret = otherModel_2861_2991 ++ otherModel_2991_3122
  rw [List.map_append, otherMap_2861_2991, otherMap_2991_3122]

theorem otherEq_2861_3122 : otherModel_2861_3122 = ThirteenPhaseSAT.other_refutation.node_2861_3122 := by
  change otherModel_2861_2991 ++ otherModel_2991_3122 =
    ThirteenPhaseSAT.other_refutation.node_2861_2991 ++
      ThirteenPhaseSAT.other_refutation.node_2991_3122
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2861_2991 otherEq_2991_3122

def otherRefs_2601_3122 : List (ClauseReference 130) := otherRefs_2601_2861 ++ otherRefs_2861_3122

def otherModel_2601_3122 : Sat.Fmla := otherModel_2601_2861 ++ otherModel_2861_3122

theorem otherMap_2601_3122 : otherRefs_2601_3122.map otherInterpret = otherModel_2601_3122 := by
  change (otherRefs_2601_2861 ++ otherRefs_2861_3122).map otherInterpret = otherModel_2601_2861 ++ otherModel_2861_3122
  rw [List.map_append, otherMap_2601_2861, otherMap_2861_3122]

theorem otherEq_2601_3122 : otherModel_2601_3122 = ThirteenPhaseSAT.other_refutation.node_2601_3122 := by
  change otherModel_2601_2861 ++ otherModel_2861_3122 =
    ThirteenPhaseSAT.other_refutation.node_2601_2861 ++
      ThirteenPhaseSAT.other_refutation.node_2861_3122
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2601_2861 otherEq_2861_3122

def otherRefs_2081_3122 : List (ClauseReference 130) := otherRefs_2081_2601 ++ otherRefs_2601_3122

def otherModel_2081_3122 : Sat.Fmla := otherModel_2081_2601 ++ otherModel_2601_3122

theorem otherMap_2081_3122 : otherRefs_2081_3122.map otherInterpret = otherModel_2081_3122 := by
  change (otherRefs_2081_2601 ++ otherRefs_2601_3122).map otherInterpret = otherModel_2081_2601 ++ otherModel_2601_3122
  rw [List.map_append, otherMap_2081_2601, otherMap_2601_3122]

theorem otherEq_2081_3122 : otherModel_2081_3122 = ThirteenPhaseSAT.other_refutation.node_2081_3122 := by
  change otherModel_2081_2601 ++ otherModel_2601_3122 =
    ThirteenPhaseSAT.other_refutation.node_2081_2601 ++
      ThirteenPhaseSAT.other_refutation.node_2601_3122
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2081_2601 otherEq_2601_3122

def otherRefs_3122_3187 : List (ClauseReference 130) := [
  .projected 184 37,
  .projected 184 38,
  .projected 184 39,
  .projected 184 40,
  .projected 184 41,
  .projected 184 42,
  .projected 184 43,
  .projected 184 44,
  .projected 184 45,
  .projected 184 46,
  .projected 184 47,
  .projected 184 48,
  .projected 184 49,
  .projected 184 50,
  .projected 184 51,
  .projected 184 52,
  .projected 184 53,
  .projected 184 54,
  .projected 184 55,
  .projected 184 56,
  .projected 184 57,
  .projected 184 58,
  .projected 184 59,
  .projected 184 60,
  .projected 184 61,
  .projected 184 62,
  .projected 184 63,
  .projected 184 64,
  .projected 184 65,
  .projected 184 66,
  .projected 184 67,
  .projected 184 68,
  .projected 184 69,
  .projected 184 70,
  .projected 184 71,
  .projected 184 72,
  .projected 184 73,
  .projected 184 74,
  .projected 184 75,
  .projected 184 76,
  .projected 184 77,
  .projected 184 78,
  .projected 184 79,
  .projected 184 80,
  .projected 184 81,
  .projected 184 82,
  .projected 184 83,
  .projected 184 84,
  .projected 184 85,
  .projected 184 86,
  .projected 184 87,
  .projected 184 88,
  .projected 184 89,
  .projected 184 90,
  .projected 184 91,
  .projected 184 92,
  .projected 184 93,
  .projected 184 94,
  .projected 184 95,
  .projected 184 96,
  .projected 184 97,
  .projected 184 98,
  .projected 184 99,
  .projected 184 100,
  .projected 184 101]

def otherModel_3122_3187 : Sat.Fmla := otherRefs_3122_3187.map otherInterpret

theorem otherMap_3122_3187 : otherRefs_3122_3187.map otherInterpret = otherModel_3122_3187 := rfl

theorem otherEq_3122_3187 : otherModel_3122_3187 = ThirteenPhaseSAT.other_refutation.node_3122_3187 := by
  rfl

def otherRefs_3187_3252 : List (ClauseReference 130) := [
  .projected 184 102,
  .projected 184 103,
  .projected 184 104,
  .projected 184 105,
  .projected 184 106,
  .projected 184 107,
  .projected 184 108,
  .projected 184 109,
  .projected 184 110,
  .projected 184 111,
  .projected 184 112,
  .projected 184 113,
  .projected 184 114,
  .projected 184 115,
  .projected 184 116,
  .projected 184 117,
  .projected 184 118,
  .projected 184 119,
  .projected 184 120,
  .projected 184 121,
  .projected 184 122,
  .projected 184 123,
  .projected 184 124,
  .projected 184 125,
  .projected 184 126,
  .projected 184 127,
  .projected 185 0,
  .projected 185 1,
  .projected 185 2,
  .projected 185 3,
  .projected 185 4,
  .projected 185 5,
  .projected 185 6,
  .projected 185 7,
  .projected 185 8,
  .projected 185 9,
  .projected 185 10,
  .projected 185 11,
  .projected 185 12,
  .projected 185 13,
  .projected 185 14,
  .projected 185 15,
  .projected 185 16,
  .projected 185 17,
  .projected 185 18,
  .projected 185 19,
  .projected 185 20,
  .projected 185 21,
  .projected 185 22,
  .projected 185 23,
  .projected 185 24,
  .projected 185 25,
  .projected 185 26,
  .projected 185 27,
  .projected 185 28,
  .projected 185 29,
  .projected 185 30,
  .projected 185 31,
  .projected 185 32,
  .projected 185 33,
  .projected 185 34,
  .projected 185 35,
  .projected 185 36,
  .projected 185 37,
  .projected 185 38]

def otherModel_3187_3252 : Sat.Fmla := otherRefs_3187_3252.map otherInterpret

theorem otherMap_3187_3252 : otherRefs_3187_3252.map otherInterpret = otherModel_3187_3252 := rfl

theorem otherEq_3187_3252 : otherModel_3187_3252 = ThirteenPhaseSAT.other_refutation.node_3187_3252 := by
  rfl

def otherRefs_3122_3252 : List (ClauseReference 130) := otherRefs_3122_3187 ++ otherRefs_3187_3252

def otherModel_3122_3252 : Sat.Fmla := otherModel_3122_3187 ++ otherModel_3187_3252

theorem otherMap_3122_3252 : otherRefs_3122_3252.map otherInterpret = otherModel_3122_3252 := by
  change (otherRefs_3122_3187 ++ otherRefs_3187_3252).map otherInterpret = otherModel_3122_3187 ++ otherModel_3187_3252
  rw [List.map_append, otherMap_3122_3187, otherMap_3187_3252]

theorem otherEq_3122_3252 : otherModel_3122_3252 = ThirteenPhaseSAT.other_refutation.node_3122_3252 := by
  change otherModel_3122_3187 ++ otherModel_3187_3252 =
    ThirteenPhaseSAT.other_refutation.node_3122_3187 ++
      ThirteenPhaseSAT.other_refutation.node_3187_3252
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3122_3187 otherEq_3187_3252

def otherRefs_3252_3317 : List (ClauseReference 130) := [
  .projected 185 39,
  .projected 185 40,
  .projected 185 41,
  .projected 185 42,
  .projected 185 43,
  .projected 185 44,
  .projected 185 45,
  .projected 185 46,
  .projected 185 47,
  .projected 185 48,
  .projected 185 49,
  .projected 185 50,
  .projected 185 51,
  .projected 185 52,
  .projected 185 53,
  .projected 185 54,
  .projected 185 55,
  .projected 185 56,
  .projected 185 57,
  .projected 185 58,
  .projected 185 59,
  .projected 185 60,
  .projected 185 61,
  .projected 185 62,
  .projected 185 63,
  .projected 185 64,
  .projected 185 65,
  .projected 185 66,
  .projected 185 67,
  .projected 185 68,
  .projected 185 69,
  .projected 185 70,
  .projected 185 71,
  .projected 185 72,
  .projected 185 73,
  .projected 185 74,
  .projected 185 75,
  .projected 185 76,
  .projected 185 77,
  .projected 185 78,
  .projected 185 79,
  .projected 185 80,
  .projected 185 81,
  .projected 185 82,
  .projected 185 83,
  .projected 185 84,
  .projected 185 85,
  .projected 185 86,
  .projected 185 87,
  .projected 185 88,
  .projected 185 89,
  .projected 185 90,
  .projected 185 91,
  .projected 185 92,
  .projected 185 93,
  .projected 185 94,
  .projected 185 95,
  .projected 185 96,
  .projected 185 97,
  .projected 185 98,
  .projected 185 99,
  .projected 185 100,
  .projected 185 101,
  .projected 185 102,
  .projected 185 103]

def otherModel_3252_3317 : Sat.Fmla := otherRefs_3252_3317.map otherInterpret

theorem otherMap_3252_3317 : otherRefs_3252_3317.map otherInterpret = otherModel_3252_3317 := rfl

theorem otherEq_3252_3317 : otherModel_3252_3317 = ThirteenPhaseSAT.other_refutation.node_3252_3317 := by
  rfl

def otherRefs_3317_3382 : List (ClauseReference 130) := [
  .projected 185 104,
  .projected 185 105,
  .projected 185 106,
  .projected 185 107,
  .projected 185 108,
  .projected 185 109,
  .projected 185 110,
  .projected 185 111,
  .projected 185 112,
  .projected 185 113,
  .projected 185 114,
  .projected 185 115,
  .projected 185 116,
  .projected 185 117,
  .projected 185 118,
  .projected 185 119,
  .projected 185 120,
  .projected 185 121,
  .projected 185 122,
  .projected 185 123,
  .projected 185 124,
  .projected 185 125,
  .projected 185 126,
  .projected 185 127,
  .projected 186 0,
  .projected 186 1,
  .projected 186 2,
  .projected 186 3,
  .projected 186 4,
  .projected 186 5,
  .projected 186 6,
  .projected 186 7,
  .projected 186 8,
  .projected 186 9,
  .projected 186 10,
  .projected 186 11,
  .projected 186 12,
  .projected 186 13,
  .projected 186 14,
  .projected 186 15,
  .projected 186 16,
  .projected 186 17,
  .projected 186 18,
  .projected 186 19,
  .projected 186 20,
  .projected 186 21,
  .projected 186 22,
  .projected 186 23,
  .projected 186 24,
  .projected 186 25,
  .projected 186 26,
  .projected 186 27,
  .projected 186 28,
  .projected 186 29,
  .projected 186 30,
  .projected 186 31,
  .projected 186 32,
  .projected 186 33,
  .projected 186 34,
  .projected 186 35,
  .projected 186 36,
  .projected 186 37,
  .projected 186 38,
  .projected 186 39,
  .projected 186 40]

def otherModel_3317_3382 : Sat.Fmla := otherRefs_3317_3382.map otherInterpret

theorem otherMap_3317_3382 : otherRefs_3317_3382.map otherInterpret = otherModel_3317_3382 := rfl

theorem otherEq_3317_3382 : otherModel_3317_3382 = ThirteenPhaseSAT.other_refutation.node_3317_3382 := by
  rfl

def otherRefs_3252_3382 : List (ClauseReference 130) := otherRefs_3252_3317 ++ otherRefs_3317_3382

def otherModel_3252_3382 : Sat.Fmla := otherModel_3252_3317 ++ otherModel_3317_3382

theorem otherMap_3252_3382 : otherRefs_3252_3382.map otherInterpret = otherModel_3252_3382 := by
  change (otherRefs_3252_3317 ++ otherRefs_3317_3382).map otherInterpret = otherModel_3252_3317 ++ otherModel_3317_3382
  rw [List.map_append, otherMap_3252_3317, otherMap_3317_3382]

theorem otherEq_3252_3382 : otherModel_3252_3382 = ThirteenPhaseSAT.other_refutation.node_3252_3382 := by
  change otherModel_3252_3317 ++ otherModel_3317_3382 =
    ThirteenPhaseSAT.other_refutation.node_3252_3317 ++
      ThirteenPhaseSAT.other_refutation.node_3317_3382
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3252_3317 otherEq_3317_3382

def otherRefs_3122_3382 : List (ClauseReference 130) := otherRefs_3122_3252 ++ otherRefs_3252_3382

def otherModel_3122_3382 : Sat.Fmla := otherModel_3122_3252 ++ otherModel_3252_3382

theorem otherMap_3122_3382 : otherRefs_3122_3382.map otherInterpret = otherModel_3122_3382 := by
  change (otherRefs_3122_3252 ++ otherRefs_3252_3382).map otherInterpret = otherModel_3122_3252 ++ otherModel_3252_3382
  rw [List.map_append, otherMap_3122_3252, otherMap_3252_3382]

theorem otherEq_3122_3382 : otherModel_3122_3382 = ThirteenPhaseSAT.other_refutation.node_3122_3382 := by
  change otherModel_3122_3252 ++ otherModel_3252_3382 =
    ThirteenPhaseSAT.other_refutation.node_3122_3252 ++
      ThirteenPhaseSAT.other_refutation.node_3252_3382
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3122_3252 otherEq_3252_3382

def otherRefs_3382_3447 : List (ClauseReference 130) := [
  .projected 186 41,
  .projected 186 42,
  .projected 186 43,
  .projected 186 44,
  .projected 186 45,
  .projected 186 46,
  .projected 186 47,
  .projected 186 48,
  .projected 186 49,
  .projected 186 50,
  .projected 186 51,
  .projected 186 52,
  .projected 186 53,
  .projected 186 54,
  .projected 186 55,
  .projected 186 56,
  .projected 186 57,
  .projected 186 58,
  .projected 186 59,
  .projected 186 60,
  .projected 186 61,
  .projected 186 62,
  .projected 186 63,
  .projected 186 64,
  .projected 186 65,
  .projected 186 66,
  .projected 186 67,
  .projected 186 68,
  .projected 186 69,
  .projected 186 70,
  .projected 186 71,
  .projected 186 72,
  .projected 186 73,
  .projected 186 74,
  .projected 186 75,
  .projected 186 76,
  .projected 186 77,
  .projected 186 78,
  .projected 186 79,
  .projected 186 80,
  .projected 186 81,
  .projected 186 82,
  .projected 186 83,
  .projected 186 84,
  .projected 186 85,
  .projected 186 86,
  .projected 186 87,
  .projected 186 88,
  .projected 186 89,
  .projected 186 90,
  .projected 186 91,
  .projected 186 92,
  .projected 186 93,
  .projected 186 94,
  .projected 186 95,
  .projected 186 96,
  .projected 186 97,
  .projected 186 98,
  .projected 186 99,
  .projected 186 100,
  .projected 186 101,
  .projected 186 102,
  .projected 186 103,
  .projected 186 104,
  .projected 186 105]

def otherModel_3382_3447 : Sat.Fmla := otherRefs_3382_3447.map otherInterpret

theorem otherMap_3382_3447 : otherRefs_3382_3447.map otherInterpret = otherModel_3382_3447 := rfl

theorem otherEq_3382_3447 : otherModel_3382_3447 = ThirteenPhaseSAT.other_refutation.node_3382_3447 := by
  rfl

def otherRefs_3447_3512 : List (ClauseReference 130) := [
  .projected 186 106,
  .projected 186 107,
  .projected 186 108,
  .projected 186 109,
  .projected 186 110,
  .projected 186 111,
  .projected 186 112,
  .projected 186 113,
  .projected 186 114,
  .projected 186 115,
  .projected 186 116,
  .projected 186 117,
  .projected 186 118,
  .projected 186 119,
  .projected 186 120,
  .projected 186 121,
  .projected 186 122,
  .projected 186 123,
  .projected 186 124,
  .projected 186 125,
  .projected 186 126,
  .projected 186 127,
  .projected 187 0,
  .projected 187 1,
  .projected 187 2,
  .projected 187 3,
  .projected 187 4,
  .projected 187 5,
  .projected 187 6,
  .projected 187 7,
  .projected 187 8,
  .projected 187 9,
  .projected 187 10,
  .projected 187 11,
  .projected 187 12,
  .projected 187 13,
  .projected 187 14,
  .projected 187 15,
  .projected 187 16,
  .projected 187 17,
  .projected 187 18,
  .projected 187 19,
  .projected 187 20,
  .projected 187 21,
  .projected 187 22,
  .projected 187 23,
  .projected 187 24,
  .projected 187 25,
  .projected 187 26,
  .projected 187 27,
  .projected 187 28,
  .projected 187 29,
  .projected 187 30,
  .projected 187 31,
  .projected 187 32,
  .projected 187 33,
  .projected 187 34,
  .projected 187 35,
  .projected 187 36,
  .projected 187 37,
  .projected 187 38,
  .projected 187 39,
  .projected 187 40,
  .projected 187 41,
  .projected 187 42]

def otherModel_3447_3512 : Sat.Fmla := otherRefs_3447_3512.map otherInterpret

theorem otherMap_3447_3512 : otherRefs_3447_3512.map otherInterpret = otherModel_3447_3512 := rfl

theorem otherEq_3447_3512 : otherModel_3447_3512 = ThirteenPhaseSAT.other_refutation.node_3447_3512 := by
  rfl

def otherRefs_3382_3512 : List (ClauseReference 130) := otherRefs_3382_3447 ++ otherRefs_3447_3512

def otherModel_3382_3512 : Sat.Fmla := otherModel_3382_3447 ++ otherModel_3447_3512

theorem otherMap_3382_3512 : otherRefs_3382_3512.map otherInterpret = otherModel_3382_3512 := by
  change (otherRefs_3382_3447 ++ otherRefs_3447_3512).map otherInterpret = otherModel_3382_3447 ++ otherModel_3447_3512
  rw [List.map_append, otherMap_3382_3447, otherMap_3447_3512]

theorem otherEq_3382_3512 : otherModel_3382_3512 = ThirteenPhaseSAT.other_refutation.node_3382_3512 := by
  change otherModel_3382_3447 ++ otherModel_3447_3512 =
    ThirteenPhaseSAT.other_refutation.node_3382_3447 ++
      ThirteenPhaseSAT.other_refutation.node_3447_3512
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3382_3447 otherEq_3447_3512

def otherRefs_3512_3577 : List (ClauseReference 130) := [
  .projected 187 43,
  .projected 187 44,
  .projected 187 45,
  .projected 187 46,
  .projected 187 47,
  .projected 187 48,
  .projected 187 49,
  .projected 187 50,
  .projected 187 51,
  .projected 187 52,
  .projected 187 53,
  .projected 187 54,
  .projected 187 55,
  .projected 187 56,
  .projected 187 57,
  .projected 187 58,
  .projected 187 59,
  .projected 187 60,
  .projected 187 61,
  .projected 187 62,
  .projected 187 63,
  .projected 187 64,
  .projected 187 65,
  .projected 187 66,
  .projected 187 67,
  .projected 187 68,
  .projected 187 69,
  .projected 187 70,
  .projected 187 71,
  .projected 187 72,
  .projected 187 73,
  .projected 187 74,
  .projected 187 75,
  .projected 187 76,
  .projected 187 77,
  .projected 187 78,
  .projected 187 79,
  .projected 187 80,
  .projected 187 81,
  .projected 187 82,
  .projected 187 83,
  .projected 187 84,
  .projected 187 85,
  .projected 187 86,
  .projected 187 87,
  .projected 187 88,
  .projected 187 89,
  .projected 187 90,
  .projected 187 91,
  .projected 187 92,
  .projected 187 93,
  .projected 187 94,
  .projected 187 95,
  .projected 187 96,
  .projected 187 97,
  .projected 187 98,
  .projected 187 99,
  .projected 187 100,
  .projected 187 101,
  .projected 187 102,
  .projected 187 103,
  .projected 187 104,
  .projected 187 105,
  .projected 187 106,
  .projected 187 107]

def otherModel_3512_3577 : Sat.Fmla := otherRefs_3512_3577.map otherInterpret

theorem otherMap_3512_3577 : otherRefs_3512_3577.map otherInterpret = otherModel_3512_3577 := rfl

theorem otherEq_3512_3577 : otherModel_3512_3577 = ThirteenPhaseSAT.other_refutation.node_3512_3577 := by
  rfl

def otherRefs_3577_3642 : List (ClauseReference 130) := [
  .projected 187 108,
  .projected 187 109,
  .projected 187 110,
  .projected 187 111,
  .projected 187 112,
  .projected 187 113,
  .projected 187 114,
  .projected 187 115,
  .projected 187 116,
  .projected 187 117,
  .projected 187 118,
  .projected 187 119,
  .projected 187 120,
  .projected 187 121,
  .projected 187 122,
  .projected 187 123,
  .projected 187 124,
  .projected 187 125,
  .projected 187 126,
  .projected 187 127,
  .projected 188 0,
  .projected 188 1,
  .projected 188 2,
  .projected 188 3,
  .projected 188 4,
  .projected 188 5,
  .projected 188 6,
  .projected 188 7,
  .projected 188 8,
  .projected 188 9,
  .projected 188 10,
  .projected 188 11,
  .projected 188 12,
  .projected 188 13,
  .projected 188 14,
  .projected 188 15,
  .projected 188 16,
  .projected 188 17,
  .projected 188 18,
  .projected 188 19,
  .projected 188 20,
  .projected 188 21,
  .projected 188 22,
  .projected 188 23,
  .projected 188 24,
  .projected 188 25,
  .projected 188 26,
  .projected 188 27,
  .projected 188 28,
  .projected 188 29,
  .projected 188 30,
  .projected 188 31,
  .projected 188 32,
  .projected 188 33,
  .projected 188 34,
  .projected 188 35,
  .projected 188 36,
  .projected 188 37,
  .projected 188 38,
  .projected 188 39,
  .projected 188 40,
  .projected 188 41,
  .projected 188 42,
  .projected 188 43,
  .projected 188 44]

def otherModel_3577_3642 : Sat.Fmla := otherRefs_3577_3642.map otherInterpret

theorem otherMap_3577_3642 : otherRefs_3577_3642.map otherInterpret = otherModel_3577_3642 := rfl

theorem otherEq_3577_3642 : otherModel_3577_3642 = ThirteenPhaseSAT.other_refutation.node_3577_3642 := by
  rfl

def otherRefs_3512_3642 : List (ClauseReference 130) := otherRefs_3512_3577 ++ otherRefs_3577_3642

def otherModel_3512_3642 : Sat.Fmla := otherModel_3512_3577 ++ otherModel_3577_3642

theorem otherMap_3512_3642 : otherRefs_3512_3642.map otherInterpret = otherModel_3512_3642 := by
  change (otherRefs_3512_3577 ++ otherRefs_3577_3642).map otherInterpret = otherModel_3512_3577 ++ otherModel_3577_3642
  rw [List.map_append, otherMap_3512_3577, otherMap_3577_3642]

theorem otherEq_3512_3642 : otherModel_3512_3642 = ThirteenPhaseSAT.other_refutation.node_3512_3642 := by
  change otherModel_3512_3577 ++ otherModel_3577_3642 =
    ThirteenPhaseSAT.other_refutation.node_3512_3577 ++
      ThirteenPhaseSAT.other_refutation.node_3577_3642
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3512_3577 otherEq_3577_3642

def otherRefs_3382_3642 : List (ClauseReference 130) := otherRefs_3382_3512 ++ otherRefs_3512_3642

def otherModel_3382_3642 : Sat.Fmla := otherModel_3382_3512 ++ otherModel_3512_3642

theorem otherMap_3382_3642 : otherRefs_3382_3642.map otherInterpret = otherModel_3382_3642 := by
  change (otherRefs_3382_3512 ++ otherRefs_3512_3642).map otherInterpret = otherModel_3382_3512 ++ otherModel_3512_3642
  rw [List.map_append, otherMap_3382_3512, otherMap_3512_3642]

theorem otherEq_3382_3642 : otherModel_3382_3642 = ThirteenPhaseSAT.other_refutation.node_3382_3642 := by
  change otherModel_3382_3512 ++ otherModel_3512_3642 =
    ThirteenPhaseSAT.other_refutation.node_3382_3512 ++
      ThirteenPhaseSAT.other_refutation.node_3512_3642
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3382_3512 otherEq_3512_3642

def otherRefs_3122_3642 : List (ClauseReference 130) := otherRefs_3122_3382 ++ otherRefs_3382_3642

def otherModel_3122_3642 : Sat.Fmla := otherModel_3122_3382 ++ otherModel_3382_3642

theorem otherMap_3122_3642 : otherRefs_3122_3642.map otherInterpret = otherModel_3122_3642 := by
  change (otherRefs_3122_3382 ++ otherRefs_3382_3642).map otherInterpret = otherModel_3122_3382 ++ otherModel_3382_3642
  rw [List.map_append, otherMap_3122_3382, otherMap_3382_3642]

theorem otherEq_3122_3642 : otherModel_3122_3642 = ThirteenPhaseSAT.other_refutation.node_3122_3642 := by
  change otherModel_3122_3382 ++ otherModel_3382_3642 =
    ThirteenPhaseSAT.other_refutation.node_3122_3382 ++
      ThirteenPhaseSAT.other_refutation.node_3382_3642
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3122_3382 otherEq_3382_3642

def otherRefs_3642_3707 : List (ClauseReference 130) := [
  .projected 188 45,
  .projected 188 46,
  .projected 188 47,
  .projected 188 48,
  .projected 188 49,
  .projected 188 50,
  .projected 188 51,
  .projected 188 52,
  .projected 188 53,
  .projected 188 54,
  .projected 188 55,
  .projected 188 56,
  .projected 188 57,
  .projected 188 58,
  .projected 188 59,
  .projected 188 60,
  .projected 188 61,
  .projected 188 62,
  .projected 188 63,
  .projected 188 64,
  .projected 188 65,
  .projected 188 66,
  .projected 188 67,
  .projected 188 68,
  .projected 188 69,
  .projected 188 70,
  .projected 188 71,
  .projected 188 72,
  .projected 188 73,
  .projected 188 74,
  .projected 188 75,
  .projected 188 76,
  .projected 188 77,
  .projected 188 78,
  .projected 188 79,
  .projected 188 80,
  .projected 188 81,
  .projected 188 82,
  .projected 188 83,
  .projected 188 84,
  .projected 188 85,
  .projected 188 86,
  .projected 188 87,
  .projected 188 88,
  .projected 188 89,
  .projected 188 90,
  .projected 188 91,
  .projected 188 92,
  .projected 188 93,
  .projected 188 94,
  .projected 188 95,
  .projected 188 96,
  .projected 188 97,
  .projected 188 98,
  .projected 188 99,
  .projected 188 100,
  .projected 188 101,
  .projected 188 102,
  .projected 188 103,
  .projected 188 104,
  .projected 188 105,
  .projected 188 106,
  .projected 188 107,
  .projected 188 108,
  .projected 188 109]

def otherModel_3642_3707 : Sat.Fmla := otherRefs_3642_3707.map otherInterpret

theorem otherMap_3642_3707 : otherRefs_3642_3707.map otherInterpret = otherModel_3642_3707 := rfl

theorem otherEq_3642_3707 : otherModel_3642_3707 = ThirteenPhaseSAT.other_refutation.node_3642_3707 := by
  rfl

def otherRefs_3707_3772 : List (ClauseReference 130) := [
  .projected 188 110,
  .projected 188 111,
  .projected 188 112,
  .projected 188 113,
  .projected 188 114,
  .projected 188 115,
  .projected 188 116,
  .projected 188 117,
  .projected 188 118,
  .projected 188 119,
  .projected 188 120,
  .projected 188 121,
  .projected 188 122,
  .projected 188 123,
  .projected 188 124,
  .projected 188 125,
  .projected 188 126,
  .projected 188 127,
  .projected 189 0,
  .projected 189 1,
  .projected 189 2,
  .projected 189 3,
  .projected 189 4,
  .projected 189 5,
  .projected 189 6,
  .projected 189 7,
  .projected 189 8,
  .projected 189 9,
  .projected 189 10,
  .projected 189 11,
  .projected 189 12,
  .projected 189 13,
  .projected 189 14,
  .projected 189 15,
  .projected 189 16,
  .projected 189 17,
  .projected 189 18,
  .projected 189 19,
  .projected 189 20,
  .projected 189 21,
  .projected 189 22,
  .projected 189 23,
  .projected 189 24,
  .projected 189 25,
  .projected 189 26,
  .projected 189 27,
  .projected 189 28,
  .projected 189 29,
  .projected 189 30,
  .projected 189 31,
  .projected 189 32,
  .projected 189 33,
  .projected 189 34,
  .projected 189 35,
  .projected 189 36,
  .projected 189 37,
  .projected 189 38,
  .projected 189 39,
  .projected 189 40,
  .projected 189 41,
  .projected 189 42,
  .projected 189 43,
  .projected 189 44,
  .projected 189 45,
  .projected 189 46]

def otherModel_3707_3772 : Sat.Fmla := otherRefs_3707_3772.map otherInterpret

theorem otherMap_3707_3772 : otherRefs_3707_3772.map otherInterpret = otherModel_3707_3772 := rfl

theorem otherEq_3707_3772 : otherModel_3707_3772 = ThirteenPhaseSAT.other_refutation.node_3707_3772 := by
  rfl

def otherRefs_3642_3772 : List (ClauseReference 130) := otherRefs_3642_3707 ++ otherRefs_3707_3772

def otherModel_3642_3772 : Sat.Fmla := otherModel_3642_3707 ++ otherModel_3707_3772

theorem otherMap_3642_3772 : otherRefs_3642_3772.map otherInterpret = otherModel_3642_3772 := by
  change (otherRefs_3642_3707 ++ otherRefs_3707_3772).map otherInterpret = otherModel_3642_3707 ++ otherModel_3707_3772
  rw [List.map_append, otherMap_3642_3707, otherMap_3707_3772]

theorem otherEq_3642_3772 : otherModel_3642_3772 = ThirteenPhaseSAT.other_refutation.node_3642_3772 := by
  change otherModel_3642_3707 ++ otherModel_3707_3772 =
    ThirteenPhaseSAT.other_refutation.node_3642_3707 ++
      ThirteenPhaseSAT.other_refutation.node_3707_3772
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3642_3707 otherEq_3707_3772

def otherRefs_3772_3837 : List (ClauseReference 130) := [
  .projected 189 47,
  .projected 189 48,
  .projected 189 49,
  .projected 189 50,
  .projected 189 51,
  .projected 189 52,
  .projected 189 53,
  .projected 189 54,
  .projected 189 55,
  .projected 189 56,
  .projected 189 57,
  .projected 189 58,
  .projected 189 59,
  .projected 189 60,
  .projected 189 61,
  .projected 189 62,
  .projected 189 63,
  .projected 189 64,
  .projected 189 65,
  .projected 189 66,
  .projected 189 67,
  .projected 189 68,
  .projected 189 69,
  .projected 189 70,
  .projected 189 71,
  .projected 189 72,
  .projected 189 73,
  .projected 189 74,
  .projected 189 75,
  .projected 189 76,
  .projected 189 77,
  .projected 189 78,
  .projected 189 79,
  .projected 189 80,
  .projected 189 81,
  .projected 189 82,
  .projected 189 83,
  .projected 189 84,
  .projected 189 85,
  .projected 189 86,
  .projected 189 87,
  .projected 189 88,
  .projected 189 89,
  .projected 189 90,
  .projected 189 91,
  .projected 189 92,
  .projected 189 93,
  .projected 189 94,
  .projected 189 95,
  .projected 189 96,
  .projected 189 97,
  .projected 189 98,
  .projected 189 99,
  .projected 189 100,
  .projected 189 101,
  .projected 189 102,
  .projected 189 103,
  .projected 189 104,
  .projected 189 105,
  .projected 189 106,
  .projected 189 107,
  .projected 189 108,
  .projected 189 109,
  .projected 189 110,
  .projected 189 111]

def otherModel_3772_3837 : Sat.Fmla := otherRefs_3772_3837.map otherInterpret

theorem otherMap_3772_3837 : otherRefs_3772_3837.map otherInterpret = otherModel_3772_3837 := rfl

theorem otherEq_3772_3837 : otherModel_3772_3837 = ThirteenPhaseSAT.other_refutation.node_3772_3837 := by
  rfl

def otherRefs_3837_3902 : List (ClauseReference 130) := [
  .projected 189 112,
  .projected 189 113,
  .projected 189 114,
  .projected 189 115,
  .projected 189 116,
  .projected 189 117,
  .projected 189 118,
  .projected 189 119,
  .projected 189 120,
  .projected 189 121,
  .projected 189 122,
  .projected 189 123,
  .projected 189 124,
  .projected 189 125,
  .projected 189 126,
  .projected 189 127,
  .projected 190 0,
  .projected 190 1,
  .projected 190 2,
  .projected 190 3,
  .projected 190 4,
  .projected 190 5,
  .projected 190 6,
  .projected 190 7,
  .projected 190 8,
  .projected 190 9,
  .projected 190 10,
  .projected 190 11,
  .projected 190 12,
  .projected 190 13,
  .projected 190 14,
  .projected 190 15,
  .projected 190 16,
  .projected 190 17,
  .projected 190 18,
  .projected 190 19,
  .projected 190 20,
  .projected 190 21,
  .projected 190 22,
  .projected 190 23,
  .projected 190 24,
  .projected 190 25,
  .projected 190 26,
  .projected 190 27,
  .projected 190 28,
  .projected 190 29,
  .projected 190 30,
  .projected 190 31,
  .projected 190 32,
  .projected 190 33,
  .projected 190 34,
  .projected 190 35,
  .projected 190 36,
  .projected 190 37,
  .projected 190 38,
  .projected 190 39,
  .projected 190 40,
  .projected 190 41,
  .projected 190 42,
  .projected 190 43,
  .projected 190 44,
  .projected 190 45,
  .projected 190 46,
  .projected 190 47,
  .projected 190 48]

def otherModel_3837_3902 : Sat.Fmla := otherRefs_3837_3902.map otherInterpret

theorem otherMap_3837_3902 : otherRefs_3837_3902.map otherInterpret = otherModel_3837_3902 := rfl

theorem otherEq_3837_3902 : otherModel_3837_3902 = ThirteenPhaseSAT.other_refutation.node_3837_3902 := by
  rfl

def otherRefs_3772_3902 : List (ClauseReference 130) := otherRefs_3772_3837 ++ otherRefs_3837_3902

def otherModel_3772_3902 : Sat.Fmla := otherModel_3772_3837 ++ otherModel_3837_3902

theorem otherMap_3772_3902 : otherRefs_3772_3902.map otherInterpret = otherModel_3772_3902 := by
  change (otherRefs_3772_3837 ++ otherRefs_3837_3902).map otherInterpret = otherModel_3772_3837 ++ otherModel_3837_3902
  rw [List.map_append, otherMap_3772_3837, otherMap_3837_3902]

theorem otherEq_3772_3902 : otherModel_3772_3902 = ThirteenPhaseSAT.other_refutation.node_3772_3902 := by
  change otherModel_3772_3837 ++ otherModel_3837_3902 =
    ThirteenPhaseSAT.other_refutation.node_3772_3837 ++
      ThirteenPhaseSAT.other_refutation.node_3837_3902
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3772_3837 otherEq_3837_3902

def otherRefs_3642_3902 : List (ClauseReference 130) := otherRefs_3642_3772 ++ otherRefs_3772_3902

def otherModel_3642_3902 : Sat.Fmla := otherModel_3642_3772 ++ otherModel_3772_3902

theorem otherMap_3642_3902 : otherRefs_3642_3902.map otherInterpret = otherModel_3642_3902 := by
  change (otherRefs_3642_3772 ++ otherRefs_3772_3902).map otherInterpret = otherModel_3642_3772 ++ otherModel_3772_3902
  rw [List.map_append, otherMap_3642_3772, otherMap_3772_3902]

theorem otherEq_3642_3902 : otherModel_3642_3902 = ThirteenPhaseSAT.other_refutation.node_3642_3902 := by
  change otherModel_3642_3772 ++ otherModel_3772_3902 =
    ThirteenPhaseSAT.other_refutation.node_3642_3772 ++
      ThirteenPhaseSAT.other_refutation.node_3772_3902
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3642_3772 otherEq_3772_3902

def otherRefs_3902_3967 : List (ClauseReference 130) := [
  .projected 190 49,
  .projected 190 50,
  .projected 190 51,
  .projected 190 52,
  .projected 190 53,
  .projected 190 54,
  .projected 190 55,
  .projected 190 56,
  .projected 190 57,
  .projected 190 58,
  .projected 190 59,
  .projected 190 60,
  .projected 190 61,
  .projected 190 62,
  .projected 190 63,
  .projected 190 64,
  .projected 190 65,
  .projected 190 66,
  .projected 190 67,
  .projected 190 68,
  .projected 190 69,
  .projected 190 70,
  .projected 190 71,
  .projected 190 72,
  .projected 190 73,
  .projected 190 74,
  .projected 190 75,
  .projected 190 76,
  .projected 190 77,
  .projected 190 78,
  .projected 190 79,
  .projected 190 80,
  .projected 190 81,
  .projected 190 82,
  .projected 190 83,
  .projected 190 84,
  .projected 190 85,
  .projected 190 86,
  .projected 190 87,
  .projected 190 88,
  .projected 190 89,
  .projected 190 90,
  .projected 190 91,
  .projected 190 92,
  .projected 190 93,
  .projected 190 94,
  .projected 190 95,
  .projected 190 96,
  .projected 190 97,
  .projected 190 98,
  .projected 190 99,
  .projected 190 100,
  .projected 190 101,
  .projected 190 102,
  .projected 190 103,
  .projected 190 104,
  .projected 190 105,
  .projected 190 106,
  .projected 190 107,
  .projected 190 108,
  .projected 190 109,
  .projected 190 110,
  .projected 190 111,
  .projected 190 112,
  .projected 190 113]

def otherModel_3902_3967 : Sat.Fmla := otherRefs_3902_3967.map otherInterpret

theorem otherMap_3902_3967 : otherRefs_3902_3967.map otherInterpret = otherModel_3902_3967 := rfl

theorem otherEq_3902_3967 : otherModel_3902_3967 = ThirteenPhaseSAT.other_refutation.node_3902_3967 := by
  rfl

def otherRefs_3967_4032 : List (ClauseReference 130) := [
  .projected 190 114,
  .projected 190 115,
  .projected 190 116,
  .projected 190 117,
  .projected 190 118,
  .projected 190 119,
  .projected 190 120,
  .projected 190 121,
  .projected 190 122,
  .projected 190 123,
  .projected 190 124,
  .projected 190 125,
  .projected 190 126,
  .projected 190 127,
  .projected 191 0,
  .projected 191 1,
  .projected 191 2,
  .projected 191 3,
  .projected 191 4,
  .projected 191 5,
  .projected 191 6,
  .projected 191 7,
  .projected 191 8,
  .projected 191 9,
  .projected 191 10,
  .projected 191 11,
  .projected 191 12,
  .projected 191 13,
  .projected 191 14,
  .projected 191 15,
  .projected 191 16,
  .projected 191 17,
  .projected 191 18,
  .projected 191 19,
  .projected 191 20,
  .projected 191 21,
  .projected 191 22,
  .projected 191 23,
  .projected 191 24,
  .projected 191 25,
  .projected 191 26,
  .projected 191 27,
  .projected 191 28,
  .projected 191 29,
  .projected 191 30,
  .projected 191 31,
  .projected 191 32,
  .projected 191 33,
  .projected 191 34,
  .projected 191 35,
  .projected 191 36,
  .projected 191 37,
  .projected 191 38,
  .projected 191 39,
  .projected 191 40,
  .projected 191 41,
  .projected 191 42,
  .projected 191 43,
  .projected 191 44,
  .projected 191 45,
  .projected 191 46,
  .projected 191 47,
  .projected 191 48,
  .projected 191 49,
  .projected 191 50]

def otherModel_3967_4032 : Sat.Fmla := otherRefs_3967_4032.map otherInterpret

theorem otherMap_3967_4032 : otherRefs_3967_4032.map otherInterpret = otherModel_3967_4032 := rfl

theorem otherEq_3967_4032 : otherModel_3967_4032 = ThirteenPhaseSAT.other_refutation.node_3967_4032 := by
  rfl

def otherRefs_3902_4032 : List (ClauseReference 130) := otherRefs_3902_3967 ++ otherRefs_3967_4032

def otherModel_3902_4032 : Sat.Fmla := otherModel_3902_3967 ++ otherModel_3967_4032

theorem otherMap_3902_4032 : otherRefs_3902_4032.map otherInterpret = otherModel_3902_4032 := by
  change (otherRefs_3902_3967 ++ otherRefs_3967_4032).map otherInterpret = otherModel_3902_3967 ++ otherModel_3967_4032
  rw [List.map_append, otherMap_3902_3967, otherMap_3967_4032]

theorem otherEq_3902_4032 : otherModel_3902_4032 = ThirteenPhaseSAT.other_refutation.node_3902_4032 := by
  change otherModel_3902_3967 ++ otherModel_3967_4032 =
    ThirteenPhaseSAT.other_refutation.node_3902_3967 ++
      ThirteenPhaseSAT.other_refutation.node_3967_4032
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3902_3967 otherEq_3967_4032

def otherRefs_4032_4097 : List (ClauseReference 130) := [
  .projected 191 51,
  .projected 191 52,
  .projected 191 53,
  .projected 191 54,
  .projected 191 55,
  .projected 191 56,
  .projected 191 57,
  .projected 191 58,
  .projected 191 59,
  .projected 191 60,
  .projected 191 61,
  .projected 191 62,
  .projected 191 63,
  .projected 191 64,
  .projected 191 65,
  .projected 191 66,
  .projected 191 67,
  .projected 191 68,
  .projected 191 69,
  .projected 191 70,
  .projected 191 71,
  .projected 191 72,
  .projected 191 73,
  .projected 191 74,
  .projected 191 75,
  .projected 191 76,
  .projected 191 77,
  .projected 191 78,
  .projected 191 79,
  .projected 191 80,
  .projected 191 81,
  .projected 191 82,
  .projected 191 83,
  .projected 191 84,
  .projected 191 85,
  .projected 191 86,
  .projected 191 87,
  .projected 191 88,
  .projected 191 89,
  .projected 191 90,
  .projected 191 91,
  .projected 191 92,
  .projected 191 93,
  .projected 191 94,
  .projected 191 95,
  .projected 191 96,
  .projected 191 97,
  .projected 191 98,
  .projected 191 99,
  .projected 191 100,
  .projected 191 101,
  .projected 191 102,
  .projected 191 103,
  .projected 191 104,
  .projected 191 105,
  .projected 191 106,
  .projected 191 107,
  .projected 191 108,
  .projected 191 109,
  .projected 191 110,
  .projected 191 111,
  .projected 191 112,
  .projected 191 113,
  .projected 191 114,
  .projected 191 115]

def otherModel_4032_4097 : Sat.Fmla := otherRefs_4032_4097.map otherInterpret

theorem otherMap_4032_4097 : otherRefs_4032_4097.map otherInterpret = otherModel_4032_4097 := rfl

theorem otherEq_4032_4097 : otherModel_4032_4097 = ThirteenPhaseSAT.other_refutation.node_4032_4097 := by
  rfl

def otherRefs_4097_4163 : List (ClauseReference 130) := [
  .projected 191 116,
  .projected 191 117,
  .projected 191 118,
  .projected 191 119,
  .projected 191 120,
  .projected 191 121,
  .projected 191 122,
  .projected 191 123,
  .projected 191 124,
  .projected 191 125,
  .projected 191 126,
  .projected 191 127,
  .projected 192 0,
  .projected 192 1,
  .projected 192 2,
  .projected 192 3,
  .projected 192 4,
  .projected 192 5,
  .projected 192 6,
  .projected 192 7,
  .projected 192 8,
  .projected 192 9,
  .projected 192 10,
  .projected 192 11,
  .projected 192 12,
  .projected 192 13,
  .projected 192 14,
  .projected 192 15,
  .projected 192 16,
  .projected 192 17,
  .projected 192 18,
  .projected 192 19,
  .projected 192 20,
  .projected 192 21,
  .projected 192 22,
  .projected 192 23,
  .projected 192 24,
  .projected 192 25,
  .projected 192 26,
  .projected 192 27,
  .projected 192 28,
  .projected 192 29,
  .projected 192 30,
  .projected 192 31,
  .projected 192 32,
  .projected 192 33,
  .projected 192 34,
  .projected 192 35,
  .projected 192 36,
  .projected 192 37,
  .projected 192 38,
  .projected 192 39,
  .projected 192 40,
  .projected 192 41,
  .projected 192 42,
  .projected 192 43,
  .projected 192 44,
  .projected 192 45,
  .projected 192 46,
  .projected 192 47,
  .projected 192 48,
  .projected 192 49,
  .projected 192 50,
  .projected 192 51,
  .projected 192 52,
  .projected 192 53]

def otherModel_4097_4163 : Sat.Fmla := otherRefs_4097_4163.map otherInterpret

theorem otherMap_4097_4163 : otherRefs_4097_4163.map otherInterpret = otherModel_4097_4163 := rfl

theorem otherEq_4097_4163 : otherModel_4097_4163 = ThirteenPhaseSAT.other_refutation.node_4097_4163 := by
  rfl

def otherRefs_4032_4163 : List (ClauseReference 130) := otherRefs_4032_4097 ++ otherRefs_4097_4163

def otherModel_4032_4163 : Sat.Fmla := otherModel_4032_4097 ++ otherModel_4097_4163

theorem otherMap_4032_4163 : otherRefs_4032_4163.map otherInterpret = otherModel_4032_4163 := by
  change (otherRefs_4032_4097 ++ otherRefs_4097_4163).map otherInterpret = otherModel_4032_4097 ++ otherModel_4097_4163
  rw [List.map_append, otherMap_4032_4097, otherMap_4097_4163]

theorem otherEq_4032_4163 : otherModel_4032_4163 = ThirteenPhaseSAT.other_refutation.node_4032_4163 := by
  change otherModel_4032_4097 ++ otherModel_4097_4163 =
    ThirteenPhaseSAT.other_refutation.node_4032_4097 ++
      ThirteenPhaseSAT.other_refutation.node_4097_4163
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4032_4097 otherEq_4097_4163

def otherRefs_3902_4163 : List (ClauseReference 130) := otherRefs_3902_4032 ++ otherRefs_4032_4163

def otherModel_3902_4163 : Sat.Fmla := otherModel_3902_4032 ++ otherModel_4032_4163

theorem otherMap_3902_4163 : otherRefs_3902_4163.map otherInterpret = otherModel_3902_4163 := by
  change (otherRefs_3902_4032 ++ otherRefs_4032_4163).map otherInterpret = otherModel_3902_4032 ++ otherModel_4032_4163
  rw [List.map_append, otherMap_3902_4032, otherMap_4032_4163]

theorem otherEq_3902_4163 : otherModel_3902_4163 = ThirteenPhaseSAT.other_refutation.node_3902_4163 := by
  change otherModel_3902_4032 ++ otherModel_4032_4163 =
    ThirteenPhaseSAT.other_refutation.node_3902_4032 ++
      ThirteenPhaseSAT.other_refutation.node_4032_4163
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3902_4032 otherEq_4032_4163

def otherRefs_3642_4163 : List (ClauseReference 130) := otherRefs_3642_3902 ++ otherRefs_3902_4163

def otherModel_3642_4163 : Sat.Fmla := otherModel_3642_3902 ++ otherModel_3902_4163

theorem otherMap_3642_4163 : otherRefs_3642_4163.map otherInterpret = otherModel_3642_4163 := by
  change (otherRefs_3642_3902 ++ otherRefs_3902_4163).map otherInterpret = otherModel_3642_3902 ++ otherModel_3902_4163
  rw [List.map_append, otherMap_3642_3902, otherMap_3902_4163]

theorem otherEq_3642_4163 : otherModel_3642_4163 = ThirteenPhaseSAT.other_refutation.node_3642_4163 := by
  change otherModel_3642_3902 ++ otherModel_3902_4163 =
    ThirteenPhaseSAT.other_refutation.node_3642_3902 ++
      ThirteenPhaseSAT.other_refutation.node_3902_4163
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3642_3902 otherEq_3902_4163

def otherRefs_3122_4163 : List (ClauseReference 130) := otherRefs_3122_3642 ++ otherRefs_3642_4163

def otherModel_3122_4163 : Sat.Fmla := otherModel_3122_3642 ++ otherModel_3642_4163

theorem otherMap_3122_4163 : otherRefs_3122_4163.map otherInterpret = otherModel_3122_4163 := by
  change (otherRefs_3122_3642 ++ otherRefs_3642_4163).map otherInterpret = otherModel_3122_3642 ++ otherModel_3642_4163
  rw [List.map_append, otherMap_3122_3642, otherMap_3642_4163]

theorem otherEq_3122_4163 : otherModel_3122_4163 = ThirteenPhaseSAT.other_refutation.node_3122_4163 := by
  change otherModel_3122_3642 ++ otherModel_3642_4163 =
    ThirteenPhaseSAT.other_refutation.node_3122_3642 ++
      ThirteenPhaseSAT.other_refutation.node_3642_4163
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_3122_3642 otherEq_3642_4163

def otherRefs_2081_4163 : List (ClauseReference 130) := otherRefs_2081_3122 ++ otherRefs_3122_4163

def otherModel_2081_4163 : Sat.Fmla := otherModel_2081_3122 ++ otherModel_3122_4163

theorem otherMap_2081_4163 : otherRefs_2081_4163.map otherInterpret = otherModel_2081_4163 := by
  change (otherRefs_2081_3122 ++ otherRefs_3122_4163).map otherInterpret = otherModel_2081_3122 ++ otherModel_3122_4163
  rw [List.map_append, otherMap_2081_3122, otherMap_3122_4163]

theorem otherEq_2081_4163 : otherModel_2081_4163 = ThirteenPhaseSAT.other_refutation.node_2081_4163 := by
  change otherModel_2081_3122 ++ otherModel_3122_4163 =
    ThirteenPhaseSAT.other_refutation.node_2081_3122 ++
      ThirteenPhaseSAT.other_refutation.node_3122_4163
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_2081_3122 otherEq_3122_4163

def otherRefs_0_4163 : List (ClauseReference 130) := otherRefs_0_2081 ++ otherRefs_2081_4163

def otherModel_0_4163 : Sat.Fmla := otherModel_0_2081 ++ otherModel_2081_4163

theorem otherMap_0_4163 : otherRefs_0_4163.map otherInterpret = otherModel_0_4163 := by
  change (otherRefs_0_2081 ++ otherRefs_2081_4163).map otherInterpret = otherModel_0_2081 ++ otherModel_2081_4163
  rw [List.map_append, otherMap_0_2081, otherMap_2081_4163]

theorem otherEq_0_4163 : otherModel_0_4163 = ThirteenPhaseSAT.other_refutation.node_0_4163 := by
  change otherModel_0_2081 ++ otherModel_2081_4163 =
    ThirteenPhaseSAT.other_refutation.node_0_2081 ++
      ThirteenPhaseSAT.other_refutation.node_2081_4163
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_0_2081 otherEq_2081_4163

def otherRefs_4163_4228 : List (ClauseReference 130) := [
  .projected 192 54,
  .projected 192 55,
  .projected 192 56,
  .projected 192 57,
  .projected 192 58,
  .projected 192 59,
  .projected 192 60,
  .projected 192 61,
  .projected 192 62,
  .projected 192 63,
  .projected 192 64,
  .projected 192 65,
  .projected 192 66,
  .projected 192 67,
  .projected 192 68,
  .projected 192 69,
  .projected 192 70,
  .projected 192 71,
  .projected 192 72,
  .projected 192 73,
  .projected 192 74,
  .projected 192 75,
  .projected 192 76,
  .projected 192 77,
  .projected 192 78,
  .projected 192 79,
  .projected 192 80,
  .projected 192 81,
  .projected 192 82,
  .projected 192 83,
  .projected 192 84,
  .projected 192 85,
  .projected 192 86,
  .projected 192 87,
  .projected 192 88,
  .projected 192 89,
  .projected 192 90,
  .projected 192 91,
  .projected 192 92,
  .projected 192 93,
  .projected 192 94,
  .projected 192 95,
  .projected 192 96,
  .projected 192 97,
  .projected 192 98,
  .projected 192 99,
  .projected 192 100,
  .projected 192 101,
  .projected 192 102,
  .projected 192 103,
  .projected 192 104,
  .projected 192 105,
  .projected 192 106,
  .projected 192 107,
  .projected 192 108,
  .projected 192 109,
  .projected 192 110,
  .projected 192 111,
  .projected 192 112,
  .projected 192 113,
  .projected 192 114,
  .projected 192 115,
  .projected 192 116,
  .projected 192 117,
  .projected 192 118]

def otherModel_4163_4228 : Sat.Fmla := otherRefs_4163_4228.map otherInterpret

theorem otherMap_4163_4228 : otherRefs_4163_4228.map otherInterpret = otherModel_4163_4228 := rfl

theorem otherEq_4163_4228 : otherModel_4163_4228 = ThirteenPhaseSAT.other_refutation.node_4163_4228 := by
  rfl

def otherRefs_4228_4293 : List (ClauseReference 130) := [
  .projected 192 119,
  .projected 192 120,
  .projected 192 121,
  .projected 192 122,
  .projected 192 123,
  .projected 192 124,
  .projected 192 125,
  .projected 192 126,
  .projected 192 127,
  .projected 193 0,
  .projected 193 1,
  .projected 193 2,
  .projected 193 3,
  .projected 193 4,
  .projected 193 5,
  .projected 193 6,
  .projected 193 7,
  .projected 193 8,
  .projected 193 9,
  .projected 193 10,
  .projected 193 11,
  .projected 193 12,
  .projected 193 13,
  .projected 193 14,
  .projected 193 15,
  .projected 193 16,
  .projected 193 17,
  .projected 193 18,
  .projected 193 19,
  .projected 193 20,
  .projected 193 21,
  .projected 193 22,
  .projected 193 23,
  .projected 193 24,
  .projected 193 25,
  .projected 193 26,
  .projected 193 27,
  .projected 193 28,
  .projected 193 29,
  .projected 193 30,
  .projected 193 31,
  .projected 193 32,
  .projected 193 33,
  .projected 193 34,
  .projected 193 35,
  .projected 193 36,
  .projected 193 37,
  .projected 193 38,
  .projected 193 39,
  .projected 193 40,
  .projected 193 41,
  .projected 193 42,
  .projected 193 43,
  .projected 193 44,
  .projected 193 45,
  .projected 193 46,
  .projected 193 47,
  .projected 193 48,
  .projected 193 49,
  .projected 193 50,
  .projected 193 51,
  .projected 193 52,
  .projected 193 53,
  .projected 193 54,
  .projected 193 55]

def otherModel_4228_4293 : Sat.Fmla := otherRefs_4228_4293.map otherInterpret

theorem otherMap_4228_4293 : otherRefs_4228_4293.map otherInterpret = otherModel_4228_4293 := rfl

theorem otherEq_4228_4293 : otherModel_4228_4293 = ThirteenPhaseSAT.other_refutation.node_4228_4293 := by
  rfl

def otherRefs_4163_4293 : List (ClauseReference 130) := otherRefs_4163_4228 ++ otherRefs_4228_4293

def otherModel_4163_4293 : Sat.Fmla := otherModel_4163_4228 ++ otherModel_4228_4293

theorem otherMap_4163_4293 : otherRefs_4163_4293.map otherInterpret = otherModel_4163_4293 := by
  change (otherRefs_4163_4228 ++ otherRefs_4228_4293).map otherInterpret = otherModel_4163_4228 ++ otherModel_4228_4293
  rw [List.map_append, otherMap_4163_4228, otherMap_4228_4293]

theorem otherEq_4163_4293 : otherModel_4163_4293 = ThirteenPhaseSAT.other_refutation.node_4163_4293 := by
  change otherModel_4163_4228 ++ otherModel_4228_4293 =
    ThirteenPhaseSAT.other_refutation.node_4163_4228 ++
      ThirteenPhaseSAT.other_refutation.node_4228_4293
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4163_4228 otherEq_4228_4293

def otherRefs_4293_4358 : List (ClauseReference 130) := [
  .projected 193 56,
  .projected 193 57,
  .projected 193 58,
  .projected 193 59,
  .projected 193 60,
  .projected 193 61,
  .projected 193 62,
  .projected 193 63,
  .projected 193 64,
  .projected 193 65,
  .projected 193 66,
  .projected 193 67,
  .projected 193 68,
  .projected 193 69,
  .projected 193 70,
  .projected 193 71,
  .projected 193 72,
  .projected 193 73,
  .projected 193 74,
  .projected 193 75,
  .projected 193 76,
  .projected 193 77,
  .projected 193 78,
  .projected 193 79,
  .projected 193 80,
  .projected 193 81,
  .projected 193 82,
  .projected 193 83,
  .projected 193 84,
  .projected 193 85,
  .projected 193 86,
  .projected 193 87,
  .projected 193 88,
  .projected 193 89,
  .projected 193 90,
  .projected 193 91,
  .projected 193 92,
  .projected 193 93,
  .projected 193 94,
  .projected 193 95,
  .projected 193 96,
  .projected 193 97,
  .projected 193 98,
  .projected 193 99,
  .projected 193 100,
  .projected 193 101,
  .projected 193 102,
  .projected 193 103,
  .projected 193 104,
  .projected 193 105,
  .projected 193 106,
  .projected 193 107,
  .projected 193 108,
  .projected 193 109,
  .projected 193 110,
  .projected 193 111,
  .projected 193 112,
  .projected 193 113,
  .projected 193 114,
  .projected 193 115,
  .projected 193 116,
  .projected 193 117,
  .projected 193 118,
  .projected 193 119,
  .projected 193 120]

def otherModel_4293_4358 : Sat.Fmla := otherRefs_4293_4358.map otherInterpret

theorem otherMap_4293_4358 : otherRefs_4293_4358.map otherInterpret = otherModel_4293_4358 := rfl

theorem otherEq_4293_4358 : otherModel_4293_4358 = ThirteenPhaseSAT.other_refutation.node_4293_4358 := by
  rfl

def otherRefs_4358_4423 : List (ClauseReference 130) := [
  .projected 193 121,
  .projected 193 122,
  .projected 193 123,
  .projected 193 124,
  .projected 193 125,
  .projected 193 126,
  .projected 193 127,
  .projected 194 0,
  .projected 194 1,
  .projected 194 2,
  .projected 194 3,
  .projected 194 4,
  .projected 194 5,
  .projected 194 6,
  .projected 194 7,
  .projected 194 8,
  .projected 194 9,
  .projected 194 10,
  .projected 194 11,
  .projected 194 12,
  .projected 194 13,
  .projected 194 14,
  .projected 194 15,
  .projected 194 16,
  .projected 194 17,
  .projected 194 18,
  .projected 194 19,
  .projected 194 20,
  .projected 194 21,
  .projected 194 22,
  .projected 194 23,
  .projected 194 24,
  .projected 194 25,
  .projected 194 26,
  .projected 194 27,
  .projected 194 28,
  .projected 194 29,
  .projected 194 30,
  .projected 194 31,
  .projected 194 32,
  .projected 194 33,
  .projected 194 34,
  .projected 194 35,
  .projected 194 36,
  .projected 194 37,
  .projected 194 38,
  .projected 194 39,
  .projected 194 40,
  .projected 194 41,
  .projected 194 42,
  .projected 194 43,
  .projected 194 44,
  .projected 194 45,
  .projected 194 46,
  .projected 194 47,
  .projected 194 48,
  .projected 194 49,
  .projected 194 50,
  .projected 194 51,
  .projected 194 52,
  .projected 194 53,
  .projected 194 54,
  .projected 194 55,
  .projected 194 56,
  .projected 194 57]

def otherModel_4358_4423 : Sat.Fmla := otherRefs_4358_4423.map otherInterpret

theorem otherMap_4358_4423 : otherRefs_4358_4423.map otherInterpret = otherModel_4358_4423 := rfl

theorem otherEq_4358_4423 : otherModel_4358_4423 = ThirteenPhaseSAT.other_refutation.node_4358_4423 := by
  rfl

def otherRefs_4293_4423 : List (ClauseReference 130) := otherRefs_4293_4358 ++ otherRefs_4358_4423

def otherModel_4293_4423 : Sat.Fmla := otherModel_4293_4358 ++ otherModel_4358_4423

theorem otherMap_4293_4423 : otherRefs_4293_4423.map otherInterpret = otherModel_4293_4423 := by
  change (otherRefs_4293_4358 ++ otherRefs_4358_4423).map otherInterpret = otherModel_4293_4358 ++ otherModel_4358_4423
  rw [List.map_append, otherMap_4293_4358, otherMap_4358_4423]

theorem otherEq_4293_4423 : otherModel_4293_4423 = ThirteenPhaseSAT.other_refutation.node_4293_4423 := by
  change otherModel_4293_4358 ++ otherModel_4358_4423 =
    ThirteenPhaseSAT.other_refutation.node_4293_4358 ++
      ThirteenPhaseSAT.other_refutation.node_4358_4423
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4293_4358 otherEq_4358_4423

def otherRefs_4163_4423 : List (ClauseReference 130) := otherRefs_4163_4293 ++ otherRefs_4293_4423

def otherModel_4163_4423 : Sat.Fmla := otherModel_4163_4293 ++ otherModel_4293_4423

theorem otherMap_4163_4423 : otherRefs_4163_4423.map otherInterpret = otherModel_4163_4423 := by
  change (otherRefs_4163_4293 ++ otherRefs_4293_4423).map otherInterpret = otherModel_4163_4293 ++ otherModel_4293_4423
  rw [List.map_append, otherMap_4163_4293, otherMap_4293_4423]

theorem otherEq_4163_4423 : otherModel_4163_4423 = ThirteenPhaseSAT.other_refutation.node_4163_4423 := by
  change otherModel_4163_4293 ++ otherModel_4293_4423 =
    ThirteenPhaseSAT.other_refutation.node_4163_4293 ++
      ThirteenPhaseSAT.other_refutation.node_4293_4423
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4163_4293 otherEq_4293_4423

def otherRefs_4423_4488 : List (ClauseReference 130) := [
  .projected 194 58,
  .projected 194 59,
  .projected 194 60,
  .projected 194 61,
  .projected 194 62,
  .projected 194 63,
  .projected 194 64,
  .projected 194 65,
  .projected 194 66,
  .projected 194 67,
  .projected 194 68,
  .projected 194 69,
  .projected 194 70,
  .projected 194 71,
  .projected 194 72,
  .projected 194 73,
  .projected 194 74,
  .projected 194 75,
  .projected 194 76,
  .projected 194 77,
  .projected 194 78,
  .projected 194 79,
  .projected 194 80,
  .projected 194 81,
  .projected 194 82,
  .projected 194 83,
  .projected 194 84,
  .projected 194 85,
  .projected 194 86,
  .projected 194 87,
  .projected 194 88,
  .projected 194 89,
  .projected 194 90,
  .projected 194 91,
  .projected 194 92,
  .projected 194 93,
  .projected 194 94,
  .projected 194 95,
  .projected 194 96,
  .projected 194 97,
  .projected 194 98,
  .projected 194 99,
  .projected 194 100,
  .projected 194 101,
  .projected 194 102,
  .projected 194 103,
  .projected 194 104,
  .projected 194 105,
  .projected 194 106,
  .projected 194 107,
  .projected 194 108,
  .projected 194 109,
  .projected 194 110,
  .projected 194 111,
  .projected 194 112,
  .projected 194 113,
  .projected 194 114,
  .projected 194 115,
  .projected 194 116,
  .projected 194 117,
  .projected 194 118,
  .projected 194 119,
  .projected 194 120,
  .projected 194 121,
  .projected 194 122]

def otherModel_4423_4488 : Sat.Fmla := otherRefs_4423_4488.map otherInterpret

theorem otherMap_4423_4488 : otherRefs_4423_4488.map otherInterpret = otherModel_4423_4488 := rfl

theorem otherEq_4423_4488 : otherModel_4423_4488 = ThirteenPhaseSAT.other_refutation.node_4423_4488 := by
  rfl

def otherRefs_4488_4553 : List (ClauseReference 130) := [
  .projected 194 123,
  .projected 194 124,
  .projected 194 125,
  .projected 194 126,
  .projected 194 127,
  .projected 195 0,
  .projected 195 1,
  .projected 195 2,
  .projected 195 3,
  .projected 195 4,
  .projected 195 5,
  .projected 195 6,
  .projected 195 7,
  .projected 195 8,
  .projected 195 9,
  .projected 195 10,
  .projected 195 11,
  .projected 195 12,
  .projected 195 13,
  .projected 195 14,
  .projected 195 15,
  .projected 195 16,
  .projected 195 17,
  .projected 195 18,
  .projected 195 19,
  .projected 195 20,
  .projected 195 21,
  .projected 195 22,
  .projected 195 23,
  .projected 195 24,
  .projected 195 25,
  .projected 195 26,
  .projected 195 27,
  .projected 195 28,
  .projected 195 29,
  .projected 195 30,
  .projected 195 31,
  .projected 195 32,
  .projected 195 33,
  .projected 195 34,
  .projected 195 35,
  .projected 195 36,
  .projected 195 37,
  .projected 195 38,
  .projected 195 39,
  .projected 195 40,
  .projected 195 41,
  .projected 195 42,
  .projected 195 43,
  .projected 195 44,
  .projected 195 45,
  .projected 195 46,
  .projected 195 47,
  .projected 195 48,
  .projected 195 49,
  .projected 195 50,
  .projected 195 51,
  .projected 195 52,
  .projected 195 53,
  .projected 195 54,
  .projected 195 55,
  .projected 195 56,
  .projected 195 57,
  .projected 195 58,
  .projected 195 59]

def otherModel_4488_4553 : Sat.Fmla := otherRefs_4488_4553.map otherInterpret

theorem otherMap_4488_4553 : otherRefs_4488_4553.map otherInterpret = otherModel_4488_4553 := rfl

theorem otherEq_4488_4553 : otherModel_4488_4553 = ThirteenPhaseSAT.other_refutation.node_4488_4553 := by
  rfl

def otherRefs_4423_4553 : List (ClauseReference 130) := otherRefs_4423_4488 ++ otherRefs_4488_4553

def otherModel_4423_4553 : Sat.Fmla := otherModel_4423_4488 ++ otherModel_4488_4553

theorem otherMap_4423_4553 : otherRefs_4423_4553.map otherInterpret = otherModel_4423_4553 := by
  change (otherRefs_4423_4488 ++ otherRefs_4488_4553).map otherInterpret = otherModel_4423_4488 ++ otherModel_4488_4553
  rw [List.map_append, otherMap_4423_4488, otherMap_4488_4553]

theorem otherEq_4423_4553 : otherModel_4423_4553 = ThirteenPhaseSAT.other_refutation.node_4423_4553 := by
  change otherModel_4423_4488 ++ otherModel_4488_4553 =
    ThirteenPhaseSAT.other_refutation.node_4423_4488 ++
      ThirteenPhaseSAT.other_refutation.node_4488_4553
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4423_4488 otherEq_4488_4553

def otherRefs_4553_4618 : List (ClauseReference 130) := [
  .projected 195 60,
  .projected 195 61,
  .projected 195 62,
  .projected 195 63,
  .projected 195 64,
  .projected 195 65,
  .projected 195 66,
  .projected 195 67,
  .projected 195 68,
  .projected 195 69,
  .projected 195 70,
  .projected 195 71,
  .projected 195 72,
  .projected 195 73,
  .projected 195 74,
  .projected 195 75,
  .projected 195 76,
  .projected 195 77,
  .projected 195 78,
  .projected 195 79,
  .projected 195 80,
  .projected 195 81,
  .projected 195 82,
  .projected 195 83,
  .projected 195 84,
  .projected 195 85,
  .projected 195 86,
  .projected 195 87,
  .projected 195 88,
  .projected 195 89,
  .projected 195 90,
  .projected 195 91,
  .projected 195 92,
  .projected 195 93,
  .projected 195 94,
  .projected 195 95,
  .projected 195 96,
  .projected 195 97,
  .projected 195 98,
  .projected 195 99,
  .projected 195 100,
  .projected 195 101,
  .projected 195 102,
  .projected 195 103,
  .projected 195 104,
  .projected 195 105,
  .projected 195 106,
  .projected 195 107,
  .projected 195 108,
  .projected 195 109,
  .projected 195 110,
  .projected 195 111,
  .projected 195 112,
  .projected 195 113,
  .projected 195 114,
  .projected 195 115,
  .projected 195 116,
  .projected 195 117,
  .projected 195 118,
  .projected 195 119,
  .projected 195 120,
  .projected 195 121,
  .projected 195 122,
  .projected 195 123,
  .projected 195 124]

def otherModel_4553_4618 : Sat.Fmla := otherRefs_4553_4618.map otherInterpret

theorem otherMap_4553_4618 : otherRefs_4553_4618.map otherInterpret = otherModel_4553_4618 := rfl

theorem otherEq_4553_4618 : otherModel_4553_4618 = ThirteenPhaseSAT.other_refutation.node_4553_4618 := by
  rfl

def otherRefs_4618_4683 : List (ClauseReference 130) := [
  .projected 195 125,
  .projected 195 126,
  .projected 195 127,
  .projected 196 0,
  .projected 196 1,
  .projected 196 2,
  .projected 196 3,
  .projected 196 4,
  .projected 196 5,
  .projected 196 6,
  .projected 196 7,
  .projected 196 8,
  .projected 196 9,
  .projected 196 10,
  .projected 196 11,
  .projected 196 12,
  .projected 196 13,
  .projected 196 14,
  .projected 196 15,
  .projected 196 16,
  .projected 196 17,
  .projected 196 18,
  .projected 196 19,
  .projected 196 20,
  .projected 196 21,
  .projected 196 22,
  .projected 196 23,
  .projected 196 24,
  .projected 196 25,
  .projected 196 26,
  .projected 196 27,
  .projected 196 28,
  .projected 196 29,
  .projected 196 30,
  .projected 196 31,
  .projected 196 32,
  .projected 196 33,
  .projected 196 34,
  .projected 196 35,
  .projected 196 36,
  .projected 196 37,
  .projected 196 38,
  .projected 196 39,
  .projected 196 40,
  .projected 196 41,
  .projected 196 42,
  .projected 196 43,
  .projected 196 44,
  .projected 196 45,
  .projected 196 46,
  .projected 196 47,
  .projected 196 48,
  .projected 196 49,
  .projected 196 50,
  .projected 196 51,
  .projected 196 52,
  .projected 196 53,
  .projected 196 54,
  .projected 196 55,
  .projected 196 56,
  .projected 196 57,
  .projected 196 58,
  .projected 196 59,
  .projected 196 60,
  .projected 196 61]

def otherModel_4618_4683 : Sat.Fmla := otherRefs_4618_4683.map otherInterpret

theorem otherMap_4618_4683 : otherRefs_4618_4683.map otherInterpret = otherModel_4618_4683 := rfl

theorem otherEq_4618_4683 : otherModel_4618_4683 = ThirteenPhaseSAT.other_refutation.node_4618_4683 := by
  rfl

def otherRefs_4553_4683 : List (ClauseReference 130) := otherRefs_4553_4618 ++ otherRefs_4618_4683

def otherModel_4553_4683 : Sat.Fmla := otherModel_4553_4618 ++ otherModel_4618_4683

theorem otherMap_4553_4683 : otherRefs_4553_4683.map otherInterpret = otherModel_4553_4683 := by
  change (otherRefs_4553_4618 ++ otherRefs_4618_4683).map otherInterpret = otherModel_4553_4618 ++ otherModel_4618_4683
  rw [List.map_append, otherMap_4553_4618, otherMap_4618_4683]

theorem otherEq_4553_4683 : otherModel_4553_4683 = ThirteenPhaseSAT.other_refutation.node_4553_4683 := by
  change otherModel_4553_4618 ++ otherModel_4618_4683 =
    ThirteenPhaseSAT.other_refutation.node_4553_4618 ++
      ThirteenPhaseSAT.other_refutation.node_4618_4683
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4553_4618 otherEq_4618_4683

def otherRefs_4423_4683 : List (ClauseReference 130) := otherRefs_4423_4553 ++ otherRefs_4553_4683

def otherModel_4423_4683 : Sat.Fmla := otherModel_4423_4553 ++ otherModel_4553_4683

theorem otherMap_4423_4683 : otherRefs_4423_4683.map otherInterpret = otherModel_4423_4683 := by
  change (otherRefs_4423_4553 ++ otherRefs_4553_4683).map otherInterpret = otherModel_4423_4553 ++ otherModel_4553_4683
  rw [List.map_append, otherMap_4423_4553, otherMap_4553_4683]

theorem otherEq_4423_4683 : otherModel_4423_4683 = ThirteenPhaseSAT.other_refutation.node_4423_4683 := by
  change otherModel_4423_4553 ++ otherModel_4553_4683 =
    ThirteenPhaseSAT.other_refutation.node_4423_4553 ++
      ThirteenPhaseSAT.other_refutation.node_4553_4683
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4423_4553 otherEq_4553_4683

def otherRefs_4163_4683 : List (ClauseReference 130) := otherRefs_4163_4423 ++ otherRefs_4423_4683

def otherModel_4163_4683 : Sat.Fmla := otherModel_4163_4423 ++ otherModel_4423_4683

theorem otherMap_4163_4683 : otherRefs_4163_4683.map otherInterpret = otherModel_4163_4683 := by
  change (otherRefs_4163_4423 ++ otherRefs_4423_4683).map otherInterpret = otherModel_4163_4423 ++ otherModel_4423_4683
  rw [List.map_append, otherMap_4163_4423, otherMap_4423_4683]

theorem otherEq_4163_4683 : otherModel_4163_4683 = ThirteenPhaseSAT.other_refutation.node_4163_4683 := by
  change otherModel_4163_4423 ++ otherModel_4423_4683 =
    ThirteenPhaseSAT.other_refutation.node_4163_4423 ++
      ThirteenPhaseSAT.other_refutation.node_4423_4683
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4163_4423 otherEq_4423_4683

def otherRefs_4683_4748 : List (ClauseReference 130) := [
  .projected 196 62,
  .projected 196 63,
  .projected 196 64,
  .projected 196 65,
  .projected 196 66,
  .projected 196 67,
  .projected 196 68,
  .projected 196 69,
  .projected 196 70,
  .projected 196 71,
  .projected 196 72,
  .projected 196 73,
  .projected 196 74,
  .projected 196 75,
  .projected 196 76,
  .projected 196 77,
  .projected 196 78,
  .projected 196 79,
  .projected 196 80,
  .projected 196 81,
  .projected 196 82,
  .projected 196 83,
  .projected 196 84,
  .projected 196 85,
  .projected 196 86,
  .projected 196 87,
  .projected 196 88,
  .projected 196 89,
  .projected 196 90,
  .projected 196 91,
  .projected 196 92,
  .projected 196 93,
  .projected 196 94,
  .projected 196 95,
  .projected 196 96,
  .projected 196 97,
  .projected 196 98,
  .projected 196 99,
  .projected 196 100,
  .projected 196 101,
  .projected 196 102,
  .projected 196 103,
  .projected 196 104,
  .projected 196 105,
  .projected 196 106,
  .projected 196 107,
  .projected 196 108,
  .projected 196 109,
  .projected 196 110,
  .projected 196 111,
  .projected 196 112,
  .projected 196 113,
  .projected 196 114,
  .projected 196 115,
  .projected 196 116,
  .projected 196 117,
  .projected 196 118,
  .projected 196 119,
  .projected 196 120,
  .projected 196 121,
  .projected 196 122,
  .projected 196 123,
  .projected 196 124,
  .projected 196 125,
  .projected 196 126]

def otherModel_4683_4748 : Sat.Fmla := otherRefs_4683_4748.map otherInterpret

theorem otherMap_4683_4748 : otherRefs_4683_4748.map otherInterpret = otherModel_4683_4748 := rfl

theorem otherEq_4683_4748 : otherModel_4683_4748 = ThirteenPhaseSAT.other_refutation.node_4683_4748 := by
  rfl

def otherRefs_4748_4813 : List (ClauseReference 130) := [
  .projected 196 127,
  .projected 197 0,
  .projected 197 1,
  .projected 197 2,
  .projected 197 3,
  .projected 197 4,
  .projected 197 5,
  .projected 197 6,
  .projected 197 7,
  .projected 197 8,
  .projected 197 9,
  .projected 197 10,
  .projected 197 11,
  .projected 197 12,
  .projected 197 13,
  .projected 197 14,
  .projected 197 15,
  .projected 197 16,
  .projected 197 17,
  .projected 197 18,
  .projected 197 19,
  .projected 197 20,
  .projected 197 21,
  .projected 197 22,
  .projected 197 23,
  .projected 197 24,
  .projected 197 25,
  .projected 197 26,
  .projected 197 27,
  .projected 197 28,
  .projected 197 29,
  .projected 197 30,
  .projected 197 31,
  .projected 197 32,
  .projected 197 33,
  .projected 197 34,
  .projected 197 35,
  .projected 197 36,
  .projected 197 37,
  .projected 197 38,
  .projected 197 39,
  .projected 197 40,
  .projected 197 41,
  .projected 197 42,
  .projected 197 43,
  .projected 197 44,
  .projected 197 45,
  .projected 197 46,
  .projected 197 47,
  .projected 197 48,
  .projected 197 49,
  .projected 197 50,
  .projected 197 51,
  .projected 197 52,
  .projected 197 53,
  .projected 197 54,
  .projected 197 55,
  .projected 197 56,
  .projected 197 57,
  .projected 197 58,
  .projected 197 59,
  .projected 197 60,
  .projected 197 61,
  .projected 197 62,
  .projected 197 63]

def otherModel_4748_4813 : Sat.Fmla := otherRefs_4748_4813.map otherInterpret

theorem otherMap_4748_4813 : otherRefs_4748_4813.map otherInterpret = otherModel_4748_4813 := rfl

theorem otherEq_4748_4813 : otherModel_4748_4813 = ThirteenPhaseSAT.other_refutation.node_4748_4813 := by
  rfl

def otherRefs_4683_4813 : List (ClauseReference 130) := otherRefs_4683_4748 ++ otherRefs_4748_4813

def otherModel_4683_4813 : Sat.Fmla := otherModel_4683_4748 ++ otherModel_4748_4813

theorem otherMap_4683_4813 : otherRefs_4683_4813.map otherInterpret = otherModel_4683_4813 := by
  change (otherRefs_4683_4748 ++ otherRefs_4748_4813).map otherInterpret = otherModel_4683_4748 ++ otherModel_4748_4813
  rw [List.map_append, otherMap_4683_4748, otherMap_4748_4813]

theorem otherEq_4683_4813 : otherModel_4683_4813 = ThirteenPhaseSAT.other_refutation.node_4683_4813 := by
  change otherModel_4683_4748 ++ otherModel_4748_4813 =
    ThirteenPhaseSAT.other_refutation.node_4683_4748 ++
      ThirteenPhaseSAT.other_refutation.node_4748_4813
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4683_4748 otherEq_4748_4813

def otherRefs_4813_4878 : List (ClauseReference 130) := [
  .projected 197 64,
  .projected 197 65,
  .projected 197 66,
  .projected 197 67,
  .projected 197 68,
  .projected 197 69,
  .projected 197 70,
  .projected 197 71,
  .projected 197 72,
  .projected 197 73,
  .projected 197 74,
  .projected 197 75,
  .projected 197 76,
  .projected 197 77,
  .projected 197 78,
  .projected 197 79,
  .projected 197 80,
  .projected 197 81,
  .projected 197 82,
  .projected 197 83,
  .projected 197 84,
  .projected 197 85,
  .projected 197 86,
  .projected 197 87,
  .projected 197 88,
  .projected 197 89,
  .projected 197 90,
  .projected 197 91,
  .projected 197 92,
  .projected 197 93,
  .projected 197 94,
  .projected 197 95,
  .projected 197 96,
  .projected 197 97,
  .projected 197 98,
  .projected 197 99,
  .projected 197 100,
  .projected 197 101,
  .projected 197 102,
  .projected 197 103,
  .projected 197 104,
  .projected 197 105,
  .projected 197 106,
  .projected 197 107,
  .projected 197 108,
  .projected 197 109,
  .projected 197 110,
  .projected 197 111,
  .projected 197 112,
  .projected 197 113,
  .projected 197 114,
  .projected 197 115,
  .projected 197 116,
  .projected 197 117,
  .projected 197 118,
  .projected 197 119,
  .projected 197 120,
  .projected 197 121,
  .projected 197 122,
  .projected 197 123,
  .projected 197 124,
  .projected 197 125,
  .projected 197 126,
  .projected 197 127,
  .projected 198 0]

def otherModel_4813_4878 : Sat.Fmla := otherRefs_4813_4878.map otherInterpret

theorem otherMap_4813_4878 : otherRefs_4813_4878.map otherInterpret = otherModel_4813_4878 := rfl

theorem otherEq_4813_4878 : otherModel_4813_4878 = ThirteenPhaseSAT.other_refutation.node_4813_4878 := by
  rfl

def otherRefs_4878_4943 : List (ClauseReference 130) := [
  .projected 198 1,
  .projected 198 2,
  .projected 198 3,
  .projected 198 4,
  .projected 198 5,
  .projected 198 6,
  .projected 198 7,
  .projected 198 8,
  .projected 198 9,
  .projected 198 10,
  .projected 198 11,
  .projected 198 12,
  .projected 198 13,
  .projected 198 14,
  .projected 198 15,
  .projected 198 16,
  .projected 198 17,
  .projected 198 18,
  .projected 198 19,
  .projected 198 20,
  .projected 198 21,
  .projected 198 22,
  .projected 198 23,
  .projected 198 24,
  .projected 198 25,
  .projected 198 26,
  .projected 198 27,
  .projected 198 28,
  .projected 198 29,
  .projected 198 30,
  .projected 198 31,
  .projected 198 32,
  .projected 198 33,
  .projected 198 34,
  .projected 198 35,
  .projected 198 36,
  .projected 198 37,
  .projected 198 38,
  .projected 198 39,
  .projected 198 40,
  .projected 198 41,
  .projected 198 42,
  .projected 198 43,
  .projected 198 44,
  .projected 198 45,
  .projected 198 46,
  .projected 198 47,
  .projected 198 48,
  .projected 198 49,
  .projected 198 50,
  .projected 198 51,
  .projected 198 52,
  .projected 198 53,
  .projected 198 54,
  .projected 198 55,
  .projected 198 56,
  .projected 198 57,
  .projected 198 58,
  .projected 198 59,
  .projected 198 60,
  .projected 198 61,
  .projected 198 62,
  .projected 198 63,
  .projected 198 64,
  .projected 198 65]

def otherModel_4878_4943 : Sat.Fmla := otherRefs_4878_4943.map otherInterpret

theorem otherMap_4878_4943 : otherRefs_4878_4943.map otherInterpret = otherModel_4878_4943 := rfl

theorem otherEq_4878_4943 : otherModel_4878_4943 = ThirteenPhaseSAT.other_refutation.node_4878_4943 := by
  rfl

def otherRefs_4813_4943 : List (ClauseReference 130) := otherRefs_4813_4878 ++ otherRefs_4878_4943

def otherModel_4813_4943 : Sat.Fmla := otherModel_4813_4878 ++ otherModel_4878_4943

theorem otherMap_4813_4943 : otherRefs_4813_4943.map otherInterpret = otherModel_4813_4943 := by
  change (otherRefs_4813_4878 ++ otherRefs_4878_4943).map otherInterpret = otherModel_4813_4878 ++ otherModel_4878_4943
  rw [List.map_append, otherMap_4813_4878, otherMap_4878_4943]

theorem otherEq_4813_4943 : otherModel_4813_4943 = ThirteenPhaseSAT.other_refutation.node_4813_4943 := by
  change otherModel_4813_4878 ++ otherModel_4878_4943 =
    ThirteenPhaseSAT.other_refutation.node_4813_4878 ++
      ThirteenPhaseSAT.other_refutation.node_4878_4943
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4813_4878 otherEq_4878_4943

def otherRefs_4683_4943 : List (ClauseReference 130) := otherRefs_4683_4813 ++ otherRefs_4813_4943

def otherModel_4683_4943 : Sat.Fmla := otherModel_4683_4813 ++ otherModel_4813_4943

theorem otherMap_4683_4943 : otherRefs_4683_4943.map otherInterpret = otherModel_4683_4943 := by
  change (otherRefs_4683_4813 ++ otherRefs_4813_4943).map otherInterpret = otherModel_4683_4813 ++ otherModel_4813_4943
  rw [List.map_append, otherMap_4683_4813, otherMap_4813_4943]

theorem otherEq_4683_4943 : otherModel_4683_4943 = ThirteenPhaseSAT.other_refutation.node_4683_4943 := by
  change otherModel_4683_4813 ++ otherModel_4813_4943 =
    ThirteenPhaseSAT.other_refutation.node_4683_4813 ++
      ThirteenPhaseSAT.other_refutation.node_4813_4943
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4683_4813 otherEq_4813_4943

def otherRefs_4943_5008 : List (ClauseReference 130) := [
  .projected 198 66,
  .projected 198 67,
  .projected 198 68,
  .projected 198 69,
  .projected 198 70,
  .projected 198 71,
  .projected 198 72,
  .projected 198 73,
  .projected 198 74,
  .projected 198 75,
  .projected 198 76,
  .projected 198 77,
  .projected 198 78,
  .projected 198 79,
  .projected 198 80,
  .projected 198 81,
  .projected 198 82,
  .projected 198 83,
  .projected 198 84,
  .projected 198 85,
  .projected 198 86,
  .projected 198 87,
  .projected 198 88,
  .projected 198 89,
  .projected 198 90,
  .projected 198 91,
  .projected 198 92,
  .projected 198 93,
  .projected 198 94,
  .projected 198 95,
  .projected 198 96,
  .projected 198 97,
  .projected 198 98,
  .projected 198 99,
  .projected 198 100,
  .projected 198 101,
  .projected 198 102,
  .projected 198 103,
  .projected 198 104,
  .projected 198 105,
  .projected 198 106,
  .projected 198 107,
  .projected 198 108,
  .projected 198 109,
  .projected 198 110,
  .projected 198 111,
  .projected 198 112,
  .projected 198 113,
  .projected 198 114,
  .projected 198 115,
  .projected 198 116,
  .projected 198 117,
  .projected 198 118,
  .projected 198 119,
  .projected 198 120,
  .projected 198 121,
  .projected 198 122,
  .projected 198 123,
  .projected 198 124,
  .projected 198 125,
  .projected 198 126,
  .projected 198 127,
  .projected 199 0,
  .projected 199 1,
  .projected 199 2]

def otherModel_4943_5008 : Sat.Fmla := otherRefs_4943_5008.map otherInterpret

theorem otherMap_4943_5008 : otherRefs_4943_5008.map otherInterpret = otherModel_4943_5008 := rfl

theorem otherEq_4943_5008 : otherModel_4943_5008 = ThirteenPhaseSAT.other_refutation.node_4943_5008 := by
  rfl

def otherRefs_5008_5073 : List (ClauseReference 130) := [
  .projected 199 3,
  .projected 199 4,
  .projected 199 5,
  .projected 199 6,
  .projected 199 7,
  .projected 199 8,
  .projected 199 9,
  .projected 199 10,
  .projected 199 11,
  .projected 199 12,
  .projected 199 13,
  .projected 199 14,
  .projected 199 15,
  .projected 199 16,
  .projected 199 17,
  .projected 199 18,
  .projected 199 19,
  .projected 199 20,
  .projected 199 21,
  .projected 199 22,
  .projected 199 23,
  .projected 199 24,
  .projected 199 25,
  .projected 199 26,
  .projected 199 27,
  .projected 199 28,
  .projected 199 29,
  .projected 199 30,
  .projected 199 31,
  .projected 199 32,
  .projected 199 33,
  .projected 199 34,
  .projected 199 35,
  .projected 199 36,
  .projected 199 37,
  .projected 199 38,
  .projected 199 39,
  .projected 199 40,
  .projected 199 41,
  .projected 199 42,
  .projected 199 43,
  .projected 199 44,
  .projected 199 45,
  .projected 199 46,
  .projected 199 47,
  .projected 199 48,
  .projected 199 49,
  .projected 199 50,
  .projected 199 51,
  .projected 199 52,
  .projected 199 53,
  .projected 199 54,
  .projected 199 55,
  .projected 199 56,
  .projected 199 57,
  .projected 199 58,
  .projected 199 59,
  .projected 199 60,
  .projected 199 61,
  .projected 199 62,
  .projected 199 63,
  .projected 199 64,
  .projected 199 65,
  .projected 199 66,
  .projected 199 67]

def otherModel_5008_5073 : Sat.Fmla := otherRefs_5008_5073.map otherInterpret

theorem otherMap_5008_5073 : otherRefs_5008_5073.map otherInterpret = otherModel_5008_5073 := rfl

theorem otherEq_5008_5073 : otherModel_5008_5073 = ThirteenPhaseSAT.other_refutation.node_5008_5073 := by
  rfl

def otherRefs_4943_5073 : List (ClauseReference 130) := otherRefs_4943_5008 ++ otherRefs_5008_5073

def otherModel_4943_5073 : Sat.Fmla := otherModel_4943_5008 ++ otherModel_5008_5073

theorem otherMap_4943_5073 : otherRefs_4943_5073.map otherInterpret = otherModel_4943_5073 := by
  change (otherRefs_4943_5008 ++ otherRefs_5008_5073).map otherInterpret = otherModel_4943_5008 ++ otherModel_5008_5073
  rw [List.map_append, otherMap_4943_5008, otherMap_5008_5073]

theorem otherEq_4943_5073 : otherModel_4943_5073 = ThirteenPhaseSAT.other_refutation.node_4943_5073 := by
  change otherModel_4943_5008 ++ otherModel_5008_5073 =
    ThirteenPhaseSAT.other_refutation.node_4943_5008 ++
      ThirteenPhaseSAT.other_refutation.node_5008_5073
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4943_5008 otherEq_5008_5073

def otherRefs_5073_5138 : List (ClauseReference 130) := [
  .projected 199 68,
  .projected 199 69,
  .projected 199 70,
  .projected 199 71,
  .projected 199 72,
  .projected 199 73,
  .projected 199 74,
  .projected 199 75,
  .projected 199 76,
  .projected 199 77,
  .projected 199 78,
  .projected 199 79,
  .projected 199 80,
  .projected 199 81,
  .projected 199 82,
  .projected 199 83,
  .projected 199 84,
  .projected 199 85,
  .projected 199 86,
  .projected 199 87,
  .projected 199 88,
  .projected 199 89,
  .projected 199 90,
  .projected 199 91,
  .projected 199 92,
  .projected 199 93,
  .projected 199 94,
  .projected 199 95,
  .projected 199 96,
  .projected 199 97,
  .projected 199 98,
  .projected 199 99,
  .projected 199 100,
  .projected 199 101,
  .projected 199 102,
  .projected 199 103,
  .projected 199 104,
  .projected 199 105,
  .projected 199 106,
  .projected 199 107,
  .projected 199 108,
  .projected 199 109,
  .projected 199 110,
  .projected 199 111,
  .projected 199 112,
  .projected 199 113,
  .projected 199 114,
  .projected 199 115,
  .projected 199 116,
  .projected 199 117,
  .projected 199 118,
  .projected 199 119,
  .projected 199 120,
  .projected 199 121,
  .projected 199 122,
  .projected 199 123,
  .projected 199 124,
  .projected 199 125,
  .projected 199 126,
  .projected 199 127,
  .projected 200 0,
  .projected 200 1,
  .projected 200 2,
  .projected 200 3,
  .projected 200 4]

def otherModel_5073_5138 : Sat.Fmla := otherRefs_5073_5138.map otherInterpret

theorem otherMap_5073_5138 : otherRefs_5073_5138.map otherInterpret = otherModel_5073_5138 := rfl

theorem otherEq_5073_5138 : otherModel_5073_5138 = ThirteenPhaseSAT.other_refutation.node_5073_5138 := by
  rfl

def otherRefs_5138_5203 : List (ClauseReference 130) := [
  .projected 200 5,
  .projected 200 6,
  .projected 200 7,
  .projected 200 8,
  .projected 200 9,
  .projected 200 10,
  .projected 200 11,
  .projected 200 12,
  .projected 200 13,
  .projected 200 14,
  .projected 200 15,
  .projected 200 16,
  .projected 200 17,
  .projected 200 18,
  .projected 200 19,
  .projected 200 20,
  .projected 200 21,
  .projected 200 22,
  .projected 200 23,
  .projected 200 24,
  .projected 200 25,
  .projected 200 26,
  .projected 200 27,
  .projected 200 28,
  .projected 200 29,
  .projected 200 30,
  .projected 200 31,
  .projected 200 32,
  .projected 200 33,
  .projected 200 34,
  .projected 200 35,
  .projected 200 36,
  .projected 200 37,
  .projected 200 38,
  .projected 200 39,
  .projected 200 40,
  .projected 200 41,
  .projected 200 42,
  .projected 200 43,
  .projected 200 44,
  .projected 200 45,
  .projected 200 46,
  .projected 200 47,
  .projected 200 48,
  .projected 200 49,
  .projected 200 50,
  .projected 200 51,
  .projected 200 52,
  .projected 200 53,
  .projected 200 54,
  .projected 200 55,
  .projected 200 56,
  .projected 200 57,
  .projected 200 58,
  .projected 200 59,
  .projected 200 60,
  .projected 200 61,
  .projected 200 62,
  .projected 200 63,
  .projected 200 64,
  .projected 200 65,
  .projected 200 66,
  .projected 200 67,
  .projected 200 68,
  .projected 200 69]

def otherModel_5138_5203 : Sat.Fmla := otherRefs_5138_5203.map otherInterpret

theorem otherMap_5138_5203 : otherRefs_5138_5203.map otherInterpret = otherModel_5138_5203 := rfl

theorem otherEq_5138_5203 : otherModel_5138_5203 = ThirteenPhaseSAT.other_refutation.node_5138_5203 := by
  rfl

def otherRefs_5073_5203 : List (ClauseReference 130) := otherRefs_5073_5138 ++ otherRefs_5138_5203

def otherModel_5073_5203 : Sat.Fmla := otherModel_5073_5138 ++ otherModel_5138_5203

theorem otherMap_5073_5203 : otherRefs_5073_5203.map otherInterpret = otherModel_5073_5203 := by
  change (otherRefs_5073_5138 ++ otherRefs_5138_5203).map otherInterpret = otherModel_5073_5138 ++ otherModel_5138_5203
  rw [List.map_append, otherMap_5073_5138, otherMap_5138_5203]

theorem otherEq_5073_5203 : otherModel_5073_5203 = ThirteenPhaseSAT.other_refutation.node_5073_5203 := by
  change otherModel_5073_5138 ++ otherModel_5138_5203 =
    ThirteenPhaseSAT.other_refutation.node_5073_5138 ++
      ThirteenPhaseSAT.other_refutation.node_5138_5203
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5073_5138 otherEq_5138_5203

def otherRefs_4943_5203 : List (ClauseReference 130) := otherRefs_4943_5073 ++ otherRefs_5073_5203

def otherModel_4943_5203 : Sat.Fmla := otherModel_4943_5073 ++ otherModel_5073_5203

theorem otherMap_4943_5203 : otherRefs_4943_5203.map otherInterpret = otherModel_4943_5203 := by
  change (otherRefs_4943_5073 ++ otherRefs_5073_5203).map otherInterpret = otherModel_4943_5073 ++ otherModel_5073_5203
  rw [List.map_append, otherMap_4943_5073, otherMap_5073_5203]

theorem otherEq_4943_5203 : otherModel_4943_5203 = ThirteenPhaseSAT.other_refutation.node_4943_5203 := by
  change otherModel_4943_5073 ++ otherModel_5073_5203 =
    ThirteenPhaseSAT.other_refutation.node_4943_5073 ++
      ThirteenPhaseSAT.other_refutation.node_5073_5203
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4943_5073 otherEq_5073_5203

def otherRefs_4683_5203 : List (ClauseReference 130) := otherRefs_4683_4943 ++ otherRefs_4943_5203

def otherModel_4683_5203 : Sat.Fmla := otherModel_4683_4943 ++ otherModel_4943_5203

theorem otherMap_4683_5203 : otherRefs_4683_5203.map otherInterpret = otherModel_4683_5203 := by
  change (otherRefs_4683_4943 ++ otherRefs_4943_5203).map otherInterpret = otherModel_4683_4943 ++ otherModel_4943_5203
  rw [List.map_append, otherMap_4683_4943, otherMap_4943_5203]

theorem otherEq_4683_5203 : otherModel_4683_5203 = ThirteenPhaseSAT.other_refutation.node_4683_5203 := by
  change otherModel_4683_4943 ++ otherModel_4943_5203 =
    ThirteenPhaseSAT.other_refutation.node_4683_4943 ++
      ThirteenPhaseSAT.other_refutation.node_4943_5203
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4683_4943 otherEq_4943_5203

def otherRefs_4163_5203 : List (ClauseReference 130) := otherRefs_4163_4683 ++ otherRefs_4683_5203

def otherModel_4163_5203 : Sat.Fmla := otherModel_4163_4683 ++ otherModel_4683_5203

theorem otherMap_4163_5203 : otherRefs_4163_5203.map otherInterpret = otherModel_4163_5203 := by
  change (otherRefs_4163_4683 ++ otherRefs_4683_5203).map otherInterpret = otherModel_4163_4683 ++ otherModel_4683_5203
  rw [List.map_append, otherMap_4163_4683, otherMap_4683_5203]

theorem otherEq_4163_5203 : otherModel_4163_5203 = ThirteenPhaseSAT.other_refutation.node_4163_5203 := by
  change otherModel_4163_4683 ++ otherModel_4683_5203 =
    ThirteenPhaseSAT.other_refutation.node_4163_4683 ++
      ThirteenPhaseSAT.other_refutation.node_4683_5203
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4163_4683 otherEq_4683_5203

def otherRefs_5203_5268 : List (ClauseReference 130) := [
  .projected 200 70,
  .projected 200 71,
  .projected 200 72,
  .projected 200 73,
  .projected 200 74,
  .projected 200 75,
  .projected 200 76,
  .projected 200 77,
  .projected 200 78,
  .projected 200 79,
  .projected 200 80,
  .projected 200 81,
  .projected 200 82,
  .projected 200 83,
  .projected 200 84,
  .projected 200 85,
  .projected 200 86,
  .projected 200 87,
  .projected 200 88,
  .projected 200 89,
  .projected 200 90,
  .projected 200 91,
  .projected 200 92,
  .projected 200 93,
  .projected 200 94,
  .projected 200 95,
  .projected 200 96,
  .projected 200 97,
  .projected 200 98,
  .projected 200 99,
  .projected 200 100,
  .projected 200 101,
  .projected 200 102,
  .projected 200 103,
  .projected 200 104,
  .projected 200 105,
  .projected 200 106,
  .projected 200 107,
  .projected 200 108,
  .projected 200 109,
  .projected 200 110,
  .projected 200 111,
  .projected 200 112,
  .projected 200 113,
  .projected 200 114,
  .projected 200 115,
  .projected 200 116,
  .projected 200 117,
  .projected 200 118,
  .projected 200 119,
  .projected 200 120,
  .projected 200 121,
  .projected 200 122,
  .projected 200 123,
  .projected 200 124,
  .projected 200 125,
  .projected 200 126,
  .projected 200 127,
  .projected 201 0,
  .projected 201 1,
  .projected 201 2,
  .projected 201 3,
  .projected 201 4,
  .projected 201 5,
  .projected 201 6]

def otherModel_5203_5268 : Sat.Fmla := otherRefs_5203_5268.map otherInterpret

theorem otherMap_5203_5268 : otherRefs_5203_5268.map otherInterpret = otherModel_5203_5268 := rfl

theorem otherEq_5203_5268 : otherModel_5203_5268 = ThirteenPhaseSAT.other_refutation.node_5203_5268 := by
  rfl

def otherRefs_5268_5333 : List (ClauseReference 130) := [
  .projected 201 7,
  .projected 201 8,
  .projected 201 9,
  .projected 201 10,
  .projected 201 11,
  .projected 201 12,
  .projected 201 13,
  .projected 201 14,
  .projected 201 15,
  .projected 201 16,
  .projected 201 17,
  .projected 201 18,
  .projected 201 19,
  .projected 201 20,
  .projected 201 21,
  .projected 201 22,
  .projected 201 23,
  .projected 201 24,
  .projected 201 25,
  .projected 201 26,
  .projected 201 27,
  .projected 201 28,
  .projected 201 29,
  .projected 201 30,
  .projected 201 31,
  .projected 201 32,
  .projected 201 33,
  .projected 201 34,
  .projected 201 35,
  .projected 201 36,
  .projected 201 37,
  .projected 201 38,
  .projected 201 39,
  .projected 201 40,
  .projected 201 41,
  .projected 201 42,
  .projected 201 43,
  .projected 201 44,
  .projected 201 45,
  .projected 201 46,
  .projected 201 47,
  .projected 201 48,
  .projected 201 49,
  .projected 201 50,
  .projected 201 51,
  .projected 201 52,
  .projected 201 53,
  .projected 201 54,
  .projected 201 55,
  .projected 201 56,
  .projected 201 57,
  .projected 201 58,
  .projected 201 59,
  .projected 201 60,
  .projected 201 61,
  .projected 201 62,
  .projected 201 63,
  .projected 201 64,
  .projected 201 65,
  .projected 201 66,
  .projected 201 67,
  .projected 201 68,
  .projected 201 69,
  .projected 201 70,
  .projected 201 71]

def otherModel_5268_5333 : Sat.Fmla := otherRefs_5268_5333.map otherInterpret

theorem otherMap_5268_5333 : otherRefs_5268_5333.map otherInterpret = otherModel_5268_5333 := rfl

theorem otherEq_5268_5333 : otherModel_5268_5333 = ThirteenPhaseSAT.other_refutation.node_5268_5333 := by
  rfl

def otherRefs_5203_5333 : List (ClauseReference 130) := otherRefs_5203_5268 ++ otherRefs_5268_5333

def otherModel_5203_5333 : Sat.Fmla := otherModel_5203_5268 ++ otherModel_5268_5333

theorem otherMap_5203_5333 : otherRefs_5203_5333.map otherInterpret = otherModel_5203_5333 := by
  change (otherRefs_5203_5268 ++ otherRefs_5268_5333).map otherInterpret = otherModel_5203_5268 ++ otherModel_5268_5333
  rw [List.map_append, otherMap_5203_5268, otherMap_5268_5333]

theorem otherEq_5203_5333 : otherModel_5203_5333 = ThirteenPhaseSAT.other_refutation.node_5203_5333 := by
  change otherModel_5203_5268 ++ otherModel_5268_5333 =
    ThirteenPhaseSAT.other_refutation.node_5203_5268 ++
      ThirteenPhaseSAT.other_refutation.node_5268_5333
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5203_5268 otherEq_5268_5333

def otherRefs_5333_5398 : List (ClauseReference 130) := [
  .projected 201 72,
  .projected 201 73,
  .projected 201 74,
  .projected 201 75,
  .projected 201 76,
  .projected 201 77,
  .projected 201 78,
  .projected 201 79,
  .projected 201 80,
  .projected 201 81,
  .projected 201 82,
  .projected 201 83,
  .projected 201 84,
  .projected 201 85,
  .projected 201 86,
  .projected 201 87,
  .projected 201 88,
  .projected 201 89,
  .projected 201 90,
  .projected 201 91,
  .projected 201 92,
  .projected 201 93,
  .projected 201 94,
  .projected 201 95,
  .projected 201 96,
  .projected 201 97,
  .projected 201 98,
  .projected 201 99,
  .projected 201 100,
  .projected 201 101,
  .projected 201 102,
  .projected 201 103,
  .projected 201 104,
  .projected 201 105,
  .projected 201 106,
  .projected 201 107,
  .projected 201 108,
  .projected 201 109,
  .projected 201 110,
  .projected 201 111,
  .projected 201 112,
  .projected 201 113,
  .projected 201 114,
  .projected 201 115,
  .projected 201 116,
  .projected 201 117,
  .projected 201 118,
  .projected 201 119,
  .projected 201 120,
  .projected 201 121,
  .projected 201 122,
  .projected 201 123,
  .projected 201 124,
  .projected 201 125,
  .projected 201 126,
  .projected 201 127,
  .projected 202 0,
  .projected 202 1,
  .projected 202 2,
  .projected 202 3,
  .projected 202 4,
  .projected 202 5,
  .projected 202 6,
  .projected 202 7,
  .projected 202 8]

def otherModel_5333_5398 : Sat.Fmla := otherRefs_5333_5398.map otherInterpret

theorem otherMap_5333_5398 : otherRefs_5333_5398.map otherInterpret = otherModel_5333_5398 := rfl

theorem otherEq_5333_5398 : otherModel_5333_5398 = ThirteenPhaseSAT.other_refutation.node_5333_5398 := by
  rfl

def otherRefs_5398_5463 : List (ClauseReference 130) := [
  .projected 202 9,
  .projected 202 10,
  .projected 202 11,
  .projected 202 12,
  .projected 202 13,
  .projected 202 14,
  .projected 202 15,
  .projected 202 16,
  .projected 202 17,
  .projected 202 18,
  .projected 202 19,
  .projected 202 20,
  .projected 202 21,
  .projected 202 22,
  .projected 202 23,
  .projected 202 24,
  .projected 202 25,
  .projected 202 26,
  .projected 202 27,
  .projected 202 28,
  .projected 202 29,
  .projected 202 30,
  .projected 202 31,
  .projected 202 32,
  .projected 202 33,
  .projected 202 34,
  .projected 202 35,
  .projected 202 36,
  .projected 202 37,
  .projected 202 38,
  .projected 202 39,
  .projected 202 40,
  .projected 202 41,
  .projected 202 42,
  .projected 202 43,
  .projected 202 44,
  .projected 202 45,
  .projected 202 46,
  .projected 202 47,
  .projected 202 48,
  .projected 202 49,
  .projected 202 50,
  .projected 202 51,
  .projected 202 52,
  .projected 202 53,
  .projected 202 54,
  .projected 202 55,
  .projected 202 56,
  .projected 202 57,
  .projected 202 58,
  .projected 202 59,
  .projected 202 60,
  .projected 202 61,
  .projected 202 62,
  .projected 202 63,
  .projected 202 64,
  .projected 202 65,
  .projected 202 66,
  .projected 202 67,
  .projected 202 68,
  .projected 202 69,
  .projected 202 70,
  .projected 202 71,
  .projected 202 72,
  .projected 202 73]

def otherModel_5398_5463 : Sat.Fmla := otherRefs_5398_5463.map otherInterpret

theorem otherMap_5398_5463 : otherRefs_5398_5463.map otherInterpret = otherModel_5398_5463 := rfl

theorem otherEq_5398_5463 : otherModel_5398_5463 = ThirteenPhaseSAT.other_refutation.node_5398_5463 := by
  rfl

def otherRefs_5333_5463 : List (ClauseReference 130) := otherRefs_5333_5398 ++ otherRefs_5398_5463

def otherModel_5333_5463 : Sat.Fmla := otherModel_5333_5398 ++ otherModel_5398_5463

theorem otherMap_5333_5463 : otherRefs_5333_5463.map otherInterpret = otherModel_5333_5463 := by
  change (otherRefs_5333_5398 ++ otherRefs_5398_5463).map otherInterpret = otherModel_5333_5398 ++ otherModel_5398_5463
  rw [List.map_append, otherMap_5333_5398, otherMap_5398_5463]

theorem otherEq_5333_5463 : otherModel_5333_5463 = ThirteenPhaseSAT.other_refutation.node_5333_5463 := by
  change otherModel_5333_5398 ++ otherModel_5398_5463 =
    ThirteenPhaseSAT.other_refutation.node_5333_5398 ++
      ThirteenPhaseSAT.other_refutation.node_5398_5463
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5333_5398 otherEq_5398_5463

def otherRefs_5203_5463 : List (ClauseReference 130) := otherRefs_5203_5333 ++ otherRefs_5333_5463

def otherModel_5203_5463 : Sat.Fmla := otherModel_5203_5333 ++ otherModel_5333_5463

theorem otherMap_5203_5463 : otherRefs_5203_5463.map otherInterpret = otherModel_5203_5463 := by
  change (otherRefs_5203_5333 ++ otherRefs_5333_5463).map otherInterpret = otherModel_5203_5333 ++ otherModel_5333_5463
  rw [List.map_append, otherMap_5203_5333, otherMap_5333_5463]

theorem otherEq_5203_5463 : otherModel_5203_5463 = ThirteenPhaseSAT.other_refutation.node_5203_5463 := by
  change otherModel_5203_5333 ++ otherModel_5333_5463 =
    ThirteenPhaseSAT.other_refutation.node_5203_5333 ++
      ThirteenPhaseSAT.other_refutation.node_5333_5463
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5203_5333 otherEq_5333_5463

def otherRefs_5463_5528 : List (ClauseReference 130) := [
  .projected 202 74,
  .projected 202 75,
  .projected 202 76,
  .projected 202 77,
  .projected 202 78,
  .projected 202 79,
  .projected 202 80,
  .projected 202 81,
  .projected 202 82,
  .projected 202 83,
  .projected 202 84,
  .projected 202 85,
  .projected 202 86,
  .projected 202 87,
  .projected 202 88,
  .projected 202 89,
  .projected 202 90,
  .projected 202 91,
  .projected 202 92,
  .projected 202 93,
  .projected 202 94,
  .projected 202 95,
  .projected 202 96,
  .projected 202 97,
  .projected 202 98,
  .projected 202 99,
  .projected 202 100,
  .projected 202 101,
  .projected 202 102,
  .projected 202 103,
  .projected 202 104,
  .projected 202 105,
  .projected 202 106,
  .projected 202 107,
  .projected 202 108,
  .projected 202 109,
  .projected 202 110,
  .projected 202 111,
  .projected 202 112,
  .projected 202 113,
  .projected 202 114,
  .projected 202 115,
  .projected 202 116,
  .projected 202 117,
  .projected 202 118,
  .projected 202 119,
  .projected 202 120,
  .projected 202 121,
  .projected 202 122,
  .projected 202 123,
  .projected 202 124,
  .projected 202 125,
  .projected 202 126,
  .projected 202 127,
  .projected 203 0,
  .projected 203 1,
  .projected 203 2,
  .projected 203 3,
  .projected 203 4,
  .projected 203 5,
  .projected 203 6,
  .projected 203 7,
  .projected 203 8,
  .projected 203 9,
  .projected 203 10]

def otherModel_5463_5528 : Sat.Fmla := otherRefs_5463_5528.map otherInterpret

theorem otherMap_5463_5528 : otherRefs_5463_5528.map otherInterpret = otherModel_5463_5528 := rfl

theorem otherEq_5463_5528 : otherModel_5463_5528 = ThirteenPhaseSAT.other_refutation.node_5463_5528 := by
  rfl

def otherRefs_5528_5593 : List (ClauseReference 130) := [
  .projected 203 11,
  .projected 203 12,
  .projected 203 13,
  .projected 203 14,
  .projected 203 15,
  .projected 203 16,
  .projected 203 17,
  .projected 203 18,
  .projected 203 19,
  .projected 203 20,
  .projected 203 21,
  .projected 203 22,
  .projected 203 23,
  .projected 203 24,
  .projected 203 25,
  .projected 203 26,
  .projected 203 27,
  .projected 203 28,
  .projected 203 29,
  .projected 203 30,
  .projected 203 31,
  .projected 203 32,
  .projected 203 33,
  .projected 203 34,
  .projected 203 35,
  .projected 203 36,
  .projected 203 37,
  .projected 203 38,
  .projected 203 39,
  .projected 203 40,
  .projected 203 41,
  .projected 203 42,
  .projected 203 43,
  .projected 203 44,
  .projected 203 45,
  .projected 203 46,
  .projected 203 47,
  .projected 203 48,
  .projected 203 49,
  .projected 203 50,
  .projected 203 51,
  .projected 203 52,
  .projected 203 53,
  .projected 203 54,
  .projected 203 55,
  .projected 203 56,
  .projected 203 57,
  .projected 203 58,
  .projected 203 59,
  .projected 203 60,
  .projected 203 61,
  .projected 203 62,
  .projected 203 63,
  .projected 203 64,
  .projected 203 65,
  .projected 203 66,
  .projected 203 67,
  .projected 203 68,
  .projected 203 69,
  .projected 203 70,
  .projected 203 71,
  .projected 203 72,
  .projected 203 73,
  .projected 203 74,
  .projected 203 75]

def otherModel_5528_5593 : Sat.Fmla := otherRefs_5528_5593.map otherInterpret

theorem otherMap_5528_5593 : otherRefs_5528_5593.map otherInterpret = otherModel_5528_5593 := rfl

theorem otherEq_5528_5593 : otherModel_5528_5593 = ThirteenPhaseSAT.other_refutation.node_5528_5593 := by
  rfl

def otherRefs_5463_5593 : List (ClauseReference 130) := otherRefs_5463_5528 ++ otherRefs_5528_5593

def otherModel_5463_5593 : Sat.Fmla := otherModel_5463_5528 ++ otherModel_5528_5593

theorem otherMap_5463_5593 : otherRefs_5463_5593.map otherInterpret = otherModel_5463_5593 := by
  change (otherRefs_5463_5528 ++ otherRefs_5528_5593).map otherInterpret = otherModel_5463_5528 ++ otherModel_5528_5593
  rw [List.map_append, otherMap_5463_5528, otherMap_5528_5593]

theorem otherEq_5463_5593 : otherModel_5463_5593 = ThirteenPhaseSAT.other_refutation.node_5463_5593 := by
  change otherModel_5463_5528 ++ otherModel_5528_5593 =
    ThirteenPhaseSAT.other_refutation.node_5463_5528 ++
      ThirteenPhaseSAT.other_refutation.node_5528_5593
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5463_5528 otherEq_5528_5593

def otherRefs_5593_5658 : List (ClauseReference 130) := [
  .projected 203 76,
  .projected 203 77,
  .projected 203 78,
  .projected 203 79,
  .projected 203 80,
  .projected 203 81,
  .projected 203 82,
  .projected 203 83,
  .projected 203 84,
  .projected 203 85,
  .projected 203 86,
  .projected 203 87,
  .projected 203 88,
  .projected 203 89,
  .projected 203 90,
  .projected 203 91,
  .projected 203 92,
  .projected 203 93,
  .projected 203 94,
  .projected 203 95,
  .projected 203 96,
  .projected 203 97,
  .projected 203 98,
  .projected 203 99,
  .projected 203 100,
  .projected 203 101,
  .projected 203 102,
  .cover 0,
  .cover 1,
  .cover 2,
  .cover 3,
  .cover 4,
  .cover 5,
  .cover 6,
  .cover 7,
  .cover 8,
  .cover 9,
  .cover 10,
  .cover 11,
  .cover 12,
  .cover 13,
  .cover 14,
  .cover 15,
  .cover 16,
  .cover 17,
  .cover 18,
  .cover 19,
  .cover 20,
  .cover 21,
  .cover 22,
  .cover 23,
  .cover 24,
  .cover 25,
  .cover 26,
  .cover 27,
  .cover 28,
  .cover 29,
  .cover 30,
  .cover 31,
  .cover 32,
  .cover 33,
  .cover 34,
  .cover 35,
  .cover 36,
  .cover 37]

def otherModel_5593_5658 : Sat.Fmla := otherRefs_5593_5658.map otherInterpret

theorem otherMap_5593_5658 : otherRefs_5593_5658.map otherInterpret = otherModel_5593_5658 := rfl

theorem otherEq_5593_5658 : otherModel_5593_5658 = ThirteenPhaseSAT.other_refutation.node_5593_5658 := by
  rfl

def otherRefs_5658_5723 : List (ClauseReference 130) := [
  .cover 38,
  .cover 39,
  .cover 40,
  .cover 41,
  .cover 42,
  .cover 43,
  .cover 44,
  .cover 45,
  .cover 46,
  .cover 47,
  .cover 48,
  .cover 49,
  .cover 50,
  .cover 51,
  .cover 52,
  .cover 53,
  .cover 54,
  .cover 55,
  .cover 56,
  .cover 57,
  .cover 58,
  .cover 59,
  .cover 60,
  .cover 61,
  .cover 62,
  .cover 63,
  .cover 64,
  .cover 65,
  .cover 66,
  .cover 67,
  .cover 68,
  .cover 69,
  .cover 70,
  .cover 71,
  .cover 72,
  .cover 73,
  .cover 74,
  .cover 75,
  .cover 76,
  .cover 77,
  .cover 78,
  .cover 79,
  .cover 80,
  .cover 81,
  .cover 82,
  .cover 83,
  .cover 84,
  .cover 85,
  .cover 86,
  .cover 87,
  .cover 88,
  .cover 89,
  .cover 90,
  .cover 91,
  .cover 92,
  .cover 93,
  .cover 94,
  .cover 95,
  .cover 96,
  .cover 97,
  .cover 98,
  .cover 99,
  .cover 100,
  .cover 101,
  .cover 102]

def otherModel_5658_5723 : Sat.Fmla := otherRefs_5658_5723.map otherInterpret

theorem otherMap_5658_5723 : otherRefs_5658_5723.map otherInterpret = otherModel_5658_5723 := rfl

theorem otherEq_5658_5723 : otherModel_5658_5723 = ThirteenPhaseSAT.other_refutation.node_5658_5723 := by
  rfl

def otherRefs_5593_5723 : List (ClauseReference 130) := otherRefs_5593_5658 ++ otherRefs_5658_5723

def otherModel_5593_5723 : Sat.Fmla := otherModel_5593_5658 ++ otherModel_5658_5723

theorem otherMap_5593_5723 : otherRefs_5593_5723.map otherInterpret = otherModel_5593_5723 := by
  change (otherRefs_5593_5658 ++ otherRefs_5658_5723).map otherInterpret = otherModel_5593_5658 ++ otherModel_5658_5723
  rw [List.map_append, otherMap_5593_5658, otherMap_5658_5723]

theorem otherEq_5593_5723 : otherModel_5593_5723 = ThirteenPhaseSAT.other_refutation.node_5593_5723 := by
  change otherModel_5593_5658 ++ otherModel_5658_5723 =
    ThirteenPhaseSAT.other_refutation.node_5593_5658 ++
      ThirteenPhaseSAT.other_refutation.node_5658_5723
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5593_5658 otherEq_5658_5723

def otherRefs_5463_5723 : List (ClauseReference 130) := otherRefs_5463_5593 ++ otherRefs_5593_5723

def otherModel_5463_5723 : Sat.Fmla := otherModel_5463_5593 ++ otherModel_5593_5723

theorem otherMap_5463_5723 : otherRefs_5463_5723.map otherInterpret = otherModel_5463_5723 := by
  change (otherRefs_5463_5593 ++ otherRefs_5593_5723).map otherInterpret = otherModel_5463_5593 ++ otherModel_5593_5723
  rw [List.map_append, otherMap_5463_5593, otherMap_5593_5723]

theorem otherEq_5463_5723 : otherModel_5463_5723 = ThirteenPhaseSAT.other_refutation.node_5463_5723 := by
  change otherModel_5463_5593 ++ otherModel_5593_5723 =
    ThirteenPhaseSAT.other_refutation.node_5463_5593 ++
      ThirteenPhaseSAT.other_refutation.node_5593_5723
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5463_5593 otherEq_5593_5723

def otherRefs_5203_5723 : List (ClauseReference 130) := otherRefs_5203_5463 ++ otherRefs_5463_5723

def otherModel_5203_5723 : Sat.Fmla := otherModel_5203_5463 ++ otherModel_5463_5723

theorem otherMap_5203_5723 : otherRefs_5203_5723.map otherInterpret = otherModel_5203_5723 := by
  change (otherRefs_5203_5463 ++ otherRefs_5463_5723).map otherInterpret = otherModel_5203_5463 ++ otherModel_5463_5723
  rw [List.map_append, otherMap_5203_5463, otherMap_5463_5723]

theorem otherEq_5203_5723 : otherModel_5203_5723 = ThirteenPhaseSAT.other_refutation.node_5203_5723 := by
  change otherModel_5203_5463 ++ otherModel_5463_5723 =
    ThirteenPhaseSAT.other_refutation.node_5203_5463 ++
      ThirteenPhaseSAT.other_refutation.node_5463_5723
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5203_5463 otherEq_5463_5723

def otherRefs_5723_5788 : List (ClauseReference 130) := [
  .cover 103,
  .cover 104,
  .cover 105,
  .cover 106,
  .cover 107,
  .cover 108,
  .cover 109,
  .cover 110,
  .cover 111,
  .cover 112,
  .cover 113,
  .cover 114,
  .cover 115,
  .cover 116,
  .cover 117,
  .cover 118,
  .cover 119,
  .cover 120,
  .cover 121,
  .cover 122,
  .cover 123,
  .cover 124,
  .cover 125,
  .cover 126,
  .cover 127,
  .cover 128,
  .cover 129,
  .counter 0,
  .counter 1,
  .counter 2,
  .counter 4,
  .counter 11,
  .counter 12,
  .counter 13,
  .counter 16,
  .counter 21,
  .counter 22,
  .counter 23,
  .counter 24,
  .counter 25,
  .counter 28,
  .counter 31,
  .counter 32,
  .counter 33,
  .counter 35,
  .counter 36,
  .counter 37,
  .counter 41,
  .counter 42,
  .counter 43,
  .counter 44,
  .counter 45,
  .counter 46,
  .counter 47,
  .counter 48,
  .counter 50,
  .counter 51,
  .counter 52,
  .counter 53,
  .counter 54,
  .counter 55,
  .counter 56,
  .counter 57,
  .counter 58,
  .counter 59]

def otherModel_5723_5788 : Sat.Fmla := otherRefs_5723_5788.map otherInterpret

theorem otherMap_5723_5788 : otherRefs_5723_5788.map otherInterpret = otherModel_5723_5788 := rfl

theorem otherEq_5723_5788 : otherModel_5723_5788 = ThirteenPhaseSAT.other_refutation.node_5723_5788 := by
  rfl

def otherRefs_5788_5853 : List (ClauseReference 130) := [
  .counter 61,
  .counter 62,
  .counter 63,
  .counter 64,
  .counter 65,
  .counter 66,
  .counter 67,
  .counter 68,
  .counter 69,
  .counter 70,
  .counter 71,
  .counter 72,
  .counter 73,
  .counter 74,
  .counter 75,
  .counter 76,
  .counter 77,
  .counter 78,
  .counter 79,
  .counter 80,
  .counter 81,
  .counter 82,
  .counter 83,
  .counter 84,
  .counter 85,
  .counter 86,
  .counter 87,
  .counter 88,
  .counter 89,
  .counter 90,
  .counter 91,
  .counter 92,
  .counter 93,
  .counter 94,
  .counter 95,
  .counter 96,
  .counter 97,
  .counter 99,
  .counter 101,
  .counter 102,
  .counter 103,
  .counter 104,
  .counter 105,
  .counter 106,
  .counter 107,
  .counter 108,
  .counter 109,
  .counter 111,
  .counter 112,
  .counter 113,
  .counter 114,
  .counter 115,
  .counter 116,
  .counter 117,
  .counter 119,
  .counter 121,
  .counter 122,
  .counter 123,
  .counter 124,
  .counter 125,
  .counter 126,
  .counter 127,
  .counter 129,
  .counter 130,
  .counter 131]

def otherModel_5788_5853 : Sat.Fmla := otherRefs_5788_5853.map otherInterpret

theorem otherMap_5788_5853 : otherRefs_5788_5853.map otherInterpret = otherModel_5788_5853 := rfl

theorem otherEq_5788_5853 : otherModel_5788_5853 = ThirteenPhaseSAT.other_refutation.node_5788_5853 := by
  rfl

def otherRefs_5723_5853 : List (ClauseReference 130) := otherRefs_5723_5788 ++ otherRefs_5788_5853

def otherModel_5723_5853 : Sat.Fmla := otherModel_5723_5788 ++ otherModel_5788_5853

theorem otherMap_5723_5853 : otherRefs_5723_5853.map otherInterpret = otherModel_5723_5853 := by
  change (otherRefs_5723_5788 ++ otherRefs_5788_5853).map otherInterpret = otherModel_5723_5788 ++ otherModel_5788_5853
  rw [List.map_append, otherMap_5723_5788, otherMap_5788_5853]

theorem otherEq_5723_5853 : otherModel_5723_5853 = ThirteenPhaseSAT.other_refutation.node_5723_5853 := by
  change otherModel_5723_5788 ++ otherModel_5788_5853 =
    ThirteenPhaseSAT.other_refutation.node_5723_5788 ++
      ThirteenPhaseSAT.other_refutation.node_5788_5853
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5723_5788 otherEq_5788_5853

def otherRefs_5853_5918 : List (ClauseReference 130) := [
  .counter 132,
  .counter 133,
  .counter 134,
  .counter 135,
  .counter 136,
  .counter 137,
  .counter 138,
  .counter 139,
  .counter 141,
  .counter 142,
  .counter 143,
  .counter 144,
  .counter 145,
  .counter 146,
  .counter 147,
  .counter 148,
  .counter 149,
  .counter 150,
  .counter 151,
  .counter 152,
  .counter 153,
  .counter 154,
  .counter 155,
  .counter 156,
  .counter 157,
  .counter 158,
  .counter 159,
  .counter 160,
  .counter 161,
  .counter 162,
  .counter 163,
  .counter 164,
  .counter 165,
  .counter 166,
  .counter 167,
  .counter 168,
  .counter 169,
  .counter 170,
  .counter 171,
  .counter 172,
  .counter 173,
  .counter 174,
  .counter 175,
  .counter 176,
  .counter 177,
  .counter 178,
  .counter 179,
  .counter 181,
  .counter 182,
  .counter 183,
  .counter 184,
  .counter 185,
  .counter 186,
  .counter 187,
  .counter 188,
  .counter 189,
  .counter 190,
  .counter 191,
  .counter 192,
  .counter 193,
  .counter 194,
  .counter 195,
  .counter 196,
  .counter 197,
  .counter 198]

def otherModel_5853_5918 : Sat.Fmla := otherRefs_5853_5918.map otherInterpret

theorem otherMap_5853_5918 : otherRefs_5853_5918.map otherInterpret = otherModel_5853_5918 := rfl

theorem otherEq_5853_5918 : otherModel_5853_5918 = ThirteenPhaseSAT.other_refutation.node_5853_5918 := by
  rfl

def otherRefs_5918_5983 : List (ClauseReference 130) := [
  .counter 199,
  .counter 201,
  .counter 202,
  .counter 203,
  .counter 204,
  .counter 205,
  .counter 206,
  .counter 207,
  .counter 208,
  .counter 209,
  .counter 210,
  .counter 211,
  .counter 212,
  .counter 213,
  .counter 214,
  .counter 215,
  .counter 216,
  .counter 217,
  .counter 218,
  .counter 219,
  .counter 220,
  .counter 221,
  .counter 222,
  .counter 223,
  .counter 224,
  .counter 225,
  .counter 226,
  .counter 227,
  .counter 228,
  .counter 229,
  .counter 230,
  .counter 231,
  .counter 232,
  .counter 233,
  .counter 234,
  .counter 235,
  .counter 236,
  .counter 237,
  .counter 238,
  .counter 239,
  .counter 241,
  .counter 242,
  .counter 243,
  .counter 244,
  .counter 245,
  .counter 246,
  .counter 247,
  .counter 248,
  .counter 249,
  .counter 250,
  .counter 251,
  .counter 252,
  .counter 253,
  .counter 254,
  .counter 255,
  .counter 256,
  .counter 257,
  .counter 258,
  .counter 259,
  .counter 261,
  .counter 262,
  .counter 263,
  .counter 264,
  .counter 265,
  .counter 266]

def otherModel_5918_5983 : Sat.Fmla := otherRefs_5918_5983.map otherInterpret

theorem otherMap_5918_5983 : otherRefs_5918_5983.map otherInterpret = otherModel_5918_5983 := rfl

theorem otherEq_5918_5983 : otherModel_5918_5983 = ThirteenPhaseSAT.other_refutation.node_5918_5983 := by
  rfl

def otherRefs_5853_5983 : List (ClauseReference 130) := otherRefs_5853_5918 ++ otherRefs_5918_5983

def otherModel_5853_5983 : Sat.Fmla := otherModel_5853_5918 ++ otherModel_5918_5983

theorem otherMap_5853_5983 : otherRefs_5853_5983.map otherInterpret = otherModel_5853_5983 := by
  change (otherRefs_5853_5918 ++ otherRefs_5918_5983).map otherInterpret = otherModel_5853_5918 ++ otherModel_5918_5983
  rw [List.map_append, otherMap_5853_5918, otherMap_5918_5983]

theorem otherEq_5853_5983 : otherModel_5853_5983 = ThirteenPhaseSAT.other_refutation.node_5853_5983 := by
  change otherModel_5853_5918 ++ otherModel_5918_5983 =
    ThirteenPhaseSAT.other_refutation.node_5853_5918 ++
      ThirteenPhaseSAT.other_refutation.node_5918_5983
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5853_5918 otherEq_5918_5983

def otherRefs_5723_5983 : List (ClauseReference 130) := otherRefs_5723_5853 ++ otherRefs_5853_5983

def otherModel_5723_5983 : Sat.Fmla := otherModel_5723_5853 ++ otherModel_5853_5983

theorem otherMap_5723_5983 : otherRefs_5723_5983.map otherInterpret = otherModel_5723_5983 := by
  change (otherRefs_5723_5853 ++ otherRefs_5853_5983).map otherInterpret = otherModel_5723_5853 ++ otherModel_5853_5983
  rw [List.map_append, otherMap_5723_5853, otherMap_5853_5983]

theorem otherEq_5723_5983 : otherModel_5723_5983 = ThirteenPhaseSAT.other_refutation.node_5723_5983 := by
  change otherModel_5723_5853 ++ otherModel_5853_5983 =
    ThirteenPhaseSAT.other_refutation.node_5723_5853 ++
      ThirteenPhaseSAT.other_refutation.node_5853_5983
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5723_5853 otherEq_5853_5983

def otherRefs_5983_6048 : List (ClauseReference 130) := [
  .counter 267,
  .counter 268,
  .counter 269,
  .counter 270,
  .counter 271,
  .counter 272,
  .counter 273,
  .counter 274,
  .counter 275,
  .counter 276,
  .counter 277,
  .counter 278,
  .counter 279,
  .counter 280,
  .counter 281,
  .counter 282,
  .counter 283,
  .counter 284,
  .counter 285,
  .counter 286,
  .counter 287,
  .counter 288,
  .counter 289,
  .counter 290,
  .counter 291,
  .counter 292,
  .counter 293,
  .counter 294,
  .counter 295,
  .counter 296,
  .counter 297,
  .counter 298,
  .counter 299,
  .counter 300,
  .counter 301,
  .counter 302,
  .counter 303,
  .counter 304,
  .counter 305,
  .counter 306,
  .counter 307,
  .counter 308,
  .counter 309,
  .counter 310,
  .counter 311,
  .counter 312,
  .counter 313,
  .counter 314,
  .counter 315,
  .counter 316,
  .counter 317,
  .counter 318,
  .counter 319,
  .counter 321,
  .counter 322,
  .counter 323,
  .counter 324,
  .counter 325,
  .counter 326,
  .counter 327,
  .counter 328,
  .counter 329,
  .counter 330,
  .counter 331,
  .counter 332]

def otherModel_5983_6048 : Sat.Fmla := otherRefs_5983_6048.map otherInterpret

theorem otherMap_5983_6048 : otherRefs_5983_6048.map otherInterpret = otherModel_5983_6048 := rfl

theorem otherEq_5983_6048 : otherModel_5983_6048 = ThirteenPhaseSAT.other_refutation.node_5983_6048 := by
  rfl

def otherRefs_6048_6113 : List (ClauseReference 130) := [
  .counter 333,
  .counter 334,
  .counter 335,
  .counter 336,
  .counter 337,
  .counter 338,
  .counter 339,
  .counter 340,
  .counter 341,
  .counter 342,
  .counter 343,
  .counter 344,
  .counter 345,
  .counter 346,
  .counter 347,
  .counter 348,
  .counter 349,
  .counter 350,
  .counter 351,
  .counter 352,
  .counter 353,
  .counter 354,
  .counter 355,
  .counter 356,
  .counter 357,
  .counter 358,
  .counter 359,
  .counter 360,
  .counter 361,
  .counter 362,
  .counter 363,
  .counter 364,
  .counter 365,
  .counter 366,
  .counter 367,
  .counter 368,
  .counter 369,
  .counter 370,
  .counter 371,
  .counter 372,
  .counter 373,
  .counter 374,
  .counter 375,
  .counter 376,
  .counter 377,
  .counter 378,
  .counter 379,
  .counter 380,
  .counter 381,
  .counter 382,
  .counter 383,
  .counter 384,
  .counter 385,
  .counter 386,
  .counter 387,
  .counter 388,
  .counter 389,
  .counter 390,
  .counter 391,
  .counter 392,
  .counter 393,
  .counter 394,
  .counter 395,
  .counter 396,
  .counter 397]

def otherModel_6048_6113 : Sat.Fmla := otherRefs_6048_6113.map otherInterpret

theorem otherMap_6048_6113 : otherRefs_6048_6113.map otherInterpret = otherModel_6048_6113 := rfl

theorem otherEq_6048_6113 : otherModel_6048_6113 = ThirteenPhaseSAT.other_refutation.node_6048_6113 := by
  rfl

def otherRefs_5983_6113 : List (ClauseReference 130) := otherRefs_5983_6048 ++ otherRefs_6048_6113

def otherModel_5983_6113 : Sat.Fmla := otherModel_5983_6048 ++ otherModel_6048_6113

theorem otherMap_5983_6113 : otherRefs_5983_6113.map otherInterpret = otherModel_5983_6113 := by
  change (otherRefs_5983_6048 ++ otherRefs_6048_6113).map otherInterpret = otherModel_5983_6048 ++ otherModel_6048_6113
  rw [List.map_append, otherMap_5983_6048, otherMap_6048_6113]

theorem otherEq_5983_6113 : otherModel_5983_6113 = ThirteenPhaseSAT.other_refutation.node_5983_6113 := by
  change otherModel_5983_6048 ++ otherModel_6048_6113 =
    ThirteenPhaseSAT.other_refutation.node_5983_6048 ++
      ThirteenPhaseSAT.other_refutation.node_6048_6113
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5983_6048 otherEq_6048_6113

def otherRefs_6113_6178 : List (ClauseReference 130) := [
  .counter 398,
  .counter 399,
  .counter 400,
  .counter 401,
  .counter 402,
  .counter 403,
  .counter 404,
  .counter 405,
  .counter 406,
  .counter 407,
  .counter 408,
  .counter 409,
  .counter 410,
  .counter 411,
  .counter 412,
  .counter 413,
  .counter 414,
  .counter 415,
  .counter 416,
  .counter 417,
  .counter 418,
  .counter 419,
  .counter 420,
  .counter 421,
  .counter 422,
  .counter 423,
  .counter 424,
  .counter 425,
  .counter 426,
  .counter 427,
  .counter 428,
  .counter 429,
  .counter 430,
  .counter 431,
  .counter 432,
  .counter 433,
  .counter 434,
  .counter 435,
  .counter 436,
  .counter 437,
  .counter 438,
  .counter 439,
  .counter 440,
  .counter 441,
  .counter 442,
  .counter 443,
  .counter 444,
  .counter 445,
  .counter 446,
  .counter 447,
  .counter 448,
  .counter 449,
  .counter 450,
  .counter 451,
  .counter 452,
  .counter 453,
  .counter 454,
  .counter 455,
  .counter 456,
  .counter 457,
  .counter 458,
  .counter 459,
  .counter 461,
  .counter 462,
  .counter 463]

def otherModel_6113_6178 : Sat.Fmla := otherRefs_6113_6178.map otherInterpret

theorem otherMap_6113_6178 : otherRefs_6113_6178.map otherInterpret = otherModel_6113_6178 := rfl

theorem otherEq_6113_6178 : otherModel_6113_6178 = ThirteenPhaseSAT.other_refutation.node_6113_6178 := by
  rfl

def otherRefs_6178_6244 : List (ClauseReference 130) := [
  .counter 464,
  .counter 465,
  .counter 466,
  .counter 467,
  .counter 468,
  .counter 469,
  .counter 470,
  .counter 471,
  .counter 472,
  .counter 473,
  .counter 474,
  .counter 475,
  .counter 476,
  .counter 477,
  .counter 478,
  .counter 479,
  .counter 480,
  .counter 481,
  .counter 482,
  .counter 483,
  .counter 484,
  .counter 485,
  .counter 486,
  .counter 487,
  .counter 488,
  .counter 489,
  .counter 490,
  .counter 491,
  .counter 492,
  .counter 493,
  .counter 494,
  .counter 495,
  .counter 496,
  .counter 497,
  .counter 498,
  .counter 499,
  .counter 501,
  .counter 502,
  .counter 503,
  .counter 504,
  .counter 505,
  .counter 506,
  .counter 507,
  .counter 508,
  .counter 509,
  .counter 510,
  .counter 511,
  .counter 512,
  .counter 513,
  .counter 514,
  .counter 515,
  .counter 516,
  .counter 517,
  .counter 518,
  .counter 519,
  .counter 521,
  .counter 522,
  .counter 523,
  .counter 524,
  .counter 525,
  .counter 526,
  .counter 527,
  .counter 528,
  .counter 529,
  .counter 530,
  .counter 531]

def otherModel_6178_6244 : Sat.Fmla := otherRefs_6178_6244.map otherInterpret

theorem otherMap_6178_6244 : otherRefs_6178_6244.map otherInterpret = otherModel_6178_6244 := rfl

theorem otherEq_6178_6244 : otherModel_6178_6244 = ThirteenPhaseSAT.other_refutation.node_6178_6244 := by
  rfl

def otherRefs_6113_6244 : List (ClauseReference 130) := otherRefs_6113_6178 ++ otherRefs_6178_6244

def otherModel_6113_6244 : Sat.Fmla := otherModel_6113_6178 ++ otherModel_6178_6244

theorem otherMap_6113_6244 : otherRefs_6113_6244.map otherInterpret = otherModel_6113_6244 := by
  change (otherRefs_6113_6178 ++ otherRefs_6178_6244).map otherInterpret = otherModel_6113_6178 ++ otherModel_6178_6244
  rw [List.map_append, otherMap_6113_6178, otherMap_6178_6244]

theorem otherEq_6113_6244 : otherModel_6113_6244 = ThirteenPhaseSAT.other_refutation.node_6113_6244 := by
  change otherModel_6113_6178 ++ otherModel_6178_6244 =
    ThirteenPhaseSAT.other_refutation.node_6113_6178 ++
      ThirteenPhaseSAT.other_refutation.node_6178_6244
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6113_6178 otherEq_6178_6244

def otherRefs_5983_6244 : List (ClauseReference 130) := otherRefs_5983_6113 ++ otherRefs_6113_6244

def otherModel_5983_6244 : Sat.Fmla := otherModel_5983_6113 ++ otherModel_6113_6244

theorem otherMap_5983_6244 : otherRefs_5983_6244.map otherInterpret = otherModel_5983_6244 := by
  change (otherRefs_5983_6113 ++ otherRefs_6113_6244).map otherInterpret = otherModel_5983_6113 ++ otherModel_6113_6244
  rw [List.map_append, otherMap_5983_6113, otherMap_6113_6244]

theorem otherEq_5983_6244 : otherModel_5983_6244 = ThirteenPhaseSAT.other_refutation.node_5983_6244 := by
  change otherModel_5983_6113 ++ otherModel_6113_6244 =
    ThirteenPhaseSAT.other_refutation.node_5983_6113 ++
      ThirteenPhaseSAT.other_refutation.node_6113_6244
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5983_6113 otherEq_6113_6244

def otherRefs_5723_6244 : List (ClauseReference 130) := otherRefs_5723_5983 ++ otherRefs_5983_6244

def otherModel_5723_6244 : Sat.Fmla := otherModel_5723_5983 ++ otherModel_5983_6244

theorem otherMap_5723_6244 : otherRefs_5723_6244.map otherInterpret = otherModel_5723_6244 := by
  change (otherRefs_5723_5983 ++ otherRefs_5983_6244).map otherInterpret = otherModel_5723_5983 ++ otherModel_5983_6244
  rw [List.map_append, otherMap_5723_5983, otherMap_5983_6244]

theorem otherEq_5723_6244 : otherModel_5723_6244 = ThirteenPhaseSAT.other_refutation.node_5723_6244 := by
  change otherModel_5723_5983 ++ otherModel_5983_6244 =
    ThirteenPhaseSAT.other_refutation.node_5723_5983 ++
      ThirteenPhaseSAT.other_refutation.node_5983_6244
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5723_5983 otherEq_5983_6244

def otherRefs_5203_6244 : List (ClauseReference 130) := otherRefs_5203_5723 ++ otherRefs_5723_6244

def otherModel_5203_6244 : Sat.Fmla := otherModel_5203_5723 ++ otherModel_5723_6244

theorem otherMap_5203_6244 : otherRefs_5203_6244.map otherInterpret = otherModel_5203_6244 := by
  change (otherRefs_5203_5723 ++ otherRefs_5723_6244).map otherInterpret = otherModel_5203_5723 ++ otherModel_5723_6244
  rw [List.map_append, otherMap_5203_5723, otherMap_5723_6244]

theorem otherEq_5203_6244 : otherModel_5203_6244 = ThirteenPhaseSAT.other_refutation.node_5203_6244 := by
  change otherModel_5203_5723 ++ otherModel_5723_6244 =
    ThirteenPhaseSAT.other_refutation.node_5203_5723 ++
      ThirteenPhaseSAT.other_refutation.node_5723_6244
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_5203_5723 otherEq_5723_6244

def otherRefs_4163_6244 : List (ClauseReference 130) := otherRefs_4163_5203 ++ otherRefs_5203_6244

def otherModel_4163_6244 : Sat.Fmla := otherModel_4163_5203 ++ otherModel_5203_6244

theorem otherMap_4163_6244 : otherRefs_4163_6244.map otherInterpret = otherModel_4163_6244 := by
  change (otherRefs_4163_5203 ++ otherRefs_5203_6244).map otherInterpret = otherModel_4163_5203 ++ otherModel_5203_6244
  rw [List.map_append, otherMap_4163_5203, otherMap_5203_6244]

theorem otherEq_4163_6244 : otherModel_4163_6244 = ThirteenPhaseSAT.other_refutation.node_4163_6244 := by
  change otherModel_4163_5203 ++ otherModel_5203_6244 =
    ThirteenPhaseSAT.other_refutation.node_4163_5203 ++
      ThirteenPhaseSAT.other_refutation.node_5203_6244
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4163_5203 otherEq_5203_6244

def otherRefs_6244_6309 : List (ClauseReference 130) := [
  .counter 532,
  .counter 533,
  .counter 534,
  .counter 535,
  .counter 536,
  .counter 537,
  .counter 538,
  .counter 539,
  .counter 541,
  .counter 542,
  .counter 543,
  .counter 544,
  .counter 545,
  .counter 546,
  .counter 547,
  .counter 548,
  .counter 549,
  .counter 550,
  .counter 551,
  .counter 552,
  .counter 553,
  .counter 554,
  .counter 555,
  .counter 556,
  .counter 557,
  .counter 558,
  .counter 559,
  .counter 560,
  .counter 561,
  .counter 562,
  .counter 563,
  .counter 564,
  .counter 565,
  .counter 566,
  .counter 567,
  .counter 568,
  .counter 569,
  .counter 570,
  .counter 571,
  .counter 572,
  .counter 573,
  .counter 574,
  .counter 575,
  .counter 576,
  .counter 577,
  .counter 578,
  .counter 579,
  .counter 580,
  .counter 581,
  .counter 582,
  .counter 583,
  .counter 584,
  .counter 585,
  .counter 586,
  .counter 587,
  .counter 588,
  .counter 589,
  .counter 590,
  .counter 591,
  .counter 592,
  .counter 593,
  .counter 594,
  .counter 595,
  .counter 596,
  .counter 597]

def otherModel_6244_6309 : Sat.Fmla := otherRefs_6244_6309.map otherInterpret

theorem otherMap_6244_6309 : otherRefs_6244_6309.map otherInterpret = otherModel_6244_6309 := rfl

theorem otherEq_6244_6309 : otherModel_6244_6309 = ThirteenPhaseSAT.other_refutation.node_6244_6309 := by
  rfl

def otherRefs_6309_6374 : List (ClauseReference 130) := [
  .counter 598,
  .counter 599,
  .counter 600,
  .counter 601,
  .counter 602,
  .counter 603,
  .counter 604,
  .counter 605,
  .counter 606,
  .counter 607,
  .counter 608,
  .counter 609,
  .counter 610,
  .counter 611,
  .counter 612,
  .counter 613,
  .counter 614,
  .counter 615,
  .counter 616,
  .counter 617,
  .counter 618,
  .counter 619,
  .counter 621,
  .counter 622,
  .counter 623,
  .counter 624,
  .counter 625,
  .counter 626,
  .counter 627,
  .counter 628,
  .counter 629,
  .counter 630,
  .counter 631,
  .counter 632,
  .counter 633,
  .counter 634,
  .counter 635,
  .counter 636,
  .counter 637,
  .counter 638,
  .counter 639,
  .counter 640,
  .counter 641,
  .counter 642,
  .counter 643,
  .counter 644,
  .counter 645,
  .counter 646,
  .counter 647,
  .counter 648,
  .counter 649,
  .counter 650,
  .counter 651,
  .counter 652,
  .counter 653,
  .counter 654,
  .counter 655,
  .counter 656,
  .counter 657,
  .counter 658,
  .counter 659,
  .counter 660,
  .counter 661,
  .counter 662,
  .counter 663]

def otherModel_6309_6374 : Sat.Fmla := otherRefs_6309_6374.map otherInterpret

theorem otherMap_6309_6374 : otherRefs_6309_6374.map otherInterpret = otherModel_6309_6374 := rfl

theorem otherEq_6309_6374 : otherModel_6309_6374 = ThirteenPhaseSAT.other_refutation.node_6309_6374 := by
  rfl

def otherRefs_6244_6374 : List (ClauseReference 130) := otherRefs_6244_6309 ++ otherRefs_6309_6374

def otherModel_6244_6374 : Sat.Fmla := otherModel_6244_6309 ++ otherModel_6309_6374

theorem otherMap_6244_6374 : otherRefs_6244_6374.map otherInterpret = otherModel_6244_6374 := by
  change (otherRefs_6244_6309 ++ otherRefs_6309_6374).map otherInterpret = otherModel_6244_6309 ++ otherModel_6309_6374
  rw [List.map_append, otherMap_6244_6309, otherMap_6309_6374]

theorem otherEq_6244_6374 : otherModel_6244_6374 = ThirteenPhaseSAT.other_refutation.node_6244_6374 := by
  change otherModel_6244_6309 ++ otherModel_6309_6374 =
    ThirteenPhaseSAT.other_refutation.node_6244_6309 ++
      ThirteenPhaseSAT.other_refutation.node_6309_6374
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6244_6309 otherEq_6309_6374

def otherRefs_6374_6439 : List (ClauseReference 130) := [
  .counter 664,
  .counter 665,
  .counter 666,
  .counter 667,
  .counter 668,
  .counter 669,
  .counter 670,
  .counter 671,
  .counter 672,
  .counter 673,
  .counter 674,
  .counter 675,
  .counter 676,
  .counter 677,
  .counter 678,
  .counter 679,
  .counter 680,
  .counter 681,
  .counter 682,
  .counter 683,
  .counter 684,
  .counter 685,
  .counter 686,
  .counter 687,
  .counter 688,
  .counter 689,
  .counter 690,
  .counter 691,
  .counter 692,
  .counter 693,
  .counter 694,
  .counter 695,
  .counter 696,
  .counter 697,
  .counter 698,
  .counter 699,
  .counter 701,
  .counter 702,
  .counter 703,
  .counter 704,
  .counter 705,
  .counter 706,
  .counter 707,
  .counter 708,
  .counter 709,
  .counter 710,
  .counter 711,
  .counter 712,
  .counter 713,
  .counter 714,
  .counter 715,
  .counter 716,
  .counter 717,
  .counter 718,
  .counter 719,
  .counter 720,
  .counter 721,
  .counter 722,
  .counter 723,
  .counter 724,
  .counter 725,
  .counter 726,
  .counter 727,
  .counter 728,
  .counter 729]

def otherModel_6374_6439 : Sat.Fmla := otherRefs_6374_6439.map otherInterpret

theorem otherMap_6374_6439 : otherRefs_6374_6439.map otherInterpret = otherModel_6374_6439 := rfl

theorem otherEq_6374_6439 : otherModel_6374_6439 = ThirteenPhaseSAT.other_refutation.node_6374_6439 := by
  rfl

def otherRefs_6439_6504 : List (ClauseReference 130) := [
  .counter 730,
  .counter 731,
  .counter 732,
  .counter 733,
  .counter 734,
  .counter 735,
  .counter 736,
  .counter 737,
  .counter 738,
  .counter 739,
  .counter 740,
  .counter 741,
  .counter 742,
  .counter 743,
  .counter 744,
  .counter 745,
  .counter 746,
  .counter 747,
  .counter 748,
  .counter 749,
  .counter 750,
  .counter 751,
  .counter 752,
  .counter 753,
  .counter 754,
  .counter 755,
  .counter 756,
  .counter 757,
  .counter 758,
  .counter 759,
  .counter 760,
  .counter 761,
  .counter 762,
  .counter 763,
  .counter 764,
  .counter 765,
  .counter 766,
  .counter 767,
  .counter 768,
  .counter 769,
  .counter 770,
  .counter 771,
  .counter 772,
  .counter 773,
  .counter 774,
  .counter 775,
  .counter 776,
  .counter 777,
  .counter 778,
  .counter 779,
  .counter 780,
  .counter 781,
  .counter 782,
  .counter 783,
  .counter 784,
  .counter 785,
  .counter 786,
  .counter 787,
  .counter 788,
  .counter 789,
  .counter 790,
  .counter 791,
  .counter 792,
  .counter 793,
  .counter 794]

def otherModel_6439_6504 : Sat.Fmla := otherRefs_6439_6504.map otherInterpret

theorem otherMap_6439_6504 : otherRefs_6439_6504.map otherInterpret = otherModel_6439_6504 := rfl

theorem otherEq_6439_6504 : otherModel_6439_6504 = ThirteenPhaseSAT.other_refutation.node_6439_6504 := by
  rfl

def otherRefs_6374_6504 : List (ClauseReference 130) := otherRefs_6374_6439 ++ otherRefs_6439_6504

def otherModel_6374_6504 : Sat.Fmla := otherModel_6374_6439 ++ otherModel_6439_6504

theorem otherMap_6374_6504 : otherRefs_6374_6504.map otherInterpret = otherModel_6374_6504 := by
  change (otherRefs_6374_6439 ++ otherRefs_6439_6504).map otherInterpret = otherModel_6374_6439 ++ otherModel_6439_6504
  rw [List.map_append, otherMap_6374_6439, otherMap_6439_6504]

theorem otherEq_6374_6504 : otherModel_6374_6504 = ThirteenPhaseSAT.other_refutation.node_6374_6504 := by
  change otherModel_6374_6439 ++ otherModel_6439_6504 =
    ThirteenPhaseSAT.other_refutation.node_6374_6439 ++
      ThirteenPhaseSAT.other_refutation.node_6439_6504
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6374_6439 otherEq_6439_6504

def otherRefs_6244_6504 : List (ClauseReference 130) := otherRefs_6244_6374 ++ otherRefs_6374_6504

def otherModel_6244_6504 : Sat.Fmla := otherModel_6244_6374 ++ otherModel_6374_6504

theorem otherMap_6244_6504 : otherRefs_6244_6504.map otherInterpret = otherModel_6244_6504 := by
  change (otherRefs_6244_6374 ++ otherRefs_6374_6504).map otherInterpret = otherModel_6244_6374 ++ otherModel_6374_6504
  rw [List.map_append, otherMap_6244_6374, otherMap_6374_6504]

theorem otherEq_6244_6504 : otherModel_6244_6504 = ThirteenPhaseSAT.other_refutation.node_6244_6504 := by
  change otherModel_6244_6374 ++ otherModel_6374_6504 =
    ThirteenPhaseSAT.other_refutation.node_6244_6374 ++
      ThirteenPhaseSAT.other_refutation.node_6374_6504
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6244_6374 otherEq_6374_6504

def otherRefs_6504_6569 : List (ClauseReference 130) := [
  .counter 795,
  .counter 796,
  .counter 797,
  .counter 798,
  .counter 799,
  .counter 800,
  .counter 801,
  .counter 802,
  .counter 803,
  .counter 804,
  .counter 805,
  .counter 806,
  .counter 807,
  .counter 808,
  .counter 809,
  .counter 810,
  .counter 811,
  .counter 812,
  .counter 813,
  .counter 814,
  .counter 815,
  .counter 816,
  .counter 817,
  .counter 818,
  .counter 819,
  .counter 820,
  .counter 821,
  .counter 822,
  .counter 823,
  .counter 824,
  .counter 825,
  .counter 826,
  .counter 827,
  .counter 828,
  .counter 829,
  .counter 830,
  .counter 831,
  .counter 832,
  .counter 833,
  .counter 834,
  .counter 835,
  .counter 836,
  .counter 837,
  .counter 838,
  .counter 839,
  .counter 840,
  .counter 841,
  .counter 842,
  .counter 843,
  .counter 844,
  .counter 845,
  .counter 846,
  .counter 847,
  .counter 848,
  .counter 849,
  .counter 850,
  .counter 851,
  .counter 852,
  .counter 853,
  .counter 854,
  .counter 855,
  .counter 856,
  .counter 857,
  .counter 858,
  .counter 859]

def otherModel_6504_6569 : Sat.Fmla := otherRefs_6504_6569.map otherInterpret

theorem otherMap_6504_6569 : otherRefs_6504_6569.map otherInterpret = otherModel_6504_6569 := rfl

theorem otherEq_6504_6569 : otherModel_6504_6569 = ThirteenPhaseSAT.other_refutation.node_6504_6569 := by
  rfl

def otherRefs_6569_6634 : List (ClauseReference 130) := [
  .counter 860,
  .counter 861,
  .counter 862,
  .counter 863,
  .counter 864,
  .counter 865,
  .counter 866,
  .counter 867,
  .counter 868,
  .counter 869,
  .counter 870,
  .counter 871,
  .counter 872,
  .counter 873,
  .counter 874,
  .counter 875,
  .counter 876,
  .counter 877,
  .counter 878,
  .counter 879,
  .counter 880,
  .counter 881,
  .counter 882,
  .counter 883,
  .counter 884,
  .counter 885,
  .counter 886,
  .counter 887,
  .counter 888,
  .counter 889,
  .counter 890,
  .counter 891,
  .counter 892,
  .counter 893,
  .counter 894,
  .counter 895,
  .counter 896,
  .counter 897,
  .counter 898,
  .counter 899,
  .counter 900,
  .counter 901,
  .counter 902,
  .counter 903,
  .counter 904,
  .counter 905,
  .counter 906,
  .counter 907,
  .counter 908,
  .counter 909,
  .counter 910,
  .counter 911,
  .counter 912,
  .counter 913,
  .counter 914,
  .counter 915,
  .counter 916,
  .counter 917,
  .counter 918,
  .counter 919,
  .counter 920,
  .counter 921,
  .counter 922,
  .counter 923,
  .counter 924]

def otherModel_6569_6634 : Sat.Fmla := otherRefs_6569_6634.map otherInterpret

theorem otherMap_6569_6634 : otherRefs_6569_6634.map otherInterpret = otherModel_6569_6634 := rfl

theorem otherEq_6569_6634 : otherModel_6569_6634 = ThirteenPhaseSAT.other_refutation.node_6569_6634 := by
  rfl

def otherRefs_6504_6634 : List (ClauseReference 130) := otherRefs_6504_6569 ++ otherRefs_6569_6634

def otherModel_6504_6634 : Sat.Fmla := otherModel_6504_6569 ++ otherModel_6569_6634

theorem otherMap_6504_6634 : otherRefs_6504_6634.map otherInterpret = otherModel_6504_6634 := by
  change (otherRefs_6504_6569 ++ otherRefs_6569_6634).map otherInterpret = otherModel_6504_6569 ++ otherModel_6569_6634
  rw [List.map_append, otherMap_6504_6569, otherMap_6569_6634]

theorem otherEq_6504_6634 : otherModel_6504_6634 = ThirteenPhaseSAT.other_refutation.node_6504_6634 := by
  change otherModel_6504_6569 ++ otherModel_6569_6634 =
    ThirteenPhaseSAT.other_refutation.node_6504_6569 ++
      ThirteenPhaseSAT.other_refutation.node_6569_6634
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6504_6569 otherEq_6569_6634

def otherRefs_6634_6699 : List (ClauseReference 130) := [
  .counter 925,
  .counter 926,
  .counter 927,
  .counter 928,
  .counter 929,
  .counter 930,
  .counter 931,
  .counter 932,
  .counter 933,
  .counter 934,
  .counter 935,
  .counter 936,
  .counter 937,
  .counter 938,
  .counter 939,
  .counter 940,
  .counter 941,
  .counter 942,
  .counter 943,
  .counter 944,
  .counter 945,
  .counter 946,
  .counter 947,
  .counter 948,
  .counter 949,
  .counter 950,
  .counter 951,
  .counter 952,
  .counter 953,
  .counter 954,
  .counter 955,
  .counter 956,
  .counter 957,
  .counter 958,
  .counter 959,
  .counter 960,
  .counter 961,
  .counter 962,
  .counter 963,
  .counter 964,
  .counter 965,
  .counter 966,
  .counter 967,
  .counter 968,
  .counter 969,
  .counter 970,
  .counter 971,
  .counter 972,
  .counter 973,
  .counter 974,
  .counter 975,
  .counter 976,
  .counter 977,
  .counter 978,
  .counter 979,
  .counter 980,
  .counter 981,
  .counter 982,
  .counter 983,
  .counter 984,
  .counter 985,
  .counter 986,
  .counter 987,
  .counter 988,
  .counter 989]

def otherModel_6634_6699 : Sat.Fmla := otherRefs_6634_6699.map otherInterpret

theorem otherMap_6634_6699 : otherRefs_6634_6699.map otherInterpret = otherModel_6634_6699 := rfl

theorem otherEq_6634_6699 : otherModel_6634_6699 = ThirteenPhaseSAT.other_refutation.node_6634_6699 := by
  rfl

def otherRefs_6699_6764 : List (ClauseReference 130) := [
  .counter 990,
  .counter 991,
  .counter 992,
  .counter 993,
  .counter 994,
  .counter 995,
  .counter 996,
  .counter 997,
  .counter 998,
  .counter 999,
  .counter 1000,
  .counter 1001,
  .counter 1002,
  .counter 1003,
  .counter 1004,
  .counter 1005,
  .counter 1006,
  .counter 1007,
  .counter 1008,
  .counter 1009,
  .counter 1010,
  .counter 1011,
  .counter 1012,
  .counter 1013,
  .counter 1014,
  .counter 1015,
  .counter 1016,
  .counter 1017,
  .counter 1018,
  .counter 1019,
  .counter 1020,
  .counter 1021,
  .counter 1022,
  .counter 1023,
  .counter 1024,
  .counter 1025,
  .counter 1026,
  .counter 1027,
  .counter 1028,
  .counter 1029,
  .counter 1030,
  .counter 1031,
  .counter 1032,
  .counter 1033,
  .counter 1034,
  .counter 1035,
  .counter 1036,
  .counter 1037,
  .counter 1038,
  .counter 1039,
  .counter 1040,
  .counter 1041,
  .counter 1042,
  .counter 1043,
  .counter 1044,
  .counter 1045,
  .counter 1046,
  .counter 1047,
  .counter 1048,
  .counter 1049,
  .counter 1050,
  .counter 1051,
  .counter 1052,
  .counter 1053,
  .counter 1054]

def otherModel_6699_6764 : Sat.Fmla := otherRefs_6699_6764.map otherInterpret

theorem otherMap_6699_6764 : otherRefs_6699_6764.map otherInterpret = otherModel_6699_6764 := rfl

theorem otherEq_6699_6764 : otherModel_6699_6764 = ThirteenPhaseSAT.other_refutation.node_6699_6764 := by
  rfl

def otherRefs_6634_6764 : List (ClauseReference 130) := otherRefs_6634_6699 ++ otherRefs_6699_6764

def otherModel_6634_6764 : Sat.Fmla := otherModel_6634_6699 ++ otherModel_6699_6764

theorem otherMap_6634_6764 : otherRefs_6634_6764.map otherInterpret = otherModel_6634_6764 := by
  change (otherRefs_6634_6699 ++ otherRefs_6699_6764).map otherInterpret = otherModel_6634_6699 ++ otherModel_6699_6764
  rw [List.map_append, otherMap_6634_6699, otherMap_6699_6764]

theorem otherEq_6634_6764 : otherModel_6634_6764 = ThirteenPhaseSAT.other_refutation.node_6634_6764 := by
  change otherModel_6634_6699 ++ otherModel_6699_6764 =
    ThirteenPhaseSAT.other_refutation.node_6634_6699 ++
      ThirteenPhaseSAT.other_refutation.node_6699_6764
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6634_6699 otherEq_6699_6764

def otherRefs_6504_6764 : List (ClauseReference 130) := otherRefs_6504_6634 ++ otherRefs_6634_6764

def otherModel_6504_6764 : Sat.Fmla := otherModel_6504_6634 ++ otherModel_6634_6764

theorem otherMap_6504_6764 : otherRefs_6504_6764.map otherInterpret = otherModel_6504_6764 := by
  change (otherRefs_6504_6634 ++ otherRefs_6634_6764).map otherInterpret = otherModel_6504_6634 ++ otherModel_6634_6764
  rw [List.map_append, otherMap_6504_6634, otherMap_6634_6764]

theorem otherEq_6504_6764 : otherModel_6504_6764 = ThirteenPhaseSAT.other_refutation.node_6504_6764 := by
  change otherModel_6504_6634 ++ otherModel_6634_6764 =
    ThirteenPhaseSAT.other_refutation.node_6504_6634 ++
      ThirteenPhaseSAT.other_refutation.node_6634_6764
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6504_6634 otherEq_6634_6764

def otherRefs_6244_6764 : List (ClauseReference 130) := otherRefs_6244_6504 ++ otherRefs_6504_6764

def otherModel_6244_6764 : Sat.Fmla := otherModel_6244_6504 ++ otherModel_6504_6764

theorem otherMap_6244_6764 : otherRefs_6244_6764.map otherInterpret = otherModel_6244_6764 := by
  change (otherRefs_6244_6504 ++ otherRefs_6504_6764).map otherInterpret = otherModel_6244_6504 ++ otherModel_6504_6764
  rw [List.map_append, otherMap_6244_6504, otherMap_6504_6764]

theorem otherEq_6244_6764 : otherModel_6244_6764 = ThirteenPhaseSAT.other_refutation.node_6244_6764 := by
  change otherModel_6244_6504 ++ otherModel_6504_6764 =
    ThirteenPhaseSAT.other_refutation.node_6244_6504 ++
      ThirteenPhaseSAT.other_refutation.node_6504_6764
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6244_6504 otherEq_6504_6764

def otherRefs_6764_6829 : List (ClauseReference 130) := [
  .counter 1055,
  .counter 1056,
  .counter 1057,
  .counter 1058,
  .counter 1059,
  .counter 1060,
  .counter 1061,
  .counter 1062,
  .counter 1063,
  .counter 1064,
  .counter 1065,
  .counter 1066,
  .counter 1067,
  .counter 1068,
  .counter 1069,
  .counter 1070,
  .counter 1071,
  .counter 1072,
  .counter 1073,
  .counter 1074,
  .counter 1075,
  .counter 1076,
  .counter 1077,
  .counter 1078,
  .counter 1079,
  .counter 1080,
  .counter 1081,
  .counter 1082,
  .counter 1083,
  .counter 1084,
  .counter 1085,
  .counter 1086,
  .counter 1087,
  .counter 1088,
  .counter 1089,
  .counter 1090,
  .counter 1091,
  .counter 1092,
  .counter 1093,
  .counter 1094,
  .counter 1095,
  .counter 1096,
  .counter 1097,
  .counter 1098,
  .counter 1099,
  .counter 1100,
  .counter 1101,
  .counter 1102,
  .counter 1103,
  .counter 1104,
  .counter 1105,
  .counter 1106,
  .counter 1107,
  .counter 1108,
  .counter 1109,
  .counter 1110,
  .counter 1111,
  .counter 1112,
  .counter 1113,
  .counter 1114,
  .counter 1115,
  .counter 1116,
  .counter 1117,
  .counter 1118,
  .counter 1119]

def otherModel_6764_6829 : Sat.Fmla := otherRefs_6764_6829.map otherInterpret

theorem otherMap_6764_6829 : otherRefs_6764_6829.map otherInterpret = otherModel_6764_6829 := rfl

theorem otherEq_6764_6829 : otherModel_6764_6829 = ThirteenPhaseSAT.other_refutation.node_6764_6829 := by
  rfl

def otherRefs_6829_6894 : List (ClauseReference 130) := [
  .counter 1120,
  .counter 1121,
  .counter 1122,
  .counter 1123,
  .counter 1124,
  .counter 1125,
  .counter 1126,
  .counter 1127,
  .counter 1128,
  .counter 1129,
  .counter 1130,
  .counter 1131,
  .counter 1132,
  .counter 1133,
  .counter 1134,
  .counter 1135,
  .counter 1136,
  .counter 1137,
  .counter 1138,
  .counter 1139,
  .counter 1140,
  .counter 1141,
  .counter 1142,
  .counter 1143,
  .counter 1144,
  .counter 1145,
  .counter 1146,
  .counter 1147,
  .counter 1148,
  .counter 1149,
  .counter 1150,
  .counter 1151,
  .counter 1152,
  .counter 1153,
  .counter 1154,
  .counter 1155,
  .counter 1156,
  .counter 1157,
  .counter 1158,
  .counter 1159,
  .counter 1160,
  .counter 1161,
  .counter 1162,
  .counter 1163,
  .counter 1164,
  .counter 1165,
  .counter 1166,
  .counter 1167,
  .counter 1168,
  .counter 1169,
  .counter 1170,
  .counter 1171,
  .counter 1172,
  .counter 1173,
  .counter 1174,
  .counter 1175,
  .counter 1176,
  .counter 1177,
  .counter 1178,
  .counter 1179,
  .counter 1180,
  .counter 1181,
  .counter 1182,
  .counter 1183,
  .counter 1184]

def otherModel_6829_6894 : Sat.Fmla := otherRefs_6829_6894.map otherInterpret

theorem otherMap_6829_6894 : otherRefs_6829_6894.map otherInterpret = otherModel_6829_6894 := rfl

theorem otherEq_6829_6894 : otherModel_6829_6894 = ThirteenPhaseSAT.other_refutation.node_6829_6894 := by
  rfl

def otherRefs_6764_6894 : List (ClauseReference 130) := otherRefs_6764_6829 ++ otherRefs_6829_6894

def otherModel_6764_6894 : Sat.Fmla := otherModel_6764_6829 ++ otherModel_6829_6894

theorem otherMap_6764_6894 : otherRefs_6764_6894.map otherInterpret = otherModel_6764_6894 := by
  change (otherRefs_6764_6829 ++ otherRefs_6829_6894).map otherInterpret = otherModel_6764_6829 ++ otherModel_6829_6894
  rw [List.map_append, otherMap_6764_6829, otherMap_6829_6894]

theorem otherEq_6764_6894 : otherModel_6764_6894 = ThirteenPhaseSAT.other_refutation.node_6764_6894 := by
  change otherModel_6764_6829 ++ otherModel_6829_6894 =
    ThirteenPhaseSAT.other_refutation.node_6764_6829 ++
      ThirteenPhaseSAT.other_refutation.node_6829_6894
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6764_6829 otherEq_6829_6894

def otherRefs_6894_6959 : List (ClauseReference 130) := [
  .counter 1185,
  .counter 1186,
  .counter 1187,
  .counter 1188,
  .counter 1189,
  .counter 1190,
  .counter 1191,
  .counter 1192,
  .counter 1193,
  .counter 1194,
  .counter 1195,
  .counter 1196,
  .counter 1197,
  .counter 1198,
  .counter 1199,
  .counter 1200,
  .counter 1201,
  .counter 1202,
  .counter 1203,
  .counter 1204,
  .counter 1205,
  .counter 1206,
  .counter 1207,
  .counter 1208,
  .counter 1209,
  .counter 1210,
  .counter 1211,
  .counter 1212,
  .counter 1213,
  .counter 1214,
  .counter 1215,
  .counter 1216,
  .counter 1217,
  .counter 1218,
  .counter 1219,
  .counter 1220,
  .counter 1221,
  .counter 1222,
  .counter 1223,
  .counter 1224,
  .counter 1225,
  .counter 1226,
  .counter 1227,
  .counter 1228,
  .counter 1229,
  .counter 1230,
  .counter 1231,
  .counter 1232,
  .counter 1233,
  .counter 1234,
  .counter 1235,
  .counter 1236,
  .counter 1237,
  .counter 1238,
  .counter 1239,
  .counter 1240,
  .counter 1241,
  .counter 1242,
  .counter 1243,
  .counter 1244,
  .counter 1245,
  .counter 1246,
  .counter 1247,
  .counter 1248,
  .counter 1249]

def otherModel_6894_6959 : Sat.Fmla := otherRefs_6894_6959.map otherInterpret

theorem otherMap_6894_6959 : otherRefs_6894_6959.map otherInterpret = otherModel_6894_6959 := rfl

theorem otherEq_6894_6959 : otherModel_6894_6959 = ThirteenPhaseSAT.other_refutation.node_6894_6959 := by
  rfl

def otherRefs_6959_7024 : List (ClauseReference 130) := [
  .counter 1250,
  .counter 1251,
  .counter 1252,
  .counter 1253,
  .counter 1254,
  .counter 1255,
  .counter 1256,
  .counter 1257,
  .counter 1258,
  .counter 1259,
  .counter 1260,
  .counter 1261,
  .counter 1262,
  .counter 1263,
  .counter 1264,
  .counter 1265,
  .counter 1266,
  .counter 1267,
  .counter 1268,
  .counter 1269,
  .counter 1270,
  .counter 1271,
  .counter 1272,
  .counter 1273,
  .counter 1274,
  .counter 1275,
  .counter 1276,
  .counter 1277,
  .counter 1278,
  .counter 1279,
  .counter 1280,
  .counter 1281,
  .counter 1282,
  .counter 1283,
  .counter 1284,
  .counter 1285,
  .counter 1286,
  .counter 1287,
  .counter 1288,
  .counter 1289,
  .counter 1290,
  .counter 1291,
  .counter 1292,
  .counter 1293,
  .counter 1294,
  .counter 1295,
  .counter 1296,
  .counter 1297,
  .counter 1298,
  .counter 1299,
  .counter 1300,
  .counter 1301,
  .counter 1302,
  .counter 1303,
  .counter 1304,
  .counter 1305,
  .counter 1306,
  .counter 1307,
  .counter 1308,
  .counter 1309,
  .counter 1310,
  .counter 1311,
  .counter 1312,
  .counter 1313,
  .counter 1314]

def otherModel_6959_7024 : Sat.Fmla := otherRefs_6959_7024.map otherInterpret

theorem otherMap_6959_7024 : otherRefs_6959_7024.map otherInterpret = otherModel_6959_7024 := rfl

theorem otherEq_6959_7024 : otherModel_6959_7024 = ThirteenPhaseSAT.other_refutation.node_6959_7024 := by
  rfl

def otherRefs_6894_7024 : List (ClauseReference 130) := otherRefs_6894_6959 ++ otherRefs_6959_7024

def otherModel_6894_7024 : Sat.Fmla := otherModel_6894_6959 ++ otherModel_6959_7024

theorem otherMap_6894_7024 : otherRefs_6894_7024.map otherInterpret = otherModel_6894_7024 := by
  change (otherRefs_6894_6959 ++ otherRefs_6959_7024).map otherInterpret = otherModel_6894_6959 ++ otherModel_6959_7024
  rw [List.map_append, otherMap_6894_6959, otherMap_6959_7024]

theorem otherEq_6894_7024 : otherModel_6894_7024 = ThirteenPhaseSAT.other_refutation.node_6894_7024 := by
  change otherModel_6894_6959 ++ otherModel_6959_7024 =
    ThirteenPhaseSAT.other_refutation.node_6894_6959 ++
      ThirteenPhaseSAT.other_refutation.node_6959_7024
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6894_6959 otherEq_6959_7024

def otherRefs_6764_7024 : List (ClauseReference 130) := otherRefs_6764_6894 ++ otherRefs_6894_7024

def otherModel_6764_7024 : Sat.Fmla := otherModel_6764_6894 ++ otherModel_6894_7024

theorem otherMap_6764_7024 : otherRefs_6764_7024.map otherInterpret = otherModel_6764_7024 := by
  change (otherRefs_6764_6894 ++ otherRefs_6894_7024).map otherInterpret = otherModel_6764_6894 ++ otherModel_6894_7024
  rw [List.map_append, otherMap_6764_6894, otherMap_6894_7024]

theorem otherEq_6764_7024 : otherModel_6764_7024 = ThirteenPhaseSAT.other_refutation.node_6764_7024 := by
  change otherModel_6764_6894 ++ otherModel_6894_7024 =
    ThirteenPhaseSAT.other_refutation.node_6764_6894 ++
      ThirteenPhaseSAT.other_refutation.node_6894_7024
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6764_6894 otherEq_6894_7024

def otherRefs_7024_7089 : List (ClauseReference 130) := [
  .counter 1315,
  .counter 1316,
  .counter 1317,
  .counter 1318,
  .counter 1319,
  .counter 1320,
  .counter 1321,
  .counter 1322,
  .counter 1323,
  .counter 1324,
  .counter 1325,
  .counter 1326,
  .counter 1327,
  .counter 1328,
  .counter 1329,
  .counter 1330,
  .counter 1331,
  .counter 1332,
  .counter 1333,
  .counter 1334,
  .counter 1335,
  .counter 1336,
  .counter 1337,
  .counter 1338,
  .counter 1339,
  .counter 1340,
  .counter 1341,
  .counter 1342,
  .counter 1343,
  .counter 1344,
  .counter 1345,
  .counter 1346,
  .counter 1347,
  .counter 1348,
  .counter 1349,
  .counter 1350,
  .counter 1351,
  .counter 1352,
  .counter 1353,
  .counter 1354,
  .counter 1355,
  .counter 1356,
  .counter 1357,
  .counter 1358,
  .counter 1359,
  .counter 1360,
  .counter 1361,
  .counter 1362,
  .counter 1363,
  .counter 1364,
  .counter 1365,
  .counter 1366,
  .counter 1367,
  .counter 1368,
  .counter 1369,
  .counter 1370,
  .counter 1371,
  .counter 1372,
  .counter 1373,
  .counter 1374,
  .counter 1375,
  .counter 1376,
  .counter 1377,
  .counter 1378,
  .counter 1379]

def otherModel_7024_7089 : Sat.Fmla := otherRefs_7024_7089.map otherInterpret

theorem otherMap_7024_7089 : otherRefs_7024_7089.map otherInterpret = otherModel_7024_7089 := rfl

theorem otherEq_7024_7089 : otherModel_7024_7089 = ThirteenPhaseSAT.other_refutation.node_7024_7089 := by
  rfl

def otherRefs_7089_7154 : List (ClauseReference 130) := [
  .counter 1380,
  .counter 1381,
  .counter 1382,
  .counter 1383,
  .counter 1384,
  .counter 1385,
  .counter 1386,
  .counter 1387,
  .counter 1388,
  .counter 1389,
  .counter 1390,
  .counter 1391,
  .counter 1392,
  .counter 1393,
  .counter 1394,
  .counter 1395,
  .counter 1396,
  .counter 1397,
  .counter 1398,
  .counter 1399,
  .counter 1400,
  .counter 1401,
  .counter 1402,
  .counter 1403,
  .counter 1404,
  .counter 1405,
  .counter 1406,
  .counter 1407,
  .counter 1408,
  .counter 1409,
  .counter 1410,
  .counter 1411,
  .counter 1412,
  .counter 1413,
  .counter 1414,
  .counter 1415,
  .counter 1416,
  .counter 1417,
  .counter 1418,
  .counter 1419,
  .counter 1420,
  .counter 1421,
  .counter 1422,
  .counter 1423,
  .counter 1424,
  .counter 1425,
  .counter 1426,
  .counter 1427,
  .counter 1428,
  .counter 1429,
  .counter 1430,
  .counter 1431,
  .counter 1432,
  .counter 1433,
  .counter 1434,
  .counter 1435,
  .counter 1436,
  .counter 1437,
  .counter 1438,
  .counter 1439,
  .counter 1440,
  .counter 1441,
  .counter 1442,
  .counter 1443,
  .counter 1444]

def otherModel_7089_7154 : Sat.Fmla := otherRefs_7089_7154.map otherInterpret

theorem otherMap_7089_7154 : otherRefs_7089_7154.map otherInterpret = otherModel_7089_7154 := rfl

theorem otherEq_7089_7154 : otherModel_7089_7154 = ThirteenPhaseSAT.other_refutation.node_7089_7154 := by
  rfl

def otherRefs_7024_7154 : List (ClauseReference 130) := otherRefs_7024_7089 ++ otherRefs_7089_7154

def otherModel_7024_7154 : Sat.Fmla := otherModel_7024_7089 ++ otherModel_7089_7154

theorem otherMap_7024_7154 : otherRefs_7024_7154.map otherInterpret = otherModel_7024_7154 := by
  change (otherRefs_7024_7089 ++ otherRefs_7089_7154).map otherInterpret = otherModel_7024_7089 ++ otherModel_7089_7154
  rw [List.map_append, otherMap_7024_7089, otherMap_7089_7154]

theorem otherEq_7024_7154 : otherModel_7024_7154 = ThirteenPhaseSAT.other_refutation.node_7024_7154 := by
  change otherModel_7024_7089 ++ otherModel_7089_7154 =
    ThirteenPhaseSAT.other_refutation.node_7024_7089 ++
      ThirteenPhaseSAT.other_refutation.node_7089_7154
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7024_7089 otherEq_7089_7154

def otherRefs_7154_7219 : List (ClauseReference 130) := [
  .counter 1445,
  .counter 1446,
  .counter 1447,
  .counter 1448,
  .counter 1449,
  .counter 1450,
  .counter 1451,
  .counter 1452,
  .counter 1453,
  .counter 1454,
  .counter 1455,
  .counter 1456,
  .counter 1457,
  .counter 1458,
  .counter 1459,
  .counter 1460,
  .counter 1461,
  .counter 1462,
  .counter 1463,
  .counter 1464,
  .counter 1465,
  .counter 1466,
  .counter 1467,
  .counter 1468,
  .counter 1469,
  .counter 1470,
  .counter 1471,
  .counter 1472,
  .counter 1473,
  .counter 1474,
  .counter 1475,
  .counter 1476,
  .counter 1477,
  .counter 1478,
  .counter 1479,
  .counter 1480,
  .counter 1481,
  .counter 1482,
  .counter 1483,
  .counter 1484,
  .counter 1485,
  .counter 1486,
  .counter 1487,
  .counter 1488,
  .counter 1489,
  .counter 1490,
  .counter 1491,
  .counter 1492,
  .counter 1493,
  .counter 1494,
  .counter 1495,
  .counter 1496,
  .counter 1497,
  .counter 1498,
  .counter 1499,
  .counter 1500,
  .counter 1501,
  .counter 1502,
  .counter 1503,
  .counter 1504,
  .counter 1505,
  .counter 1506,
  .counter 1507,
  .counter 1508,
  .counter 1509]

def otherModel_7154_7219 : Sat.Fmla := otherRefs_7154_7219.map otherInterpret

theorem otherMap_7154_7219 : otherRefs_7154_7219.map otherInterpret = otherModel_7154_7219 := rfl

theorem otherEq_7154_7219 : otherModel_7154_7219 = ThirteenPhaseSAT.other_refutation.node_7154_7219 := by
  rfl

def otherRefs_7219_7285 : List (ClauseReference 130) := [
  .counter 1510,
  .counter 1511,
  .counter 1512,
  .counter 1513,
  .counter 1514,
  .counter 1515,
  .counter 1516,
  .counter 1517,
  .counter 1518,
  .counter 1519,
  .counter 1520,
  .counter 1521,
  .counter 1522,
  .counter 1523,
  .counter 1524,
  .counter 1525,
  .counter 1526,
  .counter 1527,
  .counter 1528,
  .counter 1529,
  .counter 1530,
  .counter 1531,
  .counter 1532,
  .counter 1533,
  .counter 1534,
  .counter 1535,
  .counter 1536,
  .counter 1537,
  .counter 1538,
  .counter 1539,
  .counter 1540,
  .counter 1541,
  .counter 1542,
  .counter 1543,
  .counter 1544,
  .counter 1545,
  .counter 1546,
  .counter 1547,
  .counter 1548,
  .counter 1549,
  .counter 1550,
  .counter 1551,
  .counter 1552,
  .counter 1553,
  .counter 1554,
  .counter 1555,
  .counter 1556,
  .counter 1557,
  .counter 1558,
  .counter 1559,
  .counter 1560,
  .counter 1561,
  .counter 1562,
  .counter 1563,
  .counter 1564,
  .counter 1565,
  .counter 1566,
  .counter 1567,
  .counter 1568,
  .counter 1569,
  .counter 1570,
  .counter 1571,
  .counter 1572,
  .counter 1573,
  .counter 1574,
  .counter 1575]

def otherModel_7219_7285 : Sat.Fmla := otherRefs_7219_7285.map otherInterpret

theorem otherMap_7219_7285 : otherRefs_7219_7285.map otherInterpret = otherModel_7219_7285 := rfl

theorem otherEq_7219_7285 : otherModel_7219_7285 = ThirteenPhaseSAT.other_refutation.node_7219_7285 := by
  rfl

def otherRefs_7154_7285 : List (ClauseReference 130) := otherRefs_7154_7219 ++ otherRefs_7219_7285

def otherModel_7154_7285 : Sat.Fmla := otherModel_7154_7219 ++ otherModel_7219_7285

theorem otherMap_7154_7285 : otherRefs_7154_7285.map otherInterpret = otherModel_7154_7285 := by
  change (otherRefs_7154_7219 ++ otherRefs_7219_7285).map otherInterpret = otherModel_7154_7219 ++ otherModel_7219_7285
  rw [List.map_append, otherMap_7154_7219, otherMap_7219_7285]

theorem otherEq_7154_7285 : otherModel_7154_7285 = ThirteenPhaseSAT.other_refutation.node_7154_7285 := by
  change otherModel_7154_7219 ++ otherModel_7219_7285 =
    ThirteenPhaseSAT.other_refutation.node_7154_7219 ++
      ThirteenPhaseSAT.other_refutation.node_7219_7285
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7154_7219 otherEq_7219_7285

def otherRefs_7024_7285 : List (ClauseReference 130) := otherRefs_7024_7154 ++ otherRefs_7154_7285

def otherModel_7024_7285 : Sat.Fmla := otherModel_7024_7154 ++ otherModel_7154_7285

theorem otherMap_7024_7285 : otherRefs_7024_7285.map otherInterpret = otherModel_7024_7285 := by
  change (otherRefs_7024_7154 ++ otherRefs_7154_7285).map otherInterpret = otherModel_7024_7154 ++ otherModel_7154_7285
  rw [List.map_append, otherMap_7024_7154, otherMap_7154_7285]

theorem otherEq_7024_7285 : otherModel_7024_7285 = ThirteenPhaseSAT.other_refutation.node_7024_7285 := by
  change otherModel_7024_7154 ++ otherModel_7154_7285 =
    ThirteenPhaseSAT.other_refutation.node_7024_7154 ++
      ThirteenPhaseSAT.other_refutation.node_7154_7285
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7024_7154 otherEq_7154_7285

def otherRefs_6764_7285 : List (ClauseReference 130) := otherRefs_6764_7024 ++ otherRefs_7024_7285

def otherModel_6764_7285 : Sat.Fmla := otherModel_6764_7024 ++ otherModel_7024_7285

theorem otherMap_6764_7285 : otherRefs_6764_7285.map otherInterpret = otherModel_6764_7285 := by
  change (otherRefs_6764_7024 ++ otherRefs_7024_7285).map otherInterpret = otherModel_6764_7024 ++ otherModel_7024_7285
  rw [List.map_append, otherMap_6764_7024, otherMap_7024_7285]

theorem otherEq_6764_7285 : otherModel_6764_7285 = ThirteenPhaseSAT.other_refutation.node_6764_7285 := by
  change otherModel_6764_7024 ++ otherModel_7024_7285 =
    ThirteenPhaseSAT.other_refutation.node_6764_7024 ++
      ThirteenPhaseSAT.other_refutation.node_7024_7285
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6764_7024 otherEq_7024_7285

def otherRefs_6244_7285 : List (ClauseReference 130) := otherRefs_6244_6764 ++ otherRefs_6764_7285

def otherModel_6244_7285 : Sat.Fmla := otherModel_6244_6764 ++ otherModel_6764_7285

theorem otherMap_6244_7285 : otherRefs_6244_7285.map otherInterpret = otherModel_6244_7285 := by
  change (otherRefs_6244_6764 ++ otherRefs_6764_7285).map otherInterpret = otherModel_6244_6764 ++ otherModel_6764_7285
  rw [List.map_append, otherMap_6244_6764, otherMap_6764_7285]

theorem otherEq_6244_7285 : otherModel_6244_7285 = ThirteenPhaseSAT.other_refutation.node_6244_7285 := by
  change otherModel_6244_6764 ++ otherModel_6764_7285 =
    ThirteenPhaseSAT.other_refutation.node_6244_6764 ++
      ThirteenPhaseSAT.other_refutation.node_6764_7285
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6244_6764 otherEq_6764_7285

def otherRefs_7285_7350 : List (ClauseReference 130) := [
  .counter 1576,
  .counter 1577,
  .counter 1578,
  .counter 1579,
  .counter 1580,
  .counter 1581,
  .counter 1582,
  .counter 1583,
  .counter 1584,
  .counter 1585,
  .counter 1586,
  .counter 1587,
  .counter 1588,
  .counter 1589,
  .counter 1590,
  .counter 1591,
  .counter 1592,
  .counter 1593,
  .counter 1594,
  .counter 1595,
  .counter 1596,
  .counter 1597,
  .counter 1598,
  .counter 1599,
  .counter 1600,
  .counter 1601,
  .counter 1602,
  .counter 1603,
  .counter 1604,
  .counter 1605,
  .counter 1606,
  .counter 1607,
  .counter 1608,
  .counter 1609,
  .counter 1610,
  .counter 1611,
  .counter 1612,
  .counter 1613,
  .counter 1614,
  .counter 1615,
  .counter 1616,
  .counter 1617,
  .counter 1618,
  .counter 1619,
  .counter 1620,
  .counter 1621,
  .counter 1622,
  .counter 1623,
  .counter 1624,
  .counter 1625,
  .counter 1626,
  .counter 1627,
  .counter 1628,
  .counter 1629,
  .counter 1630,
  .counter 1631,
  .counter 1632,
  .counter 1633,
  .counter 1634,
  .counter 1635,
  .counter 1636,
  .counter 1637,
  .counter 1638,
  .counter 1639,
  .counter 1640]

def otherModel_7285_7350 : Sat.Fmla := otherRefs_7285_7350.map otherInterpret

theorem otherMap_7285_7350 : otherRefs_7285_7350.map otherInterpret = otherModel_7285_7350 := rfl

theorem otherEq_7285_7350 : otherModel_7285_7350 = ThirteenPhaseSAT.other_refutation.node_7285_7350 := by
  rfl

def otherRefs_7350_7415 : List (ClauseReference 130) := [
  .counter 1641,
  .counter 1642,
  .counter 1643,
  .counter 1644,
  .counter 1645,
  .counter 1646,
  .counter 1647,
  .counter 1648,
  .counter 1649,
  .counter 1650,
  .counter 1651,
  .counter 1652,
  .counter 1653,
  .counter 1654,
  .counter 1655,
  .counter 1656,
  .counter 1657,
  .counter 1658,
  .counter 1659,
  .counter 1660,
  .counter 1661,
  .counter 1662,
  .counter 1663,
  .counter 1664,
  .counter 1665,
  .counter 1666,
  .counter 1667,
  .counter 1668,
  .counter 1669,
  .counter 1670,
  .counter 1671,
  .counter 1672,
  .counter 1673,
  .counter 1674,
  .counter 1675,
  .counter 1676,
  .counter 1677,
  .counter 1678,
  .counter 1679,
  .counter 1680,
  .counter 1681,
  .counter 1682,
  .counter 1683,
  .counter 1684,
  .counter 1685,
  .counter 1686,
  .counter 1687,
  .counter 1688,
  .counter 1689,
  .counter 1690,
  .counter 1691,
  .counter 1692,
  .counter 1693,
  .counter 1694,
  .counter 1695,
  .counter 1696,
  .counter 1697,
  .counter 1698,
  .counter 1699,
  .counter 1700,
  .counter 1701,
  .counter 1702,
  .counter 1703,
  .counter 1704,
  .counter 1705]

def otherModel_7350_7415 : Sat.Fmla := otherRefs_7350_7415.map otherInterpret

theorem otherMap_7350_7415 : otherRefs_7350_7415.map otherInterpret = otherModel_7350_7415 := rfl

theorem otherEq_7350_7415 : otherModel_7350_7415 = ThirteenPhaseSAT.other_refutation.node_7350_7415 := by
  rfl

def otherRefs_7285_7415 : List (ClauseReference 130) := otherRefs_7285_7350 ++ otherRefs_7350_7415

def otherModel_7285_7415 : Sat.Fmla := otherModel_7285_7350 ++ otherModel_7350_7415

theorem otherMap_7285_7415 : otherRefs_7285_7415.map otherInterpret = otherModel_7285_7415 := by
  change (otherRefs_7285_7350 ++ otherRefs_7350_7415).map otherInterpret = otherModel_7285_7350 ++ otherModel_7350_7415
  rw [List.map_append, otherMap_7285_7350, otherMap_7350_7415]

theorem otherEq_7285_7415 : otherModel_7285_7415 = ThirteenPhaseSAT.other_refutation.node_7285_7415 := by
  change otherModel_7285_7350 ++ otherModel_7350_7415 =
    ThirteenPhaseSAT.other_refutation.node_7285_7350 ++
      ThirteenPhaseSAT.other_refutation.node_7350_7415
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7285_7350 otherEq_7350_7415

def otherRefs_7415_7480 : List (ClauseReference 130) := [
  .counter 1706,
  .counter 1707,
  .counter 1708,
  .counter 1709,
  .counter 1710,
  .counter 1711,
  .counter 1712,
  .counter 1713,
  .counter 1714,
  .counter 1715,
  .counter 1716,
  .counter 1717,
  .counter 1718,
  .counter 1719,
  .counter 1720,
  .counter 1721,
  .counter 1722,
  .counter 1723,
  .counter 1724,
  .counter 1725,
  .counter 1726,
  .counter 1727,
  .counter 1728,
  .counter 1729,
  .counter 1730,
  .counter 1731,
  .counter 1732,
  .counter 1733,
  .counter 1734,
  .counter 1735,
  .counter 1736,
  .counter 1737,
  .counter 1738,
  .counter 1739,
  .counter 1740,
  .counter 1741,
  .counter 1742,
  .counter 1743,
  .counter 1744,
  .counter 1745,
  .counter 1746,
  .counter 1747,
  .counter 1748,
  .counter 1749,
  .counter 1750,
  .counter 1751,
  .counter 1752,
  .counter 1753,
  .counter 1754,
  .counter 1755,
  .counter 1756,
  .counter 1757,
  .counter 1758,
  .counter 1759,
  .counter 1760,
  .counter 1761,
  .counter 1762,
  .counter 1763,
  .counter 1764,
  .counter 1765,
  .counter 1766,
  .counter 1767,
  .counter 1768,
  .counter 1769,
  .counter 1770]

def otherModel_7415_7480 : Sat.Fmla := otherRefs_7415_7480.map otherInterpret

theorem otherMap_7415_7480 : otherRefs_7415_7480.map otherInterpret = otherModel_7415_7480 := rfl

theorem otherEq_7415_7480 : otherModel_7415_7480 = ThirteenPhaseSAT.other_refutation.node_7415_7480 := by
  rfl

def otherRefs_7480_7545 : List (ClauseReference 130) := [
  .counter 1771,
  .counter 1772,
  .counter 1773,
  .counter 1774,
  .counter 1775,
  .counter 1776,
  .counter 1777,
  .counter 1778,
  .counter 1779,
  .counter 1780,
  .counter 1781,
  .counter 1782,
  .counter 1783,
  .counter 1784,
  .counter 1785,
  .counter 1786,
  .counter 1787,
  .counter 1788,
  .counter 1789,
  .counter 1790,
  .counter 1791,
  .counter 1792,
  .counter 1793,
  .counter 1794,
  .counter 1795,
  .counter 1796,
  .counter 1797,
  .counter 1798,
  .counter 1799,
  .counter 1800,
  .counter 1801,
  .counter 1802,
  .counter 1803,
  .counter 1804,
  .counter 1805,
  .counter 1806,
  .counter 1807,
  .counter 1808,
  .counter 1809,
  .counter 1810,
  .counter 1811,
  .counter 1812,
  .counter 1813,
  .counter 1814,
  .counter 1815,
  .counter 1816,
  .counter 1817,
  .counter 1818,
  .counter 1819,
  .counter 1820,
  .counter 1821,
  .counter 1822,
  .counter 1823,
  .counter 1824,
  .counter 1825,
  .counter 1826,
  .counter 1827,
  .counter 1828,
  .counter 1829,
  .counter 1830,
  .counter 1831,
  .counter 1832,
  .counter 1833,
  .counter 1834,
  .counter 1835]

def otherModel_7480_7545 : Sat.Fmla := otherRefs_7480_7545.map otherInterpret

theorem otherMap_7480_7545 : otherRefs_7480_7545.map otherInterpret = otherModel_7480_7545 := rfl

theorem otherEq_7480_7545 : otherModel_7480_7545 = ThirteenPhaseSAT.other_refutation.node_7480_7545 := by
  rfl

def otherRefs_7415_7545 : List (ClauseReference 130) := otherRefs_7415_7480 ++ otherRefs_7480_7545

def otherModel_7415_7545 : Sat.Fmla := otherModel_7415_7480 ++ otherModel_7480_7545

theorem otherMap_7415_7545 : otherRefs_7415_7545.map otherInterpret = otherModel_7415_7545 := by
  change (otherRefs_7415_7480 ++ otherRefs_7480_7545).map otherInterpret = otherModel_7415_7480 ++ otherModel_7480_7545
  rw [List.map_append, otherMap_7415_7480, otherMap_7480_7545]

theorem otherEq_7415_7545 : otherModel_7415_7545 = ThirteenPhaseSAT.other_refutation.node_7415_7545 := by
  change otherModel_7415_7480 ++ otherModel_7480_7545 =
    ThirteenPhaseSAT.other_refutation.node_7415_7480 ++
      ThirteenPhaseSAT.other_refutation.node_7480_7545
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7415_7480 otherEq_7480_7545

def otherRefs_7285_7545 : List (ClauseReference 130) := otherRefs_7285_7415 ++ otherRefs_7415_7545

def otherModel_7285_7545 : Sat.Fmla := otherModel_7285_7415 ++ otherModel_7415_7545

theorem otherMap_7285_7545 : otherRefs_7285_7545.map otherInterpret = otherModel_7285_7545 := by
  change (otherRefs_7285_7415 ++ otherRefs_7415_7545).map otherInterpret = otherModel_7285_7415 ++ otherModel_7415_7545
  rw [List.map_append, otherMap_7285_7415, otherMap_7415_7545]

theorem otherEq_7285_7545 : otherModel_7285_7545 = ThirteenPhaseSAT.other_refutation.node_7285_7545 := by
  change otherModel_7285_7415 ++ otherModel_7415_7545 =
    ThirteenPhaseSAT.other_refutation.node_7285_7415 ++
      ThirteenPhaseSAT.other_refutation.node_7415_7545
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7285_7415 otherEq_7415_7545

def otherRefs_7545_7610 : List (ClauseReference 130) := [
  .counter 1836,
  .counter 1837,
  .counter 1838,
  .counter 1839,
  .counter 1840,
  .counter 1841,
  .counter 1842,
  .counter 1843,
  .counter 1844,
  .counter 1845,
  .counter 1846,
  .counter 1847,
  .counter 1848,
  .counter 1849,
  .counter 1850,
  .counter 1851,
  .counter 1852,
  .counter 1853,
  .counter 1854,
  .counter 1855,
  .counter 1856,
  .counter 1857,
  .counter 1858,
  .counter 1859,
  .counter 1860,
  .counter 1861,
  .counter 1862,
  .counter 1863,
  .counter 1864,
  .counter 1865,
  .counter 1866,
  .counter 1867,
  .counter 1868,
  .counter 1869,
  .counter 1870,
  .counter 1871,
  .counter 1872,
  .counter 1873,
  .counter 1874,
  .counter 1875,
  .counter 1876,
  .counter 1877,
  .counter 1878,
  .counter 1879,
  .counter 1880,
  .counter 1881,
  .counter 1882,
  .counter 1883,
  .counter 1884,
  .counter 1885,
  .counter 1886,
  .counter 1887,
  .counter 1888,
  .counter 1889,
  .counter 1890,
  .counter 1891,
  .counter 1892,
  .counter 1893,
  .counter 1894,
  .counter 1895,
  .counter 1896,
  .counter 1897,
  .counter 1898,
  .counter 1899,
  .counter 1900]

def otherModel_7545_7610 : Sat.Fmla := otherRefs_7545_7610.map otherInterpret

theorem otherMap_7545_7610 : otherRefs_7545_7610.map otherInterpret = otherModel_7545_7610 := rfl

theorem otherEq_7545_7610 : otherModel_7545_7610 = ThirteenPhaseSAT.other_refutation.node_7545_7610 := by
  rfl

def otherRefs_7610_7675 : List (ClauseReference 130) := [
  .counter 1901,
  .counter 1902,
  .counter 1903,
  .counter 1904,
  .counter 1905,
  .counter 1906,
  .counter 1907,
  .counter 1908,
  .counter 1909,
  .counter 1910,
  .counter 1911,
  .counter 1912,
  .counter 1913,
  .counter 1914,
  .counter 1915,
  .counter 1916,
  .counter 1917,
  .counter 1918,
  .counter 1919,
  .counter 1920,
  .counter 1921,
  .counter 1922,
  .counter 1923,
  .counter 1924,
  .counter 1925,
  .counter 1926,
  .counter 1927,
  .counter 1928,
  .counter 1929,
  .counter 1930,
  .counter 1931,
  .counter 1932,
  .counter 1933,
  .counter 1934,
  .counter 1935,
  .counter 1936,
  .counter 1937,
  .counter 1938,
  .counter 1939,
  .counter 1940,
  .counter 1941,
  .counter 1942,
  .counter 1943,
  .counter 1944,
  .counter 1945,
  .counter 1946,
  .counter 1947,
  .counter 1948,
  .counter 1949,
  .counter 1950,
  .counter 1951,
  .counter 1952,
  .counter 1953,
  .counter 1954,
  .counter 1955,
  .counter 1956,
  .counter 1957,
  .counter 1958,
  .counter 1959,
  .counter 1960,
  .counter 1961,
  .counter 1962,
  .counter 1963,
  .counter 1964,
  .counter 1965]

def otherModel_7610_7675 : Sat.Fmla := otherRefs_7610_7675.map otherInterpret

theorem otherMap_7610_7675 : otherRefs_7610_7675.map otherInterpret = otherModel_7610_7675 := rfl

theorem otherEq_7610_7675 : otherModel_7610_7675 = ThirteenPhaseSAT.other_refutation.node_7610_7675 := by
  rfl

def otherRefs_7545_7675 : List (ClauseReference 130) := otherRefs_7545_7610 ++ otherRefs_7610_7675

def otherModel_7545_7675 : Sat.Fmla := otherModel_7545_7610 ++ otherModel_7610_7675

theorem otherMap_7545_7675 : otherRefs_7545_7675.map otherInterpret = otherModel_7545_7675 := by
  change (otherRefs_7545_7610 ++ otherRefs_7610_7675).map otherInterpret = otherModel_7545_7610 ++ otherModel_7610_7675
  rw [List.map_append, otherMap_7545_7610, otherMap_7610_7675]

theorem otherEq_7545_7675 : otherModel_7545_7675 = ThirteenPhaseSAT.other_refutation.node_7545_7675 := by
  change otherModel_7545_7610 ++ otherModel_7610_7675 =
    ThirteenPhaseSAT.other_refutation.node_7545_7610 ++
      ThirteenPhaseSAT.other_refutation.node_7610_7675
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7545_7610 otherEq_7610_7675

def otherRefs_7675_7740 : List (ClauseReference 130) := [
  .counter 1966,
  .counter 1967,
  .counter 1968,
  .counter 1969,
  .counter 1970,
  .counter 1971,
  .counter 1972,
  .counter 1973,
  .counter 1974,
  .counter 1975,
  .counter 1976,
  .counter 1977,
  .counter 1978,
  .counter 1979,
  .counter 1980,
  .counter 1981,
  .counter 1982,
  .counter 1983,
  .counter 1984,
  .counter 1985,
  .counter 1986,
  .counter 1987,
  .counter 1988,
  .counter 1989,
  .counter 1990,
  .counter 1991,
  .counter 1992,
  .counter 1993,
  .counter 1994,
  .counter 1995,
  .counter 1996,
  .counter 1997,
  .counter 1998,
  .counter 1999,
  .counter 2000,
  .counter 2001,
  .counter 2002,
  .counter 2003,
  .counter 2004,
  .counter 2005,
  .counter 2006,
  .counter 2007,
  .counter 2008,
  .counter 2009,
  .counter 2010,
  .counter 2011,
  .counter 2012,
  .counter 2013,
  .counter 2014,
  .counter 2015,
  .counter 2016,
  .counter 2017,
  .counter 2018,
  .counter 2019,
  .counter 2020,
  .counter 2021,
  .counter 2022,
  .counter 2023,
  .counter 2024,
  .counter 2025,
  .counter 2026,
  .counter 2027,
  .counter 2028,
  .counter 2029,
  .counter 2030]

def otherModel_7675_7740 : Sat.Fmla := otherRefs_7675_7740.map otherInterpret

theorem otherMap_7675_7740 : otherRefs_7675_7740.map otherInterpret = otherModel_7675_7740 := rfl

theorem otherEq_7675_7740 : otherModel_7675_7740 = ThirteenPhaseSAT.other_refutation.node_7675_7740 := by
  rfl

def otherRefs_7740_7805 : List (ClauseReference 130) := [
  .counter 2031,
  .counter 2032,
  .counter 2033,
  .counter 2034,
  .counter 2035,
  .counter 2036,
  .counter 2037,
  .counter 2038,
  .counter 2039,
  .counter 2040,
  .counter 2041,
  .counter 2042,
  .counter 2043,
  .counter 2044,
  .counter 2045,
  .counter 2046,
  .counter 2047,
  .counter 2048,
  .counter 2049,
  .counter 2050,
  .counter 2051,
  .counter 2052,
  .counter 2053,
  .counter 2054,
  .counter 2055,
  .counter 2056,
  .counter 2057,
  .counter 2058,
  .counter 2059,
  .counter 2060,
  .counter 2061,
  .counter 2062,
  .counter 2063,
  .counter 2064,
  .counter 2065,
  .counter 2066,
  .counter 2067,
  .counter 2068,
  .counter 2069,
  .counter 2070,
  .counter 2071,
  .counter 2072,
  .counter 2073,
  .counter 2074,
  .counter 2075,
  .counter 2076,
  .counter 2077,
  .counter 2078,
  .counter 2079,
  .counter 2080,
  .counter 2081,
  .counter 2082,
  .counter 2083,
  .counter 2084,
  .counter 2085,
  .counter 2086,
  .counter 2087,
  .counter 2088,
  .counter 2089,
  .counter 2090,
  .counter 2091,
  .counter 2092,
  .counter 2093,
  .counter 2094,
  .counter 2095]

def otherModel_7740_7805 : Sat.Fmla := otherRefs_7740_7805.map otherInterpret

theorem otherMap_7740_7805 : otherRefs_7740_7805.map otherInterpret = otherModel_7740_7805 := rfl

theorem otherEq_7740_7805 : otherModel_7740_7805 = ThirteenPhaseSAT.other_refutation.node_7740_7805 := by
  rfl

def otherRefs_7675_7805 : List (ClauseReference 130) := otherRefs_7675_7740 ++ otherRefs_7740_7805

def otherModel_7675_7805 : Sat.Fmla := otherModel_7675_7740 ++ otherModel_7740_7805

theorem otherMap_7675_7805 : otherRefs_7675_7805.map otherInterpret = otherModel_7675_7805 := by
  change (otherRefs_7675_7740 ++ otherRefs_7740_7805).map otherInterpret = otherModel_7675_7740 ++ otherModel_7740_7805
  rw [List.map_append, otherMap_7675_7740, otherMap_7740_7805]

theorem otherEq_7675_7805 : otherModel_7675_7805 = ThirteenPhaseSAT.other_refutation.node_7675_7805 := by
  change otherModel_7675_7740 ++ otherModel_7740_7805 =
    ThirteenPhaseSAT.other_refutation.node_7675_7740 ++
      ThirteenPhaseSAT.other_refutation.node_7740_7805
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7675_7740 otherEq_7740_7805

def otherRefs_7545_7805 : List (ClauseReference 130) := otherRefs_7545_7675 ++ otherRefs_7675_7805

def otherModel_7545_7805 : Sat.Fmla := otherModel_7545_7675 ++ otherModel_7675_7805

theorem otherMap_7545_7805 : otherRefs_7545_7805.map otherInterpret = otherModel_7545_7805 := by
  change (otherRefs_7545_7675 ++ otherRefs_7675_7805).map otherInterpret = otherModel_7545_7675 ++ otherModel_7675_7805
  rw [List.map_append, otherMap_7545_7675, otherMap_7675_7805]

theorem otherEq_7545_7805 : otherModel_7545_7805 = ThirteenPhaseSAT.other_refutation.node_7545_7805 := by
  change otherModel_7545_7675 ++ otherModel_7675_7805 =
    ThirteenPhaseSAT.other_refutation.node_7545_7675 ++
      ThirteenPhaseSAT.other_refutation.node_7675_7805
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7545_7675 otherEq_7675_7805

def otherRefs_7285_7805 : List (ClauseReference 130) := otherRefs_7285_7545 ++ otherRefs_7545_7805

def otherModel_7285_7805 : Sat.Fmla := otherModel_7285_7545 ++ otherModel_7545_7805

theorem otherMap_7285_7805 : otherRefs_7285_7805.map otherInterpret = otherModel_7285_7805 := by
  change (otherRefs_7285_7545 ++ otherRefs_7545_7805).map otherInterpret = otherModel_7285_7545 ++ otherModel_7545_7805
  rw [List.map_append, otherMap_7285_7545, otherMap_7545_7805]

theorem otherEq_7285_7805 : otherModel_7285_7805 = ThirteenPhaseSAT.other_refutation.node_7285_7805 := by
  change otherModel_7285_7545 ++ otherModel_7545_7805 =
    ThirteenPhaseSAT.other_refutation.node_7285_7545 ++
      ThirteenPhaseSAT.other_refutation.node_7545_7805
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7285_7545 otherEq_7545_7805

def otherRefs_7805_7870 : List (ClauseReference 130) := [
  .counter 2096,
  .counter 2097,
  .counter 2098,
  .counter 2099,
  .counter 2100,
  .counter 2101,
  .counter 2102,
  .counter 2103,
  .counter 2104,
  .counter 2105,
  .counter 2106,
  .counter 2107,
  .counter 2108,
  .counter 2109,
  .counter 2110,
  .counter 2111,
  .counter 2112,
  .counter 2113,
  .counter 2114,
  .counter 2115,
  .counter 2116,
  .counter 2117,
  .counter 2118,
  .counter 2119,
  .counter 2120,
  .counter 2121,
  .counter 2122,
  .counter 2123,
  .counter 2124,
  .counter 2125,
  .counter 2126,
  .counter 2127,
  .counter 2128,
  .counter 2129,
  .counter 2130,
  .counter 2131,
  .counter 2132,
  .counter 2133,
  .counter 2134,
  .counter 2135,
  .counter 2136,
  .counter 2137,
  .counter 2138,
  .counter 2139,
  .counter 2140,
  .counter 2141,
  .counter 2143,
  .counter 2144,
  .counter 2145,
  .counter 2146,
  .counter 2147,
  .counter 2148,
  .counter 2149,
  .counter 2150,
  .counter 2151,
  .counter 2152,
  .counter 2153,
  .counter 2154,
  .counter 2155,
  .counter 2156,
  .counter 2157,
  .counter 2158,
  .counter 2159,
  .counter 2160,
  .counter 2161]

def otherModel_7805_7870 : Sat.Fmla := otherRefs_7805_7870.map otherInterpret

theorem otherMap_7805_7870 : otherRefs_7805_7870.map otherInterpret = otherModel_7805_7870 := rfl

theorem otherEq_7805_7870 : otherModel_7805_7870 = ThirteenPhaseSAT.other_refutation.node_7805_7870 := by
  rfl

def otherRefs_7870_7935 : List (ClauseReference 130) := [
  .counter 2162,
  .counter 2163,
  .counter 2164,
  .counter 2165,
  .counter 2166,
  .counter 2167,
  .counter 2168,
  .counter 2169,
  .counter 2170,
  .counter 2171,
  .counter 2172,
  .counter 2173,
  .counter 2174,
  .counter 2175,
  .counter 2176,
  .counter 2177,
  .counter 2178,
  .counter 2179,
  .counter 2180,
  .counter 2181,
  .counter 2182,
  .counter 2183,
  .counter 2184,
  .counter 2185,
  .counter 2186,
  .counter 2187,
  .counter 2188,
  .counter 2189,
  .counter 2190,
  .counter 2191,
  .counter 2192,
  .counter 2193,
  .counter 2194,
  .counter 2195,
  .counter 2196,
  .counter 2197,
  .counter 2198,
  .counter 2199,
  .counter 2200,
  .counter 2201,
  .counter 2202,
  .counter 2203,
  .counter 2204,
  .counter 2205,
  .counter 2206,
  .counter 2207,
  .counter 2208,
  .counter 2209,
  .counter 2210,
  .counter 2211,
  .counter 2212,
  .counter 2213,
  .counter 2214,
  .counter 2215,
  .counter 2216,
  .counter 2217,
  .counter 2218,
  .counter 2219,
  .counter 2220,
  .counter 2221,
  .counter 2222,
  .counter 2223,
  .counter 2224,
  .counter 2225,
  .counter 2226]

def otherModel_7870_7935 : Sat.Fmla := otherRefs_7870_7935.map otherInterpret

theorem otherMap_7870_7935 : otherRefs_7870_7935.map otherInterpret = otherModel_7870_7935 := rfl

theorem otherEq_7870_7935 : otherModel_7870_7935 = ThirteenPhaseSAT.other_refutation.node_7870_7935 := by
  rfl

def otherRefs_7805_7935 : List (ClauseReference 130) := otherRefs_7805_7870 ++ otherRefs_7870_7935

def otherModel_7805_7935 : Sat.Fmla := otherModel_7805_7870 ++ otherModel_7870_7935

theorem otherMap_7805_7935 : otherRefs_7805_7935.map otherInterpret = otherModel_7805_7935 := by
  change (otherRefs_7805_7870 ++ otherRefs_7870_7935).map otherInterpret = otherModel_7805_7870 ++ otherModel_7870_7935
  rw [List.map_append, otherMap_7805_7870, otherMap_7870_7935]

theorem otherEq_7805_7935 : otherModel_7805_7935 = ThirteenPhaseSAT.other_refutation.node_7805_7935 := by
  change otherModel_7805_7870 ++ otherModel_7870_7935 =
    ThirteenPhaseSAT.other_refutation.node_7805_7870 ++
      ThirteenPhaseSAT.other_refutation.node_7870_7935
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7805_7870 otherEq_7870_7935

def otherRefs_7935_8000 : List (ClauseReference 130) := [
  .counter 2227,
  .counter 2228,
  .counter 2229,
  .counter 2230,
  .counter 2231,
  .counter 2232,
  .counter 2233,
  .counter 2234,
  .counter 2235,
  .counter 2236,
  .counter 2237,
  .counter 2238,
  .counter 2239,
  .counter 2240,
  .counter 2241,
  .counter 2242,
  .counter 2243,
  .counter 2244,
  .counter 2245,
  .counter 2246,
  .counter 2247,
  .counter 2248,
  .counter 2249,
  .counter 2250,
  .counter 2251,
  .counter 2252,
  .counter 2253,
  .counter 2254,
  .counter 2255,
  .counter 2256,
  .counter 2257,
  .counter 2258,
  .counter 2259,
  .counter 2260,
  .counter 2261,
  .counter 2262,
  .counter 2263,
  .counter 2264,
  .counter 2265,
  .counter 2266,
  .counter 2267,
  .counter 2268,
  .counter 2269,
  .counter 2270,
  .counter 2271,
  .counter 2272,
  .counter 2273,
  .counter 2274,
  .counter 2275,
  .counter 2276,
  .counter 2277,
  .counter 2278,
  .counter 2279,
  .counter 2280,
  .counter 2281,
  .counter 2282,
  .counter 2283,
  .counter 2284,
  .counter 2285,
  .counter 2286,
  .counter 2287,
  .counter 2288,
  .counter 2289,
  .counter 2290,
  .counter 2291]

def otherModel_7935_8000 : Sat.Fmla := otherRefs_7935_8000.map otherInterpret

theorem otherMap_7935_8000 : otherRefs_7935_8000.map otherInterpret = otherModel_7935_8000 := rfl

theorem otherEq_7935_8000 : otherModel_7935_8000 = ThirteenPhaseSAT.other_refutation.node_7935_8000 := by
  rfl

def otherRefs_8000_8065 : List (ClauseReference 130) := [
  .counter 2292,
  .counter 2293,
  .counter 2294,
  .counter 2295,
  .counter 2296,
  .counter 2297,
  .counter 2298,
  .counter 2299,
  .counter 2300,
  .counter 2301,
  .counter 2302,
  .counter 2303,
  .counter 2304,
  .counter 2305,
  .counter 2306,
  .counter 2307,
  .counter 2308,
  .counter 2309,
  .counter 2310,
  .counter 2311,
  .counter 2312,
  .counter 2313,
  .counter 2314,
  .counter 2315,
  .counter 2316,
  .counter 2317,
  .counter 2318,
  .counter 2319,
  .counter 2320,
  .counter 2321,
  .counter 2322,
  .counter 2323,
  .counter 2324,
  .counter 2325,
  .counter 2326,
  .counter 2327,
  .counter 2328,
  .counter 2329,
  .counter 2330,
  .counter 2331,
  .counter 2332,
  .counter 2333,
  .counter 2334,
  .counter 2335,
  .counter 2336,
  .counter 2337,
  .counter 2338,
  .counter 2339,
  .counter 2340,
  .counter 2341,
  .counter 2342,
  .counter 2343,
  .counter 2344,
  .counter 2345,
  .counter 2346,
  .counter 2347,
  .counter 2348,
  .counter 2349,
  .counter 2350,
  .counter 2351,
  .counter 2352,
  .counter 2353,
  .counter 2354,
  .counter 2355,
  .counter 2356]

def otherModel_8000_8065 : Sat.Fmla := otherRefs_8000_8065.map otherInterpret

theorem otherMap_8000_8065 : otherRefs_8000_8065.map otherInterpret = otherModel_8000_8065 := rfl

theorem otherEq_8000_8065 : otherModel_8000_8065 = ThirteenPhaseSAT.other_refutation.node_8000_8065 := by
  rfl

def otherRefs_7935_8065 : List (ClauseReference 130) := otherRefs_7935_8000 ++ otherRefs_8000_8065

def otherModel_7935_8065 : Sat.Fmla := otherModel_7935_8000 ++ otherModel_8000_8065

theorem otherMap_7935_8065 : otherRefs_7935_8065.map otherInterpret = otherModel_7935_8065 := by
  change (otherRefs_7935_8000 ++ otherRefs_8000_8065).map otherInterpret = otherModel_7935_8000 ++ otherModel_8000_8065
  rw [List.map_append, otherMap_7935_8000, otherMap_8000_8065]

theorem otherEq_7935_8065 : otherModel_7935_8065 = ThirteenPhaseSAT.other_refutation.node_7935_8065 := by
  change otherModel_7935_8000 ++ otherModel_8000_8065 =
    ThirteenPhaseSAT.other_refutation.node_7935_8000 ++
      ThirteenPhaseSAT.other_refutation.node_8000_8065
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7935_8000 otherEq_8000_8065

def otherRefs_7805_8065 : List (ClauseReference 130) := otherRefs_7805_7935 ++ otherRefs_7935_8065

def otherModel_7805_8065 : Sat.Fmla := otherModel_7805_7935 ++ otherModel_7935_8065

theorem otherMap_7805_8065 : otherRefs_7805_8065.map otherInterpret = otherModel_7805_8065 := by
  change (otherRefs_7805_7935 ++ otherRefs_7935_8065).map otherInterpret = otherModel_7805_7935 ++ otherModel_7935_8065
  rw [List.map_append, otherMap_7805_7935, otherMap_7935_8065]

theorem otherEq_7805_8065 : otherModel_7805_8065 = ThirteenPhaseSAT.other_refutation.node_7805_8065 := by
  change otherModel_7805_7935 ++ otherModel_7935_8065 =
    ThirteenPhaseSAT.other_refutation.node_7805_7935 ++
      ThirteenPhaseSAT.other_refutation.node_7935_8065
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7805_7935 otherEq_7935_8065

def otherRefs_8065_8130 : List (ClauseReference 130) := [
  .counter 2357,
  .counter 2358,
  .counter 2359,
  .counter 2360,
  .counter 2361,
  .counter 2362,
  .counter 2363,
  .counter 2364,
  .counter 2365,
  .counter 2366,
  .counter 2367,
  .counter 2368,
  .counter 2369,
  .counter 2370,
  .counter 2371,
  .counter 2372,
  .counter 2373,
  .counter 2374,
  .counter 2375,
  .counter 2376,
  .counter 2377,
  .counter 2378,
  .counter 2379,
  .counter 2380,
  .counter 2381,
  .counter 2382,
  .counter 2383,
  .counter 2384,
  .counter 2385,
  .counter 2386,
  .counter 2387,
  .counter 2388,
  .counter 2389,
  .counter 2390,
  .counter 2391,
  .counter 2392,
  .counter 2393,
  .counter 2394,
  .counter 2395,
  .counter 2396,
  .counter 2397,
  .counter 2398,
  .counter 2399,
  .counter 2400,
  .counter 2401,
  .counter 2402,
  .counter 2403,
  .counter 2404,
  .counter 2405,
  .counter 2406,
  .counter 2407,
  .counter 2408,
  .counter 2409,
  .counter 2410,
  .counter 2411,
  .counter 2412,
  .counter 2413,
  .counter 2414,
  .counter 2415,
  .counter 2416,
  .counter 2417,
  .counter 2418,
  .counter 2419,
  .counter 2420,
  .counter 2421]

def otherModel_8065_8130 : Sat.Fmla := otherRefs_8065_8130.map otherInterpret

theorem otherMap_8065_8130 : otherRefs_8065_8130.map otherInterpret = otherModel_8065_8130 := rfl

theorem otherEq_8065_8130 : otherModel_8065_8130 = ThirteenPhaseSAT.other_refutation.node_8065_8130 := by
  rfl

def otherRefs_8130_8195 : List (ClauseReference 130) := [
  .counter 2422,
  .counter 2423,
  .counter 2424,
  .counter 2425,
  .counter 2426,
  .counter 2427,
  .counter 2428,
  .counter 2429,
  .counter 2430,
  .counter 2431,
  .counter 2432,
  .counter 2433,
  .counter 2434,
  .counter 2435,
  .counter 2436,
  .counter 2437,
  .counter 2438,
  .counter 2439,
  .counter 2440,
  .counter 2441,
  .counter 2442,
  .counter 2443,
  .counter 2444,
  .counter 2445,
  .counter 2446,
  .counter 2447,
  .counter 2448,
  .counter 2449,
  .counter 2450,
  .counter 2451,
  .counter 2453,
  .counter 2454,
  .counter 2455,
  .counter 2456,
  .counter 2457,
  .counter 2458,
  .counter 2459,
  .counter 2460,
  .counter 2461,
  .counter 2462,
  .counter 2463,
  .counter 2465,
  .counter 2466,
  .counter 2467,
  .counter 2468,
  .counter 2469,
  .counter 2470,
  .counter 2471,
  .counter 2472,
  .counter 2473,
  .counter 2474,
  .counter 2475,
  .counter 2476,
  .counter 2477,
  .counter 2478,
  .counter 2479,
  .counter 2480,
  .counter 2481,
  .counter 2482,
  .counter 2483,
  .counter 2484,
  .counter 2485,
  .counter 2486,
  .counter 2487,
  .counter 2488]

def otherModel_8130_8195 : Sat.Fmla := otherRefs_8130_8195.map otherInterpret

theorem otherMap_8130_8195 : otherRefs_8130_8195.map otherInterpret = otherModel_8130_8195 := rfl

theorem otherEq_8130_8195 : otherModel_8130_8195 = ThirteenPhaseSAT.other_refutation.node_8130_8195 := by
  rfl

def otherRefs_8065_8195 : List (ClauseReference 130) := otherRefs_8065_8130 ++ otherRefs_8130_8195

def otherModel_8065_8195 : Sat.Fmla := otherModel_8065_8130 ++ otherModel_8130_8195

theorem otherMap_8065_8195 : otherRefs_8065_8195.map otherInterpret = otherModel_8065_8195 := by
  change (otherRefs_8065_8130 ++ otherRefs_8130_8195).map otherInterpret = otherModel_8065_8130 ++ otherModel_8130_8195
  rw [List.map_append, otherMap_8065_8130, otherMap_8130_8195]

theorem otherEq_8065_8195 : otherModel_8065_8195 = ThirteenPhaseSAT.other_refutation.node_8065_8195 := by
  change otherModel_8065_8130 ++ otherModel_8130_8195 =
    ThirteenPhaseSAT.other_refutation.node_8065_8130 ++
      ThirteenPhaseSAT.other_refutation.node_8130_8195
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_8065_8130 otherEq_8130_8195

def otherRefs_8195_8260 : List (ClauseReference 130) := [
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

def otherModel_8195_8260 : Sat.Fmla := otherRefs_8195_8260.map otherInterpret

theorem otherMap_8195_8260 : otherRefs_8195_8260.map otherInterpret = otherModel_8195_8260 := rfl

theorem otherEq_8195_8260 : otherModel_8195_8260 = ThirteenPhaseSAT.other_refutation.node_8195_8260 := by
  rfl

def otherRefs_8260_8326 : List (ClauseReference 130) := [
  .counter 2560,
  .counter 2565,
  .counter 2566,
  .counter 2567,
  .counter 2568,
  .counter 2569,
  .counter 2570,
  .counter 2577,
  .counter 2578,
  .counter 2579,
  .counter 2580,
  .counter 2589,
  .counter 2590,
  .counter 2591,
  .six 0,
  .six 1,
  .six 2,
  .six 3,
  .six 4,
  .six 5,
  .six 6,
  .six 7,
  .six 8,
  .six 9,
  .six 10,
  .six 11,
  .six 12,
  .six 13,
  .six 14,
  .six 15,
  .six 16,
  .six 17,
  .six 18,
  .six 19,
  .six 20,
  .six 21,
  .six 22,
  .six 23,
  .six 24,
  .six 25,
  .six 26,
  .six 27,
  .six 28,
  .six 29,
  .six 30,
  .six 31,
  .six 32,
  .six 33,
  .six 34,
  .six 35,
  .six 36,
  .six 37,
  .six 38,
  .six 39,
  .six 40,
  .six 41,
  .six 42,
  .six 43,
  .six 44,
  .six 45,
  .six 46,
  .six 47,
  .six 48,
  .six 49,
  .six 50,
  .six 51]

def otherModel_8260_8326 : Sat.Fmla := otherRefs_8260_8326.map otherInterpret

theorem otherMap_8260_8326 : otherRefs_8260_8326.map otherInterpret = otherModel_8260_8326 := rfl

theorem otherEq_8260_8326 : otherModel_8260_8326 = ThirteenPhaseSAT.other_refutation.node_8260_8326 := by
  rfl

def otherRefs_8195_8326 : List (ClauseReference 130) := otherRefs_8195_8260 ++ otherRefs_8260_8326

def otherModel_8195_8326 : Sat.Fmla := otherModel_8195_8260 ++ otherModel_8260_8326

theorem otherMap_8195_8326 : otherRefs_8195_8326.map otherInterpret = otherModel_8195_8326 := by
  change (otherRefs_8195_8260 ++ otherRefs_8260_8326).map otherInterpret = otherModel_8195_8260 ++ otherModel_8260_8326
  rw [List.map_append, otherMap_8195_8260, otherMap_8260_8326]

theorem otherEq_8195_8326 : otherModel_8195_8326 = ThirteenPhaseSAT.other_refutation.node_8195_8326 := by
  change otherModel_8195_8260 ++ otherModel_8260_8326 =
    ThirteenPhaseSAT.other_refutation.node_8195_8260 ++
      ThirteenPhaseSAT.other_refutation.node_8260_8326
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_8195_8260 otherEq_8260_8326

def otherRefs_8065_8326 : List (ClauseReference 130) := otherRefs_8065_8195 ++ otherRefs_8195_8326

def otherModel_8065_8326 : Sat.Fmla := otherModel_8065_8195 ++ otherModel_8195_8326

theorem otherMap_8065_8326 : otherRefs_8065_8326.map otherInterpret = otherModel_8065_8326 := by
  change (otherRefs_8065_8195 ++ otherRefs_8195_8326).map otherInterpret = otherModel_8065_8195 ++ otherModel_8195_8326
  rw [List.map_append, otherMap_8065_8195, otherMap_8195_8326]

theorem otherEq_8065_8326 : otherModel_8065_8326 = ThirteenPhaseSAT.other_refutation.node_8065_8326 := by
  change otherModel_8065_8195 ++ otherModel_8195_8326 =
    ThirteenPhaseSAT.other_refutation.node_8065_8195 ++
      ThirteenPhaseSAT.other_refutation.node_8195_8326
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_8065_8195 otherEq_8195_8326

def otherRefs_7805_8326 : List (ClauseReference 130) := otherRefs_7805_8065 ++ otherRefs_8065_8326

def otherModel_7805_8326 : Sat.Fmla := otherModel_7805_8065 ++ otherModel_8065_8326

theorem otherMap_7805_8326 : otherRefs_7805_8326.map otherInterpret = otherModel_7805_8326 := by
  change (otherRefs_7805_8065 ++ otherRefs_8065_8326).map otherInterpret = otherModel_7805_8065 ++ otherModel_8065_8326
  rw [List.map_append, otherMap_7805_8065, otherMap_8065_8326]

theorem otherEq_7805_8326 : otherModel_7805_8326 = ThirteenPhaseSAT.other_refutation.node_7805_8326 := by
  change otherModel_7805_8065 ++ otherModel_8065_8326 =
    ThirteenPhaseSAT.other_refutation.node_7805_8065 ++
      ThirteenPhaseSAT.other_refutation.node_8065_8326
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7805_8065 otherEq_8065_8326

def otherRefs_7285_8326 : List (ClauseReference 130) := otherRefs_7285_7805 ++ otherRefs_7805_8326

def otherModel_7285_8326 : Sat.Fmla := otherModel_7285_7805 ++ otherModel_7805_8326

theorem otherMap_7285_8326 : otherRefs_7285_8326.map otherInterpret = otherModel_7285_8326 := by
  change (otherRefs_7285_7805 ++ otherRefs_7805_8326).map otherInterpret = otherModel_7285_7805 ++ otherModel_7805_8326
  rw [List.map_append, otherMap_7285_7805, otherMap_7805_8326]

theorem otherEq_7285_8326 : otherModel_7285_8326 = ThirteenPhaseSAT.other_refutation.node_7285_8326 := by
  change otherModel_7285_7805 ++ otherModel_7805_8326 =
    ThirteenPhaseSAT.other_refutation.node_7285_7805 ++
      ThirteenPhaseSAT.other_refutation.node_7805_8326
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_7285_7805 otherEq_7805_8326

def otherRefs_6244_8326 : List (ClauseReference 130) := otherRefs_6244_7285 ++ otherRefs_7285_8326

def otherModel_6244_8326 : Sat.Fmla := otherModel_6244_7285 ++ otherModel_7285_8326

theorem otherMap_6244_8326 : otherRefs_6244_8326.map otherInterpret = otherModel_6244_8326 := by
  change (otherRefs_6244_7285 ++ otherRefs_7285_8326).map otherInterpret = otherModel_6244_7285 ++ otherModel_7285_8326
  rw [List.map_append, otherMap_6244_7285, otherMap_7285_8326]

theorem otherEq_6244_8326 : otherModel_6244_8326 = ThirteenPhaseSAT.other_refutation.node_6244_8326 := by
  change otherModel_6244_7285 ++ otherModel_7285_8326 =
    ThirteenPhaseSAT.other_refutation.node_6244_7285 ++
      ThirteenPhaseSAT.other_refutation.node_7285_8326
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_6244_7285 otherEq_7285_8326

def otherRefs_4163_8326 : List (ClauseReference 130) := otherRefs_4163_6244 ++ otherRefs_6244_8326

def otherModel_4163_8326 : Sat.Fmla := otherModel_4163_6244 ++ otherModel_6244_8326

theorem otherMap_4163_8326 : otherRefs_4163_8326.map otherInterpret = otherModel_4163_8326 := by
  change (otherRefs_4163_6244 ++ otherRefs_6244_8326).map otherInterpret = otherModel_4163_6244 ++ otherModel_6244_8326
  rw [List.map_append, otherMap_4163_6244, otherMap_6244_8326]

theorem otherEq_4163_8326 : otherModel_4163_8326 = ThirteenPhaseSAT.other_refutation.node_4163_8326 := by
  change otherModel_4163_6244 ++ otherModel_6244_8326 =
    ThirteenPhaseSAT.other_refutation.node_4163_6244 ++
      ThirteenPhaseSAT.other_refutation.node_6244_8326
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_4163_6244 otherEq_6244_8326

def otherRefs_0_8326 : List (ClauseReference 130) := otherRefs_0_4163 ++ otherRefs_4163_8326

def otherModel_0_8326 : Sat.Fmla := otherModel_0_4163 ++ otherModel_4163_8326

theorem otherMap_0_8326 : otherRefs_0_8326.map otherInterpret = otherModel_0_8326 := by
  change (otherRefs_0_4163 ++ otherRefs_4163_8326).map otherInterpret = otherModel_0_4163 ++ otherModel_4163_8326
  rw [List.map_append, otherMap_0_4163, otherMap_4163_8326]

theorem otherEq_0_8326 : otherModel_0_8326 = ThirteenPhaseSAT.other_refutation.node_0_8326 := by
  change otherModel_0_4163 ++ otherModel_4163_8326 =
    ThirteenPhaseSAT.other_refutation.node_0_4163 ++
      ThirteenPhaseSAT.other_refutation.node_4163_8326
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) otherEq_0_4163 otherEq_4163_8326

def otherInitialReferences : List (ClauseReference 130) := otherRefs_0_8326

def otherModelFormula : Sat.Fmla := otherModel_0_8326

theorem otherInitialReferences_map :
    otherInitialReferences.map otherInterpret = otherModelFormula := otherMap_0_8326

theorem otherModelFormula_eq :
    otherModelFormula = ThirteenPhaseSAT.other_refutation.formula := otherEq_0_8326

#print axioms otherModelFormula_eq

end JSP000404Research.ThirteenPhase
