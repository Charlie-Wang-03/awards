import JSP000404Research.ThirteenPhaseClauseReferences
import JSP000404Research.ThirteenPhaseCounterData
import JSP000404Research.ThirteenPhaseProjectedCertificates
import JSP000404Research.ThirteenPhaseEightRefutation

/-! Exact semantic interpretation of the retained initial CNFs; generated, kernel checked. -/

namespace JSP000404Research.ThirteenPhase

set_option maxRecDepth 262144
set_option maxHeartbeats 0
set_option Elab.async false

def eightInterpret : ClauseReference 52 → Sat.Clause :=
  interpretReference (by decide : 0 < 78) Projected.certificateBatches
    eightRows eightCounterSlots eightCounterInput 6

def eightRefs_0_84 : List (ClauseReference 52) := [
  .projected 0 0,
  .projected 0 1,
  .projected 0 2,
  .projected 0 3,
  .projected 0 4,
  .projected 0 5,
  .projected 0 6,
  .projected 0 7,
  .projected 0 8,
  .projected 0 9,
  .projected 0 10,
  .projected 0 11,
  .projected 0 12,
  .projected 0 13,
  .projected 0 14,
  .projected 0 15,
  .projected 0 16,
  .projected 0 17,
  .projected 0 18,
  .projected 0 19,
  .projected 0 20,
  .projected 0 21,
  .projected 0 22,
  .projected 0 23,
  .projected 0 24,
  .projected 0 25,
  .projected 0 26,
  .projected 0 27,
  .projected 0 28,
  .projected 0 29,
  .projected 0 30,
  .projected 0 31,
  .projected 0 32,
  .projected 0 33,
  .projected 0 34,
  .projected 0 35,
  .projected 0 36,
  .projected 0 37,
  .projected 0 38,
  .projected 0 39,
  .projected 0 40,
  .projected 0 41,
  .projected 0 42,
  .projected 0 43,
  .projected 0 44,
  .projected 0 45,
  .projected 0 46,
  .projected 0 47,
  .projected 0 48,
  .projected 0 49,
  .projected 0 50,
  .projected 0 51,
  .projected 0 52,
  .projected 0 53,
  .projected 0 54,
  .projected 0 55,
  .projected 0 56,
  .projected 0 57,
  .projected 0 58,
  .projected 0 59,
  .projected 0 60,
  .projected 0 61,
  .projected 0 62,
  .projected 0 63,
  .projected 0 64,
  .projected 0 65,
  .projected 0 66,
  .projected 0 67,
  .projected 0 68,
  .projected 0 69,
  .projected 0 70,
  .projected 0 71,
  .projected 0 72,
  .projected 0 73,
  .projected 0 74,
  .projected 0 75,
  .projected 0 76,
  .projected 0 77,
  .projected 0 78,
  .projected 0 79,
  .projected 0 80,
  .projected 0 81,
  .projected 0 82,
  .projected 0 83]

def eightModel_0_84 : Sat.Fmla := eightRefs_0_84.map eightInterpret

theorem eightMap_0_84 : eightRefs_0_84.map eightInterpret = eightModel_0_84 := rfl

theorem eightEq_0_84 : eightModel_0_84 = ThirteenPhaseSAT.eight_refutation.node_0_84 := by
  rfl

def eightRefs_84_168 : List (ClauseReference 52) := [
  .projected 0 84,
  .projected 0 85,
  .projected 0 86,
  .projected 0 87,
  .projected 0 88,
  .projected 0 89,
  .projected 0 90,
  .projected 0 91,
  .projected 0 92,
  .projected 0 93,
  .projected 0 94,
  .projected 0 95,
  .projected 0 96,
  .projected 0 97,
  .projected 0 98,
  .projected 0 99,
  .projected 0 100,
  .projected 0 101,
  .projected 0 102,
  .projected 0 103,
  .projected 0 104,
  .projected 0 105,
  .projected 0 106,
  .projected 0 107,
  .projected 0 108,
  .projected 0 109,
  .projected 0 110,
  .projected 0 111,
  .projected 0 112,
  .projected 0 113,
  .projected 0 114,
  .projected 0 115,
  .projected 0 116,
  .projected 0 117,
  .projected 0 118,
  .projected 0 119,
  .projected 0 120,
  .projected 0 121,
  .projected 0 122,
  .projected 0 123,
  .projected 0 124,
  .projected 0 125,
  .projected 0 126,
  .projected 0 127,
  .projected 1 0,
  .projected 1 1,
  .projected 1 2,
  .projected 1 3,
  .projected 1 4,
  .projected 1 5,
  .projected 1 6,
  .projected 1 7,
  .projected 1 8,
  .projected 1 9,
  .projected 1 10,
  .projected 1 11,
  .projected 1 12,
  .projected 1 13,
  .projected 1 14,
  .projected 1 15,
  .projected 1 16,
  .projected 1 17,
  .projected 1 18,
  .projected 1 19,
  .projected 1 20,
  .projected 1 21,
  .projected 1 22,
  .projected 1 23,
  .projected 1 24,
  .projected 1 25,
  .projected 1 26,
  .projected 1 27,
  .projected 1 28,
  .projected 1 29,
  .projected 1 30,
  .projected 1 31,
  .projected 1 32,
  .projected 1 33,
  .projected 1 34,
  .projected 1 35,
  .projected 1 36,
  .projected 1 37,
  .projected 1 38,
  .projected 1 39]

def eightModel_84_168 : Sat.Fmla := eightRefs_84_168.map eightInterpret

theorem eightMap_84_168 : eightRefs_84_168.map eightInterpret = eightModel_84_168 := rfl

theorem eightEq_84_168 : eightModel_84_168 = ThirteenPhaseSAT.eight_refutation.node_84_168 := by
  rfl

def eightRefs_0_168 : List (ClauseReference 52) := eightRefs_0_84 ++ eightRefs_84_168

def eightModel_0_168 : Sat.Fmla := eightModel_0_84 ++ eightModel_84_168

theorem eightMap_0_168 : eightRefs_0_168.map eightInterpret = eightModel_0_168 := by
  change (eightRefs_0_84 ++ eightRefs_84_168).map eightInterpret = eightModel_0_84 ++ eightModel_84_168
  rw [List.map_append, eightMap_0_84, eightMap_84_168]

theorem eightEq_0_168 : eightModel_0_168 = ThirteenPhaseSAT.eight_refutation.node_0_168 := by
  change eightModel_0_84 ++ eightModel_84_168 =
    ThirteenPhaseSAT.eight_refutation.node_0_84 ++
      ThirteenPhaseSAT.eight_refutation.node_84_168
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_0_84 eightEq_84_168

def eightRefs_168_252 : List (ClauseReference 52) := [
  .projected 1 40,
  .projected 1 41,
  .projected 1 42,
  .projected 1 43,
  .projected 1 44,
  .projected 1 45,
  .projected 1 46,
  .projected 1 47,
  .projected 1 48,
  .projected 1 49,
  .projected 1 50,
  .projected 1 51,
  .projected 1 52,
  .projected 1 53,
  .projected 1 54,
  .projected 1 55,
  .projected 1 56,
  .projected 1 57,
  .projected 1 58,
  .projected 1 59,
  .projected 1 60,
  .projected 1 61,
  .projected 1 62,
  .projected 1 63,
  .projected 1 64,
  .projected 1 65,
  .projected 1 66,
  .projected 1 67,
  .projected 1 68,
  .projected 1 69,
  .projected 1 70,
  .projected 1 71,
  .projected 1 72,
  .projected 1 73,
  .projected 1 74,
  .projected 1 75,
  .projected 1 76,
  .projected 1 77,
  .projected 1 78,
  .projected 1 79,
  .projected 1 80,
  .projected 1 81,
  .projected 1 82,
  .projected 1 83,
  .projected 1 84,
  .projected 1 85,
  .projected 1 86,
  .projected 1 87,
  .projected 1 88,
  .projected 1 89,
  .projected 1 90,
  .projected 1 91,
  .projected 1 92,
  .projected 1 93,
  .projected 1 94,
  .projected 1 95,
  .projected 1 96,
  .projected 1 97,
  .projected 1 98,
  .projected 1 99,
  .projected 1 100,
  .projected 1 101,
  .projected 1 102,
  .projected 1 103,
  .projected 1 104,
  .projected 1 105,
  .projected 1 106,
  .projected 1 107,
  .projected 1 108,
  .projected 1 109,
  .projected 1 110,
  .projected 1 111,
  .projected 1 112,
  .projected 1 113,
  .projected 1 114,
  .projected 1 115,
  .projected 1 116,
  .projected 1 117,
  .projected 1 118,
  .projected 1 119,
  .projected 1 120,
  .projected 1 121,
  .projected 1 122,
  .projected 1 123]

def eightModel_168_252 : Sat.Fmla := eightRefs_168_252.map eightInterpret

theorem eightMap_168_252 : eightRefs_168_252.map eightInterpret = eightModel_168_252 := rfl

theorem eightEq_168_252 : eightModel_168_252 = ThirteenPhaseSAT.eight_refutation.node_168_252 := by
  rfl

def eightRefs_252_336 : List (ClauseReference 52) := [
  .projected 1 124,
  .projected 1 125,
  .projected 1 126,
  .projected 1 127,
  .projected 2 0,
  .projected 2 1,
  .projected 2 2,
  .projected 2 3,
  .projected 2 4,
  .projected 2 5,
  .projected 2 6,
  .projected 2 7,
  .projected 2 8,
  .projected 2 9,
  .projected 2 10,
  .projected 2 11,
  .projected 2 12,
  .projected 2 13,
  .projected 2 14,
  .projected 2 15,
  .projected 2 16,
  .projected 2 17,
  .projected 2 18,
  .projected 2 19,
  .projected 2 20,
  .projected 2 21,
  .projected 2 22,
  .projected 2 23,
  .projected 2 24,
  .projected 2 25,
  .projected 2 26,
  .projected 2 27,
  .projected 2 28,
  .projected 2 29,
  .projected 2 30,
  .projected 2 31,
  .projected 2 32,
  .projected 2 33,
  .projected 2 34,
  .projected 2 35,
  .projected 2 36,
  .projected 2 37,
  .projected 2 38,
  .projected 2 39,
  .projected 2 40,
  .projected 2 41,
  .projected 2 42,
  .projected 2 43,
  .projected 2 44,
  .projected 2 45,
  .projected 2 46,
  .projected 2 47,
  .projected 2 48,
  .projected 2 49,
  .projected 2 50,
  .projected 2 51,
  .projected 2 52,
  .projected 2 53,
  .projected 2 54,
  .projected 2 55,
  .projected 2 56,
  .projected 2 57,
  .projected 2 58,
  .projected 2 59,
  .projected 2 60,
  .projected 2 61,
  .projected 2 62,
  .projected 2 63,
  .projected 2 64,
  .projected 2 65,
  .projected 2 66,
  .projected 2 67,
  .projected 2 68,
  .projected 2 69,
  .projected 2 70,
  .projected 2 71,
  .projected 2 72,
  .projected 2 73,
  .projected 2 74,
  .projected 2 75,
  .projected 2 76,
  .projected 2 77,
  .projected 2 78,
  .projected 2 79]

def eightModel_252_336 : Sat.Fmla := eightRefs_252_336.map eightInterpret

theorem eightMap_252_336 : eightRefs_252_336.map eightInterpret = eightModel_252_336 := rfl

theorem eightEq_252_336 : eightModel_252_336 = ThirteenPhaseSAT.eight_refutation.node_252_336 := by
  rfl

def eightRefs_168_336 : List (ClauseReference 52) := eightRefs_168_252 ++ eightRefs_252_336

def eightModel_168_336 : Sat.Fmla := eightModel_168_252 ++ eightModel_252_336

theorem eightMap_168_336 : eightRefs_168_336.map eightInterpret = eightModel_168_336 := by
  change (eightRefs_168_252 ++ eightRefs_252_336).map eightInterpret = eightModel_168_252 ++ eightModel_252_336
  rw [List.map_append, eightMap_168_252, eightMap_252_336]

theorem eightEq_168_336 : eightModel_168_336 = ThirteenPhaseSAT.eight_refutation.node_168_336 := by
  change eightModel_168_252 ++ eightModel_252_336 =
    ThirteenPhaseSAT.eight_refutation.node_168_252 ++
      ThirteenPhaseSAT.eight_refutation.node_252_336
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_168_252 eightEq_252_336

def eightRefs_0_336 : List (ClauseReference 52) := eightRefs_0_168 ++ eightRefs_168_336

def eightModel_0_336 : Sat.Fmla := eightModel_0_168 ++ eightModel_168_336

theorem eightMap_0_336 : eightRefs_0_336.map eightInterpret = eightModel_0_336 := by
  change (eightRefs_0_168 ++ eightRefs_168_336).map eightInterpret = eightModel_0_168 ++ eightModel_168_336
  rw [List.map_append, eightMap_0_168, eightMap_168_336]

theorem eightEq_0_336 : eightModel_0_336 = ThirteenPhaseSAT.eight_refutation.node_0_336 := by
  change eightModel_0_168 ++ eightModel_168_336 =
    ThirteenPhaseSAT.eight_refutation.node_0_168 ++
      ThirteenPhaseSAT.eight_refutation.node_168_336
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_0_168 eightEq_168_336

def eightRefs_336_420 : List (ClauseReference 52) := [
  .projected 2 80,
  .projected 2 81,
  .projected 2 82,
  .projected 2 83,
  .projected 2 84,
  .projected 2 85,
  .projected 2 86,
  .projected 2 87,
  .projected 2 88,
  .projected 2 89,
  .projected 2 90,
  .projected 2 91,
  .projected 2 92,
  .projected 2 93,
  .projected 2 94,
  .projected 2 95,
  .projected 2 96,
  .projected 2 97,
  .projected 2 98,
  .projected 2 99,
  .projected 2 100,
  .projected 2 101,
  .projected 2 102,
  .projected 2 103,
  .projected 2 104,
  .projected 2 105,
  .projected 2 106,
  .projected 2 107,
  .projected 2 108,
  .projected 2 109,
  .projected 2 110,
  .projected 2 111,
  .projected 2 112,
  .projected 2 113,
  .projected 2 114,
  .projected 2 115,
  .projected 2 116,
  .projected 2 117,
  .projected 2 118,
  .projected 2 119,
  .projected 2 120,
  .projected 2 121,
  .projected 2 122,
  .projected 2 123,
  .projected 2 124,
  .projected 2 125,
  .projected 2 126,
  .projected 2 127,
  .projected 3 0,
  .projected 3 1,
  .projected 3 2,
  .projected 3 3,
  .projected 3 4,
  .projected 3 5,
  .projected 3 6,
  .projected 3 7,
  .projected 3 8,
  .projected 3 9,
  .projected 3 10,
  .projected 3 11,
  .projected 3 12,
  .projected 3 13,
  .projected 3 14,
  .projected 3 15,
  .projected 3 16,
  .projected 3 17,
  .projected 3 18,
  .projected 3 19,
  .projected 3 20,
  .projected 3 21,
  .projected 3 22,
  .projected 3 23,
  .projected 3 24,
  .projected 3 25,
  .projected 3 26,
  .projected 3 27,
  .projected 3 28,
  .projected 3 29,
  .projected 3 30,
  .projected 3 31,
  .projected 3 32,
  .projected 3 33,
  .projected 3 34,
  .projected 3 35]

def eightModel_336_420 : Sat.Fmla := eightRefs_336_420.map eightInterpret

theorem eightMap_336_420 : eightRefs_336_420.map eightInterpret = eightModel_336_420 := rfl

theorem eightEq_336_420 : eightModel_336_420 = ThirteenPhaseSAT.eight_refutation.node_336_420 := by
  rfl

def eightRefs_420_504 : List (ClauseReference 52) := [
  .projected 3 36,
  .projected 3 37,
  .projected 3 38,
  .projected 3 39,
  .projected 3 40,
  .projected 3 41,
  .projected 3 42,
  .projected 3 43,
  .projected 3 44,
  .projected 3 45,
  .projected 3 46,
  .projected 3 47,
  .projected 3 48,
  .projected 3 49,
  .projected 3 50,
  .projected 3 51,
  .projected 3 52,
  .projected 3 53,
  .projected 3 54,
  .projected 3 55,
  .projected 3 56,
  .projected 3 57,
  .projected 3 58,
  .projected 3 59,
  .projected 3 60,
  .projected 3 61,
  .projected 3 62,
  .projected 3 63,
  .projected 3 64,
  .projected 3 65,
  .projected 3 66,
  .projected 3 67,
  .projected 3 68,
  .projected 3 69,
  .projected 3 70,
  .projected 3 71,
  .projected 3 72,
  .projected 3 73,
  .projected 3 74,
  .projected 3 75,
  .projected 3 76,
  .projected 3 77,
  .projected 3 78,
  .projected 3 79,
  .projected 3 80,
  .projected 3 81,
  .projected 3 82,
  .projected 3 83,
  .projected 3 84,
  .projected 3 85,
  .projected 3 86,
  .projected 3 87,
  .projected 3 88,
  .projected 3 89,
  .projected 3 90,
  .projected 3 91,
  .projected 3 92,
  .projected 3 93,
  .projected 3 94,
  .projected 3 95,
  .projected 3 96,
  .projected 3 97,
  .projected 3 98,
  .projected 3 99,
  .projected 3 100,
  .projected 3 101,
  .projected 3 102,
  .projected 3 103,
  .projected 3 104,
  .projected 3 105,
  .projected 3 106,
  .projected 3 107,
  .projected 3 108,
  .projected 3 109,
  .projected 3 110,
  .projected 3 111,
  .projected 3 112,
  .projected 3 113,
  .projected 3 114,
  .projected 3 115,
  .projected 3 116,
  .projected 3 117,
  .projected 3 118,
  .projected 3 119]

def eightModel_420_504 : Sat.Fmla := eightRefs_420_504.map eightInterpret

theorem eightMap_420_504 : eightRefs_420_504.map eightInterpret = eightModel_420_504 := rfl

theorem eightEq_420_504 : eightModel_420_504 = ThirteenPhaseSAT.eight_refutation.node_420_504 := by
  rfl

def eightRefs_336_504 : List (ClauseReference 52) := eightRefs_336_420 ++ eightRefs_420_504

def eightModel_336_504 : Sat.Fmla := eightModel_336_420 ++ eightModel_420_504

theorem eightMap_336_504 : eightRefs_336_504.map eightInterpret = eightModel_336_504 := by
  change (eightRefs_336_420 ++ eightRefs_420_504).map eightInterpret = eightModel_336_420 ++ eightModel_420_504
  rw [List.map_append, eightMap_336_420, eightMap_420_504]

theorem eightEq_336_504 : eightModel_336_504 = ThirteenPhaseSAT.eight_refutation.node_336_504 := by
  change eightModel_336_420 ++ eightModel_420_504 =
    ThirteenPhaseSAT.eight_refutation.node_336_420 ++
      ThirteenPhaseSAT.eight_refutation.node_420_504
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_336_420 eightEq_420_504

def eightRefs_504_588 : List (ClauseReference 52) := [
  .projected 3 120,
  .projected 3 121,
  .projected 3 122,
  .projected 3 123,
  .projected 3 124,
  .projected 3 125,
  .projected 3 126,
  .projected 3 127,
  .projected 4 0,
  .projected 4 1,
  .projected 4 2,
  .projected 4 3,
  .projected 4 4,
  .projected 4 5,
  .projected 4 6,
  .projected 4 7,
  .projected 4 8,
  .projected 4 9,
  .projected 4 10,
  .projected 4 11,
  .projected 4 12,
  .projected 4 13,
  .projected 4 14,
  .projected 4 15,
  .projected 4 16,
  .projected 4 17,
  .projected 4 18,
  .projected 4 19,
  .projected 4 20,
  .projected 4 21,
  .projected 4 22,
  .projected 4 23,
  .projected 4 24,
  .projected 4 25,
  .projected 4 26,
  .projected 4 27,
  .projected 4 28,
  .projected 4 29,
  .projected 4 30,
  .projected 4 31,
  .projected 4 32,
  .projected 4 33,
  .projected 4 34,
  .projected 4 35,
  .projected 4 36,
  .projected 4 37,
  .projected 4 38,
  .projected 4 39,
  .projected 4 40,
  .projected 4 41,
  .projected 4 42,
  .projected 4 43,
  .projected 4 44,
  .projected 4 45,
  .projected 4 46,
  .projected 4 47,
  .projected 4 48,
  .projected 4 49,
  .projected 4 50,
  .projected 4 51,
  .projected 4 52,
  .projected 4 53,
  .projected 4 54,
  .projected 4 55,
  .projected 4 56,
  .projected 4 57,
  .projected 4 58,
  .projected 4 59,
  .projected 4 60,
  .projected 4 61,
  .projected 4 62,
  .projected 4 63,
  .projected 4 64,
  .projected 4 65,
  .projected 4 66,
  .projected 4 67,
  .projected 4 68,
  .projected 4 69,
  .projected 4 70,
  .projected 4 71,
  .projected 4 72,
  .projected 4 73,
  .projected 4 74,
  .projected 4 75]

def eightModel_504_588 : Sat.Fmla := eightRefs_504_588.map eightInterpret

theorem eightMap_504_588 : eightRefs_504_588.map eightInterpret = eightModel_504_588 := rfl

theorem eightEq_504_588 : eightModel_504_588 = ThirteenPhaseSAT.eight_refutation.node_504_588 := by
  rfl

def eightRefs_588_672 : List (ClauseReference 52) := [
  .projected 4 76,
  .projected 4 77,
  .projected 4 78,
  .projected 4 79,
  .projected 4 80,
  .projected 4 81,
  .projected 4 82,
  .projected 4 83,
  .projected 4 84,
  .projected 4 85,
  .projected 4 86,
  .projected 4 87,
  .projected 4 88,
  .projected 4 89,
  .projected 4 90,
  .projected 4 91,
  .projected 4 92,
  .projected 4 93,
  .projected 4 94,
  .projected 4 95,
  .projected 4 96,
  .projected 4 97,
  .projected 4 98,
  .projected 4 99,
  .projected 4 100,
  .projected 4 101,
  .projected 4 102,
  .projected 4 103,
  .projected 4 104,
  .projected 4 105,
  .projected 4 106,
  .projected 4 107,
  .projected 4 108,
  .projected 4 109,
  .projected 4 110,
  .projected 4 111,
  .projected 4 112,
  .projected 4 113,
  .projected 4 114,
  .projected 4 115,
  .projected 4 116,
  .projected 4 117,
  .projected 4 118,
  .projected 4 119,
  .projected 4 120,
  .projected 4 121,
  .projected 4 122,
  .projected 4 123,
  .projected 4 124,
  .projected 4 125,
  .projected 4 126,
  .projected 4 127,
  .projected 5 0,
  .projected 5 1,
  .projected 5 2,
  .projected 5 3,
  .projected 5 4,
  .projected 5 5,
  .projected 5 6,
  .projected 5 7,
  .projected 5 8,
  .projected 5 9,
  .projected 5 10,
  .projected 5 11,
  .projected 5 12,
  .projected 5 13,
  .projected 5 14,
  .projected 5 15,
  .projected 5 16,
  .projected 5 17,
  .projected 5 18,
  .projected 5 19,
  .projected 5 20,
  .projected 5 21,
  .projected 5 22,
  .projected 5 23,
  .projected 5 24,
  .projected 5 25,
  .projected 5 26,
  .projected 5 27,
  .projected 5 28,
  .projected 5 29,
  .projected 5 30,
  .projected 5 31]

def eightModel_588_672 : Sat.Fmla := eightRefs_588_672.map eightInterpret

theorem eightMap_588_672 : eightRefs_588_672.map eightInterpret = eightModel_588_672 := rfl

theorem eightEq_588_672 : eightModel_588_672 = ThirteenPhaseSAT.eight_refutation.node_588_672 := by
  rfl

def eightRefs_504_672 : List (ClauseReference 52) := eightRefs_504_588 ++ eightRefs_588_672

def eightModel_504_672 : Sat.Fmla := eightModel_504_588 ++ eightModel_588_672

theorem eightMap_504_672 : eightRefs_504_672.map eightInterpret = eightModel_504_672 := by
  change (eightRefs_504_588 ++ eightRefs_588_672).map eightInterpret = eightModel_504_588 ++ eightModel_588_672
  rw [List.map_append, eightMap_504_588, eightMap_588_672]

theorem eightEq_504_672 : eightModel_504_672 = ThirteenPhaseSAT.eight_refutation.node_504_672 := by
  change eightModel_504_588 ++ eightModel_588_672 =
    ThirteenPhaseSAT.eight_refutation.node_504_588 ++
      ThirteenPhaseSAT.eight_refutation.node_588_672
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_504_588 eightEq_588_672

def eightRefs_336_672 : List (ClauseReference 52) := eightRefs_336_504 ++ eightRefs_504_672

def eightModel_336_672 : Sat.Fmla := eightModel_336_504 ++ eightModel_504_672

theorem eightMap_336_672 : eightRefs_336_672.map eightInterpret = eightModel_336_672 := by
  change (eightRefs_336_504 ++ eightRefs_504_672).map eightInterpret = eightModel_336_504 ++ eightModel_504_672
  rw [List.map_append, eightMap_336_504, eightMap_504_672]

theorem eightEq_336_672 : eightModel_336_672 = ThirteenPhaseSAT.eight_refutation.node_336_672 := by
  change eightModel_336_504 ++ eightModel_504_672 =
    ThirteenPhaseSAT.eight_refutation.node_336_504 ++
      ThirteenPhaseSAT.eight_refutation.node_504_672
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_336_504 eightEq_504_672

def eightRefs_0_672 : List (ClauseReference 52) := eightRefs_0_336 ++ eightRefs_336_672

def eightModel_0_672 : Sat.Fmla := eightModel_0_336 ++ eightModel_336_672

theorem eightMap_0_672 : eightRefs_0_672.map eightInterpret = eightModel_0_672 := by
  change (eightRefs_0_336 ++ eightRefs_336_672).map eightInterpret = eightModel_0_336 ++ eightModel_336_672
  rw [List.map_append, eightMap_0_336, eightMap_336_672]

theorem eightEq_0_672 : eightModel_0_672 = ThirteenPhaseSAT.eight_refutation.node_0_672 := by
  change eightModel_0_336 ++ eightModel_336_672 =
    ThirteenPhaseSAT.eight_refutation.node_0_336 ++
      ThirteenPhaseSAT.eight_refutation.node_336_672
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_0_336 eightEq_336_672

def eightRefs_672_756 : List (ClauseReference 52) := [
  .projected 5 32,
  .projected 5 33,
  .projected 5 34,
  .projected 5 35,
  .projected 5 36,
  .projected 5 37,
  .projected 5 38,
  .projected 5 39,
  .projected 5 40,
  .projected 5 41,
  .projected 5 42,
  .projected 5 43,
  .projected 5 44,
  .projected 5 45,
  .projected 5 46,
  .projected 5 47,
  .projected 5 48,
  .projected 5 49,
  .projected 5 50,
  .projected 5 51,
  .projected 5 52,
  .projected 5 53,
  .projected 5 54,
  .projected 5 55,
  .projected 5 56,
  .projected 5 57,
  .projected 5 58,
  .projected 5 59,
  .projected 5 60,
  .projected 5 61,
  .projected 5 62,
  .projected 5 63,
  .projected 5 64,
  .projected 5 65,
  .projected 5 66,
  .projected 5 67,
  .projected 5 68,
  .projected 5 69,
  .projected 5 70,
  .projected 5 71,
  .projected 5 72,
  .projected 5 73,
  .projected 5 74,
  .projected 5 75,
  .projected 5 76,
  .projected 5 77,
  .projected 5 78,
  .projected 5 79,
  .projected 5 80,
  .projected 5 81,
  .projected 5 82,
  .projected 5 83,
  .projected 5 84,
  .projected 5 85,
  .projected 5 86,
  .projected 5 87,
  .projected 5 88,
  .projected 5 89,
  .projected 5 90,
  .projected 5 91,
  .projected 5 92,
  .projected 5 93,
  .projected 5 94,
  .projected 5 95,
  .projected 5 96,
  .projected 5 97,
  .projected 5 98,
  .projected 5 99,
  .projected 5 100,
  .projected 5 101,
  .projected 5 102,
  .projected 5 103,
  .projected 5 104,
  .projected 5 105,
  .projected 5 106,
  .projected 5 107,
  .projected 5 108,
  .projected 5 109,
  .projected 5 110,
  .projected 5 111,
  .projected 5 112,
  .projected 5 113,
  .projected 5 114,
  .projected 5 115]

def eightModel_672_756 : Sat.Fmla := eightRefs_672_756.map eightInterpret

theorem eightMap_672_756 : eightRefs_672_756.map eightInterpret = eightModel_672_756 := rfl

theorem eightEq_672_756 : eightModel_672_756 = ThirteenPhaseSAT.eight_refutation.node_672_756 := by
  rfl

def eightRefs_756_840 : List (ClauseReference 52) := [
  .projected 5 116,
  .projected 5 117,
  .projected 5 118,
  .projected 5 119,
  .projected 5 120,
  .projected 5 121,
  .projected 5 122,
  .projected 5 123,
  .projected 5 124,
  .projected 5 125,
  .projected 5 126,
  .projected 5 127,
  .projected 6 0,
  .projected 6 1,
  .projected 6 2,
  .projected 6 3,
  .projected 6 4,
  .projected 6 5,
  .projected 6 6,
  .projected 6 7,
  .projected 6 8,
  .projected 6 9,
  .projected 6 10,
  .projected 6 11,
  .projected 6 12,
  .projected 6 13,
  .projected 6 14,
  .projected 6 15,
  .projected 6 16,
  .projected 6 17,
  .projected 6 18,
  .projected 6 19,
  .projected 6 20,
  .projected 6 21,
  .projected 6 22,
  .projected 6 23,
  .projected 6 24,
  .projected 6 25,
  .projected 6 26,
  .projected 6 27,
  .projected 6 28,
  .projected 6 29,
  .projected 6 30,
  .projected 6 31,
  .projected 6 32,
  .projected 6 33,
  .projected 6 34,
  .projected 6 35,
  .projected 6 36,
  .projected 6 37,
  .projected 6 38,
  .projected 6 39,
  .projected 6 40,
  .projected 6 41,
  .projected 6 42,
  .projected 6 43,
  .projected 6 44,
  .projected 6 45,
  .projected 6 46,
  .projected 6 47,
  .projected 6 48,
  .projected 6 49,
  .projected 6 50,
  .projected 6 51,
  .projected 6 52,
  .projected 6 53,
  .projected 6 54,
  .projected 6 55,
  .projected 6 56,
  .projected 6 57,
  .projected 6 58,
  .projected 6 59,
  .projected 6 60,
  .projected 6 61,
  .projected 6 62,
  .projected 6 63,
  .projected 6 64,
  .projected 6 65,
  .projected 6 66,
  .projected 6 67,
  .projected 6 68,
  .projected 6 69,
  .projected 6 70,
  .projected 6 71]

def eightModel_756_840 : Sat.Fmla := eightRefs_756_840.map eightInterpret

theorem eightMap_756_840 : eightRefs_756_840.map eightInterpret = eightModel_756_840 := rfl

theorem eightEq_756_840 : eightModel_756_840 = ThirteenPhaseSAT.eight_refutation.node_756_840 := by
  rfl

def eightRefs_672_840 : List (ClauseReference 52) := eightRefs_672_756 ++ eightRefs_756_840

def eightModel_672_840 : Sat.Fmla := eightModel_672_756 ++ eightModel_756_840

theorem eightMap_672_840 : eightRefs_672_840.map eightInterpret = eightModel_672_840 := by
  change (eightRefs_672_756 ++ eightRefs_756_840).map eightInterpret = eightModel_672_756 ++ eightModel_756_840
  rw [List.map_append, eightMap_672_756, eightMap_756_840]

theorem eightEq_672_840 : eightModel_672_840 = ThirteenPhaseSAT.eight_refutation.node_672_840 := by
  change eightModel_672_756 ++ eightModel_756_840 =
    ThirteenPhaseSAT.eight_refutation.node_672_756 ++
      ThirteenPhaseSAT.eight_refutation.node_756_840
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_672_756 eightEq_756_840

def eightRefs_840_924 : List (ClauseReference 52) := [
  .projected 6 72,
  .projected 6 73,
  .projected 6 74,
  .projected 6 75,
  .projected 6 76,
  .projected 6 77,
  .projected 6 78,
  .projected 6 79,
  .projected 6 80,
  .projected 6 81,
  .projected 6 82,
  .projected 6 83,
  .projected 6 84,
  .projected 6 85,
  .projected 6 86,
  .projected 6 87,
  .projected 6 88,
  .projected 6 89,
  .projected 6 90,
  .projected 6 91,
  .projected 6 92,
  .projected 6 93,
  .projected 6 94,
  .projected 6 95,
  .projected 6 96,
  .projected 6 97,
  .projected 6 98,
  .projected 6 99,
  .projected 6 100,
  .projected 6 101,
  .projected 6 102,
  .projected 6 103,
  .projected 6 104,
  .projected 6 105,
  .projected 6 106,
  .projected 6 107,
  .projected 6 108,
  .projected 6 109,
  .projected 6 110,
  .projected 6 111,
  .projected 6 112,
  .projected 6 113,
  .projected 6 114,
  .projected 6 115,
  .projected 6 116,
  .projected 6 117,
  .projected 6 118,
  .projected 6 119,
  .projected 6 120,
  .projected 6 121,
  .projected 6 122,
  .projected 6 123,
  .projected 6 124,
  .projected 6 125,
  .projected 6 126,
  .projected 6 127,
  .projected 7 0,
  .projected 7 1,
  .projected 7 2,
  .projected 7 3,
  .projected 7 4,
  .projected 7 5,
  .projected 7 6,
  .projected 7 7,
  .projected 7 8,
  .projected 7 9,
  .projected 7 10,
  .projected 7 11,
  .projected 7 12,
  .projected 7 13,
  .projected 7 14,
  .projected 7 15,
  .projected 7 16,
  .projected 7 17,
  .projected 7 18,
  .projected 7 19,
  .projected 7 20,
  .projected 7 21,
  .projected 7 22,
  .projected 7 23,
  .projected 7 24,
  .projected 7 25,
  .projected 7 26,
  .projected 7 27]

def eightModel_840_924 : Sat.Fmla := eightRefs_840_924.map eightInterpret

theorem eightMap_840_924 : eightRefs_840_924.map eightInterpret = eightModel_840_924 := rfl

theorem eightEq_840_924 : eightModel_840_924 = ThirteenPhaseSAT.eight_refutation.node_840_924 := by
  rfl

def eightRefs_924_1008 : List (ClauseReference 52) := [
  .projected 7 28,
  .projected 7 29,
  .projected 7 30,
  .projected 7 31,
  .projected 7 32,
  .projected 7 33,
  .projected 7 34,
  .projected 7 35,
  .projected 7 36,
  .projected 7 37,
  .projected 7 38,
  .projected 7 39,
  .projected 7 40,
  .projected 7 41,
  .projected 7 42,
  .projected 7 43,
  .projected 7 44,
  .projected 7 45,
  .projected 7 46,
  .projected 7 47,
  .projected 7 48,
  .projected 7 49,
  .projected 7 50,
  .projected 7 51,
  .projected 7 52,
  .projected 7 53,
  .projected 7 54,
  .projected 7 55,
  .projected 7 56,
  .projected 7 57,
  .projected 7 58,
  .projected 7 59,
  .projected 7 60,
  .projected 7 61,
  .projected 7 62,
  .projected 7 63,
  .projected 7 64,
  .projected 7 65,
  .projected 7 66,
  .projected 7 67,
  .projected 7 68,
  .projected 7 69,
  .projected 7 70,
  .projected 7 71,
  .projected 7 72,
  .projected 7 73,
  .projected 7 74,
  .projected 7 75,
  .projected 7 76,
  .projected 7 77,
  .projected 7 78,
  .projected 7 79,
  .projected 7 80,
  .projected 7 81,
  .projected 7 82,
  .projected 7 83,
  .projected 7 84,
  .projected 7 85,
  .projected 7 86,
  .projected 7 87,
  .projected 7 88,
  .projected 7 89,
  .projected 7 90,
  .projected 7 91,
  .projected 7 92,
  .projected 7 93,
  .projected 7 94,
  .projected 7 95,
  .projected 7 96,
  .projected 7 97,
  .projected 7 98,
  .projected 7 99,
  .projected 7 100,
  .projected 7 101,
  .projected 7 102,
  .projected 7 103,
  .projected 7 104,
  .projected 7 105,
  .projected 7 106,
  .projected 7 107,
  .projected 7 108,
  .projected 7 109,
  .projected 7 110,
  .projected 7 111]

def eightModel_924_1008 : Sat.Fmla := eightRefs_924_1008.map eightInterpret

theorem eightMap_924_1008 : eightRefs_924_1008.map eightInterpret = eightModel_924_1008 := rfl

theorem eightEq_924_1008 : eightModel_924_1008 = ThirteenPhaseSAT.eight_refutation.node_924_1008 := by
  rfl

def eightRefs_840_1008 : List (ClauseReference 52) := eightRefs_840_924 ++ eightRefs_924_1008

def eightModel_840_1008 : Sat.Fmla := eightModel_840_924 ++ eightModel_924_1008

theorem eightMap_840_1008 : eightRefs_840_1008.map eightInterpret = eightModel_840_1008 := by
  change (eightRefs_840_924 ++ eightRefs_924_1008).map eightInterpret = eightModel_840_924 ++ eightModel_924_1008
  rw [List.map_append, eightMap_840_924, eightMap_924_1008]

theorem eightEq_840_1008 : eightModel_840_1008 = ThirteenPhaseSAT.eight_refutation.node_840_1008 := by
  change eightModel_840_924 ++ eightModel_924_1008 =
    ThirteenPhaseSAT.eight_refutation.node_840_924 ++
      ThirteenPhaseSAT.eight_refutation.node_924_1008
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_840_924 eightEq_924_1008

def eightRefs_672_1008 : List (ClauseReference 52) := eightRefs_672_840 ++ eightRefs_840_1008

def eightModel_672_1008 : Sat.Fmla := eightModel_672_840 ++ eightModel_840_1008

theorem eightMap_672_1008 : eightRefs_672_1008.map eightInterpret = eightModel_672_1008 := by
  change (eightRefs_672_840 ++ eightRefs_840_1008).map eightInterpret = eightModel_672_840 ++ eightModel_840_1008
  rw [List.map_append, eightMap_672_840, eightMap_840_1008]

theorem eightEq_672_1008 : eightModel_672_1008 = ThirteenPhaseSAT.eight_refutation.node_672_1008 := by
  change eightModel_672_840 ++ eightModel_840_1008 =
    ThirteenPhaseSAT.eight_refutation.node_672_840 ++
      ThirteenPhaseSAT.eight_refutation.node_840_1008
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_672_840 eightEq_840_1008

def eightRefs_1008_1092 : List (ClauseReference 52) := [
  .projected 7 112,
  .projected 7 113,
  .projected 7 114,
  .projected 7 115,
  .projected 7 116,
  .projected 7 117,
  .projected 7 118,
  .projected 7 119,
  .projected 7 120,
  .projected 7 121,
  .projected 7 122,
  .projected 7 123,
  .projected 7 124,
  .projected 7 125,
  .projected 7 126,
  .projected 7 127,
  .projected 8 0,
  .projected 8 1,
  .projected 8 2,
  .projected 8 3,
  .projected 8 4,
  .projected 8 5,
  .projected 8 6,
  .projected 8 7,
  .projected 8 8,
  .projected 8 9,
  .projected 8 10,
  .projected 8 11,
  .projected 8 12,
  .projected 8 13,
  .projected 8 14,
  .projected 8 15,
  .projected 8 16,
  .projected 8 17,
  .projected 8 18,
  .projected 8 19,
  .projected 8 20,
  .projected 8 21,
  .projected 8 22,
  .projected 8 23,
  .projected 8 24,
  .projected 8 25,
  .projected 8 26,
  .projected 8 27,
  .projected 8 28,
  .projected 8 29,
  .projected 8 30,
  .projected 8 31,
  .projected 8 32,
  .projected 8 33,
  .projected 8 34,
  .projected 8 35,
  .projected 8 36,
  .projected 8 37,
  .projected 8 38,
  .projected 8 39,
  .projected 8 40,
  .projected 8 41,
  .projected 8 42,
  .projected 8 43,
  .projected 8 44,
  .projected 8 45,
  .projected 8 46,
  .projected 8 47,
  .projected 8 48,
  .projected 8 49,
  .projected 8 50,
  .projected 8 51,
  .projected 8 52,
  .projected 8 53,
  .projected 8 54,
  .projected 8 55,
  .projected 8 56,
  .projected 8 57,
  .projected 8 58,
  .projected 8 59,
  .projected 8 60,
  .projected 8 61,
  .projected 8 62,
  .projected 8 63,
  .projected 8 64,
  .projected 8 65,
  .projected 8 66,
  .projected 8 67]

def eightModel_1008_1092 : Sat.Fmla := eightRefs_1008_1092.map eightInterpret

theorem eightMap_1008_1092 : eightRefs_1008_1092.map eightInterpret = eightModel_1008_1092 := rfl

theorem eightEq_1008_1092 : eightModel_1008_1092 = ThirteenPhaseSAT.eight_refutation.node_1008_1092 := by
  rfl

def eightRefs_1092_1176 : List (ClauseReference 52) := [
  .projected 8 68,
  .projected 8 69,
  .projected 8 70,
  .projected 8 71,
  .projected 8 72,
  .projected 8 73,
  .projected 8 74,
  .projected 8 75,
  .projected 8 76,
  .projected 8 77,
  .projected 8 78,
  .projected 8 79,
  .projected 8 80,
  .projected 8 81,
  .projected 8 82,
  .projected 8 83,
  .projected 8 84,
  .projected 8 85,
  .projected 8 86,
  .projected 8 87,
  .projected 8 88,
  .projected 8 89,
  .projected 8 90,
  .projected 8 91,
  .projected 8 92,
  .projected 8 93,
  .projected 8 94,
  .projected 8 95,
  .projected 8 96,
  .projected 8 97,
  .projected 8 98,
  .projected 8 99,
  .projected 8 100,
  .projected 8 101,
  .projected 8 102,
  .projected 8 103,
  .projected 8 104,
  .projected 8 105,
  .projected 8 106,
  .projected 8 107,
  .projected 8 108,
  .projected 8 109,
  .projected 8 110,
  .projected 8 111,
  .projected 8 112,
  .projected 8 113,
  .projected 8 114,
  .projected 8 115,
  .projected 8 116,
  .projected 8 117,
  .projected 8 118,
  .projected 8 119,
  .projected 8 120,
  .projected 8 121,
  .projected 8 122,
  .projected 8 123,
  .projected 8 124,
  .projected 8 125,
  .projected 8 126,
  .projected 8 127,
  .projected 9 0,
  .projected 9 1,
  .projected 9 2,
  .projected 9 3,
  .projected 9 4,
  .projected 9 5,
  .projected 9 6,
  .projected 9 7,
  .projected 9 8,
  .projected 9 9,
  .projected 9 10,
  .projected 9 11,
  .projected 9 12,
  .projected 9 13,
  .projected 9 14,
  .projected 9 15,
  .projected 9 16,
  .projected 9 17,
  .projected 9 18,
  .projected 9 19,
  .projected 9 20,
  .projected 9 21,
  .projected 9 22,
  .projected 9 23]

def eightModel_1092_1176 : Sat.Fmla := eightRefs_1092_1176.map eightInterpret

theorem eightMap_1092_1176 : eightRefs_1092_1176.map eightInterpret = eightModel_1092_1176 := rfl

theorem eightEq_1092_1176 : eightModel_1092_1176 = ThirteenPhaseSAT.eight_refutation.node_1092_1176 := by
  rfl

def eightRefs_1008_1176 : List (ClauseReference 52) := eightRefs_1008_1092 ++ eightRefs_1092_1176

def eightModel_1008_1176 : Sat.Fmla := eightModel_1008_1092 ++ eightModel_1092_1176

theorem eightMap_1008_1176 : eightRefs_1008_1176.map eightInterpret = eightModel_1008_1176 := by
  change (eightRefs_1008_1092 ++ eightRefs_1092_1176).map eightInterpret = eightModel_1008_1092 ++ eightModel_1092_1176
  rw [List.map_append, eightMap_1008_1092, eightMap_1092_1176]

theorem eightEq_1008_1176 : eightModel_1008_1176 = ThirteenPhaseSAT.eight_refutation.node_1008_1176 := by
  change eightModel_1008_1092 ++ eightModel_1092_1176 =
    ThirteenPhaseSAT.eight_refutation.node_1008_1092 ++
      ThirteenPhaseSAT.eight_refutation.node_1092_1176
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1008_1092 eightEq_1092_1176

def eightRefs_1176_1260 : List (ClauseReference 52) := [
  .projected 9 24,
  .projected 9 25,
  .projected 9 26,
  .projected 9 27,
  .projected 9 28,
  .projected 9 29,
  .projected 9 30,
  .projected 9 31,
  .projected 9 32,
  .projected 9 33,
  .projected 9 34,
  .projected 9 35,
  .projected 9 36,
  .projected 9 37,
  .projected 9 38,
  .projected 9 39,
  .projected 9 40,
  .projected 9 41,
  .projected 9 42,
  .projected 9 43,
  .projected 9 44,
  .projected 9 45,
  .projected 9 46,
  .projected 9 47,
  .projected 9 48,
  .projected 9 49,
  .projected 9 50,
  .projected 9 51,
  .projected 9 52,
  .projected 9 53,
  .projected 9 54,
  .projected 9 55,
  .projected 9 56,
  .projected 9 57,
  .projected 9 58,
  .projected 9 59,
  .projected 9 60,
  .projected 9 61,
  .projected 9 62,
  .projected 9 63,
  .projected 9 64,
  .projected 9 65,
  .projected 9 66,
  .projected 9 67,
  .projected 9 68,
  .projected 9 69,
  .projected 9 70,
  .projected 9 71,
  .projected 9 72,
  .projected 9 73,
  .projected 9 74,
  .projected 9 75,
  .projected 9 76,
  .projected 9 77,
  .projected 9 78,
  .projected 9 79,
  .projected 9 80,
  .projected 9 81,
  .projected 9 82,
  .projected 9 83,
  .projected 9 84,
  .projected 9 85,
  .projected 9 86,
  .projected 9 87,
  .projected 9 88,
  .projected 9 89,
  .projected 9 90,
  .projected 9 91,
  .projected 9 92,
  .projected 9 93,
  .projected 9 94,
  .projected 9 95,
  .projected 9 96,
  .projected 9 97,
  .projected 9 98,
  .projected 9 99,
  .projected 9 100,
  .projected 9 101,
  .projected 9 102,
  .projected 9 103,
  .projected 9 104,
  .projected 9 105,
  .projected 9 106,
  .projected 9 107]

def eightModel_1176_1260 : Sat.Fmla := eightRefs_1176_1260.map eightInterpret

theorem eightMap_1176_1260 : eightRefs_1176_1260.map eightInterpret = eightModel_1176_1260 := rfl

theorem eightEq_1176_1260 : eightModel_1176_1260 = ThirteenPhaseSAT.eight_refutation.node_1176_1260 := by
  rfl

def eightRefs_1260_1344 : List (ClauseReference 52) := [
  .projected 9 108,
  .projected 9 109,
  .projected 9 110,
  .projected 9 111,
  .projected 9 112,
  .projected 9 113,
  .projected 9 114,
  .projected 9 115,
  .projected 9 116,
  .projected 9 117,
  .projected 9 118,
  .projected 9 119,
  .projected 9 120,
  .projected 9 121,
  .projected 9 122,
  .projected 9 123,
  .projected 9 124,
  .projected 9 125,
  .projected 9 126,
  .projected 9 127,
  .projected 10 0,
  .projected 10 1,
  .projected 10 2,
  .projected 10 3,
  .projected 10 4,
  .projected 10 5,
  .projected 10 6,
  .projected 10 7,
  .projected 10 8,
  .projected 10 9,
  .projected 10 10,
  .projected 10 11,
  .projected 10 12,
  .projected 10 13,
  .projected 10 14,
  .projected 10 15,
  .projected 10 16,
  .projected 10 17,
  .projected 10 18,
  .projected 10 19,
  .projected 10 20,
  .projected 10 21,
  .projected 10 22,
  .projected 10 23,
  .projected 10 24,
  .projected 10 25,
  .projected 10 26,
  .projected 10 27,
  .projected 10 28,
  .projected 10 29,
  .projected 10 30,
  .projected 10 31,
  .projected 10 32,
  .projected 10 33,
  .projected 10 34,
  .projected 10 35,
  .projected 10 36,
  .projected 10 37,
  .projected 10 38,
  .projected 10 39,
  .projected 10 40,
  .projected 10 41,
  .projected 10 42,
  .projected 10 43,
  .projected 10 44,
  .projected 10 45,
  .projected 10 46,
  .projected 10 47,
  .projected 10 48,
  .projected 10 49,
  .projected 10 50,
  .projected 10 51,
  .projected 10 52,
  .projected 10 53,
  .projected 10 54,
  .projected 10 55,
  .projected 10 56,
  .projected 10 57,
  .projected 10 58,
  .projected 10 59,
  .projected 10 60,
  .projected 10 61,
  .projected 10 62,
  .projected 10 63]

def eightModel_1260_1344 : Sat.Fmla := eightRefs_1260_1344.map eightInterpret

theorem eightMap_1260_1344 : eightRefs_1260_1344.map eightInterpret = eightModel_1260_1344 := rfl

theorem eightEq_1260_1344 : eightModel_1260_1344 = ThirteenPhaseSAT.eight_refutation.node_1260_1344 := by
  rfl

def eightRefs_1176_1344 : List (ClauseReference 52) := eightRefs_1176_1260 ++ eightRefs_1260_1344

def eightModel_1176_1344 : Sat.Fmla := eightModel_1176_1260 ++ eightModel_1260_1344

theorem eightMap_1176_1344 : eightRefs_1176_1344.map eightInterpret = eightModel_1176_1344 := by
  change (eightRefs_1176_1260 ++ eightRefs_1260_1344).map eightInterpret = eightModel_1176_1260 ++ eightModel_1260_1344
  rw [List.map_append, eightMap_1176_1260, eightMap_1260_1344]

theorem eightEq_1176_1344 : eightModel_1176_1344 = ThirteenPhaseSAT.eight_refutation.node_1176_1344 := by
  change eightModel_1176_1260 ++ eightModel_1260_1344 =
    ThirteenPhaseSAT.eight_refutation.node_1176_1260 ++
      ThirteenPhaseSAT.eight_refutation.node_1260_1344
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1176_1260 eightEq_1260_1344

def eightRefs_1008_1344 : List (ClauseReference 52) := eightRefs_1008_1176 ++ eightRefs_1176_1344

def eightModel_1008_1344 : Sat.Fmla := eightModel_1008_1176 ++ eightModel_1176_1344

theorem eightMap_1008_1344 : eightRefs_1008_1344.map eightInterpret = eightModel_1008_1344 := by
  change (eightRefs_1008_1176 ++ eightRefs_1176_1344).map eightInterpret = eightModel_1008_1176 ++ eightModel_1176_1344
  rw [List.map_append, eightMap_1008_1176, eightMap_1176_1344]

theorem eightEq_1008_1344 : eightModel_1008_1344 = ThirteenPhaseSAT.eight_refutation.node_1008_1344 := by
  change eightModel_1008_1176 ++ eightModel_1176_1344 =
    ThirteenPhaseSAT.eight_refutation.node_1008_1176 ++
      ThirteenPhaseSAT.eight_refutation.node_1176_1344
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1008_1176 eightEq_1176_1344

def eightRefs_672_1344 : List (ClauseReference 52) := eightRefs_672_1008 ++ eightRefs_1008_1344

def eightModel_672_1344 : Sat.Fmla := eightModel_672_1008 ++ eightModel_1008_1344

theorem eightMap_672_1344 : eightRefs_672_1344.map eightInterpret = eightModel_672_1344 := by
  change (eightRefs_672_1008 ++ eightRefs_1008_1344).map eightInterpret = eightModel_672_1008 ++ eightModel_1008_1344
  rw [List.map_append, eightMap_672_1008, eightMap_1008_1344]

theorem eightEq_672_1344 : eightModel_672_1344 = ThirteenPhaseSAT.eight_refutation.node_672_1344 := by
  change eightModel_672_1008 ++ eightModel_1008_1344 =
    ThirteenPhaseSAT.eight_refutation.node_672_1008 ++
      ThirteenPhaseSAT.eight_refutation.node_1008_1344
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_672_1008 eightEq_1008_1344

def eightRefs_0_1344 : List (ClauseReference 52) := eightRefs_0_672 ++ eightRefs_672_1344

def eightModel_0_1344 : Sat.Fmla := eightModel_0_672 ++ eightModel_672_1344

theorem eightMap_0_1344 : eightRefs_0_1344.map eightInterpret = eightModel_0_1344 := by
  change (eightRefs_0_672 ++ eightRefs_672_1344).map eightInterpret = eightModel_0_672 ++ eightModel_672_1344
  rw [List.map_append, eightMap_0_672, eightMap_672_1344]

theorem eightEq_0_1344 : eightModel_0_1344 = ThirteenPhaseSAT.eight_refutation.node_0_1344 := by
  change eightModel_0_672 ++ eightModel_672_1344 =
    ThirteenPhaseSAT.eight_refutation.node_0_672 ++
      ThirteenPhaseSAT.eight_refutation.node_672_1344
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_0_672 eightEq_672_1344

def eightRefs_1344_1428 : List (ClauseReference 52) := [
  .projected 10 64,
  .projected 10 65,
  .projected 10 66,
  .projected 10 67,
  .projected 10 68,
  .projected 10 69,
  .projected 10 70,
  .projected 10 71,
  .projected 10 72,
  .projected 10 73,
  .projected 10 74,
  .projected 10 75,
  .projected 10 76,
  .projected 10 77,
  .projected 10 78,
  .projected 10 79,
  .projected 10 80,
  .projected 10 81,
  .projected 10 82,
  .projected 10 83,
  .projected 10 84,
  .projected 10 85,
  .projected 10 86,
  .projected 10 87,
  .projected 10 88,
  .projected 10 89,
  .projected 10 90,
  .projected 10 91,
  .projected 10 92,
  .projected 10 93,
  .projected 10 94,
  .projected 10 95,
  .projected 10 96,
  .projected 10 97,
  .projected 10 98,
  .projected 10 99,
  .projected 10 100,
  .projected 10 101,
  .projected 10 102,
  .projected 10 103,
  .projected 10 104,
  .projected 10 105,
  .projected 10 106,
  .projected 10 107,
  .projected 10 108,
  .projected 10 109,
  .projected 10 110,
  .projected 10 111,
  .projected 10 112,
  .projected 10 113,
  .projected 10 114,
  .projected 10 115,
  .projected 10 116,
  .projected 10 117,
  .projected 10 118,
  .projected 10 119,
  .projected 10 120,
  .projected 10 121,
  .projected 10 122,
  .projected 10 123,
  .projected 10 124,
  .projected 10 125,
  .projected 10 126,
  .projected 10 127,
  .projected 11 0,
  .projected 11 1,
  .projected 11 2,
  .projected 11 3,
  .projected 11 4,
  .projected 11 5,
  .projected 11 6,
  .projected 11 7,
  .projected 11 8,
  .projected 11 9,
  .projected 11 10,
  .projected 11 11,
  .projected 11 12,
  .projected 11 13,
  .projected 11 14,
  .projected 11 15,
  .projected 11 16,
  .projected 11 17,
  .projected 11 18,
  .projected 11 19]

def eightModel_1344_1428 : Sat.Fmla := eightRefs_1344_1428.map eightInterpret

theorem eightMap_1344_1428 : eightRefs_1344_1428.map eightInterpret = eightModel_1344_1428 := rfl

theorem eightEq_1344_1428 : eightModel_1344_1428 = ThirteenPhaseSAT.eight_refutation.node_1344_1428 := by
  rfl

def eightRefs_1428_1512 : List (ClauseReference 52) := [
  .projected 11 20,
  .projected 11 21,
  .projected 11 22,
  .projected 11 23,
  .projected 11 24,
  .projected 11 25,
  .projected 11 26,
  .projected 11 27,
  .projected 11 28,
  .projected 11 29,
  .projected 11 30,
  .projected 11 31,
  .projected 11 32,
  .projected 11 33,
  .projected 11 34,
  .projected 11 35,
  .projected 11 36,
  .projected 11 37,
  .projected 11 38,
  .projected 11 39,
  .projected 11 40,
  .projected 11 41,
  .projected 11 42,
  .projected 11 43,
  .projected 11 44,
  .projected 11 45,
  .projected 11 46,
  .projected 11 47,
  .projected 11 48,
  .projected 11 49,
  .projected 11 50,
  .projected 11 51,
  .projected 11 52,
  .projected 11 53,
  .projected 11 54,
  .projected 11 55,
  .projected 11 56,
  .projected 11 57,
  .projected 11 58,
  .projected 11 59,
  .projected 11 60,
  .projected 11 61,
  .projected 11 62,
  .projected 11 63,
  .projected 11 64,
  .projected 11 65,
  .projected 11 66,
  .projected 11 67,
  .projected 11 68,
  .projected 11 69,
  .projected 11 70,
  .projected 11 71,
  .projected 11 72,
  .projected 11 73,
  .projected 11 74,
  .projected 11 75,
  .projected 11 76,
  .projected 11 77,
  .projected 11 78,
  .projected 11 79,
  .projected 11 80,
  .projected 11 81,
  .projected 11 82,
  .projected 11 83,
  .projected 11 84,
  .projected 11 85,
  .projected 11 86,
  .projected 11 87,
  .projected 11 88,
  .projected 11 89,
  .projected 11 90,
  .projected 11 91,
  .projected 11 92,
  .projected 11 93,
  .projected 11 94,
  .projected 11 95,
  .projected 11 96,
  .projected 11 97,
  .projected 11 98,
  .projected 11 99,
  .projected 11 100,
  .projected 11 101,
  .projected 11 102,
  .projected 11 103]

def eightModel_1428_1512 : Sat.Fmla := eightRefs_1428_1512.map eightInterpret

theorem eightMap_1428_1512 : eightRefs_1428_1512.map eightInterpret = eightModel_1428_1512 := rfl

theorem eightEq_1428_1512 : eightModel_1428_1512 = ThirteenPhaseSAT.eight_refutation.node_1428_1512 := by
  rfl

def eightRefs_1344_1512 : List (ClauseReference 52) := eightRefs_1344_1428 ++ eightRefs_1428_1512

def eightModel_1344_1512 : Sat.Fmla := eightModel_1344_1428 ++ eightModel_1428_1512

theorem eightMap_1344_1512 : eightRefs_1344_1512.map eightInterpret = eightModel_1344_1512 := by
  change (eightRefs_1344_1428 ++ eightRefs_1428_1512).map eightInterpret = eightModel_1344_1428 ++ eightModel_1428_1512
  rw [List.map_append, eightMap_1344_1428, eightMap_1428_1512]

theorem eightEq_1344_1512 : eightModel_1344_1512 = ThirteenPhaseSAT.eight_refutation.node_1344_1512 := by
  change eightModel_1344_1428 ++ eightModel_1428_1512 =
    ThirteenPhaseSAT.eight_refutation.node_1344_1428 ++
      ThirteenPhaseSAT.eight_refutation.node_1428_1512
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1344_1428 eightEq_1428_1512

def eightRefs_1512_1596 : List (ClauseReference 52) := [
  .projected 11 104,
  .projected 11 105,
  .projected 11 106,
  .projected 11 107,
  .projected 11 108,
  .projected 11 109,
  .projected 11 110,
  .projected 11 111,
  .projected 11 112,
  .projected 11 113,
  .projected 11 114,
  .projected 11 115,
  .projected 11 116,
  .projected 11 117,
  .projected 11 118,
  .projected 11 119,
  .projected 11 120,
  .projected 11 121,
  .projected 11 122,
  .projected 11 123,
  .projected 11 124,
  .projected 11 125,
  .projected 11 126,
  .projected 11 127,
  .projected 12 0,
  .projected 12 1,
  .projected 12 2,
  .projected 12 3,
  .projected 12 4,
  .projected 12 5,
  .projected 12 6,
  .projected 12 7,
  .projected 12 8,
  .projected 12 9,
  .projected 12 10,
  .projected 12 11,
  .projected 12 12,
  .projected 12 13,
  .projected 12 14,
  .projected 12 15,
  .projected 12 16,
  .projected 12 17,
  .projected 12 18,
  .projected 12 19,
  .projected 12 20,
  .projected 12 21,
  .projected 12 22,
  .projected 12 23,
  .projected 12 24,
  .projected 12 25,
  .projected 12 26,
  .projected 12 27,
  .projected 12 28,
  .projected 12 29,
  .projected 12 30,
  .projected 12 31,
  .projected 12 32,
  .projected 12 33,
  .projected 12 34,
  .projected 12 35,
  .projected 12 36,
  .projected 12 37,
  .projected 12 38,
  .projected 12 39,
  .projected 12 40,
  .projected 12 41,
  .projected 12 42,
  .projected 12 43,
  .projected 12 44,
  .projected 12 45,
  .projected 12 46,
  .projected 12 47,
  .projected 12 48,
  .projected 12 49,
  .projected 12 50,
  .projected 12 51,
  .projected 12 52,
  .projected 12 53,
  .projected 12 54,
  .projected 12 55,
  .projected 12 56,
  .projected 12 57,
  .projected 12 58,
  .projected 12 59]

def eightModel_1512_1596 : Sat.Fmla := eightRefs_1512_1596.map eightInterpret

theorem eightMap_1512_1596 : eightRefs_1512_1596.map eightInterpret = eightModel_1512_1596 := rfl

theorem eightEq_1512_1596 : eightModel_1512_1596 = ThirteenPhaseSAT.eight_refutation.node_1512_1596 := by
  rfl

def eightRefs_1596_1680 : List (ClauseReference 52) := [
  .projected 12 60,
  .projected 12 61,
  .projected 12 62,
  .projected 12 63,
  .projected 12 64,
  .projected 12 65,
  .projected 12 66,
  .projected 12 67,
  .projected 12 68,
  .projected 12 69,
  .projected 12 70,
  .projected 12 71,
  .projected 12 72,
  .projected 12 73,
  .projected 12 74,
  .projected 12 75,
  .projected 12 76,
  .projected 12 77,
  .projected 12 78,
  .projected 12 79,
  .projected 12 80,
  .projected 12 81,
  .projected 12 82,
  .projected 12 83,
  .projected 12 84,
  .projected 12 85,
  .projected 12 86,
  .projected 12 87,
  .projected 12 88,
  .projected 12 89,
  .projected 12 90,
  .projected 12 91,
  .projected 12 92,
  .projected 12 93,
  .projected 12 94,
  .projected 12 95,
  .projected 12 96,
  .projected 12 97,
  .projected 12 98,
  .projected 12 99,
  .projected 12 100,
  .projected 12 101,
  .projected 12 102,
  .projected 12 103,
  .projected 12 104,
  .projected 12 105,
  .projected 12 106,
  .projected 12 107,
  .projected 12 108,
  .projected 12 109,
  .projected 12 110,
  .projected 12 111,
  .projected 12 112,
  .projected 12 113,
  .projected 12 114,
  .projected 12 115,
  .projected 12 116,
  .projected 12 117,
  .projected 12 118,
  .projected 12 119,
  .projected 12 120,
  .projected 12 121,
  .projected 12 122,
  .projected 12 123,
  .projected 12 124,
  .projected 12 125,
  .projected 12 126,
  .projected 12 127,
  .projected 13 0,
  .projected 13 1,
  .projected 13 2,
  .projected 13 3,
  .projected 13 4,
  .projected 13 5,
  .projected 13 6,
  .projected 13 7,
  .projected 13 8,
  .projected 13 9,
  .projected 13 10,
  .projected 13 11,
  .projected 13 12,
  .projected 13 13,
  .projected 13 14,
  .projected 13 15]

def eightModel_1596_1680 : Sat.Fmla := eightRefs_1596_1680.map eightInterpret

theorem eightMap_1596_1680 : eightRefs_1596_1680.map eightInterpret = eightModel_1596_1680 := rfl

theorem eightEq_1596_1680 : eightModel_1596_1680 = ThirteenPhaseSAT.eight_refutation.node_1596_1680 := by
  rfl

def eightRefs_1512_1680 : List (ClauseReference 52) := eightRefs_1512_1596 ++ eightRefs_1596_1680

def eightModel_1512_1680 : Sat.Fmla := eightModel_1512_1596 ++ eightModel_1596_1680

theorem eightMap_1512_1680 : eightRefs_1512_1680.map eightInterpret = eightModel_1512_1680 := by
  change (eightRefs_1512_1596 ++ eightRefs_1596_1680).map eightInterpret = eightModel_1512_1596 ++ eightModel_1596_1680
  rw [List.map_append, eightMap_1512_1596, eightMap_1596_1680]

theorem eightEq_1512_1680 : eightModel_1512_1680 = ThirteenPhaseSAT.eight_refutation.node_1512_1680 := by
  change eightModel_1512_1596 ++ eightModel_1596_1680 =
    ThirteenPhaseSAT.eight_refutation.node_1512_1596 ++
      ThirteenPhaseSAT.eight_refutation.node_1596_1680
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1512_1596 eightEq_1596_1680

def eightRefs_1344_1680 : List (ClauseReference 52) := eightRefs_1344_1512 ++ eightRefs_1512_1680

def eightModel_1344_1680 : Sat.Fmla := eightModel_1344_1512 ++ eightModel_1512_1680

theorem eightMap_1344_1680 : eightRefs_1344_1680.map eightInterpret = eightModel_1344_1680 := by
  change (eightRefs_1344_1512 ++ eightRefs_1512_1680).map eightInterpret = eightModel_1344_1512 ++ eightModel_1512_1680
  rw [List.map_append, eightMap_1344_1512, eightMap_1512_1680]

theorem eightEq_1344_1680 : eightModel_1344_1680 = ThirteenPhaseSAT.eight_refutation.node_1344_1680 := by
  change eightModel_1344_1512 ++ eightModel_1512_1680 =
    ThirteenPhaseSAT.eight_refutation.node_1344_1512 ++
      ThirteenPhaseSAT.eight_refutation.node_1512_1680
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1344_1512 eightEq_1512_1680

def eightRefs_1680_1764 : List (ClauseReference 52) := [
  .projected 13 16,
  .projected 13 17,
  .projected 13 18,
  .projected 13 19,
  .projected 13 20,
  .projected 13 21,
  .projected 13 22,
  .projected 13 23,
  .projected 13 24,
  .projected 13 25,
  .projected 13 26,
  .projected 13 27,
  .projected 13 28,
  .projected 13 29,
  .projected 13 30,
  .projected 13 31,
  .projected 13 32,
  .projected 13 33,
  .projected 13 34,
  .projected 13 35,
  .projected 13 36,
  .projected 13 37,
  .projected 13 38,
  .projected 13 39,
  .projected 13 40,
  .projected 13 41,
  .projected 13 42,
  .projected 13 43,
  .projected 13 44,
  .projected 13 45,
  .projected 13 46,
  .projected 13 47,
  .projected 13 48,
  .projected 13 49,
  .projected 13 50,
  .projected 13 51,
  .projected 13 52,
  .projected 13 53,
  .projected 13 54,
  .projected 13 55,
  .projected 13 56,
  .projected 13 57,
  .projected 13 58,
  .projected 13 59,
  .projected 13 60,
  .projected 13 61,
  .projected 13 62,
  .projected 13 63,
  .projected 13 64,
  .projected 13 65,
  .projected 13 66,
  .projected 13 67,
  .projected 13 68,
  .projected 13 69,
  .projected 13 70,
  .projected 13 71,
  .projected 13 72,
  .projected 13 73,
  .projected 13 74,
  .projected 13 75,
  .projected 13 76,
  .projected 13 77,
  .projected 13 78,
  .projected 13 79,
  .projected 13 80,
  .projected 13 81,
  .projected 13 82,
  .projected 13 83,
  .projected 13 84,
  .projected 13 85,
  .projected 13 86,
  .projected 13 87,
  .projected 13 88,
  .projected 13 89,
  .projected 13 90,
  .projected 13 91,
  .projected 13 92,
  .projected 13 93,
  .projected 13 94,
  .projected 13 95,
  .projected 13 96,
  .projected 13 97,
  .projected 13 98,
  .projected 13 99]

def eightModel_1680_1764 : Sat.Fmla := eightRefs_1680_1764.map eightInterpret

theorem eightMap_1680_1764 : eightRefs_1680_1764.map eightInterpret = eightModel_1680_1764 := rfl

theorem eightEq_1680_1764 : eightModel_1680_1764 = ThirteenPhaseSAT.eight_refutation.node_1680_1764 := by
  rfl

def eightRefs_1764_1848 : List (ClauseReference 52) := [
  .projected 13 100,
  .projected 13 101,
  .projected 13 102,
  .projected 13 103,
  .projected 13 104,
  .projected 13 105,
  .projected 13 106,
  .projected 13 107,
  .projected 13 108,
  .projected 13 109,
  .projected 13 110,
  .projected 13 111,
  .projected 13 112,
  .projected 13 113,
  .projected 13 114,
  .projected 13 115,
  .projected 13 116,
  .projected 13 117,
  .projected 13 118,
  .projected 13 119,
  .projected 13 120,
  .projected 13 121,
  .projected 13 122,
  .projected 13 123,
  .projected 13 124,
  .projected 13 125,
  .projected 13 126,
  .projected 13 127,
  .projected 14 0,
  .projected 14 1,
  .projected 14 2,
  .projected 14 3,
  .projected 14 4,
  .projected 14 5,
  .projected 14 6,
  .projected 14 7,
  .projected 14 8,
  .projected 14 9,
  .projected 14 10,
  .projected 14 11,
  .projected 14 12,
  .projected 14 13,
  .projected 14 14,
  .projected 14 15,
  .projected 14 16,
  .projected 14 17,
  .projected 14 18,
  .projected 14 19,
  .projected 14 20,
  .projected 14 21,
  .projected 14 22,
  .projected 14 23,
  .projected 14 24,
  .projected 14 25,
  .projected 14 26,
  .projected 14 27,
  .projected 14 28,
  .projected 14 29,
  .projected 14 30,
  .projected 14 31,
  .projected 14 32,
  .projected 14 33,
  .projected 14 34,
  .projected 14 35,
  .projected 14 36,
  .projected 14 37,
  .projected 14 38,
  .projected 14 39,
  .projected 14 40,
  .projected 14 41,
  .projected 14 42,
  .projected 14 43,
  .projected 14 44,
  .projected 14 45,
  .projected 14 46,
  .projected 14 47,
  .projected 14 48,
  .projected 14 49,
  .projected 14 50,
  .projected 14 51,
  .projected 14 52,
  .projected 14 53,
  .projected 14 54,
  .projected 14 55]

def eightModel_1764_1848 : Sat.Fmla := eightRefs_1764_1848.map eightInterpret

theorem eightMap_1764_1848 : eightRefs_1764_1848.map eightInterpret = eightModel_1764_1848 := rfl

theorem eightEq_1764_1848 : eightModel_1764_1848 = ThirteenPhaseSAT.eight_refutation.node_1764_1848 := by
  rfl

def eightRefs_1680_1848 : List (ClauseReference 52) := eightRefs_1680_1764 ++ eightRefs_1764_1848

def eightModel_1680_1848 : Sat.Fmla := eightModel_1680_1764 ++ eightModel_1764_1848

theorem eightMap_1680_1848 : eightRefs_1680_1848.map eightInterpret = eightModel_1680_1848 := by
  change (eightRefs_1680_1764 ++ eightRefs_1764_1848).map eightInterpret = eightModel_1680_1764 ++ eightModel_1764_1848
  rw [List.map_append, eightMap_1680_1764, eightMap_1764_1848]

theorem eightEq_1680_1848 : eightModel_1680_1848 = ThirteenPhaseSAT.eight_refutation.node_1680_1848 := by
  change eightModel_1680_1764 ++ eightModel_1764_1848 =
    ThirteenPhaseSAT.eight_refutation.node_1680_1764 ++
      ThirteenPhaseSAT.eight_refutation.node_1764_1848
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1680_1764 eightEq_1764_1848

def eightRefs_1848_1932 : List (ClauseReference 52) := [
  .projected 14 56,
  .projected 14 57,
  .projected 14 58,
  .projected 14 59,
  .projected 14 60,
  .projected 14 61,
  .projected 14 62,
  .projected 14 63,
  .projected 14 64,
  .projected 14 65,
  .projected 14 66,
  .projected 14 67,
  .projected 14 68,
  .projected 14 69,
  .projected 14 70,
  .projected 14 71,
  .projected 14 72,
  .projected 14 73,
  .projected 14 74,
  .projected 14 75,
  .projected 14 76,
  .projected 14 77,
  .projected 14 78,
  .projected 14 79,
  .projected 14 80,
  .projected 14 81,
  .projected 14 82,
  .projected 14 83,
  .projected 14 84,
  .projected 14 85,
  .projected 14 86,
  .projected 14 87,
  .projected 14 88,
  .projected 14 89,
  .projected 14 90,
  .projected 14 91,
  .projected 14 92,
  .projected 14 93,
  .projected 14 94,
  .projected 14 95,
  .projected 14 96,
  .projected 14 97,
  .projected 14 98,
  .projected 14 99,
  .projected 14 100,
  .projected 14 101,
  .projected 14 102,
  .projected 14 103,
  .projected 14 104,
  .projected 14 105,
  .projected 14 106,
  .projected 14 107,
  .projected 14 108,
  .projected 14 109,
  .projected 14 110,
  .projected 14 111,
  .projected 14 112,
  .projected 14 113,
  .projected 14 114,
  .projected 14 115,
  .projected 14 116,
  .projected 14 117,
  .projected 14 118,
  .projected 14 119,
  .projected 14 120,
  .projected 14 121,
  .projected 14 122,
  .projected 14 123,
  .projected 14 124,
  .projected 14 125,
  .projected 14 126,
  .projected 14 127,
  .projected 15 0,
  .projected 15 1,
  .projected 15 2,
  .projected 15 3,
  .projected 15 4,
  .projected 15 5,
  .projected 15 6,
  .projected 15 7,
  .projected 15 8,
  .projected 15 9,
  .projected 15 10,
  .projected 15 11]

def eightModel_1848_1932 : Sat.Fmla := eightRefs_1848_1932.map eightInterpret

theorem eightMap_1848_1932 : eightRefs_1848_1932.map eightInterpret = eightModel_1848_1932 := rfl

theorem eightEq_1848_1932 : eightModel_1848_1932 = ThirteenPhaseSAT.eight_refutation.node_1848_1932 := by
  rfl

def eightRefs_1932_2016 : List (ClauseReference 52) := [
  .projected 15 12,
  .projected 15 13,
  .projected 15 14,
  .projected 15 15,
  .projected 15 16,
  .projected 15 17,
  .projected 15 18,
  .projected 15 19,
  .projected 15 20,
  .projected 15 21,
  .projected 15 22,
  .projected 15 23,
  .projected 15 24,
  .projected 15 25,
  .projected 15 26,
  .projected 15 27,
  .projected 15 28,
  .projected 15 29,
  .projected 15 30,
  .projected 15 31,
  .projected 15 32,
  .projected 15 33,
  .projected 15 34,
  .projected 15 35,
  .projected 15 36,
  .projected 15 37,
  .projected 15 38,
  .projected 15 39,
  .projected 15 40,
  .projected 15 41,
  .projected 15 42,
  .projected 15 43,
  .projected 15 44,
  .projected 15 45,
  .projected 15 46,
  .projected 15 47,
  .projected 15 48,
  .projected 15 49,
  .projected 15 50,
  .projected 15 51,
  .projected 15 52,
  .projected 15 53,
  .projected 15 54,
  .projected 15 55,
  .projected 15 56,
  .projected 15 57,
  .projected 15 58,
  .projected 15 59,
  .projected 15 60,
  .projected 15 61,
  .projected 15 62,
  .projected 15 63,
  .projected 15 64,
  .projected 15 65,
  .projected 15 66,
  .projected 15 67,
  .projected 15 68,
  .projected 15 69,
  .projected 15 70,
  .projected 15 71,
  .projected 15 72,
  .projected 15 73,
  .projected 15 74,
  .projected 15 75,
  .projected 15 76,
  .projected 15 77,
  .projected 15 78,
  .projected 15 79,
  .projected 15 80,
  .projected 15 81,
  .projected 15 82,
  .projected 15 83,
  .projected 15 84,
  .projected 15 85,
  .projected 15 86,
  .projected 15 87,
  .projected 15 88,
  .projected 15 89,
  .projected 15 90,
  .projected 15 91,
  .projected 15 92,
  .projected 15 93,
  .projected 15 94,
  .projected 15 95]

def eightModel_1932_2016 : Sat.Fmla := eightRefs_1932_2016.map eightInterpret

theorem eightMap_1932_2016 : eightRefs_1932_2016.map eightInterpret = eightModel_1932_2016 := rfl

theorem eightEq_1932_2016 : eightModel_1932_2016 = ThirteenPhaseSAT.eight_refutation.node_1932_2016 := by
  rfl

def eightRefs_1848_2016 : List (ClauseReference 52) := eightRefs_1848_1932 ++ eightRefs_1932_2016

def eightModel_1848_2016 : Sat.Fmla := eightModel_1848_1932 ++ eightModel_1932_2016

theorem eightMap_1848_2016 : eightRefs_1848_2016.map eightInterpret = eightModel_1848_2016 := by
  change (eightRefs_1848_1932 ++ eightRefs_1932_2016).map eightInterpret = eightModel_1848_1932 ++ eightModel_1932_2016
  rw [List.map_append, eightMap_1848_1932, eightMap_1932_2016]

theorem eightEq_1848_2016 : eightModel_1848_2016 = ThirteenPhaseSAT.eight_refutation.node_1848_2016 := by
  change eightModel_1848_1932 ++ eightModel_1932_2016 =
    ThirteenPhaseSAT.eight_refutation.node_1848_1932 ++
      ThirteenPhaseSAT.eight_refutation.node_1932_2016
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1848_1932 eightEq_1932_2016

def eightRefs_1680_2016 : List (ClauseReference 52) := eightRefs_1680_1848 ++ eightRefs_1848_2016

def eightModel_1680_2016 : Sat.Fmla := eightModel_1680_1848 ++ eightModel_1848_2016

theorem eightMap_1680_2016 : eightRefs_1680_2016.map eightInterpret = eightModel_1680_2016 := by
  change (eightRefs_1680_1848 ++ eightRefs_1848_2016).map eightInterpret = eightModel_1680_1848 ++ eightModel_1848_2016
  rw [List.map_append, eightMap_1680_1848, eightMap_1848_2016]

theorem eightEq_1680_2016 : eightModel_1680_2016 = ThirteenPhaseSAT.eight_refutation.node_1680_2016 := by
  change eightModel_1680_1848 ++ eightModel_1848_2016 =
    ThirteenPhaseSAT.eight_refutation.node_1680_1848 ++
      ThirteenPhaseSAT.eight_refutation.node_1848_2016
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1680_1848 eightEq_1848_2016

def eightRefs_1344_2016 : List (ClauseReference 52) := eightRefs_1344_1680 ++ eightRefs_1680_2016

def eightModel_1344_2016 : Sat.Fmla := eightModel_1344_1680 ++ eightModel_1680_2016

theorem eightMap_1344_2016 : eightRefs_1344_2016.map eightInterpret = eightModel_1344_2016 := by
  change (eightRefs_1344_1680 ++ eightRefs_1680_2016).map eightInterpret = eightModel_1344_1680 ++ eightModel_1680_2016
  rw [List.map_append, eightMap_1344_1680, eightMap_1680_2016]

theorem eightEq_1344_2016 : eightModel_1344_2016 = ThirteenPhaseSAT.eight_refutation.node_1344_2016 := by
  change eightModel_1344_1680 ++ eightModel_1680_2016 =
    ThirteenPhaseSAT.eight_refutation.node_1344_1680 ++
      ThirteenPhaseSAT.eight_refutation.node_1680_2016
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1344_1680 eightEq_1680_2016

def eightRefs_2016_2100 : List (ClauseReference 52) := [
  .projected 15 96,
  .projected 15 97,
  .projected 15 98,
  .projected 15 99,
  .projected 15 100,
  .projected 15 101,
  .projected 15 102,
  .projected 15 103,
  .projected 15 104,
  .projected 15 105,
  .projected 15 106,
  .projected 15 107,
  .projected 15 108,
  .projected 15 109,
  .projected 15 110,
  .projected 15 111,
  .projected 15 112,
  .projected 15 113,
  .projected 15 114,
  .projected 15 115,
  .projected 15 116,
  .projected 15 117,
  .projected 15 118,
  .projected 15 119,
  .projected 15 120,
  .projected 15 121,
  .projected 15 122,
  .projected 15 123,
  .projected 15 124,
  .projected 15 125,
  .projected 15 126,
  .projected 15 127,
  .projected 16 0,
  .projected 16 1,
  .projected 16 2,
  .projected 16 3,
  .projected 16 4,
  .projected 16 5,
  .projected 16 6,
  .projected 16 7,
  .projected 16 8,
  .projected 16 9,
  .projected 16 10,
  .projected 16 11,
  .projected 16 12,
  .projected 16 13,
  .projected 16 14,
  .projected 16 15,
  .projected 16 16,
  .projected 16 17,
  .projected 16 18,
  .projected 16 19,
  .projected 16 20,
  .projected 16 21,
  .projected 16 22,
  .projected 16 23,
  .projected 16 24,
  .projected 16 25,
  .projected 16 26,
  .projected 16 27,
  .projected 16 28,
  .projected 16 29,
  .projected 16 30,
  .projected 16 31,
  .projected 16 32,
  .projected 16 33,
  .projected 16 34,
  .projected 16 35,
  .projected 16 36,
  .projected 16 37,
  .projected 16 38,
  .projected 16 39,
  .projected 16 40,
  .projected 16 41,
  .projected 16 42,
  .projected 16 43,
  .projected 16 44,
  .projected 16 45,
  .projected 16 46,
  .projected 16 47,
  .projected 16 48,
  .projected 16 49,
  .projected 16 50,
  .projected 16 51]

def eightModel_2016_2100 : Sat.Fmla := eightRefs_2016_2100.map eightInterpret

theorem eightMap_2016_2100 : eightRefs_2016_2100.map eightInterpret = eightModel_2016_2100 := rfl

theorem eightEq_2016_2100 : eightModel_2016_2100 = ThirteenPhaseSAT.eight_refutation.node_2016_2100 := by
  rfl

def eightRefs_2100_2184 : List (ClauseReference 52) := [
  .projected 16 52,
  .projected 16 53,
  .projected 16 54,
  .projected 16 55,
  .projected 16 56,
  .projected 16 57,
  .projected 16 58,
  .projected 16 59,
  .projected 16 60,
  .projected 16 61,
  .projected 16 62,
  .projected 16 63,
  .projected 16 64,
  .projected 16 65,
  .projected 16 66,
  .projected 16 67,
  .projected 16 68,
  .projected 16 69,
  .projected 16 70,
  .projected 16 71,
  .projected 16 72,
  .projected 16 73,
  .projected 16 74,
  .projected 16 75,
  .projected 16 76,
  .projected 16 77,
  .projected 16 78,
  .projected 16 79,
  .projected 16 80,
  .projected 16 81,
  .projected 16 82,
  .projected 16 83,
  .projected 16 84,
  .projected 16 85,
  .projected 16 86,
  .projected 16 87,
  .projected 16 88,
  .projected 16 89,
  .projected 16 90,
  .projected 16 91,
  .projected 16 92,
  .projected 16 93,
  .projected 16 94,
  .projected 16 95,
  .projected 16 96,
  .projected 16 97,
  .projected 16 98,
  .projected 16 99,
  .projected 16 100,
  .projected 16 101,
  .projected 16 102,
  .projected 16 103,
  .projected 16 104,
  .projected 16 105,
  .projected 16 106,
  .projected 16 107,
  .projected 16 108,
  .projected 16 109,
  .projected 16 110,
  .projected 16 111,
  .projected 16 112,
  .projected 16 113,
  .projected 16 114,
  .projected 16 115,
  .projected 16 116,
  .projected 16 117,
  .projected 16 118,
  .projected 16 119,
  .projected 16 120,
  .projected 16 121,
  .projected 16 122,
  .projected 16 123,
  .projected 16 124,
  .projected 16 125,
  .projected 16 126,
  .projected 16 127,
  .projected 17 0,
  .projected 17 1,
  .projected 17 2,
  .projected 17 3,
  .projected 17 4,
  .projected 17 5,
  .projected 17 6,
  .projected 17 7]

def eightModel_2100_2184 : Sat.Fmla := eightRefs_2100_2184.map eightInterpret

theorem eightMap_2100_2184 : eightRefs_2100_2184.map eightInterpret = eightModel_2100_2184 := rfl

theorem eightEq_2100_2184 : eightModel_2100_2184 = ThirteenPhaseSAT.eight_refutation.node_2100_2184 := by
  rfl

def eightRefs_2016_2184 : List (ClauseReference 52) := eightRefs_2016_2100 ++ eightRefs_2100_2184

def eightModel_2016_2184 : Sat.Fmla := eightModel_2016_2100 ++ eightModel_2100_2184

theorem eightMap_2016_2184 : eightRefs_2016_2184.map eightInterpret = eightModel_2016_2184 := by
  change (eightRefs_2016_2100 ++ eightRefs_2100_2184).map eightInterpret = eightModel_2016_2100 ++ eightModel_2100_2184
  rw [List.map_append, eightMap_2016_2100, eightMap_2100_2184]

theorem eightEq_2016_2184 : eightModel_2016_2184 = ThirteenPhaseSAT.eight_refutation.node_2016_2184 := by
  change eightModel_2016_2100 ++ eightModel_2100_2184 =
    ThirteenPhaseSAT.eight_refutation.node_2016_2100 ++
      ThirteenPhaseSAT.eight_refutation.node_2100_2184
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2016_2100 eightEq_2100_2184

def eightRefs_2184_2268 : List (ClauseReference 52) := [
  .projected 17 8,
  .projected 17 9,
  .projected 17 10,
  .projected 17 11,
  .projected 17 12,
  .projected 17 13,
  .projected 17 14,
  .projected 17 15,
  .projected 17 16,
  .projected 17 17,
  .projected 17 18,
  .projected 17 19,
  .projected 17 20,
  .projected 17 21,
  .projected 17 22,
  .projected 17 23,
  .projected 17 24,
  .projected 17 25,
  .projected 17 26,
  .projected 17 27,
  .projected 17 28,
  .projected 17 29,
  .projected 17 30,
  .projected 17 31,
  .projected 17 32,
  .projected 17 33,
  .projected 17 34,
  .projected 17 35,
  .projected 17 36,
  .projected 17 37,
  .projected 17 38,
  .projected 17 39,
  .projected 17 40,
  .projected 17 41,
  .projected 17 42,
  .projected 17 43,
  .projected 17 44,
  .projected 17 45,
  .projected 17 46,
  .projected 17 47,
  .projected 17 48,
  .projected 17 49,
  .projected 17 50,
  .projected 17 51,
  .projected 17 52,
  .projected 17 53,
  .projected 17 54,
  .projected 17 55,
  .projected 17 56,
  .projected 17 57,
  .projected 17 58,
  .projected 17 59,
  .projected 17 60,
  .projected 17 61,
  .projected 17 62,
  .projected 17 63,
  .projected 17 64,
  .projected 17 65,
  .projected 17 66,
  .projected 17 67,
  .projected 17 68,
  .projected 17 69,
  .projected 17 70,
  .projected 17 71,
  .projected 17 72,
  .projected 17 73,
  .projected 17 74,
  .projected 17 75,
  .projected 17 76,
  .projected 17 77,
  .projected 17 78,
  .projected 17 79,
  .projected 17 80,
  .projected 17 81,
  .projected 17 82,
  .projected 17 83,
  .projected 17 84,
  .projected 17 85,
  .projected 17 86,
  .projected 17 87,
  .projected 17 88,
  .projected 17 89,
  .projected 17 90,
  .projected 17 91]

def eightModel_2184_2268 : Sat.Fmla := eightRefs_2184_2268.map eightInterpret

theorem eightMap_2184_2268 : eightRefs_2184_2268.map eightInterpret = eightModel_2184_2268 := rfl

theorem eightEq_2184_2268 : eightModel_2184_2268 = ThirteenPhaseSAT.eight_refutation.node_2184_2268 := by
  rfl

def eightRefs_2268_2352 : List (ClauseReference 52) := [
  .projected 17 92,
  .projected 17 93,
  .projected 17 94,
  .projected 17 95,
  .projected 17 96,
  .projected 17 97,
  .projected 17 98,
  .projected 17 99,
  .projected 17 100,
  .projected 17 101,
  .projected 17 102,
  .projected 17 103,
  .projected 17 104,
  .projected 17 105,
  .projected 17 106,
  .projected 17 107,
  .projected 17 108,
  .projected 17 109,
  .projected 17 110,
  .projected 17 111,
  .projected 17 112,
  .projected 17 113,
  .projected 17 114,
  .projected 17 115,
  .projected 17 116,
  .projected 17 117,
  .projected 17 118,
  .projected 17 119,
  .projected 17 120,
  .projected 17 121,
  .projected 17 122,
  .projected 17 123,
  .projected 17 124,
  .projected 17 125,
  .projected 17 126,
  .projected 17 127,
  .projected 18 0,
  .projected 18 1,
  .projected 18 2,
  .projected 18 3,
  .projected 18 4,
  .projected 18 5,
  .projected 18 6,
  .projected 18 7,
  .projected 18 8,
  .projected 18 9,
  .projected 18 10,
  .projected 18 11,
  .projected 18 12,
  .projected 18 13,
  .projected 18 14,
  .projected 18 15,
  .projected 18 16,
  .projected 18 17,
  .projected 18 18,
  .projected 18 19,
  .projected 18 20,
  .projected 18 21,
  .projected 18 22,
  .projected 18 23,
  .projected 18 24,
  .projected 18 25,
  .projected 18 26,
  .projected 18 27,
  .projected 18 28,
  .projected 18 29,
  .projected 18 30,
  .projected 18 31,
  .projected 18 32,
  .projected 18 33,
  .projected 18 34,
  .projected 18 35,
  .projected 18 36,
  .projected 18 37,
  .projected 18 38,
  .projected 18 39,
  .projected 18 40,
  .projected 18 41,
  .projected 18 42,
  .projected 18 43,
  .projected 18 44,
  .projected 18 45,
  .projected 18 46,
  .projected 18 47]

def eightModel_2268_2352 : Sat.Fmla := eightRefs_2268_2352.map eightInterpret

theorem eightMap_2268_2352 : eightRefs_2268_2352.map eightInterpret = eightModel_2268_2352 := rfl

theorem eightEq_2268_2352 : eightModel_2268_2352 = ThirteenPhaseSAT.eight_refutation.node_2268_2352 := by
  rfl

def eightRefs_2184_2352 : List (ClauseReference 52) := eightRefs_2184_2268 ++ eightRefs_2268_2352

def eightModel_2184_2352 : Sat.Fmla := eightModel_2184_2268 ++ eightModel_2268_2352

theorem eightMap_2184_2352 : eightRefs_2184_2352.map eightInterpret = eightModel_2184_2352 := by
  change (eightRefs_2184_2268 ++ eightRefs_2268_2352).map eightInterpret = eightModel_2184_2268 ++ eightModel_2268_2352
  rw [List.map_append, eightMap_2184_2268, eightMap_2268_2352]

theorem eightEq_2184_2352 : eightModel_2184_2352 = ThirteenPhaseSAT.eight_refutation.node_2184_2352 := by
  change eightModel_2184_2268 ++ eightModel_2268_2352 =
    ThirteenPhaseSAT.eight_refutation.node_2184_2268 ++
      ThirteenPhaseSAT.eight_refutation.node_2268_2352
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2184_2268 eightEq_2268_2352

def eightRefs_2016_2352 : List (ClauseReference 52) := eightRefs_2016_2184 ++ eightRefs_2184_2352

def eightModel_2016_2352 : Sat.Fmla := eightModel_2016_2184 ++ eightModel_2184_2352

theorem eightMap_2016_2352 : eightRefs_2016_2352.map eightInterpret = eightModel_2016_2352 := by
  change (eightRefs_2016_2184 ++ eightRefs_2184_2352).map eightInterpret = eightModel_2016_2184 ++ eightModel_2184_2352
  rw [List.map_append, eightMap_2016_2184, eightMap_2184_2352]

theorem eightEq_2016_2352 : eightModel_2016_2352 = ThirteenPhaseSAT.eight_refutation.node_2016_2352 := by
  change eightModel_2016_2184 ++ eightModel_2184_2352 =
    ThirteenPhaseSAT.eight_refutation.node_2016_2184 ++
      ThirteenPhaseSAT.eight_refutation.node_2184_2352
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2016_2184 eightEq_2184_2352

def eightRefs_2352_2436 : List (ClauseReference 52) := [
  .projected 18 48,
  .projected 18 49,
  .projected 18 50,
  .projected 18 51,
  .projected 18 52,
  .projected 18 53,
  .projected 18 54,
  .projected 18 55,
  .projected 18 56,
  .projected 18 57,
  .projected 18 58,
  .projected 18 59,
  .projected 18 60,
  .projected 18 61,
  .projected 18 62,
  .projected 18 63,
  .projected 18 64,
  .projected 18 65,
  .projected 18 66,
  .projected 18 67,
  .projected 18 68,
  .projected 18 69,
  .projected 18 70,
  .projected 18 71,
  .projected 18 72,
  .projected 18 73,
  .projected 18 74,
  .projected 18 75,
  .projected 18 76,
  .projected 18 77,
  .projected 18 78,
  .projected 18 79,
  .projected 18 80,
  .projected 18 81,
  .projected 18 82,
  .projected 18 83,
  .projected 18 84,
  .projected 18 85,
  .projected 18 86,
  .projected 18 87,
  .projected 18 88,
  .projected 18 89,
  .projected 18 90,
  .projected 18 91,
  .projected 18 92,
  .projected 18 93,
  .projected 18 94,
  .projected 18 95,
  .projected 18 96,
  .projected 18 97,
  .projected 18 98,
  .projected 18 99,
  .projected 18 100,
  .projected 18 101,
  .projected 18 102,
  .projected 18 103,
  .projected 18 104,
  .projected 18 105,
  .projected 18 106,
  .projected 18 107,
  .projected 18 108,
  .projected 18 109,
  .projected 18 110,
  .projected 18 111,
  .projected 18 112,
  .projected 18 113,
  .projected 18 114,
  .projected 18 115,
  .projected 18 116,
  .projected 18 117,
  .projected 18 118,
  .projected 18 119,
  .projected 18 120,
  .projected 18 121,
  .projected 18 122,
  .projected 18 123,
  .projected 18 124,
  .projected 18 125,
  .projected 18 126,
  .projected 18 127,
  .projected 19 0,
  .projected 19 1,
  .projected 19 2,
  .projected 19 3]

def eightModel_2352_2436 : Sat.Fmla := eightRefs_2352_2436.map eightInterpret

theorem eightMap_2352_2436 : eightRefs_2352_2436.map eightInterpret = eightModel_2352_2436 := rfl

theorem eightEq_2352_2436 : eightModel_2352_2436 = ThirteenPhaseSAT.eight_refutation.node_2352_2436 := by
  rfl

def eightRefs_2436_2520 : List (ClauseReference 52) := [
  .projected 19 4,
  .projected 19 5,
  .projected 19 6,
  .projected 19 7,
  .projected 19 8,
  .projected 19 9,
  .projected 19 10,
  .projected 19 11,
  .projected 19 12,
  .projected 19 13,
  .projected 19 14,
  .projected 19 15,
  .projected 19 16,
  .projected 19 17,
  .projected 19 18,
  .projected 19 19,
  .projected 19 20,
  .projected 19 21,
  .projected 19 22,
  .projected 19 23,
  .projected 19 24,
  .projected 19 25,
  .projected 19 26,
  .projected 19 27,
  .projected 19 28,
  .projected 19 29,
  .projected 19 30,
  .projected 19 31,
  .projected 19 32,
  .projected 19 33,
  .projected 19 34,
  .projected 19 35,
  .projected 19 36,
  .projected 19 37,
  .projected 19 38,
  .projected 19 39,
  .projected 19 40,
  .projected 19 41,
  .projected 19 42,
  .projected 19 43,
  .projected 19 44,
  .projected 19 45,
  .projected 19 46,
  .projected 19 47,
  .projected 19 48,
  .projected 19 49,
  .projected 19 50,
  .projected 19 51,
  .projected 19 52,
  .projected 19 53,
  .projected 19 54,
  .projected 19 55,
  .projected 19 56,
  .projected 19 57,
  .projected 19 58,
  .projected 19 59,
  .projected 19 60,
  .projected 19 61,
  .projected 19 62,
  .projected 19 63,
  .projected 19 64,
  .projected 19 65,
  .projected 19 66,
  .projected 19 67,
  .projected 19 68,
  .projected 19 69,
  .projected 19 70,
  .projected 19 71,
  .projected 19 72,
  .projected 19 73,
  .projected 19 74,
  .projected 19 75,
  .projected 19 76,
  .projected 19 77,
  .projected 19 78,
  .projected 19 79,
  .projected 19 80,
  .projected 19 81,
  .projected 19 82,
  .projected 19 83,
  .projected 19 84,
  .projected 19 85,
  .projected 19 86,
  .projected 19 87]

def eightModel_2436_2520 : Sat.Fmla := eightRefs_2436_2520.map eightInterpret

theorem eightMap_2436_2520 : eightRefs_2436_2520.map eightInterpret = eightModel_2436_2520 := rfl

theorem eightEq_2436_2520 : eightModel_2436_2520 = ThirteenPhaseSAT.eight_refutation.node_2436_2520 := by
  rfl

def eightRefs_2352_2520 : List (ClauseReference 52) := eightRefs_2352_2436 ++ eightRefs_2436_2520

def eightModel_2352_2520 : Sat.Fmla := eightModel_2352_2436 ++ eightModel_2436_2520

theorem eightMap_2352_2520 : eightRefs_2352_2520.map eightInterpret = eightModel_2352_2520 := by
  change (eightRefs_2352_2436 ++ eightRefs_2436_2520).map eightInterpret = eightModel_2352_2436 ++ eightModel_2436_2520
  rw [List.map_append, eightMap_2352_2436, eightMap_2436_2520]

theorem eightEq_2352_2520 : eightModel_2352_2520 = ThirteenPhaseSAT.eight_refutation.node_2352_2520 := by
  change eightModel_2352_2436 ++ eightModel_2436_2520 =
    ThirteenPhaseSAT.eight_refutation.node_2352_2436 ++
      ThirteenPhaseSAT.eight_refutation.node_2436_2520
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2352_2436 eightEq_2436_2520

def eightRefs_2520_2604 : List (ClauseReference 52) := [
  .projected 19 88,
  .projected 19 89,
  .projected 19 90,
  .projected 19 91,
  .projected 19 92,
  .projected 19 93,
  .projected 19 94,
  .projected 19 95,
  .projected 19 96,
  .projected 19 97,
  .projected 19 98,
  .projected 19 99,
  .projected 19 100,
  .projected 19 101,
  .projected 19 102,
  .projected 19 103,
  .projected 19 104,
  .projected 19 105,
  .projected 19 106,
  .projected 19 107,
  .projected 19 108,
  .projected 19 109,
  .projected 19 110,
  .projected 19 111,
  .projected 19 112,
  .projected 19 113,
  .projected 19 114,
  .projected 19 115,
  .projected 19 116,
  .projected 19 117,
  .projected 19 118,
  .projected 19 119,
  .projected 19 120,
  .projected 19 121,
  .projected 19 122,
  .projected 19 123,
  .projected 19 124,
  .projected 19 125,
  .projected 19 126,
  .projected 19 127,
  .projected 20 0,
  .projected 20 1,
  .projected 20 2,
  .projected 20 3,
  .projected 20 4,
  .projected 20 5,
  .projected 20 6,
  .projected 20 7,
  .projected 20 8,
  .projected 20 9,
  .projected 20 10,
  .projected 20 11,
  .projected 20 12,
  .projected 20 13,
  .projected 20 14,
  .projected 20 15,
  .projected 20 16,
  .projected 20 17,
  .projected 20 18,
  .projected 20 19,
  .projected 20 20,
  .projected 20 21,
  .projected 20 22,
  .projected 20 23,
  .projected 20 24,
  .projected 20 25,
  .projected 20 26,
  .projected 20 27,
  .projected 20 28,
  .projected 20 29,
  .projected 20 30,
  .projected 20 31,
  .projected 20 32,
  .projected 20 33,
  .projected 20 34,
  .projected 20 35,
  .projected 20 36,
  .projected 20 37,
  .projected 20 38,
  .projected 20 39,
  .projected 20 40,
  .projected 20 41,
  .projected 20 42,
  .projected 20 43]

def eightModel_2520_2604 : Sat.Fmla := eightRefs_2520_2604.map eightInterpret

theorem eightMap_2520_2604 : eightRefs_2520_2604.map eightInterpret = eightModel_2520_2604 := rfl

theorem eightEq_2520_2604 : eightModel_2520_2604 = ThirteenPhaseSAT.eight_refutation.node_2520_2604 := by
  rfl

def eightRefs_2604_2689 : List (ClauseReference 52) := [
  .projected 20 44,
  .projected 20 45,
  .projected 20 46,
  .projected 20 47,
  .projected 20 48,
  .projected 20 49,
  .projected 20 50,
  .projected 20 51,
  .projected 20 52,
  .projected 20 53,
  .projected 20 54,
  .projected 20 55,
  .projected 20 56,
  .projected 20 57,
  .projected 20 58,
  .projected 20 59,
  .projected 20 60,
  .projected 20 61,
  .projected 20 62,
  .projected 20 63,
  .projected 20 64,
  .projected 20 65,
  .projected 20 66,
  .projected 20 67,
  .projected 20 68,
  .projected 20 69,
  .projected 20 70,
  .projected 20 71,
  .projected 20 72,
  .projected 20 73,
  .projected 20 74,
  .projected 20 75,
  .projected 20 76,
  .projected 20 77,
  .projected 20 78,
  .projected 20 79,
  .projected 20 80,
  .projected 20 81,
  .projected 20 82,
  .projected 20 83,
  .projected 20 84,
  .projected 20 85,
  .projected 20 86,
  .projected 20 87,
  .projected 20 88,
  .projected 20 89,
  .projected 20 90,
  .projected 20 91,
  .projected 20 92,
  .projected 20 93,
  .projected 20 94,
  .projected 20 95,
  .projected 20 96,
  .projected 20 97,
  .projected 20 98,
  .projected 20 99,
  .projected 20 100,
  .projected 20 101,
  .projected 20 102,
  .projected 20 103,
  .projected 20 104,
  .projected 20 105,
  .projected 20 106,
  .projected 20 107,
  .projected 20 108,
  .projected 20 109,
  .projected 20 110,
  .projected 20 111,
  .projected 20 112,
  .projected 20 113,
  .projected 20 114,
  .projected 20 115,
  .projected 20 116,
  .projected 20 117,
  .projected 20 118,
  .projected 20 119,
  .projected 20 120,
  .projected 20 121,
  .projected 20 122,
  .projected 20 123,
  .projected 20 124,
  .projected 20 125,
  .projected 20 126,
  .projected 20 127,
  .projected 21 0]

def eightModel_2604_2689 : Sat.Fmla := eightRefs_2604_2689.map eightInterpret

theorem eightMap_2604_2689 : eightRefs_2604_2689.map eightInterpret = eightModel_2604_2689 := rfl

theorem eightEq_2604_2689 : eightModel_2604_2689 = ThirteenPhaseSAT.eight_refutation.node_2604_2689 := by
  rfl

def eightRefs_2520_2689 : List (ClauseReference 52) := eightRefs_2520_2604 ++ eightRefs_2604_2689

def eightModel_2520_2689 : Sat.Fmla := eightModel_2520_2604 ++ eightModel_2604_2689

theorem eightMap_2520_2689 : eightRefs_2520_2689.map eightInterpret = eightModel_2520_2689 := by
  change (eightRefs_2520_2604 ++ eightRefs_2604_2689).map eightInterpret = eightModel_2520_2604 ++ eightModel_2604_2689
  rw [List.map_append, eightMap_2520_2604, eightMap_2604_2689]

theorem eightEq_2520_2689 : eightModel_2520_2689 = ThirteenPhaseSAT.eight_refutation.node_2520_2689 := by
  change eightModel_2520_2604 ++ eightModel_2604_2689 =
    ThirteenPhaseSAT.eight_refutation.node_2520_2604 ++
      ThirteenPhaseSAT.eight_refutation.node_2604_2689
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2520_2604 eightEq_2604_2689

def eightRefs_2352_2689 : List (ClauseReference 52) := eightRefs_2352_2520 ++ eightRefs_2520_2689

def eightModel_2352_2689 : Sat.Fmla := eightModel_2352_2520 ++ eightModel_2520_2689

theorem eightMap_2352_2689 : eightRefs_2352_2689.map eightInterpret = eightModel_2352_2689 := by
  change (eightRefs_2352_2520 ++ eightRefs_2520_2689).map eightInterpret = eightModel_2352_2520 ++ eightModel_2520_2689
  rw [List.map_append, eightMap_2352_2520, eightMap_2520_2689]

theorem eightEq_2352_2689 : eightModel_2352_2689 = ThirteenPhaseSAT.eight_refutation.node_2352_2689 := by
  change eightModel_2352_2520 ++ eightModel_2520_2689 =
    ThirteenPhaseSAT.eight_refutation.node_2352_2520 ++
      ThirteenPhaseSAT.eight_refutation.node_2520_2689
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2352_2520 eightEq_2520_2689

def eightRefs_2016_2689 : List (ClauseReference 52) := eightRefs_2016_2352 ++ eightRefs_2352_2689

def eightModel_2016_2689 : Sat.Fmla := eightModel_2016_2352 ++ eightModel_2352_2689

theorem eightMap_2016_2689 : eightRefs_2016_2689.map eightInterpret = eightModel_2016_2689 := by
  change (eightRefs_2016_2352 ++ eightRefs_2352_2689).map eightInterpret = eightModel_2016_2352 ++ eightModel_2352_2689
  rw [List.map_append, eightMap_2016_2352, eightMap_2352_2689]

theorem eightEq_2016_2689 : eightModel_2016_2689 = ThirteenPhaseSAT.eight_refutation.node_2016_2689 := by
  change eightModel_2016_2352 ++ eightModel_2352_2689 =
    ThirteenPhaseSAT.eight_refutation.node_2016_2352 ++
      ThirteenPhaseSAT.eight_refutation.node_2352_2689
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2016_2352 eightEq_2352_2689

def eightRefs_1344_2689 : List (ClauseReference 52) := eightRefs_1344_2016 ++ eightRefs_2016_2689

def eightModel_1344_2689 : Sat.Fmla := eightModel_1344_2016 ++ eightModel_2016_2689

theorem eightMap_1344_2689 : eightRefs_1344_2689.map eightInterpret = eightModel_1344_2689 := by
  change (eightRefs_1344_2016 ++ eightRefs_2016_2689).map eightInterpret = eightModel_1344_2016 ++ eightModel_2016_2689
  rw [List.map_append, eightMap_1344_2016, eightMap_2016_2689]

theorem eightEq_1344_2689 : eightModel_1344_2689 = ThirteenPhaseSAT.eight_refutation.node_1344_2689 := by
  change eightModel_1344_2016 ++ eightModel_2016_2689 =
    ThirteenPhaseSAT.eight_refutation.node_1344_2016 ++
      ThirteenPhaseSAT.eight_refutation.node_2016_2689
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_1344_2016 eightEq_2016_2689

def eightRefs_0_2689 : List (ClauseReference 52) := eightRefs_0_1344 ++ eightRefs_1344_2689

def eightModel_0_2689 : Sat.Fmla := eightModel_0_1344 ++ eightModel_1344_2689

theorem eightMap_0_2689 : eightRefs_0_2689.map eightInterpret = eightModel_0_2689 := by
  change (eightRefs_0_1344 ++ eightRefs_1344_2689).map eightInterpret = eightModel_0_1344 ++ eightModel_1344_2689
  rw [List.map_append, eightMap_0_1344, eightMap_1344_2689]

theorem eightEq_0_2689 : eightModel_0_2689 = ThirteenPhaseSAT.eight_refutation.node_0_2689 := by
  change eightModel_0_1344 ++ eightModel_1344_2689 =
    ThirteenPhaseSAT.eight_refutation.node_0_1344 ++
      ThirteenPhaseSAT.eight_refutation.node_1344_2689
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_0_1344 eightEq_1344_2689

def eightRefs_2689_2773 : List (ClauseReference 52) := [
  .projected 21 1,
  .projected 21 2,
  .projected 21 3,
  .projected 21 4,
  .projected 21 5,
  .projected 21 6,
  .projected 21 7,
  .projected 21 8,
  .projected 21 9,
  .projected 21 10,
  .projected 21 11,
  .projected 21 12,
  .projected 21 13,
  .projected 21 14,
  .projected 21 15,
  .projected 21 16,
  .projected 21 17,
  .projected 21 18,
  .projected 21 19,
  .projected 21 20,
  .projected 21 21,
  .projected 21 22,
  .projected 21 23,
  .projected 21 24,
  .projected 21 25,
  .projected 21 26,
  .projected 21 27,
  .projected 21 28,
  .projected 21 29,
  .projected 21 30,
  .projected 21 31,
  .projected 21 32,
  .projected 21 33,
  .projected 21 34,
  .projected 21 35,
  .projected 21 36,
  .projected 21 37,
  .projected 21 38,
  .projected 21 39,
  .projected 21 40,
  .projected 21 41,
  .projected 21 42,
  .projected 21 43,
  .projected 21 44,
  .projected 21 45,
  .projected 21 46,
  .projected 21 47,
  .projected 21 48,
  .projected 21 49,
  .projected 21 50,
  .projected 21 51,
  .projected 21 52,
  .projected 21 53,
  .projected 21 54,
  .projected 21 55,
  .projected 21 56,
  .projected 21 57,
  .projected 21 58,
  .projected 21 59,
  .projected 21 60,
  .projected 21 61,
  .projected 21 62,
  .projected 21 63,
  .projected 21 64,
  .projected 21 65,
  .projected 21 66,
  .projected 21 67,
  .projected 21 68,
  .projected 21 69,
  .projected 21 70,
  .projected 21 71,
  .projected 21 72,
  .projected 21 73,
  .projected 21 74,
  .projected 21 75,
  .projected 21 76,
  .projected 21 77,
  .projected 21 78,
  .projected 21 79,
  .projected 21 80,
  .projected 21 81,
  .projected 21 82,
  .projected 21 83,
  .projected 21 84]

def eightModel_2689_2773 : Sat.Fmla := eightRefs_2689_2773.map eightInterpret

theorem eightMap_2689_2773 : eightRefs_2689_2773.map eightInterpret = eightModel_2689_2773 := rfl

theorem eightEq_2689_2773 : eightModel_2689_2773 = ThirteenPhaseSAT.eight_refutation.node_2689_2773 := by
  rfl

def eightRefs_2773_2857 : List (ClauseReference 52) := [
  .projected 21 85,
  .projected 21 86,
  .projected 21 87,
  .projected 21 88,
  .projected 21 89,
  .projected 21 90,
  .projected 21 91,
  .projected 21 92,
  .projected 21 93,
  .projected 21 94,
  .projected 21 95,
  .projected 21 96,
  .projected 21 97,
  .projected 21 98,
  .projected 21 99,
  .projected 21 100,
  .projected 21 101,
  .projected 21 102,
  .projected 21 103,
  .projected 21 104,
  .projected 21 105,
  .projected 21 106,
  .projected 21 107,
  .projected 21 108,
  .projected 21 109,
  .projected 21 110,
  .projected 21 111,
  .projected 21 112,
  .projected 21 113,
  .projected 21 114,
  .projected 21 115,
  .projected 21 116,
  .projected 21 117,
  .projected 21 118,
  .projected 21 119,
  .projected 21 120,
  .projected 21 121,
  .projected 21 122,
  .projected 21 123,
  .projected 21 124,
  .projected 21 125,
  .projected 21 126,
  .projected 21 127,
  .projected 22 0,
  .projected 22 1,
  .projected 22 2,
  .projected 22 3,
  .projected 22 4,
  .projected 22 5,
  .projected 22 6,
  .projected 22 7,
  .projected 22 8,
  .projected 22 9,
  .projected 22 10,
  .projected 22 11,
  .projected 22 12,
  .projected 22 13,
  .projected 22 14,
  .projected 22 15,
  .projected 22 16,
  .projected 22 17,
  .projected 22 18,
  .projected 22 19,
  .projected 22 20,
  .projected 22 21,
  .projected 22 22,
  .projected 22 23,
  .projected 22 24,
  .projected 22 25,
  .projected 22 26,
  .projected 22 27,
  .projected 22 28,
  .projected 22 29,
  .projected 22 30,
  .projected 22 31,
  .projected 22 32,
  .projected 22 33,
  .projected 22 34,
  .projected 22 35,
  .projected 22 36,
  .projected 22 37,
  .projected 22 38,
  .projected 22 39,
  .projected 22 40]

def eightModel_2773_2857 : Sat.Fmla := eightRefs_2773_2857.map eightInterpret

theorem eightMap_2773_2857 : eightRefs_2773_2857.map eightInterpret = eightModel_2773_2857 := rfl

theorem eightEq_2773_2857 : eightModel_2773_2857 = ThirteenPhaseSAT.eight_refutation.node_2773_2857 := by
  rfl

def eightRefs_2689_2857 : List (ClauseReference 52) := eightRefs_2689_2773 ++ eightRefs_2773_2857

def eightModel_2689_2857 : Sat.Fmla := eightModel_2689_2773 ++ eightModel_2773_2857

theorem eightMap_2689_2857 : eightRefs_2689_2857.map eightInterpret = eightModel_2689_2857 := by
  change (eightRefs_2689_2773 ++ eightRefs_2773_2857).map eightInterpret = eightModel_2689_2773 ++ eightModel_2773_2857
  rw [List.map_append, eightMap_2689_2773, eightMap_2773_2857]

theorem eightEq_2689_2857 : eightModel_2689_2857 = ThirteenPhaseSAT.eight_refutation.node_2689_2857 := by
  change eightModel_2689_2773 ++ eightModel_2773_2857 =
    ThirteenPhaseSAT.eight_refutation.node_2689_2773 ++
      ThirteenPhaseSAT.eight_refutation.node_2773_2857
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2689_2773 eightEq_2773_2857

def eightRefs_2857_2941 : List (ClauseReference 52) := [
  .projected 22 41,
  .projected 22 42,
  .projected 22 43,
  .projected 22 44,
  .projected 22 45,
  .projected 22 46,
  .projected 22 47,
  .projected 22 48,
  .projected 22 49,
  .projected 22 50,
  .projected 22 51,
  .projected 22 52,
  .projected 22 53,
  .projected 22 54,
  .projected 22 55,
  .projected 22 56,
  .projected 22 57,
  .projected 22 58,
  .projected 22 59,
  .projected 22 60,
  .projected 22 61,
  .projected 22 62,
  .projected 22 63,
  .projected 22 64,
  .projected 22 65,
  .projected 22 66,
  .projected 22 67,
  .projected 22 68,
  .projected 22 69,
  .projected 22 70,
  .projected 22 71,
  .projected 22 72,
  .projected 22 73,
  .projected 22 74,
  .projected 22 75,
  .projected 22 76,
  .projected 22 77,
  .projected 22 78,
  .projected 22 79,
  .projected 22 80,
  .projected 22 81,
  .projected 22 82,
  .projected 22 83,
  .projected 22 84,
  .projected 22 85,
  .projected 22 86,
  .projected 22 87,
  .projected 22 88,
  .projected 22 89,
  .projected 22 90,
  .projected 22 91,
  .projected 22 92,
  .projected 22 93,
  .projected 22 94,
  .projected 22 95,
  .projected 22 96,
  .projected 22 97,
  .projected 22 98,
  .projected 22 99,
  .projected 22 100,
  .projected 22 101,
  .projected 22 102,
  .projected 22 103,
  .projected 22 104,
  .projected 22 105,
  .projected 22 106,
  .projected 22 107,
  .projected 22 108,
  .projected 22 109,
  .projected 22 110,
  .projected 22 111,
  .projected 22 112,
  .projected 22 113,
  .projected 22 114,
  .projected 22 115,
  .projected 22 116,
  .projected 22 117,
  .projected 22 118,
  .projected 22 119,
  .projected 22 120,
  .projected 22 121,
  .projected 22 122,
  .projected 22 123,
  .projected 22 124]

def eightModel_2857_2941 : Sat.Fmla := eightRefs_2857_2941.map eightInterpret

theorem eightMap_2857_2941 : eightRefs_2857_2941.map eightInterpret = eightModel_2857_2941 := rfl

theorem eightEq_2857_2941 : eightModel_2857_2941 = ThirteenPhaseSAT.eight_refutation.node_2857_2941 := by
  rfl

def eightRefs_2941_3025 : List (ClauseReference 52) := [
  .projected 22 125,
  .projected 22 126,
  .projected 22 127,
  .projected 23 0,
  .projected 23 1,
  .projected 23 2,
  .projected 23 3,
  .projected 23 4,
  .projected 23 5,
  .projected 23 6,
  .projected 23 7,
  .projected 23 8,
  .projected 23 9,
  .projected 23 10,
  .projected 23 11,
  .projected 23 12,
  .projected 23 13,
  .projected 23 14,
  .projected 23 15,
  .projected 23 16,
  .projected 23 17,
  .projected 23 18,
  .projected 23 19,
  .projected 23 20,
  .projected 23 21,
  .projected 23 22,
  .projected 23 23,
  .projected 23 24,
  .projected 23 25,
  .projected 23 26,
  .projected 23 27,
  .projected 23 28,
  .projected 23 29,
  .projected 23 30,
  .projected 23 31,
  .projected 23 32,
  .projected 23 33,
  .projected 23 34,
  .projected 23 35,
  .projected 23 36,
  .projected 23 37,
  .projected 23 38,
  .projected 23 39,
  .projected 23 40,
  .projected 23 41,
  .projected 23 42,
  .projected 23 43,
  .projected 23 44,
  .projected 23 45,
  .projected 23 46,
  .projected 23 47,
  .projected 23 48,
  .projected 23 49,
  .projected 23 50,
  .projected 23 51,
  .projected 23 52,
  .projected 23 53,
  .projected 23 54,
  .projected 23 55,
  .projected 23 56,
  .projected 23 57,
  .projected 23 58,
  .projected 23 59,
  .projected 23 60,
  .projected 23 61,
  .projected 23 62,
  .projected 23 63,
  .projected 23 64,
  .projected 23 65,
  .projected 23 66,
  .projected 23 67,
  .projected 23 68,
  .projected 23 69,
  .projected 23 70,
  .projected 23 71,
  .projected 23 72,
  .projected 23 73,
  .projected 23 74,
  .projected 23 75,
  .projected 23 76,
  .projected 23 77,
  .projected 23 78,
  .projected 23 79,
  .projected 23 80]

def eightModel_2941_3025 : Sat.Fmla := eightRefs_2941_3025.map eightInterpret

theorem eightMap_2941_3025 : eightRefs_2941_3025.map eightInterpret = eightModel_2941_3025 := rfl

theorem eightEq_2941_3025 : eightModel_2941_3025 = ThirteenPhaseSAT.eight_refutation.node_2941_3025 := by
  rfl

def eightRefs_2857_3025 : List (ClauseReference 52) := eightRefs_2857_2941 ++ eightRefs_2941_3025

def eightModel_2857_3025 : Sat.Fmla := eightModel_2857_2941 ++ eightModel_2941_3025

theorem eightMap_2857_3025 : eightRefs_2857_3025.map eightInterpret = eightModel_2857_3025 := by
  change (eightRefs_2857_2941 ++ eightRefs_2941_3025).map eightInterpret = eightModel_2857_2941 ++ eightModel_2941_3025
  rw [List.map_append, eightMap_2857_2941, eightMap_2941_3025]

theorem eightEq_2857_3025 : eightModel_2857_3025 = ThirteenPhaseSAT.eight_refutation.node_2857_3025 := by
  change eightModel_2857_2941 ++ eightModel_2941_3025 =
    ThirteenPhaseSAT.eight_refutation.node_2857_2941 ++
      ThirteenPhaseSAT.eight_refutation.node_2941_3025
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2857_2941 eightEq_2941_3025

def eightRefs_2689_3025 : List (ClauseReference 52) := eightRefs_2689_2857 ++ eightRefs_2857_3025

def eightModel_2689_3025 : Sat.Fmla := eightModel_2689_2857 ++ eightModel_2857_3025

theorem eightMap_2689_3025 : eightRefs_2689_3025.map eightInterpret = eightModel_2689_3025 := by
  change (eightRefs_2689_2857 ++ eightRefs_2857_3025).map eightInterpret = eightModel_2689_2857 ++ eightModel_2857_3025
  rw [List.map_append, eightMap_2689_2857, eightMap_2857_3025]

theorem eightEq_2689_3025 : eightModel_2689_3025 = ThirteenPhaseSAT.eight_refutation.node_2689_3025 := by
  change eightModel_2689_2857 ++ eightModel_2857_3025 =
    ThirteenPhaseSAT.eight_refutation.node_2689_2857 ++
      ThirteenPhaseSAT.eight_refutation.node_2857_3025
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2689_2857 eightEq_2857_3025

def eightRefs_3025_3109 : List (ClauseReference 52) := [
  .projected 23 81,
  .projected 23 82,
  .projected 23 83,
  .projected 23 84,
  .projected 23 85,
  .projected 23 86,
  .projected 23 87,
  .projected 23 88,
  .projected 23 89,
  .projected 23 90,
  .projected 23 91,
  .projected 23 92,
  .projected 23 93,
  .projected 23 94,
  .projected 23 95,
  .projected 23 96,
  .projected 23 97,
  .projected 23 98,
  .projected 23 99,
  .projected 23 100,
  .projected 23 101,
  .projected 23 102,
  .projected 23 103,
  .projected 23 104,
  .projected 23 105,
  .projected 23 106,
  .projected 23 107,
  .projected 23 108,
  .projected 23 109,
  .projected 23 110,
  .projected 23 111,
  .projected 23 112,
  .projected 23 113,
  .projected 23 114,
  .projected 23 115,
  .projected 23 116,
  .projected 23 117,
  .projected 23 118,
  .projected 23 119,
  .projected 23 120,
  .projected 23 121,
  .projected 23 122,
  .projected 23 123,
  .projected 23 124,
  .projected 23 125,
  .projected 23 126,
  .projected 23 127,
  .projected 24 0,
  .projected 24 1,
  .projected 24 2,
  .projected 24 3,
  .projected 24 4,
  .projected 24 5,
  .projected 24 6,
  .projected 24 7,
  .projected 24 8,
  .projected 24 9,
  .projected 24 10,
  .projected 24 11,
  .projected 24 12,
  .projected 24 13,
  .projected 24 14,
  .projected 24 15,
  .projected 24 16,
  .projected 24 17,
  .projected 24 18,
  .projected 24 19,
  .projected 24 20,
  .projected 24 21,
  .projected 24 22,
  .projected 24 23,
  .projected 24 24,
  .projected 24 25,
  .projected 24 26,
  .projected 24 27,
  .projected 24 28,
  .projected 24 29,
  .projected 24 30,
  .projected 24 31,
  .projected 24 32,
  .projected 24 33,
  .projected 24 34,
  .projected 24 35,
  .projected 24 36]

def eightModel_3025_3109 : Sat.Fmla := eightRefs_3025_3109.map eightInterpret

theorem eightMap_3025_3109 : eightRefs_3025_3109.map eightInterpret = eightModel_3025_3109 := rfl

theorem eightEq_3025_3109 : eightModel_3025_3109 = ThirteenPhaseSAT.eight_refutation.node_3025_3109 := by
  rfl

def eightRefs_3109_3193 : List (ClauseReference 52) := [
  .projected 24 37,
  .projected 24 38,
  .projected 24 39,
  .projected 24 40,
  .projected 24 41,
  .projected 24 42,
  .projected 24 43,
  .projected 24 44,
  .projected 24 45,
  .projected 24 46,
  .projected 24 47,
  .projected 24 48,
  .projected 24 49,
  .projected 24 50,
  .projected 24 51,
  .projected 24 52,
  .projected 24 53,
  .projected 24 54,
  .projected 24 55,
  .projected 24 56,
  .projected 24 57,
  .projected 24 58,
  .projected 24 59,
  .projected 24 60,
  .projected 24 61,
  .projected 24 62,
  .projected 24 63,
  .projected 24 64,
  .projected 24 65,
  .projected 24 66,
  .projected 24 67,
  .projected 24 68,
  .projected 24 69,
  .projected 24 70,
  .projected 24 71,
  .projected 24 72,
  .projected 24 73,
  .projected 24 74,
  .projected 24 75,
  .projected 24 76,
  .projected 24 77,
  .projected 24 78,
  .projected 24 79,
  .projected 24 80,
  .projected 24 81,
  .projected 24 82,
  .projected 24 83,
  .projected 24 84,
  .projected 24 85,
  .projected 24 86,
  .projected 24 87,
  .projected 24 88,
  .projected 24 89,
  .projected 24 90,
  .projected 24 91,
  .projected 24 92,
  .projected 24 93,
  .projected 24 94,
  .projected 24 95,
  .projected 24 96,
  .projected 24 97,
  .projected 24 98,
  .projected 24 99,
  .projected 24 100,
  .projected 24 101,
  .projected 24 102,
  .projected 24 103,
  .projected 24 104,
  .projected 24 105,
  .projected 24 106,
  .projected 24 107,
  .projected 24 108,
  .projected 24 109,
  .projected 24 110,
  .projected 24 111,
  .projected 24 112,
  .projected 24 113,
  .projected 24 114,
  .projected 24 115,
  .projected 24 116,
  .projected 24 117,
  .projected 24 118,
  .projected 24 119,
  .projected 24 120]

def eightModel_3109_3193 : Sat.Fmla := eightRefs_3109_3193.map eightInterpret

theorem eightMap_3109_3193 : eightRefs_3109_3193.map eightInterpret = eightModel_3109_3193 := rfl

theorem eightEq_3109_3193 : eightModel_3109_3193 = ThirteenPhaseSAT.eight_refutation.node_3109_3193 := by
  rfl

def eightRefs_3025_3193 : List (ClauseReference 52) := eightRefs_3025_3109 ++ eightRefs_3109_3193

def eightModel_3025_3193 : Sat.Fmla := eightModel_3025_3109 ++ eightModel_3109_3193

theorem eightMap_3025_3193 : eightRefs_3025_3193.map eightInterpret = eightModel_3025_3193 := by
  change (eightRefs_3025_3109 ++ eightRefs_3109_3193).map eightInterpret = eightModel_3025_3109 ++ eightModel_3109_3193
  rw [List.map_append, eightMap_3025_3109, eightMap_3109_3193]

theorem eightEq_3025_3193 : eightModel_3025_3193 = ThirteenPhaseSAT.eight_refutation.node_3025_3193 := by
  change eightModel_3025_3109 ++ eightModel_3109_3193 =
    ThirteenPhaseSAT.eight_refutation.node_3025_3109 ++
      ThirteenPhaseSAT.eight_refutation.node_3109_3193
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3025_3109 eightEq_3109_3193

def eightRefs_3193_3277 : List (ClauseReference 52) := [
  .projected 24 121,
  .projected 24 122,
  .projected 24 123,
  .projected 24 124,
  .projected 24 125,
  .projected 24 126,
  .projected 24 127,
  .projected 25 0,
  .projected 25 1,
  .projected 25 2,
  .projected 25 3,
  .projected 25 4,
  .projected 25 5,
  .projected 25 6,
  .projected 25 7,
  .projected 25 8,
  .projected 25 9,
  .projected 25 10,
  .projected 25 11,
  .projected 25 12,
  .projected 25 13,
  .projected 25 14,
  .projected 25 15,
  .projected 25 16,
  .projected 25 17,
  .projected 25 18,
  .projected 25 19,
  .projected 25 20,
  .projected 25 21,
  .projected 25 22,
  .projected 25 23,
  .projected 25 24,
  .projected 25 25,
  .projected 25 26,
  .projected 25 27,
  .projected 25 28,
  .projected 25 29,
  .projected 25 30,
  .projected 25 31,
  .projected 25 32,
  .projected 25 33,
  .projected 25 34,
  .projected 25 35,
  .projected 25 36,
  .projected 25 37,
  .projected 25 38,
  .projected 25 39,
  .projected 25 40,
  .projected 25 41,
  .projected 25 42,
  .projected 25 43,
  .projected 25 44,
  .projected 25 45,
  .projected 25 46,
  .projected 25 47,
  .projected 25 48,
  .projected 25 49,
  .projected 25 50,
  .projected 25 51,
  .projected 25 52,
  .projected 25 53,
  .projected 25 54,
  .projected 25 55,
  .projected 25 56,
  .projected 25 57,
  .projected 25 58,
  .projected 25 59,
  .projected 25 60,
  .projected 25 61,
  .projected 25 62,
  .projected 25 63,
  .projected 25 64,
  .projected 25 65,
  .projected 25 66,
  .projected 25 67,
  .projected 25 68,
  .projected 25 69,
  .projected 25 70,
  .projected 25 71,
  .projected 25 72,
  .projected 25 73,
  .projected 25 74,
  .projected 25 75,
  .projected 25 76]

def eightModel_3193_3277 : Sat.Fmla := eightRefs_3193_3277.map eightInterpret

theorem eightMap_3193_3277 : eightRefs_3193_3277.map eightInterpret = eightModel_3193_3277 := rfl

theorem eightEq_3193_3277 : eightModel_3193_3277 = ThirteenPhaseSAT.eight_refutation.node_3193_3277 := by
  rfl

def eightRefs_3277_3361 : List (ClauseReference 52) := [
  .projected 25 77,
  .projected 25 78,
  .projected 25 79,
  .projected 25 80,
  .projected 25 81,
  .projected 25 82,
  .projected 25 83,
  .projected 25 84,
  .projected 25 85,
  .projected 25 86,
  .projected 25 87,
  .projected 25 88,
  .projected 25 89,
  .projected 25 90,
  .projected 25 91,
  .projected 25 92,
  .projected 25 93,
  .projected 25 94,
  .projected 25 95,
  .projected 25 96,
  .projected 25 97,
  .projected 25 98,
  .projected 25 99,
  .projected 25 100,
  .projected 25 101,
  .projected 25 102,
  .projected 25 103,
  .projected 25 104,
  .projected 25 105,
  .projected 25 106,
  .projected 25 107,
  .projected 25 108,
  .projected 25 109,
  .projected 25 110,
  .projected 25 111,
  .projected 25 112,
  .projected 25 113,
  .projected 25 114,
  .projected 25 115,
  .projected 25 116,
  .projected 25 117,
  .projected 25 118,
  .projected 25 119,
  .projected 25 120,
  .projected 25 121,
  .projected 25 122,
  .projected 25 123,
  .projected 25 124,
  .projected 25 125,
  .projected 25 126,
  .projected 25 127,
  .projected 26 0,
  .projected 26 1,
  .projected 26 2,
  .projected 26 3,
  .projected 26 4,
  .projected 26 5,
  .projected 26 6,
  .projected 26 7,
  .projected 26 8,
  .projected 26 9,
  .projected 26 10,
  .projected 26 11,
  .projected 26 12,
  .projected 26 13,
  .projected 26 14,
  .projected 26 15,
  .projected 26 16,
  .projected 26 17,
  .projected 26 18,
  .projected 26 19,
  .projected 26 20,
  .projected 26 21,
  .projected 26 22,
  .projected 26 23,
  .projected 26 24,
  .projected 26 25,
  .projected 26 26,
  .projected 26 27,
  .projected 26 28,
  .projected 26 29,
  .projected 26 30,
  .projected 26 31,
  .projected 26 32]

def eightModel_3277_3361 : Sat.Fmla := eightRefs_3277_3361.map eightInterpret

theorem eightMap_3277_3361 : eightRefs_3277_3361.map eightInterpret = eightModel_3277_3361 := rfl

theorem eightEq_3277_3361 : eightModel_3277_3361 = ThirteenPhaseSAT.eight_refutation.node_3277_3361 := by
  rfl

def eightRefs_3193_3361 : List (ClauseReference 52) := eightRefs_3193_3277 ++ eightRefs_3277_3361

def eightModel_3193_3361 : Sat.Fmla := eightModel_3193_3277 ++ eightModel_3277_3361

theorem eightMap_3193_3361 : eightRefs_3193_3361.map eightInterpret = eightModel_3193_3361 := by
  change (eightRefs_3193_3277 ++ eightRefs_3277_3361).map eightInterpret = eightModel_3193_3277 ++ eightModel_3277_3361
  rw [List.map_append, eightMap_3193_3277, eightMap_3277_3361]

theorem eightEq_3193_3361 : eightModel_3193_3361 = ThirteenPhaseSAT.eight_refutation.node_3193_3361 := by
  change eightModel_3193_3277 ++ eightModel_3277_3361 =
    ThirteenPhaseSAT.eight_refutation.node_3193_3277 ++
      ThirteenPhaseSAT.eight_refutation.node_3277_3361
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3193_3277 eightEq_3277_3361

def eightRefs_3025_3361 : List (ClauseReference 52) := eightRefs_3025_3193 ++ eightRefs_3193_3361

def eightModel_3025_3361 : Sat.Fmla := eightModel_3025_3193 ++ eightModel_3193_3361

theorem eightMap_3025_3361 : eightRefs_3025_3361.map eightInterpret = eightModel_3025_3361 := by
  change (eightRefs_3025_3193 ++ eightRefs_3193_3361).map eightInterpret = eightModel_3025_3193 ++ eightModel_3193_3361
  rw [List.map_append, eightMap_3025_3193, eightMap_3193_3361]

theorem eightEq_3025_3361 : eightModel_3025_3361 = ThirteenPhaseSAT.eight_refutation.node_3025_3361 := by
  change eightModel_3025_3193 ++ eightModel_3193_3361 =
    ThirteenPhaseSAT.eight_refutation.node_3025_3193 ++
      ThirteenPhaseSAT.eight_refutation.node_3193_3361
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3025_3193 eightEq_3193_3361

def eightRefs_2689_3361 : List (ClauseReference 52) := eightRefs_2689_3025 ++ eightRefs_3025_3361

def eightModel_2689_3361 : Sat.Fmla := eightModel_2689_3025 ++ eightModel_3025_3361

theorem eightMap_2689_3361 : eightRefs_2689_3361.map eightInterpret = eightModel_2689_3361 := by
  change (eightRefs_2689_3025 ++ eightRefs_3025_3361).map eightInterpret = eightModel_2689_3025 ++ eightModel_3025_3361
  rw [List.map_append, eightMap_2689_3025, eightMap_3025_3361]

theorem eightEq_2689_3361 : eightModel_2689_3361 = ThirteenPhaseSAT.eight_refutation.node_2689_3361 := by
  change eightModel_2689_3025 ++ eightModel_3025_3361 =
    ThirteenPhaseSAT.eight_refutation.node_2689_3025 ++
      ThirteenPhaseSAT.eight_refutation.node_3025_3361
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2689_3025 eightEq_3025_3361

def eightRefs_3361_3445 : List (ClauseReference 52) := [
  .projected 26 33,
  .projected 26 34,
  .projected 26 35,
  .projected 26 36,
  .projected 26 37,
  .projected 26 38,
  .projected 26 39,
  .projected 26 40,
  .projected 26 41,
  .projected 26 42,
  .projected 26 43,
  .projected 26 44,
  .projected 26 45,
  .projected 26 46,
  .projected 26 47,
  .projected 26 48,
  .projected 26 49,
  .projected 26 50,
  .projected 26 51,
  .projected 26 52,
  .projected 26 53,
  .projected 26 54,
  .projected 26 55,
  .projected 26 56,
  .projected 26 57,
  .projected 26 58,
  .projected 26 59,
  .projected 26 60,
  .projected 26 61,
  .projected 26 62,
  .projected 26 63,
  .projected 26 64,
  .projected 26 65,
  .projected 26 66,
  .projected 26 67,
  .projected 26 68,
  .projected 26 69,
  .projected 26 70,
  .projected 26 71,
  .projected 26 72,
  .projected 26 73,
  .projected 26 74,
  .projected 26 75,
  .projected 26 76,
  .projected 26 77,
  .projected 26 78,
  .projected 26 79,
  .projected 26 80,
  .projected 26 81,
  .projected 26 82,
  .projected 26 83,
  .projected 26 84,
  .projected 26 85,
  .projected 26 86,
  .projected 26 87,
  .projected 26 88,
  .projected 26 89,
  .projected 26 90,
  .projected 26 91,
  .projected 26 92,
  .projected 26 93,
  .projected 26 94,
  .projected 26 95,
  .projected 26 96,
  .projected 26 97,
  .projected 26 98,
  .projected 26 99,
  .projected 26 100,
  .projected 26 101,
  .projected 26 102,
  .projected 26 103,
  .projected 26 104,
  .projected 26 105,
  .projected 26 106,
  .projected 26 107,
  .projected 26 108,
  .projected 26 109,
  .projected 26 110,
  .projected 26 111,
  .projected 26 112,
  .projected 26 113,
  .projected 26 114,
  .projected 26 115,
  .projected 26 116]

def eightModel_3361_3445 : Sat.Fmla := eightRefs_3361_3445.map eightInterpret

theorem eightMap_3361_3445 : eightRefs_3361_3445.map eightInterpret = eightModel_3361_3445 := rfl

theorem eightEq_3361_3445 : eightModel_3361_3445 = ThirteenPhaseSAT.eight_refutation.node_3361_3445 := by
  rfl

def eightRefs_3445_3529 : List (ClauseReference 52) := [
  .projected 26 117,
  .projected 26 118,
  .projected 26 119,
  .projected 26 120,
  .projected 26 121,
  .projected 26 122,
  .projected 26 123,
  .projected 26 124,
  .projected 26 125,
  .projected 26 126,
  .projected 26 127,
  .projected 27 0,
  .projected 27 1,
  .projected 27 2,
  .projected 27 3,
  .projected 27 4,
  .projected 27 5,
  .projected 27 6,
  .projected 27 7,
  .projected 27 8,
  .projected 27 9,
  .projected 27 10,
  .projected 27 11,
  .projected 27 12,
  .projected 27 13,
  .projected 27 14,
  .projected 27 15,
  .projected 27 16,
  .projected 27 17,
  .projected 27 18,
  .projected 27 19,
  .projected 27 20,
  .projected 27 21,
  .projected 27 22,
  .projected 27 23,
  .projected 27 24,
  .projected 27 25,
  .projected 27 26,
  .projected 27 27,
  .projected 27 28,
  .projected 27 29,
  .projected 27 30,
  .projected 27 31,
  .projected 27 32,
  .projected 27 33,
  .projected 27 34,
  .projected 27 35,
  .projected 27 36,
  .projected 27 37,
  .projected 27 38,
  .projected 27 39,
  .projected 27 40,
  .projected 27 41,
  .projected 27 42,
  .projected 27 43,
  .projected 27 44,
  .projected 27 45,
  .projected 27 46,
  .projected 27 47,
  .projected 27 48,
  .projected 27 49,
  .projected 27 50,
  .projected 27 51,
  .projected 27 52,
  .projected 27 53,
  .projected 27 54,
  .projected 27 55,
  .projected 27 56,
  .projected 27 57,
  .projected 27 58,
  .projected 27 59,
  .projected 27 60,
  .projected 27 61,
  .projected 27 62,
  .projected 27 63,
  .projected 27 64,
  .projected 27 65,
  .projected 27 66,
  .projected 27 67,
  .projected 27 68,
  .projected 27 69,
  .projected 27 70,
  .projected 27 71,
  .projected 27 72]

def eightModel_3445_3529 : Sat.Fmla := eightRefs_3445_3529.map eightInterpret

theorem eightMap_3445_3529 : eightRefs_3445_3529.map eightInterpret = eightModel_3445_3529 := rfl

theorem eightEq_3445_3529 : eightModel_3445_3529 = ThirteenPhaseSAT.eight_refutation.node_3445_3529 := by
  rfl

def eightRefs_3361_3529 : List (ClauseReference 52) := eightRefs_3361_3445 ++ eightRefs_3445_3529

def eightModel_3361_3529 : Sat.Fmla := eightModel_3361_3445 ++ eightModel_3445_3529

theorem eightMap_3361_3529 : eightRefs_3361_3529.map eightInterpret = eightModel_3361_3529 := by
  change (eightRefs_3361_3445 ++ eightRefs_3445_3529).map eightInterpret = eightModel_3361_3445 ++ eightModel_3445_3529
  rw [List.map_append, eightMap_3361_3445, eightMap_3445_3529]

theorem eightEq_3361_3529 : eightModel_3361_3529 = ThirteenPhaseSAT.eight_refutation.node_3361_3529 := by
  change eightModel_3361_3445 ++ eightModel_3445_3529 =
    ThirteenPhaseSAT.eight_refutation.node_3361_3445 ++
      ThirteenPhaseSAT.eight_refutation.node_3445_3529
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3361_3445 eightEq_3445_3529

def eightRefs_3529_3613 : List (ClauseReference 52) := [
  .projected 27 73,
  .projected 27 74,
  .projected 27 75,
  .projected 27 76,
  .projected 27 77,
  .projected 27 78,
  .projected 27 79,
  .projected 27 80,
  .projected 27 81,
  .projected 27 82,
  .projected 27 83,
  .projected 27 84,
  .projected 27 85,
  .projected 27 86,
  .projected 27 87,
  .projected 27 88,
  .projected 27 89,
  .projected 27 90,
  .projected 27 91,
  .projected 27 92,
  .projected 27 93,
  .projected 27 94,
  .projected 27 95,
  .projected 27 96,
  .projected 27 97,
  .projected 27 98,
  .projected 27 99,
  .projected 27 100,
  .projected 27 101,
  .projected 27 102,
  .projected 27 103,
  .projected 27 104,
  .projected 27 105,
  .projected 27 106,
  .projected 27 107,
  .projected 27 108,
  .projected 27 109,
  .projected 27 110,
  .projected 27 111,
  .projected 27 112,
  .projected 27 113,
  .projected 27 114,
  .projected 27 115,
  .projected 27 116,
  .projected 27 117,
  .projected 27 118,
  .projected 27 119,
  .projected 27 120,
  .projected 27 121,
  .projected 27 122,
  .projected 27 123,
  .projected 27 124,
  .projected 27 125,
  .projected 27 126,
  .projected 27 127,
  .projected 28 0,
  .projected 28 1,
  .projected 28 2,
  .projected 28 3,
  .projected 28 4,
  .projected 28 5,
  .projected 28 6,
  .projected 28 7,
  .projected 28 8,
  .projected 28 9,
  .projected 28 10,
  .projected 28 11,
  .projected 28 12,
  .projected 28 13,
  .projected 28 14,
  .projected 28 15,
  .projected 28 16,
  .projected 28 17,
  .projected 28 18,
  .projected 28 19,
  .projected 28 20,
  .projected 28 21,
  .projected 28 22,
  .projected 28 23,
  .projected 28 24,
  .projected 28 25,
  .projected 28 26,
  .projected 28 27,
  .projected 28 28]

def eightModel_3529_3613 : Sat.Fmla := eightRefs_3529_3613.map eightInterpret

theorem eightMap_3529_3613 : eightRefs_3529_3613.map eightInterpret = eightModel_3529_3613 := rfl

theorem eightEq_3529_3613 : eightModel_3529_3613 = ThirteenPhaseSAT.eight_refutation.node_3529_3613 := by
  rfl

def eightRefs_3613_3697 : List (ClauseReference 52) := [
  .projected 28 29,
  .projected 28 30,
  .projected 28 31,
  .projected 28 32,
  .projected 28 33,
  .projected 28 34,
  .projected 28 35,
  .projected 28 36,
  .projected 28 37,
  .projected 28 38,
  .projected 28 39,
  .projected 28 40,
  .projected 28 41,
  .projected 28 42,
  .projected 28 43,
  .projected 28 44,
  .projected 28 45,
  .projected 28 46,
  .projected 28 47,
  .projected 28 48,
  .projected 28 49,
  .projected 28 50,
  .projected 28 51,
  .projected 28 52,
  .projected 28 53,
  .projected 28 54,
  .projected 28 55,
  .projected 28 56,
  .projected 28 57,
  .projected 28 58,
  .projected 28 59,
  .projected 28 60,
  .projected 28 61,
  .projected 28 62,
  .projected 28 63,
  .projected 28 64,
  .projected 28 65,
  .projected 28 66,
  .projected 28 67,
  .projected 28 68,
  .projected 28 69,
  .projected 28 70,
  .projected 28 71,
  .projected 28 72,
  .projected 28 73,
  .projected 28 74,
  .projected 28 75,
  .projected 28 76,
  .projected 28 77,
  .projected 28 78,
  .projected 28 79,
  .projected 28 80,
  .projected 28 81,
  .projected 28 82,
  .projected 28 83,
  .projected 28 84,
  .projected 28 85,
  .projected 28 86,
  .projected 28 87,
  .projected 28 88,
  .projected 28 89,
  .projected 28 90,
  .projected 28 91,
  .projected 28 92,
  .projected 28 93,
  .projected 28 94,
  .projected 28 95,
  .projected 28 96,
  .projected 28 97,
  .projected 28 98,
  .projected 28 99,
  .projected 28 100,
  .projected 28 101,
  .projected 28 102,
  .projected 28 103,
  .projected 28 104,
  .projected 28 105,
  .projected 28 106,
  .projected 28 107,
  .projected 28 108,
  .projected 28 109,
  .projected 28 110,
  .projected 28 111,
  .projected 28 112]

def eightModel_3613_3697 : Sat.Fmla := eightRefs_3613_3697.map eightInterpret

theorem eightMap_3613_3697 : eightRefs_3613_3697.map eightInterpret = eightModel_3613_3697 := rfl

theorem eightEq_3613_3697 : eightModel_3613_3697 = ThirteenPhaseSAT.eight_refutation.node_3613_3697 := by
  rfl

def eightRefs_3529_3697 : List (ClauseReference 52) := eightRefs_3529_3613 ++ eightRefs_3613_3697

def eightModel_3529_3697 : Sat.Fmla := eightModel_3529_3613 ++ eightModel_3613_3697

theorem eightMap_3529_3697 : eightRefs_3529_3697.map eightInterpret = eightModel_3529_3697 := by
  change (eightRefs_3529_3613 ++ eightRefs_3613_3697).map eightInterpret = eightModel_3529_3613 ++ eightModel_3613_3697
  rw [List.map_append, eightMap_3529_3613, eightMap_3613_3697]

theorem eightEq_3529_3697 : eightModel_3529_3697 = ThirteenPhaseSAT.eight_refutation.node_3529_3697 := by
  change eightModel_3529_3613 ++ eightModel_3613_3697 =
    ThirteenPhaseSAT.eight_refutation.node_3529_3613 ++
      ThirteenPhaseSAT.eight_refutation.node_3613_3697
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3529_3613 eightEq_3613_3697

def eightRefs_3361_3697 : List (ClauseReference 52) := eightRefs_3361_3529 ++ eightRefs_3529_3697

def eightModel_3361_3697 : Sat.Fmla := eightModel_3361_3529 ++ eightModel_3529_3697

theorem eightMap_3361_3697 : eightRefs_3361_3697.map eightInterpret = eightModel_3361_3697 := by
  change (eightRefs_3361_3529 ++ eightRefs_3529_3697).map eightInterpret = eightModel_3361_3529 ++ eightModel_3529_3697
  rw [List.map_append, eightMap_3361_3529, eightMap_3529_3697]

theorem eightEq_3361_3697 : eightModel_3361_3697 = ThirteenPhaseSAT.eight_refutation.node_3361_3697 := by
  change eightModel_3361_3529 ++ eightModel_3529_3697 =
    ThirteenPhaseSAT.eight_refutation.node_3361_3529 ++
      ThirteenPhaseSAT.eight_refutation.node_3529_3697
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3361_3529 eightEq_3529_3697

def eightRefs_3697_3781 : List (ClauseReference 52) := [
  .projected 28 113,
  .projected 28 114,
  .projected 28 115,
  .projected 28 116,
  .projected 28 117,
  .projected 28 118,
  .projected 28 119,
  .projected 28 120,
  .projected 28 121,
  .projected 28 122,
  .projected 28 123,
  .projected 28 124,
  .projected 28 125,
  .projected 28 126,
  .projected 28 127,
  .projected 29 0,
  .projected 29 1,
  .projected 29 2,
  .projected 29 3,
  .projected 29 4,
  .projected 29 5,
  .projected 29 6,
  .projected 29 7,
  .projected 29 8,
  .projected 29 9,
  .projected 29 10,
  .projected 29 11,
  .projected 29 12,
  .projected 29 13,
  .projected 29 14,
  .projected 29 15,
  .projected 29 16,
  .projected 29 17,
  .projected 29 18,
  .projected 29 19,
  .projected 29 20,
  .projected 29 21,
  .projected 29 22,
  .projected 29 23,
  .projected 29 24,
  .projected 29 25,
  .projected 29 26,
  .projected 29 27,
  .projected 29 28,
  .projected 29 29,
  .projected 29 30,
  .projected 29 31,
  .projected 29 32,
  .projected 29 33,
  .projected 29 34,
  .projected 29 35,
  .projected 29 36,
  .projected 29 37,
  .projected 29 38,
  .projected 29 39,
  .projected 29 40,
  .projected 29 41,
  .projected 29 42,
  .projected 29 43,
  .projected 29 44,
  .projected 29 45,
  .projected 29 46,
  .projected 29 47,
  .projected 29 48,
  .projected 29 49,
  .projected 29 50,
  .projected 29 51,
  .projected 29 52,
  .projected 29 53,
  .projected 29 54,
  .projected 29 55,
  .projected 29 56,
  .projected 29 57,
  .projected 29 58,
  .projected 29 59,
  .projected 29 60,
  .projected 29 61,
  .projected 29 62,
  .projected 29 63,
  .projected 29 64,
  .projected 29 65,
  .projected 29 66,
  .projected 29 67,
  .projected 29 68]

def eightModel_3697_3781 : Sat.Fmla := eightRefs_3697_3781.map eightInterpret

theorem eightMap_3697_3781 : eightRefs_3697_3781.map eightInterpret = eightModel_3697_3781 := rfl

theorem eightEq_3697_3781 : eightModel_3697_3781 = ThirteenPhaseSAT.eight_refutation.node_3697_3781 := by
  rfl

def eightRefs_3781_3865 : List (ClauseReference 52) := [
  .projected 29 69,
  .projected 29 70,
  .projected 29 71,
  .projected 29 72,
  .projected 29 73,
  .projected 29 74,
  .projected 29 75,
  .projected 29 76,
  .projected 29 77,
  .projected 29 78,
  .projected 29 79,
  .projected 29 80,
  .projected 29 81,
  .projected 29 82,
  .projected 29 83,
  .projected 29 84,
  .projected 29 85,
  .projected 29 86,
  .projected 29 87,
  .projected 29 88,
  .projected 29 89,
  .projected 29 90,
  .projected 29 91,
  .projected 29 92,
  .projected 29 93,
  .projected 29 94,
  .projected 29 95,
  .projected 29 96,
  .projected 29 97,
  .projected 29 98,
  .projected 29 99,
  .projected 29 100,
  .projected 29 101,
  .projected 29 102,
  .projected 29 103,
  .projected 29 104,
  .projected 29 105,
  .projected 29 106,
  .projected 29 107,
  .projected 29 108,
  .projected 29 109,
  .projected 29 110,
  .projected 29 111,
  .projected 29 112,
  .projected 29 113,
  .projected 29 114,
  .projected 29 115,
  .projected 29 116,
  .projected 29 117,
  .projected 29 118,
  .projected 29 119,
  .projected 29 120,
  .projected 29 121,
  .projected 29 122,
  .projected 29 123,
  .projected 29 124,
  .projected 29 125,
  .projected 29 126,
  .projected 29 127,
  .projected 30 0,
  .projected 30 1,
  .projected 30 2,
  .projected 30 3,
  .projected 30 4,
  .projected 30 5,
  .projected 30 6,
  .projected 30 7,
  .projected 30 8,
  .projected 30 9,
  .projected 30 10,
  .projected 30 11,
  .projected 30 12,
  .projected 30 13,
  .projected 30 14,
  .projected 30 15,
  .projected 30 16,
  .projected 30 17,
  .projected 30 18,
  .projected 30 19,
  .projected 30 20,
  .projected 30 21,
  .projected 30 22,
  .projected 30 23,
  .projected 30 24]

def eightModel_3781_3865 : Sat.Fmla := eightRefs_3781_3865.map eightInterpret

theorem eightMap_3781_3865 : eightRefs_3781_3865.map eightInterpret = eightModel_3781_3865 := rfl

theorem eightEq_3781_3865 : eightModel_3781_3865 = ThirteenPhaseSAT.eight_refutation.node_3781_3865 := by
  rfl

def eightRefs_3697_3865 : List (ClauseReference 52) := eightRefs_3697_3781 ++ eightRefs_3781_3865

def eightModel_3697_3865 : Sat.Fmla := eightModel_3697_3781 ++ eightModel_3781_3865

theorem eightMap_3697_3865 : eightRefs_3697_3865.map eightInterpret = eightModel_3697_3865 := by
  change (eightRefs_3697_3781 ++ eightRefs_3781_3865).map eightInterpret = eightModel_3697_3781 ++ eightModel_3781_3865
  rw [List.map_append, eightMap_3697_3781, eightMap_3781_3865]

theorem eightEq_3697_3865 : eightModel_3697_3865 = ThirteenPhaseSAT.eight_refutation.node_3697_3865 := by
  change eightModel_3697_3781 ++ eightModel_3781_3865 =
    ThirteenPhaseSAT.eight_refutation.node_3697_3781 ++
      ThirteenPhaseSAT.eight_refutation.node_3781_3865
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3697_3781 eightEq_3781_3865

def eightRefs_3865_3949 : List (ClauseReference 52) := [
  .projected 30 25,
  .projected 30 26,
  .projected 30 27,
  .projected 30 28,
  .projected 30 29,
  .projected 30 30,
  .projected 30 31,
  .projected 30 32,
  .projected 30 33,
  .projected 30 34,
  .projected 30 35,
  .projected 30 36,
  .projected 30 37,
  .projected 30 38,
  .projected 30 39,
  .projected 30 40,
  .projected 30 41,
  .projected 30 42,
  .projected 30 43,
  .projected 30 44,
  .projected 30 45,
  .projected 30 46,
  .projected 30 47,
  .projected 30 48,
  .projected 30 49,
  .projected 30 50,
  .projected 30 51,
  .projected 30 52,
  .projected 30 53,
  .projected 30 54,
  .projected 30 55,
  .projected 30 56,
  .projected 30 57,
  .projected 30 58,
  .projected 30 59,
  .projected 30 60,
  .projected 30 61,
  .projected 30 62,
  .projected 30 63,
  .projected 30 64,
  .projected 30 65,
  .projected 30 66,
  .projected 30 67,
  .projected 30 68,
  .projected 30 69,
  .projected 30 70,
  .projected 30 71,
  .projected 30 72,
  .projected 30 73,
  .projected 30 74,
  .projected 30 75,
  .projected 30 76,
  .projected 30 77,
  .projected 30 78,
  .projected 30 79,
  .projected 30 80,
  .projected 30 81,
  .projected 30 82,
  .projected 30 83,
  .projected 30 84,
  .projected 30 85,
  .projected 30 86,
  .projected 30 87,
  .projected 30 88,
  .projected 30 89,
  .projected 30 90,
  .projected 30 91,
  .projected 30 92,
  .projected 30 93,
  .projected 30 94,
  .projected 30 95,
  .projected 30 96,
  .projected 30 97,
  .projected 30 98,
  .projected 30 99,
  .projected 30 100,
  .projected 30 101,
  .projected 30 102,
  .projected 30 103,
  .projected 30 104,
  .projected 30 105,
  .projected 30 106,
  .projected 30 107,
  .projected 30 108]

def eightModel_3865_3949 : Sat.Fmla := eightRefs_3865_3949.map eightInterpret

theorem eightMap_3865_3949 : eightRefs_3865_3949.map eightInterpret = eightModel_3865_3949 := rfl

theorem eightEq_3865_3949 : eightModel_3865_3949 = ThirteenPhaseSAT.eight_refutation.node_3865_3949 := by
  rfl

def eightRefs_3949_4033 : List (ClauseReference 52) := [
  .projected 30 109,
  .projected 30 110,
  .projected 30 111,
  .projected 30 112,
  .projected 30 113,
  .projected 30 114,
  .projected 30 115,
  .projected 30 116,
  .projected 30 117,
  .projected 30 118,
  .projected 30 119,
  .projected 30 120,
  .projected 30 121,
  .projected 30 122,
  .projected 30 123,
  .projected 30 124,
  .projected 30 125,
  .projected 30 126,
  .projected 30 127,
  .projected 31 0,
  .projected 31 1,
  .projected 31 2,
  .projected 31 3,
  .projected 31 4,
  .projected 31 5,
  .projected 31 6,
  .projected 31 7,
  .projected 31 8,
  .projected 31 9,
  .projected 31 10,
  .projected 31 11,
  .projected 31 12,
  .projected 31 13,
  .projected 31 14,
  .projected 31 15,
  .projected 31 16,
  .projected 31 17,
  .projected 31 18,
  .projected 31 19,
  .projected 31 20,
  .projected 31 21,
  .projected 31 22,
  .projected 31 23,
  .projected 31 24,
  .projected 31 25,
  .projected 31 26,
  .projected 31 27,
  .projected 31 28,
  .projected 31 29,
  .projected 31 30,
  .projected 31 31,
  .projected 31 32,
  .projected 31 33,
  .projected 31 34,
  .projected 31 35,
  .projected 31 36,
  .projected 31 37,
  .projected 31 38,
  .projected 31 39,
  .projected 31 40,
  .projected 31 41,
  .projected 31 42,
  .projected 31 43,
  .projected 31 44,
  .projected 31 45,
  .projected 31 46,
  .projected 31 47,
  .projected 31 48,
  .projected 31 49,
  .projected 31 50,
  .projected 31 51,
  .projected 31 52,
  .projected 31 53,
  .projected 31 54,
  .projected 31 55,
  .projected 31 56,
  .projected 31 57,
  .projected 31 58,
  .projected 31 59,
  .projected 31 60,
  .projected 31 61,
  .projected 31 62,
  .projected 31 63,
  .projected 31 64]

def eightModel_3949_4033 : Sat.Fmla := eightRefs_3949_4033.map eightInterpret

theorem eightMap_3949_4033 : eightRefs_3949_4033.map eightInterpret = eightModel_3949_4033 := rfl

theorem eightEq_3949_4033 : eightModel_3949_4033 = ThirteenPhaseSAT.eight_refutation.node_3949_4033 := by
  rfl

def eightRefs_3865_4033 : List (ClauseReference 52) := eightRefs_3865_3949 ++ eightRefs_3949_4033

def eightModel_3865_4033 : Sat.Fmla := eightModel_3865_3949 ++ eightModel_3949_4033

theorem eightMap_3865_4033 : eightRefs_3865_4033.map eightInterpret = eightModel_3865_4033 := by
  change (eightRefs_3865_3949 ++ eightRefs_3949_4033).map eightInterpret = eightModel_3865_3949 ++ eightModel_3949_4033
  rw [List.map_append, eightMap_3865_3949, eightMap_3949_4033]

theorem eightEq_3865_4033 : eightModel_3865_4033 = ThirteenPhaseSAT.eight_refutation.node_3865_4033 := by
  change eightModel_3865_3949 ++ eightModel_3949_4033 =
    ThirteenPhaseSAT.eight_refutation.node_3865_3949 ++
      ThirteenPhaseSAT.eight_refutation.node_3949_4033
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3865_3949 eightEq_3949_4033

def eightRefs_3697_4033 : List (ClauseReference 52) := eightRefs_3697_3865 ++ eightRefs_3865_4033

def eightModel_3697_4033 : Sat.Fmla := eightModel_3697_3865 ++ eightModel_3865_4033

theorem eightMap_3697_4033 : eightRefs_3697_4033.map eightInterpret = eightModel_3697_4033 := by
  change (eightRefs_3697_3865 ++ eightRefs_3865_4033).map eightInterpret = eightModel_3697_3865 ++ eightModel_3865_4033
  rw [List.map_append, eightMap_3697_3865, eightMap_3865_4033]

theorem eightEq_3697_4033 : eightModel_3697_4033 = ThirteenPhaseSAT.eight_refutation.node_3697_4033 := by
  change eightModel_3697_3865 ++ eightModel_3865_4033 =
    ThirteenPhaseSAT.eight_refutation.node_3697_3865 ++
      ThirteenPhaseSAT.eight_refutation.node_3865_4033
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3697_3865 eightEq_3865_4033

def eightRefs_3361_4033 : List (ClauseReference 52) := eightRefs_3361_3697 ++ eightRefs_3697_4033

def eightModel_3361_4033 : Sat.Fmla := eightModel_3361_3697 ++ eightModel_3697_4033

theorem eightMap_3361_4033 : eightRefs_3361_4033.map eightInterpret = eightModel_3361_4033 := by
  change (eightRefs_3361_3697 ++ eightRefs_3697_4033).map eightInterpret = eightModel_3361_3697 ++ eightModel_3697_4033
  rw [List.map_append, eightMap_3361_3697, eightMap_3697_4033]

theorem eightEq_3361_4033 : eightModel_3361_4033 = ThirteenPhaseSAT.eight_refutation.node_3361_4033 := by
  change eightModel_3361_3697 ++ eightModel_3697_4033 =
    ThirteenPhaseSAT.eight_refutation.node_3361_3697 ++
      ThirteenPhaseSAT.eight_refutation.node_3697_4033
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_3361_3697 eightEq_3697_4033

def eightRefs_2689_4033 : List (ClauseReference 52) := eightRefs_2689_3361 ++ eightRefs_3361_4033

def eightModel_2689_4033 : Sat.Fmla := eightModel_2689_3361 ++ eightModel_3361_4033

theorem eightMap_2689_4033 : eightRefs_2689_4033.map eightInterpret = eightModel_2689_4033 := by
  change (eightRefs_2689_3361 ++ eightRefs_3361_4033).map eightInterpret = eightModel_2689_3361 ++ eightModel_3361_4033
  rw [List.map_append, eightMap_2689_3361, eightMap_3361_4033]

theorem eightEq_2689_4033 : eightModel_2689_4033 = ThirteenPhaseSAT.eight_refutation.node_2689_4033 := by
  change eightModel_2689_3361 ++ eightModel_3361_4033 =
    ThirteenPhaseSAT.eight_refutation.node_2689_3361 ++
      ThirteenPhaseSAT.eight_refutation.node_3361_4033
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2689_3361 eightEq_3361_4033

def eightRefs_4033_4117 : List (ClauseReference 52) := [
  .projected 31 65,
  .projected 31 66,
  .projected 31 67,
  .projected 31 68,
  .projected 31 69,
  .projected 31 70,
  .projected 31 71,
  .projected 31 72,
  .projected 31 73,
  .projected 31 74,
  .projected 31 75,
  .projected 31 76,
  .projected 31 77,
  .projected 31 78,
  .projected 31 79,
  .projected 31 80,
  .projected 31 81,
  .projected 31 82,
  .projected 31 83,
  .projected 31 84,
  .projected 31 85,
  .projected 31 86,
  .projected 31 87,
  .projected 31 88,
  .projected 31 89,
  .projected 31 90,
  .projected 31 91,
  .projected 31 92,
  .projected 31 93,
  .projected 31 94,
  .projected 31 95,
  .projected 31 96,
  .projected 31 97,
  .projected 31 98,
  .projected 31 99,
  .projected 31 100,
  .projected 31 101,
  .projected 31 102,
  .projected 31 103,
  .projected 31 104,
  .projected 31 105,
  .projected 31 106,
  .projected 31 107,
  .projected 31 108,
  .projected 31 109,
  .projected 31 110,
  .projected 31 111,
  .projected 31 112,
  .projected 31 113,
  .projected 31 114,
  .projected 31 115,
  .projected 31 116,
  .projected 31 117,
  .projected 31 118,
  .projected 31 119,
  .projected 31 120,
  .projected 31 121,
  .projected 31 122,
  .projected 31 123,
  .projected 31 124,
  .projected 31 125,
  .projected 31 126,
  .projected 31 127,
  .projected 32 0,
  .projected 32 1,
  .projected 32 2,
  .projected 32 3,
  .projected 32 4,
  .projected 32 5,
  .projected 32 6,
  .projected 32 7,
  .projected 32 8,
  .projected 32 9,
  .projected 32 10,
  .projected 32 11,
  .projected 32 12,
  .projected 32 13,
  .projected 32 14,
  .projected 32 15,
  .projected 32 16,
  .projected 32 17,
  .projected 32 18,
  .projected 32 19,
  .projected 32 20]

def eightModel_4033_4117 : Sat.Fmla := eightRefs_4033_4117.map eightInterpret

theorem eightMap_4033_4117 : eightRefs_4033_4117.map eightInterpret = eightModel_4033_4117 := rfl

theorem eightEq_4033_4117 : eightModel_4033_4117 = ThirteenPhaseSAT.eight_refutation.node_4033_4117 := by
  rfl

def eightRefs_4117_4201 : List (ClauseReference 52) := [
  .projected 32 21,
  .projected 32 22,
  .projected 32 23,
  .projected 32 24,
  .projected 32 25,
  .projected 32 26,
  .projected 32 27,
  .projected 32 28,
  .projected 32 29,
  .projected 32 30,
  .projected 32 31,
  .projected 32 32,
  .projected 32 33,
  .projected 32 34,
  .projected 32 35,
  .projected 32 36,
  .projected 32 37,
  .projected 32 38,
  .projected 32 39,
  .projected 32 40,
  .projected 32 41,
  .projected 32 42,
  .projected 32 43,
  .projected 32 44,
  .projected 32 45,
  .projected 32 46,
  .projected 32 47,
  .projected 32 48,
  .projected 32 49,
  .projected 32 50,
  .projected 32 51,
  .projected 32 52,
  .projected 32 53,
  .projected 32 54,
  .projected 32 55,
  .projected 32 56,
  .projected 32 57,
  .projected 32 58,
  .projected 32 59,
  .projected 32 60,
  .projected 32 61,
  .projected 32 62,
  .projected 32 63,
  .projected 32 64,
  .projected 32 65,
  .projected 32 66,
  .projected 32 67,
  .projected 32 68,
  .projected 32 69,
  .projected 32 70,
  .projected 32 71,
  .projected 32 72,
  .projected 32 73,
  .projected 32 74,
  .projected 32 75,
  .projected 32 76,
  .projected 32 77,
  .projected 32 78,
  .projected 32 79,
  .projected 32 80,
  .projected 32 81,
  .projected 32 82,
  .projected 32 83,
  .projected 32 84,
  .projected 32 85,
  .projected 32 86,
  .projected 32 87,
  .projected 32 88,
  .projected 32 89,
  .projected 32 90,
  .projected 32 91,
  .projected 32 92,
  .projected 32 93,
  .projected 32 94,
  .projected 32 95,
  .projected 32 96,
  .projected 32 97,
  .projected 32 98,
  .projected 32 99,
  .projected 32 100,
  .projected 32 101,
  .projected 32 102,
  .projected 32 103,
  .projected 32 104]

def eightModel_4117_4201 : Sat.Fmla := eightRefs_4117_4201.map eightInterpret

theorem eightMap_4117_4201 : eightRefs_4117_4201.map eightInterpret = eightModel_4117_4201 := rfl

theorem eightEq_4117_4201 : eightModel_4117_4201 = ThirteenPhaseSAT.eight_refutation.node_4117_4201 := by
  rfl

def eightRefs_4033_4201 : List (ClauseReference 52) := eightRefs_4033_4117 ++ eightRefs_4117_4201

def eightModel_4033_4201 : Sat.Fmla := eightModel_4033_4117 ++ eightModel_4117_4201

theorem eightMap_4033_4201 : eightRefs_4033_4201.map eightInterpret = eightModel_4033_4201 := by
  change (eightRefs_4033_4117 ++ eightRefs_4117_4201).map eightInterpret = eightModel_4033_4117 ++ eightModel_4117_4201
  rw [List.map_append, eightMap_4033_4117, eightMap_4117_4201]

theorem eightEq_4033_4201 : eightModel_4033_4201 = ThirteenPhaseSAT.eight_refutation.node_4033_4201 := by
  change eightModel_4033_4117 ++ eightModel_4117_4201 =
    ThirteenPhaseSAT.eight_refutation.node_4033_4117 ++
      ThirteenPhaseSAT.eight_refutation.node_4117_4201
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4033_4117 eightEq_4117_4201

def eightRefs_4201_4285 : List (ClauseReference 52) := [
  .projected 32 105,
  .projected 32 106,
  .projected 32 107,
  .projected 32 108,
  .projected 32 109,
  .projected 32 110,
  .projected 32 111,
  .projected 32 112,
  .projected 32 113,
  .projected 32 114,
  .projected 32 115,
  .projected 32 116,
  .projected 32 117,
  .projected 32 118,
  .projected 32 119,
  .projected 32 120,
  .projected 32 121,
  .projected 32 122,
  .projected 32 123,
  .projected 32 124,
  .projected 32 125,
  .projected 32 126,
  .projected 32 127,
  .projected 33 0,
  .projected 33 1,
  .projected 33 2,
  .projected 33 3,
  .projected 33 4,
  .projected 33 5,
  .projected 33 6,
  .projected 33 7,
  .projected 33 8,
  .projected 33 9,
  .projected 33 10,
  .projected 33 11,
  .projected 33 12,
  .projected 33 13,
  .projected 33 14,
  .projected 33 15,
  .projected 33 16,
  .projected 33 17,
  .projected 33 18,
  .projected 33 19,
  .projected 33 20,
  .projected 33 21,
  .projected 33 22,
  .projected 33 23,
  .projected 33 24,
  .projected 33 25,
  .projected 33 26,
  .projected 33 27,
  .projected 33 28,
  .projected 33 29,
  .projected 33 30,
  .projected 33 31,
  .projected 33 32,
  .projected 33 33,
  .projected 33 34,
  .projected 33 35,
  .projected 33 36,
  .projected 33 37,
  .projected 33 38,
  .projected 33 39,
  .projected 33 40,
  .projected 33 41,
  .projected 33 42,
  .projected 33 43,
  .projected 33 44,
  .projected 33 45,
  .projected 33 46,
  .projected 33 47,
  .projected 33 48,
  .projected 33 49,
  .projected 33 50,
  .projected 33 51,
  .projected 33 52,
  .projected 33 53,
  .projected 33 54,
  .projected 33 55,
  .projected 33 56,
  .projected 33 57,
  .projected 33 58,
  .projected 33 59,
  .projected 33 60]

def eightModel_4201_4285 : Sat.Fmla := eightRefs_4201_4285.map eightInterpret

theorem eightMap_4201_4285 : eightRefs_4201_4285.map eightInterpret = eightModel_4201_4285 := rfl

theorem eightEq_4201_4285 : eightModel_4201_4285 = ThirteenPhaseSAT.eight_refutation.node_4201_4285 := by
  rfl

def eightRefs_4285_4369 : List (ClauseReference 52) := [
  .projected 33 61,
  .projected 33 62,
  .projected 33 63,
  .projected 33 64,
  .projected 33 65,
  .projected 33 66,
  .projected 33 67,
  .projected 33 68,
  .projected 33 69,
  .projected 33 70,
  .projected 33 71,
  .projected 33 72,
  .projected 33 73,
  .projected 33 74,
  .projected 33 75,
  .projected 33 76,
  .projected 33 77,
  .projected 33 78,
  .projected 33 79,
  .projected 33 80,
  .projected 33 81,
  .projected 33 82,
  .projected 33 83,
  .projected 33 84,
  .projected 33 85,
  .projected 33 86,
  .projected 33 87,
  .projected 33 88,
  .projected 33 89,
  .projected 33 90,
  .projected 33 91,
  .projected 33 92,
  .projected 33 93,
  .projected 33 94,
  .projected 33 95,
  .projected 33 96,
  .projected 33 97,
  .projected 33 98,
  .projected 33 99,
  .projected 33 100,
  .projected 33 101,
  .projected 33 102,
  .projected 33 103,
  .projected 33 104,
  .projected 33 105,
  .projected 33 106,
  .projected 33 107,
  .projected 33 108,
  .projected 33 109,
  .projected 33 110,
  .projected 33 111,
  .projected 33 112,
  .projected 33 113,
  .projected 33 114,
  .projected 33 115,
  .projected 33 116,
  .projected 33 117,
  .projected 33 118,
  .projected 33 119,
  .projected 33 120,
  .projected 33 121,
  .projected 33 122,
  .projected 33 123,
  .projected 33 124,
  .projected 33 125,
  .projected 33 126,
  .projected 33 127,
  .projected 34 0,
  .projected 34 1,
  .projected 34 2,
  .projected 34 3,
  .projected 34 4,
  .projected 34 5,
  .projected 34 6,
  .projected 34 7,
  .projected 34 8,
  .projected 34 9,
  .projected 34 10,
  .projected 34 11,
  .projected 34 12,
  .projected 34 13,
  .projected 34 14,
  .projected 34 15,
  .projected 34 16]

def eightModel_4285_4369 : Sat.Fmla := eightRefs_4285_4369.map eightInterpret

theorem eightMap_4285_4369 : eightRefs_4285_4369.map eightInterpret = eightModel_4285_4369 := rfl

theorem eightEq_4285_4369 : eightModel_4285_4369 = ThirteenPhaseSAT.eight_refutation.node_4285_4369 := by
  rfl

def eightRefs_4201_4369 : List (ClauseReference 52) := eightRefs_4201_4285 ++ eightRefs_4285_4369

def eightModel_4201_4369 : Sat.Fmla := eightModel_4201_4285 ++ eightModel_4285_4369

theorem eightMap_4201_4369 : eightRefs_4201_4369.map eightInterpret = eightModel_4201_4369 := by
  change (eightRefs_4201_4285 ++ eightRefs_4285_4369).map eightInterpret = eightModel_4201_4285 ++ eightModel_4285_4369
  rw [List.map_append, eightMap_4201_4285, eightMap_4285_4369]

theorem eightEq_4201_4369 : eightModel_4201_4369 = ThirteenPhaseSAT.eight_refutation.node_4201_4369 := by
  change eightModel_4201_4285 ++ eightModel_4285_4369 =
    ThirteenPhaseSAT.eight_refutation.node_4201_4285 ++
      ThirteenPhaseSAT.eight_refutation.node_4285_4369
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4201_4285 eightEq_4285_4369

def eightRefs_4033_4369 : List (ClauseReference 52) := eightRefs_4033_4201 ++ eightRefs_4201_4369

def eightModel_4033_4369 : Sat.Fmla := eightModel_4033_4201 ++ eightModel_4201_4369

theorem eightMap_4033_4369 : eightRefs_4033_4369.map eightInterpret = eightModel_4033_4369 := by
  change (eightRefs_4033_4201 ++ eightRefs_4201_4369).map eightInterpret = eightModel_4033_4201 ++ eightModel_4201_4369
  rw [List.map_append, eightMap_4033_4201, eightMap_4201_4369]

theorem eightEq_4033_4369 : eightModel_4033_4369 = ThirteenPhaseSAT.eight_refutation.node_4033_4369 := by
  change eightModel_4033_4201 ++ eightModel_4201_4369 =
    ThirteenPhaseSAT.eight_refutation.node_4033_4201 ++
      ThirteenPhaseSAT.eight_refutation.node_4201_4369
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4033_4201 eightEq_4201_4369

def eightRefs_4369_4453 : List (ClauseReference 52) := [
  .projected 34 17,
  .projected 34 18,
  .projected 34 19,
  .projected 34 20,
  .projected 34 21,
  .projected 34 22,
  .projected 34 23,
  .projected 34 24,
  .projected 34 25,
  .projected 34 26,
  .projected 34 27,
  .projected 34 28,
  .projected 34 29,
  .projected 34 30,
  .projected 34 31,
  .projected 34 32,
  .projected 34 33,
  .projected 34 34,
  .projected 34 35,
  .projected 34 36,
  .projected 34 37,
  .projected 34 38,
  .projected 34 39,
  .projected 34 40,
  .projected 34 41,
  .projected 34 42,
  .projected 34 43,
  .projected 34 44,
  .projected 34 45,
  .projected 34 46,
  .projected 34 47,
  .projected 34 48,
  .projected 34 49,
  .projected 34 50,
  .projected 34 51,
  .projected 34 52,
  .projected 34 53,
  .projected 34 54,
  .projected 34 55,
  .projected 34 56,
  .projected 34 57,
  .projected 34 58,
  .projected 34 59,
  .projected 34 60,
  .projected 34 61,
  .projected 34 62,
  .projected 34 63,
  .projected 34 64,
  .projected 34 65,
  .projected 34 66,
  .projected 34 67,
  .projected 34 68,
  .projected 34 69,
  .projected 34 70,
  .projected 34 71,
  .projected 34 72,
  .projected 34 73,
  .projected 34 74,
  .projected 34 75,
  .projected 34 76,
  .projected 34 77,
  .projected 34 78,
  .projected 34 79,
  .projected 34 80,
  .projected 34 81,
  .projected 34 82,
  .projected 34 83,
  .projected 34 84,
  .projected 34 85,
  .projected 34 86,
  .projected 34 87,
  .projected 34 88,
  .projected 34 89,
  .projected 34 90,
  .projected 34 91,
  .projected 34 92,
  .projected 34 93,
  .projected 34 94,
  .projected 34 95,
  .projected 34 96,
  .projected 34 97,
  .projected 34 98,
  .projected 34 99,
  .projected 34 100]

def eightModel_4369_4453 : Sat.Fmla := eightRefs_4369_4453.map eightInterpret

theorem eightMap_4369_4453 : eightRefs_4369_4453.map eightInterpret = eightModel_4369_4453 := rfl

theorem eightEq_4369_4453 : eightModel_4369_4453 = ThirteenPhaseSAT.eight_refutation.node_4369_4453 := by
  rfl

def eightRefs_4453_4537 : List (ClauseReference 52) := [
  .projected 34 101,
  .projected 34 102,
  .projected 34 103,
  .projected 34 104,
  .projected 34 105,
  .projected 34 106,
  .projected 34 107,
  .projected 34 108,
  .projected 34 109,
  .projected 34 110,
  .projected 34 111,
  .projected 34 112,
  .projected 34 113,
  .projected 34 114,
  .projected 34 115,
  .projected 34 116,
  .projected 34 117,
  .projected 34 118,
  .projected 34 119,
  .projected 34 120,
  .projected 34 121,
  .projected 34 122,
  .projected 34 123,
  .projected 34 124,
  .projected 34 125,
  .projected 34 126,
  .projected 34 127,
  .projected 35 0,
  .projected 35 1,
  .projected 35 2,
  .projected 35 3,
  .projected 35 4,
  .projected 35 5,
  .projected 35 6,
  .projected 35 7,
  .projected 35 8,
  .projected 35 9,
  .projected 35 10,
  .projected 35 11,
  .projected 35 12,
  .projected 35 13,
  .projected 35 14,
  .projected 35 15,
  .projected 35 16,
  .projected 35 17,
  .projected 35 18,
  .projected 35 19,
  .projected 35 20,
  .projected 35 21,
  .projected 35 22,
  .projected 35 23,
  .projected 35 24,
  .projected 35 25,
  .projected 35 26,
  .projected 35 27,
  .projected 35 28,
  .projected 35 29,
  .projected 35 30,
  .projected 35 31,
  .projected 35 32,
  .projected 35 33,
  .projected 35 34,
  .projected 35 35,
  .projected 35 36,
  .projected 35 37,
  .projected 35 38,
  .projected 35 39,
  .projected 35 40,
  .projected 35 41,
  .projected 35 42,
  .projected 35 43,
  .projected 35 44,
  .projected 35 45,
  .projected 35 46,
  .projected 35 47,
  .projected 35 48,
  .projected 35 49,
  .projected 35 50,
  .projected 35 51,
  .projected 35 52,
  .projected 35 53,
  .projected 35 54,
  .projected 35 55,
  .projected 35 56]

def eightModel_4453_4537 : Sat.Fmla := eightRefs_4453_4537.map eightInterpret

theorem eightMap_4453_4537 : eightRefs_4453_4537.map eightInterpret = eightModel_4453_4537 := rfl

theorem eightEq_4453_4537 : eightModel_4453_4537 = ThirteenPhaseSAT.eight_refutation.node_4453_4537 := by
  rfl

def eightRefs_4369_4537 : List (ClauseReference 52) := eightRefs_4369_4453 ++ eightRefs_4453_4537

def eightModel_4369_4537 : Sat.Fmla := eightModel_4369_4453 ++ eightModel_4453_4537

theorem eightMap_4369_4537 : eightRefs_4369_4537.map eightInterpret = eightModel_4369_4537 := by
  change (eightRefs_4369_4453 ++ eightRefs_4453_4537).map eightInterpret = eightModel_4369_4453 ++ eightModel_4453_4537
  rw [List.map_append, eightMap_4369_4453, eightMap_4453_4537]

theorem eightEq_4369_4537 : eightModel_4369_4537 = ThirteenPhaseSAT.eight_refutation.node_4369_4537 := by
  change eightModel_4369_4453 ++ eightModel_4453_4537 =
    ThirteenPhaseSAT.eight_refutation.node_4369_4453 ++
      ThirteenPhaseSAT.eight_refutation.node_4453_4537
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4369_4453 eightEq_4453_4537

def eightRefs_4537_4621 : List (ClauseReference 52) := [
  .projected 35 57,
  .projected 35 58,
  .projected 35 59,
  .projected 35 60,
  .projected 35 61,
  .projected 35 62,
  .projected 35 63,
  .projected 35 64,
  .projected 35 65,
  .projected 35 66,
  .projected 35 67,
  .projected 35 68,
  .projected 35 69,
  .projected 35 70,
  .projected 35 71,
  .projected 35 72,
  .projected 35 73,
  .projected 35 74,
  .projected 35 75,
  .projected 35 76,
  .projected 35 77,
  .projected 35 78,
  .projected 35 79,
  .projected 35 80,
  .projected 35 81,
  .projected 35 82,
  .projected 35 83,
  .projected 35 84,
  .projected 35 85,
  .projected 35 86,
  .projected 35 87,
  .projected 35 88,
  .projected 35 89,
  .projected 35 90,
  .projected 35 91,
  .projected 35 92,
  .projected 35 93,
  .projected 35 94,
  .projected 35 95,
  .projected 35 96,
  .projected 35 97,
  .projected 35 98,
  .projected 35 99,
  .projected 35 100,
  .projected 35 101,
  .projected 35 102,
  .projected 35 103,
  .projected 35 104,
  .projected 35 105,
  .projected 35 106,
  .projected 35 107,
  .projected 35 108,
  .projected 35 109,
  .projected 35 110,
  .projected 35 111,
  .projected 35 112,
  .projected 35 113,
  .projected 35 114,
  .projected 35 115,
  .projected 35 116,
  .projected 35 117,
  .projected 35 118,
  .projected 35 119,
  .projected 35 120,
  .projected 35 121,
  .projected 35 122,
  .projected 35 123,
  .projected 35 124,
  .projected 35 125,
  .projected 35 126,
  .projected 35 127,
  .projected 36 0,
  .projected 36 1,
  .projected 36 2,
  .projected 36 3,
  .projected 36 4,
  .projected 36 5,
  .projected 36 6,
  .projected 36 7,
  .projected 36 8,
  .projected 36 9,
  .projected 36 10,
  .projected 36 11,
  .projected 36 12]

def eightModel_4537_4621 : Sat.Fmla := eightRefs_4537_4621.map eightInterpret

theorem eightMap_4537_4621 : eightRefs_4537_4621.map eightInterpret = eightModel_4537_4621 := rfl

theorem eightEq_4537_4621 : eightModel_4537_4621 = ThirteenPhaseSAT.eight_refutation.node_4537_4621 := by
  rfl

def eightRefs_4621_4705 : List (ClauseReference 52) := [
  .projected 36 13,
  .projected 36 14,
  .projected 36 15,
  .projected 36 16,
  .projected 36 17,
  .projected 36 18,
  .projected 36 19,
  .projected 36 20,
  .projected 36 21,
  .projected 36 22,
  .projected 36 23,
  .projected 36 24,
  .projected 36 25,
  .projected 36 26,
  .projected 36 27,
  .projected 36 28,
  .projected 36 29,
  .projected 36 30,
  .projected 36 31,
  .projected 36 32,
  .projected 36 33,
  .projected 36 34,
  .projected 36 35,
  .projected 36 36,
  .projected 36 37,
  .projected 36 38,
  .projected 36 39,
  .projected 36 40,
  .projected 36 41,
  .projected 36 42,
  .projected 36 43,
  .projected 36 44,
  .projected 36 45,
  .projected 36 46,
  .projected 36 47,
  .projected 36 48,
  .projected 36 49,
  .projected 36 50,
  .projected 36 51,
  .projected 36 52,
  .projected 36 53,
  .projected 36 54,
  .projected 36 55,
  .projected 36 56,
  .projected 36 57,
  .projected 36 58,
  .projected 36 59,
  .projected 36 60,
  .projected 36 61,
  .projected 36 62,
  .projected 36 63,
  .projected 36 64,
  .projected 36 65,
  .projected 36 66,
  .projected 36 67,
  .projected 36 68,
  .projected 36 69,
  .projected 36 70,
  .projected 36 71,
  .projected 36 72,
  .projected 36 73,
  .projected 36 74,
  .projected 36 75,
  .projected 36 76,
  .projected 36 77,
  .projected 36 78,
  .projected 36 79,
  .projected 36 80,
  .projected 36 81,
  .projected 36 82,
  .projected 36 83,
  .projected 36 84,
  .projected 36 85,
  .projected 36 86,
  .projected 36 87,
  .projected 36 88,
  .projected 36 89,
  .projected 36 90,
  .projected 36 91,
  .projected 36 92,
  .projected 36 93,
  .projected 36 94,
  .projected 36 95,
  .projected 36 96]

def eightModel_4621_4705 : Sat.Fmla := eightRefs_4621_4705.map eightInterpret

theorem eightMap_4621_4705 : eightRefs_4621_4705.map eightInterpret = eightModel_4621_4705 := rfl

theorem eightEq_4621_4705 : eightModel_4621_4705 = ThirteenPhaseSAT.eight_refutation.node_4621_4705 := by
  rfl

def eightRefs_4537_4705 : List (ClauseReference 52) := eightRefs_4537_4621 ++ eightRefs_4621_4705

def eightModel_4537_4705 : Sat.Fmla := eightModel_4537_4621 ++ eightModel_4621_4705

theorem eightMap_4537_4705 : eightRefs_4537_4705.map eightInterpret = eightModel_4537_4705 := by
  change (eightRefs_4537_4621 ++ eightRefs_4621_4705).map eightInterpret = eightModel_4537_4621 ++ eightModel_4621_4705
  rw [List.map_append, eightMap_4537_4621, eightMap_4621_4705]

theorem eightEq_4537_4705 : eightModel_4537_4705 = ThirteenPhaseSAT.eight_refutation.node_4537_4705 := by
  change eightModel_4537_4621 ++ eightModel_4621_4705 =
    ThirteenPhaseSAT.eight_refutation.node_4537_4621 ++
      ThirteenPhaseSAT.eight_refutation.node_4621_4705
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4537_4621 eightEq_4621_4705

def eightRefs_4369_4705 : List (ClauseReference 52) := eightRefs_4369_4537 ++ eightRefs_4537_4705

def eightModel_4369_4705 : Sat.Fmla := eightModel_4369_4537 ++ eightModel_4537_4705

theorem eightMap_4369_4705 : eightRefs_4369_4705.map eightInterpret = eightModel_4369_4705 := by
  change (eightRefs_4369_4537 ++ eightRefs_4537_4705).map eightInterpret = eightModel_4369_4537 ++ eightModel_4537_4705
  rw [List.map_append, eightMap_4369_4537, eightMap_4537_4705]

theorem eightEq_4369_4705 : eightModel_4369_4705 = ThirteenPhaseSAT.eight_refutation.node_4369_4705 := by
  change eightModel_4369_4537 ++ eightModel_4537_4705 =
    ThirteenPhaseSAT.eight_refutation.node_4369_4537 ++
      ThirteenPhaseSAT.eight_refutation.node_4537_4705
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4369_4537 eightEq_4537_4705

def eightRefs_4033_4705 : List (ClauseReference 52) := eightRefs_4033_4369 ++ eightRefs_4369_4705

def eightModel_4033_4705 : Sat.Fmla := eightModel_4033_4369 ++ eightModel_4369_4705

theorem eightMap_4033_4705 : eightRefs_4033_4705.map eightInterpret = eightModel_4033_4705 := by
  change (eightRefs_4033_4369 ++ eightRefs_4369_4705).map eightInterpret = eightModel_4033_4369 ++ eightModel_4369_4705
  rw [List.map_append, eightMap_4033_4369, eightMap_4369_4705]

theorem eightEq_4033_4705 : eightModel_4033_4705 = ThirteenPhaseSAT.eight_refutation.node_4033_4705 := by
  change eightModel_4033_4369 ++ eightModel_4369_4705 =
    ThirteenPhaseSAT.eight_refutation.node_4033_4369 ++
      ThirteenPhaseSAT.eight_refutation.node_4369_4705
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4033_4369 eightEq_4369_4705

def eightRefs_4705_4789 : List (ClauseReference 52) := [
  .projected 36 97,
  .projected 36 98,
  .projected 36 99,
  .projected 36 100,
  .projected 36 101,
  .projected 36 102,
  .projected 36 103,
  .projected 36 104,
  .projected 36 105,
  .projected 36 106,
  .projected 36 107,
  .projected 36 108,
  .projected 36 109,
  .projected 36 110,
  .projected 36 111,
  .projected 36 112,
  .projected 36 113,
  .projected 36 114,
  .projected 36 115,
  .projected 36 116,
  .projected 36 117,
  .projected 36 118,
  .projected 36 119,
  .projected 36 120,
  .projected 36 121,
  .projected 36 122,
  .projected 36 123,
  .projected 36 124,
  .projected 36 125,
  .projected 36 126,
  .projected 36 127,
  .projected 37 0,
  .projected 37 1,
  .projected 37 2,
  .projected 37 3,
  .projected 37 4,
  .projected 37 5,
  .projected 37 6,
  .projected 37 7,
  .projected 37 8,
  .projected 37 9,
  .projected 37 10,
  .projected 37 11,
  .projected 37 12,
  .projected 37 13,
  .projected 37 14,
  .projected 37 15,
  .projected 37 16,
  .projected 37 17,
  .projected 37 18,
  .projected 37 19,
  .projected 37 20,
  .projected 37 21,
  .projected 37 22,
  .projected 37 23,
  .projected 37 24,
  .projected 37 25,
  .projected 37 26,
  .projected 37 27,
  .projected 37 28,
  .projected 37 29,
  .projected 37 30,
  .projected 37 31,
  .projected 37 32,
  .projected 37 33,
  .projected 37 34,
  .projected 37 35,
  .projected 37 36,
  .projected 37 37,
  .projected 37 38,
  .projected 37 39,
  .projected 37 40,
  .projected 37 41,
  .projected 37 42,
  .projected 37 43,
  .projected 37 44,
  .projected 37 45,
  .projected 37 46,
  .projected 37 47,
  .projected 37 48,
  .projected 37 49,
  .projected 37 50,
  .projected 37 51,
  .projected 37 52]

def eightModel_4705_4789 : Sat.Fmla := eightRefs_4705_4789.map eightInterpret

theorem eightMap_4705_4789 : eightRefs_4705_4789.map eightInterpret = eightModel_4705_4789 := rfl

theorem eightEq_4705_4789 : eightModel_4705_4789 = ThirteenPhaseSAT.eight_refutation.node_4705_4789 := by
  rfl

def eightRefs_4789_4873 : List (ClauseReference 52) := [
  .projected 37 53,
  .projected 37 54,
  .projected 37 55,
  .projected 37 56,
  .projected 37 57,
  .projected 37 58,
  .projected 37 59,
  .projected 37 60,
  .projected 37 61,
  .projected 37 62,
  .projected 37 63,
  .projected 37 64,
  .projected 37 65,
  .projected 37 66,
  .projected 37 67,
  .projected 37 68,
  .projected 37 69,
  .projected 37 70,
  .projected 37 71,
  .projected 37 72,
  .projected 37 73,
  .projected 37 74,
  .projected 37 75,
  .projected 37 76,
  .projected 37 77,
  .projected 37 78,
  .projected 37 79,
  .projected 37 80,
  .projected 37 81,
  .projected 37 82,
  .projected 37 83,
  .projected 37 84,
  .projected 37 85,
  .projected 37 86,
  .projected 37 87,
  .projected 37 88,
  .projected 37 89,
  .projected 37 90,
  .projected 37 91,
  .projected 37 92,
  .projected 37 93,
  .projected 37 94,
  .projected 37 95,
  .projected 37 96,
  .projected 37 97,
  .projected 37 98,
  .projected 37 99,
  .projected 37 100,
  .projected 37 101,
  .projected 37 102,
  .projected 37 103,
  .projected 37 104,
  .projected 37 105,
  .projected 37 106,
  .projected 37 107,
  .projected 37 108,
  .projected 37 109,
  .projected 37 110,
  .projected 37 111,
  .projected 37 112,
  .projected 37 113,
  .projected 37 114,
  .projected 37 115,
  .projected 37 116,
  .projected 37 117,
  .projected 37 118,
  .projected 37 119,
  .projected 37 120,
  .projected 37 121,
  .projected 37 122,
  .projected 37 123,
  .projected 37 124,
  .projected 37 125,
  .projected 37 126,
  .projected 37 127,
  .projected 38 0,
  .projected 38 1,
  .projected 38 2,
  .projected 38 3,
  .projected 38 4,
  .projected 38 5,
  .projected 38 6,
  .projected 38 7,
  .projected 38 8]

def eightModel_4789_4873 : Sat.Fmla := eightRefs_4789_4873.map eightInterpret

theorem eightMap_4789_4873 : eightRefs_4789_4873.map eightInterpret = eightModel_4789_4873 := rfl

theorem eightEq_4789_4873 : eightModel_4789_4873 = ThirteenPhaseSAT.eight_refutation.node_4789_4873 := by
  rfl

def eightRefs_4705_4873 : List (ClauseReference 52) := eightRefs_4705_4789 ++ eightRefs_4789_4873

def eightModel_4705_4873 : Sat.Fmla := eightModel_4705_4789 ++ eightModel_4789_4873

theorem eightMap_4705_4873 : eightRefs_4705_4873.map eightInterpret = eightModel_4705_4873 := by
  change (eightRefs_4705_4789 ++ eightRefs_4789_4873).map eightInterpret = eightModel_4705_4789 ++ eightModel_4789_4873
  rw [List.map_append, eightMap_4705_4789, eightMap_4789_4873]

theorem eightEq_4705_4873 : eightModel_4705_4873 = ThirteenPhaseSAT.eight_refutation.node_4705_4873 := by
  change eightModel_4705_4789 ++ eightModel_4789_4873 =
    ThirteenPhaseSAT.eight_refutation.node_4705_4789 ++
      ThirteenPhaseSAT.eight_refutation.node_4789_4873
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4705_4789 eightEq_4789_4873

def eightRefs_4873_4957 : List (ClauseReference 52) := [
  .projected 38 9,
  .projected 38 10,
  .projected 38 11,
  .projected 38 12,
  .projected 38 13,
  .projected 38 14,
  .projected 38 15,
  .projected 38 16,
  .projected 38 17,
  .projected 38 18,
  .projected 38 19,
  .projected 38 20,
  .projected 38 21,
  .projected 38 22,
  .projected 38 23,
  .projected 38 24,
  .projected 38 25,
  .projected 38 26,
  .projected 38 27,
  .projected 38 28,
  .projected 38 29,
  .projected 38 30,
  .projected 38 31,
  .projected 38 32,
  .projected 38 33,
  .projected 38 34,
  .projected 38 35,
  .projected 38 36,
  .projected 38 37,
  .projected 38 38,
  .projected 38 39,
  .projected 38 40,
  .projected 38 41,
  .projected 38 42,
  .projected 38 43,
  .projected 38 44,
  .projected 38 45,
  .projected 38 46,
  .projected 38 47,
  .projected 38 48,
  .projected 38 49,
  .projected 38 50,
  .projected 38 51,
  .projected 38 52,
  .projected 38 53,
  .projected 38 54,
  .projected 38 55,
  .projected 38 56,
  .projected 38 57,
  .projected 38 58,
  .projected 38 59,
  .projected 38 60,
  .projected 38 61,
  .projected 38 62,
  .projected 38 63,
  .projected 38 64,
  .projected 38 65,
  .projected 38 66,
  .projected 38 67,
  .projected 38 68,
  .projected 38 69,
  .projected 38 70,
  .projected 38 71,
  .projected 38 72,
  .projected 38 73,
  .projected 38 74,
  .projected 38 75,
  .projected 38 76,
  .projected 38 77,
  .projected 38 78,
  .projected 38 79,
  .projected 38 80,
  .projected 38 81,
  .projected 38 82,
  .projected 38 83,
  .projected 38 84,
  .projected 38 85,
  .projected 38 86,
  .projected 38 87,
  .projected 38 88,
  .projected 38 89,
  .projected 38 90,
  .projected 38 91,
  .projected 38 92]

def eightModel_4873_4957 : Sat.Fmla := eightRefs_4873_4957.map eightInterpret

theorem eightMap_4873_4957 : eightRefs_4873_4957.map eightInterpret = eightModel_4873_4957 := rfl

theorem eightEq_4873_4957 : eightModel_4873_4957 = ThirteenPhaseSAT.eight_refutation.node_4873_4957 := by
  rfl

def eightRefs_4957_5041 : List (ClauseReference 52) := [
  .projected 38 93,
  .projected 38 94,
  .projected 38 95,
  .projected 38 96,
  .projected 38 97,
  .projected 38 98,
  .projected 38 99,
  .projected 38 100,
  .projected 38 101,
  .projected 38 102,
  .projected 38 103,
  .projected 38 104,
  .projected 38 105,
  .projected 38 106,
  .projected 38 107,
  .projected 38 108,
  .projected 38 109,
  .projected 38 110,
  .projected 38 111,
  .projected 38 112,
  .projected 38 113,
  .projected 38 114,
  .projected 38 115,
  .projected 38 116,
  .projected 38 117,
  .projected 38 118,
  .projected 38 119,
  .projected 38 120,
  .projected 38 121,
  .projected 38 122,
  .projected 38 123,
  .projected 38 124,
  .projected 38 125,
  .projected 38 126,
  .projected 38 127,
  .projected 39 0,
  .projected 39 1,
  .projected 39 2,
  .projected 39 3,
  .projected 39 4,
  .projected 39 5,
  .projected 39 6,
  .projected 39 7,
  .projected 39 8,
  .projected 39 9,
  .projected 39 10,
  .projected 39 11,
  .projected 39 12,
  .projected 39 13,
  .projected 39 14,
  .projected 39 15,
  .projected 39 16,
  .projected 39 17,
  .projected 39 18,
  .projected 39 19,
  .projected 39 20,
  .projected 39 21,
  .projected 39 22,
  .projected 39 23,
  .projected 39 24,
  .projected 39 25,
  .projected 39 26,
  .projected 39 27,
  .projected 39 28,
  .projected 39 29,
  .projected 39 30,
  .projected 39 31,
  .projected 39 32,
  .projected 39 33,
  .projected 39 34,
  .projected 39 35,
  .projected 39 36,
  .projected 39 37,
  .projected 39 38,
  .projected 39 39,
  .projected 39 40,
  .projected 39 41,
  .projected 39 42,
  .projected 39 43,
  .projected 39 44,
  .projected 39 45,
  .projected 39 46,
  .projected 39 47,
  .projected 39 48]

def eightModel_4957_5041 : Sat.Fmla := eightRefs_4957_5041.map eightInterpret

theorem eightMap_4957_5041 : eightRefs_4957_5041.map eightInterpret = eightModel_4957_5041 := rfl

theorem eightEq_4957_5041 : eightModel_4957_5041 = ThirteenPhaseSAT.eight_refutation.node_4957_5041 := by
  rfl

def eightRefs_4873_5041 : List (ClauseReference 52) := eightRefs_4873_4957 ++ eightRefs_4957_5041

def eightModel_4873_5041 : Sat.Fmla := eightModel_4873_4957 ++ eightModel_4957_5041

theorem eightMap_4873_5041 : eightRefs_4873_5041.map eightInterpret = eightModel_4873_5041 := by
  change (eightRefs_4873_4957 ++ eightRefs_4957_5041).map eightInterpret = eightModel_4873_4957 ++ eightModel_4957_5041
  rw [List.map_append, eightMap_4873_4957, eightMap_4957_5041]

theorem eightEq_4873_5041 : eightModel_4873_5041 = ThirteenPhaseSAT.eight_refutation.node_4873_5041 := by
  change eightModel_4873_4957 ++ eightModel_4957_5041 =
    ThirteenPhaseSAT.eight_refutation.node_4873_4957 ++
      ThirteenPhaseSAT.eight_refutation.node_4957_5041
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4873_4957 eightEq_4957_5041

def eightRefs_4705_5041 : List (ClauseReference 52) := eightRefs_4705_4873 ++ eightRefs_4873_5041

def eightModel_4705_5041 : Sat.Fmla := eightModel_4705_4873 ++ eightModel_4873_5041

theorem eightMap_4705_5041 : eightRefs_4705_5041.map eightInterpret = eightModel_4705_5041 := by
  change (eightRefs_4705_4873 ++ eightRefs_4873_5041).map eightInterpret = eightModel_4705_4873 ++ eightModel_4873_5041
  rw [List.map_append, eightMap_4705_4873, eightMap_4873_5041]

theorem eightEq_4705_5041 : eightModel_4705_5041 = ThirteenPhaseSAT.eight_refutation.node_4705_5041 := by
  change eightModel_4705_4873 ++ eightModel_4873_5041 =
    ThirteenPhaseSAT.eight_refutation.node_4705_4873 ++
      ThirteenPhaseSAT.eight_refutation.node_4873_5041
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4705_4873 eightEq_4873_5041

def eightRefs_5041_5125 : List (ClauseReference 52) := [
  .projected 39 49,
  .projected 39 50,
  .projected 39 51,
  .projected 39 52,
  .projected 39 53,
  .projected 39 54,
  .projected 39 55,
  .projected 39 56,
  .projected 39 57,
  .projected 39 58,
  .projected 39 59,
  .projected 39 60,
  .projected 39 61,
  .projected 39 62,
  .projected 39 63,
  .projected 39 64,
  .projected 39 65,
  .projected 39 66,
  .projected 39 67,
  .projected 39 68,
  .projected 39 69,
  .projected 39 70,
  .projected 39 71,
  .projected 39 72,
  .projected 39 73,
  .projected 39 74,
  .projected 39 75,
  .projected 39 76,
  .projected 39 77,
  .projected 39 78,
  .projected 39 79,
  .projected 39 80,
  .projected 39 81,
  .projected 39 82,
  .projected 39 83,
  .projected 39 84,
  .projected 39 85,
  .projected 39 86,
  .projected 39 87,
  .projected 39 88,
  .projected 39 89,
  .projected 39 90,
  .projected 39 91,
  .projected 39 92,
  .projected 39 93,
  .projected 39 94,
  .projected 39 95,
  .projected 39 96,
  .projected 39 97,
  .projected 39 98,
  .projected 39 99,
  .projected 39 100,
  .projected 39 101,
  .projected 39 102,
  .projected 39 103,
  .projected 39 104,
  .projected 39 105,
  .projected 39 106,
  .projected 39 107,
  .projected 39 108,
  .projected 39 109,
  .projected 39 110,
  .projected 39 111,
  .projected 39 112,
  .projected 39 113,
  .projected 39 114,
  .projected 39 115,
  .projected 39 116,
  .projected 39 117,
  .projected 39 118,
  .projected 39 119,
  .projected 39 120,
  .projected 39 121,
  .projected 39 122,
  .projected 39 123,
  .projected 39 124,
  .projected 39 125,
  .projected 39 126,
  .projected 39 127,
  .projected 40 0,
  .projected 40 1,
  .projected 40 2,
  .projected 40 3,
  .projected 40 4]

def eightModel_5041_5125 : Sat.Fmla := eightRefs_5041_5125.map eightInterpret

theorem eightMap_5041_5125 : eightRefs_5041_5125.map eightInterpret = eightModel_5041_5125 := rfl

theorem eightEq_5041_5125 : eightModel_5041_5125 = ThirteenPhaseSAT.eight_refutation.node_5041_5125 := by
  rfl

def eightRefs_5125_5209 : List (ClauseReference 52) := [
  .projected 40 5,
  .projected 40 6,
  .projected 40 7,
  .projected 40 8,
  .projected 40 9,
  .projected 40 10,
  .projected 40 11,
  .projected 40 12,
  .projected 40 13,
  .projected 40 14,
  .projected 40 15,
  .projected 40 16,
  .projected 40 17,
  .projected 40 18,
  .projected 40 19,
  .projected 40 20,
  .projected 40 21,
  .projected 40 22,
  .projected 40 23,
  .projected 40 24,
  .projected 40 25,
  .projected 40 26,
  .projected 40 27,
  .projected 40 28,
  .projected 40 29,
  .projected 40 30,
  .projected 40 31,
  .projected 40 32,
  .projected 40 33,
  .projected 40 34,
  .projected 40 35,
  .projected 40 36,
  .projected 40 37,
  .projected 40 38,
  .projected 40 39,
  .projected 40 40,
  .projected 40 41,
  .projected 40 42,
  .projected 40 43,
  .projected 40 44,
  .projected 40 45,
  .projected 40 46,
  .projected 40 47,
  .projected 40 48,
  .projected 40 49,
  .projected 40 50,
  .projected 40 51,
  .projected 40 52,
  .projected 40 53,
  .projected 40 54,
  .projected 40 55,
  .projected 40 56,
  .projected 40 57,
  .projected 40 58,
  .projected 40 59,
  .projected 40 60,
  .projected 40 61,
  .projected 40 62,
  .projected 40 63,
  .projected 40 64,
  .projected 40 65,
  .projected 40 66,
  .projected 40 67,
  .projected 40 68,
  .projected 40 69,
  .projected 40 70,
  .projected 40 71,
  .projected 40 72,
  .projected 40 73,
  .projected 40 74,
  .projected 40 75,
  .projected 40 76,
  .projected 40 77,
  .projected 40 78,
  .projected 40 79,
  .projected 40 80,
  .projected 40 81,
  .projected 40 82,
  .projected 40 83,
  .projected 40 84,
  .projected 40 85,
  .projected 40 86,
  .projected 40 87,
  .projected 40 88]

def eightModel_5125_5209 : Sat.Fmla := eightRefs_5125_5209.map eightInterpret

theorem eightMap_5125_5209 : eightRefs_5125_5209.map eightInterpret = eightModel_5125_5209 := rfl

theorem eightEq_5125_5209 : eightModel_5125_5209 = ThirteenPhaseSAT.eight_refutation.node_5125_5209 := by
  rfl

def eightRefs_5041_5209 : List (ClauseReference 52) := eightRefs_5041_5125 ++ eightRefs_5125_5209

def eightModel_5041_5209 : Sat.Fmla := eightModel_5041_5125 ++ eightModel_5125_5209

theorem eightMap_5041_5209 : eightRefs_5041_5209.map eightInterpret = eightModel_5041_5209 := by
  change (eightRefs_5041_5125 ++ eightRefs_5125_5209).map eightInterpret = eightModel_5041_5125 ++ eightModel_5125_5209
  rw [List.map_append, eightMap_5041_5125, eightMap_5125_5209]

theorem eightEq_5041_5209 : eightModel_5041_5209 = ThirteenPhaseSAT.eight_refutation.node_5041_5209 := by
  change eightModel_5041_5125 ++ eightModel_5125_5209 =
    ThirteenPhaseSAT.eight_refutation.node_5041_5125 ++
      ThirteenPhaseSAT.eight_refutation.node_5125_5209
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5041_5125 eightEq_5125_5209

def eightRefs_5209_5293 : List (ClauseReference 52) := [
  .projected 40 89,
  .projected 40 90,
  .projected 40 91,
  .projected 40 92,
  .projected 40 93,
  .projected 40 94,
  .projected 40 95,
  .projected 40 96,
  .projected 40 97,
  .projected 40 98,
  .projected 40 99,
  .projected 40 100,
  .projected 40 101,
  .projected 40 102,
  .projected 40 103,
  .projected 40 104,
  .projected 40 105,
  .projected 40 106,
  .projected 40 107,
  .projected 40 108,
  .projected 40 109,
  .projected 40 110,
  .projected 40 111,
  .projected 40 112,
  .projected 40 113,
  .projected 40 114,
  .projected 40 115,
  .projected 40 116,
  .projected 40 117,
  .projected 40 118,
  .projected 40 119,
  .projected 40 120,
  .projected 40 121,
  .projected 40 122,
  .projected 40 123,
  .projected 40 124,
  .projected 40 125,
  .projected 40 126,
  .projected 40 127,
  .projected 41 0,
  .projected 41 1,
  .projected 41 2,
  .projected 41 3,
  .projected 41 4,
  .projected 41 5,
  .projected 41 6,
  .projected 41 7,
  .projected 41 8,
  .projected 41 9,
  .projected 41 10,
  .projected 41 11,
  .projected 41 12,
  .projected 41 13,
  .projected 41 14,
  .projected 41 15,
  .projected 41 16,
  .projected 41 17,
  .projected 41 18,
  .projected 41 19,
  .projected 41 20,
  .projected 41 21,
  .projected 41 22,
  .projected 41 23,
  .projected 41 24,
  .projected 41 25,
  .projected 41 26,
  .projected 41 27,
  .projected 41 28,
  .projected 41 29,
  .projected 41 30,
  .projected 41 31,
  .projected 41 32,
  .projected 41 33,
  .projected 41 34,
  .projected 41 35,
  .projected 41 36,
  .projected 41 37,
  .projected 41 38,
  .projected 41 39,
  .projected 41 40,
  .projected 41 41,
  .projected 41 42,
  .projected 41 43,
  .projected 41 44]

def eightModel_5209_5293 : Sat.Fmla := eightRefs_5209_5293.map eightInterpret

theorem eightMap_5209_5293 : eightRefs_5209_5293.map eightInterpret = eightModel_5209_5293 := rfl

theorem eightEq_5209_5293 : eightModel_5209_5293 = ThirteenPhaseSAT.eight_refutation.node_5209_5293 := by
  rfl

def eightRefs_5293_5378 : List (ClauseReference 52) := [
  .projected 41 45,
  .projected 41 46,
  .projected 41 47,
  .projected 41 48,
  .projected 41 49,
  .projected 41 50,
  .projected 41 51,
  .projected 41 52,
  .projected 41 53,
  .projected 41 54,
  .projected 41 55,
  .projected 41 56,
  .projected 41 57,
  .projected 41 58,
  .projected 41 59,
  .projected 41 60,
  .projected 41 61,
  .projected 41 62,
  .projected 41 63,
  .projected 41 64,
  .projected 41 65,
  .projected 41 66,
  .projected 41 67,
  .projected 41 68,
  .projected 41 69,
  .projected 41 70,
  .projected 41 71,
  .projected 41 72,
  .projected 41 73,
  .projected 41 74,
  .projected 41 75,
  .projected 41 76,
  .projected 41 77,
  .projected 41 78,
  .projected 41 79,
  .projected 41 80,
  .projected 41 81,
  .projected 41 82,
  .projected 41 83,
  .projected 41 84,
  .projected 41 85,
  .projected 41 86,
  .projected 41 87,
  .projected 41 88,
  .projected 41 89,
  .projected 41 90,
  .projected 41 91,
  .projected 41 92,
  .projected 41 93,
  .projected 41 94,
  .projected 41 95,
  .projected 41 96,
  .projected 41 97,
  .projected 41 98,
  .projected 41 99,
  .projected 41 100,
  .projected 41 101,
  .projected 41 102,
  .projected 41 103,
  .projected 41 104,
  .projected 41 105,
  .projected 41 106,
  .projected 41 107,
  .projected 41 108,
  .projected 41 109,
  .projected 41 110,
  .projected 41 111,
  .projected 41 112,
  .projected 41 113,
  .projected 41 114,
  .projected 41 115,
  .projected 41 116,
  .projected 41 117,
  .projected 41 118,
  .projected 41 119,
  .projected 41 120,
  .projected 41 121,
  .projected 41 122,
  .projected 41 123,
  .projected 41 124,
  .projected 41 125,
  .projected 41 126,
  .projected 41 127,
  .projected 42 0,
  .projected 42 1]

def eightModel_5293_5378 : Sat.Fmla := eightRefs_5293_5378.map eightInterpret

theorem eightMap_5293_5378 : eightRefs_5293_5378.map eightInterpret = eightModel_5293_5378 := rfl

theorem eightEq_5293_5378 : eightModel_5293_5378 = ThirteenPhaseSAT.eight_refutation.node_5293_5378 := by
  rfl

def eightRefs_5209_5378 : List (ClauseReference 52) := eightRefs_5209_5293 ++ eightRefs_5293_5378

def eightModel_5209_5378 : Sat.Fmla := eightModel_5209_5293 ++ eightModel_5293_5378

theorem eightMap_5209_5378 : eightRefs_5209_5378.map eightInterpret = eightModel_5209_5378 := by
  change (eightRefs_5209_5293 ++ eightRefs_5293_5378).map eightInterpret = eightModel_5209_5293 ++ eightModel_5293_5378
  rw [List.map_append, eightMap_5209_5293, eightMap_5293_5378]

theorem eightEq_5209_5378 : eightModel_5209_5378 = ThirteenPhaseSAT.eight_refutation.node_5209_5378 := by
  change eightModel_5209_5293 ++ eightModel_5293_5378 =
    ThirteenPhaseSAT.eight_refutation.node_5209_5293 ++
      ThirteenPhaseSAT.eight_refutation.node_5293_5378
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5209_5293 eightEq_5293_5378

def eightRefs_5041_5378 : List (ClauseReference 52) := eightRefs_5041_5209 ++ eightRefs_5209_5378

def eightModel_5041_5378 : Sat.Fmla := eightModel_5041_5209 ++ eightModel_5209_5378

theorem eightMap_5041_5378 : eightRefs_5041_5378.map eightInterpret = eightModel_5041_5378 := by
  change (eightRefs_5041_5209 ++ eightRefs_5209_5378).map eightInterpret = eightModel_5041_5209 ++ eightModel_5209_5378
  rw [List.map_append, eightMap_5041_5209, eightMap_5209_5378]

theorem eightEq_5041_5378 : eightModel_5041_5378 = ThirteenPhaseSAT.eight_refutation.node_5041_5378 := by
  change eightModel_5041_5209 ++ eightModel_5209_5378 =
    ThirteenPhaseSAT.eight_refutation.node_5041_5209 ++
      ThirteenPhaseSAT.eight_refutation.node_5209_5378
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5041_5209 eightEq_5209_5378

def eightRefs_4705_5378 : List (ClauseReference 52) := eightRefs_4705_5041 ++ eightRefs_5041_5378

def eightModel_4705_5378 : Sat.Fmla := eightModel_4705_5041 ++ eightModel_5041_5378

theorem eightMap_4705_5378 : eightRefs_4705_5378.map eightInterpret = eightModel_4705_5378 := by
  change (eightRefs_4705_5041 ++ eightRefs_5041_5378).map eightInterpret = eightModel_4705_5041 ++ eightModel_5041_5378
  rw [List.map_append, eightMap_4705_5041, eightMap_5041_5378]

theorem eightEq_4705_5378 : eightModel_4705_5378 = ThirteenPhaseSAT.eight_refutation.node_4705_5378 := by
  change eightModel_4705_5041 ++ eightModel_5041_5378 =
    ThirteenPhaseSAT.eight_refutation.node_4705_5041 ++
      ThirteenPhaseSAT.eight_refutation.node_5041_5378
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4705_5041 eightEq_5041_5378

def eightRefs_4033_5378 : List (ClauseReference 52) := eightRefs_4033_4705 ++ eightRefs_4705_5378

def eightModel_4033_5378 : Sat.Fmla := eightModel_4033_4705 ++ eightModel_4705_5378

theorem eightMap_4033_5378 : eightRefs_4033_5378.map eightInterpret = eightModel_4033_5378 := by
  change (eightRefs_4033_4705 ++ eightRefs_4705_5378).map eightInterpret = eightModel_4033_4705 ++ eightModel_4705_5378
  rw [List.map_append, eightMap_4033_4705, eightMap_4705_5378]

theorem eightEq_4033_5378 : eightModel_4033_5378 = ThirteenPhaseSAT.eight_refutation.node_4033_5378 := by
  change eightModel_4033_4705 ++ eightModel_4705_5378 =
    ThirteenPhaseSAT.eight_refutation.node_4033_4705 ++
      ThirteenPhaseSAT.eight_refutation.node_4705_5378
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_4033_4705 eightEq_4705_5378

def eightRefs_2689_5378 : List (ClauseReference 52) := eightRefs_2689_4033 ++ eightRefs_4033_5378

def eightModel_2689_5378 : Sat.Fmla := eightModel_2689_4033 ++ eightModel_4033_5378

theorem eightMap_2689_5378 : eightRefs_2689_5378.map eightInterpret = eightModel_2689_5378 := by
  change (eightRefs_2689_4033 ++ eightRefs_4033_5378).map eightInterpret = eightModel_2689_4033 ++ eightModel_4033_5378
  rw [List.map_append, eightMap_2689_4033, eightMap_4033_5378]

theorem eightEq_2689_5378 : eightModel_2689_5378 = ThirteenPhaseSAT.eight_refutation.node_2689_5378 := by
  change eightModel_2689_4033 ++ eightModel_4033_5378 =
    ThirteenPhaseSAT.eight_refutation.node_2689_4033 ++
      ThirteenPhaseSAT.eight_refutation.node_4033_5378
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_2689_4033 eightEq_4033_5378

def eightRefs_0_5378 : List (ClauseReference 52) := eightRefs_0_2689 ++ eightRefs_2689_5378

def eightModel_0_5378 : Sat.Fmla := eightModel_0_2689 ++ eightModel_2689_5378

theorem eightMap_0_5378 : eightRefs_0_5378.map eightInterpret = eightModel_0_5378 := by
  change (eightRefs_0_2689 ++ eightRefs_2689_5378).map eightInterpret = eightModel_0_2689 ++ eightModel_2689_5378
  rw [List.map_append, eightMap_0_2689, eightMap_2689_5378]

theorem eightEq_0_5378 : eightModel_0_5378 = ThirteenPhaseSAT.eight_refutation.node_0_5378 := by
  change eightModel_0_2689 ++ eightModel_2689_5378 =
    ThirteenPhaseSAT.eight_refutation.node_0_2689 ++
      ThirteenPhaseSAT.eight_refutation.node_2689_5378
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_0_2689 eightEq_2689_5378

def eightRefs_5378_5462 : List (ClauseReference 52) := [
  .projected 42 2,
  .projected 42 3,
  .projected 42 4,
  .projected 42 5,
  .projected 42 6,
  .projected 42 7,
  .projected 42 8,
  .projected 42 9,
  .projected 42 10,
  .projected 42 11,
  .projected 42 12,
  .projected 42 13,
  .projected 42 14,
  .projected 42 15,
  .projected 42 16,
  .projected 42 17,
  .projected 42 18,
  .projected 42 19,
  .projected 42 20,
  .projected 42 21,
  .projected 42 22,
  .projected 42 23,
  .projected 42 24,
  .projected 42 25,
  .projected 42 26,
  .projected 42 27,
  .projected 42 28,
  .projected 42 29,
  .projected 42 30,
  .projected 42 31,
  .projected 42 32,
  .projected 42 33,
  .projected 42 34,
  .projected 42 35,
  .projected 42 36,
  .projected 42 37,
  .projected 42 38,
  .projected 42 39,
  .projected 42 40,
  .projected 42 41,
  .projected 42 42,
  .projected 42 43,
  .projected 42 44,
  .projected 42 45,
  .projected 42 46,
  .projected 42 47,
  .projected 42 48,
  .projected 42 49,
  .projected 42 50,
  .projected 42 51,
  .projected 42 52,
  .projected 42 53,
  .projected 42 54,
  .projected 42 55,
  .projected 42 56,
  .projected 42 57,
  .projected 42 58,
  .projected 42 59,
  .projected 42 60,
  .projected 42 61,
  .projected 42 62,
  .projected 42 63,
  .projected 42 64,
  .projected 42 65,
  .projected 42 66,
  .projected 42 67,
  .projected 42 68,
  .projected 42 69,
  .projected 42 70,
  .projected 42 71,
  .projected 42 72,
  .projected 42 73,
  .projected 42 74,
  .projected 42 75,
  .projected 42 76,
  .projected 42 77,
  .projected 42 78,
  .projected 42 79,
  .projected 42 80,
  .projected 42 81,
  .projected 42 82,
  .projected 42 83,
  .projected 42 84,
  .projected 42 85]

def eightModel_5378_5462 : Sat.Fmla := eightRefs_5378_5462.map eightInterpret

theorem eightMap_5378_5462 : eightRefs_5378_5462.map eightInterpret = eightModel_5378_5462 := rfl

theorem eightEq_5378_5462 : eightModel_5378_5462 = ThirteenPhaseSAT.eight_refutation.node_5378_5462 := by
  rfl

def eightRefs_5462_5546 : List (ClauseReference 52) := [
  .projected 42 86,
  .projected 42 87,
  .projected 42 88,
  .projected 42 89,
  .projected 42 90,
  .projected 42 91,
  .projected 42 92,
  .projected 42 93,
  .projected 42 94,
  .projected 42 95,
  .projected 42 96,
  .projected 42 97,
  .projected 42 98,
  .projected 42 99,
  .projected 42 100,
  .projected 42 101,
  .projected 42 102,
  .projected 42 103,
  .projected 42 104,
  .projected 42 105,
  .projected 42 106,
  .projected 42 107,
  .projected 42 108,
  .projected 42 109,
  .projected 42 110,
  .projected 42 111,
  .projected 42 112,
  .projected 42 113,
  .projected 42 114,
  .projected 42 115,
  .projected 42 116,
  .projected 42 117,
  .projected 42 118,
  .projected 42 119,
  .projected 42 120,
  .projected 42 121,
  .projected 42 122,
  .projected 42 123,
  .projected 42 124,
  .projected 42 125,
  .projected 42 126,
  .projected 42 127,
  .projected 43 0,
  .projected 43 1,
  .projected 43 2,
  .projected 43 3,
  .projected 43 4,
  .projected 43 5,
  .projected 43 6,
  .projected 43 7,
  .projected 43 8,
  .projected 43 9,
  .projected 43 10,
  .projected 43 11,
  .projected 43 12,
  .projected 43 13,
  .projected 43 14,
  .projected 43 15,
  .projected 43 16,
  .projected 43 17,
  .projected 43 18,
  .projected 43 19,
  .projected 43 20,
  .projected 43 21,
  .projected 43 22,
  .projected 43 23,
  .projected 43 24,
  .projected 43 25,
  .projected 43 26,
  .projected 43 27,
  .projected 43 28,
  .projected 43 29,
  .projected 43 30,
  .projected 43 31,
  .projected 43 32,
  .projected 43 33,
  .projected 43 34,
  .projected 43 35,
  .projected 43 36,
  .projected 43 37,
  .projected 43 38,
  .projected 43 39,
  .projected 43 40,
  .projected 43 41]

def eightModel_5462_5546 : Sat.Fmla := eightRefs_5462_5546.map eightInterpret

theorem eightMap_5462_5546 : eightRefs_5462_5546.map eightInterpret = eightModel_5462_5546 := rfl

theorem eightEq_5462_5546 : eightModel_5462_5546 = ThirteenPhaseSAT.eight_refutation.node_5462_5546 := by
  rfl

def eightRefs_5378_5546 : List (ClauseReference 52) := eightRefs_5378_5462 ++ eightRefs_5462_5546

def eightModel_5378_5546 : Sat.Fmla := eightModel_5378_5462 ++ eightModel_5462_5546

theorem eightMap_5378_5546 : eightRefs_5378_5546.map eightInterpret = eightModel_5378_5546 := by
  change (eightRefs_5378_5462 ++ eightRefs_5462_5546).map eightInterpret = eightModel_5378_5462 ++ eightModel_5462_5546
  rw [List.map_append, eightMap_5378_5462, eightMap_5462_5546]

theorem eightEq_5378_5546 : eightModel_5378_5546 = ThirteenPhaseSAT.eight_refutation.node_5378_5546 := by
  change eightModel_5378_5462 ++ eightModel_5462_5546 =
    ThirteenPhaseSAT.eight_refutation.node_5378_5462 ++
      ThirteenPhaseSAT.eight_refutation.node_5462_5546
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5378_5462 eightEq_5462_5546

def eightRefs_5546_5630 : List (ClauseReference 52) := [
  .projected 43 42,
  .projected 43 43,
  .projected 43 44,
  .projected 43 45,
  .projected 43 46,
  .projected 43 47,
  .projected 43 48,
  .projected 43 49,
  .projected 43 50,
  .projected 43 51,
  .projected 43 52,
  .projected 43 53,
  .projected 43 54,
  .projected 43 55,
  .projected 43 56,
  .projected 43 57,
  .projected 43 58,
  .projected 43 59,
  .projected 43 60,
  .projected 43 61,
  .projected 43 62,
  .projected 43 63,
  .projected 43 64,
  .projected 43 65,
  .projected 43 66,
  .projected 43 67,
  .projected 43 68,
  .projected 43 69,
  .projected 43 70,
  .projected 43 71,
  .projected 43 72,
  .projected 43 73,
  .projected 43 74,
  .projected 43 75,
  .projected 43 76,
  .projected 43 77,
  .projected 43 78,
  .projected 43 79,
  .projected 43 80,
  .projected 43 81,
  .projected 43 82,
  .projected 43 83,
  .projected 43 84,
  .projected 43 85,
  .projected 43 86,
  .projected 43 87,
  .projected 43 88,
  .projected 43 89,
  .projected 43 90,
  .projected 43 91,
  .projected 43 92,
  .projected 43 93,
  .projected 43 94,
  .projected 43 95,
  .projected 43 96,
  .projected 43 97,
  .projected 43 98,
  .projected 43 99,
  .projected 43 100,
  .projected 43 101,
  .projected 43 102,
  .projected 43 103,
  .projected 43 104,
  .projected 43 105,
  .projected 43 106,
  .projected 43 107,
  .projected 43 108,
  .projected 43 109,
  .projected 43 110,
  .projected 43 111,
  .projected 43 112,
  .projected 43 113,
  .projected 43 114,
  .projected 43 115,
  .projected 43 116,
  .projected 43 117,
  .projected 43 118,
  .projected 43 119,
  .projected 43 120,
  .projected 43 121,
  .projected 43 122,
  .projected 43 123,
  .projected 43 124,
  .projected 43 125]

def eightModel_5546_5630 : Sat.Fmla := eightRefs_5546_5630.map eightInterpret

theorem eightMap_5546_5630 : eightRefs_5546_5630.map eightInterpret = eightModel_5546_5630 := rfl

theorem eightEq_5546_5630 : eightModel_5546_5630 = ThirteenPhaseSAT.eight_refutation.node_5546_5630 := by
  rfl

def eightRefs_5630_5714 : List (ClauseReference 52) := [
  .projected 43 126,
  .projected 43 127,
  .projected 44 0,
  .projected 44 1,
  .projected 44 2,
  .projected 44 3,
  .projected 44 4,
  .projected 44 5,
  .projected 44 6,
  .projected 44 7,
  .projected 44 8,
  .projected 44 9,
  .projected 44 10,
  .projected 44 11,
  .projected 44 12,
  .projected 44 13,
  .projected 44 14,
  .projected 44 15,
  .projected 44 16,
  .projected 44 17,
  .projected 44 18,
  .projected 44 19,
  .projected 44 20,
  .projected 44 21,
  .projected 44 22,
  .projected 44 23,
  .projected 44 24,
  .projected 44 25,
  .projected 44 26,
  .projected 44 27,
  .projected 44 28,
  .projected 44 29,
  .projected 44 30,
  .projected 44 31,
  .projected 44 32,
  .projected 44 33,
  .projected 44 34,
  .projected 44 35,
  .projected 44 36,
  .projected 44 37,
  .projected 44 38,
  .projected 44 39,
  .projected 44 40,
  .projected 44 41,
  .projected 44 42,
  .projected 44 43,
  .projected 44 44,
  .projected 44 45,
  .projected 44 46,
  .projected 44 47,
  .projected 44 48,
  .projected 44 49,
  .projected 44 50,
  .projected 44 51,
  .projected 44 52,
  .projected 44 53,
  .projected 44 54,
  .projected 44 55,
  .projected 44 56,
  .projected 44 57,
  .projected 44 58,
  .projected 44 59,
  .projected 44 60,
  .projected 44 61,
  .projected 44 62,
  .projected 44 63,
  .projected 44 64,
  .projected 44 65,
  .projected 44 66,
  .projected 44 67,
  .projected 44 68,
  .projected 44 69,
  .projected 44 70,
  .projected 44 71,
  .projected 44 72,
  .projected 44 73,
  .projected 44 74,
  .projected 44 75,
  .projected 44 76,
  .projected 44 77,
  .projected 44 78,
  .projected 44 79,
  .projected 44 80,
  .projected 44 81]

def eightModel_5630_5714 : Sat.Fmla := eightRefs_5630_5714.map eightInterpret

theorem eightMap_5630_5714 : eightRefs_5630_5714.map eightInterpret = eightModel_5630_5714 := rfl

theorem eightEq_5630_5714 : eightModel_5630_5714 = ThirteenPhaseSAT.eight_refutation.node_5630_5714 := by
  rfl

def eightRefs_5546_5714 : List (ClauseReference 52) := eightRefs_5546_5630 ++ eightRefs_5630_5714

def eightModel_5546_5714 : Sat.Fmla := eightModel_5546_5630 ++ eightModel_5630_5714

theorem eightMap_5546_5714 : eightRefs_5546_5714.map eightInterpret = eightModel_5546_5714 := by
  change (eightRefs_5546_5630 ++ eightRefs_5630_5714).map eightInterpret = eightModel_5546_5630 ++ eightModel_5630_5714
  rw [List.map_append, eightMap_5546_5630, eightMap_5630_5714]

theorem eightEq_5546_5714 : eightModel_5546_5714 = ThirteenPhaseSAT.eight_refutation.node_5546_5714 := by
  change eightModel_5546_5630 ++ eightModel_5630_5714 =
    ThirteenPhaseSAT.eight_refutation.node_5546_5630 ++
      ThirteenPhaseSAT.eight_refutation.node_5630_5714
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5546_5630 eightEq_5630_5714

def eightRefs_5378_5714 : List (ClauseReference 52) := eightRefs_5378_5546 ++ eightRefs_5546_5714

def eightModel_5378_5714 : Sat.Fmla := eightModel_5378_5546 ++ eightModel_5546_5714

theorem eightMap_5378_5714 : eightRefs_5378_5714.map eightInterpret = eightModel_5378_5714 := by
  change (eightRefs_5378_5546 ++ eightRefs_5546_5714).map eightInterpret = eightModel_5378_5546 ++ eightModel_5546_5714
  rw [List.map_append, eightMap_5378_5546, eightMap_5546_5714]

theorem eightEq_5378_5714 : eightModel_5378_5714 = ThirteenPhaseSAT.eight_refutation.node_5378_5714 := by
  change eightModel_5378_5546 ++ eightModel_5546_5714 =
    ThirteenPhaseSAT.eight_refutation.node_5378_5546 ++
      ThirteenPhaseSAT.eight_refutation.node_5546_5714
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5378_5546 eightEq_5546_5714

def eightRefs_5714_5798 : List (ClauseReference 52) := [
  .projected 44 82,
  .projected 44 83,
  .projected 44 84,
  .projected 44 85,
  .projected 44 86,
  .projected 44 87,
  .projected 44 88,
  .projected 44 89,
  .projected 44 90,
  .projected 44 91,
  .projected 44 92,
  .projected 44 93,
  .projected 44 94,
  .projected 44 95,
  .projected 44 96,
  .projected 44 97,
  .projected 44 98,
  .projected 44 99,
  .projected 44 100,
  .projected 44 101,
  .projected 44 102,
  .projected 44 103,
  .projected 44 104,
  .projected 44 105,
  .projected 44 106,
  .projected 44 107,
  .projected 44 108,
  .projected 44 109,
  .projected 44 110,
  .projected 44 111,
  .projected 44 112,
  .projected 44 113,
  .projected 44 114,
  .projected 44 115,
  .projected 44 116,
  .projected 44 117,
  .projected 44 118,
  .projected 44 119,
  .projected 44 120,
  .projected 44 121,
  .projected 44 122,
  .projected 44 123,
  .projected 44 124,
  .projected 44 125,
  .projected 44 126,
  .projected 44 127,
  .projected 45 0,
  .projected 45 1,
  .projected 45 2,
  .projected 45 3,
  .projected 45 4,
  .projected 45 5,
  .projected 45 6,
  .projected 45 7,
  .projected 45 8,
  .projected 45 9,
  .projected 45 10,
  .projected 45 11,
  .projected 45 12,
  .projected 45 13,
  .projected 45 14,
  .projected 45 15,
  .projected 45 16,
  .projected 45 17,
  .projected 45 18,
  .projected 45 19,
  .projected 45 20,
  .projected 45 21,
  .projected 45 22,
  .projected 45 23,
  .projected 45 24,
  .projected 45 25,
  .projected 45 26,
  .projected 45 27,
  .projected 45 28,
  .projected 45 29,
  .projected 45 30,
  .projected 45 31,
  .projected 45 32,
  .projected 45 33,
  .projected 45 34,
  .projected 45 35,
  .projected 45 36,
  .projected 45 37]

def eightModel_5714_5798 : Sat.Fmla := eightRefs_5714_5798.map eightInterpret

theorem eightMap_5714_5798 : eightRefs_5714_5798.map eightInterpret = eightModel_5714_5798 := rfl

theorem eightEq_5714_5798 : eightModel_5714_5798 = ThirteenPhaseSAT.eight_refutation.node_5714_5798 := by
  rfl

def eightRefs_5798_5882 : List (ClauseReference 52) := [
  .projected 45 38,
  .projected 45 39,
  .projected 45 40,
  .projected 45 41,
  .projected 45 42,
  .projected 45 43,
  .projected 45 44,
  .projected 45 45,
  .projected 45 46,
  .projected 45 47,
  .projected 45 48,
  .projected 45 49,
  .projected 45 50,
  .projected 45 51,
  .projected 45 52,
  .projected 45 53,
  .projected 45 54,
  .projected 45 55,
  .projected 45 56,
  .projected 45 57,
  .projected 45 58,
  .projected 45 59,
  .projected 45 60,
  .projected 45 61,
  .projected 45 62,
  .projected 45 63,
  .projected 45 64,
  .projected 45 65,
  .projected 45 66,
  .projected 45 67,
  .projected 45 68,
  .projected 45 69,
  .projected 45 70,
  .projected 45 71,
  .projected 45 72,
  .projected 45 73,
  .projected 45 74,
  .projected 45 75,
  .projected 45 76,
  .projected 45 77,
  .projected 45 78,
  .projected 45 79,
  .projected 45 80,
  .projected 45 81,
  .projected 45 82,
  .projected 45 83,
  .projected 45 84,
  .projected 45 85,
  .projected 45 86,
  .projected 45 87,
  .projected 45 88,
  .projected 45 89,
  .projected 45 90,
  .projected 45 91,
  .projected 45 92,
  .projected 45 93,
  .projected 45 94,
  .projected 45 95,
  .projected 45 96,
  .projected 45 97,
  .projected 45 98,
  .projected 45 99,
  .projected 45 100,
  .projected 45 101,
  .projected 45 102,
  .projected 45 103,
  .projected 45 104,
  .projected 45 105,
  .projected 45 106,
  .projected 45 107,
  .projected 45 108,
  .projected 45 109,
  .projected 45 110,
  .projected 45 111,
  .projected 45 112,
  .projected 45 113,
  .projected 45 114,
  .projected 45 115,
  .projected 45 116,
  .projected 45 117,
  .projected 45 118,
  .projected 45 119,
  .projected 45 120,
  .projected 45 121]

def eightModel_5798_5882 : Sat.Fmla := eightRefs_5798_5882.map eightInterpret

theorem eightMap_5798_5882 : eightRefs_5798_5882.map eightInterpret = eightModel_5798_5882 := rfl

theorem eightEq_5798_5882 : eightModel_5798_5882 = ThirteenPhaseSAT.eight_refutation.node_5798_5882 := by
  rfl

def eightRefs_5714_5882 : List (ClauseReference 52) := eightRefs_5714_5798 ++ eightRefs_5798_5882

def eightModel_5714_5882 : Sat.Fmla := eightModel_5714_5798 ++ eightModel_5798_5882

theorem eightMap_5714_5882 : eightRefs_5714_5882.map eightInterpret = eightModel_5714_5882 := by
  change (eightRefs_5714_5798 ++ eightRefs_5798_5882).map eightInterpret = eightModel_5714_5798 ++ eightModel_5798_5882
  rw [List.map_append, eightMap_5714_5798, eightMap_5798_5882]

theorem eightEq_5714_5882 : eightModel_5714_5882 = ThirteenPhaseSAT.eight_refutation.node_5714_5882 := by
  change eightModel_5714_5798 ++ eightModel_5798_5882 =
    ThirteenPhaseSAT.eight_refutation.node_5714_5798 ++
      ThirteenPhaseSAT.eight_refutation.node_5798_5882
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5714_5798 eightEq_5798_5882

def eightRefs_5882_5966 : List (ClauseReference 52) := [
  .projected 45 122,
  .projected 45 123,
  .projected 45 124,
  .projected 45 125,
  .projected 45 126,
  .projected 45 127,
  .projected 46 0,
  .projected 46 1,
  .projected 46 2,
  .projected 46 3,
  .projected 46 4,
  .projected 46 5,
  .projected 46 6,
  .projected 46 7,
  .projected 46 8,
  .projected 46 9,
  .projected 46 10,
  .projected 46 11,
  .projected 46 12,
  .projected 46 13,
  .projected 46 14,
  .projected 46 15,
  .projected 46 16,
  .projected 46 17,
  .projected 46 18,
  .projected 46 19,
  .projected 46 20,
  .projected 46 21,
  .projected 46 22,
  .projected 46 23,
  .projected 46 24,
  .projected 46 25,
  .projected 46 26,
  .projected 46 27,
  .projected 46 28,
  .projected 46 29,
  .projected 46 30,
  .projected 46 31,
  .projected 46 32,
  .projected 46 33,
  .projected 46 34,
  .projected 46 35,
  .projected 46 36,
  .projected 46 37,
  .projected 46 38,
  .projected 46 39,
  .projected 46 40,
  .projected 46 41,
  .projected 46 42,
  .projected 46 43,
  .projected 46 44,
  .projected 46 45,
  .projected 46 46,
  .projected 46 47,
  .projected 46 48,
  .projected 46 49,
  .projected 46 50,
  .projected 46 51,
  .projected 46 52,
  .projected 46 53,
  .projected 46 54,
  .projected 46 55,
  .projected 46 56,
  .projected 46 57,
  .projected 46 58,
  .projected 46 59,
  .projected 46 60,
  .projected 46 61,
  .projected 46 62,
  .projected 46 63,
  .projected 46 64,
  .projected 46 65,
  .projected 46 66,
  .projected 46 67,
  .projected 46 68,
  .projected 46 69,
  .projected 46 70,
  .projected 46 71,
  .projected 46 72,
  .projected 46 73,
  .projected 46 74,
  .projected 46 75,
  .projected 46 76,
  .projected 46 77]

def eightModel_5882_5966 : Sat.Fmla := eightRefs_5882_5966.map eightInterpret

theorem eightMap_5882_5966 : eightRefs_5882_5966.map eightInterpret = eightModel_5882_5966 := rfl

theorem eightEq_5882_5966 : eightModel_5882_5966 = ThirteenPhaseSAT.eight_refutation.node_5882_5966 := by
  rfl

def eightRefs_5966_6050 : List (ClauseReference 52) := [
  .projected 46 78,
  .projected 46 79,
  .projected 46 80,
  .projected 46 81,
  .projected 46 82,
  .projected 46 83,
  .projected 46 84,
  .projected 46 85,
  .projected 46 86,
  .projected 46 87,
  .projected 46 88,
  .projected 46 89,
  .projected 46 90,
  .projected 46 91,
  .projected 46 92,
  .projected 46 93,
  .projected 46 94,
  .projected 46 95,
  .projected 46 96,
  .projected 46 97,
  .projected 46 98,
  .projected 46 99,
  .projected 46 100,
  .projected 46 101,
  .projected 46 102,
  .projected 46 103,
  .projected 46 104,
  .projected 46 105,
  .projected 46 106,
  .projected 46 107,
  .projected 46 108,
  .projected 46 109,
  .projected 46 110,
  .projected 46 111,
  .projected 46 112,
  .projected 46 113,
  .projected 46 114,
  .projected 46 115,
  .projected 46 116,
  .projected 46 117,
  .projected 46 118,
  .projected 46 119,
  .projected 46 120,
  .projected 46 121,
  .projected 46 122,
  .projected 46 123,
  .projected 46 124,
  .projected 46 125,
  .projected 46 126,
  .projected 46 127,
  .projected 47 0,
  .projected 47 1,
  .projected 47 2,
  .projected 47 3,
  .projected 47 4,
  .projected 47 5,
  .projected 47 6,
  .projected 47 7,
  .projected 47 8,
  .projected 47 9,
  .projected 47 10,
  .projected 47 11,
  .projected 47 12,
  .projected 47 13,
  .projected 47 14,
  .projected 47 15,
  .projected 47 16,
  .projected 47 17,
  .projected 47 18,
  .projected 47 19,
  .projected 47 20,
  .projected 47 21,
  .projected 47 22,
  .projected 47 23,
  .projected 47 24,
  .projected 47 25,
  .projected 47 26,
  .projected 47 27,
  .projected 47 28,
  .projected 47 29,
  .projected 47 30,
  .projected 47 31,
  .projected 47 32,
  .projected 47 33]

def eightModel_5966_6050 : Sat.Fmla := eightRefs_5966_6050.map eightInterpret

theorem eightMap_5966_6050 : eightRefs_5966_6050.map eightInterpret = eightModel_5966_6050 := rfl

theorem eightEq_5966_6050 : eightModel_5966_6050 = ThirteenPhaseSAT.eight_refutation.node_5966_6050 := by
  rfl

def eightRefs_5882_6050 : List (ClauseReference 52) := eightRefs_5882_5966 ++ eightRefs_5966_6050

def eightModel_5882_6050 : Sat.Fmla := eightModel_5882_5966 ++ eightModel_5966_6050

theorem eightMap_5882_6050 : eightRefs_5882_6050.map eightInterpret = eightModel_5882_6050 := by
  change (eightRefs_5882_5966 ++ eightRefs_5966_6050).map eightInterpret = eightModel_5882_5966 ++ eightModel_5966_6050
  rw [List.map_append, eightMap_5882_5966, eightMap_5966_6050]

theorem eightEq_5882_6050 : eightModel_5882_6050 = ThirteenPhaseSAT.eight_refutation.node_5882_6050 := by
  change eightModel_5882_5966 ++ eightModel_5966_6050 =
    ThirteenPhaseSAT.eight_refutation.node_5882_5966 ++
      ThirteenPhaseSAT.eight_refutation.node_5966_6050
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5882_5966 eightEq_5966_6050

def eightRefs_5714_6050 : List (ClauseReference 52) := eightRefs_5714_5882 ++ eightRefs_5882_6050

def eightModel_5714_6050 : Sat.Fmla := eightModel_5714_5882 ++ eightModel_5882_6050

theorem eightMap_5714_6050 : eightRefs_5714_6050.map eightInterpret = eightModel_5714_6050 := by
  change (eightRefs_5714_5882 ++ eightRefs_5882_6050).map eightInterpret = eightModel_5714_5882 ++ eightModel_5882_6050
  rw [List.map_append, eightMap_5714_5882, eightMap_5882_6050]

theorem eightEq_5714_6050 : eightModel_5714_6050 = ThirteenPhaseSAT.eight_refutation.node_5714_6050 := by
  change eightModel_5714_5882 ++ eightModel_5882_6050 =
    ThirteenPhaseSAT.eight_refutation.node_5714_5882 ++
      ThirteenPhaseSAT.eight_refutation.node_5882_6050
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5714_5882 eightEq_5882_6050

def eightRefs_5378_6050 : List (ClauseReference 52) := eightRefs_5378_5714 ++ eightRefs_5714_6050

def eightModel_5378_6050 : Sat.Fmla := eightModel_5378_5714 ++ eightModel_5714_6050

theorem eightMap_5378_6050 : eightRefs_5378_6050.map eightInterpret = eightModel_5378_6050 := by
  change (eightRefs_5378_5714 ++ eightRefs_5714_6050).map eightInterpret = eightModel_5378_5714 ++ eightModel_5714_6050
  rw [List.map_append, eightMap_5378_5714, eightMap_5714_6050]

theorem eightEq_5378_6050 : eightModel_5378_6050 = ThirteenPhaseSAT.eight_refutation.node_5378_6050 := by
  change eightModel_5378_5714 ++ eightModel_5714_6050 =
    ThirteenPhaseSAT.eight_refutation.node_5378_5714 ++
      ThirteenPhaseSAT.eight_refutation.node_5714_6050
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5378_5714 eightEq_5714_6050

def eightRefs_6050_6134 : List (ClauseReference 52) := [
  .projected 47 34,
  .projected 47 35,
  .projected 47 36,
  .projected 47 37,
  .projected 47 38,
  .projected 47 39,
  .projected 47 40,
  .projected 47 41,
  .projected 47 42,
  .projected 47 43,
  .projected 47 44,
  .projected 47 45,
  .projected 47 46,
  .projected 47 47,
  .projected 47 48,
  .projected 47 49,
  .projected 47 50,
  .projected 47 51,
  .projected 47 52,
  .projected 47 53,
  .projected 47 54,
  .projected 47 55,
  .projected 47 56,
  .projected 47 57,
  .projected 47 58,
  .projected 47 59,
  .projected 47 60,
  .projected 47 61,
  .projected 47 62,
  .projected 47 63,
  .projected 47 64,
  .projected 47 65,
  .projected 47 66,
  .projected 47 67,
  .projected 47 68,
  .projected 47 69,
  .projected 47 70,
  .projected 47 71,
  .projected 47 72,
  .projected 47 73,
  .projected 47 74,
  .projected 47 75,
  .projected 47 76,
  .projected 47 77,
  .projected 47 78,
  .projected 47 79,
  .projected 47 80,
  .projected 47 81,
  .projected 47 82,
  .projected 47 83,
  .projected 47 84,
  .projected 47 85,
  .projected 47 86,
  .projected 47 87,
  .projected 47 88,
  .projected 47 89,
  .projected 47 90,
  .projected 47 91,
  .projected 47 92,
  .projected 47 93,
  .projected 47 94,
  .projected 47 95,
  .projected 47 96,
  .projected 47 97,
  .projected 47 98,
  .projected 47 99,
  .projected 47 100,
  .projected 47 101,
  .projected 47 102,
  .projected 47 103,
  .projected 47 104,
  .projected 47 105,
  .projected 47 106,
  .projected 47 107,
  .projected 47 108,
  .projected 47 109,
  .projected 47 110,
  .projected 47 111,
  .projected 47 112,
  .projected 47 113,
  .projected 47 114,
  .projected 47 115,
  .projected 47 116,
  .projected 47 117]

def eightModel_6050_6134 : Sat.Fmla := eightRefs_6050_6134.map eightInterpret

theorem eightMap_6050_6134 : eightRefs_6050_6134.map eightInterpret = eightModel_6050_6134 := rfl

theorem eightEq_6050_6134 : eightModel_6050_6134 = ThirteenPhaseSAT.eight_refutation.node_6050_6134 := by
  rfl

def eightRefs_6134_6218 : List (ClauseReference 52) := [
  .projected 47 118,
  .projected 47 119,
  .projected 47 120,
  .projected 47 121,
  .projected 47 122,
  .projected 47 123,
  .projected 47 124,
  .projected 47 125,
  .projected 47 126,
  .projected 47 127,
  .projected 48 0,
  .projected 48 1,
  .projected 48 2,
  .projected 48 3,
  .projected 48 4,
  .projected 48 5,
  .projected 48 6,
  .projected 48 7,
  .projected 48 8,
  .projected 48 9,
  .projected 48 10,
  .projected 48 11,
  .projected 48 12,
  .projected 48 13,
  .projected 48 14,
  .projected 48 15,
  .projected 48 16,
  .projected 48 17,
  .projected 48 18,
  .projected 48 19,
  .projected 48 20,
  .projected 48 21,
  .projected 48 22,
  .projected 48 23,
  .projected 48 24,
  .projected 48 25,
  .projected 48 26,
  .projected 48 27,
  .projected 48 28,
  .projected 48 29,
  .projected 48 30,
  .projected 48 31,
  .projected 48 32,
  .projected 48 33,
  .projected 48 34,
  .projected 48 35,
  .projected 48 36,
  .projected 48 37,
  .projected 48 38,
  .projected 48 39,
  .projected 48 40,
  .projected 48 41,
  .projected 48 42,
  .projected 48 43,
  .projected 48 44,
  .projected 48 45,
  .projected 48 46,
  .projected 48 47,
  .projected 48 48,
  .projected 48 49,
  .projected 48 50,
  .projected 48 51,
  .projected 48 52,
  .projected 48 53,
  .projected 48 54,
  .projected 48 55,
  .projected 48 56,
  .projected 48 57,
  .projected 48 58,
  .projected 48 59,
  .projected 48 60,
  .projected 48 61,
  .projected 48 62,
  .projected 48 63,
  .projected 48 64,
  .projected 48 65,
  .projected 48 66,
  .projected 48 67,
  .projected 48 68,
  .projected 48 69,
  .projected 48 70,
  .projected 48 71,
  .projected 48 72,
  .projected 48 73]

def eightModel_6134_6218 : Sat.Fmla := eightRefs_6134_6218.map eightInterpret

theorem eightMap_6134_6218 : eightRefs_6134_6218.map eightInterpret = eightModel_6134_6218 := rfl

theorem eightEq_6134_6218 : eightModel_6134_6218 = ThirteenPhaseSAT.eight_refutation.node_6134_6218 := by
  rfl

def eightRefs_6050_6218 : List (ClauseReference 52) := eightRefs_6050_6134 ++ eightRefs_6134_6218

def eightModel_6050_6218 : Sat.Fmla := eightModel_6050_6134 ++ eightModel_6134_6218

theorem eightMap_6050_6218 : eightRefs_6050_6218.map eightInterpret = eightModel_6050_6218 := by
  change (eightRefs_6050_6134 ++ eightRefs_6134_6218).map eightInterpret = eightModel_6050_6134 ++ eightModel_6134_6218
  rw [List.map_append, eightMap_6050_6134, eightMap_6134_6218]

theorem eightEq_6050_6218 : eightModel_6050_6218 = ThirteenPhaseSAT.eight_refutation.node_6050_6218 := by
  change eightModel_6050_6134 ++ eightModel_6134_6218 =
    ThirteenPhaseSAT.eight_refutation.node_6050_6134 ++
      ThirteenPhaseSAT.eight_refutation.node_6134_6218
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6050_6134 eightEq_6134_6218

def eightRefs_6218_6302 : List (ClauseReference 52) := [
  .projected 48 74,
  .projected 48 75,
  .projected 48 76,
  .projected 48 77,
  .projected 48 78,
  .projected 48 79,
  .projected 48 80,
  .projected 48 81,
  .projected 48 82,
  .projected 48 83,
  .projected 48 84,
  .projected 48 85,
  .projected 48 86,
  .projected 48 87,
  .projected 48 88,
  .projected 48 89,
  .projected 48 90,
  .projected 48 91,
  .projected 48 92,
  .projected 48 93,
  .projected 48 94,
  .projected 48 95,
  .projected 48 96,
  .projected 48 97,
  .projected 48 98,
  .projected 48 99,
  .projected 48 100,
  .projected 48 101,
  .projected 48 102,
  .projected 48 103,
  .projected 48 104,
  .projected 48 105,
  .projected 48 106,
  .projected 48 107,
  .projected 48 108,
  .projected 48 109,
  .projected 48 110,
  .projected 48 111,
  .projected 48 112,
  .projected 48 113,
  .projected 48 114,
  .projected 48 115,
  .projected 48 116,
  .projected 48 117,
  .projected 48 118,
  .projected 48 119,
  .projected 48 120,
  .projected 48 121,
  .projected 48 122,
  .projected 48 123,
  .projected 48 124,
  .projected 48 125,
  .projected 48 126,
  .projected 48 127,
  .projected 49 0,
  .projected 49 1,
  .projected 49 2,
  .projected 49 3,
  .projected 49 4,
  .projected 49 5,
  .projected 49 6,
  .projected 49 7,
  .projected 49 8,
  .projected 49 9,
  .projected 49 10,
  .projected 49 11,
  .projected 49 12,
  .projected 49 13,
  .projected 49 14,
  .projected 49 15,
  .projected 49 16,
  .projected 49 17,
  .projected 49 18,
  .projected 49 19,
  .projected 49 20,
  .projected 49 21,
  .projected 49 22,
  .projected 49 23,
  .projected 49 24,
  .projected 49 25,
  .projected 49 26,
  .projected 49 27,
  .projected 49 28,
  .projected 49 29]

def eightModel_6218_6302 : Sat.Fmla := eightRefs_6218_6302.map eightInterpret

theorem eightMap_6218_6302 : eightRefs_6218_6302.map eightInterpret = eightModel_6218_6302 := rfl

theorem eightEq_6218_6302 : eightModel_6218_6302 = ThirteenPhaseSAT.eight_refutation.node_6218_6302 := by
  rfl

def eightRefs_6302_6386 : List (ClauseReference 52) := [
  .projected 49 30,
  .projected 49 31,
  .projected 49 32,
  .projected 49 33,
  .projected 49 34,
  .projected 49 35,
  .projected 49 36,
  .projected 49 37,
  .projected 49 38,
  .projected 49 39,
  .projected 49 40,
  .projected 49 41,
  .projected 49 42,
  .projected 49 43,
  .projected 49 44,
  .projected 49 45,
  .projected 49 46,
  .projected 49 47,
  .projected 49 48,
  .projected 49 49,
  .projected 49 50,
  .projected 49 51,
  .projected 49 52,
  .projected 49 53,
  .projected 49 54,
  .projected 49 55,
  .projected 49 56,
  .projected 49 57,
  .projected 49 58,
  .projected 49 59,
  .projected 49 60,
  .projected 49 61,
  .projected 49 62,
  .projected 49 63,
  .projected 49 64,
  .projected 49 65,
  .projected 49 66,
  .projected 49 67,
  .projected 49 68,
  .projected 49 69,
  .projected 49 70,
  .projected 49 71,
  .projected 49 72,
  .projected 49 73,
  .projected 49 74,
  .projected 49 75,
  .projected 49 76,
  .projected 49 77,
  .projected 49 78,
  .projected 49 79,
  .projected 49 80,
  .projected 49 81,
  .projected 49 82,
  .projected 49 83,
  .projected 49 84,
  .projected 49 85,
  .projected 49 86,
  .projected 49 87,
  .projected 49 88,
  .projected 49 89,
  .projected 49 90,
  .projected 49 91,
  .projected 49 92,
  .projected 49 93,
  .projected 49 94,
  .projected 49 95,
  .projected 49 96,
  .projected 49 97,
  .projected 49 98,
  .projected 49 99,
  .projected 49 100,
  .projected 49 101,
  .projected 49 102,
  .projected 49 103,
  .projected 49 104,
  .projected 49 105,
  .projected 49 106,
  .projected 49 107,
  .projected 49 108,
  .projected 49 109,
  .projected 49 110,
  .projected 49 111,
  .projected 49 112,
  .projected 49 113]

def eightModel_6302_6386 : Sat.Fmla := eightRefs_6302_6386.map eightInterpret

theorem eightMap_6302_6386 : eightRefs_6302_6386.map eightInterpret = eightModel_6302_6386 := rfl

theorem eightEq_6302_6386 : eightModel_6302_6386 = ThirteenPhaseSAT.eight_refutation.node_6302_6386 := by
  rfl

def eightRefs_6218_6386 : List (ClauseReference 52) := eightRefs_6218_6302 ++ eightRefs_6302_6386

def eightModel_6218_6386 : Sat.Fmla := eightModel_6218_6302 ++ eightModel_6302_6386

theorem eightMap_6218_6386 : eightRefs_6218_6386.map eightInterpret = eightModel_6218_6386 := by
  change (eightRefs_6218_6302 ++ eightRefs_6302_6386).map eightInterpret = eightModel_6218_6302 ++ eightModel_6302_6386
  rw [List.map_append, eightMap_6218_6302, eightMap_6302_6386]

theorem eightEq_6218_6386 : eightModel_6218_6386 = ThirteenPhaseSAT.eight_refutation.node_6218_6386 := by
  change eightModel_6218_6302 ++ eightModel_6302_6386 =
    ThirteenPhaseSAT.eight_refutation.node_6218_6302 ++
      ThirteenPhaseSAT.eight_refutation.node_6302_6386
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6218_6302 eightEq_6302_6386

def eightRefs_6050_6386 : List (ClauseReference 52) := eightRefs_6050_6218 ++ eightRefs_6218_6386

def eightModel_6050_6386 : Sat.Fmla := eightModel_6050_6218 ++ eightModel_6218_6386

theorem eightMap_6050_6386 : eightRefs_6050_6386.map eightInterpret = eightModel_6050_6386 := by
  change (eightRefs_6050_6218 ++ eightRefs_6218_6386).map eightInterpret = eightModel_6050_6218 ++ eightModel_6218_6386
  rw [List.map_append, eightMap_6050_6218, eightMap_6218_6386]

theorem eightEq_6050_6386 : eightModel_6050_6386 = ThirteenPhaseSAT.eight_refutation.node_6050_6386 := by
  change eightModel_6050_6218 ++ eightModel_6218_6386 =
    ThirteenPhaseSAT.eight_refutation.node_6050_6218 ++
      ThirteenPhaseSAT.eight_refutation.node_6218_6386
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6050_6218 eightEq_6218_6386

def eightRefs_6386_6470 : List (ClauseReference 52) := [
  .projected 49 114,
  .projected 49 115,
  .projected 49 116,
  .projected 49 117,
  .projected 49 118,
  .projected 49 119,
  .projected 49 120,
  .projected 49 121,
  .projected 49 122,
  .projected 49 123,
  .projected 49 124,
  .projected 49 125,
  .projected 49 126,
  .projected 49 127,
  .projected 50 0,
  .projected 50 1,
  .projected 50 2,
  .projected 50 3,
  .projected 50 4,
  .projected 50 5,
  .projected 50 6,
  .projected 50 7,
  .projected 50 8,
  .projected 50 9,
  .projected 50 10,
  .projected 50 11,
  .projected 50 12,
  .projected 50 13,
  .projected 50 14,
  .projected 50 15,
  .projected 50 16,
  .projected 50 17,
  .projected 50 18,
  .projected 50 19,
  .projected 50 20,
  .projected 50 21,
  .projected 50 22,
  .projected 50 23,
  .projected 50 24,
  .projected 50 25,
  .projected 50 26,
  .projected 50 27,
  .projected 50 28,
  .projected 50 29,
  .projected 50 30,
  .projected 50 31,
  .projected 50 32,
  .projected 50 33,
  .projected 50 34,
  .projected 50 35,
  .projected 50 36,
  .projected 50 37,
  .projected 50 38,
  .projected 50 39,
  .projected 50 40,
  .projected 50 41,
  .projected 50 42,
  .projected 50 43,
  .projected 50 44,
  .projected 50 45,
  .projected 50 46,
  .projected 50 47,
  .projected 50 48,
  .projected 50 49,
  .projected 50 50,
  .projected 50 51,
  .projected 50 52,
  .projected 50 53,
  .projected 50 54,
  .projected 50 55,
  .projected 50 56,
  .projected 50 57,
  .projected 50 58,
  .projected 50 59,
  .projected 50 60,
  .projected 50 61,
  .projected 50 62,
  .projected 50 63,
  .projected 50 64,
  .projected 50 65,
  .projected 50 66,
  .projected 50 67,
  .projected 50 68,
  .projected 50 69]

def eightModel_6386_6470 : Sat.Fmla := eightRefs_6386_6470.map eightInterpret

theorem eightMap_6386_6470 : eightRefs_6386_6470.map eightInterpret = eightModel_6386_6470 := rfl

theorem eightEq_6386_6470 : eightModel_6386_6470 = ThirteenPhaseSAT.eight_refutation.node_6386_6470 := by
  rfl

def eightRefs_6470_6554 : List (ClauseReference 52) := [
  .projected 50 70,
  .projected 50 71,
  .projected 50 72,
  .projected 50 73,
  .projected 50 74,
  .projected 50 75,
  .projected 50 76,
  .projected 50 77,
  .projected 50 78,
  .projected 50 79,
  .projected 50 80,
  .projected 50 81,
  .projected 50 82,
  .projected 50 83,
  .projected 50 84,
  .projected 50 85,
  .projected 50 86,
  .projected 50 87,
  .projected 50 88,
  .projected 50 89,
  .projected 50 90,
  .projected 50 91,
  .projected 50 92,
  .projected 50 93,
  .projected 50 94,
  .projected 50 95,
  .projected 50 96,
  .projected 50 97,
  .projected 50 98,
  .projected 50 99,
  .projected 50 100,
  .projected 50 101,
  .projected 50 102,
  .projected 50 103,
  .projected 50 104,
  .projected 50 105,
  .projected 50 106,
  .projected 50 107,
  .projected 50 108,
  .projected 50 109,
  .projected 50 110,
  .projected 50 111,
  .projected 50 112,
  .projected 50 113,
  .projected 50 114,
  .projected 50 115,
  .projected 50 116,
  .projected 50 117,
  .projected 50 118,
  .projected 50 119,
  .projected 50 120,
  .projected 50 121,
  .projected 50 122,
  .projected 50 123,
  .projected 50 124,
  .projected 50 125,
  .projected 50 126,
  .projected 50 127,
  .projected 51 0,
  .projected 51 1,
  .projected 51 2,
  .projected 51 3,
  .projected 51 4,
  .projected 51 5,
  .projected 51 6,
  .projected 51 7,
  .projected 51 8,
  .projected 51 9,
  .projected 51 10,
  .projected 51 11,
  .projected 51 12,
  .projected 51 13,
  .projected 51 14,
  .projected 51 15,
  .projected 51 16,
  .projected 51 17,
  .projected 51 18,
  .projected 51 19,
  .projected 51 20,
  .projected 51 21,
  .projected 51 22,
  .projected 51 23,
  .projected 51 24,
  .projected 51 25]

def eightModel_6470_6554 : Sat.Fmla := eightRefs_6470_6554.map eightInterpret

theorem eightMap_6470_6554 : eightRefs_6470_6554.map eightInterpret = eightModel_6470_6554 := rfl

theorem eightEq_6470_6554 : eightModel_6470_6554 = ThirteenPhaseSAT.eight_refutation.node_6470_6554 := by
  rfl

def eightRefs_6386_6554 : List (ClauseReference 52) := eightRefs_6386_6470 ++ eightRefs_6470_6554

def eightModel_6386_6554 : Sat.Fmla := eightModel_6386_6470 ++ eightModel_6470_6554

theorem eightMap_6386_6554 : eightRefs_6386_6554.map eightInterpret = eightModel_6386_6554 := by
  change (eightRefs_6386_6470 ++ eightRefs_6470_6554).map eightInterpret = eightModel_6386_6470 ++ eightModel_6470_6554
  rw [List.map_append, eightMap_6386_6470, eightMap_6470_6554]

theorem eightEq_6386_6554 : eightModel_6386_6554 = ThirteenPhaseSAT.eight_refutation.node_6386_6554 := by
  change eightModel_6386_6470 ++ eightModel_6470_6554 =
    ThirteenPhaseSAT.eight_refutation.node_6386_6470 ++
      ThirteenPhaseSAT.eight_refutation.node_6470_6554
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6386_6470 eightEq_6470_6554

def eightRefs_6554_6638 : List (ClauseReference 52) := [
  .projected 51 26,
  .projected 51 27,
  .projected 51 28,
  .projected 51 29,
  .projected 51 30,
  .projected 51 31,
  .projected 51 32,
  .projected 51 33,
  .projected 51 34,
  .projected 51 35,
  .projected 51 36,
  .projected 51 37,
  .projected 51 38,
  .projected 51 39,
  .projected 51 40,
  .projected 51 41,
  .projected 51 42,
  .projected 51 43,
  .projected 51 44,
  .projected 51 45,
  .projected 51 46,
  .projected 51 47,
  .projected 51 48,
  .projected 51 49,
  .projected 51 50,
  .projected 51 51,
  .projected 51 52,
  .projected 51 53,
  .projected 51 54,
  .projected 51 55,
  .projected 51 56,
  .projected 51 57,
  .projected 51 58,
  .projected 51 59,
  .projected 51 60,
  .projected 51 61,
  .projected 51 62,
  .projected 51 63,
  .projected 51 64,
  .projected 51 65,
  .projected 51 66,
  .projected 51 67,
  .projected 51 68,
  .projected 51 69,
  .projected 51 70,
  .projected 51 71,
  .projected 51 72,
  .projected 51 73,
  .projected 51 74,
  .projected 51 75,
  .projected 51 76,
  .projected 51 77,
  .projected 51 78,
  .projected 51 79,
  .projected 51 80,
  .projected 51 81,
  .projected 51 82,
  .projected 51 83,
  .projected 51 84,
  .projected 51 85,
  .projected 51 86,
  .projected 51 87,
  .projected 51 88,
  .projected 51 89,
  .projected 51 90,
  .projected 51 91,
  .projected 51 92,
  .projected 51 93,
  .projected 51 94,
  .projected 51 95,
  .projected 51 96,
  .projected 51 97,
  .projected 51 98,
  .projected 51 99,
  .projected 51 100,
  .projected 51 101,
  .projected 51 102,
  .projected 51 103,
  .projected 51 104,
  .projected 51 105,
  .projected 51 106,
  .projected 51 107,
  .projected 51 108,
  .projected 51 109]

def eightModel_6554_6638 : Sat.Fmla := eightRefs_6554_6638.map eightInterpret

theorem eightMap_6554_6638 : eightRefs_6554_6638.map eightInterpret = eightModel_6554_6638 := rfl

theorem eightEq_6554_6638 : eightModel_6554_6638 = ThirteenPhaseSAT.eight_refutation.node_6554_6638 := by
  rfl

def eightRefs_6638_6722 : List (ClauseReference 52) := [
  .projected 51 110,
  .projected 51 111,
  .projected 51 112,
  .projected 51 113,
  .projected 51 114,
  .projected 51 115,
  .projected 51 116,
  .projected 51 117,
  .projected 51 118,
  .projected 51 119,
  .projected 51 120,
  .projected 51 121,
  .projected 51 122,
  .projected 51 123,
  .projected 51 124,
  .projected 51 125,
  .projected 51 126,
  .projected 51 127,
  .projected 52 0,
  .projected 52 1,
  .projected 52 2,
  .projected 52 3,
  .projected 52 4,
  .projected 52 5,
  .projected 52 6,
  .projected 52 7,
  .projected 52 8,
  .projected 52 9,
  .projected 52 10,
  .projected 52 11,
  .projected 52 12,
  .projected 52 13,
  .projected 52 14,
  .projected 52 15,
  .projected 52 16,
  .projected 52 17,
  .projected 52 18,
  .projected 52 19,
  .projected 52 20,
  .projected 52 21,
  .projected 52 22,
  .projected 52 23,
  .projected 52 24,
  .projected 52 25,
  .projected 52 26,
  .projected 52 27,
  .projected 52 28,
  .projected 52 29,
  .projected 52 30,
  .projected 52 31,
  .projected 52 32,
  .projected 52 33,
  .projected 52 34,
  .projected 52 35,
  .projected 52 36,
  .projected 52 37,
  .projected 52 38,
  .projected 52 39,
  .projected 52 40,
  .projected 52 41,
  .projected 52 42,
  .projected 52 43,
  .projected 52 44,
  .projected 52 45,
  .projected 52 46,
  .projected 52 47,
  .projected 52 48,
  .projected 52 49,
  .projected 52 50,
  .projected 52 51,
  .projected 52 52,
  .projected 52 53,
  .projected 52 54,
  .projected 52 55,
  .projected 52 56,
  .projected 52 57,
  .projected 52 58,
  .projected 52 59,
  .projected 52 60,
  .projected 52 61,
  .projected 52 62,
  .projected 52 63,
  .projected 52 64,
  .projected 52 65]

def eightModel_6638_6722 : Sat.Fmla := eightRefs_6638_6722.map eightInterpret

theorem eightMap_6638_6722 : eightRefs_6638_6722.map eightInterpret = eightModel_6638_6722 := rfl

theorem eightEq_6638_6722 : eightModel_6638_6722 = ThirteenPhaseSAT.eight_refutation.node_6638_6722 := by
  rfl

def eightRefs_6554_6722 : List (ClauseReference 52) := eightRefs_6554_6638 ++ eightRefs_6638_6722

def eightModel_6554_6722 : Sat.Fmla := eightModel_6554_6638 ++ eightModel_6638_6722

theorem eightMap_6554_6722 : eightRefs_6554_6722.map eightInterpret = eightModel_6554_6722 := by
  change (eightRefs_6554_6638 ++ eightRefs_6638_6722).map eightInterpret = eightModel_6554_6638 ++ eightModel_6638_6722
  rw [List.map_append, eightMap_6554_6638, eightMap_6638_6722]

theorem eightEq_6554_6722 : eightModel_6554_6722 = ThirteenPhaseSAT.eight_refutation.node_6554_6722 := by
  change eightModel_6554_6638 ++ eightModel_6638_6722 =
    ThirteenPhaseSAT.eight_refutation.node_6554_6638 ++
      ThirteenPhaseSAT.eight_refutation.node_6638_6722
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6554_6638 eightEq_6638_6722

def eightRefs_6386_6722 : List (ClauseReference 52) := eightRefs_6386_6554 ++ eightRefs_6554_6722

def eightModel_6386_6722 : Sat.Fmla := eightModel_6386_6554 ++ eightModel_6554_6722

theorem eightMap_6386_6722 : eightRefs_6386_6722.map eightInterpret = eightModel_6386_6722 := by
  change (eightRefs_6386_6554 ++ eightRefs_6554_6722).map eightInterpret = eightModel_6386_6554 ++ eightModel_6554_6722
  rw [List.map_append, eightMap_6386_6554, eightMap_6554_6722]

theorem eightEq_6386_6722 : eightModel_6386_6722 = ThirteenPhaseSAT.eight_refutation.node_6386_6722 := by
  change eightModel_6386_6554 ++ eightModel_6554_6722 =
    ThirteenPhaseSAT.eight_refutation.node_6386_6554 ++
      ThirteenPhaseSAT.eight_refutation.node_6554_6722
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6386_6554 eightEq_6554_6722

def eightRefs_6050_6722 : List (ClauseReference 52) := eightRefs_6050_6386 ++ eightRefs_6386_6722

def eightModel_6050_6722 : Sat.Fmla := eightModel_6050_6386 ++ eightModel_6386_6722

theorem eightMap_6050_6722 : eightRefs_6050_6722.map eightInterpret = eightModel_6050_6722 := by
  change (eightRefs_6050_6386 ++ eightRefs_6386_6722).map eightInterpret = eightModel_6050_6386 ++ eightModel_6386_6722
  rw [List.map_append, eightMap_6050_6386, eightMap_6386_6722]

theorem eightEq_6050_6722 : eightModel_6050_6722 = ThirteenPhaseSAT.eight_refutation.node_6050_6722 := by
  change eightModel_6050_6386 ++ eightModel_6386_6722 =
    ThirteenPhaseSAT.eight_refutation.node_6050_6386 ++
      ThirteenPhaseSAT.eight_refutation.node_6386_6722
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6050_6386 eightEq_6386_6722

def eightRefs_5378_6722 : List (ClauseReference 52) := eightRefs_5378_6050 ++ eightRefs_6050_6722

def eightModel_5378_6722 : Sat.Fmla := eightModel_5378_6050 ++ eightModel_6050_6722

theorem eightMap_5378_6722 : eightRefs_5378_6722.map eightInterpret = eightModel_5378_6722 := by
  change (eightRefs_5378_6050 ++ eightRefs_6050_6722).map eightInterpret = eightModel_5378_6050 ++ eightModel_6050_6722
  rw [List.map_append, eightMap_5378_6050, eightMap_6050_6722]

theorem eightEq_5378_6722 : eightModel_5378_6722 = ThirteenPhaseSAT.eight_refutation.node_5378_6722 := by
  change eightModel_5378_6050 ++ eightModel_6050_6722 =
    ThirteenPhaseSAT.eight_refutation.node_5378_6050 ++
      ThirteenPhaseSAT.eight_refutation.node_6050_6722
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5378_6050 eightEq_6050_6722

def eightRefs_6722_6806 : List (ClauseReference 52) := [
  .projected 52 66,
  .projected 52 67,
  .projected 52 68,
  .projected 52 69,
  .projected 52 70,
  .projected 52 71,
  .projected 52 72,
  .projected 52 73,
  .projected 52 74,
  .projected 52 75,
  .projected 52 76,
  .projected 52 77,
  .projected 52 78,
  .projected 52 79,
  .projected 52 80,
  .projected 52 81,
  .projected 52 82,
  .projected 52 83,
  .projected 52 84,
  .projected 52 85,
  .projected 52 86,
  .projected 52 87,
  .projected 52 88,
  .projected 52 89,
  .projected 52 90,
  .projected 52 91,
  .projected 52 92,
  .projected 52 93,
  .projected 52 94,
  .projected 52 95,
  .projected 52 96,
  .projected 52 97,
  .projected 52 98,
  .projected 52 99,
  .projected 52 100,
  .projected 52 101,
  .projected 52 102,
  .projected 52 103,
  .projected 52 104,
  .projected 52 105,
  .projected 52 106,
  .projected 52 107,
  .projected 52 108,
  .projected 52 109,
  .projected 52 110,
  .projected 52 111,
  .projected 52 112,
  .projected 52 113,
  .projected 52 114,
  .projected 52 115,
  .projected 52 116,
  .projected 52 117,
  .projected 52 118,
  .projected 52 119,
  .projected 52 120,
  .projected 52 121,
  .projected 52 122,
  .projected 52 123,
  .projected 52 124,
  .projected 52 125,
  .projected 52 126,
  .projected 52 127,
  .projected 53 0,
  .projected 53 1,
  .projected 53 2,
  .projected 53 3,
  .projected 53 4,
  .projected 53 5,
  .projected 53 6,
  .projected 53 7,
  .projected 53 8,
  .projected 53 9,
  .projected 53 10,
  .projected 53 11,
  .projected 53 12,
  .projected 53 13,
  .projected 53 14,
  .projected 53 15,
  .projected 53 16,
  .projected 53 17,
  .projected 53 18,
  .projected 53 19,
  .projected 53 20,
  .projected 53 21]

def eightModel_6722_6806 : Sat.Fmla := eightRefs_6722_6806.map eightInterpret

theorem eightMap_6722_6806 : eightRefs_6722_6806.map eightInterpret = eightModel_6722_6806 := rfl

theorem eightEq_6722_6806 : eightModel_6722_6806 = ThirteenPhaseSAT.eight_refutation.node_6722_6806 := by
  rfl

def eightRefs_6806_6890 : List (ClauseReference 52) := [
  .projected 53 22,
  .projected 53 23,
  .projected 53 24,
  .projected 53 25,
  .projected 53 26,
  .projected 53 27,
  .projected 53 28,
  .projected 53 29,
  .projected 53 30,
  .projected 53 31,
  .projected 53 32,
  .projected 53 33,
  .projected 53 34,
  .projected 53 35,
  .projected 53 36,
  .projected 53 37,
  .projected 53 38,
  .projected 53 39,
  .projected 53 40,
  .projected 53 41,
  .projected 53 42,
  .projected 53 43,
  .projected 53 44,
  .projected 53 45,
  .projected 53 46,
  .projected 53 47,
  .projected 53 48,
  .projected 53 49,
  .projected 53 50,
  .projected 53 51,
  .projected 53 52,
  .projected 53 53,
  .projected 53 54,
  .projected 53 55,
  .projected 53 56,
  .projected 53 57,
  .projected 53 58,
  .projected 53 59,
  .projected 53 60,
  .projected 53 61,
  .projected 53 62,
  .projected 53 63,
  .projected 53 64,
  .projected 53 65,
  .projected 53 66,
  .projected 53 67,
  .projected 53 68,
  .projected 53 69,
  .projected 53 70,
  .projected 53 71,
  .projected 53 72,
  .projected 53 73,
  .projected 53 74,
  .projected 53 75,
  .projected 53 76,
  .projected 53 77,
  .projected 53 78,
  .projected 53 79,
  .projected 53 80,
  .projected 53 81,
  .projected 53 82,
  .projected 53 83,
  .projected 53 84,
  .projected 53 85,
  .projected 53 86,
  .projected 53 87,
  .projected 53 88,
  .projected 53 89,
  .projected 53 90,
  .projected 53 91,
  .projected 53 92,
  .projected 53 93,
  .projected 53 94,
  .projected 53 95,
  .projected 53 96,
  .projected 53 97,
  .projected 53 98,
  .projected 53 99,
  .projected 53 100,
  .projected 53 101,
  .projected 53 102,
  .projected 53 103,
  .projected 53 104,
  .projected 53 105]

def eightModel_6806_6890 : Sat.Fmla := eightRefs_6806_6890.map eightInterpret

theorem eightMap_6806_6890 : eightRefs_6806_6890.map eightInterpret = eightModel_6806_6890 := rfl

theorem eightEq_6806_6890 : eightModel_6806_6890 = ThirteenPhaseSAT.eight_refutation.node_6806_6890 := by
  rfl

def eightRefs_6722_6890 : List (ClauseReference 52) := eightRefs_6722_6806 ++ eightRefs_6806_6890

def eightModel_6722_6890 : Sat.Fmla := eightModel_6722_6806 ++ eightModel_6806_6890

theorem eightMap_6722_6890 : eightRefs_6722_6890.map eightInterpret = eightModel_6722_6890 := by
  change (eightRefs_6722_6806 ++ eightRefs_6806_6890).map eightInterpret = eightModel_6722_6806 ++ eightModel_6806_6890
  rw [List.map_append, eightMap_6722_6806, eightMap_6806_6890]

theorem eightEq_6722_6890 : eightModel_6722_6890 = ThirteenPhaseSAT.eight_refutation.node_6722_6890 := by
  change eightModel_6722_6806 ++ eightModel_6806_6890 =
    ThirteenPhaseSAT.eight_refutation.node_6722_6806 ++
      ThirteenPhaseSAT.eight_refutation.node_6806_6890
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6722_6806 eightEq_6806_6890

def eightRefs_6890_6974 : List (ClauseReference 52) := [
  .projected 53 106,
  .projected 53 107,
  .projected 53 108,
  .projected 53 109,
  .projected 53 110,
  .projected 53 111,
  .projected 53 112,
  .projected 53 113,
  .projected 53 114,
  .projected 53 115,
  .projected 53 116,
  .projected 53 117,
  .projected 53 118,
  .projected 53 119,
  .projected 53 120,
  .projected 53 121,
  .projected 53 122,
  .projected 53 123,
  .projected 53 124,
  .projected 53 125,
  .projected 53 126,
  .projected 53 127,
  .projected 54 0,
  .projected 54 1,
  .projected 54 2,
  .projected 54 3,
  .projected 54 4,
  .projected 54 5,
  .projected 54 6,
  .projected 54 7,
  .projected 54 8,
  .projected 54 9,
  .projected 54 10,
  .projected 54 11,
  .projected 54 12,
  .projected 54 13,
  .projected 54 14,
  .projected 54 15,
  .projected 54 16,
  .projected 54 17,
  .projected 54 18,
  .projected 54 19,
  .projected 54 20,
  .projected 54 21,
  .projected 54 22,
  .projected 54 23,
  .projected 54 24,
  .projected 54 25,
  .projected 54 26,
  .projected 54 27,
  .projected 54 28,
  .projected 54 29,
  .projected 54 30,
  .projected 54 31,
  .projected 54 32,
  .projected 54 33,
  .projected 54 34,
  .projected 54 35,
  .projected 54 36,
  .projected 54 37,
  .projected 54 38,
  .projected 54 39,
  .projected 54 40,
  .projected 54 41,
  .projected 54 42,
  .projected 54 43,
  .projected 54 44,
  .projected 54 45,
  .projected 54 46,
  .projected 54 47,
  .projected 54 48,
  .projected 54 49,
  .projected 54 50,
  .projected 54 51,
  .projected 54 52,
  .projected 54 53,
  .projected 54 54,
  .projected 54 55,
  .projected 54 56,
  .projected 54 57,
  .projected 54 58,
  .projected 54 59,
  .projected 54 60,
  .projected 54 61]

def eightModel_6890_6974 : Sat.Fmla := eightRefs_6890_6974.map eightInterpret

theorem eightMap_6890_6974 : eightRefs_6890_6974.map eightInterpret = eightModel_6890_6974 := rfl

theorem eightEq_6890_6974 : eightModel_6890_6974 = ThirteenPhaseSAT.eight_refutation.node_6890_6974 := by
  rfl

def eightRefs_6974_7058 : List (ClauseReference 52) := [
  .projected 54 62,
  .projected 54 63,
  .projected 54 64,
  .projected 54 65,
  .projected 54 66,
  .projected 54 67,
  .projected 54 68,
  .projected 54 69,
  .projected 54 70,
  .projected 54 71,
  .projected 54 72,
  .projected 54 73,
  .projected 54 74,
  .projected 54 75,
  .projected 54 76,
  .projected 54 77,
  .projected 54 78,
  .projected 54 79,
  .projected 54 80,
  .projected 54 81,
  .projected 54 82,
  .projected 54 83,
  .projected 54 84,
  .projected 54 85,
  .projected 54 86,
  .projected 54 87,
  .projected 54 88,
  .projected 54 89,
  .projected 54 90,
  .projected 54 91,
  .projected 54 92,
  .projected 54 93,
  .projected 54 94,
  .projected 54 95,
  .projected 54 96,
  .projected 54 97,
  .projected 54 98,
  .projected 54 99,
  .projected 54 100,
  .projected 54 101,
  .projected 54 102,
  .projected 54 103,
  .projected 54 104,
  .projected 54 105,
  .projected 54 106,
  .projected 54 107,
  .projected 54 108,
  .projected 54 109,
  .projected 54 110,
  .projected 54 111,
  .projected 54 112,
  .projected 54 113,
  .projected 54 114,
  .projected 54 115,
  .projected 54 116,
  .projected 54 117,
  .projected 54 118,
  .projected 54 119,
  .projected 54 120,
  .projected 54 121,
  .projected 54 122,
  .projected 54 123,
  .projected 54 124,
  .projected 54 125,
  .projected 54 126,
  .projected 54 127,
  .projected 55 0,
  .projected 55 1,
  .projected 55 2,
  .projected 55 3,
  .projected 55 4,
  .projected 55 5,
  .projected 55 6,
  .projected 55 7,
  .projected 55 8,
  .projected 55 9,
  .projected 55 10,
  .projected 55 11,
  .projected 55 12,
  .projected 55 13,
  .projected 55 14,
  .projected 55 15,
  .projected 55 16,
  .projected 55 17]

def eightModel_6974_7058 : Sat.Fmla := eightRefs_6974_7058.map eightInterpret

theorem eightMap_6974_7058 : eightRefs_6974_7058.map eightInterpret = eightModel_6974_7058 := rfl

theorem eightEq_6974_7058 : eightModel_6974_7058 = ThirteenPhaseSAT.eight_refutation.node_6974_7058 := by
  rfl

def eightRefs_6890_7058 : List (ClauseReference 52) := eightRefs_6890_6974 ++ eightRefs_6974_7058

def eightModel_6890_7058 : Sat.Fmla := eightModel_6890_6974 ++ eightModel_6974_7058

theorem eightMap_6890_7058 : eightRefs_6890_7058.map eightInterpret = eightModel_6890_7058 := by
  change (eightRefs_6890_6974 ++ eightRefs_6974_7058).map eightInterpret = eightModel_6890_6974 ++ eightModel_6974_7058
  rw [List.map_append, eightMap_6890_6974, eightMap_6974_7058]

theorem eightEq_6890_7058 : eightModel_6890_7058 = ThirteenPhaseSAT.eight_refutation.node_6890_7058 := by
  change eightModel_6890_6974 ++ eightModel_6974_7058 =
    ThirteenPhaseSAT.eight_refutation.node_6890_6974 ++
      ThirteenPhaseSAT.eight_refutation.node_6974_7058
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6890_6974 eightEq_6974_7058

def eightRefs_6722_7058 : List (ClauseReference 52) := eightRefs_6722_6890 ++ eightRefs_6890_7058

def eightModel_6722_7058 : Sat.Fmla := eightModel_6722_6890 ++ eightModel_6890_7058

theorem eightMap_6722_7058 : eightRefs_6722_7058.map eightInterpret = eightModel_6722_7058 := by
  change (eightRefs_6722_6890 ++ eightRefs_6890_7058).map eightInterpret = eightModel_6722_6890 ++ eightModel_6890_7058
  rw [List.map_append, eightMap_6722_6890, eightMap_6890_7058]

theorem eightEq_6722_7058 : eightModel_6722_7058 = ThirteenPhaseSAT.eight_refutation.node_6722_7058 := by
  change eightModel_6722_6890 ++ eightModel_6890_7058 =
    ThirteenPhaseSAT.eight_refutation.node_6722_6890 ++
      ThirteenPhaseSAT.eight_refutation.node_6890_7058
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6722_6890 eightEq_6890_7058

def eightRefs_7058_7142 : List (ClauseReference 52) := [
  .projected 55 18,
  .projected 55 19,
  .projected 55 20,
  .projected 55 21,
  .projected 55 22,
  .projected 55 23,
  .projected 55 24,
  .projected 55 25,
  .projected 55 26,
  .projected 55 27,
  .projected 55 28,
  .projected 55 29,
  .projected 55 30,
  .projected 55 31,
  .projected 55 32,
  .projected 55 33,
  .projected 55 34,
  .projected 55 35,
  .projected 55 36,
  .projected 55 37,
  .projected 55 38,
  .projected 55 39,
  .projected 55 40,
  .projected 55 41,
  .projected 55 42,
  .projected 55 43,
  .projected 55 44,
  .projected 55 45,
  .projected 55 46,
  .projected 55 47,
  .projected 55 48,
  .projected 55 49,
  .projected 55 50,
  .projected 55 51,
  .projected 55 52,
  .projected 55 53,
  .projected 55 54,
  .projected 55 55,
  .projected 55 56,
  .projected 55 57,
  .projected 55 58,
  .projected 55 59,
  .projected 55 60,
  .projected 55 61,
  .projected 55 62,
  .projected 55 63,
  .projected 55 64,
  .projected 55 65,
  .projected 55 66,
  .projected 55 67,
  .projected 55 68,
  .projected 55 69,
  .projected 55 70,
  .projected 55 71,
  .projected 55 72,
  .projected 55 73,
  .projected 55 74,
  .projected 55 75,
  .projected 55 76,
  .projected 55 77,
  .projected 55 78,
  .projected 55 79,
  .projected 55 80,
  .projected 55 81,
  .projected 55 82,
  .projected 55 83,
  .projected 55 84,
  .projected 55 85,
  .projected 55 86,
  .projected 55 87,
  .projected 55 88,
  .projected 55 89,
  .projected 55 90,
  .projected 55 91,
  .projected 55 92,
  .projected 55 93,
  .projected 55 94,
  .projected 55 95,
  .projected 55 96,
  .projected 55 97,
  .projected 55 98,
  .projected 55 99,
  .projected 55 100,
  .projected 55 101]

def eightModel_7058_7142 : Sat.Fmla := eightRefs_7058_7142.map eightInterpret

theorem eightMap_7058_7142 : eightRefs_7058_7142.map eightInterpret = eightModel_7058_7142 := rfl

theorem eightEq_7058_7142 : eightModel_7058_7142 = ThirteenPhaseSAT.eight_refutation.node_7058_7142 := by
  rfl

def eightRefs_7142_7226 : List (ClauseReference 52) := [
  .projected 55 102,
  .projected 55 103,
  .projected 55 104,
  .projected 55 105,
  .projected 55 106,
  .projected 55 107,
  .projected 55 108,
  .projected 55 109,
  .projected 55 110,
  .projected 55 111,
  .projected 55 112,
  .projected 55 113,
  .projected 55 114,
  .projected 55 115,
  .projected 55 116,
  .projected 55 117,
  .projected 55 118,
  .projected 55 119,
  .projected 55 120,
  .projected 55 121,
  .projected 55 122,
  .projected 55 123,
  .projected 55 124,
  .projected 55 125,
  .projected 55 126,
  .projected 55 127,
  .projected 56 0,
  .projected 56 1,
  .projected 56 2,
  .projected 56 3,
  .projected 56 4,
  .projected 56 5,
  .projected 56 6,
  .projected 56 7,
  .projected 56 8,
  .projected 56 9,
  .projected 56 10,
  .projected 56 11,
  .projected 56 12,
  .projected 56 13,
  .projected 56 14,
  .projected 56 15,
  .projected 56 16,
  .projected 56 17,
  .projected 56 18,
  .projected 56 19,
  .projected 56 20,
  .projected 56 21,
  .projected 56 22,
  .projected 56 23,
  .projected 56 24,
  .projected 56 25,
  .projected 56 26,
  .projected 56 27,
  .projected 56 28,
  .projected 56 29,
  .projected 56 30,
  .projected 56 31,
  .projected 56 32,
  .projected 56 33,
  .projected 56 34,
  .projected 56 35,
  .projected 56 36,
  .projected 56 37,
  .projected 56 38,
  .projected 56 39,
  .projected 56 40,
  .projected 56 41,
  .projected 56 42,
  .projected 56 43,
  .projected 56 44,
  .projected 56 45,
  .projected 56 46,
  .projected 56 47,
  .projected 56 48,
  .projected 56 49,
  .projected 56 50,
  .projected 56 51,
  .projected 56 52,
  .projected 56 53,
  .projected 56 54,
  .projected 56 55,
  .projected 56 56,
  .projected 56 57]

def eightModel_7142_7226 : Sat.Fmla := eightRefs_7142_7226.map eightInterpret

theorem eightMap_7142_7226 : eightRefs_7142_7226.map eightInterpret = eightModel_7142_7226 := rfl

theorem eightEq_7142_7226 : eightModel_7142_7226 = ThirteenPhaseSAT.eight_refutation.node_7142_7226 := by
  rfl

def eightRefs_7058_7226 : List (ClauseReference 52) := eightRefs_7058_7142 ++ eightRefs_7142_7226

def eightModel_7058_7226 : Sat.Fmla := eightModel_7058_7142 ++ eightModel_7142_7226

theorem eightMap_7058_7226 : eightRefs_7058_7226.map eightInterpret = eightModel_7058_7226 := by
  change (eightRefs_7058_7142 ++ eightRefs_7142_7226).map eightInterpret = eightModel_7058_7142 ++ eightModel_7142_7226
  rw [List.map_append, eightMap_7058_7142, eightMap_7142_7226]

theorem eightEq_7058_7226 : eightModel_7058_7226 = ThirteenPhaseSAT.eight_refutation.node_7058_7226 := by
  change eightModel_7058_7142 ++ eightModel_7142_7226 =
    ThirteenPhaseSAT.eight_refutation.node_7058_7142 ++
      ThirteenPhaseSAT.eight_refutation.node_7142_7226
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7058_7142 eightEq_7142_7226

def eightRefs_7226_7310 : List (ClauseReference 52) := [
  .projected 56 58,
  .projected 56 59,
  .projected 56 60,
  .projected 56 61,
  .projected 56 62,
  .projected 56 63,
  .projected 56 64,
  .projected 56 65,
  .projected 56 66,
  .projected 56 67,
  .projected 56 68,
  .projected 56 69,
  .projected 56 70,
  .projected 56 71,
  .projected 56 72,
  .projected 56 73,
  .projected 56 74,
  .projected 56 75,
  .projected 56 76,
  .projected 56 77,
  .projected 56 78,
  .projected 56 79,
  .projected 56 80,
  .projected 56 81,
  .projected 56 82,
  .projected 56 83,
  .projected 56 84,
  .projected 56 85,
  .projected 56 86,
  .projected 56 87,
  .projected 56 88,
  .projected 56 89,
  .projected 56 90,
  .projected 56 91,
  .projected 56 92,
  .projected 56 93,
  .projected 56 94,
  .projected 56 95,
  .projected 56 96,
  .projected 56 97,
  .projected 56 98,
  .projected 56 99,
  .projected 56 100,
  .projected 56 101,
  .projected 56 102,
  .projected 56 103,
  .projected 56 104,
  .projected 56 105,
  .projected 56 106,
  .projected 56 107,
  .projected 56 108,
  .projected 56 109,
  .projected 56 110,
  .projected 56 111,
  .projected 56 112,
  .projected 56 113,
  .projected 56 114,
  .projected 56 115,
  .projected 56 116,
  .projected 56 117,
  .projected 56 118,
  .projected 56 119,
  .projected 56 120,
  .projected 56 121,
  .projected 56 122,
  .projected 56 123,
  .projected 56 124,
  .projected 56 125,
  .projected 56 126,
  .projected 56 127,
  .projected 57 0,
  .projected 57 1,
  .projected 57 2,
  .projected 57 3,
  .projected 57 4,
  .projected 57 5,
  .projected 57 6,
  .projected 57 7,
  .projected 57 8,
  .projected 57 9,
  .projected 57 10,
  .projected 57 11,
  .projected 57 12,
  .projected 57 13]

def eightModel_7226_7310 : Sat.Fmla := eightRefs_7226_7310.map eightInterpret

theorem eightMap_7226_7310 : eightRefs_7226_7310.map eightInterpret = eightModel_7226_7310 := rfl

theorem eightEq_7226_7310 : eightModel_7226_7310 = ThirteenPhaseSAT.eight_refutation.node_7226_7310 := by
  rfl

def eightRefs_7310_7394 : List (ClauseReference 52) := [
  .projected 57 14,
  .projected 57 15,
  .projected 57 16,
  .projected 57 17,
  .projected 57 18,
  .projected 57 19,
  .projected 57 20,
  .projected 57 21,
  .projected 57 22,
  .projected 57 23,
  .projected 57 24,
  .projected 57 25,
  .projected 57 26,
  .projected 57 27,
  .projected 57 28,
  .projected 57 29,
  .projected 57 30,
  .projected 57 31,
  .projected 57 32,
  .projected 57 33,
  .projected 57 34,
  .projected 57 35,
  .projected 57 36,
  .projected 57 37,
  .projected 57 38,
  .projected 57 39,
  .projected 57 40,
  .projected 57 41,
  .projected 57 42,
  .projected 57 43,
  .projected 57 44,
  .projected 57 45,
  .projected 57 46,
  .projected 57 47,
  .projected 57 48,
  .projected 57 49,
  .projected 57 50,
  .projected 57 51,
  .projected 57 52,
  .projected 57 53,
  .projected 57 54,
  .projected 57 55,
  .projected 57 56,
  .projected 57 57,
  .projected 57 58,
  .projected 57 59,
  .projected 57 60,
  .projected 57 61,
  .projected 57 62,
  .projected 57 63,
  .projected 57 64,
  .projected 57 65,
  .projected 57 66,
  .projected 57 67,
  .projected 57 68,
  .projected 57 69,
  .projected 57 70,
  .projected 57 71,
  .projected 57 72,
  .projected 57 73,
  .projected 57 74,
  .projected 57 75,
  .projected 57 76,
  .projected 57 77,
  .projected 57 78,
  .projected 57 79,
  .projected 57 80,
  .projected 57 81,
  .projected 57 82,
  .projected 57 83,
  .projected 57 84,
  .projected 57 85,
  .projected 57 86,
  .projected 57 87,
  .projected 57 88,
  .projected 57 89,
  .projected 57 90,
  .projected 57 91,
  .projected 57 92,
  .projected 57 93,
  .projected 57 94,
  .projected 57 95,
  .projected 57 96,
  .projected 57 97]

def eightModel_7310_7394 : Sat.Fmla := eightRefs_7310_7394.map eightInterpret

theorem eightMap_7310_7394 : eightRefs_7310_7394.map eightInterpret = eightModel_7310_7394 := rfl

theorem eightEq_7310_7394 : eightModel_7310_7394 = ThirteenPhaseSAT.eight_refutation.node_7310_7394 := by
  rfl

def eightRefs_7226_7394 : List (ClauseReference 52) := eightRefs_7226_7310 ++ eightRefs_7310_7394

def eightModel_7226_7394 : Sat.Fmla := eightModel_7226_7310 ++ eightModel_7310_7394

theorem eightMap_7226_7394 : eightRefs_7226_7394.map eightInterpret = eightModel_7226_7394 := by
  change (eightRefs_7226_7310 ++ eightRefs_7310_7394).map eightInterpret = eightModel_7226_7310 ++ eightModel_7310_7394
  rw [List.map_append, eightMap_7226_7310, eightMap_7310_7394]

theorem eightEq_7226_7394 : eightModel_7226_7394 = ThirteenPhaseSAT.eight_refutation.node_7226_7394 := by
  change eightModel_7226_7310 ++ eightModel_7310_7394 =
    ThirteenPhaseSAT.eight_refutation.node_7226_7310 ++
      ThirteenPhaseSAT.eight_refutation.node_7310_7394
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7226_7310 eightEq_7310_7394

def eightRefs_7058_7394 : List (ClauseReference 52) := eightRefs_7058_7226 ++ eightRefs_7226_7394

def eightModel_7058_7394 : Sat.Fmla := eightModel_7058_7226 ++ eightModel_7226_7394

theorem eightMap_7058_7394 : eightRefs_7058_7394.map eightInterpret = eightModel_7058_7394 := by
  change (eightRefs_7058_7226 ++ eightRefs_7226_7394).map eightInterpret = eightModel_7058_7226 ++ eightModel_7226_7394
  rw [List.map_append, eightMap_7058_7226, eightMap_7226_7394]

theorem eightEq_7058_7394 : eightModel_7058_7394 = ThirteenPhaseSAT.eight_refutation.node_7058_7394 := by
  change eightModel_7058_7226 ++ eightModel_7226_7394 =
    ThirteenPhaseSAT.eight_refutation.node_7058_7226 ++
      ThirteenPhaseSAT.eight_refutation.node_7226_7394
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7058_7226 eightEq_7226_7394

def eightRefs_6722_7394 : List (ClauseReference 52) := eightRefs_6722_7058 ++ eightRefs_7058_7394

def eightModel_6722_7394 : Sat.Fmla := eightModel_6722_7058 ++ eightModel_7058_7394

theorem eightMap_6722_7394 : eightRefs_6722_7394.map eightInterpret = eightModel_6722_7394 := by
  change (eightRefs_6722_7058 ++ eightRefs_7058_7394).map eightInterpret = eightModel_6722_7058 ++ eightModel_7058_7394
  rw [List.map_append, eightMap_6722_7058, eightMap_7058_7394]

theorem eightEq_6722_7394 : eightModel_6722_7394 = ThirteenPhaseSAT.eight_refutation.node_6722_7394 := by
  change eightModel_6722_7058 ++ eightModel_7058_7394 =
    ThirteenPhaseSAT.eight_refutation.node_6722_7058 ++
      ThirteenPhaseSAT.eight_refutation.node_7058_7394
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6722_7058 eightEq_7058_7394

def eightRefs_7394_7478 : List (ClauseReference 52) := [
  .projected 57 98,
  .projected 57 99,
  .projected 57 100,
  .projected 57 101,
  .projected 57 102,
  .projected 57 103,
  .projected 57 104,
  .projected 57 105,
  .projected 57 106,
  .projected 57 107,
  .projected 57 108,
  .projected 57 109,
  .projected 57 110,
  .projected 57 111,
  .projected 57 112,
  .projected 57 113,
  .projected 57 114,
  .projected 57 115,
  .projected 57 116,
  .projected 57 117,
  .projected 57 118,
  .projected 57 119,
  .projected 57 120,
  .projected 57 121,
  .projected 57 122,
  .projected 57 123,
  .projected 57 124,
  .projected 57 125,
  .projected 57 126,
  .projected 57 127,
  .projected 58 0,
  .projected 58 1,
  .projected 58 2,
  .projected 58 3,
  .projected 58 4,
  .projected 58 5,
  .projected 58 6,
  .projected 58 7,
  .projected 58 8,
  .projected 58 9,
  .projected 58 10,
  .projected 58 11,
  .projected 58 12,
  .projected 58 13,
  .projected 58 14,
  .projected 58 15,
  .projected 58 16,
  .projected 58 17,
  .projected 58 18,
  .projected 58 19,
  .projected 58 20,
  .projected 58 21,
  .projected 58 22,
  .projected 58 23,
  .projected 58 24,
  .projected 58 25,
  .projected 58 26,
  .projected 58 27,
  .projected 58 28,
  .projected 58 29,
  .projected 58 30,
  .projected 58 31,
  .projected 58 32,
  .projected 58 33,
  .projected 58 34,
  .projected 58 35,
  .projected 58 36,
  .projected 58 37,
  .projected 58 38,
  .projected 58 39,
  .projected 58 40,
  .projected 58 41,
  .projected 58 42,
  .projected 58 43,
  .projected 58 44,
  .projected 58 45,
  .projected 58 46,
  .projected 58 47,
  .projected 58 48,
  .projected 58 49,
  .projected 58 50,
  .projected 58 51,
  .projected 58 52,
  .projected 58 53]

def eightModel_7394_7478 : Sat.Fmla := eightRefs_7394_7478.map eightInterpret

theorem eightMap_7394_7478 : eightRefs_7394_7478.map eightInterpret = eightModel_7394_7478 := rfl

theorem eightEq_7394_7478 : eightModel_7394_7478 = ThirteenPhaseSAT.eight_refutation.node_7394_7478 := by
  rfl

def eightRefs_7478_7562 : List (ClauseReference 52) := [
  .projected 58 54,
  .projected 58 55,
  .projected 58 56,
  .projected 58 57,
  .projected 58 58,
  .projected 58 59,
  .projected 58 60,
  .projected 58 61,
  .projected 58 62,
  .projected 58 63,
  .projected 58 64,
  .projected 58 65,
  .projected 58 66,
  .projected 58 67,
  .projected 58 68,
  .projected 58 69,
  .projected 58 70,
  .projected 58 71,
  .projected 58 72,
  .projected 58 73,
  .projected 58 74,
  .projected 58 75,
  .projected 58 76,
  .projected 58 77,
  .projected 58 78,
  .projected 58 79,
  .projected 58 80,
  .projected 58 81,
  .projected 58 82,
  .projected 58 83,
  .projected 58 84,
  .projected 58 85,
  .projected 58 86,
  .projected 58 87,
  .projected 58 88,
  .projected 58 89,
  .projected 58 90,
  .projected 58 91,
  .projected 58 92,
  .projected 58 93,
  .projected 58 94,
  .projected 58 95,
  .projected 58 96,
  .projected 58 97,
  .projected 58 98,
  .projected 58 99,
  .projected 58 100,
  .projected 58 101,
  .projected 58 102,
  .projected 58 103,
  .projected 58 104,
  .projected 58 105,
  .projected 58 106,
  .projected 58 107,
  .projected 58 108,
  .projected 58 109,
  .projected 58 110,
  .projected 58 111,
  .projected 58 112,
  .projected 58 113,
  .projected 58 114,
  .projected 58 115,
  .projected 58 116,
  .projected 58 117,
  .projected 58 118,
  .projected 58 119,
  .projected 58 120,
  .projected 58 121,
  .projected 58 122,
  .projected 58 123,
  .projected 58 124,
  .projected 58 125,
  .projected 58 126,
  .projected 58 127,
  .projected 59 0,
  .projected 59 1,
  .projected 59 2,
  .projected 59 3,
  .projected 59 4,
  .projected 59 5,
  .projected 59 6,
  .projected 59 7,
  .projected 59 8,
  .projected 59 9]

def eightModel_7478_7562 : Sat.Fmla := eightRefs_7478_7562.map eightInterpret

theorem eightMap_7478_7562 : eightRefs_7478_7562.map eightInterpret = eightModel_7478_7562 := rfl

theorem eightEq_7478_7562 : eightModel_7478_7562 = ThirteenPhaseSAT.eight_refutation.node_7478_7562 := by
  rfl

def eightRefs_7394_7562 : List (ClauseReference 52) := eightRefs_7394_7478 ++ eightRefs_7478_7562

def eightModel_7394_7562 : Sat.Fmla := eightModel_7394_7478 ++ eightModel_7478_7562

theorem eightMap_7394_7562 : eightRefs_7394_7562.map eightInterpret = eightModel_7394_7562 := by
  change (eightRefs_7394_7478 ++ eightRefs_7478_7562).map eightInterpret = eightModel_7394_7478 ++ eightModel_7478_7562
  rw [List.map_append, eightMap_7394_7478, eightMap_7478_7562]

theorem eightEq_7394_7562 : eightModel_7394_7562 = ThirteenPhaseSAT.eight_refutation.node_7394_7562 := by
  change eightModel_7394_7478 ++ eightModel_7478_7562 =
    ThirteenPhaseSAT.eight_refutation.node_7394_7478 ++
      ThirteenPhaseSAT.eight_refutation.node_7478_7562
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7394_7478 eightEq_7478_7562

def eightRefs_7562_7646 : List (ClauseReference 52) := [
  .projected 59 10,
  .projected 59 11,
  .projected 59 12,
  .projected 59 13,
  .projected 59 14,
  .projected 59 15,
  .projected 59 16,
  .projected 59 17,
  .projected 59 18,
  .projected 59 19,
  .projected 59 20,
  .projected 59 21,
  .projected 59 22,
  .projected 59 23,
  .projected 59 24,
  .projected 59 25,
  .projected 59 26,
  .projected 59 27,
  .projected 59 28,
  .projected 59 29,
  .projected 59 30,
  .projected 59 31,
  .projected 59 32,
  .projected 59 33,
  .projected 59 34,
  .projected 59 35,
  .projected 59 36,
  .projected 59 37,
  .projected 59 38,
  .projected 59 39,
  .projected 59 40,
  .projected 59 41,
  .projected 59 42,
  .projected 59 43,
  .projected 59 44,
  .projected 59 45,
  .projected 59 46,
  .projected 59 47,
  .projected 59 48,
  .projected 59 49,
  .projected 59 50,
  .projected 59 51,
  .projected 59 52,
  .projected 59 53,
  .projected 59 54,
  .projected 59 55,
  .projected 59 56,
  .projected 59 57,
  .projected 59 58,
  .projected 59 59,
  .projected 59 60,
  .projected 59 61,
  .projected 59 62,
  .projected 59 63,
  .projected 59 64,
  .projected 59 65,
  .projected 59 66,
  .projected 59 67,
  .projected 59 68,
  .projected 59 69,
  .projected 59 70,
  .projected 59 71,
  .projected 59 72,
  .projected 59 73,
  .projected 59 74,
  .projected 59 75,
  .projected 59 76,
  .projected 59 77,
  .projected 59 78,
  .projected 59 79,
  .projected 59 80,
  .projected 59 81,
  .projected 59 82,
  .projected 59 83,
  .projected 59 84,
  .projected 59 85,
  .projected 59 86,
  .projected 59 87,
  .projected 59 88,
  .projected 59 89,
  .projected 59 90,
  .projected 59 91,
  .projected 59 92,
  .projected 59 93]

def eightModel_7562_7646 : Sat.Fmla := eightRefs_7562_7646.map eightInterpret

theorem eightMap_7562_7646 : eightRefs_7562_7646.map eightInterpret = eightModel_7562_7646 := rfl

theorem eightEq_7562_7646 : eightModel_7562_7646 = ThirteenPhaseSAT.eight_refutation.node_7562_7646 := by
  rfl

def eightRefs_7646_7730 : List (ClauseReference 52) := [
  .projected 59 94,
  .projected 59 95,
  .projected 59 96,
  .projected 59 97,
  .projected 59 98,
  .projected 59 99,
  .projected 59 100,
  .projected 59 101,
  .projected 59 102,
  .projected 59 103,
  .projected 59 104,
  .projected 59 105,
  .projected 59 106,
  .projected 59 107,
  .projected 59 108,
  .projected 59 109,
  .projected 59 110,
  .projected 59 111,
  .projected 59 112,
  .projected 59 113,
  .projected 59 114,
  .projected 59 115,
  .projected 59 116,
  .projected 59 117,
  .projected 59 118,
  .projected 59 119,
  .projected 59 120,
  .projected 59 121,
  .projected 59 122,
  .projected 59 123,
  .projected 59 124,
  .projected 59 125,
  .projected 59 126,
  .projected 59 127,
  .projected 60 0,
  .projected 60 1,
  .projected 60 2,
  .projected 60 3,
  .projected 60 4,
  .projected 60 5,
  .projected 60 6,
  .projected 60 7,
  .projected 60 8,
  .projected 60 9,
  .projected 60 10,
  .projected 60 11,
  .projected 60 12,
  .projected 60 13,
  .projected 60 14,
  .projected 60 15,
  .projected 60 16,
  .projected 60 17,
  .projected 60 18,
  .projected 60 19,
  .projected 60 20,
  .projected 60 21,
  .projected 60 22,
  .projected 60 23,
  .projected 60 24,
  .projected 60 25,
  .projected 60 26,
  .projected 60 27,
  .projected 60 28,
  .projected 60 29,
  .projected 60 30,
  .projected 60 31,
  .projected 60 32,
  .projected 60 33,
  .projected 60 34,
  .projected 60 35,
  .projected 60 36,
  .projected 60 37,
  .projected 60 38,
  .projected 60 39,
  .projected 60 40,
  .projected 60 41,
  .projected 60 42,
  .projected 60 43,
  .projected 60 44,
  .projected 60 45,
  .projected 60 46,
  .projected 60 47,
  .projected 60 48,
  .projected 60 49]

def eightModel_7646_7730 : Sat.Fmla := eightRefs_7646_7730.map eightInterpret

theorem eightMap_7646_7730 : eightRefs_7646_7730.map eightInterpret = eightModel_7646_7730 := rfl

theorem eightEq_7646_7730 : eightModel_7646_7730 = ThirteenPhaseSAT.eight_refutation.node_7646_7730 := by
  rfl

def eightRefs_7562_7730 : List (ClauseReference 52) := eightRefs_7562_7646 ++ eightRefs_7646_7730

def eightModel_7562_7730 : Sat.Fmla := eightModel_7562_7646 ++ eightModel_7646_7730

theorem eightMap_7562_7730 : eightRefs_7562_7730.map eightInterpret = eightModel_7562_7730 := by
  change (eightRefs_7562_7646 ++ eightRefs_7646_7730).map eightInterpret = eightModel_7562_7646 ++ eightModel_7646_7730
  rw [List.map_append, eightMap_7562_7646, eightMap_7646_7730]

theorem eightEq_7562_7730 : eightModel_7562_7730 = ThirteenPhaseSAT.eight_refutation.node_7562_7730 := by
  change eightModel_7562_7646 ++ eightModel_7646_7730 =
    ThirteenPhaseSAT.eight_refutation.node_7562_7646 ++
      ThirteenPhaseSAT.eight_refutation.node_7646_7730
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7562_7646 eightEq_7646_7730

def eightRefs_7394_7730 : List (ClauseReference 52) := eightRefs_7394_7562 ++ eightRefs_7562_7730

def eightModel_7394_7730 : Sat.Fmla := eightModel_7394_7562 ++ eightModel_7562_7730

theorem eightMap_7394_7730 : eightRefs_7394_7730.map eightInterpret = eightModel_7394_7730 := by
  change (eightRefs_7394_7562 ++ eightRefs_7562_7730).map eightInterpret = eightModel_7394_7562 ++ eightModel_7562_7730
  rw [List.map_append, eightMap_7394_7562, eightMap_7562_7730]

theorem eightEq_7394_7730 : eightModel_7394_7730 = ThirteenPhaseSAT.eight_refutation.node_7394_7730 := by
  change eightModel_7394_7562 ++ eightModel_7562_7730 =
    ThirteenPhaseSAT.eight_refutation.node_7394_7562 ++
      ThirteenPhaseSAT.eight_refutation.node_7562_7730
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7394_7562 eightEq_7562_7730

def eightRefs_7730_7814 : List (ClauseReference 52) := [
  .projected 60 50,
  .projected 60 51,
  .projected 60 52,
  .projected 60 53,
  .projected 60 54,
  .projected 60 55,
  .projected 60 56,
  .projected 60 57,
  .projected 60 58,
  .projected 60 59,
  .projected 60 60,
  .projected 60 61,
  .projected 60 62,
  .projected 60 63,
  .projected 60 64,
  .projected 60 65,
  .projected 60 66,
  .projected 60 67,
  .projected 60 68,
  .projected 60 69,
  .projected 60 70,
  .projected 60 71,
  .projected 60 72,
  .projected 60 73,
  .projected 60 74,
  .projected 60 75,
  .projected 60 76,
  .projected 60 77,
  .projected 60 78,
  .projected 60 79,
  .projected 60 80,
  .projected 60 81,
  .projected 60 82,
  .projected 60 83,
  .projected 60 84,
  .projected 60 85,
  .projected 60 86,
  .projected 60 87,
  .projected 60 88,
  .projected 60 89,
  .projected 60 90,
  .projected 60 91,
  .projected 60 92,
  .projected 60 93,
  .projected 60 94,
  .projected 60 95,
  .projected 60 96,
  .projected 60 97,
  .projected 60 98,
  .projected 60 99,
  .projected 60 100,
  .projected 60 101,
  .projected 60 102,
  .projected 60 103,
  .projected 60 104,
  .projected 60 105,
  .projected 60 106,
  .projected 60 107,
  .projected 60 108,
  .projected 60 109,
  .projected 60 110,
  .projected 60 111,
  .projected 60 112,
  .projected 60 113,
  .projected 60 114,
  .projected 60 115,
  .projected 60 116,
  .projected 60 117,
  .projected 60 118,
  .projected 60 119,
  .projected 60 120,
  .projected 60 121,
  .projected 60 122,
  .projected 60 123,
  .projected 60 124,
  .projected 60 125,
  .projected 60 126,
  .projected 60 127,
  .projected 61 0,
  .projected 61 1,
  .projected 61 2,
  .projected 61 3,
  .projected 61 4,
  .projected 61 5]

def eightModel_7730_7814 : Sat.Fmla := eightRefs_7730_7814.map eightInterpret

theorem eightMap_7730_7814 : eightRefs_7730_7814.map eightInterpret = eightModel_7730_7814 := rfl

theorem eightEq_7730_7814 : eightModel_7730_7814 = ThirteenPhaseSAT.eight_refutation.node_7730_7814 := by
  rfl

def eightRefs_7814_7898 : List (ClauseReference 52) := [
  .projected 61 6,
  .projected 61 7,
  .projected 61 8,
  .projected 61 9,
  .projected 61 10,
  .projected 61 11,
  .projected 61 12,
  .projected 61 13,
  .projected 61 14,
  .projected 61 15,
  .projected 61 16,
  .projected 61 17,
  .projected 61 18,
  .projected 61 19,
  .projected 61 20,
  .projected 61 21,
  .projected 61 22,
  .projected 61 23,
  .projected 61 24,
  .projected 61 25,
  .projected 61 26,
  .projected 61 27,
  .projected 61 28,
  .projected 61 29,
  .projected 61 30,
  .projected 61 31,
  .projected 61 32,
  .projected 61 33,
  .projected 61 34,
  .projected 61 35,
  .projected 61 36,
  .projected 61 37,
  .projected 61 38,
  .projected 61 39,
  .projected 61 40,
  .projected 61 41,
  .projected 61 42,
  .projected 61 43,
  .projected 61 44,
  .projected 61 45,
  .projected 61 46,
  .projected 61 47,
  .projected 61 48,
  .projected 61 49,
  .projected 61 50,
  .projected 61 51,
  .projected 61 52,
  .projected 61 53,
  .projected 61 54,
  .projected 61 55,
  .projected 61 56,
  .projected 61 57,
  .projected 61 58,
  .projected 61 59,
  .projected 61 60,
  .projected 61 61,
  .projected 61 62,
  .projected 61 63,
  .projected 61 64,
  .projected 61 65,
  .projected 61 66,
  .projected 61 67,
  .projected 61 68,
  .projected 61 69,
  .projected 61 70,
  .projected 61 71,
  .projected 61 72,
  .projected 61 73,
  .projected 61 74,
  .projected 61 75,
  .projected 61 76,
  .projected 61 77,
  .projected 61 78,
  .projected 61 79,
  .projected 61 80,
  .projected 61 81,
  .projected 61 82,
  .projected 61 83,
  .projected 61 84,
  .projected 61 85,
  .projected 61 86,
  .projected 61 87,
  .projected 61 88,
  .projected 61 89]

def eightModel_7814_7898 : Sat.Fmla := eightRefs_7814_7898.map eightInterpret

theorem eightMap_7814_7898 : eightRefs_7814_7898.map eightInterpret = eightModel_7814_7898 := rfl

theorem eightEq_7814_7898 : eightModel_7814_7898 = ThirteenPhaseSAT.eight_refutation.node_7814_7898 := by
  rfl

def eightRefs_7730_7898 : List (ClauseReference 52) := eightRefs_7730_7814 ++ eightRefs_7814_7898

def eightModel_7730_7898 : Sat.Fmla := eightModel_7730_7814 ++ eightModel_7814_7898

theorem eightMap_7730_7898 : eightRefs_7730_7898.map eightInterpret = eightModel_7730_7898 := by
  change (eightRefs_7730_7814 ++ eightRefs_7814_7898).map eightInterpret = eightModel_7730_7814 ++ eightModel_7814_7898
  rw [List.map_append, eightMap_7730_7814, eightMap_7814_7898]

theorem eightEq_7730_7898 : eightModel_7730_7898 = ThirteenPhaseSAT.eight_refutation.node_7730_7898 := by
  change eightModel_7730_7814 ++ eightModel_7814_7898 =
    ThirteenPhaseSAT.eight_refutation.node_7730_7814 ++
      ThirteenPhaseSAT.eight_refutation.node_7814_7898
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7730_7814 eightEq_7814_7898

def eightRefs_7898_7982 : List (ClauseReference 52) := [
  .projected 61 90,
  .projected 61 91,
  .projected 61 92,
  .projected 61 93,
  .projected 61 94,
  .projected 61 95,
  .projected 61 96,
  .projected 61 97,
  .projected 61 98,
  .projected 61 99,
  .projected 61 100,
  .projected 61 101,
  .projected 61 102,
  .projected 61 103,
  .projected 61 104,
  .projected 61 105,
  .projected 61 106,
  .projected 61 107,
  .projected 61 108,
  .projected 61 109,
  .projected 61 110,
  .projected 61 111,
  .projected 61 112,
  .projected 61 113,
  .projected 61 114,
  .projected 61 115,
  .projected 61 116,
  .projected 61 117,
  .projected 61 118,
  .projected 61 119,
  .projected 61 120,
  .projected 61 121,
  .projected 61 122,
  .projected 61 123,
  .projected 61 124,
  .projected 61 125,
  .projected 61 126,
  .projected 61 127,
  .projected 62 0,
  .projected 62 1,
  .projected 62 2,
  .projected 62 3,
  .projected 62 4,
  .projected 62 5,
  .projected 62 6,
  .projected 62 7,
  .projected 62 8,
  .projected 62 9,
  .projected 62 10,
  .projected 62 11,
  .projected 62 12,
  .projected 62 13,
  .projected 62 14,
  .projected 62 15,
  .projected 62 16,
  .projected 62 17,
  .projected 62 18,
  .projected 62 19,
  .projected 62 20,
  .projected 62 21,
  .projected 62 22,
  .projected 62 23,
  .projected 62 24,
  .projected 62 25,
  .projected 62 26,
  .projected 62 27,
  .projected 62 28,
  .projected 62 29,
  .projected 62 30,
  .projected 62 31,
  .projected 62 32,
  .projected 62 33,
  .projected 62 34,
  .projected 62 35,
  .projected 62 36,
  .projected 62 37,
  .projected 62 38,
  .projected 62 39,
  .projected 62 40,
  .projected 62 41,
  .projected 62 42,
  .projected 62 43,
  .projected 62 44,
  .projected 62 45]

def eightModel_7898_7982 : Sat.Fmla := eightRefs_7898_7982.map eightInterpret

theorem eightMap_7898_7982 : eightRefs_7898_7982.map eightInterpret = eightModel_7898_7982 := rfl

theorem eightEq_7898_7982 : eightModel_7898_7982 = ThirteenPhaseSAT.eight_refutation.node_7898_7982 := by
  rfl

def eightRefs_7982_8067 : List (ClauseReference 52) := [
  .projected 62 46,
  .projected 62 47,
  .projected 62 48,
  .projected 62 49,
  .projected 62 50,
  .projected 62 51,
  .projected 62 52,
  .projected 62 53,
  .projected 62 54,
  .projected 62 55,
  .projected 62 56,
  .projected 62 57,
  .projected 62 58,
  .projected 62 59,
  .projected 62 60,
  .projected 62 61,
  .projected 62 62,
  .projected 62 63,
  .projected 62 64,
  .projected 62 65,
  .projected 62 66,
  .projected 62 67,
  .projected 62 68,
  .projected 62 69,
  .projected 62 70,
  .projected 62 71,
  .projected 62 72,
  .projected 62 73,
  .projected 62 74,
  .projected 62 75,
  .projected 62 76,
  .projected 62 77,
  .projected 62 78,
  .projected 62 79,
  .projected 62 80,
  .projected 62 81,
  .projected 62 82,
  .projected 62 83,
  .projected 62 84,
  .projected 62 85,
  .projected 62 86,
  .projected 62 87,
  .projected 62 88,
  .projected 62 89,
  .projected 62 90,
  .projected 62 91,
  .projected 62 92,
  .projected 62 93,
  .projected 62 94,
  .projected 62 95,
  .projected 62 96,
  .projected 62 97,
  .projected 62 98,
  .projected 62 99,
  .projected 62 100,
  .projected 62 101,
  .projected 62 102,
  .projected 62 103,
  .projected 62 104,
  .projected 62 105,
  .projected 62 106,
  .projected 62 107,
  .projected 62 108,
  .projected 62 109,
  .projected 62 110,
  .projected 62 111,
  .projected 62 112,
  .projected 62 113,
  .projected 62 114,
  .projected 62 115,
  .projected 62 116,
  .projected 62 117,
  .projected 62 118,
  .projected 62 119,
  .projected 62 120,
  .projected 62 121,
  .projected 62 122,
  .projected 62 123,
  .projected 62 124,
  .projected 62 125,
  .projected 62 126,
  .projected 62 127,
  .projected 63 0,
  .projected 63 1,
  .projected 63 2]

def eightModel_7982_8067 : Sat.Fmla := eightRefs_7982_8067.map eightInterpret

theorem eightMap_7982_8067 : eightRefs_7982_8067.map eightInterpret = eightModel_7982_8067 := rfl

theorem eightEq_7982_8067 : eightModel_7982_8067 = ThirteenPhaseSAT.eight_refutation.node_7982_8067 := by
  rfl

def eightRefs_7898_8067 : List (ClauseReference 52) := eightRefs_7898_7982 ++ eightRefs_7982_8067

def eightModel_7898_8067 : Sat.Fmla := eightModel_7898_7982 ++ eightModel_7982_8067

theorem eightMap_7898_8067 : eightRefs_7898_8067.map eightInterpret = eightModel_7898_8067 := by
  change (eightRefs_7898_7982 ++ eightRefs_7982_8067).map eightInterpret = eightModel_7898_7982 ++ eightModel_7982_8067
  rw [List.map_append, eightMap_7898_7982, eightMap_7982_8067]

theorem eightEq_7898_8067 : eightModel_7898_8067 = ThirteenPhaseSAT.eight_refutation.node_7898_8067 := by
  change eightModel_7898_7982 ++ eightModel_7982_8067 =
    ThirteenPhaseSAT.eight_refutation.node_7898_7982 ++
      ThirteenPhaseSAT.eight_refutation.node_7982_8067
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7898_7982 eightEq_7982_8067

def eightRefs_7730_8067 : List (ClauseReference 52) := eightRefs_7730_7898 ++ eightRefs_7898_8067

def eightModel_7730_8067 : Sat.Fmla := eightModel_7730_7898 ++ eightModel_7898_8067

theorem eightMap_7730_8067 : eightRefs_7730_8067.map eightInterpret = eightModel_7730_8067 := by
  change (eightRefs_7730_7898 ++ eightRefs_7898_8067).map eightInterpret = eightModel_7730_7898 ++ eightModel_7898_8067
  rw [List.map_append, eightMap_7730_7898, eightMap_7898_8067]

theorem eightEq_7730_8067 : eightModel_7730_8067 = ThirteenPhaseSAT.eight_refutation.node_7730_8067 := by
  change eightModel_7730_7898 ++ eightModel_7898_8067 =
    ThirteenPhaseSAT.eight_refutation.node_7730_7898 ++
      ThirteenPhaseSAT.eight_refutation.node_7898_8067
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7730_7898 eightEq_7898_8067

def eightRefs_7394_8067 : List (ClauseReference 52) := eightRefs_7394_7730 ++ eightRefs_7730_8067

def eightModel_7394_8067 : Sat.Fmla := eightModel_7394_7730 ++ eightModel_7730_8067

theorem eightMap_7394_8067 : eightRefs_7394_8067.map eightInterpret = eightModel_7394_8067 := by
  change (eightRefs_7394_7730 ++ eightRefs_7730_8067).map eightInterpret = eightModel_7394_7730 ++ eightModel_7730_8067
  rw [List.map_append, eightMap_7394_7730, eightMap_7730_8067]

theorem eightEq_7394_8067 : eightModel_7394_8067 = ThirteenPhaseSAT.eight_refutation.node_7394_8067 := by
  change eightModel_7394_7730 ++ eightModel_7730_8067 =
    ThirteenPhaseSAT.eight_refutation.node_7394_7730 ++
      ThirteenPhaseSAT.eight_refutation.node_7730_8067
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_7394_7730 eightEq_7730_8067

def eightRefs_6722_8067 : List (ClauseReference 52) := eightRefs_6722_7394 ++ eightRefs_7394_8067

def eightModel_6722_8067 : Sat.Fmla := eightModel_6722_7394 ++ eightModel_7394_8067

theorem eightMap_6722_8067 : eightRefs_6722_8067.map eightInterpret = eightModel_6722_8067 := by
  change (eightRefs_6722_7394 ++ eightRefs_7394_8067).map eightInterpret = eightModel_6722_7394 ++ eightModel_7394_8067
  rw [List.map_append, eightMap_6722_7394, eightMap_7394_8067]

theorem eightEq_6722_8067 : eightModel_6722_8067 = ThirteenPhaseSAT.eight_refutation.node_6722_8067 := by
  change eightModel_6722_7394 ++ eightModel_7394_8067 =
    ThirteenPhaseSAT.eight_refutation.node_6722_7394 ++
      ThirteenPhaseSAT.eight_refutation.node_7394_8067
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_6722_7394 eightEq_7394_8067

def eightRefs_5378_8067 : List (ClauseReference 52) := eightRefs_5378_6722 ++ eightRefs_6722_8067

def eightModel_5378_8067 : Sat.Fmla := eightModel_5378_6722 ++ eightModel_6722_8067

theorem eightMap_5378_8067 : eightRefs_5378_8067.map eightInterpret = eightModel_5378_8067 := by
  change (eightRefs_5378_6722 ++ eightRefs_6722_8067).map eightInterpret = eightModel_5378_6722 ++ eightModel_6722_8067
  rw [List.map_append, eightMap_5378_6722, eightMap_6722_8067]

theorem eightEq_5378_8067 : eightModel_5378_8067 = ThirteenPhaseSAT.eight_refutation.node_5378_8067 := by
  change eightModel_5378_6722 ++ eightModel_6722_8067 =
    ThirteenPhaseSAT.eight_refutation.node_5378_6722 ++
      ThirteenPhaseSAT.eight_refutation.node_6722_8067
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5378_6722 eightEq_6722_8067

def eightRefs_8067_8151 : List (ClauseReference 52) := [
  .projected 63 3,
  .projected 63 4,
  .projected 63 5,
  .projected 63 6,
  .projected 63 7,
  .projected 63 8,
  .projected 63 9,
  .projected 63 10,
  .projected 63 11,
  .projected 63 12,
  .projected 63 13,
  .projected 63 14,
  .projected 63 15,
  .projected 63 16,
  .projected 63 17,
  .projected 63 18,
  .projected 63 19,
  .projected 63 20,
  .projected 63 21,
  .projected 63 22,
  .projected 63 23,
  .projected 63 24,
  .projected 63 25,
  .projected 63 26,
  .projected 63 27,
  .projected 63 28,
  .projected 63 29,
  .projected 63 30,
  .projected 63 31,
  .projected 63 32,
  .projected 63 33,
  .projected 63 34,
  .projected 63 35,
  .projected 63 36,
  .projected 63 37,
  .projected 63 38,
  .projected 63 39,
  .projected 63 40,
  .projected 63 41,
  .projected 63 42,
  .projected 63 43,
  .projected 63 44,
  .projected 63 45,
  .projected 63 46,
  .projected 63 47,
  .projected 63 48,
  .projected 63 49,
  .projected 63 50,
  .projected 63 51,
  .projected 63 52,
  .projected 63 53,
  .projected 63 54,
  .projected 63 55,
  .projected 63 56,
  .projected 63 57,
  .projected 63 58,
  .projected 63 59,
  .projected 63 60,
  .projected 63 61,
  .projected 63 62,
  .projected 63 63,
  .projected 63 64,
  .projected 63 65,
  .projected 63 66,
  .projected 63 67,
  .projected 63 68,
  .projected 63 69,
  .projected 63 70,
  .projected 63 71,
  .projected 63 72,
  .projected 63 73,
  .projected 63 74,
  .projected 63 75,
  .projected 63 76,
  .projected 63 77,
  .projected 63 78,
  .projected 63 79,
  .projected 63 80,
  .projected 63 81,
  .projected 63 82,
  .projected 63 83,
  .projected 63 84,
  .projected 63 85,
  .projected 63 86]

def eightModel_8067_8151 : Sat.Fmla := eightRefs_8067_8151.map eightInterpret

theorem eightMap_8067_8151 : eightRefs_8067_8151.map eightInterpret = eightModel_8067_8151 := rfl

theorem eightEq_8067_8151 : eightModel_8067_8151 = ThirteenPhaseSAT.eight_refutation.node_8067_8151 := by
  rfl

def eightRefs_8151_8235 : List (ClauseReference 52) := [
  .projected 63 87,
  .projected 63 88,
  .projected 63 89,
  .projected 63 90,
  .projected 63 91,
  .projected 63 92,
  .projected 63 93,
  .projected 63 94,
  .projected 63 95,
  .projected 63 96,
  .projected 63 97,
  .projected 63 98,
  .projected 63 99,
  .projected 63 100,
  .projected 63 101,
  .projected 63 102,
  .projected 63 103,
  .projected 63 104,
  .projected 63 105,
  .projected 63 106,
  .projected 63 107,
  .projected 63 108,
  .projected 63 109,
  .projected 63 110,
  .projected 63 111,
  .projected 63 112,
  .projected 63 113,
  .projected 63 114,
  .projected 63 115,
  .projected 63 116,
  .projected 63 117,
  .projected 63 118,
  .projected 63 119,
  .projected 63 120,
  .projected 63 121,
  .projected 63 122,
  .projected 63 123,
  .projected 63 124,
  .projected 63 125,
  .projected 63 126,
  .projected 63 127,
  .projected 64 0,
  .projected 64 1,
  .projected 64 2,
  .projected 64 3,
  .projected 64 4,
  .projected 64 5,
  .projected 64 6,
  .projected 64 7,
  .projected 64 8,
  .projected 64 9,
  .projected 64 10,
  .projected 64 11,
  .projected 64 12,
  .projected 64 13,
  .projected 64 14,
  .projected 64 15,
  .projected 64 16,
  .projected 64 17,
  .projected 64 18,
  .projected 64 19,
  .projected 64 20,
  .projected 64 21,
  .projected 64 22,
  .projected 64 23,
  .projected 64 24,
  .projected 64 25,
  .projected 64 26,
  .projected 64 27,
  .projected 64 28,
  .projected 64 29,
  .projected 64 30,
  .projected 64 31,
  .projected 64 32,
  .projected 64 33,
  .projected 64 34,
  .projected 64 35,
  .projected 64 36,
  .projected 64 37,
  .projected 64 38,
  .projected 64 39,
  .projected 64 40,
  .projected 64 41,
  .projected 64 42]

def eightModel_8151_8235 : Sat.Fmla := eightRefs_8151_8235.map eightInterpret

theorem eightMap_8151_8235 : eightRefs_8151_8235.map eightInterpret = eightModel_8151_8235 := rfl

theorem eightEq_8151_8235 : eightModel_8151_8235 = ThirteenPhaseSAT.eight_refutation.node_8151_8235 := by
  rfl

def eightRefs_8067_8235 : List (ClauseReference 52) := eightRefs_8067_8151 ++ eightRefs_8151_8235

def eightModel_8067_8235 : Sat.Fmla := eightModel_8067_8151 ++ eightModel_8151_8235

theorem eightMap_8067_8235 : eightRefs_8067_8235.map eightInterpret = eightModel_8067_8235 := by
  change (eightRefs_8067_8151 ++ eightRefs_8151_8235).map eightInterpret = eightModel_8067_8151 ++ eightModel_8151_8235
  rw [List.map_append, eightMap_8067_8151, eightMap_8151_8235]

theorem eightEq_8067_8235 : eightModel_8067_8235 = ThirteenPhaseSAT.eight_refutation.node_8067_8235 := by
  change eightModel_8067_8151 ++ eightModel_8151_8235 =
    ThirteenPhaseSAT.eight_refutation.node_8067_8151 ++
      ThirteenPhaseSAT.eight_refutation.node_8151_8235
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8067_8151 eightEq_8151_8235

def eightRefs_8235_8319 : List (ClauseReference 52) := [
  .projected 64 43,
  .projected 64 44,
  .projected 64 45,
  .projected 64 46,
  .projected 64 47,
  .projected 64 48,
  .projected 64 49,
  .projected 64 50,
  .projected 64 51,
  .projected 64 52,
  .projected 64 53,
  .projected 64 54,
  .projected 64 55,
  .projected 64 56,
  .projected 64 57,
  .projected 64 58,
  .projected 64 59,
  .projected 64 60,
  .projected 64 61,
  .projected 64 62,
  .projected 64 63,
  .projected 64 64,
  .projected 64 65,
  .projected 64 66,
  .projected 64 67,
  .projected 64 68,
  .projected 64 69,
  .projected 64 70,
  .projected 64 71,
  .projected 64 72,
  .projected 64 73,
  .projected 64 74,
  .projected 64 75,
  .projected 64 76,
  .projected 64 77,
  .projected 64 78,
  .projected 64 79,
  .projected 64 80,
  .projected 64 81,
  .projected 64 82,
  .projected 64 83,
  .projected 64 84,
  .projected 64 85,
  .projected 64 86,
  .projected 64 87,
  .projected 64 88,
  .projected 64 89,
  .projected 64 90,
  .projected 64 91,
  .projected 64 92,
  .projected 64 93,
  .projected 64 94,
  .projected 64 95,
  .projected 64 96,
  .projected 64 97,
  .projected 64 98,
  .projected 64 99,
  .projected 64 100,
  .projected 64 101,
  .projected 64 102,
  .projected 64 103,
  .projected 64 104,
  .projected 64 105,
  .projected 64 106,
  .projected 64 107,
  .projected 64 108,
  .projected 64 109,
  .projected 64 110,
  .projected 64 111,
  .projected 64 112,
  .projected 64 113,
  .projected 64 114,
  .projected 64 115,
  .projected 64 116,
  .projected 64 117,
  .projected 64 118,
  .projected 64 119,
  .projected 64 120,
  .projected 64 121,
  .projected 64 122,
  .projected 64 123,
  .projected 64 124,
  .projected 64 125,
  .projected 64 126]

def eightModel_8235_8319 : Sat.Fmla := eightRefs_8235_8319.map eightInterpret

theorem eightMap_8235_8319 : eightRefs_8235_8319.map eightInterpret = eightModel_8235_8319 := rfl

theorem eightEq_8235_8319 : eightModel_8235_8319 = ThirteenPhaseSAT.eight_refutation.node_8235_8319 := by
  rfl

def eightRefs_8319_8403 : List (ClauseReference 52) := [
  .projected 64 127,
  .projected 65 0,
  .projected 65 1,
  .projected 65 2,
  .projected 65 3,
  .projected 65 4,
  .projected 65 5,
  .projected 65 6,
  .projected 65 7,
  .projected 65 8,
  .projected 65 9,
  .projected 65 10,
  .projected 65 11,
  .projected 65 12,
  .projected 65 13,
  .projected 65 14,
  .projected 65 15,
  .projected 65 16,
  .projected 65 17,
  .projected 65 18,
  .projected 65 19,
  .projected 65 20,
  .projected 65 21,
  .projected 65 22,
  .projected 65 23,
  .projected 65 24,
  .projected 65 25,
  .projected 65 26,
  .projected 65 27,
  .projected 65 28,
  .projected 65 29,
  .projected 65 30,
  .projected 65 31,
  .projected 65 32,
  .projected 65 33,
  .projected 65 34,
  .projected 65 35,
  .projected 65 36,
  .projected 65 37,
  .projected 65 38,
  .projected 65 39,
  .projected 65 40,
  .projected 65 41,
  .projected 65 42,
  .projected 65 43,
  .projected 65 44,
  .projected 65 45,
  .projected 65 46,
  .projected 65 47,
  .projected 65 48,
  .projected 65 49,
  .projected 65 50,
  .projected 65 51,
  .projected 65 52,
  .projected 65 53,
  .projected 65 54,
  .projected 65 55,
  .projected 65 56,
  .projected 65 57,
  .projected 65 58,
  .projected 65 59,
  .projected 65 60,
  .projected 65 61,
  .projected 65 62,
  .projected 65 63,
  .projected 65 64,
  .projected 65 65,
  .projected 65 66,
  .projected 65 67,
  .projected 65 68,
  .projected 65 69,
  .projected 65 70,
  .projected 65 71,
  .projected 65 72,
  .projected 65 73,
  .projected 65 74,
  .projected 65 75,
  .projected 65 76,
  .projected 65 77,
  .projected 65 78,
  .projected 65 79,
  .projected 65 80,
  .projected 65 81,
  .projected 65 82]

def eightModel_8319_8403 : Sat.Fmla := eightRefs_8319_8403.map eightInterpret

theorem eightMap_8319_8403 : eightRefs_8319_8403.map eightInterpret = eightModel_8319_8403 := rfl

theorem eightEq_8319_8403 : eightModel_8319_8403 = ThirteenPhaseSAT.eight_refutation.node_8319_8403 := by
  rfl

def eightRefs_8235_8403 : List (ClauseReference 52) := eightRefs_8235_8319 ++ eightRefs_8319_8403

def eightModel_8235_8403 : Sat.Fmla := eightModel_8235_8319 ++ eightModel_8319_8403

theorem eightMap_8235_8403 : eightRefs_8235_8403.map eightInterpret = eightModel_8235_8403 := by
  change (eightRefs_8235_8319 ++ eightRefs_8319_8403).map eightInterpret = eightModel_8235_8319 ++ eightModel_8319_8403
  rw [List.map_append, eightMap_8235_8319, eightMap_8319_8403]

theorem eightEq_8235_8403 : eightModel_8235_8403 = ThirteenPhaseSAT.eight_refutation.node_8235_8403 := by
  change eightModel_8235_8319 ++ eightModel_8319_8403 =
    ThirteenPhaseSAT.eight_refutation.node_8235_8319 ++
      ThirteenPhaseSAT.eight_refutation.node_8319_8403
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8235_8319 eightEq_8319_8403

def eightRefs_8067_8403 : List (ClauseReference 52) := eightRefs_8067_8235 ++ eightRefs_8235_8403

def eightModel_8067_8403 : Sat.Fmla := eightModel_8067_8235 ++ eightModel_8235_8403

theorem eightMap_8067_8403 : eightRefs_8067_8403.map eightInterpret = eightModel_8067_8403 := by
  change (eightRefs_8067_8235 ++ eightRefs_8235_8403).map eightInterpret = eightModel_8067_8235 ++ eightModel_8235_8403
  rw [List.map_append, eightMap_8067_8235, eightMap_8235_8403]

theorem eightEq_8067_8403 : eightModel_8067_8403 = ThirteenPhaseSAT.eight_refutation.node_8067_8403 := by
  change eightModel_8067_8235 ++ eightModel_8235_8403 =
    ThirteenPhaseSAT.eight_refutation.node_8067_8235 ++
      ThirteenPhaseSAT.eight_refutation.node_8235_8403
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8067_8235 eightEq_8235_8403

def eightRefs_8403_8487 : List (ClauseReference 52) := [
  .projected 65 83,
  .projected 65 84,
  .projected 65 85,
  .projected 65 86,
  .projected 65 87,
  .projected 65 88,
  .projected 65 89,
  .projected 65 90,
  .projected 65 91,
  .projected 65 92,
  .projected 65 93,
  .projected 65 94,
  .projected 65 95,
  .projected 65 96,
  .projected 65 97,
  .projected 65 98,
  .projected 65 99,
  .projected 65 100,
  .projected 65 101,
  .projected 65 102,
  .projected 65 103,
  .projected 65 104,
  .projected 65 105,
  .projected 65 106,
  .projected 65 107,
  .projected 65 108,
  .projected 65 109,
  .projected 65 110,
  .projected 65 111,
  .projected 65 112,
  .projected 65 113,
  .projected 65 114,
  .projected 65 115,
  .projected 65 116,
  .projected 65 117,
  .projected 65 118,
  .projected 65 119,
  .projected 65 120,
  .projected 65 121,
  .projected 65 122,
  .projected 65 123,
  .projected 65 124,
  .projected 65 125,
  .projected 65 126,
  .projected 65 127,
  .projected 66 0,
  .projected 66 1,
  .projected 66 2,
  .projected 66 3,
  .projected 66 4,
  .projected 66 5,
  .projected 66 6,
  .projected 66 7,
  .projected 66 8,
  .projected 66 9,
  .projected 66 10,
  .projected 66 11,
  .projected 66 12,
  .projected 66 13,
  .projected 66 14,
  .projected 66 15,
  .projected 66 16,
  .projected 66 17,
  .projected 66 18,
  .projected 66 19,
  .projected 66 20,
  .projected 66 21,
  .projected 66 22,
  .projected 66 23,
  .projected 66 24,
  .projected 66 25,
  .projected 66 26,
  .projected 66 27,
  .projected 66 28,
  .projected 66 29,
  .projected 66 30,
  .projected 66 31,
  .projected 66 32,
  .projected 66 33,
  .projected 66 34,
  .projected 66 35,
  .projected 66 36,
  .projected 66 37,
  .projected 66 38]

def eightModel_8403_8487 : Sat.Fmla := eightRefs_8403_8487.map eightInterpret

theorem eightMap_8403_8487 : eightRefs_8403_8487.map eightInterpret = eightModel_8403_8487 := rfl

theorem eightEq_8403_8487 : eightModel_8403_8487 = ThirteenPhaseSAT.eight_refutation.node_8403_8487 := by
  rfl

def eightRefs_8487_8571 : List (ClauseReference 52) := [
  .projected 66 39,
  .projected 66 40,
  .projected 66 41,
  .projected 66 42,
  .projected 66 43,
  .projected 66 44,
  .projected 66 45,
  .projected 66 46,
  .projected 66 47,
  .projected 66 48,
  .projected 66 49,
  .projected 66 50,
  .projected 66 51,
  .projected 66 52,
  .projected 66 53,
  .projected 66 54,
  .projected 66 55,
  .projected 66 56,
  .projected 66 57,
  .projected 66 58,
  .projected 66 59,
  .projected 66 60,
  .projected 66 61,
  .projected 66 62,
  .projected 66 63,
  .projected 66 64,
  .projected 66 65,
  .projected 66 66,
  .projected 66 67,
  .projected 66 68,
  .projected 66 69,
  .projected 66 70,
  .projected 66 71,
  .projected 66 72,
  .projected 66 73,
  .projected 66 74,
  .projected 66 75,
  .projected 66 76,
  .projected 66 77,
  .projected 66 78,
  .projected 66 79,
  .projected 66 80,
  .projected 66 81,
  .projected 66 82,
  .projected 66 83,
  .projected 66 84,
  .projected 66 85,
  .projected 66 86,
  .projected 66 87,
  .projected 66 88,
  .projected 66 89,
  .projected 66 90,
  .projected 66 91,
  .projected 66 92,
  .projected 66 93,
  .projected 66 94,
  .projected 66 95,
  .projected 66 96,
  .projected 66 97,
  .projected 66 98,
  .projected 66 99,
  .projected 66 100,
  .projected 66 101,
  .projected 66 102,
  .projected 66 103,
  .projected 66 104,
  .projected 66 105,
  .projected 66 106,
  .projected 66 107,
  .projected 66 108,
  .projected 66 109,
  .projected 66 110,
  .projected 66 111,
  .projected 66 112,
  .projected 66 113,
  .projected 66 114,
  .projected 66 115,
  .projected 66 116,
  .projected 66 117,
  .projected 66 118,
  .projected 66 119,
  .projected 66 120,
  .projected 66 121,
  .projected 66 122]

def eightModel_8487_8571 : Sat.Fmla := eightRefs_8487_8571.map eightInterpret

theorem eightMap_8487_8571 : eightRefs_8487_8571.map eightInterpret = eightModel_8487_8571 := rfl

theorem eightEq_8487_8571 : eightModel_8487_8571 = ThirteenPhaseSAT.eight_refutation.node_8487_8571 := by
  rfl

def eightRefs_8403_8571 : List (ClauseReference 52) := eightRefs_8403_8487 ++ eightRefs_8487_8571

def eightModel_8403_8571 : Sat.Fmla := eightModel_8403_8487 ++ eightModel_8487_8571

theorem eightMap_8403_8571 : eightRefs_8403_8571.map eightInterpret = eightModel_8403_8571 := by
  change (eightRefs_8403_8487 ++ eightRefs_8487_8571).map eightInterpret = eightModel_8403_8487 ++ eightModel_8487_8571
  rw [List.map_append, eightMap_8403_8487, eightMap_8487_8571]

theorem eightEq_8403_8571 : eightModel_8403_8571 = ThirteenPhaseSAT.eight_refutation.node_8403_8571 := by
  change eightModel_8403_8487 ++ eightModel_8487_8571 =
    ThirteenPhaseSAT.eight_refutation.node_8403_8487 ++
      ThirteenPhaseSAT.eight_refutation.node_8487_8571
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8403_8487 eightEq_8487_8571

def eightRefs_8571_8655 : List (ClauseReference 52) := [
  .projected 66 123,
  .projected 66 124,
  .projected 66 125,
  .projected 66 126,
  .projected 66 127,
  .projected 67 0,
  .projected 67 1,
  .projected 67 2,
  .projected 67 3,
  .projected 67 4,
  .projected 67 5,
  .projected 67 6,
  .projected 67 7,
  .projected 67 8,
  .projected 67 9,
  .projected 67 10,
  .projected 67 11,
  .projected 67 12,
  .projected 67 13,
  .projected 67 14,
  .projected 67 15,
  .projected 67 16,
  .projected 67 17,
  .projected 67 18,
  .projected 67 19,
  .projected 67 20,
  .projected 67 21,
  .projected 67 22,
  .projected 67 23,
  .projected 67 24,
  .projected 67 25,
  .projected 67 26,
  .projected 67 27,
  .projected 67 28,
  .projected 67 29,
  .projected 67 30,
  .projected 67 31,
  .projected 67 32,
  .projected 67 33,
  .projected 67 34,
  .projected 67 35,
  .projected 67 36,
  .projected 67 37,
  .projected 67 38,
  .projected 67 39,
  .projected 67 40,
  .projected 67 41,
  .projected 67 42,
  .projected 67 43,
  .projected 67 44,
  .projected 67 45,
  .projected 67 46,
  .projected 67 47,
  .projected 67 48,
  .projected 67 49,
  .projected 67 50,
  .projected 67 51,
  .projected 67 52,
  .projected 67 53,
  .projected 67 54,
  .projected 67 55,
  .projected 67 56,
  .projected 67 57,
  .projected 67 58,
  .projected 67 59,
  .projected 67 60,
  .projected 67 61,
  .projected 67 62,
  .projected 67 63,
  .projected 67 64,
  .projected 67 65,
  .projected 67 66,
  .projected 67 67,
  .projected 67 68,
  .projected 67 69,
  .projected 67 70,
  .projected 67 71,
  .projected 67 72,
  .projected 67 73,
  .projected 67 74,
  .projected 67 75,
  .projected 67 76,
  .projected 67 77,
  .projected 67 78]

def eightModel_8571_8655 : Sat.Fmla := eightRefs_8571_8655.map eightInterpret

theorem eightMap_8571_8655 : eightRefs_8571_8655.map eightInterpret = eightModel_8571_8655 := rfl

theorem eightEq_8571_8655 : eightModel_8571_8655 = ThirteenPhaseSAT.eight_refutation.node_8571_8655 := by
  rfl

def eightRefs_8655_8739 : List (ClauseReference 52) := [
  .projected 67 79,
  .projected 67 80,
  .projected 67 81,
  .projected 67 82,
  .projected 67 83,
  .projected 67 84,
  .projected 67 85,
  .projected 67 86,
  .projected 67 87,
  .projected 67 88,
  .projected 67 89,
  .projected 67 90,
  .projected 67 91,
  .projected 67 92,
  .projected 67 93,
  .projected 67 94,
  .projected 67 95,
  .projected 67 96,
  .projected 67 97,
  .projected 67 98,
  .projected 67 99,
  .projected 67 100,
  .projected 67 101,
  .projected 67 102,
  .projected 67 103,
  .projected 67 104,
  .projected 67 105,
  .projected 67 106,
  .projected 67 107,
  .projected 67 108,
  .projected 67 109,
  .projected 67 110,
  .projected 67 111,
  .projected 67 112,
  .projected 67 113,
  .projected 67 114,
  .projected 67 115,
  .projected 67 116,
  .projected 67 117,
  .projected 67 118,
  .projected 67 119,
  .projected 67 120,
  .projected 67 121,
  .projected 67 122,
  .projected 67 123,
  .projected 67 124,
  .projected 67 125,
  .projected 67 126,
  .projected 67 127,
  .projected 68 0,
  .projected 68 1,
  .projected 68 2,
  .projected 68 3,
  .projected 68 4,
  .projected 68 5,
  .projected 68 6,
  .projected 68 7,
  .projected 68 8,
  .projected 68 9,
  .projected 68 10,
  .projected 68 11,
  .projected 68 12,
  .projected 68 13,
  .projected 68 14,
  .projected 68 15,
  .projected 68 16,
  .projected 68 17,
  .projected 68 18,
  .projected 68 19,
  .projected 68 20,
  .projected 68 21,
  .projected 68 22,
  .projected 68 23,
  .projected 68 24,
  .projected 68 25,
  .projected 68 26,
  .projected 68 27,
  .projected 68 28,
  .projected 68 29,
  .projected 68 30,
  .projected 68 31,
  .projected 68 32,
  .projected 68 33,
  .projected 68 34]

def eightModel_8655_8739 : Sat.Fmla := eightRefs_8655_8739.map eightInterpret

theorem eightMap_8655_8739 : eightRefs_8655_8739.map eightInterpret = eightModel_8655_8739 := rfl

theorem eightEq_8655_8739 : eightModel_8655_8739 = ThirteenPhaseSAT.eight_refutation.node_8655_8739 := by
  rfl

def eightRefs_8571_8739 : List (ClauseReference 52) := eightRefs_8571_8655 ++ eightRefs_8655_8739

def eightModel_8571_8739 : Sat.Fmla := eightModel_8571_8655 ++ eightModel_8655_8739

theorem eightMap_8571_8739 : eightRefs_8571_8739.map eightInterpret = eightModel_8571_8739 := by
  change (eightRefs_8571_8655 ++ eightRefs_8655_8739).map eightInterpret = eightModel_8571_8655 ++ eightModel_8655_8739
  rw [List.map_append, eightMap_8571_8655, eightMap_8655_8739]

theorem eightEq_8571_8739 : eightModel_8571_8739 = ThirteenPhaseSAT.eight_refutation.node_8571_8739 := by
  change eightModel_8571_8655 ++ eightModel_8655_8739 =
    ThirteenPhaseSAT.eight_refutation.node_8571_8655 ++
      ThirteenPhaseSAT.eight_refutation.node_8655_8739
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8571_8655 eightEq_8655_8739

def eightRefs_8403_8739 : List (ClauseReference 52) := eightRefs_8403_8571 ++ eightRefs_8571_8739

def eightModel_8403_8739 : Sat.Fmla := eightModel_8403_8571 ++ eightModel_8571_8739

theorem eightMap_8403_8739 : eightRefs_8403_8739.map eightInterpret = eightModel_8403_8739 := by
  change (eightRefs_8403_8571 ++ eightRefs_8571_8739).map eightInterpret = eightModel_8403_8571 ++ eightModel_8571_8739
  rw [List.map_append, eightMap_8403_8571, eightMap_8571_8739]

theorem eightEq_8403_8739 : eightModel_8403_8739 = ThirteenPhaseSAT.eight_refutation.node_8403_8739 := by
  change eightModel_8403_8571 ++ eightModel_8571_8739 =
    ThirteenPhaseSAT.eight_refutation.node_8403_8571 ++
      ThirteenPhaseSAT.eight_refutation.node_8571_8739
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8403_8571 eightEq_8571_8739

def eightRefs_8067_8739 : List (ClauseReference 52) := eightRefs_8067_8403 ++ eightRefs_8403_8739

def eightModel_8067_8739 : Sat.Fmla := eightModel_8067_8403 ++ eightModel_8403_8739

theorem eightMap_8067_8739 : eightRefs_8067_8739.map eightInterpret = eightModel_8067_8739 := by
  change (eightRefs_8067_8403 ++ eightRefs_8403_8739).map eightInterpret = eightModel_8067_8403 ++ eightModel_8403_8739
  rw [List.map_append, eightMap_8067_8403, eightMap_8403_8739]

theorem eightEq_8067_8739 : eightModel_8067_8739 = ThirteenPhaseSAT.eight_refutation.node_8067_8739 := by
  change eightModel_8067_8403 ++ eightModel_8403_8739 =
    ThirteenPhaseSAT.eight_refutation.node_8067_8403 ++
      ThirteenPhaseSAT.eight_refutation.node_8403_8739
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8067_8403 eightEq_8403_8739

def eightRefs_8739_8823 : List (ClauseReference 52) := [
  .projected 68 35,
  .projected 68 36,
  .projected 68 37,
  .projected 68 38,
  .projected 68 39,
  .projected 68 40,
  .projected 68 41,
  .projected 68 42,
  .projected 68 43,
  .projected 68 44,
  .projected 68 45,
  .projected 68 46,
  .projected 68 47,
  .projected 68 48,
  .projected 68 49,
  .projected 68 50,
  .projected 68 51,
  .projected 68 52,
  .projected 68 53,
  .projected 68 54,
  .projected 68 55,
  .projected 68 56,
  .projected 68 57,
  .projected 68 58,
  .projected 68 59,
  .projected 68 60,
  .projected 68 61,
  .projected 68 62,
  .projected 68 63,
  .projected 68 64,
  .projected 68 65,
  .projected 68 66,
  .projected 68 67,
  .projected 68 68,
  .projected 68 69,
  .projected 68 70,
  .projected 68 71,
  .projected 68 72,
  .projected 68 73,
  .projected 68 74,
  .projected 68 75,
  .projected 68 76,
  .projected 68 77,
  .projected 68 78,
  .projected 68 79,
  .projected 68 80,
  .projected 68 81,
  .projected 68 82,
  .projected 68 83,
  .projected 68 84,
  .projected 68 85,
  .projected 68 86,
  .projected 68 87,
  .projected 68 88,
  .projected 68 89,
  .projected 68 90,
  .projected 68 91,
  .projected 68 92,
  .projected 68 93,
  .projected 68 94,
  .projected 68 95,
  .projected 68 96,
  .projected 68 97,
  .projected 68 98,
  .projected 68 99,
  .projected 68 100,
  .projected 68 101,
  .projected 68 102,
  .projected 68 103,
  .projected 68 104,
  .projected 68 105,
  .projected 68 106,
  .projected 68 107,
  .projected 68 108,
  .projected 68 109,
  .projected 68 110,
  .projected 68 111,
  .projected 68 112,
  .projected 68 113,
  .projected 68 114,
  .projected 68 115,
  .projected 68 116,
  .projected 68 117,
  .projected 68 118]

def eightModel_8739_8823 : Sat.Fmla := eightRefs_8739_8823.map eightInterpret

theorem eightMap_8739_8823 : eightRefs_8739_8823.map eightInterpret = eightModel_8739_8823 := rfl

theorem eightEq_8739_8823 : eightModel_8739_8823 = ThirteenPhaseSAT.eight_refutation.node_8739_8823 := by
  rfl

def eightRefs_8823_8907 : List (ClauseReference 52) := [
  .projected 68 119,
  .projected 68 120,
  .projected 68 121,
  .projected 68 122,
  .projected 68 123,
  .projected 68 124,
  .projected 68 125,
  .projected 68 126,
  .projected 68 127,
  .projected 69 0,
  .projected 69 1,
  .projected 69 2,
  .projected 69 3,
  .projected 69 4,
  .projected 69 5,
  .projected 69 6,
  .projected 69 7,
  .projected 69 8,
  .projected 69 9,
  .projected 69 10,
  .projected 69 11,
  .projected 69 12,
  .projected 69 13,
  .projected 69 14,
  .projected 69 15,
  .projected 69 16,
  .projected 69 17,
  .projected 69 18,
  .projected 69 19,
  .projected 69 20,
  .projected 69 21,
  .projected 69 22,
  .projected 69 23,
  .projected 69 24,
  .projected 69 25,
  .projected 69 26,
  .projected 69 27,
  .projected 69 28,
  .projected 69 29,
  .projected 69 30,
  .projected 69 31,
  .projected 69 32,
  .projected 69 33,
  .projected 69 34,
  .projected 69 35,
  .projected 69 36,
  .projected 69 37,
  .projected 69 38,
  .projected 69 39,
  .projected 69 40,
  .projected 69 41,
  .projected 69 42,
  .projected 69 43,
  .projected 69 44,
  .projected 69 45,
  .projected 69 46,
  .projected 69 47,
  .projected 69 48,
  .projected 69 49,
  .projected 69 50,
  .projected 69 51,
  .projected 69 52,
  .projected 69 53,
  .projected 69 54,
  .projected 69 55,
  .projected 69 56,
  .projected 69 57,
  .projected 69 58,
  .projected 69 59,
  .projected 69 60,
  .projected 69 61,
  .projected 69 62,
  .projected 69 63,
  .projected 69 64,
  .projected 69 65,
  .projected 69 66,
  .projected 69 67,
  .projected 69 68,
  .projected 69 69,
  .projected 69 70,
  .projected 69 71,
  .projected 69 72,
  .projected 69 73,
  .projected 69 74]

def eightModel_8823_8907 : Sat.Fmla := eightRefs_8823_8907.map eightInterpret

theorem eightMap_8823_8907 : eightRefs_8823_8907.map eightInterpret = eightModel_8823_8907 := rfl

theorem eightEq_8823_8907 : eightModel_8823_8907 = ThirteenPhaseSAT.eight_refutation.node_8823_8907 := by
  rfl

def eightRefs_8739_8907 : List (ClauseReference 52) := eightRefs_8739_8823 ++ eightRefs_8823_8907

def eightModel_8739_8907 : Sat.Fmla := eightModel_8739_8823 ++ eightModel_8823_8907

theorem eightMap_8739_8907 : eightRefs_8739_8907.map eightInterpret = eightModel_8739_8907 := by
  change (eightRefs_8739_8823 ++ eightRefs_8823_8907).map eightInterpret = eightModel_8739_8823 ++ eightModel_8823_8907
  rw [List.map_append, eightMap_8739_8823, eightMap_8823_8907]

theorem eightEq_8739_8907 : eightModel_8739_8907 = ThirteenPhaseSAT.eight_refutation.node_8739_8907 := by
  change eightModel_8739_8823 ++ eightModel_8823_8907 =
    ThirteenPhaseSAT.eight_refutation.node_8739_8823 ++
      ThirteenPhaseSAT.eight_refutation.node_8823_8907
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8739_8823 eightEq_8823_8907

def eightRefs_8907_8991 : List (ClauseReference 52) := [
  .projected 69 75,
  .projected 69 76,
  .projected 69 77,
  .projected 69 78,
  .projected 69 79,
  .projected 69 80,
  .projected 69 81,
  .projected 69 82,
  .projected 69 83,
  .projected 69 84,
  .projected 69 85,
  .projected 69 86,
  .projected 69 87,
  .projected 69 88,
  .projected 69 89,
  .projected 69 90,
  .projected 69 91,
  .projected 69 92,
  .projected 69 93,
  .projected 69 94,
  .projected 69 95,
  .projected 69 96,
  .projected 69 97,
  .projected 69 98,
  .projected 69 99,
  .projected 69 100,
  .projected 69 101,
  .projected 69 102,
  .projected 69 103,
  .projected 69 104,
  .projected 69 105,
  .projected 69 106,
  .projected 69 107,
  .projected 69 108,
  .projected 69 109,
  .projected 69 110,
  .projected 69 111,
  .projected 69 112,
  .projected 69 113,
  .projected 69 114,
  .projected 69 115,
  .projected 69 116,
  .projected 69 117,
  .projected 69 118,
  .projected 69 119,
  .projected 69 120,
  .projected 69 121,
  .projected 69 122,
  .projected 69 123,
  .projected 69 124,
  .projected 69 125,
  .projected 69 126,
  .projected 69 127,
  .projected 70 0,
  .projected 70 1,
  .projected 70 2,
  .projected 70 3,
  .projected 70 4,
  .projected 70 5,
  .projected 70 6,
  .projected 70 7,
  .projected 70 8,
  .projected 70 9,
  .projected 70 10,
  .projected 70 11,
  .projected 70 12,
  .projected 70 13,
  .projected 70 14,
  .projected 70 15,
  .projected 70 16,
  .projected 70 17,
  .projected 70 18,
  .projected 70 19,
  .projected 70 20,
  .projected 70 21,
  .projected 70 22,
  .projected 70 23,
  .projected 70 24,
  .projected 70 25,
  .projected 70 26,
  .projected 70 27,
  .projected 70 28,
  .projected 70 29,
  .projected 70 30]

def eightModel_8907_8991 : Sat.Fmla := eightRefs_8907_8991.map eightInterpret

theorem eightMap_8907_8991 : eightRefs_8907_8991.map eightInterpret = eightModel_8907_8991 := rfl

theorem eightEq_8907_8991 : eightModel_8907_8991 = ThirteenPhaseSAT.eight_refutation.node_8907_8991 := by
  rfl

def eightRefs_8991_9075 : List (ClauseReference 52) := [
  .projected 70 31,
  .projected 70 32,
  .projected 70 33,
  .projected 70 34,
  .projected 70 35,
  .projected 70 36,
  .projected 70 37,
  .projected 70 38,
  .projected 70 39,
  .projected 70 40,
  .projected 70 41,
  .projected 70 42,
  .projected 70 43,
  .projected 70 44,
  .projected 70 45,
  .projected 70 46,
  .projected 70 47,
  .projected 70 48,
  .projected 70 49,
  .projected 70 50,
  .projected 70 51,
  .projected 70 52,
  .projected 70 53,
  .projected 70 54,
  .projected 70 55,
  .projected 70 56,
  .projected 70 57,
  .projected 70 58,
  .projected 70 59,
  .projected 70 60,
  .projected 70 61,
  .projected 70 62,
  .projected 70 63,
  .projected 70 64,
  .projected 70 65,
  .projected 70 66,
  .projected 70 67,
  .projected 70 68,
  .projected 70 69,
  .projected 70 70,
  .projected 70 71,
  .projected 70 72,
  .projected 70 73,
  .projected 70 74,
  .projected 70 75,
  .projected 70 76,
  .projected 70 77,
  .projected 70 78,
  .projected 70 79,
  .projected 70 80,
  .projected 70 81,
  .projected 70 82,
  .projected 70 83,
  .projected 70 84,
  .projected 70 85,
  .projected 70 86,
  .projected 70 87,
  .projected 70 88,
  .projected 70 89,
  .projected 70 90,
  .projected 70 91,
  .projected 70 92,
  .projected 70 93,
  .projected 70 94,
  .projected 70 95,
  .projected 70 96,
  .projected 70 97,
  .projected 70 98,
  .projected 70 99,
  .projected 70 100,
  .projected 70 101,
  .projected 70 102,
  .projected 70 103,
  .projected 70 104,
  .projected 70 105,
  .projected 70 106,
  .projected 70 107,
  .projected 70 108,
  .projected 70 109,
  .projected 70 110,
  .projected 70 111,
  .projected 70 112,
  .projected 70 113,
  .projected 70 114]

def eightModel_8991_9075 : Sat.Fmla := eightRefs_8991_9075.map eightInterpret

theorem eightMap_8991_9075 : eightRefs_8991_9075.map eightInterpret = eightModel_8991_9075 := rfl

theorem eightEq_8991_9075 : eightModel_8991_9075 = ThirteenPhaseSAT.eight_refutation.node_8991_9075 := by
  rfl

def eightRefs_8907_9075 : List (ClauseReference 52) := eightRefs_8907_8991 ++ eightRefs_8991_9075

def eightModel_8907_9075 : Sat.Fmla := eightModel_8907_8991 ++ eightModel_8991_9075

theorem eightMap_8907_9075 : eightRefs_8907_9075.map eightInterpret = eightModel_8907_9075 := by
  change (eightRefs_8907_8991 ++ eightRefs_8991_9075).map eightInterpret = eightModel_8907_8991 ++ eightModel_8991_9075
  rw [List.map_append, eightMap_8907_8991, eightMap_8991_9075]

theorem eightEq_8907_9075 : eightModel_8907_9075 = ThirteenPhaseSAT.eight_refutation.node_8907_9075 := by
  change eightModel_8907_8991 ++ eightModel_8991_9075 =
    ThirteenPhaseSAT.eight_refutation.node_8907_8991 ++
      ThirteenPhaseSAT.eight_refutation.node_8991_9075
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8907_8991 eightEq_8991_9075

def eightRefs_8739_9075 : List (ClauseReference 52) := eightRefs_8739_8907 ++ eightRefs_8907_9075

def eightModel_8739_9075 : Sat.Fmla := eightModel_8739_8907 ++ eightModel_8907_9075

theorem eightMap_8739_9075 : eightRefs_8739_9075.map eightInterpret = eightModel_8739_9075 := by
  change (eightRefs_8739_8907 ++ eightRefs_8907_9075).map eightInterpret = eightModel_8739_8907 ++ eightModel_8907_9075
  rw [List.map_append, eightMap_8739_8907, eightMap_8907_9075]

theorem eightEq_8739_9075 : eightModel_8739_9075 = ThirteenPhaseSAT.eight_refutation.node_8739_9075 := by
  change eightModel_8739_8907 ++ eightModel_8907_9075 =
    ThirteenPhaseSAT.eight_refutation.node_8739_8907 ++
      ThirteenPhaseSAT.eight_refutation.node_8907_9075
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8739_8907 eightEq_8907_9075

def eightRefs_9075_9159 : List (ClauseReference 52) := [
  .projected 70 115,
  .projected 70 116,
  .projected 70 117,
  .projected 70 118,
  .projected 70 119,
  .projected 70 120,
  .projected 70 121,
  .projected 70 122,
  .projected 70 123,
  .projected 70 124,
  .projected 70 125,
  .projected 70 126,
  .projected 70 127,
  .projected 71 0,
  .projected 71 1,
  .projected 71 2,
  .projected 71 3,
  .projected 71 4,
  .projected 71 5,
  .projected 71 6,
  .projected 71 7,
  .projected 71 8,
  .projected 71 9,
  .projected 71 10,
  .projected 71 11,
  .projected 71 12,
  .projected 71 13,
  .projected 71 14,
  .projected 71 15,
  .projected 71 16,
  .projected 71 17,
  .projected 71 18,
  .projected 71 19,
  .projected 71 20,
  .projected 71 21,
  .projected 71 22,
  .projected 71 23,
  .projected 71 24,
  .projected 71 25,
  .projected 71 26,
  .projected 71 27,
  .projected 71 28,
  .projected 71 29,
  .projected 71 30,
  .projected 71 31,
  .projected 71 32,
  .projected 71 33,
  .projected 71 34,
  .projected 71 35,
  .projected 71 36,
  .projected 71 37,
  .projected 71 38,
  .projected 71 39,
  .projected 71 40,
  .projected 71 41,
  .projected 71 42,
  .projected 71 43,
  .projected 71 44,
  .projected 71 45,
  .projected 71 46,
  .projected 71 47,
  .projected 71 48,
  .projected 71 49,
  .projected 71 50,
  .projected 71 51,
  .projected 71 52,
  .projected 71 53,
  .projected 71 54,
  .projected 71 55,
  .projected 71 56,
  .projected 71 57,
  .projected 71 58,
  .projected 71 59,
  .projected 71 60,
  .projected 71 61,
  .projected 71 62,
  .projected 71 63,
  .projected 71 64,
  .projected 71 65,
  .projected 71 66,
  .projected 71 67,
  .projected 71 68,
  .projected 71 69,
  .projected 71 70]

def eightModel_9075_9159 : Sat.Fmla := eightRefs_9075_9159.map eightInterpret

theorem eightMap_9075_9159 : eightRefs_9075_9159.map eightInterpret = eightModel_9075_9159 := rfl

theorem eightEq_9075_9159 : eightModel_9075_9159 = ThirteenPhaseSAT.eight_refutation.node_9075_9159 := by
  rfl

def eightRefs_9159_9243 : List (ClauseReference 52) := [
  .projected 71 71,
  .projected 71 72,
  .projected 71 73,
  .projected 71 74,
  .projected 71 75,
  .projected 71 76,
  .projected 71 77,
  .projected 71 78,
  .projected 71 79,
  .projected 71 80,
  .projected 71 81,
  .projected 71 82,
  .projected 71 83,
  .projected 71 84,
  .projected 71 85,
  .projected 71 86,
  .projected 71 87,
  .projected 71 88,
  .projected 71 89,
  .projected 71 90,
  .projected 71 91,
  .projected 71 92,
  .projected 71 93,
  .projected 71 94,
  .projected 71 95,
  .projected 71 96,
  .projected 71 97,
  .projected 71 98,
  .projected 71 99,
  .projected 71 100,
  .projected 71 101,
  .projected 71 102,
  .projected 71 103,
  .projected 71 104,
  .projected 71 105,
  .projected 71 106,
  .projected 71 107,
  .projected 71 108,
  .projected 71 109,
  .projected 71 110,
  .projected 71 111,
  .projected 71 112,
  .projected 71 113,
  .projected 71 114,
  .projected 71 115,
  .projected 71 116,
  .projected 71 117,
  .projected 71 118,
  .projected 71 119,
  .projected 71 120,
  .projected 71 121,
  .projected 71 122,
  .projected 71 123,
  .projected 71 124,
  .projected 71 125,
  .projected 71 126,
  .projected 71 127,
  .projected 72 0,
  .projected 72 1,
  .projected 72 2,
  .projected 72 3,
  .projected 72 4,
  .projected 72 5,
  .projected 72 6,
  .projected 72 7,
  .projected 72 8,
  .projected 72 9,
  .projected 72 10,
  .projected 72 11,
  .projected 72 12,
  .projected 72 13,
  .projected 72 14,
  .projected 72 15,
  .projected 72 16,
  .projected 72 17,
  .projected 72 18,
  .projected 72 19,
  .projected 72 20,
  .projected 72 21,
  .projected 72 22,
  .projected 72 23,
  .projected 72 24,
  .projected 72 25,
  .projected 72 26]

def eightModel_9159_9243 : Sat.Fmla := eightRefs_9159_9243.map eightInterpret

theorem eightMap_9159_9243 : eightRefs_9159_9243.map eightInterpret = eightModel_9159_9243 := rfl

theorem eightEq_9159_9243 : eightModel_9159_9243 = ThirteenPhaseSAT.eight_refutation.node_9159_9243 := by
  rfl

def eightRefs_9075_9243 : List (ClauseReference 52) := eightRefs_9075_9159 ++ eightRefs_9159_9243

def eightModel_9075_9243 : Sat.Fmla := eightModel_9075_9159 ++ eightModel_9159_9243

theorem eightMap_9075_9243 : eightRefs_9075_9243.map eightInterpret = eightModel_9075_9243 := by
  change (eightRefs_9075_9159 ++ eightRefs_9159_9243).map eightInterpret = eightModel_9075_9159 ++ eightModel_9159_9243
  rw [List.map_append, eightMap_9075_9159, eightMap_9159_9243]

theorem eightEq_9075_9243 : eightModel_9075_9243 = ThirteenPhaseSAT.eight_refutation.node_9075_9243 := by
  change eightModel_9075_9159 ++ eightModel_9159_9243 =
    ThirteenPhaseSAT.eight_refutation.node_9075_9159 ++
      ThirteenPhaseSAT.eight_refutation.node_9159_9243
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9075_9159 eightEq_9159_9243

def eightRefs_9243_9327 : List (ClauseReference 52) := [
  .projected 72 27,
  .projected 72 28,
  .projected 72 29,
  .projected 72 30,
  .projected 72 31,
  .projected 72 32,
  .projected 72 33,
  .projected 72 34,
  .projected 72 35,
  .projected 72 36,
  .projected 72 37,
  .projected 72 38,
  .projected 72 39,
  .projected 72 40,
  .projected 72 41,
  .projected 72 42,
  .projected 72 43,
  .projected 72 44,
  .projected 72 45,
  .projected 72 46,
  .projected 72 47,
  .projected 72 48,
  .projected 72 49,
  .projected 72 50,
  .projected 72 51,
  .projected 72 52,
  .projected 72 53,
  .projected 72 54,
  .projected 72 55,
  .projected 72 56,
  .projected 72 57,
  .projected 72 58,
  .projected 72 59,
  .projected 72 60,
  .projected 72 61,
  .projected 72 62,
  .projected 72 63,
  .projected 72 64,
  .projected 72 65,
  .projected 72 66,
  .projected 72 67,
  .projected 72 68,
  .projected 72 69,
  .projected 72 70,
  .projected 72 71,
  .projected 72 72,
  .projected 72 73,
  .projected 72 74,
  .projected 72 75,
  .projected 72 76,
  .projected 72 77,
  .projected 72 78,
  .projected 72 79,
  .projected 72 80,
  .projected 72 81,
  .projected 72 82,
  .projected 72 83,
  .projected 72 84,
  .projected 72 85,
  .projected 72 86,
  .projected 72 87,
  .projected 72 88,
  .projected 72 89,
  .projected 72 90,
  .projected 72 91,
  .projected 72 92,
  .projected 72 93,
  .projected 72 94,
  .projected 72 95,
  .projected 72 96,
  .projected 72 97,
  .projected 72 98,
  .projected 72 99,
  .projected 72 100,
  .projected 72 101,
  .projected 72 102,
  .projected 72 103,
  .projected 72 104,
  .projected 72 105,
  .projected 72 106,
  .projected 72 107,
  .projected 72 108,
  .projected 72 109,
  .projected 72 110]

def eightModel_9243_9327 : Sat.Fmla := eightRefs_9243_9327.map eightInterpret

theorem eightMap_9243_9327 : eightRefs_9243_9327.map eightInterpret = eightModel_9243_9327 := rfl

theorem eightEq_9243_9327 : eightModel_9243_9327 = ThirteenPhaseSAT.eight_refutation.node_9243_9327 := by
  rfl

def eightRefs_9327_9412 : List (ClauseReference 52) := [
  .projected 72 111,
  .projected 72 112,
  .projected 72 113,
  .projected 72 114,
  .projected 72 115,
  .projected 72 116,
  .projected 72 117,
  .projected 72 118,
  .projected 72 119,
  .projected 72 120,
  .projected 72 121,
  .projected 72 122,
  .projected 72 123,
  .projected 72 124,
  .projected 72 125,
  .projected 72 126,
  .projected 72 127,
  .projected 73 0,
  .projected 73 1,
  .projected 73 2,
  .projected 73 3,
  .projected 73 4,
  .projected 73 5,
  .projected 73 6,
  .projected 73 7,
  .projected 73 8,
  .projected 73 9,
  .projected 73 10,
  .projected 73 11,
  .projected 73 12,
  .projected 73 13,
  .projected 73 14,
  .projected 73 15,
  .projected 73 16,
  .projected 73 17,
  .projected 73 18,
  .projected 73 19,
  .projected 73 20,
  .projected 73 21,
  .projected 73 22,
  .projected 73 23,
  .projected 73 24,
  .projected 73 25,
  .projected 73 26,
  .projected 73 27,
  .projected 73 28,
  .projected 73 29,
  .projected 73 30,
  .projected 73 31,
  .projected 73 32,
  .projected 73 33,
  .projected 73 34,
  .projected 73 35,
  .projected 73 36,
  .projected 73 37,
  .projected 73 38,
  .projected 73 39,
  .projected 73 40,
  .projected 73 41,
  .projected 73 42,
  .projected 73 43,
  .projected 73 44,
  .projected 73 45,
  .projected 73 46,
  .projected 73 47,
  .projected 73 48,
  .projected 73 49,
  .projected 73 50,
  .projected 73 51,
  .projected 73 52,
  .projected 73 53,
  .projected 73 54,
  .projected 73 55,
  .projected 73 56,
  .projected 73 57,
  .projected 73 58,
  .projected 73 59,
  .projected 73 60,
  .projected 73 61,
  .projected 73 62,
  .projected 73 63,
  .projected 73 64,
  .projected 73 65,
  .projected 73 66,
  .projected 73 67]

def eightModel_9327_9412 : Sat.Fmla := eightRefs_9327_9412.map eightInterpret

theorem eightMap_9327_9412 : eightRefs_9327_9412.map eightInterpret = eightModel_9327_9412 := rfl

theorem eightEq_9327_9412 : eightModel_9327_9412 = ThirteenPhaseSAT.eight_refutation.node_9327_9412 := by
  rfl

def eightRefs_9243_9412 : List (ClauseReference 52) := eightRefs_9243_9327 ++ eightRefs_9327_9412

def eightModel_9243_9412 : Sat.Fmla := eightModel_9243_9327 ++ eightModel_9327_9412

theorem eightMap_9243_9412 : eightRefs_9243_9412.map eightInterpret = eightModel_9243_9412 := by
  change (eightRefs_9243_9327 ++ eightRefs_9327_9412).map eightInterpret = eightModel_9243_9327 ++ eightModel_9327_9412
  rw [List.map_append, eightMap_9243_9327, eightMap_9327_9412]

theorem eightEq_9243_9412 : eightModel_9243_9412 = ThirteenPhaseSAT.eight_refutation.node_9243_9412 := by
  change eightModel_9243_9327 ++ eightModel_9327_9412 =
    ThirteenPhaseSAT.eight_refutation.node_9243_9327 ++
      ThirteenPhaseSAT.eight_refutation.node_9327_9412
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9243_9327 eightEq_9327_9412

def eightRefs_9075_9412 : List (ClauseReference 52) := eightRefs_9075_9243 ++ eightRefs_9243_9412

def eightModel_9075_9412 : Sat.Fmla := eightModel_9075_9243 ++ eightModel_9243_9412

theorem eightMap_9075_9412 : eightRefs_9075_9412.map eightInterpret = eightModel_9075_9412 := by
  change (eightRefs_9075_9243 ++ eightRefs_9243_9412).map eightInterpret = eightModel_9075_9243 ++ eightModel_9243_9412
  rw [List.map_append, eightMap_9075_9243, eightMap_9243_9412]

theorem eightEq_9075_9412 : eightModel_9075_9412 = ThirteenPhaseSAT.eight_refutation.node_9075_9412 := by
  change eightModel_9075_9243 ++ eightModel_9243_9412 =
    ThirteenPhaseSAT.eight_refutation.node_9075_9243 ++
      ThirteenPhaseSAT.eight_refutation.node_9243_9412
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9075_9243 eightEq_9243_9412

def eightRefs_8739_9412 : List (ClauseReference 52) := eightRefs_8739_9075 ++ eightRefs_9075_9412

def eightModel_8739_9412 : Sat.Fmla := eightModel_8739_9075 ++ eightModel_9075_9412

theorem eightMap_8739_9412 : eightRefs_8739_9412.map eightInterpret = eightModel_8739_9412 := by
  change (eightRefs_8739_9075 ++ eightRefs_9075_9412).map eightInterpret = eightModel_8739_9075 ++ eightModel_9075_9412
  rw [List.map_append, eightMap_8739_9075, eightMap_9075_9412]

theorem eightEq_8739_9412 : eightModel_8739_9412 = ThirteenPhaseSAT.eight_refutation.node_8739_9412 := by
  change eightModel_8739_9075 ++ eightModel_9075_9412 =
    ThirteenPhaseSAT.eight_refutation.node_8739_9075 ++
      ThirteenPhaseSAT.eight_refutation.node_9075_9412
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8739_9075 eightEq_9075_9412

def eightRefs_8067_9412 : List (ClauseReference 52) := eightRefs_8067_8739 ++ eightRefs_8739_9412

def eightModel_8067_9412 : Sat.Fmla := eightModel_8067_8739 ++ eightModel_8739_9412

theorem eightMap_8067_9412 : eightRefs_8067_9412.map eightInterpret = eightModel_8067_9412 := by
  change (eightRefs_8067_8739 ++ eightRefs_8739_9412).map eightInterpret = eightModel_8067_8739 ++ eightModel_8739_9412
  rw [List.map_append, eightMap_8067_8739, eightMap_8739_9412]

theorem eightEq_8067_9412 : eightModel_8067_9412 = ThirteenPhaseSAT.eight_refutation.node_8067_9412 := by
  change eightModel_8067_8739 ++ eightModel_8739_9412 =
    ThirteenPhaseSAT.eight_refutation.node_8067_8739 ++
      ThirteenPhaseSAT.eight_refutation.node_8739_9412
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8067_8739 eightEq_8739_9412

def eightRefs_9412_9496 : List (ClauseReference 52) := [
  .projected 73 68,
  .projected 73 69,
  .projected 73 70,
  .projected 73 71,
  .projected 73 72,
  .projected 73 73,
  .projected 73 74,
  .projected 73 75,
  .projected 73 76,
  .projected 73 77,
  .projected 73 78,
  .projected 73 79,
  .projected 73 80,
  .projected 73 81,
  .projected 73 82,
  .projected 73 83,
  .projected 73 84,
  .projected 73 85,
  .projected 73 86,
  .projected 73 87,
  .projected 73 88,
  .projected 73 89,
  .projected 73 90,
  .projected 73 91,
  .projected 73 92,
  .projected 73 93,
  .projected 73 94,
  .projected 73 95,
  .projected 73 96,
  .projected 73 97,
  .projected 73 98,
  .projected 73 99,
  .projected 73 100,
  .projected 73 101,
  .projected 73 102,
  .projected 73 103,
  .projected 73 104,
  .projected 73 105,
  .projected 73 106,
  .projected 73 107,
  .projected 73 108,
  .projected 73 109,
  .projected 73 110,
  .projected 73 111,
  .projected 73 112,
  .projected 73 113,
  .projected 73 114,
  .projected 73 115,
  .projected 73 116,
  .projected 73 117,
  .projected 73 118,
  .projected 73 119,
  .projected 73 120,
  .projected 73 121,
  .projected 73 122,
  .projected 73 123,
  .projected 73 124,
  .projected 73 125,
  .projected 73 126,
  .projected 73 127,
  .projected 74 0,
  .projected 74 1,
  .projected 74 2,
  .projected 74 3,
  .projected 74 4,
  .projected 74 5,
  .projected 74 6,
  .projected 74 7,
  .projected 74 8,
  .projected 74 9,
  .projected 74 10,
  .projected 74 11,
  .projected 74 12,
  .projected 74 13,
  .projected 74 14,
  .projected 74 15,
  .projected 74 16,
  .projected 74 17,
  .projected 74 18,
  .projected 74 19,
  .projected 74 20,
  .projected 74 21,
  .projected 74 22,
  .projected 74 23]

def eightModel_9412_9496 : Sat.Fmla := eightRefs_9412_9496.map eightInterpret

theorem eightMap_9412_9496 : eightRefs_9412_9496.map eightInterpret = eightModel_9412_9496 := rfl

theorem eightEq_9412_9496 : eightModel_9412_9496 = ThirteenPhaseSAT.eight_refutation.node_9412_9496 := by
  rfl

def eightRefs_9496_9580 : List (ClauseReference 52) := [
  .projected 74 24,
  .projected 74 25,
  .projected 74 26,
  .projected 74 27,
  .projected 74 28,
  .projected 74 29,
  .projected 74 30,
  .projected 74 31,
  .projected 74 32,
  .projected 74 33,
  .projected 74 34,
  .projected 74 35,
  .projected 74 36,
  .projected 74 37,
  .projected 74 38,
  .projected 74 39,
  .projected 74 40,
  .projected 74 41,
  .projected 74 42,
  .projected 74 43,
  .projected 74 44,
  .projected 74 45,
  .projected 74 46,
  .projected 74 47,
  .projected 74 48,
  .projected 74 49,
  .projected 74 50,
  .projected 74 51,
  .projected 74 52,
  .projected 74 53,
  .projected 74 54,
  .projected 74 55,
  .projected 74 56,
  .projected 74 57,
  .projected 74 58,
  .projected 74 59,
  .projected 74 60,
  .projected 74 61,
  .projected 74 62,
  .projected 74 63,
  .projected 74 64,
  .projected 74 65,
  .projected 74 66,
  .projected 74 67,
  .projected 74 68,
  .projected 74 69,
  .projected 74 70,
  .projected 74 71,
  .projected 74 72,
  .projected 74 73,
  .projected 74 74,
  .projected 74 75,
  .projected 74 76,
  .projected 74 77,
  .projected 74 78,
  .projected 74 79,
  .projected 74 80,
  .projected 74 81,
  .projected 74 82,
  .projected 74 83,
  .projected 74 84,
  .projected 74 85,
  .projected 74 86,
  .projected 74 87,
  .projected 74 88,
  .projected 74 89,
  .projected 74 90,
  .projected 74 91,
  .projected 74 92,
  .projected 74 93,
  .projected 74 94,
  .projected 74 95,
  .projected 74 96,
  .projected 74 97,
  .projected 74 98,
  .projected 74 99,
  .projected 74 100,
  .projected 74 101,
  .projected 74 102,
  .projected 74 103,
  .projected 74 104,
  .projected 74 105,
  .projected 74 106,
  .projected 74 107]

def eightModel_9496_9580 : Sat.Fmla := eightRefs_9496_9580.map eightInterpret

theorem eightMap_9496_9580 : eightRefs_9496_9580.map eightInterpret = eightModel_9496_9580 := rfl

theorem eightEq_9496_9580 : eightModel_9496_9580 = ThirteenPhaseSAT.eight_refutation.node_9496_9580 := by
  rfl

def eightRefs_9412_9580 : List (ClauseReference 52) := eightRefs_9412_9496 ++ eightRefs_9496_9580

def eightModel_9412_9580 : Sat.Fmla := eightModel_9412_9496 ++ eightModel_9496_9580

theorem eightMap_9412_9580 : eightRefs_9412_9580.map eightInterpret = eightModel_9412_9580 := by
  change (eightRefs_9412_9496 ++ eightRefs_9496_9580).map eightInterpret = eightModel_9412_9496 ++ eightModel_9496_9580
  rw [List.map_append, eightMap_9412_9496, eightMap_9496_9580]

theorem eightEq_9412_9580 : eightModel_9412_9580 = ThirteenPhaseSAT.eight_refutation.node_9412_9580 := by
  change eightModel_9412_9496 ++ eightModel_9496_9580 =
    ThirteenPhaseSAT.eight_refutation.node_9412_9496 ++
      ThirteenPhaseSAT.eight_refutation.node_9496_9580
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9412_9496 eightEq_9496_9580

def eightRefs_9580_9664 : List (ClauseReference 52) := [
  .projected 74 108,
  .projected 74 109,
  .projected 74 110,
  .projected 74 111,
  .projected 74 112,
  .projected 74 113,
  .projected 74 114,
  .projected 74 115,
  .projected 74 116,
  .projected 74 117,
  .projected 74 118,
  .projected 74 119,
  .projected 74 120,
  .projected 74 121,
  .projected 74 122,
  .projected 74 123,
  .projected 74 124,
  .projected 74 125,
  .projected 74 126,
  .projected 74 127,
  .projected 75 0,
  .projected 75 1,
  .projected 75 2,
  .projected 75 3,
  .projected 75 4,
  .projected 75 5,
  .projected 75 6,
  .projected 75 7,
  .projected 75 8,
  .projected 75 9,
  .projected 75 10,
  .projected 75 11,
  .projected 75 12,
  .projected 75 13,
  .projected 75 14,
  .projected 75 15,
  .projected 75 16,
  .projected 75 17,
  .projected 75 18,
  .projected 75 19,
  .projected 75 20,
  .projected 75 21,
  .projected 75 22,
  .projected 75 23,
  .projected 75 24,
  .projected 75 25,
  .projected 75 26,
  .projected 75 27,
  .projected 75 28,
  .projected 75 29,
  .projected 75 30,
  .projected 75 31,
  .projected 75 32,
  .projected 75 33,
  .projected 75 34,
  .projected 75 35,
  .projected 75 36,
  .projected 75 37,
  .projected 75 38,
  .projected 75 39,
  .projected 75 40,
  .projected 75 41,
  .projected 75 42,
  .projected 75 43,
  .projected 75 44,
  .projected 75 45,
  .projected 75 46,
  .projected 75 47,
  .projected 75 48,
  .projected 75 49,
  .projected 75 50,
  .projected 75 51,
  .projected 75 52,
  .projected 75 53,
  .projected 75 54,
  .projected 75 55,
  .projected 75 56,
  .projected 75 57,
  .projected 75 58,
  .projected 75 59,
  .projected 75 60,
  .projected 75 61,
  .projected 75 62,
  .projected 75 63]

def eightModel_9580_9664 : Sat.Fmla := eightRefs_9580_9664.map eightInterpret

theorem eightMap_9580_9664 : eightRefs_9580_9664.map eightInterpret = eightModel_9580_9664 := rfl

theorem eightEq_9580_9664 : eightModel_9580_9664 = ThirteenPhaseSAT.eight_refutation.node_9580_9664 := by
  rfl

def eightRefs_9664_9748 : List (ClauseReference 52) := [
  .projected 75 64,
  .projected 75 65,
  .projected 75 66,
  .projected 75 67,
  .projected 75 68,
  .projected 75 69,
  .projected 75 70,
  .projected 75 71,
  .projected 75 72,
  .projected 75 73,
  .projected 75 74,
  .projected 75 75,
  .projected 75 76,
  .projected 75 77,
  .projected 75 78,
  .projected 75 79,
  .projected 75 80,
  .projected 75 81,
  .projected 75 82,
  .projected 75 83,
  .projected 75 84,
  .projected 75 85,
  .projected 75 86,
  .projected 75 87,
  .projected 75 88,
  .projected 75 89,
  .projected 75 90,
  .projected 75 91,
  .projected 75 92,
  .projected 75 93,
  .projected 75 94,
  .projected 75 95,
  .projected 75 96,
  .projected 75 97,
  .projected 75 98,
  .projected 75 99,
  .projected 75 100,
  .projected 75 101,
  .projected 75 102,
  .projected 75 103,
  .projected 75 104,
  .projected 75 105,
  .projected 75 106,
  .projected 75 107,
  .projected 75 108,
  .projected 75 109,
  .projected 75 110,
  .projected 75 111,
  .projected 75 112,
  .projected 75 113,
  .projected 75 114,
  .projected 75 115,
  .projected 75 116,
  .projected 75 117,
  .projected 75 118,
  .projected 75 119,
  .projected 75 120,
  .projected 75 121,
  .projected 75 122,
  .projected 75 123,
  .projected 75 124,
  .projected 75 125,
  .projected 75 126,
  .projected 75 127,
  .projected 76 0,
  .projected 76 1,
  .projected 76 2,
  .projected 76 3,
  .projected 76 4,
  .projected 76 5,
  .projected 76 6,
  .projected 76 7,
  .projected 76 8,
  .projected 76 9,
  .projected 76 10,
  .projected 76 11,
  .projected 76 12,
  .projected 76 13,
  .projected 76 14,
  .projected 76 15,
  .projected 76 16,
  .projected 76 17,
  .projected 76 18,
  .projected 76 19]

def eightModel_9664_9748 : Sat.Fmla := eightRefs_9664_9748.map eightInterpret

theorem eightMap_9664_9748 : eightRefs_9664_9748.map eightInterpret = eightModel_9664_9748 := rfl

theorem eightEq_9664_9748 : eightModel_9664_9748 = ThirteenPhaseSAT.eight_refutation.node_9664_9748 := by
  rfl

def eightRefs_9580_9748 : List (ClauseReference 52) := eightRefs_9580_9664 ++ eightRefs_9664_9748

def eightModel_9580_9748 : Sat.Fmla := eightModel_9580_9664 ++ eightModel_9664_9748

theorem eightMap_9580_9748 : eightRefs_9580_9748.map eightInterpret = eightModel_9580_9748 := by
  change (eightRefs_9580_9664 ++ eightRefs_9664_9748).map eightInterpret = eightModel_9580_9664 ++ eightModel_9664_9748
  rw [List.map_append, eightMap_9580_9664, eightMap_9664_9748]

theorem eightEq_9580_9748 : eightModel_9580_9748 = ThirteenPhaseSAT.eight_refutation.node_9580_9748 := by
  change eightModel_9580_9664 ++ eightModel_9664_9748 =
    ThirteenPhaseSAT.eight_refutation.node_9580_9664 ++
      ThirteenPhaseSAT.eight_refutation.node_9664_9748
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9580_9664 eightEq_9664_9748

def eightRefs_9412_9748 : List (ClauseReference 52) := eightRefs_9412_9580 ++ eightRefs_9580_9748

def eightModel_9412_9748 : Sat.Fmla := eightModel_9412_9580 ++ eightModel_9580_9748

theorem eightMap_9412_9748 : eightRefs_9412_9748.map eightInterpret = eightModel_9412_9748 := by
  change (eightRefs_9412_9580 ++ eightRefs_9580_9748).map eightInterpret = eightModel_9412_9580 ++ eightModel_9580_9748
  rw [List.map_append, eightMap_9412_9580, eightMap_9580_9748]

theorem eightEq_9412_9748 : eightModel_9412_9748 = ThirteenPhaseSAT.eight_refutation.node_9412_9748 := by
  change eightModel_9412_9580 ++ eightModel_9580_9748 =
    ThirteenPhaseSAT.eight_refutation.node_9412_9580 ++
      ThirteenPhaseSAT.eight_refutation.node_9580_9748
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9412_9580 eightEq_9580_9748

def eightRefs_9748_9832 : List (ClauseReference 52) := [
  .projected 76 20,
  .projected 76 21,
  .projected 76 22,
  .projected 76 23,
  .projected 76 24,
  .projected 76 25,
  .projected 76 26,
  .projected 76 27,
  .projected 76 28,
  .projected 76 29,
  .projected 76 30,
  .projected 76 31,
  .projected 76 32,
  .projected 76 33,
  .projected 76 34,
  .projected 76 35,
  .projected 76 36,
  .projected 76 37,
  .projected 76 38,
  .projected 76 39,
  .projected 76 40,
  .projected 76 41,
  .projected 76 42,
  .projected 76 43,
  .projected 76 44,
  .projected 76 45,
  .projected 76 46,
  .projected 76 47,
  .projected 76 48,
  .projected 76 49,
  .projected 76 50,
  .projected 76 51,
  .projected 76 52,
  .projected 76 53,
  .projected 76 54,
  .projected 76 55,
  .projected 76 56,
  .projected 76 57,
  .projected 76 58,
  .projected 76 59,
  .projected 76 60,
  .projected 76 61,
  .projected 76 62,
  .projected 76 63,
  .projected 76 64,
  .projected 76 65,
  .projected 76 66,
  .projected 76 67,
  .projected 76 68,
  .projected 76 69,
  .projected 76 70,
  .projected 76 71,
  .projected 76 72,
  .projected 76 73,
  .projected 76 74,
  .projected 76 75,
  .projected 76 76,
  .projected 76 77,
  .projected 76 78,
  .projected 76 79,
  .projected 76 80,
  .projected 76 81,
  .projected 76 82,
  .projected 76 83,
  .projected 76 84,
  .projected 76 85,
  .projected 76 86,
  .projected 76 87,
  .projected 76 88,
  .projected 76 89,
  .projected 76 90,
  .projected 76 91,
  .projected 76 92,
  .projected 76 93,
  .projected 76 94,
  .projected 76 95,
  .projected 76 96,
  .projected 76 97,
  .projected 76 98,
  .projected 76 99,
  .projected 76 100,
  .projected 76 101,
  .projected 76 102,
  .projected 76 103]

def eightModel_9748_9832 : Sat.Fmla := eightRefs_9748_9832.map eightInterpret

theorem eightMap_9748_9832 : eightRefs_9748_9832.map eightInterpret = eightModel_9748_9832 := rfl

theorem eightEq_9748_9832 : eightModel_9748_9832 = ThirteenPhaseSAT.eight_refutation.node_9748_9832 := by
  rfl

def eightRefs_9832_9916 : List (ClauseReference 52) := [
  .projected 76 104,
  .projected 76 105,
  .projected 76 106,
  .projected 76 107,
  .projected 76 108,
  .projected 76 109,
  .projected 76 110,
  .projected 76 111,
  .projected 76 112,
  .projected 76 113,
  .projected 76 114,
  .projected 76 115,
  .projected 76 116,
  .projected 76 117,
  .projected 76 118,
  .projected 76 119,
  .projected 76 120,
  .projected 76 121,
  .projected 76 122,
  .projected 76 123,
  .projected 76 124,
  .projected 76 125,
  .projected 76 126,
  .projected 76 127,
  .projected 77 0,
  .projected 77 1,
  .projected 77 2,
  .projected 77 3,
  .projected 77 4,
  .projected 77 5,
  .projected 77 6,
  .projected 77 7,
  .projected 77 8,
  .projected 77 9,
  .projected 77 10,
  .projected 77 11,
  .projected 77 12,
  .projected 77 13,
  .projected 77 14,
  .projected 77 15,
  .projected 77 16,
  .projected 77 17,
  .projected 77 18,
  .projected 77 19,
  .projected 77 20,
  .projected 77 21,
  .projected 77 22,
  .projected 77 23,
  .projected 77 24,
  .projected 77 25,
  .projected 77 26,
  .projected 77 27,
  .projected 77 28,
  .projected 77 29,
  .projected 77 30,
  .projected 77 31,
  .projected 77 32,
  .projected 77 33,
  .projected 77 34,
  .projected 77 35,
  .projected 77 36,
  .projected 77 37,
  .projected 77 38,
  .projected 77 39,
  .projected 77 40,
  .projected 77 41,
  .projected 77 42,
  .projected 77 43,
  .projected 77 44,
  .projected 77 45,
  .projected 77 46,
  .projected 77 47,
  .projected 77 48,
  .projected 77 49,
  .projected 77 50,
  .projected 77 51,
  .projected 77 52,
  .projected 77 53,
  .projected 77 54,
  .projected 77 55,
  .projected 77 56,
  .projected 77 57,
  .projected 77 58,
  .projected 77 59]

def eightModel_9832_9916 : Sat.Fmla := eightRefs_9832_9916.map eightInterpret

theorem eightMap_9832_9916 : eightRefs_9832_9916.map eightInterpret = eightModel_9832_9916 := rfl

theorem eightEq_9832_9916 : eightModel_9832_9916 = ThirteenPhaseSAT.eight_refutation.node_9832_9916 := by
  rfl

def eightRefs_9748_9916 : List (ClauseReference 52) := eightRefs_9748_9832 ++ eightRefs_9832_9916

def eightModel_9748_9916 : Sat.Fmla := eightModel_9748_9832 ++ eightModel_9832_9916

theorem eightMap_9748_9916 : eightRefs_9748_9916.map eightInterpret = eightModel_9748_9916 := by
  change (eightRefs_9748_9832 ++ eightRefs_9832_9916).map eightInterpret = eightModel_9748_9832 ++ eightModel_9832_9916
  rw [List.map_append, eightMap_9748_9832, eightMap_9832_9916]

theorem eightEq_9748_9916 : eightModel_9748_9916 = ThirteenPhaseSAT.eight_refutation.node_9748_9916 := by
  change eightModel_9748_9832 ++ eightModel_9832_9916 =
    ThirteenPhaseSAT.eight_refutation.node_9748_9832 ++
      ThirteenPhaseSAT.eight_refutation.node_9832_9916
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9748_9832 eightEq_9832_9916

def eightRefs_9916_10000 : List (ClauseReference 52) := [
  .projected 77 60,
  .projected 77 61,
  .projected 77 62,
  .projected 77 63,
  .projected 77 64,
  .projected 77 65,
  .projected 77 66,
  .projected 77 67,
  .projected 77 68,
  .projected 77 69,
  .projected 77 70,
  .projected 77 71,
  .projected 77 72,
  .projected 77 73,
  .projected 77 74,
  .projected 77 75,
  .projected 77 76,
  .projected 77 77,
  .projected 77 78,
  .projected 77 79,
  .projected 77 80,
  .projected 77 81,
  .projected 77 82,
  .projected 77 83,
  .projected 77 84,
  .projected 77 85,
  .projected 77 86,
  .projected 77 87,
  .projected 77 88,
  .projected 77 89,
  .projected 77 90,
  .projected 77 91,
  .projected 77 92,
  .projected 77 93,
  .projected 77 94,
  .projected 77 95,
  .projected 77 96,
  .projected 77 97,
  .projected 77 98,
  .projected 77 99,
  .projected 77 100,
  .projected 77 101,
  .projected 77 102,
  .projected 77 103,
  .projected 77 104,
  .projected 77 105,
  .projected 77 106,
  .projected 77 107,
  .projected 77 108,
  .projected 77 109,
  .projected 77 110,
  .projected 77 111,
  .projected 77 112,
  .projected 77 113,
  .projected 77 114,
  .projected 77 115,
  .projected 77 116,
  .projected 77 117,
  .projected 77 118,
  .projected 77 119,
  .projected 77 120,
  .projected 77 121,
  .projected 77 122,
  .projected 77 123,
  .projected 77 124,
  .projected 77 125,
  .projected 77 126,
  .projected 77 127,
  .projected 78 0,
  .projected 78 1,
  .projected 78 2,
  .projected 78 3,
  .projected 78 4,
  .projected 78 5,
  .projected 78 6,
  .projected 78 7,
  .projected 78 8,
  .projected 78 9,
  .projected 78 10,
  .projected 78 11,
  .projected 78 12,
  .projected 78 13,
  .projected 78 14,
  .projected 78 15]

def eightModel_9916_10000 : Sat.Fmla := eightRefs_9916_10000.map eightInterpret

theorem eightMap_9916_10000 : eightRefs_9916_10000.map eightInterpret = eightModel_9916_10000 := rfl

theorem eightEq_9916_10000 : eightModel_9916_10000 = ThirteenPhaseSAT.eight_refutation.node_9916_10000 := by
  rfl

def eightRefs_10000_10084 : List (ClauseReference 52) := [
  .projected 78 16,
  .projected 78 17,
  .projected 78 18,
  .projected 78 19,
  .projected 78 20,
  .projected 78 21,
  .projected 78 22,
  .projected 78 23,
  .projected 78 24,
  .projected 78 25,
  .projected 78 26,
  .projected 78 27,
  .projected 78 28,
  .projected 78 29,
  .projected 78 30,
  .projected 78 31,
  .projected 78 32,
  .projected 78 33,
  .projected 78 34,
  .projected 78 35,
  .projected 78 36,
  .projected 78 37,
  .projected 78 38,
  .projected 78 39,
  .projected 78 40,
  .projected 78 41,
  .projected 78 42,
  .projected 78 43,
  .projected 78 44,
  .projected 78 45,
  .projected 78 46,
  .projected 78 47,
  .projected 78 48,
  .projected 78 49,
  .projected 78 50,
  .projected 78 51,
  .projected 78 52,
  .projected 78 53,
  .projected 78 54,
  .projected 78 55,
  .projected 78 56,
  .projected 78 57,
  .projected 78 58,
  .projected 78 59,
  .projected 78 60,
  .projected 78 61,
  .projected 78 62,
  .projected 78 63,
  .projected 78 64,
  .projected 78 65,
  .projected 78 66,
  .projected 78 67,
  .projected 78 68,
  .projected 78 69,
  .projected 78 70,
  .projected 78 71,
  .projected 78 72,
  .projected 78 73,
  .projected 78 74,
  .projected 78 75,
  .projected 78 76,
  .projected 78 77,
  .projected 78 78,
  .projected 78 79,
  .projected 78 80,
  .projected 78 81,
  .projected 78 82,
  .projected 78 83,
  .projected 78 84,
  .projected 78 85,
  .projected 78 86,
  .projected 78 87,
  .projected 78 88,
  .projected 78 89,
  .projected 78 90,
  .projected 78 91,
  .projected 78 92,
  .projected 78 93,
  .projected 78 94,
  .projected 78 95,
  .projected 78 96,
  .projected 78 97,
  .projected 78 98,
  .projected 78 99]

def eightModel_10000_10084 : Sat.Fmla := eightRefs_10000_10084.map eightInterpret

theorem eightMap_10000_10084 : eightRefs_10000_10084.map eightInterpret = eightModel_10000_10084 := rfl

theorem eightEq_10000_10084 : eightModel_10000_10084 = ThirteenPhaseSAT.eight_refutation.node_10000_10084 := by
  rfl

def eightRefs_9916_10084 : List (ClauseReference 52) := eightRefs_9916_10000 ++ eightRefs_10000_10084

def eightModel_9916_10084 : Sat.Fmla := eightModel_9916_10000 ++ eightModel_10000_10084

theorem eightMap_9916_10084 : eightRefs_9916_10084.map eightInterpret = eightModel_9916_10084 := by
  change (eightRefs_9916_10000 ++ eightRefs_10000_10084).map eightInterpret = eightModel_9916_10000 ++ eightModel_10000_10084
  rw [List.map_append, eightMap_9916_10000, eightMap_10000_10084]

theorem eightEq_9916_10084 : eightModel_9916_10084 = ThirteenPhaseSAT.eight_refutation.node_9916_10084 := by
  change eightModel_9916_10000 ++ eightModel_10000_10084 =
    ThirteenPhaseSAT.eight_refutation.node_9916_10000 ++
      ThirteenPhaseSAT.eight_refutation.node_10000_10084
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9916_10000 eightEq_10000_10084

def eightRefs_9748_10084 : List (ClauseReference 52) := eightRefs_9748_9916 ++ eightRefs_9916_10084

def eightModel_9748_10084 : Sat.Fmla := eightModel_9748_9916 ++ eightModel_9916_10084

theorem eightMap_9748_10084 : eightRefs_9748_10084.map eightInterpret = eightModel_9748_10084 := by
  change (eightRefs_9748_9916 ++ eightRefs_9916_10084).map eightInterpret = eightModel_9748_9916 ++ eightModel_9916_10084
  rw [List.map_append, eightMap_9748_9916, eightMap_9916_10084]

theorem eightEq_9748_10084 : eightModel_9748_10084 = ThirteenPhaseSAT.eight_refutation.node_9748_10084 := by
  change eightModel_9748_9916 ++ eightModel_9916_10084 =
    ThirteenPhaseSAT.eight_refutation.node_9748_9916 ++
      ThirteenPhaseSAT.eight_refutation.node_9916_10084
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9748_9916 eightEq_9916_10084

def eightRefs_9412_10084 : List (ClauseReference 52) := eightRefs_9412_9748 ++ eightRefs_9748_10084

def eightModel_9412_10084 : Sat.Fmla := eightModel_9412_9748 ++ eightModel_9748_10084

theorem eightMap_9412_10084 : eightRefs_9412_10084.map eightInterpret = eightModel_9412_10084 := by
  change (eightRefs_9412_9748 ++ eightRefs_9748_10084).map eightInterpret = eightModel_9412_9748 ++ eightModel_9748_10084
  rw [List.map_append, eightMap_9412_9748, eightMap_9748_10084]

theorem eightEq_9412_10084 : eightModel_9412_10084 = ThirteenPhaseSAT.eight_refutation.node_9412_10084 := by
  change eightModel_9412_9748 ++ eightModel_9748_10084 =
    ThirteenPhaseSAT.eight_refutation.node_9412_9748 ++
      ThirteenPhaseSAT.eight_refutation.node_9748_10084
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9412_9748 eightEq_9748_10084

def eightRefs_10084_10168 : List (ClauseReference 52) := [
  .projected 78 100,
  .projected 78 101,
  .projected 78 102,
  .projected 78 103,
  .projected 78 104,
  .projected 78 105,
  .projected 78 106,
  .projected 78 107,
  .projected 78 108,
  .projected 78 109,
  .projected 78 110,
  .projected 78 111,
  .projected 78 112,
  .projected 78 113,
  .projected 78 114,
  .projected 78 115,
  .projected 78 116,
  .projected 78 117,
  .projected 78 118,
  .projected 78 119,
  .projected 78 120,
  .projected 78 121,
  .projected 78 122,
  .projected 78 123,
  .projected 78 124,
  .projected 78 125,
  .projected 78 126,
  .projected 78 127,
  .projected 79 0,
  .projected 79 1,
  .projected 79 2,
  .projected 79 3,
  .projected 79 4,
  .projected 79 5,
  .projected 79 6,
  .projected 79 7,
  .projected 79 8,
  .projected 79 9,
  .projected 79 10,
  .projected 79 11,
  .projected 79 12,
  .projected 79 13,
  .projected 79 14,
  .projected 79 15,
  .projected 79 16,
  .projected 79 17,
  .projected 79 18,
  .projected 79 19,
  .projected 79 20,
  .projected 79 21,
  .projected 79 22,
  .projected 79 23,
  .projected 79 24,
  .projected 79 25,
  .projected 79 26,
  .projected 79 27,
  .projected 79 28,
  .projected 79 29,
  .projected 79 30,
  .projected 79 31,
  .projected 79 32,
  .projected 79 33,
  .projected 79 34,
  .projected 79 35,
  .projected 79 36,
  .projected 79 37,
  .projected 79 38,
  .projected 79 39,
  .projected 79 40,
  .projected 79 41,
  .projected 79 42,
  .projected 79 43,
  .projected 79 44,
  .projected 79 45,
  .projected 79 46,
  .projected 79 47,
  .projected 79 48,
  .projected 79 49,
  .projected 79 50,
  .projected 79 51,
  .projected 79 52,
  .projected 79 53,
  .projected 79 54,
  .projected 79 55]

def eightModel_10084_10168 : Sat.Fmla := eightRefs_10084_10168.map eightInterpret

theorem eightMap_10084_10168 : eightRefs_10084_10168.map eightInterpret = eightModel_10084_10168 := rfl

theorem eightEq_10084_10168 : eightModel_10084_10168 = ThirteenPhaseSAT.eight_refutation.node_10084_10168 := by
  rfl

def eightRefs_10168_10252 : List (ClauseReference 52) := [
  .projected 79 56,
  .projected 79 57,
  .projected 79 58,
  .projected 79 59,
  .projected 79 60,
  .projected 79 61,
  .projected 79 62,
  .projected 79 63,
  .projected 79 64,
  .projected 79 65,
  .projected 79 66,
  .projected 79 67,
  .projected 79 68,
  .projected 79 69,
  .projected 79 70,
  .projected 79 71,
  .projected 79 72,
  .projected 79 73,
  .projected 79 74,
  .projected 79 75,
  .projected 79 76,
  .projected 79 77,
  .projected 79 78,
  .projected 79 79,
  .projected 79 80,
  .projected 79 81,
  .projected 79 82,
  .projected 79 83,
  .projected 79 84,
  .projected 79 85,
  .projected 79 86,
  .projected 79 87,
  .projected 79 88,
  .projected 79 89,
  .projected 79 90,
  .projected 79 91,
  .projected 79 92,
  .projected 79 93,
  .projected 79 94,
  .projected 79 95,
  .projected 79 96,
  .projected 79 97,
  .projected 79 98,
  .projected 79 99,
  .projected 79 100,
  .projected 79 101,
  .projected 79 102,
  .projected 79 103,
  .projected 79 104,
  .projected 79 105,
  .projected 79 106,
  .projected 79 107,
  .projected 79 108,
  .projected 79 109,
  .projected 79 110,
  .projected 79 111,
  .projected 79 112,
  .projected 79 113,
  .projected 79 114,
  .projected 79 115,
  .projected 79 116,
  .projected 79 117,
  .projected 79 118,
  .projected 79 119,
  .projected 79 120,
  .projected 79 121,
  .projected 79 122,
  .projected 79 123,
  .projected 79 124,
  .projected 79 125,
  .projected 79 126,
  .projected 79 127,
  .projected 80 0,
  .projected 80 1,
  .projected 80 2,
  .projected 80 3,
  .projected 80 4,
  .projected 80 5,
  .projected 80 6,
  .projected 80 7,
  .projected 80 8,
  .projected 80 9,
  .projected 80 10,
  .projected 80 11]

def eightModel_10168_10252 : Sat.Fmla := eightRefs_10168_10252.map eightInterpret

theorem eightMap_10168_10252 : eightRefs_10168_10252.map eightInterpret = eightModel_10168_10252 := rfl

theorem eightEq_10168_10252 : eightModel_10168_10252 = ThirteenPhaseSAT.eight_refutation.node_10168_10252 := by
  rfl

def eightRefs_10084_10252 : List (ClauseReference 52) := eightRefs_10084_10168 ++ eightRefs_10168_10252

def eightModel_10084_10252 : Sat.Fmla := eightModel_10084_10168 ++ eightModel_10168_10252

theorem eightMap_10084_10252 : eightRefs_10084_10252.map eightInterpret = eightModel_10084_10252 := by
  change (eightRefs_10084_10168 ++ eightRefs_10168_10252).map eightInterpret = eightModel_10084_10168 ++ eightModel_10168_10252
  rw [List.map_append, eightMap_10084_10168, eightMap_10168_10252]

theorem eightEq_10084_10252 : eightModel_10084_10252 = ThirteenPhaseSAT.eight_refutation.node_10084_10252 := by
  change eightModel_10084_10168 ++ eightModel_10168_10252 =
    ThirteenPhaseSAT.eight_refutation.node_10084_10168 ++
      ThirteenPhaseSAT.eight_refutation.node_10168_10252
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10084_10168 eightEq_10168_10252

def eightRefs_10252_10336 : List (ClauseReference 52) := [
  .projected 80 12,
  .projected 80 13,
  .projected 80 14,
  .projected 80 15,
  .projected 80 16,
  .projected 80 17,
  .projected 80 18,
  .projected 80 19,
  .projected 80 20,
  .projected 80 21,
  .projected 80 22,
  .projected 80 23,
  .projected 80 24,
  .projected 80 25,
  .projected 80 26,
  .projected 80 27,
  .projected 80 28,
  .projected 80 29,
  .projected 80 30,
  .projected 80 31,
  .projected 80 32,
  .projected 80 33,
  .projected 80 34,
  .projected 80 35,
  .projected 80 36,
  .projected 80 37,
  .projected 80 38,
  .projected 80 39,
  .projected 80 40,
  .projected 80 41,
  .projected 80 42,
  .projected 80 43,
  .projected 80 44,
  .projected 80 45,
  .projected 80 46,
  .projected 80 47,
  .projected 80 48,
  .projected 80 49,
  .projected 80 50,
  .projected 80 51,
  .projected 80 52,
  .projected 80 53,
  .projected 80 54,
  .projected 80 55,
  .projected 80 56,
  .projected 80 57,
  .projected 80 58,
  .projected 80 59,
  .projected 80 60,
  .projected 80 61,
  .projected 80 62,
  .projected 80 63,
  .projected 80 64,
  .projected 80 65,
  .projected 80 66,
  .projected 80 67,
  .projected 80 68,
  .projected 80 69,
  .projected 80 70,
  .projected 80 71,
  .projected 80 72,
  .projected 80 73,
  .projected 80 74,
  .projected 80 75,
  .projected 80 76,
  .projected 80 77,
  .projected 80 78,
  .projected 80 79,
  .projected 80 80,
  .projected 80 81,
  .projected 80 82,
  .projected 80 83,
  .projected 80 84,
  .projected 80 85,
  .projected 80 86,
  .projected 80 87,
  .projected 80 88,
  .projected 80 89,
  .projected 80 90,
  .projected 80 91,
  .projected 80 92,
  .projected 80 93,
  .projected 80 94,
  .projected 80 95]

def eightModel_10252_10336 : Sat.Fmla := eightRefs_10252_10336.map eightInterpret

theorem eightMap_10252_10336 : eightRefs_10252_10336.map eightInterpret = eightModel_10252_10336 := rfl

theorem eightEq_10252_10336 : eightModel_10252_10336 = ThirteenPhaseSAT.eight_refutation.node_10252_10336 := by
  rfl

def eightRefs_10336_10420 : List (ClauseReference 52) := [
  .projected 80 96,
  .projected 80 97,
  .projected 80 98,
  .projected 80 99,
  .projected 80 100,
  .projected 80 101,
  .projected 80 102,
  .projected 80 103,
  .projected 80 104,
  .projected 80 105,
  .projected 80 106,
  .projected 80 107,
  .projected 80 108,
  .projected 80 109,
  .projected 80 110,
  .projected 80 111,
  .projected 80 112,
  .projected 80 113,
  .projected 80 114,
  .projected 80 115,
  .projected 80 116,
  .projected 80 117,
  .projected 80 118,
  .projected 80 119,
  .projected 80 120,
  .projected 80 121,
  .projected 80 122,
  .projected 80 123,
  .projected 80 124,
  .projected 80 125,
  .projected 80 126,
  .projected 80 127,
  .projected 81 0,
  .projected 81 1,
  .projected 81 2,
  .projected 81 3,
  .projected 81 4,
  .projected 81 5,
  .projected 81 6,
  .projected 81 7,
  .projected 81 8,
  .projected 81 9,
  .projected 81 10,
  .projected 81 11,
  .projected 81 12,
  .projected 81 13,
  .projected 81 14,
  .projected 81 15,
  .projected 81 16,
  .projected 81 17,
  .projected 81 18,
  .projected 81 19,
  .projected 81 20,
  .projected 81 21,
  .projected 81 22,
  .projected 81 23,
  .projected 81 24,
  .projected 81 25,
  .projected 81 26,
  .projected 81 27,
  .projected 81 28,
  .projected 81 29,
  .projected 81 30,
  .projected 81 31,
  .projected 81 32,
  .projected 81 33,
  .projected 81 34,
  .projected 81 35,
  .projected 81 36,
  .projected 81 37,
  .projected 81 38,
  .projected 81 39,
  .projected 81 40,
  .projected 81 41,
  .projected 81 42,
  .projected 81 43,
  .projected 81 44,
  .projected 81 45,
  .projected 81 46,
  .projected 81 47,
  .projected 81 48,
  .projected 81 49,
  .projected 81 50,
  .projected 81 51]

def eightModel_10336_10420 : Sat.Fmla := eightRefs_10336_10420.map eightInterpret

theorem eightMap_10336_10420 : eightRefs_10336_10420.map eightInterpret = eightModel_10336_10420 := rfl

theorem eightEq_10336_10420 : eightModel_10336_10420 = ThirteenPhaseSAT.eight_refutation.node_10336_10420 := by
  rfl

def eightRefs_10252_10420 : List (ClauseReference 52) := eightRefs_10252_10336 ++ eightRefs_10336_10420

def eightModel_10252_10420 : Sat.Fmla := eightModel_10252_10336 ++ eightModel_10336_10420

theorem eightMap_10252_10420 : eightRefs_10252_10420.map eightInterpret = eightModel_10252_10420 := by
  change (eightRefs_10252_10336 ++ eightRefs_10336_10420).map eightInterpret = eightModel_10252_10336 ++ eightModel_10336_10420
  rw [List.map_append, eightMap_10252_10336, eightMap_10336_10420]

theorem eightEq_10252_10420 : eightModel_10252_10420 = ThirteenPhaseSAT.eight_refutation.node_10252_10420 := by
  change eightModel_10252_10336 ++ eightModel_10336_10420 =
    ThirteenPhaseSAT.eight_refutation.node_10252_10336 ++
      ThirteenPhaseSAT.eight_refutation.node_10336_10420
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10252_10336 eightEq_10336_10420

def eightRefs_10084_10420 : List (ClauseReference 52) := eightRefs_10084_10252 ++ eightRefs_10252_10420

def eightModel_10084_10420 : Sat.Fmla := eightModel_10084_10252 ++ eightModel_10252_10420

theorem eightMap_10084_10420 : eightRefs_10084_10420.map eightInterpret = eightModel_10084_10420 := by
  change (eightRefs_10084_10252 ++ eightRefs_10252_10420).map eightInterpret = eightModel_10084_10252 ++ eightModel_10252_10420
  rw [List.map_append, eightMap_10084_10252, eightMap_10252_10420]

theorem eightEq_10084_10420 : eightModel_10084_10420 = ThirteenPhaseSAT.eight_refutation.node_10084_10420 := by
  change eightModel_10084_10252 ++ eightModel_10252_10420 =
    ThirteenPhaseSAT.eight_refutation.node_10084_10252 ++
      ThirteenPhaseSAT.eight_refutation.node_10252_10420
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10084_10252 eightEq_10252_10420

def eightRefs_10420_10504 : List (ClauseReference 52) := [
  .projected 81 52,
  .projected 81 53,
  .projected 81 54,
  .projected 81 55,
  .projected 81 56,
  .projected 81 57,
  .projected 81 58,
  .projected 81 59,
  .projected 81 60,
  .projected 81 61,
  .projected 81 62,
  .projected 81 63,
  .projected 81 64,
  .projected 81 65,
  .projected 81 66,
  .projected 81 67,
  .projected 81 68,
  .projected 81 69,
  .projected 81 70,
  .projected 81 71,
  .projected 81 72,
  .projected 81 73,
  .projected 81 74,
  .projected 81 75,
  .projected 81 76,
  .projected 81 77,
  .projected 81 78,
  .projected 81 79,
  .projected 81 80,
  .projected 81 81,
  .projected 81 82,
  .projected 81 83,
  .projected 81 84,
  .projected 81 85,
  .projected 81 86,
  .projected 81 87,
  .projected 81 88,
  .projected 81 89,
  .projected 81 90,
  .projected 81 91,
  .projected 81 92,
  .projected 81 93,
  .projected 81 94,
  .projected 81 95,
  .projected 81 96,
  .projected 81 97,
  .projected 81 98,
  .projected 81 99,
  .projected 81 100,
  .projected 81 101,
  .projected 81 102,
  .projected 81 103,
  .projected 81 104,
  .projected 81 105,
  .projected 81 106,
  .projected 81 107,
  .projected 81 108,
  .projected 81 109,
  .projected 81 110,
  .projected 81 111,
  .projected 81 112,
  .projected 81 113,
  .projected 81 114,
  .projected 81 115,
  .projected 81 116,
  .projected 81 117,
  .projected 81 118,
  .projected 81 119,
  .projected 81 120,
  .projected 81 121,
  .projected 81 122,
  .projected 81 123,
  .projected 81 124,
  .projected 81 125,
  .projected 81 126,
  .projected 81 127,
  .projected 82 0,
  .projected 82 1,
  .projected 82 2,
  .projected 82 3,
  .projected 82 4,
  .projected 82 5,
  .projected 82 6,
  .projected 82 7]

def eightModel_10420_10504 : Sat.Fmla := eightRefs_10420_10504.map eightInterpret

theorem eightMap_10420_10504 : eightRefs_10420_10504.map eightInterpret = eightModel_10420_10504 := rfl

theorem eightEq_10420_10504 : eightModel_10420_10504 = ThirteenPhaseSAT.eight_refutation.node_10420_10504 := by
  rfl

def eightRefs_10504_10588 : List (ClauseReference 52) := [
  .projected 82 8,
  .projected 82 9,
  .projected 82 10,
  .projected 82 11,
  .projected 82 12,
  .projected 82 13,
  .projected 82 14,
  .projected 82 15,
  .projected 82 16,
  .projected 82 17,
  .projected 82 18,
  .projected 82 19,
  .projected 82 20,
  .projected 82 21,
  .projected 82 22,
  .projected 82 23,
  .projected 82 24,
  .projected 82 25,
  .projected 82 26,
  .projected 82 27,
  .projected 82 28,
  .projected 82 29,
  .projected 82 30,
  .projected 82 31,
  .projected 82 32,
  .projected 82 33,
  .projected 82 34,
  .projected 82 35,
  .projected 82 36,
  .projected 82 37,
  .projected 82 38,
  .projected 82 39,
  .projected 82 40,
  .projected 82 41,
  .projected 82 42,
  .projected 82 43,
  .projected 82 44,
  .projected 82 45,
  .projected 82 46,
  .projected 82 47,
  .projected 82 48,
  .projected 82 49,
  .projected 82 50,
  .projected 82 51,
  .projected 82 52,
  .projected 82 53,
  .projected 82 54,
  .projected 82 55,
  .projected 82 56,
  .projected 82 57,
  .projected 82 58,
  .projected 82 59,
  .projected 82 60,
  .projected 82 61,
  .projected 82 62,
  .projected 82 63,
  .projected 82 64,
  .projected 82 65,
  .projected 82 66,
  .projected 82 67,
  .projected 82 68,
  .projected 82 69,
  .projected 82 70,
  .projected 82 71,
  .projected 82 72,
  .projected 82 73,
  .projected 82 74,
  .projected 82 75,
  .projected 82 76,
  .projected 82 77,
  .projected 82 78,
  .projected 82 79,
  .projected 82 80,
  .projected 82 81,
  .projected 82 82,
  .projected 82 83,
  .projected 82 84,
  .projected 82 85,
  .projected 82 86,
  .projected 82 87,
  .projected 82 88,
  .projected 82 89,
  .projected 82 90,
  .projected 82 91]

def eightModel_10504_10588 : Sat.Fmla := eightRefs_10504_10588.map eightInterpret

theorem eightMap_10504_10588 : eightRefs_10504_10588.map eightInterpret = eightModel_10504_10588 := rfl

theorem eightEq_10504_10588 : eightModel_10504_10588 = ThirteenPhaseSAT.eight_refutation.node_10504_10588 := by
  rfl

def eightRefs_10420_10588 : List (ClauseReference 52) := eightRefs_10420_10504 ++ eightRefs_10504_10588

def eightModel_10420_10588 : Sat.Fmla := eightModel_10420_10504 ++ eightModel_10504_10588

theorem eightMap_10420_10588 : eightRefs_10420_10588.map eightInterpret = eightModel_10420_10588 := by
  change (eightRefs_10420_10504 ++ eightRefs_10504_10588).map eightInterpret = eightModel_10420_10504 ++ eightModel_10504_10588
  rw [List.map_append, eightMap_10420_10504, eightMap_10504_10588]

theorem eightEq_10420_10588 : eightModel_10420_10588 = ThirteenPhaseSAT.eight_refutation.node_10420_10588 := by
  change eightModel_10420_10504 ++ eightModel_10504_10588 =
    ThirteenPhaseSAT.eight_refutation.node_10420_10504 ++
      ThirteenPhaseSAT.eight_refutation.node_10504_10588
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10420_10504 eightEq_10504_10588

def eightRefs_10588_10672 : List (ClauseReference 52) := [
  .projected 82 92,
  .projected 82 93,
  .projected 82 94,
  .projected 82 95,
  .projected 82 96,
  .projected 82 97,
  .projected 82 98,
  .projected 82 99,
  .projected 82 100,
  .projected 82 101,
  .projected 82 102,
  .projected 82 103,
  .projected 82 104,
  .projected 82 105,
  .projected 82 106,
  .projected 82 107,
  .projected 82 108,
  .projected 82 109,
  .projected 82 110,
  .projected 82 111,
  .projected 82 112,
  .projected 82 113,
  .projected 82 114,
  .projected 82 115,
  .projected 82 116,
  .projected 82 117,
  .projected 82 118,
  .projected 82 119,
  .projected 82 120,
  .projected 82 121,
  .projected 82 122,
  .projected 82 123,
  .projected 82 124,
  .projected 82 125,
  .projected 82 126,
  .projected 82 127,
  .projected 83 0,
  .projected 83 1,
  .projected 83 2,
  .projected 83 3,
  .projected 83 4,
  .projected 83 5,
  .projected 83 6,
  .projected 83 7,
  .projected 83 8,
  .projected 83 9,
  .projected 83 10,
  .projected 83 11,
  .projected 83 12,
  .projected 83 13,
  .projected 83 14,
  .projected 83 15,
  .projected 83 16,
  .projected 83 17,
  .projected 83 18,
  .projected 83 19,
  .projected 83 20,
  .projected 83 21,
  .projected 83 22,
  .projected 83 23,
  .projected 83 24,
  .projected 83 25,
  .projected 83 26,
  .projected 83 27,
  .projected 83 28,
  .projected 83 29,
  .projected 83 30,
  .projected 83 31,
  .projected 83 32,
  .projected 83 33,
  .projected 83 34,
  .projected 83 35,
  .projected 83 36,
  .projected 83 37,
  .projected 83 38,
  .projected 83 39,
  .projected 83 40,
  .projected 83 41,
  .projected 83 42,
  .projected 83 43,
  .projected 83 44,
  .projected 83 45,
  .projected 83 46,
  .projected 83 47]

def eightModel_10588_10672 : Sat.Fmla := eightRefs_10588_10672.map eightInterpret

theorem eightMap_10588_10672 : eightRefs_10588_10672.map eightInterpret = eightModel_10588_10672 := rfl

theorem eightEq_10588_10672 : eightModel_10588_10672 = ThirteenPhaseSAT.eight_refutation.node_10588_10672 := by
  rfl

def eightRefs_10672_10757 : List (ClauseReference 52) := [
  .projected 83 48,
  .projected 83 49,
  .projected 83 50,
  .projected 83 51,
  .projected 83 52,
  .projected 83 53,
  .projected 83 54,
  .projected 83 55,
  .projected 83 56,
  .projected 83 57,
  .projected 83 58,
  .projected 83 59,
  .projected 83 60,
  .projected 83 61,
  .projected 83 62,
  .projected 83 63,
  .projected 83 64,
  .projected 83 65,
  .projected 83 66,
  .projected 83 67,
  .projected 83 68,
  .projected 83 69,
  .projected 83 70,
  .projected 83 71,
  .projected 83 72,
  .projected 83 73,
  .projected 83 74,
  .projected 83 75,
  .projected 83 76,
  .projected 83 77,
  .projected 83 78,
  .projected 83 79,
  .projected 83 80,
  .projected 83 81,
  .projected 83 82,
  .projected 83 83,
  .projected 83 84,
  .projected 83 85,
  .projected 83 86,
  .projected 83 87,
  .projected 83 88,
  .projected 83 89,
  .projected 83 90,
  .projected 83 91,
  .projected 83 92,
  .projected 83 93,
  .projected 83 94,
  .projected 83 95,
  .projected 83 96,
  .projected 83 97,
  .projected 83 98,
  .projected 83 99,
  .projected 83 100,
  .projected 83 101,
  .projected 83 102,
  .projected 83 103,
  .projected 83 104,
  .projected 83 105,
  .projected 83 106,
  .projected 83 107,
  .projected 83 108,
  .projected 83 109,
  .projected 83 110,
  .projected 83 111,
  .projected 83 112,
  .projected 83 113,
  .projected 83 114,
  .projected 83 115,
  .projected 83 116,
  .projected 83 117,
  .projected 83 118,
  .projected 83 119,
  .projected 83 120,
  .projected 83 121,
  .projected 83 122,
  .projected 83 123,
  .projected 83 124,
  .projected 83 125,
  .projected 83 126,
  .projected 83 127,
  .projected 84 0,
  .projected 84 1,
  .projected 84 2,
  .projected 84 3,
  .projected 84 4]

def eightModel_10672_10757 : Sat.Fmla := eightRefs_10672_10757.map eightInterpret

theorem eightMap_10672_10757 : eightRefs_10672_10757.map eightInterpret = eightModel_10672_10757 := rfl

theorem eightEq_10672_10757 : eightModel_10672_10757 = ThirteenPhaseSAT.eight_refutation.node_10672_10757 := by
  rfl

def eightRefs_10588_10757 : List (ClauseReference 52) := eightRefs_10588_10672 ++ eightRefs_10672_10757

def eightModel_10588_10757 : Sat.Fmla := eightModel_10588_10672 ++ eightModel_10672_10757

theorem eightMap_10588_10757 : eightRefs_10588_10757.map eightInterpret = eightModel_10588_10757 := by
  change (eightRefs_10588_10672 ++ eightRefs_10672_10757).map eightInterpret = eightModel_10588_10672 ++ eightModel_10672_10757
  rw [List.map_append, eightMap_10588_10672, eightMap_10672_10757]

theorem eightEq_10588_10757 : eightModel_10588_10757 = ThirteenPhaseSAT.eight_refutation.node_10588_10757 := by
  change eightModel_10588_10672 ++ eightModel_10672_10757 =
    ThirteenPhaseSAT.eight_refutation.node_10588_10672 ++
      ThirteenPhaseSAT.eight_refutation.node_10672_10757
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10588_10672 eightEq_10672_10757

def eightRefs_10420_10757 : List (ClauseReference 52) := eightRefs_10420_10588 ++ eightRefs_10588_10757

def eightModel_10420_10757 : Sat.Fmla := eightModel_10420_10588 ++ eightModel_10588_10757

theorem eightMap_10420_10757 : eightRefs_10420_10757.map eightInterpret = eightModel_10420_10757 := by
  change (eightRefs_10420_10588 ++ eightRefs_10588_10757).map eightInterpret = eightModel_10420_10588 ++ eightModel_10588_10757
  rw [List.map_append, eightMap_10420_10588, eightMap_10588_10757]

theorem eightEq_10420_10757 : eightModel_10420_10757 = ThirteenPhaseSAT.eight_refutation.node_10420_10757 := by
  change eightModel_10420_10588 ++ eightModel_10588_10757 =
    ThirteenPhaseSAT.eight_refutation.node_10420_10588 ++
      ThirteenPhaseSAT.eight_refutation.node_10588_10757
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10420_10588 eightEq_10588_10757

def eightRefs_10084_10757 : List (ClauseReference 52) := eightRefs_10084_10420 ++ eightRefs_10420_10757

def eightModel_10084_10757 : Sat.Fmla := eightModel_10084_10420 ++ eightModel_10420_10757

theorem eightMap_10084_10757 : eightRefs_10084_10757.map eightInterpret = eightModel_10084_10757 := by
  change (eightRefs_10084_10420 ++ eightRefs_10420_10757).map eightInterpret = eightModel_10084_10420 ++ eightModel_10420_10757
  rw [List.map_append, eightMap_10084_10420, eightMap_10420_10757]

theorem eightEq_10084_10757 : eightModel_10084_10757 = ThirteenPhaseSAT.eight_refutation.node_10084_10757 := by
  change eightModel_10084_10420 ++ eightModel_10420_10757 =
    ThirteenPhaseSAT.eight_refutation.node_10084_10420 ++
      ThirteenPhaseSAT.eight_refutation.node_10420_10757
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10084_10420 eightEq_10420_10757

def eightRefs_9412_10757 : List (ClauseReference 52) := eightRefs_9412_10084 ++ eightRefs_10084_10757

def eightModel_9412_10757 : Sat.Fmla := eightModel_9412_10084 ++ eightModel_10084_10757

theorem eightMap_9412_10757 : eightRefs_9412_10757.map eightInterpret = eightModel_9412_10757 := by
  change (eightRefs_9412_10084 ++ eightRefs_10084_10757).map eightInterpret = eightModel_9412_10084 ++ eightModel_10084_10757
  rw [List.map_append, eightMap_9412_10084, eightMap_10084_10757]

theorem eightEq_9412_10757 : eightModel_9412_10757 = ThirteenPhaseSAT.eight_refutation.node_9412_10757 := by
  change eightModel_9412_10084 ++ eightModel_10084_10757 =
    ThirteenPhaseSAT.eight_refutation.node_9412_10084 ++
      ThirteenPhaseSAT.eight_refutation.node_10084_10757
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_9412_10084 eightEq_10084_10757

def eightRefs_8067_10757 : List (ClauseReference 52) := eightRefs_8067_9412 ++ eightRefs_9412_10757

def eightModel_8067_10757 : Sat.Fmla := eightModel_8067_9412 ++ eightModel_9412_10757

theorem eightMap_8067_10757 : eightRefs_8067_10757.map eightInterpret = eightModel_8067_10757 := by
  change (eightRefs_8067_9412 ++ eightRefs_9412_10757).map eightInterpret = eightModel_8067_9412 ++ eightModel_9412_10757
  rw [List.map_append, eightMap_8067_9412, eightMap_9412_10757]

theorem eightEq_8067_10757 : eightModel_8067_10757 = ThirteenPhaseSAT.eight_refutation.node_8067_10757 := by
  change eightModel_8067_9412 ++ eightModel_9412_10757 =
    ThirteenPhaseSAT.eight_refutation.node_8067_9412 ++
      ThirteenPhaseSAT.eight_refutation.node_9412_10757
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_8067_9412 eightEq_9412_10757

def eightRefs_5378_10757 : List (ClauseReference 52) := eightRefs_5378_8067 ++ eightRefs_8067_10757

def eightModel_5378_10757 : Sat.Fmla := eightModel_5378_8067 ++ eightModel_8067_10757

theorem eightMap_5378_10757 : eightRefs_5378_10757.map eightInterpret = eightModel_5378_10757 := by
  change (eightRefs_5378_8067 ++ eightRefs_8067_10757).map eightInterpret = eightModel_5378_8067 ++ eightModel_8067_10757
  rw [List.map_append, eightMap_5378_8067, eightMap_8067_10757]

theorem eightEq_5378_10757 : eightModel_5378_10757 = ThirteenPhaseSAT.eight_refutation.node_5378_10757 := by
  change eightModel_5378_8067 ++ eightModel_8067_10757 =
    ThirteenPhaseSAT.eight_refutation.node_5378_8067 ++
      ThirteenPhaseSAT.eight_refutation.node_8067_10757
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_5378_8067 eightEq_8067_10757

def eightRefs_0_10757 : List (ClauseReference 52) := eightRefs_0_5378 ++ eightRefs_5378_10757

def eightModel_0_10757 : Sat.Fmla := eightModel_0_5378 ++ eightModel_5378_10757

theorem eightMap_0_10757 : eightRefs_0_10757.map eightInterpret = eightModel_0_10757 := by
  change (eightRefs_0_5378 ++ eightRefs_5378_10757).map eightInterpret = eightModel_0_5378 ++ eightModel_5378_10757
  rw [List.map_append, eightMap_0_5378, eightMap_5378_10757]

theorem eightEq_0_10757 : eightModel_0_10757 = ThirteenPhaseSAT.eight_refutation.node_0_10757 := by
  change eightModel_0_5378 ++ eightModel_5378_10757 =
    ThirteenPhaseSAT.eight_refutation.node_0_5378 ++
      ThirteenPhaseSAT.eight_refutation.node_5378_10757
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_0_5378 eightEq_5378_10757

def eightRefs_10757_10841 : List (ClauseReference 52) := [
  .projected 84 5,
  .projected 84 6,
  .projected 84 7,
  .projected 84 8,
  .projected 84 9,
  .projected 84 10,
  .projected 84 11,
  .projected 84 12,
  .projected 84 13,
  .projected 84 14,
  .projected 84 15,
  .projected 84 16,
  .projected 84 17,
  .projected 84 18,
  .projected 84 19,
  .projected 84 20,
  .projected 84 21,
  .projected 84 22,
  .projected 84 23,
  .projected 84 24,
  .projected 84 25,
  .projected 84 26,
  .projected 84 27,
  .projected 84 28,
  .projected 84 29,
  .projected 84 30,
  .projected 84 31,
  .projected 84 32,
  .projected 84 33,
  .projected 84 34,
  .projected 84 35,
  .projected 84 36,
  .projected 84 37,
  .projected 84 38,
  .projected 84 39,
  .projected 84 40,
  .projected 84 41,
  .projected 84 42,
  .projected 84 43,
  .projected 84 44,
  .projected 84 45,
  .projected 84 46,
  .projected 84 47,
  .projected 84 48,
  .projected 84 49,
  .projected 84 50,
  .projected 84 51,
  .projected 84 52,
  .projected 84 53,
  .projected 84 54,
  .projected 84 55,
  .projected 84 56,
  .projected 84 57,
  .projected 84 58,
  .projected 84 59,
  .projected 84 60,
  .projected 84 61,
  .projected 84 62,
  .projected 84 63,
  .projected 84 64,
  .projected 84 65,
  .projected 84 66,
  .projected 84 67,
  .projected 84 68,
  .projected 84 69,
  .projected 84 70,
  .projected 84 71,
  .projected 84 72,
  .projected 84 73,
  .projected 84 74,
  .projected 84 75,
  .projected 84 76,
  .projected 84 77,
  .projected 84 78,
  .projected 84 79,
  .projected 84 80,
  .projected 84 81,
  .projected 84 82,
  .projected 84 83,
  .projected 84 84,
  .projected 84 85,
  .projected 84 86,
  .projected 84 87,
  .projected 84 88]

def eightModel_10757_10841 : Sat.Fmla := eightRefs_10757_10841.map eightInterpret

theorem eightMap_10757_10841 : eightRefs_10757_10841.map eightInterpret = eightModel_10757_10841 := rfl

theorem eightEq_10757_10841 : eightModel_10757_10841 = ThirteenPhaseSAT.eight_refutation.node_10757_10841 := by
  rfl

def eightRefs_10841_10925 : List (ClauseReference 52) := [
  .projected 84 89,
  .projected 84 90,
  .projected 84 91,
  .projected 84 92,
  .projected 84 93,
  .projected 84 94,
  .projected 84 95,
  .projected 84 96,
  .projected 84 97,
  .projected 84 98,
  .projected 84 99,
  .projected 84 100,
  .projected 84 101,
  .projected 84 102,
  .projected 84 103,
  .projected 84 104,
  .projected 84 105,
  .projected 84 106,
  .projected 84 107,
  .projected 84 108,
  .projected 84 109,
  .projected 84 110,
  .projected 84 111,
  .projected 84 112,
  .projected 84 113,
  .projected 84 114,
  .projected 84 115,
  .projected 84 116,
  .projected 84 117,
  .projected 84 118,
  .projected 84 119,
  .projected 84 120,
  .projected 84 121,
  .projected 84 122,
  .projected 84 123,
  .projected 84 124,
  .projected 84 125,
  .projected 84 126,
  .projected 84 127,
  .projected 85 0,
  .projected 85 1,
  .projected 85 2,
  .projected 85 3,
  .projected 85 4,
  .projected 85 5,
  .projected 85 6,
  .projected 85 7,
  .projected 85 8,
  .projected 85 9,
  .projected 85 10,
  .projected 85 11,
  .projected 85 12,
  .projected 85 13,
  .projected 85 14,
  .projected 85 15,
  .projected 85 16,
  .projected 85 17,
  .projected 85 18,
  .projected 85 19,
  .projected 85 20,
  .projected 85 21,
  .projected 85 22,
  .projected 85 23,
  .projected 85 24,
  .projected 85 25,
  .projected 85 26,
  .projected 85 27,
  .projected 85 28,
  .projected 85 29,
  .projected 85 30,
  .projected 85 31,
  .projected 85 32,
  .projected 85 33,
  .projected 85 34,
  .projected 85 35,
  .projected 85 36,
  .projected 85 37,
  .projected 85 38,
  .projected 85 39,
  .projected 85 40,
  .projected 85 41,
  .projected 85 42,
  .projected 85 43,
  .projected 85 44]

def eightModel_10841_10925 : Sat.Fmla := eightRefs_10841_10925.map eightInterpret

theorem eightMap_10841_10925 : eightRefs_10841_10925.map eightInterpret = eightModel_10841_10925 := rfl

theorem eightEq_10841_10925 : eightModel_10841_10925 = ThirteenPhaseSAT.eight_refutation.node_10841_10925 := by
  rfl

def eightRefs_10757_10925 : List (ClauseReference 52) := eightRefs_10757_10841 ++ eightRefs_10841_10925

def eightModel_10757_10925 : Sat.Fmla := eightModel_10757_10841 ++ eightModel_10841_10925

theorem eightMap_10757_10925 : eightRefs_10757_10925.map eightInterpret = eightModel_10757_10925 := by
  change (eightRefs_10757_10841 ++ eightRefs_10841_10925).map eightInterpret = eightModel_10757_10841 ++ eightModel_10841_10925
  rw [List.map_append, eightMap_10757_10841, eightMap_10841_10925]

theorem eightEq_10757_10925 : eightModel_10757_10925 = ThirteenPhaseSAT.eight_refutation.node_10757_10925 := by
  change eightModel_10757_10841 ++ eightModel_10841_10925 =
    ThirteenPhaseSAT.eight_refutation.node_10757_10841 ++
      ThirteenPhaseSAT.eight_refutation.node_10841_10925
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10757_10841 eightEq_10841_10925

def eightRefs_10925_11009 : List (ClauseReference 52) := [
  .projected 85 45,
  .projected 85 46,
  .projected 85 47,
  .projected 85 48,
  .projected 85 49,
  .projected 85 50,
  .projected 85 51,
  .projected 85 52,
  .projected 85 53,
  .projected 85 54,
  .projected 85 55,
  .projected 85 56,
  .projected 85 57,
  .projected 85 58,
  .projected 85 59,
  .projected 85 60,
  .projected 85 61,
  .projected 85 62,
  .projected 85 63,
  .projected 85 64,
  .projected 85 65,
  .projected 85 66,
  .projected 85 67,
  .projected 85 68,
  .projected 85 69,
  .projected 85 70,
  .projected 85 71,
  .projected 85 72,
  .projected 85 73,
  .projected 85 74,
  .projected 85 75,
  .projected 85 76,
  .projected 85 77,
  .projected 85 78,
  .projected 85 79,
  .projected 85 80,
  .projected 85 81,
  .projected 85 82,
  .projected 85 83,
  .projected 85 84,
  .projected 85 85,
  .projected 85 86,
  .projected 85 87,
  .projected 85 88,
  .projected 85 89,
  .projected 85 90,
  .projected 85 91,
  .projected 85 92,
  .projected 85 93,
  .projected 85 94,
  .projected 85 95,
  .projected 85 96,
  .projected 85 97,
  .projected 85 98,
  .projected 85 99,
  .projected 85 100,
  .projected 85 101,
  .projected 85 102,
  .projected 85 103,
  .projected 85 104,
  .projected 85 105,
  .projected 85 106,
  .projected 85 107,
  .projected 85 108,
  .projected 85 109,
  .projected 85 110,
  .projected 85 111,
  .projected 85 112,
  .projected 85 113,
  .projected 85 114,
  .projected 85 115,
  .projected 85 116,
  .projected 85 117,
  .projected 85 118,
  .projected 85 119,
  .projected 85 120,
  .projected 85 121,
  .projected 85 122,
  .projected 85 123,
  .projected 85 124,
  .projected 85 125,
  .projected 85 126,
  .projected 85 127,
  .projected 86 0]

def eightModel_10925_11009 : Sat.Fmla := eightRefs_10925_11009.map eightInterpret

theorem eightMap_10925_11009 : eightRefs_10925_11009.map eightInterpret = eightModel_10925_11009 := rfl

theorem eightEq_10925_11009 : eightModel_10925_11009 = ThirteenPhaseSAT.eight_refutation.node_10925_11009 := by
  rfl

def eightRefs_11009_11093 : List (ClauseReference 52) := [
  .projected 86 1,
  .projected 86 2,
  .projected 86 3,
  .projected 86 4,
  .projected 86 5,
  .projected 86 6,
  .projected 86 7,
  .projected 86 8,
  .projected 86 9,
  .projected 86 10,
  .projected 86 11,
  .projected 86 12,
  .projected 86 13,
  .projected 86 14,
  .projected 86 15,
  .projected 86 16,
  .projected 86 17,
  .projected 86 18,
  .projected 86 19,
  .projected 86 20,
  .projected 86 21,
  .projected 86 22,
  .projected 86 23,
  .projected 86 24,
  .projected 86 25,
  .projected 86 26,
  .projected 86 27,
  .projected 86 28,
  .projected 86 29,
  .projected 86 30,
  .projected 86 31,
  .projected 86 32,
  .projected 86 33,
  .projected 86 34,
  .projected 86 35,
  .projected 86 36,
  .projected 86 37,
  .projected 86 38,
  .projected 86 39,
  .projected 86 40,
  .projected 86 41,
  .projected 86 42,
  .projected 86 43,
  .projected 86 44,
  .projected 86 45,
  .projected 86 46,
  .projected 86 47,
  .projected 86 48,
  .projected 86 49,
  .projected 86 50,
  .projected 86 51,
  .projected 86 52,
  .projected 86 53,
  .projected 86 54,
  .projected 86 55,
  .projected 86 56,
  .projected 86 57,
  .projected 86 58,
  .projected 86 59,
  .projected 86 60,
  .projected 86 61,
  .projected 86 62,
  .projected 86 63,
  .projected 86 64,
  .projected 86 65,
  .projected 86 66,
  .projected 86 67,
  .projected 86 68,
  .projected 86 69,
  .projected 86 70,
  .projected 86 71,
  .projected 86 72,
  .projected 86 73,
  .projected 86 74,
  .projected 86 75,
  .projected 86 76,
  .projected 86 77,
  .projected 86 78,
  .projected 86 79,
  .projected 86 80,
  .projected 86 81,
  .projected 86 82,
  .projected 86 83,
  .projected 86 84]

def eightModel_11009_11093 : Sat.Fmla := eightRefs_11009_11093.map eightInterpret

theorem eightMap_11009_11093 : eightRefs_11009_11093.map eightInterpret = eightModel_11009_11093 := rfl

theorem eightEq_11009_11093 : eightModel_11009_11093 = ThirteenPhaseSAT.eight_refutation.node_11009_11093 := by
  rfl

def eightRefs_10925_11093 : List (ClauseReference 52) := eightRefs_10925_11009 ++ eightRefs_11009_11093

def eightModel_10925_11093 : Sat.Fmla := eightModel_10925_11009 ++ eightModel_11009_11093

theorem eightMap_10925_11093 : eightRefs_10925_11093.map eightInterpret = eightModel_10925_11093 := by
  change (eightRefs_10925_11009 ++ eightRefs_11009_11093).map eightInterpret = eightModel_10925_11009 ++ eightModel_11009_11093
  rw [List.map_append, eightMap_10925_11009, eightMap_11009_11093]

theorem eightEq_10925_11093 : eightModel_10925_11093 = ThirteenPhaseSAT.eight_refutation.node_10925_11093 := by
  change eightModel_10925_11009 ++ eightModel_11009_11093 =
    ThirteenPhaseSAT.eight_refutation.node_10925_11009 ++
      ThirteenPhaseSAT.eight_refutation.node_11009_11093
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10925_11009 eightEq_11009_11093

def eightRefs_10757_11093 : List (ClauseReference 52) := eightRefs_10757_10925 ++ eightRefs_10925_11093

def eightModel_10757_11093 : Sat.Fmla := eightModel_10757_10925 ++ eightModel_10925_11093

theorem eightMap_10757_11093 : eightRefs_10757_11093.map eightInterpret = eightModel_10757_11093 := by
  change (eightRefs_10757_10925 ++ eightRefs_10925_11093).map eightInterpret = eightModel_10757_10925 ++ eightModel_10925_11093
  rw [List.map_append, eightMap_10757_10925, eightMap_10925_11093]

theorem eightEq_10757_11093 : eightModel_10757_11093 = ThirteenPhaseSAT.eight_refutation.node_10757_11093 := by
  change eightModel_10757_10925 ++ eightModel_10925_11093 =
    ThirteenPhaseSAT.eight_refutation.node_10757_10925 ++
      ThirteenPhaseSAT.eight_refutation.node_10925_11093
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10757_10925 eightEq_10925_11093

def eightRefs_11093_11177 : List (ClauseReference 52) := [
  .projected 86 85,
  .projected 86 86,
  .projected 86 87,
  .projected 86 88,
  .projected 86 89,
  .projected 86 90,
  .projected 86 91,
  .projected 86 92,
  .projected 86 93,
  .projected 86 94,
  .projected 86 95,
  .projected 86 96,
  .projected 86 97,
  .projected 86 98,
  .projected 86 99,
  .projected 86 100,
  .projected 86 101,
  .projected 86 102,
  .projected 86 103,
  .projected 86 104,
  .projected 86 105,
  .projected 86 106,
  .projected 86 107,
  .projected 86 108,
  .projected 86 109,
  .projected 86 110,
  .projected 86 111,
  .projected 86 112,
  .projected 86 113,
  .projected 86 114,
  .projected 86 115,
  .projected 86 116,
  .projected 86 117,
  .projected 86 118,
  .projected 86 119,
  .projected 86 120,
  .projected 86 121,
  .projected 86 122,
  .projected 86 123,
  .projected 86 124,
  .projected 86 125,
  .projected 86 126,
  .projected 86 127,
  .projected 87 0,
  .projected 87 1,
  .projected 87 2,
  .projected 87 3,
  .projected 87 4,
  .projected 87 5,
  .projected 87 6,
  .projected 87 7,
  .projected 87 8,
  .projected 87 9,
  .projected 87 10,
  .projected 87 11,
  .projected 87 12,
  .projected 87 13,
  .projected 87 14,
  .projected 87 15,
  .projected 87 16,
  .projected 87 17,
  .projected 87 18,
  .projected 87 19,
  .projected 87 20,
  .projected 87 21,
  .projected 87 22,
  .projected 87 23,
  .projected 87 24,
  .projected 87 25,
  .projected 87 26,
  .projected 87 27,
  .projected 87 28,
  .projected 87 29,
  .projected 87 30,
  .projected 87 31,
  .projected 87 32,
  .projected 87 33,
  .projected 87 34,
  .projected 87 35,
  .projected 87 36,
  .projected 87 37,
  .projected 87 38,
  .projected 87 39,
  .projected 87 40]

def eightModel_11093_11177 : Sat.Fmla := eightRefs_11093_11177.map eightInterpret

theorem eightMap_11093_11177 : eightRefs_11093_11177.map eightInterpret = eightModel_11093_11177 := rfl

theorem eightEq_11093_11177 : eightModel_11093_11177 = ThirteenPhaseSAT.eight_refutation.node_11093_11177 := by
  rfl

def eightRefs_11177_11261 : List (ClauseReference 52) := [
  .projected 87 41,
  .projected 87 42,
  .projected 87 43,
  .projected 87 44,
  .projected 87 45,
  .projected 87 46,
  .projected 87 47,
  .projected 87 48,
  .projected 87 49,
  .projected 87 50,
  .projected 87 51,
  .projected 87 52,
  .projected 87 53,
  .projected 87 54,
  .projected 87 55,
  .projected 87 56,
  .projected 87 57,
  .projected 87 58,
  .projected 87 59,
  .projected 87 60,
  .projected 87 61,
  .projected 87 62,
  .projected 87 63,
  .projected 87 64,
  .projected 87 65,
  .projected 87 66,
  .projected 87 67,
  .projected 87 68,
  .projected 87 69,
  .projected 87 70,
  .projected 87 71,
  .projected 87 72,
  .projected 87 73,
  .projected 87 74,
  .projected 87 75,
  .projected 87 76,
  .projected 87 77,
  .projected 87 78,
  .projected 87 79,
  .projected 87 80,
  .projected 87 81,
  .projected 87 82,
  .projected 87 83,
  .projected 87 84,
  .projected 87 85,
  .projected 87 86,
  .projected 87 87,
  .projected 87 88,
  .projected 87 89,
  .projected 87 90,
  .projected 87 91,
  .projected 87 92,
  .projected 87 93,
  .projected 87 94,
  .projected 87 95,
  .projected 87 96,
  .projected 87 97,
  .projected 87 98,
  .projected 87 99,
  .projected 87 100,
  .projected 87 101,
  .projected 87 102,
  .projected 87 103,
  .projected 87 104,
  .projected 87 105,
  .projected 87 106,
  .projected 87 107,
  .projected 87 108,
  .projected 87 109,
  .projected 87 110,
  .projected 87 111,
  .projected 87 112,
  .projected 87 113,
  .projected 87 114,
  .projected 87 115,
  .projected 87 116,
  .projected 87 117,
  .projected 87 118,
  .projected 87 119,
  .projected 87 120,
  .projected 87 121,
  .projected 87 122,
  .projected 87 123,
  .projected 87 124]

def eightModel_11177_11261 : Sat.Fmla := eightRefs_11177_11261.map eightInterpret

theorem eightMap_11177_11261 : eightRefs_11177_11261.map eightInterpret = eightModel_11177_11261 := rfl

theorem eightEq_11177_11261 : eightModel_11177_11261 = ThirteenPhaseSAT.eight_refutation.node_11177_11261 := by
  rfl

def eightRefs_11093_11261 : List (ClauseReference 52) := eightRefs_11093_11177 ++ eightRefs_11177_11261

def eightModel_11093_11261 : Sat.Fmla := eightModel_11093_11177 ++ eightModel_11177_11261

theorem eightMap_11093_11261 : eightRefs_11093_11261.map eightInterpret = eightModel_11093_11261 := by
  change (eightRefs_11093_11177 ++ eightRefs_11177_11261).map eightInterpret = eightModel_11093_11177 ++ eightModel_11177_11261
  rw [List.map_append, eightMap_11093_11177, eightMap_11177_11261]

theorem eightEq_11093_11261 : eightModel_11093_11261 = ThirteenPhaseSAT.eight_refutation.node_11093_11261 := by
  change eightModel_11093_11177 ++ eightModel_11177_11261 =
    ThirteenPhaseSAT.eight_refutation.node_11093_11177 ++
      ThirteenPhaseSAT.eight_refutation.node_11177_11261
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11093_11177 eightEq_11177_11261

def eightRefs_11261_11345 : List (ClauseReference 52) := [
  .projected 87 125,
  .projected 87 126,
  .projected 87 127,
  .projected 88 0,
  .projected 88 1,
  .projected 88 2,
  .projected 88 3,
  .projected 88 4,
  .projected 88 5,
  .projected 88 6,
  .projected 88 7,
  .projected 88 8,
  .projected 88 9,
  .projected 88 10,
  .projected 88 11,
  .projected 88 12,
  .projected 88 13,
  .projected 88 14,
  .projected 88 15,
  .projected 88 16,
  .projected 88 17,
  .projected 88 18,
  .projected 88 19,
  .projected 88 20,
  .projected 88 21,
  .projected 88 22,
  .projected 88 23,
  .projected 88 24,
  .projected 88 25,
  .projected 88 26,
  .projected 88 27,
  .projected 88 28,
  .projected 88 29,
  .projected 88 30,
  .projected 88 31,
  .projected 88 32,
  .projected 88 33,
  .projected 88 34,
  .projected 88 35,
  .projected 88 36,
  .projected 88 37,
  .projected 88 38,
  .projected 88 39,
  .projected 88 40,
  .projected 88 41,
  .projected 88 42,
  .projected 88 43,
  .projected 88 44,
  .projected 88 45,
  .projected 88 46,
  .projected 88 47,
  .projected 88 48,
  .projected 88 49,
  .projected 88 50,
  .projected 88 51,
  .projected 88 52,
  .projected 88 53,
  .projected 88 54,
  .projected 88 55,
  .projected 88 56,
  .projected 88 57,
  .projected 88 58,
  .projected 88 59,
  .projected 88 60,
  .projected 88 61,
  .projected 88 62,
  .projected 88 63,
  .projected 88 64,
  .projected 88 65,
  .projected 88 66,
  .projected 88 67,
  .projected 88 68,
  .projected 88 69,
  .projected 88 70,
  .projected 88 71,
  .projected 88 72,
  .projected 88 73,
  .projected 88 74,
  .projected 88 75,
  .projected 88 76,
  .projected 88 77,
  .projected 88 78,
  .projected 88 79,
  .projected 88 80]

def eightModel_11261_11345 : Sat.Fmla := eightRefs_11261_11345.map eightInterpret

theorem eightMap_11261_11345 : eightRefs_11261_11345.map eightInterpret = eightModel_11261_11345 := rfl

theorem eightEq_11261_11345 : eightModel_11261_11345 = ThirteenPhaseSAT.eight_refutation.node_11261_11345 := by
  rfl

def eightRefs_11345_11429 : List (ClauseReference 52) := [
  .projected 88 81,
  .projected 88 82,
  .projected 88 83,
  .projected 88 84,
  .projected 88 85,
  .projected 88 86,
  .projected 88 87,
  .projected 88 88,
  .projected 88 89,
  .projected 88 90,
  .projected 88 91,
  .projected 88 92,
  .projected 88 93,
  .projected 88 94,
  .projected 88 95,
  .projected 88 96,
  .projected 88 97,
  .projected 88 98,
  .projected 88 99,
  .projected 88 100,
  .projected 88 101,
  .projected 88 102,
  .projected 88 103,
  .projected 88 104,
  .projected 88 105,
  .projected 88 106,
  .projected 88 107,
  .projected 88 108,
  .projected 88 109,
  .projected 88 110,
  .projected 88 111,
  .projected 88 112,
  .projected 88 113,
  .projected 88 114,
  .projected 88 115,
  .projected 88 116,
  .projected 88 117,
  .projected 88 118,
  .projected 88 119,
  .projected 88 120,
  .projected 88 121,
  .projected 88 122,
  .projected 88 123,
  .projected 88 124,
  .projected 88 125,
  .projected 88 126,
  .projected 88 127,
  .projected 89 0,
  .projected 89 1,
  .projected 89 2,
  .projected 89 3,
  .projected 89 4,
  .projected 89 5,
  .projected 89 6,
  .projected 89 7,
  .projected 89 8,
  .projected 89 9,
  .projected 89 10,
  .projected 89 11,
  .projected 89 12,
  .projected 89 13,
  .projected 89 14,
  .projected 89 15,
  .projected 89 16,
  .projected 89 17,
  .projected 89 18,
  .projected 89 19,
  .projected 89 20,
  .projected 89 21,
  .projected 89 22,
  .projected 89 23,
  .projected 89 24,
  .projected 89 25,
  .projected 89 26,
  .projected 89 27,
  .projected 89 28,
  .projected 89 29,
  .projected 89 30,
  .projected 89 31,
  .projected 89 32,
  .projected 89 33,
  .projected 89 34,
  .projected 89 35,
  .projected 89 36]

def eightModel_11345_11429 : Sat.Fmla := eightRefs_11345_11429.map eightInterpret

theorem eightMap_11345_11429 : eightRefs_11345_11429.map eightInterpret = eightModel_11345_11429 := rfl

theorem eightEq_11345_11429 : eightModel_11345_11429 = ThirteenPhaseSAT.eight_refutation.node_11345_11429 := by
  rfl

def eightRefs_11261_11429 : List (ClauseReference 52) := eightRefs_11261_11345 ++ eightRefs_11345_11429

def eightModel_11261_11429 : Sat.Fmla := eightModel_11261_11345 ++ eightModel_11345_11429

theorem eightMap_11261_11429 : eightRefs_11261_11429.map eightInterpret = eightModel_11261_11429 := by
  change (eightRefs_11261_11345 ++ eightRefs_11345_11429).map eightInterpret = eightModel_11261_11345 ++ eightModel_11345_11429
  rw [List.map_append, eightMap_11261_11345, eightMap_11345_11429]

theorem eightEq_11261_11429 : eightModel_11261_11429 = ThirteenPhaseSAT.eight_refutation.node_11261_11429 := by
  change eightModel_11261_11345 ++ eightModel_11345_11429 =
    ThirteenPhaseSAT.eight_refutation.node_11261_11345 ++
      ThirteenPhaseSAT.eight_refutation.node_11345_11429
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11261_11345 eightEq_11345_11429

def eightRefs_11093_11429 : List (ClauseReference 52) := eightRefs_11093_11261 ++ eightRefs_11261_11429

def eightModel_11093_11429 : Sat.Fmla := eightModel_11093_11261 ++ eightModel_11261_11429

theorem eightMap_11093_11429 : eightRefs_11093_11429.map eightInterpret = eightModel_11093_11429 := by
  change (eightRefs_11093_11261 ++ eightRefs_11261_11429).map eightInterpret = eightModel_11093_11261 ++ eightModel_11261_11429
  rw [List.map_append, eightMap_11093_11261, eightMap_11261_11429]

theorem eightEq_11093_11429 : eightModel_11093_11429 = ThirteenPhaseSAT.eight_refutation.node_11093_11429 := by
  change eightModel_11093_11261 ++ eightModel_11261_11429 =
    ThirteenPhaseSAT.eight_refutation.node_11093_11261 ++
      ThirteenPhaseSAT.eight_refutation.node_11261_11429
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11093_11261 eightEq_11261_11429

def eightRefs_10757_11429 : List (ClauseReference 52) := eightRefs_10757_11093 ++ eightRefs_11093_11429

def eightModel_10757_11429 : Sat.Fmla := eightModel_10757_11093 ++ eightModel_11093_11429

theorem eightMap_10757_11429 : eightRefs_10757_11429.map eightInterpret = eightModel_10757_11429 := by
  change (eightRefs_10757_11093 ++ eightRefs_11093_11429).map eightInterpret = eightModel_10757_11093 ++ eightModel_11093_11429
  rw [List.map_append, eightMap_10757_11093, eightMap_11093_11429]

theorem eightEq_10757_11429 : eightModel_10757_11429 = ThirteenPhaseSAT.eight_refutation.node_10757_11429 := by
  change eightModel_10757_11093 ++ eightModel_11093_11429 =
    ThirteenPhaseSAT.eight_refutation.node_10757_11093 ++
      ThirteenPhaseSAT.eight_refutation.node_11093_11429
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10757_11093 eightEq_11093_11429

def eightRefs_11429_11513 : List (ClauseReference 52) := [
  .projected 89 37,
  .projected 89 38,
  .projected 89 39,
  .projected 89 40,
  .projected 89 41,
  .projected 89 42,
  .projected 89 43,
  .projected 89 44,
  .projected 89 45,
  .projected 89 46,
  .projected 89 47,
  .projected 89 48,
  .projected 89 49,
  .projected 89 50,
  .projected 89 51,
  .projected 89 52,
  .projected 89 53,
  .projected 89 54,
  .projected 89 55,
  .projected 89 56,
  .projected 89 57,
  .projected 89 58,
  .projected 89 59,
  .projected 89 60,
  .projected 89 61,
  .projected 89 62,
  .projected 89 63,
  .projected 89 64,
  .projected 89 65,
  .projected 89 66,
  .projected 89 67,
  .projected 89 68,
  .projected 89 69,
  .projected 89 70,
  .projected 89 71,
  .projected 89 72,
  .projected 89 73,
  .projected 89 74,
  .projected 89 75,
  .projected 89 76,
  .projected 89 77,
  .projected 89 78,
  .projected 89 79,
  .projected 89 80,
  .projected 89 81,
  .projected 89 82,
  .projected 89 83,
  .projected 89 84,
  .projected 89 85,
  .projected 89 86,
  .projected 89 87,
  .projected 89 88,
  .projected 89 89,
  .projected 89 90,
  .projected 89 91,
  .projected 89 92,
  .projected 89 93,
  .projected 89 94,
  .projected 89 95,
  .projected 89 96,
  .projected 89 97,
  .projected 89 98,
  .projected 89 99,
  .projected 89 100,
  .projected 89 101,
  .projected 89 102,
  .projected 89 103,
  .projected 89 104,
  .projected 89 105,
  .projected 89 106,
  .projected 89 107,
  .projected 89 108,
  .projected 89 109,
  .projected 89 110,
  .projected 89 111,
  .projected 89 112,
  .projected 89 113,
  .projected 89 114,
  .projected 89 115,
  .projected 89 116,
  .projected 89 117,
  .projected 89 118,
  .projected 89 119,
  .projected 89 120]

def eightModel_11429_11513 : Sat.Fmla := eightRefs_11429_11513.map eightInterpret

theorem eightMap_11429_11513 : eightRefs_11429_11513.map eightInterpret = eightModel_11429_11513 := rfl

theorem eightEq_11429_11513 : eightModel_11429_11513 = ThirteenPhaseSAT.eight_refutation.node_11429_11513 := by
  rfl

def eightRefs_11513_11597 : List (ClauseReference 52) := [
  .projected 89 121,
  .projected 89 122,
  .projected 89 123,
  .projected 89 124,
  .projected 89 125,
  .projected 89 126,
  .projected 89 127,
  .projected 90 0,
  .projected 90 1,
  .projected 90 2,
  .projected 90 3,
  .projected 90 4,
  .projected 90 5,
  .projected 90 6,
  .projected 90 7,
  .projected 90 8,
  .projected 90 9,
  .projected 90 10,
  .projected 90 11,
  .projected 90 12,
  .projected 90 13,
  .projected 90 14,
  .projected 90 15,
  .projected 90 16,
  .projected 90 17,
  .projected 90 18,
  .projected 90 19,
  .projected 90 20,
  .projected 90 21,
  .projected 90 22,
  .projected 90 23,
  .projected 90 24,
  .projected 90 25,
  .projected 90 26,
  .projected 90 27,
  .projected 90 28,
  .projected 90 29,
  .projected 90 30,
  .projected 90 31,
  .projected 90 32,
  .projected 90 33,
  .projected 90 34,
  .projected 90 35,
  .projected 90 36,
  .projected 90 37,
  .projected 90 38,
  .projected 90 39,
  .projected 90 40,
  .projected 90 41,
  .projected 90 42,
  .projected 90 43,
  .projected 90 44,
  .projected 90 45,
  .projected 90 46,
  .projected 90 47,
  .projected 90 48,
  .projected 90 49,
  .projected 90 50,
  .projected 90 51,
  .projected 90 52,
  .projected 90 53,
  .projected 90 54,
  .projected 90 55,
  .projected 90 56,
  .projected 90 57,
  .projected 90 58,
  .projected 90 59,
  .projected 90 60,
  .projected 90 61,
  .projected 90 62,
  .projected 90 63,
  .projected 90 64,
  .projected 90 65,
  .projected 90 66,
  .projected 90 67,
  .projected 90 68,
  .projected 90 69,
  .projected 90 70,
  .projected 90 71,
  .projected 90 72,
  .projected 90 73,
  .projected 90 74,
  .projected 90 75,
  .projected 90 76]

def eightModel_11513_11597 : Sat.Fmla := eightRefs_11513_11597.map eightInterpret

theorem eightMap_11513_11597 : eightRefs_11513_11597.map eightInterpret = eightModel_11513_11597 := rfl

theorem eightEq_11513_11597 : eightModel_11513_11597 = ThirteenPhaseSAT.eight_refutation.node_11513_11597 := by
  rfl

def eightRefs_11429_11597 : List (ClauseReference 52) := eightRefs_11429_11513 ++ eightRefs_11513_11597

def eightModel_11429_11597 : Sat.Fmla := eightModel_11429_11513 ++ eightModel_11513_11597

theorem eightMap_11429_11597 : eightRefs_11429_11597.map eightInterpret = eightModel_11429_11597 := by
  change (eightRefs_11429_11513 ++ eightRefs_11513_11597).map eightInterpret = eightModel_11429_11513 ++ eightModel_11513_11597
  rw [List.map_append, eightMap_11429_11513, eightMap_11513_11597]

theorem eightEq_11429_11597 : eightModel_11429_11597 = ThirteenPhaseSAT.eight_refutation.node_11429_11597 := by
  change eightModel_11429_11513 ++ eightModel_11513_11597 =
    ThirteenPhaseSAT.eight_refutation.node_11429_11513 ++
      ThirteenPhaseSAT.eight_refutation.node_11513_11597
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11429_11513 eightEq_11513_11597

def eightRefs_11597_11681 : List (ClauseReference 52) := [
  .projected 90 77,
  .projected 90 78,
  .projected 90 79,
  .projected 90 80,
  .projected 90 81,
  .projected 90 82,
  .projected 90 83,
  .projected 90 84,
  .projected 90 85,
  .projected 90 86,
  .projected 90 87,
  .projected 90 88,
  .projected 90 89,
  .projected 90 90,
  .projected 90 91,
  .projected 90 92,
  .projected 90 93,
  .projected 90 94,
  .projected 90 95,
  .projected 90 96,
  .projected 90 97,
  .projected 90 98,
  .projected 90 99,
  .projected 90 100,
  .projected 90 101,
  .projected 90 102,
  .projected 90 103,
  .projected 90 104,
  .projected 90 105,
  .projected 90 106,
  .projected 90 107,
  .projected 90 108,
  .projected 90 109,
  .projected 90 110,
  .projected 90 111,
  .projected 90 112,
  .projected 90 113,
  .projected 90 114,
  .projected 90 115,
  .projected 90 116,
  .projected 90 117,
  .projected 90 118,
  .projected 90 119,
  .projected 90 120,
  .projected 90 121,
  .projected 90 122,
  .projected 90 123,
  .projected 90 124,
  .projected 90 125,
  .projected 90 126,
  .projected 90 127,
  .projected 91 0,
  .projected 91 1,
  .projected 91 2,
  .projected 91 3,
  .projected 91 4,
  .projected 91 5,
  .projected 91 6,
  .projected 91 7,
  .projected 91 8,
  .projected 91 9,
  .projected 91 10,
  .projected 91 11,
  .projected 91 12,
  .projected 91 13,
  .projected 91 14,
  .projected 91 15,
  .projected 91 16,
  .projected 91 17,
  .projected 91 18,
  .projected 91 19,
  .projected 91 20,
  .projected 91 21,
  .projected 91 22,
  .projected 91 23,
  .projected 91 24,
  .projected 91 25,
  .projected 91 26,
  .projected 91 27,
  .projected 91 28,
  .projected 91 29,
  .projected 91 30,
  .projected 91 31,
  .projected 91 32]

def eightModel_11597_11681 : Sat.Fmla := eightRefs_11597_11681.map eightInterpret

theorem eightMap_11597_11681 : eightRefs_11597_11681.map eightInterpret = eightModel_11597_11681 := rfl

theorem eightEq_11597_11681 : eightModel_11597_11681 = ThirteenPhaseSAT.eight_refutation.node_11597_11681 := by
  rfl

def eightRefs_11681_11765 : List (ClauseReference 52) := [
  .projected 91 33,
  .projected 91 34,
  .projected 91 35,
  .projected 91 36,
  .projected 91 37,
  .projected 91 38,
  .projected 91 39,
  .projected 91 40,
  .projected 91 41,
  .projected 91 42,
  .projected 91 43,
  .projected 91 44,
  .projected 91 45,
  .projected 91 46,
  .projected 91 47,
  .projected 91 48,
  .projected 91 49,
  .projected 91 50,
  .projected 91 51,
  .projected 91 52,
  .projected 91 53,
  .projected 91 54,
  .projected 91 55,
  .projected 91 56,
  .projected 91 57,
  .projected 91 58,
  .projected 91 59,
  .projected 91 60,
  .projected 91 61,
  .projected 91 62,
  .projected 91 63,
  .projected 91 64,
  .projected 91 65,
  .projected 91 66,
  .projected 91 67,
  .projected 91 68,
  .projected 91 69,
  .projected 91 70,
  .projected 91 71,
  .projected 91 72,
  .projected 91 73,
  .projected 91 74,
  .projected 91 75,
  .projected 91 76,
  .projected 91 77,
  .projected 91 78,
  .projected 91 79,
  .projected 91 80,
  .projected 91 81,
  .projected 91 82,
  .projected 91 83,
  .projected 91 84,
  .projected 91 85,
  .projected 91 86,
  .projected 91 87,
  .projected 91 88,
  .projected 91 89,
  .projected 91 90,
  .projected 91 91,
  .projected 91 92,
  .projected 91 93,
  .projected 91 94,
  .projected 91 95,
  .projected 91 96,
  .projected 91 97,
  .projected 91 98,
  .projected 91 99,
  .projected 91 100,
  .projected 91 101,
  .projected 91 102,
  .projected 91 103,
  .projected 91 104,
  .projected 91 105,
  .projected 91 106,
  .projected 91 107,
  .projected 91 108,
  .projected 91 109,
  .projected 91 110,
  .projected 91 111,
  .projected 91 112,
  .projected 91 113,
  .projected 91 114,
  .projected 91 115,
  .projected 91 116]

def eightModel_11681_11765 : Sat.Fmla := eightRefs_11681_11765.map eightInterpret

theorem eightMap_11681_11765 : eightRefs_11681_11765.map eightInterpret = eightModel_11681_11765 := rfl

theorem eightEq_11681_11765 : eightModel_11681_11765 = ThirteenPhaseSAT.eight_refutation.node_11681_11765 := by
  rfl

def eightRefs_11597_11765 : List (ClauseReference 52) := eightRefs_11597_11681 ++ eightRefs_11681_11765

def eightModel_11597_11765 : Sat.Fmla := eightModel_11597_11681 ++ eightModel_11681_11765

theorem eightMap_11597_11765 : eightRefs_11597_11765.map eightInterpret = eightModel_11597_11765 := by
  change (eightRefs_11597_11681 ++ eightRefs_11681_11765).map eightInterpret = eightModel_11597_11681 ++ eightModel_11681_11765
  rw [List.map_append, eightMap_11597_11681, eightMap_11681_11765]

theorem eightEq_11597_11765 : eightModel_11597_11765 = ThirteenPhaseSAT.eight_refutation.node_11597_11765 := by
  change eightModel_11597_11681 ++ eightModel_11681_11765 =
    ThirteenPhaseSAT.eight_refutation.node_11597_11681 ++
      ThirteenPhaseSAT.eight_refutation.node_11681_11765
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11597_11681 eightEq_11681_11765

def eightRefs_11429_11765 : List (ClauseReference 52) := eightRefs_11429_11597 ++ eightRefs_11597_11765

def eightModel_11429_11765 : Sat.Fmla := eightModel_11429_11597 ++ eightModel_11597_11765

theorem eightMap_11429_11765 : eightRefs_11429_11765.map eightInterpret = eightModel_11429_11765 := by
  change (eightRefs_11429_11597 ++ eightRefs_11597_11765).map eightInterpret = eightModel_11429_11597 ++ eightModel_11597_11765
  rw [List.map_append, eightMap_11429_11597, eightMap_11597_11765]

theorem eightEq_11429_11765 : eightModel_11429_11765 = ThirteenPhaseSAT.eight_refutation.node_11429_11765 := by
  change eightModel_11429_11597 ++ eightModel_11597_11765 =
    ThirteenPhaseSAT.eight_refutation.node_11429_11597 ++
      ThirteenPhaseSAT.eight_refutation.node_11597_11765
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11429_11597 eightEq_11597_11765

def eightRefs_11765_11849 : List (ClauseReference 52) := [
  .projected 91 117,
  .projected 91 118,
  .projected 91 119,
  .projected 91 120,
  .projected 91 121,
  .projected 91 122,
  .projected 91 123,
  .projected 91 124,
  .projected 91 125,
  .projected 91 126,
  .projected 91 127,
  .projected 92 0,
  .projected 92 1,
  .projected 92 2,
  .projected 92 3,
  .projected 92 4,
  .projected 92 5,
  .projected 92 6,
  .projected 92 7,
  .projected 92 8,
  .projected 92 9,
  .projected 92 10,
  .projected 92 11,
  .projected 92 12,
  .projected 92 13,
  .projected 92 14,
  .projected 92 15,
  .projected 92 16,
  .projected 92 17,
  .projected 92 18,
  .projected 92 19,
  .projected 92 20,
  .projected 92 21,
  .projected 92 22,
  .projected 92 23,
  .projected 92 24,
  .projected 92 25,
  .projected 92 26,
  .projected 92 27,
  .projected 92 28,
  .projected 92 29,
  .projected 92 30,
  .projected 92 31,
  .projected 92 32,
  .projected 92 33,
  .projected 92 34,
  .projected 92 35,
  .projected 92 36,
  .projected 92 37,
  .projected 92 38,
  .projected 92 39,
  .projected 92 40,
  .projected 92 41,
  .projected 92 42,
  .projected 92 43,
  .projected 92 44,
  .projected 92 45,
  .projected 92 46,
  .projected 92 47,
  .projected 92 48,
  .projected 92 49,
  .projected 92 50,
  .projected 92 51,
  .projected 92 52,
  .projected 92 53,
  .projected 92 54,
  .projected 92 55,
  .projected 92 56,
  .projected 92 57,
  .projected 92 58,
  .projected 92 59,
  .projected 92 60,
  .projected 92 61,
  .projected 92 62,
  .projected 92 63,
  .projected 92 64,
  .projected 92 65,
  .projected 92 66,
  .projected 92 67,
  .projected 92 68,
  .projected 92 69,
  .projected 92 70,
  .projected 92 71,
  .projected 92 72]

def eightModel_11765_11849 : Sat.Fmla := eightRefs_11765_11849.map eightInterpret

theorem eightMap_11765_11849 : eightRefs_11765_11849.map eightInterpret = eightModel_11765_11849 := rfl

theorem eightEq_11765_11849 : eightModel_11765_11849 = ThirteenPhaseSAT.eight_refutation.node_11765_11849 := by
  rfl

def eightRefs_11849_11933 : List (ClauseReference 52) := [
  .projected 92 73,
  .projected 92 74,
  .projected 92 75,
  .projected 92 76,
  .projected 92 77,
  .projected 92 78,
  .projected 92 79,
  .projected 92 80,
  .projected 92 81,
  .projected 92 82,
  .projected 92 83,
  .projected 92 84,
  .projected 92 85,
  .projected 92 86,
  .projected 92 87,
  .projected 92 88,
  .projected 92 89,
  .projected 92 90,
  .projected 92 91,
  .projected 92 92,
  .projected 92 93,
  .projected 92 94,
  .projected 92 95,
  .projected 92 96,
  .projected 92 97,
  .projected 92 98,
  .projected 92 99,
  .projected 92 100,
  .projected 92 101,
  .projected 92 102,
  .projected 92 103,
  .projected 92 104,
  .projected 92 105,
  .projected 92 106,
  .projected 92 107,
  .projected 92 108,
  .projected 92 109,
  .projected 92 110,
  .projected 92 111,
  .projected 92 112,
  .projected 92 113,
  .projected 92 114,
  .projected 92 115,
  .projected 92 116,
  .projected 92 117,
  .projected 92 118,
  .projected 92 119,
  .projected 92 120,
  .projected 92 121,
  .projected 92 122,
  .projected 92 123,
  .projected 92 124,
  .projected 92 125,
  .projected 92 126,
  .projected 92 127,
  .projected 93 0,
  .projected 93 1,
  .projected 93 2,
  .projected 93 3,
  .projected 93 4,
  .projected 93 5,
  .projected 93 6,
  .projected 93 7,
  .projected 93 8,
  .projected 93 9,
  .projected 93 10,
  .projected 93 11,
  .projected 93 12,
  .projected 93 13,
  .projected 93 14,
  .projected 93 15,
  .projected 93 16,
  .projected 93 17,
  .projected 93 18,
  .projected 93 19,
  .projected 93 20,
  .projected 93 21,
  .projected 93 22,
  .projected 93 23,
  .projected 93 24,
  .projected 93 25,
  .projected 93 26,
  .projected 93 27,
  .projected 93 28]

def eightModel_11849_11933 : Sat.Fmla := eightRefs_11849_11933.map eightInterpret

theorem eightMap_11849_11933 : eightRefs_11849_11933.map eightInterpret = eightModel_11849_11933 := rfl

theorem eightEq_11849_11933 : eightModel_11849_11933 = ThirteenPhaseSAT.eight_refutation.node_11849_11933 := by
  rfl

def eightRefs_11765_11933 : List (ClauseReference 52) := eightRefs_11765_11849 ++ eightRefs_11849_11933

def eightModel_11765_11933 : Sat.Fmla := eightModel_11765_11849 ++ eightModel_11849_11933

theorem eightMap_11765_11933 : eightRefs_11765_11933.map eightInterpret = eightModel_11765_11933 := by
  change (eightRefs_11765_11849 ++ eightRefs_11849_11933).map eightInterpret = eightModel_11765_11849 ++ eightModel_11849_11933
  rw [List.map_append, eightMap_11765_11849, eightMap_11849_11933]

theorem eightEq_11765_11933 : eightModel_11765_11933 = ThirteenPhaseSAT.eight_refutation.node_11765_11933 := by
  change eightModel_11765_11849 ++ eightModel_11849_11933 =
    ThirteenPhaseSAT.eight_refutation.node_11765_11849 ++
      ThirteenPhaseSAT.eight_refutation.node_11849_11933
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11765_11849 eightEq_11849_11933

def eightRefs_11933_12017 : List (ClauseReference 52) := [
  .projected 93 29,
  .projected 93 30,
  .projected 93 31,
  .projected 93 32,
  .projected 93 33,
  .projected 93 34,
  .projected 93 35,
  .projected 93 36,
  .projected 93 37,
  .projected 93 38,
  .projected 93 39,
  .projected 93 40,
  .projected 93 41,
  .projected 93 42,
  .projected 93 43,
  .projected 93 44,
  .projected 93 45,
  .projected 93 46,
  .projected 93 47,
  .projected 93 48,
  .projected 93 49,
  .projected 93 50,
  .projected 93 51,
  .projected 93 52,
  .projected 93 53,
  .projected 93 54,
  .projected 93 55,
  .projected 93 56,
  .projected 93 57,
  .projected 93 58,
  .projected 93 59,
  .projected 93 60,
  .projected 93 61,
  .projected 93 62,
  .projected 93 63,
  .projected 93 64,
  .projected 93 65,
  .projected 93 66,
  .projected 93 67,
  .projected 93 68,
  .projected 93 69,
  .projected 93 70,
  .projected 93 71,
  .projected 93 72,
  .projected 93 73,
  .projected 93 74,
  .projected 93 75,
  .projected 93 76,
  .projected 93 77,
  .projected 93 78,
  .projected 93 79,
  .projected 93 80,
  .projected 93 81,
  .projected 93 82,
  .projected 93 83,
  .projected 93 84,
  .projected 93 85,
  .projected 93 86,
  .projected 93 87,
  .projected 93 88,
  .projected 93 89,
  .projected 93 90,
  .projected 93 91,
  .projected 93 92,
  .projected 93 93,
  .projected 93 94,
  .projected 93 95,
  .projected 93 96,
  .projected 93 97,
  .projected 93 98,
  .projected 93 99,
  .projected 93 100,
  .projected 93 101,
  .projected 93 102,
  .projected 93 103,
  .projected 93 104,
  .projected 93 105,
  .projected 93 106,
  .projected 93 107,
  .projected 93 108,
  .projected 93 109,
  .projected 93 110,
  .projected 93 111,
  .projected 93 112]

def eightModel_11933_12017 : Sat.Fmla := eightRefs_11933_12017.map eightInterpret

theorem eightMap_11933_12017 : eightRefs_11933_12017.map eightInterpret = eightModel_11933_12017 := rfl

theorem eightEq_11933_12017 : eightModel_11933_12017 = ThirteenPhaseSAT.eight_refutation.node_11933_12017 := by
  rfl

def eightRefs_12017_12101 : List (ClauseReference 52) := [
  .projected 93 113,
  .projected 93 114,
  .projected 93 115,
  .projected 93 116,
  .projected 93 117,
  .projected 93 118,
  .projected 93 119,
  .projected 93 120,
  .projected 93 121,
  .projected 93 122,
  .projected 93 123,
  .projected 93 124,
  .projected 93 125,
  .projected 93 126,
  .projected 93 127,
  .projected 94 0,
  .projected 94 1,
  .projected 94 2,
  .projected 94 3,
  .projected 94 4,
  .projected 94 5,
  .projected 94 6,
  .projected 94 7,
  .projected 94 8,
  .projected 94 9,
  .projected 94 10,
  .projected 94 11,
  .projected 94 12,
  .projected 94 13,
  .projected 94 14,
  .projected 94 15,
  .projected 94 16,
  .projected 94 17,
  .projected 94 18,
  .projected 94 19,
  .projected 94 20,
  .projected 94 21,
  .projected 94 22,
  .projected 94 23,
  .projected 94 24,
  .projected 94 25,
  .projected 94 26,
  .projected 94 27,
  .projected 94 28,
  .projected 94 29,
  .projected 94 30,
  .projected 94 31,
  .projected 94 32,
  .projected 94 33,
  .projected 94 34,
  .projected 94 35,
  .projected 94 36,
  .projected 94 37,
  .projected 94 38,
  .projected 94 39,
  .projected 94 40,
  .projected 94 41,
  .projected 94 42,
  .projected 94 43,
  .projected 94 44,
  .projected 94 45,
  .projected 94 46,
  .projected 94 47,
  .projected 94 48,
  .projected 94 49,
  .projected 94 50,
  .projected 94 51,
  .projected 94 52,
  .projected 94 53,
  .projected 94 54,
  .projected 94 55,
  .projected 94 56,
  .projected 94 57,
  .projected 94 58,
  .projected 94 59,
  .projected 94 60,
  .projected 94 61,
  .projected 94 62,
  .projected 94 63,
  .projected 94 64,
  .projected 94 65,
  .projected 94 66,
  .projected 94 67,
  .projected 94 68]

def eightModel_12017_12101 : Sat.Fmla := eightRefs_12017_12101.map eightInterpret

theorem eightMap_12017_12101 : eightRefs_12017_12101.map eightInterpret = eightModel_12017_12101 := rfl

theorem eightEq_12017_12101 : eightModel_12017_12101 = ThirteenPhaseSAT.eight_refutation.node_12017_12101 := by
  rfl

def eightRefs_11933_12101 : List (ClauseReference 52) := eightRefs_11933_12017 ++ eightRefs_12017_12101

def eightModel_11933_12101 : Sat.Fmla := eightModel_11933_12017 ++ eightModel_12017_12101

theorem eightMap_11933_12101 : eightRefs_11933_12101.map eightInterpret = eightModel_11933_12101 := by
  change (eightRefs_11933_12017 ++ eightRefs_12017_12101).map eightInterpret = eightModel_11933_12017 ++ eightModel_12017_12101
  rw [List.map_append, eightMap_11933_12017, eightMap_12017_12101]

theorem eightEq_11933_12101 : eightModel_11933_12101 = ThirteenPhaseSAT.eight_refutation.node_11933_12101 := by
  change eightModel_11933_12017 ++ eightModel_12017_12101 =
    ThirteenPhaseSAT.eight_refutation.node_11933_12017 ++
      ThirteenPhaseSAT.eight_refutation.node_12017_12101
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11933_12017 eightEq_12017_12101

def eightRefs_11765_12101 : List (ClauseReference 52) := eightRefs_11765_11933 ++ eightRefs_11933_12101

def eightModel_11765_12101 : Sat.Fmla := eightModel_11765_11933 ++ eightModel_11933_12101

theorem eightMap_11765_12101 : eightRefs_11765_12101.map eightInterpret = eightModel_11765_12101 := by
  change (eightRefs_11765_11933 ++ eightRefs_11933_12101).map eightInterpret = eightModel_11765_11933 ++ eightModel_11933_12101
  rw [List.map_append, eightMap_11765_11933, eightMap_11933_12101]

theorem eightEq_11765_12101 : eightModel_11765_12101 = ThirteenPhaseSAT.eight_refutation.node_11765_12101 := by
  change eightModel_11765_11933 ++ eightModel_11933_12101 =
    ThirteenPhaseSAT.eight_refutation.node_11765_11933 ++
      ThirteenPhaseSAT.eight_refutation.node_11933_12101
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11765_11933 eightEq_11933_12101

def eightRefs_11429_12101 : List (ClauseReference 52) := eightRefs_11429_11765 ++ eightRefs_11765_12101

def eightModel_11429_12101 : Sat.Fmla := eightModel_11429_11765 ++ eightModel_11765_12101

theorem eightMap_11429_12101 : eightRefs_11429_12101.map eightInterpret = eightModel_11429_12101 := by
  change (eightRefs_11429_11765 ++ eightRefs_11765_12101).map eightInterpret = eightModel_11429_11765 ++ eightModel_11765_12101
  rw [List.map_append, eightMap_11429_11765, eightMap_11765_12101]

theorem eightEq_11429_12101 : eightModel_11429_12101 = ThirteenPhaseSAT.eight_refutation.node_11429_12101 := by
  change eightModel_11429_11765 ++ eightModel_11765_12101 =
    ThirteenPhaseSAT.eight_refutation.node_11429_11765 ++
      ThirteenPhaseSAT.eight_refutation.node_11765_12101
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_11429_11765 eightEq_11765_12101

def eightRefs_10757_12101 : List (ClauseReference 52) := eightRefs_10757_11429 ++ eightRefs_11429_12101

def eightModel_10757_12101 : Sat.Fmla := eightModel_10757_11429 ++ eightModel_11429_12101

theorem eightMap_10757_12101 : eightRefs_10757_12101.map eightInterpret = eightModel_10757_12101 := by
  change (eightRefs_10757_11429 ++ eightRefs_11429_12101).map eightInterpret = eightModel_10757_11429 ++ eightModel_11429_12101
  rw [List.map_append, eightMap_10757_11429, eightMap_11429_12101]

theorem eightEq_10757_12101 : eightModel_10757_12101 = ThirteenPhaseSAT.eight_refutation.node_10757_12101 := by
  change eightModel_10757_11429 ++ eightModel_11429_12101 =
    ThirteenPhaseSAT.eight_refutation.node_10757_11429 ++
      ThirteenPhaseSAT.eight_refutation.node_11429_12101
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10757_11429 eightEq_11429_12101

def eightRefs_12101_12185 : List (ClauseReference 52) := [
  .projected 94 69,
  .projected 94 70,
  .projected 94 71,
  .projected 94 72,
  .projected 94 73,
  .projected 94 74,
  .projected 94 75,
  .projected 94 76,
  .projected 94 77,
  .projected 94 78,
  .projected 94 79,
  .projected 94 80,
  .projected 94 81,
  .projected 94 82,
  .projected 94 83,
  .projected 94 84,
  .projected 94 85,
  .projected 94 86,
  .projected 94 87,
  .projected 94 88,
  .projected 94 89,
  .projected 94 90,
  .projected 94 91,
  .projected 94 92,
  .projected 94 93,
  .projected 94 94,
  .projected 94 95,
  .projected 94 96,
  .projected 94 97,
  .projected 94 98,
  .projected 94 99,
  .projected 94 100,
  .projected 94 101,
  .projected 94 102,
  .projected 94 103,
  .projected 94 104,
  .projected 94 105,
  .projected 94 106,
  .projected 94 107,
  .projected 94 108,
  .projected 94 109,
  .projected 94 110,
  .projected 94 111,
  .projected 94 112,
  .projected 94 113,
  .projected 94 114,
  .projected 94 115,
  .projected 94 116,
  .projected 94 117,
  .projected 94 118,
  .projected 94 119,
  .projected 94 120,
  .projected 94 121,
  .projected 94 122,
  .projected 94 123,
  .projected 94 124,
  .projected 94 125,
  .projected 94 126,
  .projected 94 127,
  .projected 95 0,
  .projected 95 1,
  .projected 95 2,
  .projected 95 3,
  .projected 95 4,
  .projected 95 5,
  .projected 95 6,
  .projected 95 7,
  .projected 95 8,
  .projected 95 9,
  .projected 95 10,
  .projected 95 11,
  .projected 95 12,
  .projected 95 13,
  .projected 95 14,
  .projected 95 15,
  .projected 95 16,
  .projected 95 17,
  .projected 95 18,
  .projected 95 19,
  .projected 95 20,
  .projected 95 21,
  .projected 95 22,
  .projected 95 23,
  .projected 95 24]

def eightModel_12101_12185 : Sat.Fmla := eightRefs_12101_12185.map eightInterpret

theorem eightMap_12101_12185 : eightRefs_12101_12185.map eightInterpret = eightModel_12101_12185 := rfl

theorem eightEq_12101_12185 : eightModel_12101_12185 = ThirteenPhaseSAT.eight_refutation.node_12101_12185 := by
  rfl

def eightRefs_12185_12269 : List (ClauseReference 52) := [
  .projected 95 25,
  .projected 95 26,
  .projected 95 27,
  .projected 95 28,
  .projected 95 29,
  .projected 95 30,
  .projected 95 31,
  .projected 95 32,
  .projected 95 33,
  .projected 95 34,
  .projected 95 35,
  .projected 95 36,
  .projected 95 37,
  .projected 95 38,
  .projected 95 39,
  .projected 95 40,
  .projected 95 41,
  .projected 95 42,
  .projected 95 43,
  .projected 95 44,
  .projected 95 45,
  .projected 95 46,
  .projected 95 47,
  .projected 95 48,
  .projected 95 49,
  .projected 95 50,
  .projected 95 51,
  .projected 95 52,
  .projected 95 53,
  .projected 95 54,
  .projected 95 55,
  .projected 95 56,
  .projected 95 57,
  .projected 95 58,
  .projected 95 59,
  .projected 95 60,
  .projected 95 61,
  .projected 95 62,
  .projected 95 63,
  .projected 95 64,
  .projected 95 65,
  .projected 95 66,
  .projected 95 67,
  .projected 95 68,
  .projected 95 69,
  .projected 95 70,
  .projected 95 71,
  .projected 95 72,
  .projected 95 73,
  .projected 95 74,
  .projected 95 75,
  .projected 95 76,
  .projected 95 77,
  .projected 95 78,
  .projected 95 79,
  .projected 95 80,
  .projected 95 81,
  .projected 95 82,
  .projected 95 83,
  .projected 95 84,
  .projected 95 85,
  .projected 95 86,
  .projected 95 87,
  .projected 95 88,
  .projected 95 89,
  .projected 95 90,
  .projected 95 91,
  .projected 95 92,
  .projected 95 93,
  .projected 95 94,
  .projected 95 95,
  .projected 95 96,
  .projected 95 97,
  .projected 95 98,
  .projected 95 99,
  .projected 95 100,
  .projected 95 101,
  .projected 95 102,
  .projected 95 103,
  .projected 95 104,
  .projected 95 105,
  .projected 95 106,
  .projected 95 107,
  .projected 95 108]

def eightModel_12185_12269 : Sat.Fmla := eightRefs_12185_12269.map eightInterpret

theorem eightMap_12185_12269 : eightRefs_12185_12269.map eightInterpret = eightModel_12185_12269 := rfl

theorem eightEq_12185_12269 : eightModel_12185_12269 = ThirteenPhaseSAT.eight_refutation.node_12185_12269 := by
  rfl

def eightRefs_12101_12269 : List (ClauseReference 52) := eightRefs_12101_12185 ++ eightRefs_12185_12269

def eightModel_12101_12269 : Sat.Fmla := eightModel_12101_12185 ++ eightModel_12185_12269

theorem eightMap_12101_12269 : eightRefs_12101_12269.map eightInterpret = eightModel_12101_12269 := by
  change (eightRefs_12101_12185 ++ eightRefs_12185_12269).map eightInterpret = eightModel_12101_12185 ++ eightModel_12185_12269
  rw [List.map_append, eightMap_12101_12185, eightMap_12185_12269]

theorem eightEq_12101_12269 : eightModel_12101_12269 = ThirteenPhaseSAT.eight_refutation.node_12101_12269 := by
  change eightModel_12101_12185 ++ eightModel_12185_12269 =
    ThirteenPhaseSAT.eight_refutation.node_12101_12185 ++
      ThirteenPhaseSAT.eight_refutation.node_12185_12269
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12101_12185 eightEq_12185_12269

def eightRefs_12269_12353 : List (ClauseReference 52) := [
  .projected 95 109,
  .projected 95 110,
  .projected 95 111,
  .projected 95 112,
  .projected 95 113,
  .projected 95 114,
  .projected 95 115,
  .projected 95 116,
  .projected 95 117,
  .projected 95 118,
  .projected 95 119,
  .projected 95 120,
  .projected 95 121,
  .projected 95 122,
  .projected 95 123,
  .projected 95 124,
  .projected 95 125,
  .projected 95 126,
  .projected 95 127,
  .projected 96 0,
  .projected 96 1,
  .projected 96 2,
  .projected 96 3,
  .projected 96 4,
  .projected 96 5,
  .projected 96 6,
  .projected 96 7,
  .projected 96 8,
  .projected 96 9,
  .projected 96 10,
  .projected 96 11,
  .projected 96 12,
  .projected 96 13,
  .projected 96 14,
  .projected 96 15,
  .projected 96 16,
  .projected 96 17,
  .projected 96 18,
  .projected 96 19,
  .projected 96 20,
  .projected 96 21,
  .projected 96 22,
  .projected 96 23,
  .projected 96 24,
  .projected 96 25,
  .projected 96 26,
  .projected 96 27,
  .projected 96 28,
  .projected 96 29,
  .projected 96 30,
  .projected 96 31,
  .projected 96 32,
  .projected 96 33,
  .projected 96 34,
  .projected 96 35,
  .projected 96 36,
  .projected 96 37,
  .projected 96 38,
  .projected 96 39,
  .projected 96 40,
  .projected 96 41,
  .projected 96 42,
  .projected 96 43,
  .projected 96 44,
  .projected 96 45,
  .projected 96 46,
  .projected 96 47,
  .projected 96 48,
  .projected 96 49,
  .projected 96 50,
  .projected 96 51,
  .projected 96 52,
  .projected 96 53,
  .projected 96 54,
  .projected 96 55,
  .projected 96 56,
  .projected 96 57,
  .projected 96 58,
  .projected 96 59,
  .projected 96 60,
  .projected 96 61,
  .projected 96 62,
  .projected 96 63,
  .projected 96 64]

def eightModel_12269_12353 : Sat.Fmla := eightRefs_12269_12353.map eightInterpret

theorem eightMap_12269_12353 : eightRefs_12269_12353.map eightInterpret = eightModel_12269_12353 := rfl

theorem eightEq_12269_12353 : eightModel_12269_12353 = ThirteenPhaseSAT.eight_refutation.node_12269_12353 := by
  rfl

def eightRefs_12353_12437 : List (ClauseReference 52) := [
  .projected 96 65,
  .projected 96 66,
  .projected 96 67,
  .projected 96 68,
  .projected 96 69,
  .projected 96 70,
  .projected 96 71,
  .projected 96 72,
  .projected 96 73,
  .projected 96 74,
  .projected 96 75,
  .projected 96 76,
  .projected 96 77,
  .projected 96 78,
  .projected 96 79,
  .projected 96 80,
  .projected 96 81,
  .projected 96 82,
  .projected 96 83,
  .projected 96 84,
  .projected 96 85,
  .projected 96 86,
  .projected 96 87,
  .projected 96 88,
  .projected 96 89,
  .projected 96 90,
  .projected 96 91,
  .projected 96 92,
  .projected 96 93,
  .projected 96 94,
  .projected 96 95,
  .projected 96 96,
  .projected 96 97,
  .projected 96 98,
  .projected 96 99,
  .projected 96 100,
  .projected 96 101,
  .projected 96 102,
  .projected 96 103,
  .projected 96 104,
  .projected 96 105,
  .projected 96 106,
  .projected 96 107,
  .projected 96 108,
  .projected 96 109,
  .projected 96 110,
  .projected 96 111,
  .projected 96 112,
  .projected 96 113,
  .projected 96 114,
  .projected 96 115,
  .projected 96 116,
  .projected 96 117,
  .projected 96 118,
  .projected 96 119,
  .projected 96 120,
  .projected 96 121,
  .projected 96 122,
  .projected 96 123,
  .projected 96 124,
  .projected 96 125,
  .projected 96 126,
  .projected 96 127,
  .projected 97 0,
  .projected 97 1,
  .projected 97 2,
  .projected 97 3,
  .projected 97 4,
  .projected 97 5,
  .projected 97 6,
  .projected 97 7,
  .projected 97 8,
  .projected 97 9,
  .projected 97 10,
  .projected 97 11,
  .projected 97 12,
  .projected 97 13,
  .projected 97 14,
  .projected 97 15,
  .projected 97 16,
  .projected 97 17,
  .projected 97 18,
  .projected 97 19,
  .projected 97 20]

def eightModel_12353_12437 : Sat.Fmla := eightRefs_12353_12437.map eightInterpret

theorem eightMap_12353_12437 : eightRefs_12353_12437.map eightInterpret = eightModel_12353_12437 := rfl

theorem eightEq_12353_12437 : eightModel_12353_12437 = ThirteenPhaseSAT.eight_refutation.node_12353_12437 := by
  rfl

def eightRefs_12269_12437 : List (ClauseReference 52) := eightRefs_12269_12353 ++ eightRefs_12353_12437

def eightModel_12269_12437 : Sat.Fmla := eightModel_12269_12353 ++ eightModel_12353_12437

theorem eightMap_12269_12437 : eightRefs_12269_12437.map eightInterpret = eightModel_12269_12437 := by
  change (eightRefs_12269_12353 ++ eightRefs_12353_12437).map eightInterpret = eightModel_12269_12353 ++ eightModel_12353_12437
  rw [List.map_append, eightMap_12269_12353, eightMap_12353_12437]

theorem eightEq_12269_12437 : eightModel_12269_12437 = ThirteenPhaseSAT.eight_refutation.node_12269_12437 := by
  change eightModel_12269_12353 ++ eightModel_12353_12437 =
    ThirteenPhaseSAT.eight_refutation.node_12269_12353 ++
      ThirteenPhaseSAT.eight_refutation.node_12353_12437
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12269_12353 eightEq_12353_12437

def eightRefs_12101_12437 : List (ClauseReference 52) := eightRefs_12101_12269 ++ eightRefs_12269_12437

def eightModel_12101_12437 : Sat.Fmla := eightModel_12101_12269 ++ eightModel_12269_12437

theorem eightMap_12101_12437 : eightRefs_12101_12437.map eightInterpret = eightModel_12101_12437 := by
  change (eightRefs_12101_12269 ++ eightRefs_12269_12437).map eightInterpret = eightModel_12101_12269 ++ eightModel_12269_12437
  rw [List.map_append, eightMap_12101_12269, eightMap_12269_12437]

theorem eightEq_12101_12437 : eightModel_12101_12437 = ThirteenPhaseSAT.eight_refutation.node_12101_12437 := by
  change eightModel_12101_12269 ++ eightModel_12269_12437 =
    ThirteenPhaseSAT.eight_refutation.node_12101_12269 ++
      ThirteenPhaseSAT.eight_refutation.node_12269_12437
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12101_12269 eightEq_12269_12437

def eightRefs_12437_12521 : List (ClauseReference 52) := [
  .projected 97 21,
  .projected 97 22,
  .projected 97 23,
  .projected 97 24,
  .projected 97 25,
  .projected 97 26,
  .projected 97 27,
  .projected 97 28,
  .projected 97 29,
  .projected 97 30,
  .projected 97 31,
  .projected 97 32,
  .projected 97 33,
  .projected 97 34,
  .projected 97 35,
  .projected 97 36,
  .projected 97 37,
  .projected 97 38,
  .projected 97 39,
  .projected 97 40,
  .projected 97 41,
  .projected 97 42,
  .projected 97 43,
  .projected 97 44,
  .projected 97 45,
  .projected 97 46,
  .projected 97 47,
  .projected 97 48,
  .projected 97 49,
  .projected 97 50,
  .projected 97 51,
  .projected 97 52,
  .projected 97 53,
  .projected 97 54,
  .projected 97 55,
  .projected 97 56,
  .projected 97 57,
  .projected 97 58,
  .projected 97 59,
  .projected 97 60,
  .projected 97 61,
  .projected 97 62,
  .projected 97 63,
  .projected 97 64,
  .projected 97 65,
  .projected 97 66,
  .projected 97 67,
  .projected 97 68,
  .projected 97 69,
  .projected 97 70,
  .projected 97 71,
  .projected 97 72,
  .projected 97 73,
  .projected 97 74,
  .projected 97 75,
  .projected 97 76,
  .projected 97 77,
  .projected 97 78,
  .projected 97 79,
  .projected 97 80,
  .projected 97 81,
  .projected 97 82,
  .projected 97 83,
  .projected 97 84,
  .projected 97 85,
  .projected 97 86,
  .projected 97 87,
  .projected 97 88,
  .projected 97 89,
  .projected 97 90,
  .projected 97 91,
  .projected 97 92,
  .projected 97 93,
  .projected 97 94,
  .projected 97 95,
  .projected 97 96,
  .projected 97 97,
  .projected 97 98,
  .projected 97 99,
  .projected 97 100,
  .projected 97 101,
  .projected 97 102,
  .projected 97 103,
  .projected 97 104]

def eightModel_12437_12521 : Sat.Fmla := eightRefs_12437_12521.map eightInterpret

theorem eightMap_12437_12521 : eightRefs_12437_12521.map eightInterpret = eightModel_12437_12521 := rfl

theorem eightEq_12437_12521 : eightModel_12437_12521 = ThirteenPhaseSAT.eight_refutation.node_12437_12521 := by
  rfl

def eightRefs_12521_12605 : List (ClauseReference 52) := [
  .projected 97 105,
  .projected 97 106,
  .projected 97 107,
  .projected 97 108,
  .projected 97 109,
  .projected 97 110,
  .projected 97 111,
  .projected 97 112,
  .projected 97 113,
  .projected 97 114,
  .projected 97 115,
  .projected 97 116,
  .projected 97 117,
  .projected 97 118,
  .projected 97 119,
  .projected 97 120,
  .projected 97 121,
  .projected 97 122,
  .projected 97 123,
  .projected 97 124,
  .projected 97 125,
  .projected 97 126,
  .projected 97 127,
  .projected 98 0,
  .projected 98 1,
  .projected 98 2,
  .projected 98 3,
  .projected 98 4,
  .projected 98 5,
  .projected 98 6,
  .projected 98 7,
  .projected 98 8,
  .projected 98 9,
  .projected 98 10,
  .projected 98 11,
  .projected 98 12,
  .projected 98 13,
  .projected 98 14,
  .projected 98 15,
  .projected 98 16,
  .projected 98 17,
  .projected 98 18,
  .projected 98 19,
  .projected 98 20,
  .projected 98 21,
  .projected 98 22,
  .projected 98 23,
  .projected 98 24,
  .projected 98 25,
  .projected 98 26,
  .projected 98 27,
  .projected 98 28,
  .projected 98 29,
  .projected 98 30,
  .projected 98 31,
  .projected 98 32,
  .projected 98 33,
  .projected 98 34,
  .projected 98 35,
  .projected 98 36,
  .projected 98 37,
  .projected 98 38,
  .projected 98 39,
  .projected 98 40,
  .projected 98 41,
  .projected 98 42,
  .projected 98 43,
  .projected 98 44,
  .projected 98 45,
  .projected 98 46,
  .projected 98 47,
  .projected 98 48,
  .projected 98 49,
  .projected 98 50,
  .projected 98 51,
  .projected 98 52,
  .projected 98 53,
  .projected 98 54,
  .projected 98 55,
  .projected 98 56,
  .projected 98 57,
  .projected 98 58,
  .projected 98 59,
  .projected 98 60]

def eightModel_12521_12605 : Sat.Fmla := eightRefs_12521_12605.map eightInterpret

theorem eightMap_12521_12605 : eightRefs_12521_12605.map eightInterpret = eightModel_12521_12605 := rfl

theorem eightEq_12521_12605 : eightModel_12521_12605 = ThirteenPhaseSAT.eight_refutation.node_12521_12605 := by
  rfl

def eightRefs_12437_12605 : List (ClauseReference 52) := eightRefs_12437_12521 ++ eightRefs_12521_12605

def eightModel_12437_12605 : Sat.Fmla := eightModel_12437_12521 ++ eightModel_12521_12605

theorem eightMap_12437_12605 : eightRefs_12437_12605.map eightInterpret = eightModel_12437_12605 := by
  change (eightRefs_12437_12521 ++ eightRefs_12521_12605).map eightInterpret = eightModel_12437_12521 ++ eightModel_12521_12605
  rw [List.map_append, eightMap_12437_12521, eightMap_12521_12605]

theorem eightEq_12437_12605 : eightModel_12437_12605 = ThirteenPhaseSAT.eight_refutation.node_12437_12605 := by
  change eightModel_12437_12521 ++ eightModel_12521_12605 =
    ThirteenPhaseSAT.eight_refutation.node_12437_12521 ++
      ThirteenPhaseSAT.eight_refutation.node_12521_12605
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12437_12521 eightEq_12521_12605

def eightRefs_12605_12689 : List (ClauseReference 52) := [
  .projected 98 61,
  .projected 98 62,
  .projected 98 63,
  .projected 98 64,
  .projected 98 65,
  .projected 98 66,
  .projected 98 67,
  .projected 98 68,
  .projected 98 69,
  .projected 98 70,
  .projected 98 71,
  .projected 98 72,
  .projected 98 73,
  .projected 98 74,
  .projected 98 75,
  .projected 98 76,
  .projected 98 77,
  .projected 98 78,
  .projected 98 79,
  .projected 98 80,
  .projected 98 81,
  .projected 98 82,
  .projected 98 83,
  .projected 98 84,
  .projected 98 85,
  .projected 98 86,
  .projected 98 87,
  .projected 98 88,
  .projected 98 89,
  .projected 98 90,
  .projected 98 91,
  .projected 98 92,
  .projected 98 93,
  .projected 98 94,
  .projected 98 95,
  .projected 98 96,
  .projected 98 97,
  .projected 98 98,
  .projected 98 99,
  .projected 98 100,
  .projected 98 101,
  .projected 98 102,
  .projected 98 103,
  .projected 98 104,
  .projected 98 105,
  .projected 98 106,
  .projected 98 107,
  .projected 98 108,
  .projected 98 109,
  .projected 98 110,
  .projected 98 111,
  .projected 98 112,
  .projected 98 113,
  .projected 98 114,
  .projected 98 115,
  .projected 98 116,
  .projected 98 117,
  .projected 98 118,
  .projected 98 119,
  .projected 98 120,
  .projected 98 121,
  .projected 98 122,
  .projected 98 123,
  .projected 98 124,
  .projected 98 125,
  .projected 98 126,
  .projected 98 127,
  .projected 99 0,
  .projected 99 1,
  .projected 99 2,
  .projected 99 3,
  .projected 99 4,
  .projected 99 5,
  .projected 99 6,
  .projected 99 7,
  .projected 99 8,
  .projected 99 9,
  .projected 99 10,
  .projected 99 11,
  .projected 99 12,
  .projected 99 13,
  .projected 99 14,
  .projected 99 15,
  .projected 99 16]

def eightModel_12605_12689 : Sat.Fmla := eightRefs_12605_12689.map eightInterpret

theorem eightMap_12605_12689 : eightRefs_12605_12689.map eightInterpret = eightModel_12605_12689 := rfl

theorem eightEq_12605_12689 : eightModel_12605_12689 = ThirteenPhaseSAT.eight_refutation.node_12605_12689 := by
  rfl

def eightRefs_12689_12773 : List (ClauseReference 52) := [
  .projected 99 17,
  .projected 99 18,
  .projected 99 19,
  .projected 99 20,
  .projected 99 21,
  .projected 99 22,
  .projected 99 23,
  .projected 99 24,
  .projected 99 25,
  .projected 99 26,
  .projected 99 27,
  .projected 99 28,
  .projected 99 29,
  .projected 99 30,
  .projected 99 31,
  .projected 99 32,
  .projected 99 33,
  .projected 99 34,
  .projected 99 35,
  .projected 99 36,
  .projected 99 37,
  .projected 99 38,
  .projected 99 39,
  .projected 99 40,
  .projected 99 41,
  .projected 99 42,
  .projected 99 43,
  .projected 99 44,
  .projected 99 45,
  .projected 99 46,
  .projected 99 47,
  .projected 99 48,
  .projected 99 49,
  .projected 99 50,
  .projected 99 51,
  .projected 99 52,
  .projected 99 53,
  .projected 99 54,
  .projected 99 55,
  .projected 99 56,
  .projected 99 57,
  .projected 99 58,
  .projected 99 59,
  .projected 99 60,
  .projected 99 61,
  .projected 99 62,
  .projected 99 63,
  .projected 99 64,
  .projected 99 65,
  .projected 99 66,
  .projected 99 67,
  .projected 99 68,
  .projected 99 69,
  .projected 99 70,
  .projected 99 71,
  .projected 99 72,
  .projected 99 73,
  .projected 99 74,
  .projected 99 75,
  .projected 99 76,
  .projected 99 77,
  .projected 99 78,
  .projected 99 79,
  .projected 99 80,
  .projected 99 81,
  .projected 99 82,
  .projected 99 83,
  .projected 99 84,
  .projected 99 85,
  .projected 99 86,
  .projected 99 87,
  .projected 99 88,
  .projected 99 89,
  .projected 99 90,
  .projected 99 91,
  .projected 99 92,
  .projected 99 93,
  .projected 99 94,
  .projected 99 95,
  .projected 99 96,
  .projected 99 97,
  .projected 99 98,
  .projected 99 99,
  .projected 99 100]

def eightModel_12689_12773 : Sat.Fmla := eightRefs_12689_12773.map eightInterpret

theorem eightMap_12689_12773 : eightRefs_12689_12773.map eightInterpret = eightModel_12689_12773 := rfl

theorem eightEq_12689_12773 : eightModel_12689_12773 = ThirteenPhaseSAT.eight_refutation.node_12689_12773 := by
  rfl

def eightRefs_12605_12773 : List (ClauseReference 52) := eightRefs_12605_12689 ++ eightRefs_12689_12773

def eightModel_12605_12773 : Sat.Fmla := eightModel_12605_12689 ++ eightModel_12689_12773

theorem eightMap_12605_12773 : eightRefs_12605_12773.map eightInterpret = eightModel_12605_12773 := by
  change (eightRefs_12605_12689 ++ eightRefs_12689_12773).map eightInterpret = eightModel_12605_12689 ++ eightModel_12689_12773
  rw [List.map_append, eightMap_12605_12689, eightMap_12689_12773]

theorem eightEq_12605_12773 : eightModel_12605_12773 = ThirteenPhaseSAT.eight_refutation.node_12605_12773 := by
  change eightModel_12605_12689 ++ eightModel_12689_12773 =
    ThirteenPhaseSAT.eight_refutation.node_12605_12689 ++
      ThirteenPhaseSAT.eight_refutation.node_12689_12773
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12605_12689 eightEq_12689_12773

def eightRefs_12437_12773 : List (ClauseReference 52) := eightRefs_12437_12605 ++ eightRefs_12605_12773

def eightModel_12437_12773 : Sat.Fmla := eightModel_12437_12605 ++ eightModel_12605_12773

theorem eightMap_12437_12773 : eightRefs_12437_12773.map eightInterpret = eightModel_12437_12773 := by
  change (eightRefs_12437_12605 ++ eightRefs_12605_12773).map eightInterpret = eightModel_12437_12605 ++ eightModel_12605_12773
  rw [List.map_append, eightMap_12437_12605, eightMap_12605_12773]

theorem eightEq_12437_12773 : eightModel_12437_12773 = ThirteenPhaseSAT.eight_refutation.node_12437_12773 := by
  change eightModel_12437_12605 ++ eightModel_12605_12773 =
    ThirteenPhaseSAT.eight_refutation.node_12437_12605 ++
      ThirteenPhaseSAT.eight_refutation.node_12605_12773
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12437_12605 eightEq_12605_12773

def eightRefs_12101_12773 : List (ClauseReference 52) := eightRefs_12101_12437 ++ eightRefs_12437_12773

def eightModel_12101_12773 : Sat.Fmla := eightModel_12101_12437 ++ eightModel_12437_12773

theorem eightMap_12101_12773 : eightRefs_12101_12773.map eightInterpret = eightModel_12101_12773 := by
  change (eightRefs_12101_12437 ++ eightRefs_12437_12773).map eightInterpret = eightModel_12101_12437 ++ eightModel_12437_12773
  rw [List.map_append, eightMap_12101_12437, eightMap_12437_12773]

theorem eightEq_12101_12773 : eightModel_12101_12773 = ThirteenPhaseSAT.eight_refutation.node_12101_12773 := by
  change eightModel_12101_12437 ++ eightModel_12437_12773 =
    ThirteenPhaseSAT.eight_refutation.node_12101_12437 ++
      ThirteenPhaseSAT.eight_refutation.node_12437_12773
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12101_12437 eightEq_12437_12773

def eightRefs_12773_12857 : List (ClauseReference 52) := [
  .projected 99 101,
  .projected 99 102,
  .projected 99 103,
  .projected 99 104,
  .projected 99 105,
  .projected 99 106,
  .projected 99 107,
  .projected 99 108,
  .projected 99 109,
  .projected 99 110,
  .projected 99 111,
  .projected 99 112,
  .projected 99 113,
  .projected 99 114,
  .projected 99 115,
  .projected 99 116,
  .projected 99 117,
  .projected 99 118,
  .projected 99 119,
  .projected 99 120,
  .projected 99 121,
  .projected 99 122,
  .projected 99 123,
  .projected 99 124,
  .projected 99 125,
  .projected 99 126,
  .projected 99 127,
  .projected 100 0,
  .projected 100 1,
  .projected 100 2,
  .projected 100 3,
  .projected 100 4,
  .projected 100 5,
  .projected 100 6,
  .projected 100 7,
  .projected 100 8,
  .projected 100 9,
  .projected 100 10,
  .projected 100 11,
  .projected 100 12,
  .projected 100 13,
  .projected 100 14,
  .projected 100 15,
  .projected 100 16,
  .projected 100 17,
  .projected 100 18,
  .projected 100 19,
  .projected 100 20,
  .projected 100 21,
  .projected 100 22,
  .projected 100 23,
  .projected 100 24,
  .projected 100 25,
  .projected 100 26,
  .projected 100 27,
  .projected 100 28,
  .projected 100 29,
  .projected 100 30,
  .projected 100 31,
  .projected 100 32,
  .projected 100 33,
  .projected 100 34,
  .projected 100 35,
  .projected 100 36,
  .projected 100 37,
  .projected 100 38,
  .projected 100 39,
  .projected 100 40,
  .projected 100 41,
  .projected 100 42,
  .projected 100 43,
  .projected 100 44,
  .projected 100 45,
  .projected 100 46,
  .projected 100 47,
  .projected 100 48,
  .projected 100 49,
  .projected 100 50,
  .projected 100 51,
  .projected 100 52,
  .projected 100 53,
  .projected 100 54,
  .projected 100 55,
  .projected 100 56]

def eightModel_12773_12857 : Sat.Fmla := eightRefs_12773_12857.map eightInterpret

theorem eightMap_12773_12857 : eightRefs_12773_12857.map eightInterpret = eightModel_12773_12857 := rfl

theorem eightEq_12773_12857 : eightModel_12773_12857 = ThirteenPhaseSAT.eight_refutation.node_12773_12857 := by
  rfl

def eightRefs_12857_12941 : List (ClauseReference 52) := [
  .projected 100 57,
  .projected 100 58,
  .projected 100 59,
  .projected 100 60,
  .projected 100 61,
  .projected 100 62,
  .projected 100 63,
  .projected 100 64,
  .projected 100 65,
  .projected 100 66,
  .projected 100 67,
  .projected 100 68,
  .projected 100 69,
  .projected 100 70,
  .projected 100 71,
  .projected 100 72,
  .projected 100 73,
  .projected 100 74,
  .projected 100 75,
  .projected 100 76,
  .projected 100 77,
  .projected 100 78,
  .projected 100 79,
  .projected 100 80,
  .projected 100 81,
  .projected 100 82,
  .projected 100 83,
  .projected 100 84,
  .projected 100 85,
  .projected 100 86,
  .projected 100 87,
  .projected 100 88,
  .projected 100 89,
  .projected 100 90,
  .projected 100 91,
  .projected 100 92,
  .projected 100 93,
  .projected 100 94,
  .projected 100 95,
  .projected 100 96,
  .projected 100 97,
  .projected 100 98,
  .projected 100 99,
  .projected 100 100,
  .projected 100 101,
  .projected 100 102,
  .projected 100 103,
  .projected 100 104,
  .projected 100 105,
  .projected 100 106,
  .projected 100 107,
  .projected 100 108,
  .projected 100 109,
  .projected 100 110,
  .projected 100 111,
  .projected 100 112,
  .projected 100 113,
  .projected 100 114,
  .projected 100 115,
  .projected 100 116,
  .projected 100 117,
  .projected 100 118,
  .projected 100 119,
  .projected 100 120,
  .projected 100 121,
  .projected 100 122,
  .projected 100 123,
  .projected 100 124,
  .projected 100 125,
  .projected 100 126,
  .projected 100 127,
  .projected 101 0,
  .projected 101 1,
  .projected 101 2,
  .projected 101 3,
  .projected 101 4,
  .projected 101 5,
  .projected 101 6,
  .projected 101 7,
  .projected 101 8,
  .projected 101 9,
  .projected 101 10,
  .projected 101 11,
  .projected 101 12]

def eightModel_12857_12941 : Sat.Fmla := eightRefs_12857_12941.map eightInterpret

theorem eightMap_12857_12941 : eightRefs_12857_12941.map eightInterpret = eightModel_12857_12941 := rfl

theorem eightEq_12857_12941 : eightModel_12857_12941 = ThirteenPhaseSAT.eight_refutation.node_12857_12941 := by
  rfl

def eightRefs_12773_12941 : List (ClauseReference 52) := eightRefs_12773_12857 ++ eightRefs_12857_12941

def eightModel_12773_12941 : Sat.Fmla := eightModel_12773_12857 ++ eightModel_12857_12941

theorem eightMap_12773_12941 : eightRefs_12773_12941.map eightInterpret = eightModel_12773_12941 := by
  change (eightRefs_12773_12857 ++ eightRefs_12857_12941).map eightInterpret = eightModel_12773_12857 ++ eightModel_12857_12941
  rw [List.map_append, eightMap_12773_12857, eightMap_12857_12941]

theorem eightEq_12773_12941 : eightModel_12773_12941 = ThirteenPhaseSAT.eight_refutation.node_12773_12941 := by
  change eightModel_12773_12857 ++ eightModel_12857_12941 =
    ThirteenPhaseSAT.eight_refutation.node_12773_12857 ++
      ThirteenPhaseSAT.eight_refutation.node_12857_12941
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12773_12857 eightEq_12857_12941

def eightRefs_12941_13025 : List (ClauseReference 52) := [
  .projected 101 13,
  .projected 101 14,
  .projected 101 15,
  .projected 101 16,
  .projected 101 17,
  .projected 101 18,
  .projected 101 19,
  .projected 101 20,
  .projected 101 21,
  .projected 101 22,
  .projected 101 23,
  .projected 101 24,
  .projected 101 25,
  .projected 101 26,
  .projected 101 27,
  .projected 101 28,
  .projected 101 29,
  .projected 101 30,
  .projected 101 31,
  .projected 101 32,
  .projected 101 33,
  .projected 101 34,
  .projected 101 35,
  .projected 101 36,
  .projected 101 37,
  .projected 101 38,
  .projected 101 39,
  .projected 101 40,
  .projected 101 41,
  .projected 101 42,
  .projected 101 43,
  .projected 101 44,
  .projected 101 45,
  .projected 101 46,
  .projected 101 47,
  .projected 101 48,
  .projected 101 49,
  .projected 101 50,
  .projected 101 51,
  .projected 101 52,
  .projected 101 53,
  .projected 101 54,
  .projected 101 55,
  .projected 101 56,
  .projected 101 57,
  .projected 101 58,
  .projected 101 59,
  .projected 101 60,
  .projected 101 61,
  .projected 101 62,
  .projected 101 63,
  .projected 101 64,
  .projected 101 65,
  .projected 101 66,
  .projected 101 67,
  .projected 101 68,
  .projected 101 69,
  .projected 101 70,
  .projected 101 71,
  .projected 101 72,
  .projected 101 73,
  .projected 101 74,
  .projected 101 75,
  .projected 101 76,
  .projected 101 77,
  .projected 101 78,
  .projected 101 79,
  .projected 101 80,
  .projected 101 81,
  .projected 101 82,
  .projected 101 83,
  .projected 101 84,
  .projected 101 85,
  .projected 101 86,
  .projected 101 87,
  .projected 101 88,
  .projected 101 89,
  .projected 101 90,
  .projected 101 91,
  .projected 101 92,
  .projected 101 93,
  .projected 101 94,
  .projected 101 95,
  .projected 101 96]

def eightModel_12941_13025 : Sat.Fmla := eightRefs_12941_13025.map eightInterpret

theorem eightMap_12941_13025 : eightRefs_12941_13025.map eightInterpret = eightModel_12941_13025 := rfl

theorem eightEq_12941_13025 : eightModel_12941_13025 = ThirteenPhaseSAT.eight_refutation.node_12941_13025 := by
  rfl

def eightRefs_13025_13109 : List (ClauseReference 52) := [
  .projected 101 97,
  .projected 101 98,
  .projected 101 99,
  .projected 101 100,
  .projected 101 101,
  .projected 101 102,
  .projected 101 103,
  .projected 101 104,
  .projected 101 105,
  .projected 101 106,
  .projected 101 107,
  .projected 101 108,
  .projected 101 109,
  .projected 101 110,
  .projected 101 111,
  .projected 101 112,
  .projected 101 113,
  .projected 101 114,
  .projected 101 115,
  .projected 101 116,
  .projected 101 117,
  .projected 101 118,
  .projected 101 119,
  .projected 101 120,
  .projected 101 121,
  .projected 101 122,
  .projected 101 123,
  .projected 101 124,
  .projected 101 125,
  .projected 101 126,
  .projected 101 127,
  .projected 102 0,
  .projected 102 1,
  .projected 102 2,
  .projected 102 3,
  .projected 102 4,
  .projected 102 5,
  .projected 102 6,
  .projected 102 7,
  .projected 102 8,
  .projected 102 9,
  .projected 102 10,
  .projected 102 11,
  .projected 102 12,
  .projected 102 13,
  .projected 102 14,
  .projected 102 15,
  .projected 102 16,
  .projected 102 17,
  .projected 102 18,
  .projected 102 19,
  .projected 102 20,
  .projected 102 21,
  .projected 102 22,
  .projected 102 23,
  .projected 102 24,
  .projected 102 25,
  .projected 102 26,
  .projected 102 27,
  .projected 102 28,
  .projected 102 29,
  .projected 102 30,
  .projected 102 31,
  .projected 102 32,
  .projected 102 33,
  .projected 102 34,
  .projected 102 35,
  .projected 102 36,
  .projected 102 37,
  .projected 102 38,
  .projected 102 39,
  .projected 102 40,
  .projected 102 41,
  .projected 102 42,
  .projected 102 43,
  .projected 102 44,
  .projected 102 45,
  .projected 102 46,
  .projected 102 47,
  .projected 102 48,
  .projected 102 49,
  .projected 102 50,
  .projected 102 51,
  .projected 102 52]

def eightModel_13025_13109 : Sat.Fmla := eightRefs_13025_13109.map eightInterpret

theorem eightMap_13025_13109 : eightRefs_13025_13109.map eightInterpret = eightModel_13025_13109 := rfl

theorem eightEq_13025_13109 : eightModel_13025_13109 = ThirteenPhaseSAT.eight_refutation.node_13025_13109 := by
  rfl

def eightRefs_12941_13109 : List (ClauseReference 52) := eightRefs_12941_13025 ++ eightRefs_13025_13109

def eightModel_12941_13109 : Sat.Fmla := eightModel_12941_13025 ++ eightModel_13025_13109

theorem eightMap_12941_13109 : eightRefs_12941_13109.map eightInterpret = eightModel_12941_13109 := by
  change (eightRefs_12941_13025 ++ eightRefs_13025_13109).map eightInterpret = eightModel_12941_13025 ++ eightModel_13025_13109
  rw [List.map_append, eightMap_12941_13025, eightMap_13025_13109]

theorem eightEq_12941_13109 : eightModel_12941_13109 = ThirteenPhaseSAT.eight_refutation.node_12941_13109 := by
  change eightModel_12941_13025 ++ eightModel_13025_13109 =
    ThirteenPhaseSAT.eight_refutation.node_12941_13025 ++
      ThirteenPhaseSAT.eight_refutation.node_13025_13109
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12941_13025 eightEq_13025_13109

def eightRefs_12773_13109 : List (ClauseReference 52) := eightRefs_12773_12941 ++ eightRefs_12941_13109

def eightModel_12773_13109 : Sat.Fmla := eightModel_12773_12941 ++ eightModel_12941_13109

theorem eightMap_12773_13109 : eightRefs_12773_13109.map eightInterpret = eightModel_12773_13109 := by
  change (eightRefs_12773_12941 ++ eightRefs_12941_13109).map eightInterpret = eightModel_12773_12941 ++ eightModel_12941_13109
  rw [List.map_append, eightMap_12773_12941, eightMap_12941_13109]

theorem eightEq_12773_13109 : eightModel_12773_13109 = ThirteenPhaseSAT.eight_refutation.node_12773_13109 := by
  change eightModel_12773_12941 ++ eightModel_12941_13109 =
    ThirteenPhaseSAT.eight_refutation.node_12773_12941 ++
      ThirteenPhaseSAT.eight_refutation.node_12941_13109
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12773_12941 eightEq_12941_13109

def eightRefs_13109_13193 : List (ClauseReference 52) := [
  .projected 102 53,
  .projected 102 54,
  .projected 102 55,
  .projected 102 56,
  .projected 102 57,
  .projected 102 58,
  .projected 102 59,
  .projected 102 60,
  .projected 102 61,
  .projected 102 62,
  .projected 102 63,
  .projected 102 64,
  .projected 102 65,
  .projected 102 66,
  .projected 102 67,
  .projected 102 68,
  .projected 102 69,
  .projected 102 70,
  .projected 102 71,
  .projected 102 72,
  .projected 102 73,
  .projected 102 74,
  .projected 102 75,
  .projected 102 76,
  .projected 102 77,
  .projected 102 78,
  .projected 102 79,
  .projected 102 80,
  .projected 102 81,
  .projected 102 82,
  .projected 102 83,
  .projected 102 84,
  .projected 102 85,
  .projected 102 86,
  .projected 102 87,
  .projected 102 88,
  .projected 102 89,
  .projected 102 90,
  .projected 102 91,
  .projected 102 92,
  .projected 102 93,
  .projected 102 94,
  .projected 102 95,
  .projected 102 96,
  .projected 102 97,
  .projected 102 98,
  .projected 102 99,
  .projected 102 100,
  .projected 102 101,
  .projected 102 102,
  .projected 102 103,
  .projected 102 104,
  .projected 102 105,
  .projected 102 106,
  .projected 102 107,
  .projected 102 108,
  .projected 102 109,
  .projected 102 110,
  .projected 102 111,
  .projected 102 112,
  .projected 102 113,
  .projected 102 114,
  .projected 102 115,
  .projected 102 116,
  .projected 102 117,
  .projected 102 118,
  .projected 102 119,
  .projected 102 120,
  .projected 102 121,
  .projected 102 122,
  .projected 102 123,
  .projected 102 124,
  .projected 102 125,
  .projected 102 126,
  .projected 102 127,
  .projected 103 0,
  .projected 103 1,
  .projected 103 2,
  .projected 103 3,
  .projected 103 4,
  .projected 103 5,
  .projected 103 6,
  .projected 103 7,
  .projected 103 8]

def eightModel_13109_13193 : Sat.Fmla := eightRefs_13109_13193.map eightInterpret

theorem eightMap_13109_13193 : eightRefs_13109_13193.map eightInterpret = eightModel_13109_13193 := rfl

theorem eightEq_13109_13193 : eightModel_13109_13193 = ThirteenPhaseSAT.eight_refutation.node_13109_13193 := by
  rfl

def eightRefs_13193_13277 : List (ClauseReference 52) := [
  .projected 103 9,
  .projected 103 10,
  .projected 103 11,
  .projected 103 12,
  .projected 103 13,
  .projected 103 14,
  .projected 103 15,
  .projected 103 16,
  .projected 103 17,
  .projected 103 18,
  .projected 103 19,
  .projected 103 20,
  .projected 103 21,
  .projected 103 22,
  .projected 103 23,
  .projected 103 24,
  .projected 103 25,
  .projected 103 26,
  .projected 103 27,
  .projected 103 28,
  .projected 103 29,
  .projected 103 30,
  .projected 103 31,
  .projected 103 32,
  .projected 103 33,
  .projected 103 34,
  .projected 103 35,
  .projected 103 36,
  .projected 103 37,
  .projected 103 38,
  .projected 103 39,
  .projected 103 40,
  .projected 103 41,
  .projected 103 42,
  .projected 103 43,
  .projected 103 44,
  .projected 103 45,
  .projected 103 46,
  .projected 103 47,
  .projected 103 48,
  .projected 103 49,
  .projected 103 50,
  .projected 103 51,
  .projected 103 52,
  .projected 103 53,
  .projected 103 54,
  .projected 103 55,
  .projected 103 56,
  .projected 103 57,
  .projected 103 58,
  .projected 103 59,
  .projected 103 60,
  .projected 103 61,
  .projected 103 62,
  .projected 103 63,
  .projected 103 64,
  .projected 103 65,
  .projected 103 66,
  .projected 103 67,
  .projected 103 68,
  .projected 103 69,
  .projected 103 70,
  .projected 103 71,
  .projected 103 72,
  .projected 103 73,
  .projected 103 74,
  .projected 103 75,
  .projected 103 76,
  .projected 103 77,
  .projected 103 78,
  .projected 103 79,
  .projected 103 80,
  .projected 103 81,
  .projected 103 82,
  .projected 103 83,
  .projected 103 84,
  .projected 103 85,
  .projected 103 86,
  .projected 103 87,
  .projected 103 88,
  .projected 103 89,
  .projected 103 90,
  .projected 103 91,
  .projected 103 92]

def eightModel_13193_13277 : Sat.Fmla := eightRefs_13193_13277.map eightInterpret

theorem eightMap_13193_13277 : eightRefs_13193_13277.map eightInterpret = eightModel_13193_13277 := rfl

theorem eightEq_13193_13277 : eightModel_13193_13277 = ThirteenPhaseSAT.eight_refutation.node_13193_13277 := by
  rfl

def eightRefs_13109_13277 : List (ClauseReference 52) := eightRefs_13109_13193 ++ eightRefs_13193_13277

def eightModel_13109_13277 : Sat.Fmla := eightModel_13109_13193 ++ eightModel_13193_13277

theorem eightMap_13109_13277 : eightRefs_13109_13277.map eightInterpret = eightModel_13109_13277 := by
  change (eightRefs_13109_13193 ++ eightRefs_13193_13277).map eightInterpret = eightModel_13109_13193 ++ eightModel_13193_13277
  rw [List.map_append, eightMap_13109_13193, eightMap_13193_13277]

theorem eightEq_13109_13277 : eightModel_13109_13277 = ThirteenPhaseSAT.eight_refutation.node_13109_13277 := by
  change eightModel_13109_13193 ++ eightModel_13193_13277 =
    ThirteenPhaseSAT.eight_refutation.node_13109_13193 ++
      ThirteenPhaseSAT.eight_refutation.node_13193_13277
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13109_13193 eightEq_13193_13277

def eightRefs_13277_13361 : List (ClauseReference 52) := [
  .projected 103 93,
  .projected 103 94,
  .projected 103 95,
  .projected 103 96,
  .projected 103 97,
  .projected 103 98,
  .projected 103 99,
  .projected 103 100,
  .projected 103 101,
  .projected 103 102,
  .projected 103 103,
  .projected 103 104,
  .projected 103 105,
  .projected 103 106,
  .projected 103 107,
  .projected 103 108,
  .projected 103 109,
  .projected 103 110,
  .projected 103 111,
  .projected 103 112,
  .projected 103 113,
  .projected 103 114,
  .projected 103 115,
  .projected 103 116,
  .projected 103 117,
  .projected 103 118,
  .projected 103 119,
  .projected 103 120,
  .projected 103 121,
  .projected 103 122,
  .projected 103 123,
  .projected 103 124,
  .projected 103 125,
  .projected 103 126,
  .projected 103 127,
  .projected 104 0,
  .projected 104 1,
  .projected 104 2,
  .projected 104 3,
  .projected 104 4,
  .projected 104 5,
  .projected 104 6,
  .projected 104 7,
  .projected 104 8,
  .projected 104 9,
  .projected 104 10,
  .projected 104 11,
  .projected 104 12,
  .projected 104 13,
  .projected 104 14,
  .projected 104 15,
  .projected 104 16,
  .projected 104 17,
  .projected 104 18,
  .projected 104 19,
  .projected 104 20,
  .projected 104 21,
  .projected 104 22,
  .projected 104 23,
  .projected 104 24,
  .projected 104 25,
  .projected 104 26,
  .projected 104 27,
  .projected 104 28,
  .projected 104 29,
  .projected 104 30,
  .projected 104 31,
  .projected 104 32,
  .projected 104 33,
  .projected 104 34,
  .projected 104 35,
  .projected 104 36,
  .projected 104 37,
  .projected 104 38,
  .projected 104 39,
  .projected 104 40,
  .projected 104 41,
  .projected 104 42,
  .projected 104 43,
  .projected 104 44,
  .projected 104 45,
  .projected 104 46,
  .projected 104 47,
  .projected 104 48]

def eightModel_13277_13361 : Sat.Fmla := eightRefs_13277_13361.map eightInterpret

theorem eightMap_13277_13361 : eightRefs_13277_13361.map eightInterpret = eightModel_13277_13361 := rfl

theorem eightEq_13277_13361 : eightModel_13277_13361 = ThirteenPhaseSAT.eight_refutation.node_13277_13361 := by
  rfl

def eightRefs_13361_13446 : List (ClauseReference 52) := [
  .projected 104 49,
  .projected 104 50,
  .projected 104 51,
  .projected 104 52,
  .projected 104 53,
  .projected 104 54,
  .projected 104 55,
  .projected 104 56,
  .projected 104 57,
  .projected 104 58,
  .projected 104 59,
  .projected 104 60,
  .projected 104 61,
  .projected 104 62,
  .projected 104 63,
  .projected 104 64,
  .projected 104 65,
  .projected 104 66,
  .projected 104 67,
  .projected 104 68,
  .projected 104 69,
  .projected 104 70,
  .projected 104 71,
  .projected 104 72,
  .projected 104 73,
  .projected 104 74,
  .projected 104 75,
  .projected 104 76,
  .projected 104 77,
  .projected 104 78,
  .projected 104 79,
  .projected 104 80,
  .projected 104 81,
  .projected 104 82,
  .projected 104 83,
  .projected 104 84,
  .projected 104 85,
  .projected 104 86,
  .projected 104 87,
  .projected 104 88,
  .projected 104 89,
  .projected 104 90,
  .projected 104 91,
  .projected 104 92,
  .projected 104 93,
  .projected 104 94,
  .projected 104 95,
  .projected 104 96,
  .projected 104 97,
  .projected 104 98,
  .projected 104 99,
  .projected 104 100,
  .projected 104 101,
  .projected 104 102,
  .projected 104 103,
  .projected 104 104,
  .projected 104 105,
  .projected 104 106,
  .projected 104 107,
  .projected 104 108,
  .projected 104 109,
  .projected 104 110,
  .projected 104 111,
  .projected 104 112,
  .projected 104 113,
  .projected 104 114,
  .projected 104 115,
  .projected 104 116,
  .projected 104 117,
  .projected 104 118,
  .projected 104 119,
  .projected 104 120,
  .projected 104 121,
  .projected 104 122,
  .projected 104 123,
  .projected 104 124,
  .projected 104 125,
  .projected 104 126,
  .projected 104 127,
  .projected 105 0,
  .projected 105 1,
  .projected 105 2,
  .projected 105 3,
  .projected 105 4,
  .projected 105 5]

def eightModel_13361_13446 : Sat.Fmla := eightRefs_13361_13446.map eightInterpret

theorem eightMap_13361_13446 : eightRefs_13361_13446.map eightInterpret = eightModel_13361_13446 := rfl

theorem eightEq_13361_13446 : eightModel_13361_13446 = ThirteenPhaseSAT.eight_refutation.node_13361_13446 := by
  rfl

def eightRefs_13277_13446 : List (ClauseReference 52) := eightRefs_13277_13361 ++ eightRefs_13361_13446

def eightModel_13277_13446 : Sat.Fmla := eightModel_13277_13361 ++ eightModel_13361_13446

theorem eightMap_13277_13446 : eightRefs_13277_13446.map eightInterpret = eightModel_13277_13446 := by
  change (eightRefs_13277_13361 ++ eightRefs_13361_13446).map eightInterpret = eightModel_13277_13361 ++ eightModel_13361_13446
  rw [List.map_append, eightMap_13277_13361, eightMap_13361_13446]

theorem eightEq_13277_13446 : eightModel_13277_13446 = ThirteenPhaseSAT.eight_refutation.node_13277_13446 := by
  change eightModel_13277_13361 ++ eightModel_13361_13446 =
    ThirteenPhaseSAT.eight_refutation.node_13277_13361 ++
      ThirteenPhaseSAT.eight_refutation.node_13361_13446
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13277_13361 eightEq_13361_13446

def eightRefs_13109_13446 : List (ClauseReference 52) := eightRefs_13109_13277 ++ eightRefs_13277_13446

def eightModel_13109_13446 : Sat.Fmla := eightModel_13109_13277 ++ eightModel_13277_13446

theorem eightMap_13109_13446 : eightRefs_13109_13446.map eightInterpret = eightModel_13109_13446 := by
  change (eightRefs_13109_13277 ++ eightRefs_13277_13446).map eightInterpret = eightModel_13109_13277 ++ eightModel_13277_13446
  rw [List.map_append, eightMap_13109_13277, eightMap_13277_13446]

theorem eightEq_13109_13446 : eightModel_13109_13446 = ThirteenPhaseSAT.eight_refutation.node_13109_13446 := by
  change eightModel_13109_13277 ++ eightModel_13277_13446 =
    ThirteenPhaseSAT.eight_refutation.node_13109_13277 ++
      ThirteenPhaseSAT.eight_refutation.node_13277_13446
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13109_13277 eightEq_13277_13446

def eightRefs_12773_13446 : List (ClauseReference 52) := eightRefs_12773_13109 ++ eightRefs_13109_13446

def eightModel_12773_13446 : Sat.Fmla := eightModel_12773_13109 ++ eightModel_13109_13446

theorem eightMap_12773_13446 : eightRefs_12773_13446.map eightInterpret = eightModel_12773_13446 := by
  change (eightRefs_12773_13109 ++ eightRefs_13109_13446).map eightInterpret = eightModel_12773_13109 ++ eightModel_13109_13446
  rw [List.map_append, eightMap_12773_13109, eightMap_13109_13446]

theorem eightEq_12773_13446 : eightModel_12773_13446 = ThirteenPhaseSAT.eight_refutation.node_12773_13446 := by
  change eightModel_12773_13109 ++ eightModel_13109_13446 =
    ThirteenPhaseSAT.eight_refutation.node_12773_13109 ++
      ThirteenPhaseSAT.eight_refutation.node_13109_13446
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12773_13109 eightEq_13109_13446

def eightRefs_12101_13446 : List (ClauseReference 52) := eightRefs_12101_12773 ++ eightRefs_12773_13446

def eightModel_12101_13446 : Sat.Fmla := eightModel_12101_12773 ++ eightModel_12773_13446

theorem eightMap_12101_13446 : eightRefs_12101_13446.map eightInterpret = eightModel_12101_13446 := by
  change (eightRefs_12101_12773 ++ eightRefs_12773_13446).map eightInterpret = eightModel_12101_12773 ++ eightModel_12773_13446
  rw [List.map_append, eightMap_12101_12773, eightMap_12773_13446]

theorem eightEq_12101_13446 : eightModel_12101_13446 = ThirteenPhaseSAT.eight_refutation.node_12101_13446 := by
  change eightModel_12101_12773 ++ eightModel_12773_13446 =
    ThirteenPhaseSAT.eight_refutation.node_12101_12773 ++
      ThirteenPhaseSAT.eight_refutation.node_12773_13446
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_12101_12773 eightEq_12773_13446

def eightRefs_10757_13446 : List (ClauseReference 52) := eightRefs_10757_12101 ++ eightRefs_12101_13446

def eightModel_10757_13446 : Sat.Fmla := eightModel_10757_12101 ++ eightModel_12101_13446

theorem eightMap_10757_13446 : eightRefs_10757_13446.map eightInterpret = eightModel_10757_13446 := by
  change (eightRefs_10757_12101 ++ eightRefs_12101_13446).map eightInterpret = eightModel_10757_12101 ++ eightModel_12101_13446
  rw [List.map_append, eightMap_10757_12101, eightMap_12101_13446]

theorem eightEq_10757_13446 : eightModel_10757_13446 = ThirteenPhaseSAT.eight_refutation.node_10757_13446 := by
  change eightModel_10757_12101 ++ eightModel_12101_13446 =
    ThirteenPhaseSAT.eight_refutation.node_10757_12101 ++
      ThirteenPhaseSAT.eight_refutation.node_12101_13446
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10757_12101 eightEq_12101_13446

def eightRefs_13446_13530 : List (ClauseReference 52) := [
  .projected 105 6,
  .projected 105 7,
  .projected 105 8,
  .projected 105 9,
  .projected 105 10,
  .projected 105 11,
  .projected 105 12,
  .projected 105 13,
  .projected 105 14,
  .projected 105 15,
  .projected 105 16,
  .projected 105 17,
  .projected 105 18,
  .projected 105 19,
  .projected 105 20,
  .projected 105 21,
  .projected 105 22,
  .projected 105 23,
  .projected 105 24,
  .projected 105 25,
  .projected 105 26,
  .projected 105 27,
  .projected 105 28,
  .projected 105 29,
  .projected 105 30,
  .projected 105 31,
  .projected 105 32,
  .projected 105 33,
  .projected 105 34,
  .projected 105 35,
  .projected 105 36,
  .projected 105 37,
  .projected 105 38,
  .projected 105 39,
  .projected 105 40,
  .projected 105 41,
  .projected 105 42,
  .projected 105 43,
  .projected 105 44,
  .projected 105 45,
  .projected 105 46,
  .projected 105 47,
  .projected 105 48,
  .projected 105 49,
  .projected 105 50,
  .projected 105 51,
  .projected 105 52,
  .projected 105 53,
  .projected 105 54,
  .projected 105 55,
  .projected 105 56,
  .projected 105 57,
  .projected 105 58,
  .projected 105 59,
  .projected 105 60,
  .projected 105 61,
  .projected 105 62,
  .projected 105 63,
  .projected 105 64,
  .projected 105 65,
  .projected 105 66,
  .projected 105 67,
  .projected 105 68,
  .projected 105 69,
  .projected 105 70,
  .projected 105 71,
  .projected 105 72,
  .projected 105 73,
  .projected 105 74,
  .projected 105 75,
  .projected 105 76,
  .projected 105 77,
  .projected 105 78,
  .projected 105 79,
  .projected 105 80,
  .projected 105 81,
  .projected 105 82,
  .projected 105 83,
  .projected 105 84,
  .projected 105 85,
  .projected 105 86,
  .projected 105 87,
  .projected 105 88,
  .projected 105 89]

def eightModel_13446_13530 : Sat.Fmla := eightRefs_13446_13530.map eightInterpret

theorem eightMap_13446_13530 : eightRefs_13446_13530.map eightInterpret = eightModel_13446_13530 := rfl

theorem eightEq_13446_13530 : eightModel_13446_13530 = ThirteenPhaseSAT.eight_refutation.node_13446_13530 := by
  rfl

def eightRefs_13530_13614 : List (ClauseReference 52) := [
  .projected 105 90,
  .projected 105 91,
  .projected 105 92,
  .projected 105 93,
  .projected 105 94,
  .projected 105 95,
  .projected 105 96,
  .projected 105 97,
  .projected 105 98,
  .projected 105 99,
  .projected 105 100,
  .projected 105 101,
  .projected 105 102,
  .projected 105 103,
  .projected 105 104,
  .projected 105 105,
  .projected 105 106,
  .projected 105 107,
  .projected 105 108,
  .projected 105 109,
  .projected 105 110,
  .projected 105 111,
  .projected 105 112,
  .projected 105 113,
  .projected 105 114,
  .projected 105 115,
  .projected 105 116,
  .projected 105 117,
  .projected 105 118,
  .projected 105 119,
  .projected 105 120,
  .projected 105 121,
  .projected 105 122,
  .projected 105 123,
  .projected 105 124,
  .projected 105 125,
  .projected 105 126,
  .projected 105 127,
  .projected 106 0,
  .projected 106 1,
  .projected 106 2,
  .projected 106 3,
  .projected 106 4,
  .projected 106 5,
  .projected 106 6,
  .projected 106 7,
  .projected 106 8,
  .projected 106 9,
  .projected 106 10,
  .projected 106 11,
  .projected 106 12,
  .projected 106 13,
  .projected 106 14,
  .projected 106 15,
  .projected 106 16,
  .projected 106 17,
  .projected 106 18,
  .projected 106 19,
  .projected 106 20,
  .projected 106 21,
  .projected 106 22,
  .projected 106 23,
  .projected 106 24,
  .projected 106 25,
  .projected 106 26,
  .projected 106 27,
  .projected 106 28,
  .projected 106 29,
  .projected 106 30,
  .projected 106 31,
  .projected 106 32,
  .projected 106 33,
  .projected 106 34,
  .projected 106 35,
  .projected 106 36,
  .projected 106 37,
  .projected 106 38,
  .projected 106 39,
  .projected 106 40,
  .projected 106 41,
  .projected 106 42,
  .projected 106 43,
  .projected 106 44,
  .projected 106 45]

def eightModel_13530_13614 : Sat.Fmla := eightRefs_13530_13614.map eightInterpret

theorem eightMap_13530_13614 : eightRefs_13530_13614.map eightInterpret = eightModel_13530_13614 := rfl

theorem eightEq_13530_13614 : eightModel_13530_13614 = ThirteenPhaseSAT.eight_refutation.node_13530_13614 := by
  rfl

def eightRefs_13446_13614 : List (ClauseReference 52) := eightRefs_13446_13530 ++ eightRefs_13530_13614

def eightModel_13446_13614 : Sat.Fmla := eightModel_13446_13530 ++ eightModel_13530_13614

theorem eightMap_13446_13614 : eightRefs_13446_13614.map eightInterpret = eightModel_13446_13614 := by
  change (eightRefs_13446_13530 ++ eightRefs_13530_13614).map eightInterpret = eightModel_13446_13530 ++ eightModel_13530_13614
  rw [List.map_append, eightMap_13446_13530, eightMap_13530_13614]

theorem eightEq_13446_13614 : eightModel_13446_13614 = ThirteenPhaseSAT.eight_refutation.node_13446_13614 := by
  change eightModel_13446_13530 ++ eightModel_13530_13614 =
    ThirteenPhaseSAT.eight_refutation.node_13446_13530 ++
      ThirteenPhaseSAT.eight_refutation.node_13530_13614
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13446_13530 eightEq_13530_13614

def eightRefs_13614_13698 : List (ClauseReference 52) := [
  .projected 106 46,
  .projected 106 47,
  .projected 106 48,
  .projected 106 49,
  .projected 106 50,
  .projected 106 51,
  .projected 106 52,
  .projected 106 53,
  .projected 106 54,
  .projected 106 55,
  .projected 106 56,
  .projected 106 57,
  .projected 106 58,
  .projected 106 59,
  .projected 106 60,
  .projected 106 61,
  .projected 106 62,
  .projected 106 63,
  .projected 106 64,
  .projected 106 65,
  .projected 106 66,
  .projected 106 67,
  .projected 106 68,
  .projected 106 69,
  .projected 106 70,
  .projected 106 71,
  .projected 106 72,
  .projected 106 73,
  .projected 106 74,
  .projected 106 75,
  .projected 106 76,
  .projected 106 77,
  .projected 106 78,
  .projected 106 79,
  .projected 106 80,
  .projected 106 81,
  .projected 106 82,
  .projected 106 83,
  .projected 106 84,
  .projected 106 85,
  .projected 106 86,
  .projected 106 87,
  .projected 106 88,
  .projected 106 89,
  .projected 106 90,
  .projected 106 91,
  .projected 106 92,
  .projected 106 93,
  .projected 106 94,
  .projected 106 95,
  .projected 106 96,
  .projected 106 97,
  .projected 106 98,
  .projected 106 99,
  .projected 106 100,
  .projected 106 101,
  .projected 106 102,
  .projected 106 103,
  .projected 106 104,
  .projected 106 105,
  .projected 106 106,
  .projected 106 107,
  .projected 106 108,
  .projected 106 109,
  .projected 106 110,
  .projected 106 111,
  .projected 106 112,
  .projected 106 113,
  .projected 106 114,
  .projected 106 115,
  .projected 106 116,
  .projected 106 117,
  .projected 106 118,
  .projected 106 119,
  .projected 106 120,
  .projected 106 121,
  .projected 106 122,
  .projected 106 123,
  .projected 106 124,
  .projected 106 125,
  .projected 106 126,
  .projected 106 127,
  .projected 107 0,
  .projected 107 1]

def eightModel_13614_13698 : Sat.Fmla := eightRefs_13614_13698.map eightInterpret

theorem eightMap_13614_13698 : eightRefs_13614_13698.map eightInterpret = eightModel_13614_13698 := rfl

theorem eightEq_13614_13698 : eightModel_13614_13698 = ThirteenPhaseSAT.eight_refutation.node_13614_13698 := by
  rfl

def eightRefs_13698_13782 : List (ClauseReference 52) := [
  .projected 107 2,
  .projected 107 3,
  .projected 107 4,
  .projected 107 5,
  .projected 107 6,
  .projected 107 7,
  .projected 107 8,
  .projected 107 9,
  .projected 107 10,
  .projected 107 11,
  .projected 107 12,
  .projected 107 13,
  .projected 107 14,
  .projected 107 15,
  .projected 107 16,
  .projected 107 17,
  .projected 107 18,
  .projected 107 19,
  .projected 107 20,
  .projected 107 21,
  .projected 107 22,
  .projected 107 23,
  .projected 107 24,
  .projected 107 25,
  .projected 107 26,
  .projected 107 27,
  .projected 107 28,
  .projected 107 29,
  .projected 107 30,
  .projected 107 31,
  .projected 107 32,
  .projected 107 33,
  .projected 107 34,
  .projected 107 35,
  .projected 107 36,
  .projected 107 37,
  .projected 107 38,
  .projected 107 39,
  .projected 107 40,
  .projected 107 41,
  .projected 107 42,
  .projected 107 43,
  .projected 107 44,
  .projected 107 45,
  .projected 107 46,
  .projected 107 47,
  .projected 107 48,
  .projected 107 49,
  .projected 107 50,
  .projected 107 51,
  .projected 107 52,
  .projected 107 53,
  .projected 107 54,
  .projected 107 55,
  .projected 107 56,
  .projected 107 57,
  .projected 107 58,
  .projected 107 59,
  .projected 107 60,
  .projected 107 61,
  .projected 107 62,
  .projected 107 63,
  .projected 107 64,
  .projected 107 65,
  .projected 107 66,
  .projected 107 67,
  .projected 107 68,
  .projected 107 69,
  .projected 107 70,
  .projected 107 71,
  .projected 107 72,
  .projected 107 73,
  .projected 107 74,
  .projected 107 75,
  .projected 107 76,
  .projected 107 77,
  .projected 107 78,
  .projected 107 79,
  .projected 107 80,
  .projected 107 81,
  .projected 107 82,
  .projected 107 83,
  .projected 107 84,
  .projected 107 85]

def eightModel_13698_13782 : Sat.Fmla := eightRefs_13698_13782.map eightInterpret

theorem eightMap_13698_13782 : eightRefs_13698_13782.map eightInterpret = eightModel_13698_13782 := rfl

theorem eightEq_13698_13782 : eightModel_13698_13782 = ThirteenPhaseSAT.eight_refutation.node_13698_13782 := by
  rfl

def eightRefs_13614_13782 : List (ClauseReference 52) := eightRefs_13614_13698 ++ eightRefs_13698_13782

def eightModel_13614_13782 : Sat.Fmla := eightModel_13614_13698 ++ eightModel_13698_13782

theorem eightMap_13614_13782 : eightRefs_13614_13782.map eightInterpret = eightModel_13614_13782 := by
  change (eightRefs_13614_13698 ++ eightRefs_13698_13782).map eightInterpret = eightModel_13614_13698 ++ eightModel_13698_13782
  rw [List.map_append, eightMap_13614_13698, eightMap_13698_13782]

theorem eightEq_13614_13782 : eightModel_13614_13782 = ThirteenPhaseSAT.eight_refutation.node_13614_13782 := by
  change eightModel_13614_13698 ++ eightModel_13698_13782 =
    ThirteenPhaseSAT.eight_refutation.node_13614_13698 ++
      ThirteenPhaseSAT.eight_refutation.node_13698_13782
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13614_13698 eightEq_13698_13782

def eightRefs_13446_13782 : List (ClauseReference 52) := eightRefs_13446_13614 ++ eightRefs_13614_13782

def eightModel_13446_13782 : Sat.Fmla := eightModel_13446_13614 ++ eightModel_13614_13782

theorem eightMap_13446_13782 : eightRefs_13446_13782.map eightInterpret = eightModel_13446_13782 := by
  change (eightRefs_13446_13614 ++ eightRefs_13614_13782).map eightInterpret = eightModel_13446_13614 ++ eightModel_13614_13782
  rw [List.map_append, eightMap_13446_13614, eightMap_13614_13782]

theorem eightEq_13446_13782 : eightModel_13446_13782 = ThirteenPhaseSAT.eight_refutation.node_13446_13782 := by
  change eightModel_13446_13614 ++ eightModel_13614_13782 =
    ThirteenPhaseSAT.eight_refutation.node_13446_13614 ++
      ThirteenPhaseSAT.eight_refutation.node_13614_13782
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13446_13614 eightEq_13614_13782

def eightRefs_13782_13866 : List (ClauseReference 52) := [
  .projected 107 86,
  .projected 107 87,
  .projected 107 88,
  .projected 107 89,
  .projected 107 90,
  .projected 107 91,
  .projected 107 92,
  .projected 107 93,
  .projected 107 94,
  .projected 107 95,
  .projected 107 96,
  .projected 107 97,
  .projected 107 98,
  .projected 107 99,
  .projected 107 100,
  .projected 107 101,
  .projected 107 102,
  .projected 107 103,
  .projected 107 104,
  .projected 107 105,
  .projected 107 106,
  .projected 107 107,
  .projected 107 108,
  .projected 107 109,
  .projected 107 110,
  .projected 107 111,
  .projected 107 112,
  .projected 107 113,
  .projected 107 114,
  .projected 107 115,
  .projected 107 116,
  .projected 107 117,
  .projected 107 118,
  .projected 107 119,
  .projected 107 120,
  .projected 107 121,
  .projected 107 122,
  .projected 107 123,
  .projected 107 124,
  .projected 107 125,
  .projected 107 126,
  .projected 107 127,
  .projected 108 0,
  .projected 108 1,
  .projected 108 2,
  .projected 108 3,
  .projected 108 4,
  .projected 108 5,
  .projected 108 6,
  .projected 108 7,
  .projected 108 8,
  .projected 108 9,
  .projected 108 10,
  .projected 108 11,
  .projected 108 12,
  .projected 108 13,
  .projected 108 14,
  .projected 108 15,
  .projected 108 16,
  .projected 108 17,
  .projected 108 18,
  .projected 108 19,
  .projected 108 20,
  .projected 108 21,
  .projected 108 22,
  .projected 108 23,
  .projected 108 24,
  .projected 108 25,
  .projected 108 26,
  .projected 108 27,
  .projected 108 28,
  .projected 108 29,
  .projected 108 30,
  .projected 108 31,
  .projected 108 32,
  .projected 108 33,
  .projected 108 34,
  .projected 108 35,
  .projected 108 36,
  .projected 108 37,
  .projected 108 38,
  .projected 108 39,
  .projected 108 40,
  .projected 108 41]

def eightModel_13782_13866 : Sat.Fmla := eightRefs_13782_13866.map eightInterpret

theorem eightMap_13782_13866 : eightRefs_13782_13866.map eightInterpret = eightModel_13782_13866 := rfl

theorem eightEq_13782_13866 : eightModel_13782_13866 = ThirteenPhaseSAT.eight_refutation.node_13782_13866 := by
  rfl

def eightRefs_13866_13950 : List (ClauseReference 52) := [
  .projected 108 42,
  .projected 108 43,
  .projected 108 44,
  .projected 108 45,
  .projected 108 46,
  .projected 108 47,
  .projected 108 48,
  .projected 108 49,
  .projected 108 50,
  .projected 108 51,
  .projected 108 52,
  .projected 108 53,
  .projected 108 54,
  .projected 108 55,
  .projected 108 56,
  .projected 108 57,
  .projected 108 58,
  .projected 108 59,
  .projected 108 60,
  .projected 108 61,
  .projected 108 62,
  .projected 108 63,
  .projected 108 64,
  .projected 108 65,
  .projected 108 66,
  .projected 108 67,
  .projected 108 68,
  .projected 108 69,
  .projected 108 70,
  .projected 108 71,
  .projected 108 72,
  .projected 108 73,
  .projected 108 74,
  .projected 108 75,
  .projected 108 76,
  .projected 108 77,
  .projected 108 78,
  .projected 108 79,
  .projected 108 80,
  .projected 108 81,
  .projected 108 82,
  .projected 108 83,
  .projected 108 84,
  .projected 108 85,
  .projected 108 86,
  .projected 108 87,
  .projected 108 88,
  .projected 108 89,
  .projected 108 90,
  .projected 108 91,
  .projected 108 92,
  .projected 108 93,
  .projected 108 94,
  .projected 108 95,
  .projected 108 96,
  .projected 108 97,
  .projected 108 98,
  .projected 108 99,
  .projected 108 100,
  .projected 108 101,
  .projected 108 102,
  .projected 108 103,
  .projected 108 104,
  .projected 108 105,
  .projected 108 106,
  .projected 108 107,
  .projected 108 108,
  .projected 108 109,
  .projected 108 110,
  .projected 108 111,
  .projected 108 112,
  .projected 108 113,
  .projected 108 114,
  .projected 108 115,
  .projected 108 116,
  .projected 108 117,
  .projected 108 118,
  .projected 108 119,
  .projected 108 120,
  .projected 108 121,
  .projected 108 122,
  .projected 108 123,
  .projected 108 124,
  .projected 108 125]

def eightModel_13866_13950 : Sat.Fmla := eightRefs_13866_13950.map eightInterpret

theorem eightMap_13866_13950 : eightRefs_13866_13950.map eightInterpret = eightModel_13866_13950 := rfl

theorem eightEq_13866_13950 : eightModel_13866_13950 = ThirteenPhaseSAT.eight_refutation.node_13866_13950 := by
  rfl

def eightRefs_13782_13950 : List (ClauseReference 52) := eightRefs_13782_13866 ++ eightRefs_13866_13950

def eightModel_13782_13950 : Sat.Fmla := eightModel_13782_13866 ++ eightModel_13866_13950

theorem eightMap_13782_13950 : eightRefs_13782_13950.map eightInterpret = eightModel_13782_13950 := by
  change (eightRefs_13782_13866 ++ eightRefs_13866_13950).map eightInterpret = eightModel_13782_13866 ++ eightModel_13866_13950
  rw [List.map_append, eightMap_13782_13866, eightMap_13866_13950]

theorem eightEq_13782_13950 : eightModel_13782_13950 = ThirteenPhaseSAT.eight_refutation.node_13782_13950 := by
  change eightModel_13782_13866 ++ eightModel_13866_13950 =
    ThirteenPhaseSAT.eight_refutation.node_13782_13866 ++
      ThirteenPhaseSAT.eight_refutation.node_13866_13950
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13782_13866 eightEq_13866_13950

def eightRefs_13950_14034 : List (ClauseReference 52) := [
  .projected 108 126,
  .projected 108 127,
  .projected 109 0,
  .projected 109 1,
  .projected 109 2,
  .projected 109 3,
  .projected 109 4,
  .projected 109 5,
  .projected 109 6,
  .projected 109 7,
  .projected 109 8,
  .projected 109 9,
  .projected 109 10,
  .projected 109 11,
  .projected 109 12,
  .projected 109 13,
  .projected 109 14,
  .projected 109 15,
  .projected 109 16,
  .projected 109 17,
  .projected 109 18,
  .projected 109 19,
  .projected 109 20,
  .projected 109 21,
  .projected 109 22,
  .projected 109 23,
  .projected 109 24,
  .projected 109 25,
  .projected 109 26,
  .projected 109 27,
  .projected 109 28,
  .projected 109 29,
  .projected 109 30,
  .projected 109 31,
  .projected 109 32,
  .projected 109 33,
  .projected 109 34,
  .projected 109 35,
  .projected 109 36,
  .projected 109 37,
  .projected 109 38,
  .projected 109 39,
  .projected 109 40,
  .projected 109 41,
  .projected 109 42,
  .projected 109 43,
  .projected 109 44,
  .projected 109 45,
  .projected 109 46,
  .projected 109 47,
  .projected 109 48,
  .projected 109 49,
  .projected 109 50,
  .projected 109 51,
  .projected 109 52,
  .projected 109 53,
  .projected 109 54,
  .projected 109 55,
  .projected 109 56,
  .projected 109 57,
  .projected 109 58,
  .projected 109 59,
  .projected 109 60,
  .projected 109 61,
  .projected 109 62,
  .projected 109 63,
  .projected 109 64,
  .projected 109 65,
  .projected 109 66,
  .projected 109 67,
  .projected 109 68,
  .projected 109 69,
  .projected 109 70,
  .projected 109 71,
  .projected 109 72,
  .projected 109 73,
  .projected 109 74,
  .projected 109 75,
  .projected 109 76,
  .projected 109 77,
  .projected 109 78,
  .projected 109 79,
  .projected 109 80,
  .projected 109 81]

def eightModel_13950_14034 : Sat.Fmla := eightRefs_13950_14034.map eightInterpret

theorem eightMap_13950_14034 : eightRefs_13950_14034.map eightInterpret = eightModel_13950_14034 := rfl

theorem eightEq_13950_14034 : eightModel_13950_14034 = ThirteenPhaseSAT.eight_refutation.node_13950_14034 := by
  rfl

def eightRefs_14034_14118 : List (ClauseReference 52) := [
  .projected 109 82,
  .projected 109 83,
  .projected 109 84,
  .projected 109 85,
  .projected 109 86,
  .projected 109 87,
  .projected 109 88,
  .projected 109 89,
  .projected 109 90,
  .projected 109 91,
  .projected 109 92,
  .projected 109 93,
  .projected 109 94,
  .projected 109 95,
  .projected 109 96,
  .projected 109 97,
  .projected 109 98,
  .projected 109 99,
  .projected 109 100,
  .projected 109 101,
  .projected 109 102,
  .projected 109 103,
  .projected 109 104,
  .projected 109 105,
  .projected 109 106,
  .projected 109 107,
  .projected 109 108,
  .projected 109 109,
  .projected 109 110,
  .projected 109 111,
  .projected 109 112,
  .projected 109 113,
  .projected 109 114,
  .projected 109 115,
  .projected 109 116,
  .projected 109 117,
  .projected 109 118,
  .projected 109 119,
  .projected 109 120,
  .projected 109 121,
  .projected 109 122,
  .projected 109 123,
  .projected 109 124,
  .projected 109 125,
  .projected 109 126,
  .projected 109 127,
  .projected 110 0,
  .projected 110 1,
  .projected 110 2,
  .projected 110 3,
  .projected 110 4,
  .projected 110 5,
  .projected 110 6,
  .projected 110 7,
  .projected 110 8,
  .projected 110 9,
  .projected 110 10,
  .projected 110 11,
  .projected 110 12,
  .projected 110 13,
  .projected 110 14,
  .projected 110 15,
  .projected 110 16,
  .projected 110 17,
  .projected 110 18,
  .projected 110 19,
  .projected 110 20,
  .projected 110 21,
  .projected 110 22,
  .projected 110 23,
  .projected 110 24,
  .projected 110 25,
  .projected 110 26,
  .projected 110 27,
  .projected 110 28,
  .projected 110 29,
  .projected 110 30,
  .projected 110 31,
  .projected 110 32,
  .projected 110 33,
  .projected 110 34,
  .projected 110 35,
  .projected 110 36,
  .projected 110 37]

def eightModel_14034_14118 : Sat.Fmla := eightRefs_14034_14118.map eightInterpret

theorem eightMap_14034_14118 : eightRefs_14034_14118.map eightInterpret = eightModel_14034_14118 := rfl

theorem eightEq_14034_14118 : eightModel_14034_14118 = ThirteenPhaseSAT.eight_refutation.node_14034_14118 := by
  rfl

def eightRefs_13950_14118 : List (ClauseReference 52) := eightRefs_13950_14034 ++ eightRefs_14034_14118

def eightModel_13950_14118 : Sat.Fmla := eightModel_13950_14034 ++ eightModel_14034_14118

theorem eightMap_13950_14118 : eightRefs_13950_14118.map eightInterpret = eightModel_13950_14118 := by
  change (eightRefs_13950_14034 ++ eightRefs_14034_14118).map eightInterpret = eightModel_13950_14034 ++ eightModel_14034_14118
  rw [List.map_append, eightMap_13950_14034, eightMap_14034_14118]

theorem eightEq_13950_14118 : eightModel_13950_14118 = ThirteenPhaseSAT.eight_refutation.node_13950_14118 := by
  change eightModel_13950_14034 ++ eightModel_14034_14118 =
    ThirteenPhaseSAT.eight_refutation.node_13950_14034 ++
      ThirteenPhaseSAT.eight_refutation.node_14034_14118
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13950_14034 eightEq_14034_14118

def eightRefs_13782_14118 : List (ClauseReference 52) := eightRefs_13782_13950 ++ eightRefs_13950_14118

def eightModel_13782_14118 : Sat.Fmla := eightModel_13782_13950 ++ eightModel_13950_14118

theorem eightMap_13782_14118 : eightRefs_13782_14118.map eightInterpret = eightModel_13782_14118 := by
  change (eightRefs_13782_13950 ++ eightRefs_13950_14118).map eightInterpret = eightModel_13782_13950 ++ eightModel_13950_14118
  rw [List.map_append, eightMap_13782_13950, eightMap_13950_14118]

theorem eightEq_13782_14118 : eightModel_13782_14118 = ThirteenPhaseSAT.eight_refutation.node_13782_14118 := by
  change eightModel_13782_13950 ++ eightModel_13950_14118 =
    ThirteenPhaseSAT.eight_refutation.node_13782_13950 ++
      ThirteenPhaseSAT.eight_refutation.node_13950_14118
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13782_13950 eightEq_13950_14118

def eightRefs_13446_14118 : List (ClauseReference 52) := eightRefs_13446_13782 ++ eightRefs_13782_14118

def eightModel_13446_14118 : Sat.Fmla := eightModel_13446_13782 ++ eightModel_13782_14118

theorem eightMap_13446_14118 : eightRefs_13446_14118.map eightInterpret = eightModel_13446_14118 := by
  change (eightRefs_13446_13782 ++ eightRefs_13782_14118).map eightInterpret = eightModel_13446_13782 ++ eightModel_13782_14118
  rw [List.map_append, eightMap_13446_13782, eightMap_13782_14118]

theorem eightEq_13446_14118 : eightModel_13446_14118 = ThirteenPhaseSAT.eight_refutation.node_13446_14118 := by
  change eightModel_13446_13782 ++ eightModel_13782_14118 =
    ThirteenPhaseSAT.eight_refutation.node_13446_13782 ++
      ThirteenPhaseSAT.eight_refutation.node_13782_14118
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13446_13782 eightEq_13782_14118

def eightRefs_14118_14202 : List (ClauseReference 52) := [
  .projected 110 38,
  .projected 110 39,
  .projected 110 40,
  .projected 110 41,
  .projected 110 42,
  .projected 110 43,
  .projected 110 44,
  .projected 110 45,
  .projected 110 46,
  .projected 110 47,
  .projected 110 48,
  .projected 110 49,
  .projected 110 50,
  .projected 110 51,
  .projected 110 52,
  .projected 110 53,
  .projected 110 54,
  .projected 110 55,
  .projected 110 56,
  .projected 110 57,
  .projected 110 58,
  .projected 110 59,
  .projected 110 60,
  .projected 110 61,
  .projected 110 62,
  .projected 110 63,
  .projected 110 64,
  .projected 110 65,
  .projected 110 66,
  .projected 110 67,
  .projected 110 68,
  .projected 110 69,
  .projected 110 70,
  .projected 110 71,
  .projected 110 72,
  .projected 110 73,
  .projected 110 74,
  .projected 110 75,
  .projected 110 76,
  .projected 110 77,
  .projected 110 78,
  .projected 110 79,
  .projected 110 80,
  .projected 110 81,
  .projected 110 82,
  .projected 110 83,
  .projected 110 84,
  .projected 110 85,
  .projected 110 86,
  .projected 110 87,
  .projected 110 88,
  .projected 110 89,
  .projected 110 90,
  .projected 110 91,
  .projected 110 92,
  .projected 110 93,
  .projected 110 94,
  .projected 110 95,
  .projected 110 96,
  .projected 110 97,
  .projected 110 98,
  .projected 110 99,
  .projected 110 100,
  .projected 110 101,
  .projected 110 102,
  .projected 110 103,
  .projected 110 104,
  .projected 110 105,
  .projected 110 106,
  .projected 110 107,
  .projected 110 108,
  .projected 110 109,
  .projected 110 110,
  .projected 110 111,
  .projected 110 112,
  .projected 110 113,
  .projected 110 114,
  .projected 110 115,
  .projected 110 116,
  .projected 110 117,
  .projected 110 118,
  .projected 110 119,
  .projected 110 120,
  .projected 110 121]

def eightModel_14118_14202 : Sat.Fmla := eightRefs_14118_14202.map eightInterpret

theorem eightMap_14118_14202 : eightRefs_14118_14202.map eightInterpret = eightModel_14118_14202 := rfl

theorem eightEq_14118_14202 : eightModel_14118_14202 = ThirteenPhaseSAT.eight_refutation.node_14118_14202 := by
  rfl

def eightRefs_14202_14286 : List (ClauseReference 52) := [
  .projected 110 122,
  .projected 110 123,
  .projected 110 124,
  .projected 110 125,
  .projected 110 126,
  .projected 110 127,
  .projected 111 0,
  .projected 111 1,
  .projected 111 2,
  .projected 111 3,
  .projected 111 4,
  .projected 111 5,
  .projected 111 6,
  .projected 111 7,
  .projected 111 8,
  .projected 111 9,
  .projected 111 10,
  .projected 111 11,
  .projected 111 12,
  .projected 111 13,
  .projected 111 14,
  .projected 111 15,
  .projected 111 16,
  .projected 111 17,
  .projected 111 18,
  .projected 111 19,
  .projected 111 20,
  .projected 111 21,
  .projected 111 22,
  .projected 111 23,
  .projected 111 24,
  .projected 111 25,
  .projected 111 26,
  .projected 111 27,
  .projected 111 28,
  .projected 111 29,
  .projected 111 30,
  .projected 111 31,
  .projected 111 32,
  .projected 111 33,
  .projected 111 34,
  .projected 111 35,
  .projected 111 36,
  .projected 111 37,
  .projected 111 38,
  .projected 111 39,
  .projected 111 40,
  .projected 111 41,
  .projected 111 42,
  .projected 111 43,
  .projected 111 44,
  .projected 111 45,
  .projected 111 46,
  .projected 111 47,
  .projected 111 48,
  .projected 111 49,
  .projected 111 50,
  .projected 111 51,
  .projected 111 52,
  .projected 111 53,
  .projected 111 54,
  .projected 111 55,
  .projected 111 56,
  .projected 111 57,
  .projected 111 58,
  .projected 111 59,
  .projected 111 60,
  .projected 111 61,
  .projected 111 62,
  .projected 111 63,
  .projected 111 64,
  .projected 111 65,
  .projected 111 66,
  .projected 111 67,
  .projected 111 68,
  .projected 111 69,
  .projected 111 70,
  .projected 111 71,
  .projected 111 72,
  .projected 111 73,
  .projected 111 74,
  .projected 111 75,
  .projected 111 76,
  .projected 111 77]

def eightModel_14202_14286 : Sat.Fmla := eightRefs_14202_14286.map eightInterpret

theorem eightMap_14202_14286 : eightRefs_14202_14286.map eightInterpret = eightModel_14202_14286 := rfl

theorem eightEq_14202_14286 : eightModel_14202_14286 = ThirteenPhaseSAT.eight_refutation.node_14202_14286 := by
  rfl

def eightRefs_14118_14286 : List (ClauseReference 52) := eightRefs_14118_14202 ++ eightRefs_14202_14286

def eightModel_14118_14286 : Sat.Fmla := eightModel_14118_14202 ++ eightModel_14202_14286

theorem eightMap_14118_14286 : eightRefs_14118_14286.map eightInterpret = eightModel_14118_14286 := by
  change (eightRefs_14118_14202 ++ eightRefs_14202_14286).map eightInterpret = eightModel_14118_14202 ++ eightModel_14202_14286
  rw [List.map_append, eightMap_14118_14202, eightMap_14202_14286]

theorem eightEq_14118_14286 : eightModel_14118_14286 = ThirteenPhaseSAT.eight_refutation.node_14118_14286 := by
  change eightModel_14118_14202 ++ eightModel_14202_14286 =
    ThirteenPhaseSAT.eight_refutation.node_14118_14202 ++
      ThirteenPhaseSAT.eight_refutation.node_14202_14286
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14118_14202 eightEq_14202_14286

def eightRefs_14286_14370 : List (ClauseReference 52) := [
  .projected 111 78,
  .projected 111 79,
  .projected 111 80,
  .projected 111 81,
  .projected 111 82,
  .projected 111 83,
  .projected 111 84,
  .projected 111 85,
  .projected 111 86,
  .projected 111 87,
  .projected 111 88,
  .projected 111 89,
  .projected 111 90,
  .projected 111 91,
  .projected 111 92,
  .projected 111 93,
  .projected 111 94,
  .projected 111 95,
  .projected 111 96,
  .projected 111 97,
  .projected 111 98,
  .projected 111 99,
  .projected 111 100,
  .projected 111 101,
  .projected 111 102,
  .projected 111 103,
  .projected 111 104,
  .projected 111 105,
  .projected 111 106,
  .projected 111 107,
  .projected 111 108,
  .projected 111 109,
  .projected 111 110,
  .projected 111 111,
  .projected 111 112,
  .projected 111 113,
  .projected 111 114,
  .projected 111 115,
  .projected 111 116,
  .projected 111 117,
  .projected 111 118,
  .projected 111 119,
  .projected 111 120,
  .projected 111 121,
  .projected 111 122,
  .projected 111 123,
  .projected 111 124,
  .projected 111 125,
  .projected 111 126,
  .projected 111 127,
  .projected 112 0,
  .projected 112 1,
  .projected 112 2,
  .projected 112 3,
  .projected 112 4,
  .projected 112 5,
  .projected 112 6,
  .projected 112 7,
  .projected 112 8,
  .projected 112 9,
  .projected 112 10,
  .projected 112 11,
  .projected 112 12,
  .projected 112 13,
  .projected 112 14,
  .projected 112 15,
  .projected 112 16,
  .projected 112 17,
  .projected 112 18,
  .projected 112 19,
  .projected 112 20,
  .projected 112 21,
  .projected 112 22,
  .projected 112 23,
  .projected 112 24,
  .projected 112 25,
  .projected 112 26,
  .projected 112 27,
  .projected 112 28,
  .projected 112 29,
  .projected 112 30,
  .projected 112 31,
  .projected 112 32,
  .projected 112 33]

def eightModel_14286_14370 : Sat.Fmla := eightRefs_14286_14370.map eightInterpret

theorem eightMap_14286_14370 : eightRefs_14286_14370.map eightInterpret = eightModel_14286_14370 := rfl

theorem eightEq_14286_14370 : eightModel_14286_14370 = ThirteenPhaseSAT.eight_refutation.node_14286_14370 := by
  rfl

def eightRefs_14370_14454 : List (ClauseReference 52) := [
  .projected 112 34,
  .projected 112 35,
  .projected 112 36,
  .projected 112 37,
  .projected 112 38,
  .projected 112 39,
  .projected 112 40,
  .projected 112 41,
  .projected 112 42,
  .projected 112 43,
  .projected 112 44,
  .projected 112 45,
  .projected 112 46,
  .projected 112 47,
  .projected 112 48,
  .projected 112 49,
  .projected 112 50,
  .projected 112 51,
  .projected 112 52,
  .projected 112 53,
  .projected 112 54,
  .projected 112 55,
  .projected 112 56,
  .projected 112 57,
  .projected 112 58,
  .projected 112 59,
  .projected 112 60,
  .projected 112 61,
  .projected 112 62,
  .projected 112 63,
  .projected 112 64,
  .projected 112 65,
  .projected 112 66,
  .projected 112 67,
  .projected 112 68,
  .projected 112 69,
  .projected 112 70,
  .projected 112 71,
  .projected 112 72,
  .projected 112 73,
  .projected 112 74,
  .projected 112 75,
  .projected 112 76,
  .projected 112 77,
  .projected 112 78,
  .projected 112 79,
  .projected 112 80,
  .projected 112 81,
  .projected 112 82,
  .projected 112 83,
  .projected 112 84,
  .projected 112 85,
  .projected 112 86,
  .projected 112 87,
  .projected 112 88,
  .projected 112 89,
  .projected 112 90,
  .projected 112 91,
  .projected 112 92,
  .projected 112 93,
  .projected 112 94,
  .projected 112 95,
  .projected 112 96,
  .projected 112 97,
  .projected 112 98,
  .projected 112 99,
  .projected 112 100,
  .projected 112 101,
  .projected 112 102,
  .projected 112 103,
  .projected 112 104,
  .projected 112 105,
  .projected 112 106,
  .projected 112 107,
  .projected 112 108,
  .projected 112 109,
  .projected 112 110,
  .projected 112 111,
  .projected 112 112,
  .projected 112 113,
  .projected 112 114,
  .projected 112 115,
  .projected 112 116,
  .projected 112 117]

def eightModel_14370_14454 : Sat.Fmla := eightRefs_14370_14454.map eightInterpret

theorem eightMap_14370_14454 : eightRefs_14370_14454.map eightInterpret = eightModel_14370_14454 := rfl

theorem eightEq_14370_14454 : eightModel_14370_14454 = ThirteenPhaseSAT.eight_refutation.node_14370_14454 := by
  rfl

def eightRefs_14286_14454 : List (ClauseReference 52) := eightRefs_14286_14370 ++ eightRefs_14370_14454

def eightModel_14286_14454 : Sat.Fmla := eightModel_14286_14370 ++ eightModel_14370_14454

theorem eightMap_14286_14454 : eightRefs_14286_14454.map eightInterpret = eightModel_14286_14454 := by
  change (eightRefs_14286_14370 ++ eightRefs_14370_14454).map eightInterpret = eightModel_14286_14370 ++ eightModel_14370_14454
  rw [List.map_append, eightMap_14286_14370, eightMap_14370_14454]

theorem eightEq_14286_14454 : eightModel_14286_14454 = ThirteenPhaseSAT.eight_refutation.node_14286_14454 := by
  change eightModel_14286_14370 ++ eightModel_14370_14454 =
    ThirteenPhaseSAT.eight_refutation.node_14286_14370 ++
      ThirteenPhaseSAT.eight_refutation.node_14370_14454
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14286_14370 eightEq_14370_14454

def eightRefs_14118_14454 : List (ClauseReference 52) := eightRefs_14118_14286 ++ eightRefs_14286_14454

def eightModel_14118_14454 : Sat.Fmla := eightModel_14118_14286 ++ eightModel_14286_14454

theorem eightMap_14118_14454 : eightRefs_14118_14454.map eightInterpret = eightModel_14118_14454 := by
  change (eightRefs_14118_14286 ++ eightRefs_14286_14454).map eightInterpret = eightModel_14118_14286 ++ eightModel_14286_14454
  rw [List.map_append, eightMap_14118_14286, eightMap_14286_14454]

theorem eightEq_14118_14454 : eightModel_14118_14454 = ThirteenPhaseSAT.eight_refutation.node_14118_14454 := by
  change eightModel_14118_14286 ++ eightModel_14286_14454 =
    ThirteenPhaseSAT.eight_refutation.node_14118_14286 ++
      ThirteenPhaseSAT.eight_refutation.node_14286_14454
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14118_14286 eightEq_14286_14454

def eightRefs_14454_14538 : List (ClauseReference 52) := [
  .projected 112 118,
  .projected 112 119,
  .projected 112 120,
  .projected 112 121,
  .projected 112 122,
  .projected 112 123,
  .projected 112 124,
  .projected 112 125,
  .projected 112 126,
  .projected 112 127,
  .projected 113 0,
  .projected 113 1,
  .projected 113 2,
  .projected 113 3,
  .projected 113 4,
  .projected 113 5,
  .projected 113 6,
  .projected 113 7,
  .projected 113 8,
  .projected 113 9,
  .projected 113 10,
  .projected 113 11,
  .projected 113 12,
  .projected 113 13,
  .projected 113 14,
  .projected 113 15,
  .projected 113 16,
  .projected 113 17,
  .projected 113 18,
  .projected 113 19,
  .projected 113 20,
  .projected 113 21,
  .projected 113 22,
  .projected 113 23,
  .projected 113 24,
  .projected 113 25,
  .projected 113 26,
  .projected 113 27,
  .projected 113 28,
  .projected 113 29,
  .projected 113 30,
  .projected 113 31,
  .projected 113 32,
  .projected 113 33,
  .projected 113 34,
  .projected 113 35,
  .projected 113 36,
  .projected 113 37,
  .projected 113 38,
  .projected 113 39,
  .projected 113 40,
  .projected 113 41,
  .projected 113 42,
  .projected 113 43,
  .projected 113 44,
  .projected 113 45,
  .projected 113 46,
  .projected 113 47,
  .projected 113 48,
  .projected 113 49,
  .projected 113 50,
  .projected 113 51,
  .projected 113 52,
  .projected 113 53,
  .projected 113 54,
  .projected 113 55,
  .projected 113 56,
  .projected 113 57,
  .projected 113 58,
  .projected 113 59,
  .projected 113 60,
  .projected 113 61,
  .projected 113 62,
  .projected 113 63,
  .projected 113 64,
  .projected 113 65,
  .projected 113 66,
  .projected 113 67,
  .projected 113 68,
  .projected 113 69,
  .projected 113 70,
  .projected 113 71,
  .projected 113 72,
  .projected 113 73]

def eightModel_14454_14538 : Sat.Fmla := eightRefs_14454_14538.map eightInterpret

theorem eightMap_14454_14538 : eightRefs_14454_14538.map eightInterpret = eightModel_14454_14538 := rfl

theorem eightEq_14454_14538 : eightModel_14454_14538 = ThirteenPhaseSAT.eight_refutation.node_14454_14538 := by
  rfl

def eightRefs_14538_14622 : List (ClauseReference 52) := [
  .projected 113 74,
  .projected 113 75,
  .projected 113 76,
  .projected 113 77,
  .projected 113 78,
  .projected 113 79,
  .projected 113 80,
  .projected 113 81,
  .projected 113 82,
  .projected 113 83,
  .projected 113 84,
  .projected 113 85,
  .projected 113 86,
  .projected 113 87,
  .projected 113 88,
  .projected 113 89,
  .projected 113 90,
  .projected 113 91,
  .projected 113 92,
  .projected 113 93,
  .projected 113 94,
  .projected 113 95,
  .projected 113 96,
  .projected 113 97,
  .projected 113 98,
  .projected 113 99,
  .projected 113 100,
  .projected 113 101,
  .projected 113 102,
  .projected 113 103,
  .projected 113 104,
  .projected 113 105,
  .projected 113 106,
  .projected 113 107,
  .projected 113 108,
  .projected 113 109,
  .projected 113 110,
  .projected 113 111,
  .projected 113 112,
  .projected 113 113,
  .projected 113 114,
  .projected 113 115,
  .projected 113 116,
  .projected 113 117,
  .projected 113 118,
  .projected 113 119,
  .projected 113 120,
  .projected 113 121,
  .projected 113 122,
  .projected 113 123,
  .projected 113 124,
  .projected 113 125,
  .projected 113 126,
  .projected 113 127,
  .projected 114 0,
  .projected 114 1,
  .projected 114 2,
  .projected 114 3,
  .projected 114 4,
  .projected 114 5,
  .projected 114 6,
  .projected 114 7,
  .projected 114 8,
  .projected 114 9,
  .projected 114 10,
  .projected 114 11,
  .projected 114 12,
  .projected 114 13,
  .projected 114 14,
  .projected 114 15,
  .projected 114 16,
  .projected 114 17,
  .projected 114 18,
  .projected 114 19,
  .projected 114 20,
  .projected 114 21,
  .projected 114 22,
  .projected 114 23,
  .projected 114 24,
  .projected 114 25,
  .projected 114 26,
  .projected 114 27,
  .projected 114 28,
  .projected 114 29]

def eightModel_14538_14622 : Sat.Fmla := eightRefs_14538_14622.map eightInterpret

theorem eightMap_14538_14622 : eightRefs_14538_14622.map eightInterpret = eightModel_14538_14622 := rfl

theorem eightEq_14538_14622 : eightModel_14538_14622 = ThirteenPhaseSAT.eight_refutation.node_14538_14622 := by
  rfl

def eightRefs_14454_14622 : List (ClauseReference 52) := eightRefs_14454_14538 ++ eightRefs_14538_14622

def eightModel_14454_14622 : Sat.Fmla := eightModel_14454_14538 ++ eightModel_14538_14622

theorem eightMap_14454_14622 : eightRefs_14454_14622.map eightInterpret = eightModel_14454_14622 := by
  change (eightRefs_14454_14538 ++ eightRefs_14538_14622).map eightInterpret = eightModel_14454_14538 ++ eightModel_14538_14622
  rw [List.map_append, eightMap_14454_14538, eightMap_14538_14622]

theorem eightEq_14454_14622 : eightModel_14454_14622 = ThirteenPhaseSAT.eight_refutation.node_14454_14622 := by
  change eightModel_14454_14538 ++ eightModel_14538_14622 =
    ThirteenPhaseSAT.eight_refutation.node_14454_14538 ++
      ThirteenPhaseSAT.eight_refutation.node_14538_14622
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14454_14538 eightEq_14538_14622

def eightRefs_14622_14706 : List (ClauseReference 52) := [
  .projected 114 30,
  .projected 114 31,
  .projected 114 32,
  .projected 114 33,
  .projected 114 34,
  .projected 114 35,
  .projected 114 36,
  .projected 114 37,
  .projected 114 38,
  .projected 114 39,
  .projected 114 40,
  .projected 114 41,
  .projected 114 42,
  .projected 114 43,
  .projected 114 44,
  .projected 114 45,
  .projected 114 46,
  .projected 114 47,
  .projected 114 48,
  .projected 114 49,
  .projected 114 50,
  .projected 114 51,
  .projected 114 52,
  .projected 114 53,
  .projected 114 54,
  .projected 114 55,
  .projected 114 56,
  .projected 114 57,
  .projected 114 58,
  .projected 114 59,
  .projected 114 60,
  .projected 114 61,
  .projected 114 62,
  .projected 114 63,
  .projected 114 64,
  .projected 114 65,
  .projected 114 66,
  .projected 114 67,
  .projected 114 68,
  .projected 114 69,
  .projected 114 70,
  .projected 114 71,
  .projected 114 72,
  .projected 114 73,
  .projected 114 74,
  .projected 114 75,
  .projected 114 76,
  .projected 114 77,
  .projected 114 78,
  .projected 114 79,
  .projected 114 80,
  .projected 114 81,
  .projected 114 82,
  .projected 114 83,
  .projected 114 84,
  .projected 114 85,
  .projected 114 86,
  .projected 114 87,
  .projected 114 88,
  .projected 114 89,
  .projected 114 90,
  .projected 114 91,
  .projected 114 92,
  .projected 114 93,
  .projected 114 94,
  .projected 114 95,
  .projected 114 96,
  .projected 114 97,
  .projected 114 98,
  .projected 114 99,
  .projected 114 100,
  .projected 114 101,
  .projected 114 102,
  .projected 114 103,
  .projected 114 104,
  .projected 114 105,
  .projected 114 106,
  .projected 114 107,
  .projected 114 108,
  .projected 114 109,
  .projected 114 110,
  .projected 114 111,
  .projected 114 112,
  .projected 114 113]

def eightModel_14622_14706 : Sat.Fmla := eightRefs_14622_14706.map eightInterpret

theorem eightMap_14622_14706 : eightRefs_14622_14706.map eightInterpret = eightModel_14622_14706 := rfl

theorem eightEq_14622_14706 : eightModel_14622_14706 = ThirteenPhaseSAT.eight_refutation.node_14622_14706 := by
  rfl

def eightRefs_14706_14790 : List (ClauseReference 52) := [
  .projected 114 114,
  .projected 114 115,
  .projected 114 116,
  .projected 114 117,
  .projected 114 118,
  .projected 114 119,
  .projected 114 120,
  .projected 114 121,
  .projected 114 122,
  .projected 114 123,
  .projected 114 124,
  .projected 114 125,
  .projected 114 126,
  .projected 114 127,
  .projected 115 0,
  .projected 115 1,
  .projected 115 2,
  .projected 115 3,
  .projected 115 4,
  .projected 115 5,
  .projected 115 6,
  .projected 115 7,
  .projected 115 8,
  .projected 115 9,
  .projected 115 10,
  .projected 115 11,
  .projected 115 12,
  .projected 115 13,
  .projected 115 14,
  .projected 115 15,
  .projected 115 16,
  .projected 115 17,
  .projected 115 18,
  .projected 115 19,
  .projected 115 20,
  .projected 115 21,
  .projected 115 22,
  .projected 115 23,
  .projected 115 24,
  .projected 115 25,
  .projected 115 26,
  .projected 115 27,
  .projected 115 28,
  .projected 115 29,
  .projected 115 30,
  .projected 115 31,
  .projected 115 32,
  .projected 115 33,
  .projected 115 34,
  .projected 115 35,
  .projected 115 36,
  .projected 115 37,
  .projected 115 38,
  .projected 115 39,
  .projected 115 40,
  .projected 115 41,
  .projected 115 42,
  .projected 115 43,
  .projected 115 44,
  .projected 115 45,
  .projected 115 46,
  .projected 115 47,
  .projected 115 48,
  .projected 115 49,
  .projected 115 50,
  .projected 115 51,
  .projected 115 52,
  .projected 115 53,
  .projected 115 54,
  .projected 115 55,
  .projected 115 56,
  .projected 115 57,
  .projected 115 58,
  .projected 115 59,
  .projected 115 60,
  .projected 115 61,
  .projected 115 62,
  .projected 115 63,
  .projected 115 64,
  .projected 115 65,
  .projected 115 66,
  .projected 115 67,
  .projected 115 68,
  .projected 115 69]

def eightModel_14706_14790 : Sat.Fmla := eightRefs_14706_14790.map eightInterpret

theorem eightMap_14706_14790 : eightRefs_14706_14790.map eightInterpret = eightModel_14706_14790 := rfl

theorem eightEq_14706_14790 : eightModel_14706_14790 = ThirteenPhaseSAT.eight_refutation.node_14706_14790 := by
  rfl

def eightRefs_14622_14790 : List (ClauseReference 52) := eightRefs_14622_14706 ++ eightRefs_14706_14790

def eightModel_14622_14790 : Sat.Fmla := eightModel_14622_14706 ++ eightModel_14706_14790

theorem eightMap_14622_14790 : eightRefs_14622_14790.map eightInterpret = eightModel_14622_14790 := by
  change (eightRefs_14622_14706 ++ eightRefs_14706_14790).map eightInterpret = eightModel_14622_14706 ++ eightModel_14706_14790
  rw [List.map_append, eightMap_14622_14706, eightMap_14706_14790]

theorem eightEq_14622_14790 : eightModel_14622_14790 = ThirteenPhaseSAT.eight_refutation.node_14622_14790 := by
  change eightModel_14622_14706 ++ eightModel_14706_14790 =
    ThirteenPhaseSAT.eight_refutation.node_14622_14706 ++
      ThirteenPhaseSAT.eight_refutation.node_14706_14790
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14622_14706 eightEq_14706_14790

def eightRefs_14454_14790 : List (ClauseReference 52) := eightRefs_14454_14622 ++ eightRefs_14622_14790

def eightModel_14454_14790 : Sat.Fmla := eightModel_14454_14622 ++ eightModel_14622_14790

theorem eightMap_14454_14790 : eightRefs_14454_14790.map eightInterpret = eightModel_14454_14790 := by
  change (eightRefs_14454_14622 ++ eightRefs_14622_14790).map eightInterpret = eightModel_14454_14622 ++ eightModel_14622_14790
  rw [List.map_append, eightMap_14454_14622, eightMap_14622_14790]

theorem eightEq_14454_14790 : eightModel_14454_14790 = ThirteenPhaseSAT.eight_refutation.node_14454_14790 := by
  change eightModel_14454_14622 ++ eightModel_14622_14790 =
    ThirteenPhaseSAT.eight_refutation.node_14454_14622 ++
      ThirteenPhaseSAT.eight_refutation.node_14622_14790
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14454_14622 eightEq_14622_14790

def eightRefs_14118_14790 : List (ClauseReference 52) := eightRefs_14118_14454 ++ eightRefs_14454_14790

def eightModel_14118_14790 : Sat.Fmla := eightModel_14118_14454 ++ eightModel_14454_14790

theorem eightMap_14118_14790 : eightRefs_14118_14790.map eightInterpret = eightModel_14118_14790 := by
  change (eightRefs_14118_14454 ++ eightRefs_14454_14790).map eightInterpret = eightModel_14118_14454 ++ eightModel_14454_14790
  rw [List.map_append, eightMap_14118_14454, eightMap_14454_14790]

theorem eightEq_14118_14790 : eightModel_14118_14790 = ThirteenPhaseSAT.eight_refutation.node_14118_14790 := by
  change eightModel_14118_14454 ++ eightModel_14454_14790 =
    ThirteenPhaseSAT.eight_refutation.node_14118_14454 ++
      ThirteenPhaseSAT.eight_refutation.node_14454_14790
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14118_14454 eightEq_14454_14790

def eightRefs_13446_14790 : List (ClauseReference 52) := eightRefs_13446_14118 ++ eightRefs_14118_14790

def eightModel_13446_14790 : Sat.Fmla := eightModel_13446_14118 ++ eightModel_14118_14790

theorem eightMap_13446_14790 : eightRefs_13446_14790.map eightInterpret = eightModel_13446_14790 := by
  change (eightRefs_13446_14118 ++ eightRefs_14118_14790).map eightInterpret = eightModel_13446_14118 ++ eightModel_14118_14790
  rw [List.map_append, eightMap_13446_14118, eightMap_14118_14790]

theorem eightEq_13446_14790 : eightModel_13446_14790 = ThirteenPhaseSAT.eight_refutation.node_13446_14790 := by
  change eightModel_13446_14118 ++ eightModel_14118_14790 =
    ThirteenPhaseSAT.eight_refutation.node_13446_14118 ++
      ThirteenPhaseSAT.eight_refutation.node_14118_14790
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13446_14118 eightEq_14118_14790

def eightRefs_14790_14874 : List (ClauseReference 52) := [
  .projected 115 70,
  .projected 115 71,
  .projected 115 72,
  .projected 115 73,
  .projected 115 74,
  .projected 115 75,
  .projected 115 76,
  .projected 115 77,
  .projected 115 78,
  .projected 115 79,
  .projected 115 80,
  .projected 115 81,
  .projected 115 82,
  .projected 115 83,
  .projected 115 84,
  .projected 115 85,
  .projected 115 86,
  .projected 115 87,
  .projected 115 88,
  .projected 115 89,
  .projected 115 90,
  .projected 115 91,
  .projected 115 92,
  .projected 115 93,
  .projected 115 94,
  .projected 115 95,
  .projected 115 96,
  .projected 115 97,
  .projected 115 98,
  .projected 115 99,
  .projected 115 100,
  .projected 115 101,
  .projected 115 102,
  .projected 115 103,
  .projected 115 104,
  .projected 115 105,
  .projected 115 106,
  .projected 115 107,
  .projected 115 108,
  .projected 115 109,
  .projected 115 110,
  .projected 115 111,
  .projected 115 112,
  .projected 115 113,
  .projected 115 114,
  .projected 115 115,
  .projected 115 116,
  .projected 115 117,
  .projected 115 118,
  .projected 115 119,
  .projected 115 120,
  .projected 115 121,
  .projected 115 122,
  .projected 115 123,
  .projected 115 124,
  .projected 115 125,
  .projected 115 126,
  .projected 115 127,
  .projected 116 0,
  .projected 116 1,
  .projected 116 2,
  .projected 116 3,
  .projected 116 4,
  .projected 116 5,
  .projected 116 6,
  .projected 116 7,
  .projected 116 8,
  .projected 116 9,
  .projected 116 10,
  .projected 116 11,
  .projected 116 12,
  .projected 116 13,
  .projected 116 14,
  .projected 116 15,
  .projected 116 16,
  .projected 116 17,
  .projected 116 18,
  .projected 116 19,
  .projected 116 20,
  .projected 116 21,
  .projected 116 22,
  .projected 116 23,
  .projected 116 24,
  .projected 116 25]

def eightModel_14790_14874 : Sat.Fmla := eightRefs_14790_14874.map eightInterpret

theorem eightMap_14790_14874 : eightRefs_14790_14874.map eightInterpret = eightModel_14790_14874 := rfl

theorem eightEq_14790_14874 : eightModel_14790_14874 = ThirteenPhaseSAT.eight_refutation.node_14790_14874 := by
  rfl

def eightRefs_14874_14958 : List (ClauseReference 52) := [
  .projected 116 26,
  .projected 116 27,
  .projected 116 28,
  .projected 116 29,
  .projected 116 30,
  .projected 116 31,
  .projected 116 32,
  .projected 116 33,
  .projected 116 34,
  .projected 116 35,
  .projected 116 36,
  .projected 116 37,
  .projected 116 38,
  .projected 116 39,
  .projected 116 40,
  .projected 116 41,
  .projected 116 42,
  .projected 116 43,
  .projected 116 44,
  .projected 116 45,
  .projected 116 46,
  .projected 116 47,
  .projected 116 48,
  .projected 116 49,
  .projected 116 50,
  .projected 116 51,
  .projected 116 52,
  .projected 116 53,
  .projected 116 54,
  .projected 116 55,
  .projected 116 56,
  .projected 116 57,
  .projected 116 58,
  .projected 116 59,
  .projected 116 60,
  .projected 116 61,
  .projected 116 62,
  .projected 116 63,
  .projected 116 64,
  .projected 116 65,
  .projected 116 66,
  .projected 116 67,
  .projected 116 68,
  .projected 116 69,
  .projected 116 70,
  .projected 116 71,
  .projected 116 72,
  .projected 116 73,
  .projected 116 74,
  .projected 116 75,
  .projected 116 76,
  .projected 116 77,
  .projected 116 78,
  .projected 116 79,
  .projected 116 80,
  .projected 116 81,
  .projected 116 82,
  .projected 116 83,
  .projected 116 84,
  .projected 116 85,
  .projected 116 86,
  .projected 116 87,
  .projected 116 88,
  .projected 116 89,
  .projected 116 90,
  .projected 116 91,
  .projected 116 92,
  .projected 116 93,
  .projected 116 94,
  .projected 116 95,
  .projected 116 96,
  .projected 116 97,
  .projected 116 98,
  .projected 116 99,
  .projected 116 100,
  .projected 116 101,
  .projected 116 102,
  .projected 116 103,
  .projected 116 104,
  .projected 116 105,
  .projected 116 106,
  .projected 116 107,
  .projected 116 108,
  .projected 116 109]

def eightModel_14874_14958 : Sat.Fmla := eightRefs_14874_14958.map eightInterpret

theorem eightMap_14874_14958 : eightRefs_14874_14958.map eightInterpret = eightModel_14874_14958 := rfl

theorem eightEq_14874_14958 : eightModel_14874_14958 = ThirteenPhaseSAT.eight_refutation.node_14874_14958 := by
  rfl

def eightRefs_14790_14958 : List (ClauseReference 52) := eightRefs_14790_14874 ++ eightRefs_14874_14958

def eightModel_14790_14958 : Sat.Fmla := eightModel_14790_14874 ++ eightModel_14874_14958

theorem eightMap_14790_14958 : eightRefs_14790_14958.map eightInterpret = eightModel_14790_14958 := by
  change (eightRefs_14790_14874 ++ eightRefs_14874_14958).map eightInterpret = eightModel_14790_14874 ++ eightModel_14874_14958
  rw [List.map_append, eightMap_14790_14874, eightMap_14874_14958]

theorem eightEq_14790_14958 : eightModel_14790_14958 = ThirteenPhaseSAT.eight_refutation.node_14790_14958 := by
  change eightModel_14790_14874 ++ eightModel_14874_14958 =
    ThirteenPhaseSAT.eight_refutation.node_14790_14874 ++
      ThirteenPhaseSAT.eight_refutation.node_14874_14958
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14790_14874 eightEq_14874_14958

def eightRefs_14958_15042 : List (ClauseReference 52) := [
  .projected 116 110,
  .projected 116 111,
  .projected 116 112,
  .projected 116 113,
  .projected 116 114,
  .projected 116 115,
  .projected 116 116,
  .projected 116 117,
  .projected 116 118,
  .projected 116 119,
  .projected 116 120,
  .projected 116 121,
  .projected 116 122,
  .projected 116 123,
  .projected 116 124,
  .projected 116 125,
  .projected 116 126,
  .projected 116 127,
  .projected 117 0,
  .projected 117 1,
  .projected 117 2,
  .projected 117 3,
  .projected 117 4,
  .projected 117 5,
  .projected 117 6,
  .projected 117 7,
  .projected 117 8,
  .projected 117 9,
  .projected 117 10,
  .projected 117 11,
  .projected 117 12,
  .projected 117 13,
  .projected 117 14,
  .projected 117 15,
  .projected 117 16,
  .projected 117 17,
  .projected 117 18,
  .projected 117 19,
  .projected 117 20,
  .projected 117 21,
  .projected 117 22,
  .projected 117 23,
  .projected 117 24,
  .projected 117 25,
  .projected 117 26,
  .projected 117 27,
  .projected 117 28,
  .projected 117 29,
  .projected 117 30,
  .projected 117 31,
  .projected 117 32,
  .projected 117 33,
  .projected 117 34,
  .projected 117 35,
  .projected 117 36,
  .projected 117 37,
  .projected 117 38,
  .projected 117 39,
  .projected 117 40,
  .projected 117 41,
  .projected 117 42,
  .projected 117 43,
  .projected 117 44,
  .projected 117 45,
  .projected 117 46,
  .projected 117 47,
  .projected 117 48,
  .projected 117 49,
  .projected 117 50,
  .projected 117 51,
  .projected 117 52,
  .projected 117 53,
  .projected 117 54,
  .projected 117 55,
  .projected 117 56,
  .projected 117 57,
  .projected 117 58,
  .projected 117 59,
  .projected 117 60,
  .projected 117 61,
  .projected 117 62,
  .projected 117 63,
  .projected 117 64,
  .projected 117 65]

def eightModel_14958_15042 : Sat.Fmla := eightRefs_14958_15042.map eightInterpret

theorem eightMap_14958_15042 : eightRefs_14958_15042.map eightInterpret = eightModel_14958_15042 := rfl

theorem eightEq_14958_15042 : eightModel_14958_15042 = ThirteenPhaseSAT.eight_refutation.node_14958_15042 := by
  rfl

def eightRefs_15042_15126 : List (ClauseReference 52) := [
  .projected 117 66,
  .projected 117 67,
  .projected 117 68,
  .projected 117 69,
  .projected 117 70,
  .projected 117 71,
  .projected 117 72,
  .projected 117 73,
  .projected 117 74,
  .projected 117 75,
  .projected 117 76,
  .projected 117 77,
  .projected 117 78,
  .projected 117 79,
  .projected 117 80,
  .projected 117 81,
  .projected 117 82,
  .projected 117 83,
  .projected 117 84,
  .projected 117 85,
  .projected 117 86,
  .projected 117 87,
  .projected 117 88,
  .projected 117 89,
  .projected 117 90,
  .projected 117 91,
  .projected 117 92,
  .projected 117 93,
  .projected 117 94,
  .projected 117 95,
  .projected 117 96,
  .projected 117 97,
  .projected 117 98,
  .projected 117 99,
  .projected 117 100,
  .projected 117 101,
  .projected 117 102,
  .projected 117 103,
  .projected 117 104,
  .projected 117 105,
  .projected 117 106,
  .projected 117 107,
  .projected 117 108,
  .projected 117 109,
  .projected 117 110,
  .projected 117 111,
  .projected 117 112,
  .projected 117 113,
  .projected 117 114,
  .projected 117 115,
  .projected 117 116,
  .projected 117 117,
  .projected 117 118,
  .projected 117 119,
  .projected 117 120,
  .projected 117 121,
  .projected 117 122,
  .projected 117 123,
  .projected 117 124,
  .projected 117 125,
  .projected 117 126,
  .projected 117 127,
  .projected 118 0,
  .projected 118 1,
  .projected 118 2,
  .projected 118 3,
  .projected 118 4,
  .projected 118 5,
  .projected 118 6,
  .projected 118 7,
  .projected 118 8,
  .projected 118 9,
  .projected 118 10,
  .projected 118 11,
  .projected 118 12,
  .projected 118 13,
  .projected 118 14,
  .projected 118 15,
  .projected 118 16,
  .projected 118 17,
  .projected 118 18,
  .projected 118 19,
  .projected 118 20,
  .projected 118 21]

def eightModel_15042_15126 : Sat.Fmla := eightRefs_15042_15126.map eightInterpret

theorem eightMap_15042_15126 : eightRefs_15042_15126.map eightInterpret = eightModel_15042_15126 := rfl

theorem eightEq_15042_15126 : eightModel_15042_15126 = ThirteenPhaseSAT.eight_refutation.node_15042_15126 := by
  rfl

def eightRefs_14958_15126 : List (ClauseReference 52) := eightRefs_14958_15042 ++ eightRefs_15042_15126

def eightModel_14958_15126 : Sat.Fmla := eightModel_14958_15042 ++ eightModel_15042_15126

theorem eightMap_14958_15126 : eightRefs_14958_15126.map eightInterpret = eightModel_14958_15126 := by
  change (eightRefs_14958_15042 ++ eightRefs_15042_15126).map eightInterpret = eightModel_14958_15042 ++ eightModel_15042_15126
  rw [List.map_append, eightMap_14958_15042, eightMap_15042_15126]

theorem eightEq_14958_15126 : eightModel_14958_15126 = ThirteenPhaseSAT.eight_refutation.node_14958_15126 := by
  change eightModel_14958_15042 ++ eightModel_15042_15126 =
    ThirteenPhaseSAT.eight_refutation.node_14958_15042 ++
      ThirteenPhaseSAT.eight_refutation.node_15042_15126
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14958_15042 eightEq_15042_15126

def eightRefs_14790_15126 : List (ClauseReference 52) := eightRefs_14790_14958 ++ eightRefs_14958_15126

def eightModel_14790_15126 : Sat.Fmla := eightModel_14790_14958 ++ eightModel_14958_15126

theorem eightMap_14790_15126 : eightRefs_14790_15126.map eightInterpret = eightModel_14790_15126 := by
  change (eightRefs_14790_14958 ++ eightRefs_14958_15126).map eightInterpret = eightModel_14790_14958 ++ eightModel_14958_15126
  rw [List.map_append, eightMap_14790_14958, eightMap_14958_15126]

theorem eightEq_14790_15126 : eightModel_14790_15126 = ThirteenPhaseSAT.eight_refutation.node_14790_15126 := by
  change eightModel_14790_14958 ++ eightModel_14958_15126 =
    ThirteenPhaseSAT.eight_refutation.node_14790_14958 ++
      ThirteenPhaseSAT.eight_refutation.node_14958_15126
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14790_14958 eightEq_14958_15126

def eightRefs_15126_15210 : List (ClauseReference 52) := [
  .projected 118 22,
  .projected 118 23,
  .projected 118 24,
  .projected 118 25,
  .projected 118 26,
  .projected 118 27,
  .projected 118 28,
  .projected 118 29,
  .projected 118 30,
  .projected 118 31,
  .projected 118 32,
  .projected 118 33,
  .projected 118 34,
  .projected 118 35,
  .projected 118 36,
  .projected 118 37,
  .projected 118 38,
  .projected 118 39,
  .projected 118 40,
  .projected 118 41,
  .projected 118 42,
  .projected 118 43,
  .projected 118 44,
  .projected 118 45,
  .projected 118 46,
  .projected 118 47,
  .projected 118 48,
  .projected 118 49,
  .projected 118 50,
  .projected 118 51,
  .projected 118 52,
  .projected 118 53,
  .projected 118 54,
  .projected 118 55,
  .projected 118 56,
  .projected 118 57,
  .projected 118 58,
  .projected 118 59,
  .projected 118 60,
  .projected 118 61,
  .projected 118 62,
  .projected 118 63,
  .projected 118 64,
  .projected 118 65,
  .projected 118 66,
  .projected 118 67,
  .projected 118 68,
  .projected 118 69,
  .projected 118 70,
  .projected 118 71,
  .projected 118 72,
  .projected 118 73,
  .projected 118 74,
  .projected 118 75,
  .projected 118 76,
  .projected 118 77,
  .projected 118 78,
  .projected 118 79,
  .projected 118 80,
  .projected 118 81,
  .projected 118 82,
  .projected 118 83,
  .projected 118 84,
  .projected 118 85,
  .projected 118 86,
  .projected 118 87,
  .projected 118 88,
  .projected 118 89,
  .projected 118 90,
  .projected 118 91,
  .projected 118 92,
  .projected 118 93,
  .projected 118 94,
  .projected 118 95,
  .projected 118 96,
  .projected 118 97,
  .projected 118 98,
  .projected 118 99,
  .projected 118 100,
  .projected 118 101,
  .projected 118 102,
  .projected 118 103,
  .projected 118 104,
  .projected 118 105]

def eightModel_15126_15210 : Sat.Fmla := eightRefs_15126_15210.map eightInterpret

theorem eightMap_15126_15210 : eightRefs_15126_15210.map eightInterpret = eightModel_15126_15210 := rfl

theorem eightEq_15126_15210 : eightModel_15126_15210 = ThirteenPhaseSAT.eight_refutation.node_15126_15210 := by
  rfl

def eightRefs_15210_15294 : List (ClauseReference 52) := [
  .projected 118 106,
  .projected 118 107,
  .projected 118 108,
  .projected 118 109,
  .projected 118 110,
  .projected 118 111,
  .projected 118 112,
  .projected 118 113,
  .projected 118 114,
  .projected 118 115,
  .projected 118 116,
  .projected 118 117,
  .projected 118 118,
  .projected 118 119,
  .projected 118 120,
  .projected 118 121,
  .projected 118 122,
  .projected 118 123,
  .projected 118 124,
  .projected 118 125,
  .projected 118 126,
  .projected 118 127,
  .projected 119 0,
  .projected 119 1,
  .projected 119 2,
  .projected 119 3,
  .projected 119 4,
  .projected 119 5,
  .projected 119 6,
  .projected 119 7,
  .projected 119 8,
  .projected 119 9,
  .projected 119 10,
  .projected 119 11,
  .projected 119 12,
  .projected 119 13,
  .projected 119 14,
  .projected 119 15,
  .projected 119 16,
  .projected 119 17,
  .projected 119 18,
  .projected 119 19,
  .projected 119 20,
  .projected 119 21,
  .projected 119 22,
  .projected 119 23,
  .projected 119 24,
  .projected 119 25,
  .projected 119 26,
  .projected 119 27,
  .projected 119 28,
  .projected 119 29,
  .projected 119 30,
  .projected 119 31,
  .projected 119 32,
  .projected 119 33,
  .projected 119 34,
  .projected 119 35,
  .projected 119 36,
  .projected 119 37,
  .projected 119 38,
  .projected 119 39,
  .projected 119 40,
  .projected 119 41,
  .projected 119 42,
  .projected 119 43,
  .projected 119 44,
  .projected 119 45,
  .projected 119 46,
  .projected 119 47,
  .projected 119 48,
  .projected 119 49,
  .projected 119 50,
  .projected 119 51,
  .projected 119 52,
  .projected 119 53,
  .projected 119 54,
  .projected 119 55,
  .projected 119 56,
  .projected 119 57,
  .projected 119 58,
  .projected 119 59,
  .projected 119 60,
  .projected 119 61]

def eightModel_15210_15294 : Sat.Fmla := eightRefs_15210_15294.map eightInterpret

theorem eightMap_15210_15294 : eightRefs_15210_15294.map eightInterpret = eightModel_15210_15294 := rfl

theorem eightEq_15210_15294 : eightModel_15210_15294 = ThirteenPhaseSAT.eight_refutation.node_15210_15294 := by
  rfl

def eightRefs_15126_15294 : List (ClauseReference 52) := eightRefs_15126_15210 ++ eightRefs_15210_15294

def eightModel_15126_15294 : Sat.Fmla := eightModel_15126_15210 ++ eightModel_15210_15294

theorem eightMap_15126_15294 : eightRefs_15126_15294.map eightInterpret = eightModel_15126_15294 := by
  change (eightRefs_15126_15210 ++ eightRefs_15210_15294).map eightInterpret = eightModel_15126_15210 ++ eightModel_15210_15294
  rw [List.map_append, eightMap_15126_15210, eightMap_15210_15294]

theorem eightEq_15126_15294 : eightModel_15126_15294 = ThirteenPhaseSAT.eight_refutation.node_15126_15294 := by
  change eightModel_15126_15210 ++ eightModel_15210_15294 =
    ThirteenPhaseSAT.eight_refutation.node_15126_15210 ++
      ThirteenPhaseSAT.eight_refutation.node_15210_15294
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15126_15210 eightEq_15210_15294

def eightRefs_15294_15378 : List (ClauseReference 52) := [
  .projected 119 62,
  .projected 119 63,
  .projected 119 64,
  .projected 119 65,
  .projected 119 66,
  .projected 119 67,
  .projected 119 68,
  .projected 119 69,
  .projected 119 70,
  .projected 119 71,
  .projected 119 72,
  .projected 119 73,
  .projected 119 74,
  .projected 119 75,
  .projected 119 76,
  .projected 119 77,
  .projected 119 78,
  .projected 119 79,
  .projected 119 80,
  .projected 119 81,
  .projected 119 82,
  .projected 119 83,
  .projected 119 84,
  .projected 119 85,
  .projected 119 86,
  .projected 119 87,
  .projected 119 88,
  .projected 119 89,
  .projected 119 90,
  .projected 119 91,
  .projected 119 92,
  .projected 119 93,
  .projected 119 94,
  .projected 119 95,
  .projected 119 96,
  .projected 119 97,
  .projected 119 98,
  .projected 119 99,
  .projected 119 100,
  .projected 119 101,
  .projected 119 102,
  .projected 119 103,
  .projected 119 104,
  .projected 119 105,
  .projected 119 106,
  .projected 119 107,
  .projected 119 108,
  .projected 119 109,
  .projected 119 110,
  .projected 119 111,
  .projected 119 112,
  .projected 119 113,
  .projected 119 114,
  .projected 119 115,
  .projected 119 116,
  .projected 119 117,
  .projected 119 118,
  .projected 119 119,
  .projected 119 120,
  .projected 119 121,
  .projected 119 122,
  .projected 119 123,
  .projected 119 124,
  .projected 119 125,
  .projected 119 126,
  .projected 119 127,
  .projected 120 0,
  .projected 120 1,
  .projected 120 2,
  .projected 120 3,
  .projected 120 4,
  .projected 120 5,
  .projected 120 6,
  .projected 120 7,
  .projected 120 8,
  .projected 120 9,
  .projected 120 10,
  .projected 120 11,
  .projected 120 12,
  .projected 120 13,
  .projected 120 14,
  .projected 120 15,
  .projected 120 16,
  .projected 120 17]

def eightModel_15294_15378 : Sat.Fmla := eightRefs_15294_15378.map eightInterpret

theorem eightMap_15294_15378 : eightRefs_15294_15378.map eightInterpret = eightModel_15294_15378 := rfl

theorem eightEq_15294_15378 : eightModel_15294_15378 = ThirteenPhaseSAT.eight_refutation.node_15294_15378 := by
  rfl

def eightRefs_15378_15462 : List (ClauseReference 52) := [
  .projected 120 18,
  .projected 120 19,
  .projected 120 20,
  .projected 120 21,
  .projected 120 22,
  .projected 120 23,
  .projected 120 24,
  .projected 120 25,
  .projected 120 26,
  .projected 120 27,
  .projected 120 28,
  .projected 120 29,
  .projected 120 30,
  .projected 120 31,
  .projected 120 32,
  .projected 120 33,
  .projected 120 34,
  .projected 120 35,
  .projected 120 36,
  .projected 120 37,
  .projected 120 38,
  .projected 120 39,
  .projected 120 40,
  .projected 120 41,
  .projected 120 42,
  .projected 120 43,
  .projected 120 44,
  .projected 120 45,
  .projected 120 46,
  .projected 120 47,
  .projected 120 48,
  .projected 120 49,
  .projected 120 50,
  .projected 120 51,
  .projected 120 52,
  .projected 120 53,
  .projected 120 54,
  .projected 120 55,
  .projected 120 56,
  .projected 120 57,
  .projected 120 58,
  .projected 120 59,
  .projected 120 60,
  .projected 120 61,
  .projected 120 62,
  .projected 120 63,
  .projected 120 64,
  .projected 120 65,
  .projected 120 66,
  .projected 120 67,
  .projected 120 68,
  .projected 120 69,
  .projected 120 70,
  .projected 120 71,
  .projected 120 72,
  .projected 120 73,
  .projected 120 74,
  .projected 120 75,
  .projected 120 76,
  .projected 120 77,
  .projected 120 78,
  .projected 120 79,
  .projected 120 80,
  .projected 120 81,
  .projected 120 82,
  .projected 120 83,
  .projected 120 84,
  .projected 120 85,
  .projected 120 86,
  .projected 120 87,
  .projected 120 88,
  .projected 120 89,
  .projected 120 90,
  .projected 120 91,
  .projected 120 92,
  .projected 120 93,
  .projected 120 94,
  .projected 120 95,
  .projected 120 96,
  .projected 120 97,
  .projected 120 98,
  .projected 120 99,
  .projected 120 100,
  .projected 120 101]

def eightModel_15378_15462 : Sat.Fmla := eightRefs_15378_15462.map eightInterpret

theorem eightMap_15378_15462 : eightRefs_15378_15462.map eightInterpret = eightModel_15378_15462 := rfl

theorem eightEq_15378_15462 : eightModel_15378_15462 = ThirteenPhaseSAT.eight_refutation.node_15378_15462 := by
  rfl

def eightRefs_15294_15462 : List (ClauseReference 52) := eightRefs_15294_15378 ++ eightRefs_15378_15462

def eightModel_15294_15462 : Sat.Fmla := eightModel_15294_15378 ++ eightModel_15378_15462

theorem eightMap_15294_15462 : eightRefs_15294_15462.map eightInterpret = eightModel_15294_15462 := by
  change (eightRefs_15294_15378 ++ eightRefs_15378_15462).map eightInterpret = eightModel_15294_15378 ++ eightModel_15378_15462
  rw [List.map_append, eightMap_15294_15378, eightMap_15378_15462]

theorem eightEq_15294_15462 : eightModel_15294_15462 = ThirteenPhaseSAT.eight_refutation.node_15294_15462 := by
  change eightModel_15294_15378 ++ eightModel_15378_15462 =
    ThirteenPhaseSAT.eight_refutation.node_15294_15378 ++
      ThirteenPhaseSAT.eight_refutation.node_15378_15462
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15294_15378 eightEq_15378_15462

def eightRefs_15126_15462 : List (ClauseReference 52) := eightRefs_15126_15294 ++ eightRefs_15294_15462

def eightModel_15126_15462 : Sat.Fmla := eightModel_15126_15294 ++ eightModel_15294_15462

theorem eightMap_15126_15462 : eightRefs_15126_15462.map eightInterpret = eightModel_15126_15462 := by
  change (eightRefs_15126_15294 ++ eightRefs_15294_15462).map eightInterpret = eightModel_15126_15294 ++ eightModel_15294_15462
  rw [List.map_append, eightMap_15126_15294, eightMap_15294_15462]

theorem eightEq_15126_15462 : eightModel_15126_15462 = ThirteenPhaseSAT.eight_refutation.node_15126_15462 := by
  change eightModel_15126_15294 ++ eightModel_15294_15462 =
    ThirteenPhaseSAT.eight_refutation.node_15126_15294 ++
      ThirteenPhaseSAT.eight_refutation.node_15294_15462
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15126_15294 eightEq_15294_15462

def eightRefs_14790_15462 : List (ClauseReference 52) := eightRefs_14790_15126 ++ eightRefs_15126_15462

def eightModel_14790_15462 : Sat.Fmla := eightModel_14790_15126 ++ eightModel_15126_15462

theorem eightMap_14790_15462 : eightRefs_14790_15462.map eightInterpret = eightModel_14790_15462 := by
  change (eightRefs_14790_15126 ++ eightRefs_15126_15462).map eightInterpret = eightModel_14790_15126 ++ eightModel_15126_15462
  rw [List.map_append, eightMap_14790_15126, eightMap_15126_15462]

theorem eightEq_14790_15462 : eightModel_14790_15462 = ThirteenPhaseSAT.eight_refutation.node_14790_15462 := by
  change eightModel_14790_15126 ++ eightModel_15126_15462 =
    ThirteenPhaseSAT.eight_refutation.node_14790_15126 ++
      ThirteenPhaseSAT.eight_refutation.node_15126_15462
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14790_15126 eightEq_15126_15462

def eightRefs_15462_15546 : List (ClauseReference 52) := [
  .projected 120 102,
  .projected 120 103,
  .projected 120 104,
  .projected 120 105,
  .projected 120 106,
  .projected 120 107,
  .projected 120 108,
  .projected 120 109,
  .projected 120 110,
  .projected 120 111,
  .projected 120 112,
  .projected 120 113,
  .projected 120 114,
  .projected 120 115,
  .projected 120 116,
  .projected 120 117,
  .projected 120 118,
  .projected 120 119,
  .projected 120 120,
  .projected 120 121,
  .projected 120 122,
  .projected 120 123,
  .projected 120 124,
  .projected 120 125,
  .projected 120 126,
  .projected 120 127,
  .projected 121 0,
  .projected 121 1,
  .projected 121 2,
  .projected 121 3,
  .projected 121 4,
  .projected 121 5,
  .projected 121 6,
  .projected 121 7,
  .projected 121 8,
  .projected 121 9,
  .projected 121 10,
  .projected 121 11,
  .projected 121 12,
  .projected 121 13,
  .projected 121 14,
  .projected 121 15,
  .projected 121 16,
  .projected 121 17,
  .projected 121 18,
  .projected 121 19,
  .projected 121 20,
  .projected 121 21,
  .projected 121 22,
  .projected 121 23,
  .projected 121 24,
  .projected 121 25,
  .projected 121 26,
  .projected 121 27,
  .projected 121 28,
  .projected 121 29,
  .projected 121 30,
  .projected 121 31,
  .projected 121 32,
  .projected 121 33,
  .projected 121 34,
  .projected 121 35,
  .projected 121 36,
  .projected 121 37,
  .projected 121 38,
  .projected 121 39,
  .projected 121 40,
  .projected 121 41,
  .projected 121 42,
  .projected 121 43,
  .projected 121 44,
  .projected 121 45,
  .projected 121 46,
  .projected 121 47,
  .projected 121 48,
  .projected 121 49,
  .projected 121 50,
  .projected 121 51,
  .projected 121 52,
  .projected 121 53,
  .projected 121 54,
  .projected 121 55,
  .projected 121 56,
  .projected 121 57]

def eightModel_15462_15546 : Sat.Fmla := eightRefs_15462_15546.map eightInterpret

theorem eightMap_15462_15546 : eightRefs_15462_15546.map eightInterpret = eightModel_15462_15546 := rfl

theorem eightEq_15462_15546 : eightModel_15462_15546 = ThirteenPhaseSAT.eight_refutation.node_15462_15546 := by
  rfl

def eightRefs_15546_15630 : List (ClauseReference 52) := [
  .projected 121 58,
  .projected 121 59,
  .projected 121 60,
  .projected 121 61,
  .projected 121 62,
  .projected 121 63,
  .projected 121 64,
  .projected 121 65,
  .projected 121 66,
  .projected 121 67,
  .projected 121 68,
  .projected 121 69,
  .projected 121 70,
  .projected 121 71,
  .projected 121 72,
  .projected 121 73,
  .projected 121 74,
  .projected 121 75,
  .projected 121 76,
  .projected 121 77,
  .projected 121 78,
  .projected 121 79,
  .projected 121 80,
  .projected 121 81,
  .projected 121 82,
  .projected 121 83,
  .projected 121 84,
  .projected 121 85,
  .projected 121 86,
  .projected 121 87,
  .projected 121 88,
  .projected 121 89,
  .projected 121 90,
  .projected 121 91,
  .projected 121 92,
  .projected 121 93,
  .projected 121 94,
  .projected 121 95,
  .projected 121 96,
  .projected 121 97,
  .projected 121 98,
  .projected 121 99,
  .projected 121 100,
  .projected 121 101,
  .projected 121 102,
  .projected 121 103,
  .projected 121 104,
  .projected 121 105,
  .projected 121 106,
  .projected 121 107,
  .projected 121 108,
  .projected 121 109,
  .projected 121 110,
  .projected 121 111,
  .projected 121 112,
  .projected 121 113,
  .projected 121 114,
  .projected 121 115,
  .projected 121 116,
  .projected 121 117,
  .projected 121 118,
  .projected 121 119,
  .projected 121 120,
  .projected 121 121,
  .projected 121 122,
  .projected 121 123,
  .projected 121 124,
  .projected 121 125,
  .projected 121 126,
  .projected 121 127,
  .projected 122 0,
  .projected 122 1,
  .projected 122 2,
  .projected 122 3,
  .projected 122 4,
  .projected 122 5,
  .projected 122 6,
  .projected 122 7,
  .projected 122 8,
  .projected 122 9,
  .projected 122 10,
  .projected 122 11,
  .projected 122 12,
  .projected 122 13]

def eightModel_15546_15630 : Sat.Fmla := eightRefs_15546_15630.map eightInterpret

theorem eightMap_15546_15630 : eightRefs_15546_15630.map eightInterpret = eightModel_15546_15630 := rfl

theorem eightEq_15546_15630 : eightModel_15546_15630 = ThirteenPhaseSAT.eight_refutation.node_15546_15630 := by
  rfl

def eightRefs_15462_15630 : List (ClauseReference 52) := eightRefs_15462_15546 ++ eightRefs_15546_15630

def eightModel_15462_15630 : Sat.Fmla := eightModel_15462_15546 ++ eightModel_15546_15630

theorem eightMap_15462_15630 : eightRefs_15462_15630.map eightInterpret = eightModel_15462_15630 := by
  change (eightRefs_15462_15546 ++ eightRefs_15546_15630).map eightInterpret = eightModel_15462_15546 ++ eightModel_15546_15630
  rw [List.map_append, eightMap_15462_15546, eightMap_15546_15630]

theorem eightEq_15462_15630 : eightModel_15462_15630 = ThirteenPhaseSAT.eight_refutation.node_15462_15630 := by
  change eightModel_15462_15546 ++ eightModel_15546_15630 =
    ThirteenPhaseSAT.eight_refutation.node_15462_15546 ++
      ThirteenPhaseSAT.eight_refutation.node_15546_15630
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15462_15546 eightEq_15546_15630

def eightRefs_15630_15714 : List (ClauseReference 52) := [
  .projected 122 14,
  .projected 122 15,
  .projected 122 16,
  .projected 122 17,
  .projected 122 18,
  .projected 122 19,
  .projected 122 20,
  .projected 122 21,
  .projected 122 22,
  .projected 122 23,
  .projected 122 24,
  .projected 122 25,
  .projected 122 26,
  .projected 122 27,
  .projected 122 28,
  .projected 122 29,
  .projected 122 30,
  .projected 122 31,
  .projected 122 32,
  .projected 122 33,
  .projected 122 34,
  .projected 122 35,
  .projected 122 36,
  .projected 122 37,
  .projected 122 38,
  .projected 122 39,
  .projected 122 40,
  .projected 122 41,
  .projected 122 42,
  .projected 122 43,
  .projected 122 44,
  .projected 122 45,
  .projected 122 46,
  .projected 122 47,
  .projected 122 48,
  .projected 122 49,
  .projected 122 50,
  .projected 122 51,
  .projected 122 52,
  .projected 122 53,
  .projected 122 54,
  .projected 122 55,
  .projected 122 56,
  .projected 122 57,
  .projected 122 58,
  .projected 122 59,
  .projected 122 60,
  .projected 122 61,
  .projected 122 62,
  .projected 122 63,
  .projected 122 64,
  .projected 122 65,
  .projected 122 66,
  .projected 122 67,
  .projected 122 68,
  .projected 122 69,
  .projected 122 70,
  .projected 122 71,
  .projected 122 72,
  .projected 122 73,
  .projected 122 74,
  .projected 122 75,
  .projected 122 76,
  .projected 122 77,
  .projected 122 78,
  .projected 122 79,
  .projected 122 80,
  .projected 122 81,
  .projected 122 82,
  .projected 122 83,
  .projected 122 84,
  .projected 122 85,
  .projected 122 86,
  .projected 122 87,
  .projected 122 88,
  .projected 122 89,
  .projected 122 90,
  .projected 122 91,
  .projected 122 92,
  .projected 122 93,
  .projected 122 94,
  .projected 122 95,
  .projected 122 96,
  .projected 122 97]

def eightModel_15630_15714 : Sat.Fmla := eightRefs_15630_15714.map eightInterpret

theorem eightMap_15630_15714 : eightRefs_15630_15714.map eightInterpret = eightModel_15630_15714 := rfl

theorem eightEq_15630_15714 : eightModel_15630_15714 = ThirteenPhaseSAT.eight_refutation.node_15630_15714 := by
  rfl

def eightRefs_15714_15798 : List (ClauseReference 52) := [
  .projected 122 98,
  .projected 122 99,
  .projected 122 100,
  .projected 122 101,
  .projected 122 102,
  .projected 122 103,
  .projected 122 104,
  .projected 122 105,
  .projected 122 106,
  .projected 122 107,
  .projected 122 108,
  .projected 122 109,
  .projected 122 110,
  .projected 122 111,
  .projected 122 112,
  .projected 122 113,
  .projected 122 114,
  .projected 122 115,
  .projected 122 116,
  .projected 122 117,
  .projected 122 118,
  .projected 122 119,
  .projected 122 120,
  .projected 122 121,
  .projected 122 122,
  .projected 122 123,
  .projected 122 124,
  .projected 122 125,
  .projected 122 126,
  .projected 122 127,
  .projected 123 0,
  .projected 123 1,
  .projected 123 2,
  .projected 123 3,
  .projected 123 4,
  .projected 123 5,
  .projected 123 6,
  .projected 123 7,
  .projected 123 8,
  .projected 123 9,
  .projected 123 10,
  .projected 123 11,
  .projected 123 12,
  .projected 123 13,
  .projected 123 14,
  .projected 123 15,
  .projected 123 16,
  .projected 123 17,
  .projected 123 18,
  .projected 123 19,
  .projected 123 20,
  .projected 123 21,
  .projected 123 22,
  .projected 123 23,
  .projected 123 24,
  .projected 123 25,
  .projected 123 26,
  .projected 123 27,
  .projected 123 28,
  .projected 123 29,
  .projected 123 30,
  .projected 123 31,
  .projected 123 32,
  .projected 123 33,
  .projected 123 34,
  .projected 123 35,
  .projected 123 36,
  .projected 123 37,
  .projected 123 38,
  .projected 123 39,
  .projected 123 40,
  .projected 123 41,
  .projected 123 42,
  .projected 123 43,
  .projected 123 44,
  .projected 123 45,
  .projected 123 46,
  .projected 123 47,
  .projected 123 48,
  .projected 123 49,
  .projected 123 50,
  .projected 123 51,
  .projected 123 52,
  .projected 123 53]

def eightModel_15714_15798 : Sat.Fmla := eightRefs_15714_15798.map eightInterpret

theorem eightMap_15714_15798 : eightRefs_15714_15798.map eightInterpret = eightModel_15714_15798 := rfl

theorem eightEq_15714_15798 : eightModel_15714_15798 = ThirteenPhaseSAT.eight_refutation.node_15714_15798 := by
  rfl

def eightRefs_15630_15798 : List (ClauseReference 52) := eightRefs_15630_15714 ++ eightRefs_15714_15798

def eightModel_15630_15798 : Sat.Fmla := eightModel_15630_15714 ++ eightModel_15714_15798

theorem eightMap_15630_15798 : eightRefs_15630_15798.map eightInterpret = eightModel_15630_15798 := by
  change (eightRefs_15630_15714 ++ eightRefs_15714_15798).map eightInterpret = eightModel_15630_15714 ++ eightModel_15714_15798
  rw [List.map_append, eightMap_15630_15714, eightMap_15714_15798]

theorem eightEq_15630_15798 : eightModel_15630_15798 = ThirteenPhaseSAT.eight_refutation.node_15630_15798 := by
  change eightModel_15630_15714 ++ eightModel_15714_15798 =
    ThirteenPhaseSAT.eight_refutation.node_15630_15714 ++
      ThirteenPhaseSAT.eight_refutation.node_15714_15798
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15630_15714 eightEq_15714_15798

def eightRefs_15462_15798 : List (ClauseReference 52) := eightRefs_15462_15630 ++ eightRefs_15630_15798

def eightModel_15462_15798 : Sat.Fmla := eightModel_15462_15630 ++ eightModel_15630_15798

theorem eightMap_15462_15798 : eightRefs_15462_15798.map eightInterpret = eightModel_15462_15798 := by
  change (eightRefs_15462_15630 ++ eightRefs_15630_15798).map eightInterpret = eightModel_15462_15630 ++ eightModel_15630_15798
  rw [List.map_append, eightMap_15462_15630, eightMap_15630_15798]

theorem eightEq_15462_15798 : eightModel_15462_15798 = ThirteenPhaseSAT.eight_refutation.node_15462_15798 := by
  change eightModel_15462_15630 ++ eightModel_15630_15798 =
    ThirteenPhaseSAT.eight_refutation.node_15462_15630 ++
      ThirteenPhaseSAT.eight_refutation.node_15630_15798
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15462_15630 eightEq_15630_15798

def eightRefs_15798_15882 : List (ClauseReference 52) := [
  .projected 123 54,
  .projected 123 55,
  .projected 123 56,
  .projected 123 57,
  .projected 123 58,
  .projected 123 59,
  .projected 123 60,
  .projected 123 61,
  .projected 123 62,
  .projected 123 63,
  .projected 123 64,
  .projected 123 65,
  .projected 123 66,
  .projected 123 67,
  .projected 123 68,
  .projected 123 69,
  .projected 123 70,
  .projected 123 71,
  .projected 123 72,
  .projected 123 73,
  .projected 123 74,
  .projected 123 75,
  .projected 123 76,
  .projected 123 77,
  .projected 123 78,
  .projected 123 79,
  .projected 123 80,
  .projected 123 81,
  .projected 123 82,
  .projected 123 83,
  .projected 123 84,
  .projected 123 85,
  .projected 123 86,
  .projected 123 87,
  .projected 123 88,
  .projected 123 89,
  .projected 123 90,
  .projected 123 91,
  .projected 123 92,
  .projected 123 93,
  .projected 123 94,
  .projected 123 95,
  .projected 123 96,
  .projected 123 97,
  .projected 123 98,
  .projected 123 99,
  .projected 123 100,
  .projected 123 101,
  .projected 123 102,
  .projected 123 103,
  .projected 123 104,
  .projected 123 105,
  .projected 123 106,
  .projected 123 107,
  .projected 123 108,
  .projected 123 109,
  .projected 123 110,
  .projected 123 111,
  .projected 123 112,
  .projected 123 113,
  .projected 123 114,
  .projected 123 115,
  .projected 123 116,
  .projected 123 117,
  .projected 123 118,
  .projected 123 119,
  .projected 123 120,
  .projected 123 121,
  .projected 123 122,
  .projected 123 123,
  .projected 123 124,
  .projected 123 125,
  .projected 123 126,
  .projected 123 127,
  .projected 124 0,
  .projected 124 1,
  .projected 124 2,
  .projected 124 3,
  .projected 124 4,
  .projected 124 5,
  .projected 124 6,
  .projected 124 7,
  .projected 124 8,
  .projected 124 9]

def eightModel_15798_15882 : Sat.Fmla := eightRefs_15798_15882.map eightInterpret

theorem eightMap_15798_15882 : eightRefs_15798_15882.map eightInterpret = eightModel_15798_15882 := rfl

theorem eightEq_15798_15882 : eightModel_15798_15882 = ThirteenPhaseSAT.eight_refutation.node_15798_15882 := by
  rfl

def eightRefs_15882_15966 : List (ClauseReference 52) := [
  .projected 124 10,
  .projected 124 11,
  .projected 124 12,
  .projected 124 13,
  .projected 124 14,
  .projected 124 15,
  .projected 124 16,
  .projected 124 17,
  .projected 124 18,
  .projected 124 19,
  .projected 124 20,
  .projected 124 21,
  .projected 124 22,
  .projected 124 23,
  .projected 124 24,
  .projected 124 25,
  .projected 124 26,
  .projected 124 27,
  .projected 124 28,
  .projected 124 29,
  .projected 124 30,
  .projected 124 31,
  .projected 124 32,
  .projected 124 33,
  .projected 124 34,
  .projected 124 35,
  .projected 124 36,
  .projected 124 37,
  .projected 124 38,
  .projected 124 39,
  .projected 124 40,
  .projected 124 41,
  .projected 124 42,
  .projected 124 43,
  .projected 124 44,
  .projected 124 45,
  .projected 124 46,
  .projected 124 47,
  .projected 124 48,
  .projected 124 49,
  .projected 124 50,
  .projected 124 51,
  .projected 124 52,
  .projected 124 53,
  .projected 124 54,
  .projected 124 55,
  .projected 124 56,
  .projected 124 57,
  .projected 124 58,
  .projected 124 59,
  .projected 124 60,
  .projected 124 61,
  .projected 124 62,
  .projected 124 63,
  .projected 124 64,
  .projected 124 65,
  .projected 124 66,
  .projected 124 67,
  .projected 124 68,
  .projected 124 69,
  .projected 124 70,
  .projected 124 71,
  .projected 124 72,
  .projected 124 73,
  .projected 124 74,
  .projected 124 75,
  .projected 124 76,
  .projected 124 77,
  .projected 124 78,
  .projected 124 79,
  .projected 124 80,
  .projected 124 81,
  .projected 124 82,
  .projected 124 83,
  .projected 124 84,
  .projected 124 85,
  .projected 124 86,
  .projected 124 87,
  .projected 124 88,
  .projected 124 89,
  .projected 124 90,
  .projected 124 91,
  .projected 124 92,
  .projected 124 93]

def eightModel_15882_15966 : Sat.Fmla := eightRefs_15882_15966.map eightInterpret

theorem eightMap_15882_15966 : eightRefs_15882_15966.map eightInterpret = eightModel_15882_15966 := rfl

theorem eightEq_15882_15966 : eightModel_15882_15966 = ThirteenPhaseSAT.eight_refutation.node_15882_15966 := by
  rfl

def eightRefs_15798_15966 : List (ClauseReference 52) := eightRefs_15798_15882 ++ eightRefs_15882_15966

def eightModel_15798_15966 : Sat.Fmla := eightModel_15798_15882 ++ eightModel_15882_15966

theorem eightMap_15798_15966 : eightRefs_15798_15966.map eightInterpret = eightModel_15798_15966 := by
  change (eightRefs_15798_15882 ++ eightRefs_15882_15966).map eightInterpret = eightModel_15798_15882 ++ eightModel_15882_15966
  rw [List.map_append, eightMap_15798_15882, eightMap_15882_15966]

theorem eightEq_15798_15966 : eightModel_15798_15966 = ThirteenPhaseSAT.eight_refutation.node_15798_15966 := by
  change eightModel_15798_15882 ++ eightModel_15882_15966 =
    ThirteenPhaseSAT.eight_refutation.node_15798_15882 ++
      ThirteenPhaseSAT.eight_refutation.node_15882_15966
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15798_15882 eightEq_15882_15966

def eightRefs_15966_16050 : List (ClauseReference 52) := [
  .projected 124 94,
  .projected 124 95,
  .projected 124 96,
  .projected 124 97,
  .projected 124 98,
  .projected 124 99,
  .projected 124 100,
  .projected 124 101,
  .projected 124 102,
  .projected 124 103,
  .projected 124 104,
  .projected 124 105,
  .projected 124 106,
  .projected 124 107,
  .projected 124 108,
  .projected 124 109,
  .projected 124 110,
  .projected 124 111,
  .projected 124 112,
  .projected 124 113,
  .projected 124 114,
  .projected 124 115,
  .projected 124 116,
  .projected 124 117,
  .projected 124 118,
  .projected 124 119,
  .projected 124 120,
  .projected 124 121,
  .projected 124 122,
  .projected 124 123,
  .projected 124 124,
  .projected 124 125,
  .projected 124 126,
  .projected 124 127,
  .projected 125 0,
  .projected 125 1,
  .projected 125 2,
  .projected 125 3,
  .projected 125 4,
  .projected 125 5,
  .projected 125 6,
  .projected 125 7,
  .projected 125 8,
  .projected 125 9,
  .projected 125 10,
  .projected 125 11,
  .projected 125 12,
  .projected 125 13,
  .projected 125 14,
  .projected 125 15,
  .projected 125 16,
  .projected 125 17,
  .projected 125 18,
  .projected 125 19,
  .projected 125 20,
  .projected 125 21,
  .projected 125 22,
  .projected 125 23,
  .projected 125 24,
  .projected 125 25,
  .projected 125 26,
  .projected 125 27,
  .projected 125 28,
  .projected 125 29,
  .projected 125 30,
  .projected 125 31,
  .projected 125 32,
  .projected 125 33,
  .projected 125 34,
  .projected 125 35,
  .projected 125 36,
  .projected 125 37,
  .projected 125 38,
  .projected 125 39,
  .projected 125 40,
  .projected 125 41,
  .projected 125 42,
  .projected 125 43,
  .projected 125 44,
  .projected 125 45,
  .projected 125 46,
  .projected 125 47,
  .projected 125 48,
  .projected 125 49]

def eightModel_15966_16050 : Sat.Fmla := eightRefs_15966_16050.map eightInterpret

theorem eightMap_15966_16050 : eightRefs_15966_16050.map eightInterpret = eightModel_15966_16050 := rfl

theorem eightEq_15966_16050 : eightModel_15966_16050 = ThirteenPhaseSAT.eight_refutation.node_15966_16050 := by
  rfl

def eightRefs_16050_16135 : List (ClauseReference 52) := [
  .projected 125 50,
  .projected 125 51,
  .projected 125 52,
  .projected 125 53,
  .projected 125 54,
  .projected 125 55,
  .projected 125 56,
  .projected 125 57,
  .projected 125 58,
  .projected 125 59,
  .projected 125 60,
  .projected 125 61,
  .projected 125 62,
  .projected 125 63,
  .projected 125 64,
  .projected 125 65,
  .projected 125 66,
  .projected 125 67,
  .projected 125 68,
  .projected 125 69,
  .projected 125 70,
  .projected 125 71,
  .projected 125 72,
  .projected 125 73,
  .projected 125 74,
  .projected 125 75,
  .projected 125 76,
  .projected 125 77,
  .projected 125 78,
  .projected 125 79,
  .projected 125 80,
  .projected 125 81,
  .projected 125 82,
  .projected 125 83,
  .projected 125 84,
  .projected 125 85,
  .projected 125 86,
  .projected 125 87,
  .projected 125 88,
  .projected 125 89,
  .projected 125 90,
  .projected 125 91,
  .projected 125 92,
  .projected 125 93,
  .projected 125 94,
  .projected 125 95,
  .projected 125 96,
  .projected 125 97,
  .projected 125 98,
  .projected 125 99,
  .projected 125 100,
  .projected 125 101,
  .projected 125 102,
  .projected 125 103,
  .projected 125 104,
  .projected 125 105,
  .projected 125 106,
  .projected 125 107,
  .projected 125 108,
  .projected 125 109,
  .projected 125 110,
  .projected 125 111,
  .projected 125 112,
  .projected 125 113,
  .projected 125 114,
  .projected 125 115,
  .projected 125 116,
  .projected 125 117,
  .projected 125 118,
  .projected 125 119,
  .projected 125 120,
  .projected 125 121,
  .projected 125 122,
  .projected 125 123,
  .projected 125 124,
  .projected 125 125,
  .projected 125 126,
  .projected 125 127,
  .projected 126 0,
  .projected 126 1,
  .projected 126 2,
  .projected 126 3,
  .projected 126 4,
  .projected 126 5,
  .projected 126 6]

def eightModel_16050_16135 : Sat.Fmla := eightRefs_16050_16135.map eightInterpret

theorem eightMap_16050_16135 : eightRefs_16050_16135.map eightInterpret = eightModel_16050_16135 := rfl

theorem eightEq_16050_16135 : eightModel_16050_16135 = ThirteenPhaseSAT.eight_refutation.node_16050_16135 := by
  rfl

def eightRefs_15966_16135 : List (ClauseReference 52) := eightRefs_15966_16050 ++ eightRefs_16050_16135

def eightModel_15966_16135 : Sat.Fmla := eightModel_15966_16050 ++ eightModel_16050_16135

theorem eightMap_15966_16135 : eightRefs_15966_16135.map eightInterpret = eightModel_15966_16135 := by
  change (eightRefs_15966_16050 ++ eightRefs_16050_16135).map eightInterpret = eightModel_15966_16050 ++ eightModel_16050_16135
  rw [List.map_append, eightMap_15966_16050, eightMap_16050_16135]

theorem eightEq_15966_16135 : eightModel_15966_16135 = ThirteenPhaseSAT.eight_refutation.node_15966_16135 := by
  change eightModel_15966_16050 ++ eightModel_16050_16135 =
    ThirteenPhaseSAT.eight_refutation.node_15966_16050 ++
      ThirteenPhaseSAT.eight_refutation.node_16050_16135
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15966_16050 eightEq_16050_16135

def eightRefs_15798_16135 : List (ClauseReference 52) := eightRefs_15798_15966 ++ eightRefs_15966_16135

def eightModel_15798_16135 : Sat.Fmla := eightModel_15798_15966 ++ eightModel_15966_16135

theorem eightMap_15798_16135 : eightRefs_15798_16135.map eightInterpret = eightModel_15798_16135 := by
  change (eightRefs_15798_15966 ++ eightRefs_15966_16135).map eightInterpret = eightModel_15798_15966 ++ eightModel_15966_16135
  rw [List.map_append, eightMap_15798_15966, eightMap_15966_16135]

theorem eightEq_15798_16135 : eightModel_15798_16135 = ThirteenPhaseSAT.eight_refutation.node_15798_16135 := by
  change eightModel_15798_15966 ++ eightModel_15966_16135 =
    ThirteenPhaseSAT.eight_refutation.node_15798_15966 ++
      ThirteenPhaseSAT.eight_refutation.node_15966_16135
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15798_15966 eightEq_15966_16135

def eightRefs_15462_16135 : List (ClauseReference 52) := eightRefs_15462_15798 ++ eightRefs_15798_16135

def eightModel_15462_16135 : Sat.Fmla := eightModel_15462_15798 ++ eightModel_15798_16135

theorem eightMap_15462_16135 : eightRefs_15462_16135.map eightInterpret = eightModel_15462_16135 := by
  change (eightRefs_15462_15798 ++ eightRefs_15798_16135).map eightInterpret = eightModel_15462_15798 ++ eightModel_15798_16135
  rw [List.map_append, eightMap_15462_15798, eightMap_15798_16135]

theorem eightEq_15462_16135 : eightModel_15462_16135 = ThirteenPhaseSAT.eight_refutation.node_15462_16135 := by
  change eightModel_15462_15798 ++ eightModel_15798_16135 =
    ThirteenPhaseSAT.eight_refutation.node_15462_15798 ++
      ThirteenPhaseSAT.eight_refutation.node_15798_16135
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_15462_15798 eightEq_15798_16135

def eightRefs_14790_16135 : List (ClauseReference 52) := eightRefs_14790_15462 ++ eightRefs_15462_16135

def eightModel_14790_16135 : Sat.Fmla := eightModel_14790_15462 ++ eightModel_15462_16135

theorem eightMap_14790_16135 : eightRefs_14790_16135.map eightInterpret = eightModel_14790_16135 := by
  change (eightRefs_14790_15462 ++ eightRefs_15462_16135).map eightInterpret = eightModel_14790_15462 ++ eightModel_15462_16135
  rw [List.map_append, eightMap_14790_15462, eightMap_15462_16135]

theorem eightEq_14790_16135 : eightModel_14790_16135 = ThirteenPhaseSAT.eight_refutation.node_14790_16135 := by
  change eightModel_14790_15462 ++ eightModel_15462_16135 =
    ThirteenPhaseSAT.eight_refutation.node_14790_15462 ++
      ThirteenPhaseSAT.eight_refutation.node_15462_16135
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_14790_15462 eightEq_15462_16135

def eightRefs_13446_16135 : List (ClauseReference 52) := eightRefs_13446_14790 ++ eightRefs_14790_16135

def eightModel_13446_16135 : Sat.Fmla := eightModel_13446_14790 ++ eightModel_14790_16135

theorem eightMap_13446_16135 : eightRefs_13446_16135.map eightInterpret = eightModel_13446_16135 := by
  change (eightRefs_13446_14790 ++ eightRefs_14790_16135).map eightInterpret = eightModel_13446_14790 ++ eightModel_14790_16135
  rw [List.map_append, eightMap_13446_14790, eightMap_14790_16135]

theorem eightEq_13446_16135 : eightModel_13446_16135 = ThirteenPhaseSAT.eight_refutation.node_13446_16135 := by
  change eightModel_13446_14790 ++ eightModel_14790_16135 =
    ThirteenPhaseSAT.eight_refutation.node_13446_14790 ++
      ThirteenPhaseSAT.eight_refutation.node_14790_16135
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_13446_14790 eightEq_14790_16135

def eightRefs_10757_16135 : List (ClauseReference 52) := eightRefs_10757_13446 ++ eightRefs_13446_16135

def eightModel_10757_16135 : Sat.Fmla := eightModel_10757_13446 ++ eightModel_13446_16135

theorem eightMap_10757_16135 : eightRefs_10757_16135.map eightInterpret = eightModel_10757_16135 := by
  change (eightRefs_10757_13446 ++ eightRefs_13446_16135).map eightInterpret = eightModel_10757_13446 ++ eightModel_13446_16135
  rw [List.map_append, eightMap_10757_13446, eightMap_13446_16135]

theorem eightEq_10757_16135 : eightModel_10757_16135 = ThirteenPhaseSAT.eight_refutation.node_10757_16135 := by
  change eightModel_10757_13446 ++ eightModel_13446_16135 =
    ThirteenPhaseSAT.eight_refutation.node_10757_13446 ++
      ThirteenPhaseSAT.eight_refutation.node_13446_16135
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10757_13446 eightEq_13446_16135

def eightRefs_16135_16219 : List (ClauseReference 52) := [
  .projected 126 7,
  .projected 126 8,
  .projected 126 9,
  .projected 126 10,
  .projected 126 11,
  .projected 126 12,
  .projected 126 13,
  .projected 126 14,
  .projected 126 15,
  .projected 126 16,
  .projected 126 17,
  .projected 126 18,
  .projected 126 19,
  .projected 126 20,
  .projected 126 21,
  .projected 126 22,
  .projected 126 23,
  .projected 126 24,
  .projected 126 25,
  .projected 126 26,
  .projected 126 27,
  .projected 126 28,
  .projected 126 29,
  .projected 126 30,
  .projected 126 31,
  .projected 126 32,
  .projected 126 33,
  .projected 126 34,
  .projected 126 35,
  .projected 126 36,
  .projected 126 37,
  .projected 126 38,
  .projected 126 39,
  .projected 126 40,
  .projected 126 41,
  .projected 126 42,
  .projected 126 43,
  .projected 126 44,
  .projected 126 45,
  .projected 126 46,
  .projected 126 47,
  .projected 126 48,
  .projected 126 49,
  .projected 126 50,
  .projected 126 51,
  .projected 126 52,
  .projected 126 53,
  .projected 126 54,
  .projected 126 55,
  .projected 126 56,
  .projected 126 57,
  .projected 126 58,
  .projected 126 59,
  .projected 126 60,
  .projected 126 61,
  .projected 126 62,
  .projected 126 63,
  .projected 126 64,
  .projected 126 65,
  .projected 126 66,
  .projected 126 67,
  .projected 126 68,
  .projected 126 69,
  .projected 126 70,
  .projected 126 71,
  .projected 126 72,
  .projected 126 73,
  .projected 126 74,
  .projected 126 75,
  .projected 126 76,
  .projected 126 77,
  .projected 126 78,
  .projected 126 79,
  .projected 126 80,
  .projected 126 81,
  .projected 126 82,
  .projected 126 83,
  .projected 126 84,
  .projected 126 85,
  .projected 126 86,
  .projected 126 87,
  .projected 126 88,
  .projected 126 89,
  .projected 126 90]

def eightModel_16135_16219 : Sat.Fmla := eightRefs_16135_16219.map eightInterpret

theorem eightMap_16135_16219 : eightRefs_16135_16219.map eightInterpret = eightModel_16135_16219 := rfl

theorem eightEq_16135_16219 : eightModel_16135_16219 = ThirteenPhaseSAT.eight_refutation.node_16135_16219 := by
  rfl

def eightRefs_16219_16303 : List (ClauseReference 52) := [
  .projected 126 91,
  .projected 126 92,
  .projected 126 93,
  .projected 126 94,
  .projected 126 95,
  .projected 126 96,
  .projected 126 97,
  .projected 126 98,
  .projected 126 99,
  .projected 126 100,
  .projected 126 101,
  .projected 126 102,
  .projected 126 103,
  .projected 126 104,
  .projected 126 105,
  .projected 126 106,
  .projected 126 107,
  .projected 126 108,
  .projected 126 109,
  .projected 126 110,
  .projected 126 111,
  .projected 126 112,
  .projected 126 113,
  .projected 126 114,
  .projected 126 115,
  .projected 126 116,
  .projected 126 117,
  .projected 126 118,
  .projected 126 119,
  .projected 126 120,
  .projected 126 121,
  .projected 126 122,
  .projected 126 123,
  .projected 126 124,
  .projected 126 125,
  .projected 126 126,
  .projected 126 127,
  .projected 127 0,
  .projected 127 1,
  .projected 127 2,
  .projected 127 3,
  .projected 127 4,
  .projected 127 5,
  .projected 127 6,
  .projected 127 7,
  .projected 127 8,
  .projected 127 9,
  .projected 127 10,
  .projected 127 11,
  .projected 127 12,
  .projected 127 13,
  .projected 127 14,
  .projected 127 15,
  .projected 127 16,
  .projected 127 17,
  .projected 127 18,
  .projected 127 19,
  .projected 127 20,
  .projected 127 21,
  .projected 127 22,
  .projected 127 23,
  .projected 127 24,
  .projected 127 25,
  .projected 127 26,
  .projected 127 27,
  .projected 127 28,
  .projected 127 29,
  .projected 127 30,
  .projected 127 31,
  .projected 127 32,
  .projected 127 33,
  .projected 127 34,
  .projected 127 35,
  .projected 127 36,
  .projected 127 37,
  .projected 127 38,
  .projected 127 39,
  .projected 127 40,
  .projected 127 41,
  .projected 127 42,
  .projected 127 43,
  .projected 127 44,
  .projected 127 45,
  .projected 127 46]

def eightModel_16219_16303 : Sat.Fmla := eightRefs_16219_16303.map eightInterpret

theorem eightMap_16219_16303 : eightRefs_16219_16303.map eightInterpret = eightModel_16219_16303 := rfl

theorem eightEq_16219_16303 : eightModel_16219_16303 = ThirteenPhaseSAT.eight_refutation.node_16219_16303 := by
  rfl

def eightRefs_16135_16303 : List (ClauseReference 52) := eightRefs_16135_16219 ++ eightRefs_16219_16303

def eightModel_16135_16303 : Sat.Fmla := eightModel_16135_16219 ++ eightModel_16219_16303

theorem eightMap_16135_16303 : eightRefs_16135_16303.map eightInterpret = eightModel_16135_16303 := by
  change (eightRefs_16135_16219 ++ eightRefs_16219_16303).map eightInterpret = eightModel_16135_16219 ++ eightModel_16219_16303
  rw [List.map_append, eightMap_16135_16219, eightMap_16219_16303]

theorem eightEq_16135_16303 : eightModel_16135_16303 = ThirteenPhaseSAT.eight_refutation.node_16135_16303 := by
  change eightModel_16135_16219 ++ eightModel_16219_16303 =
    ThirteenPhaseSAT.eight_refutation.node_16135_16219 ++
      ThirteenPhaseSAT.eight_refutation.node_16219_16303
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16135_16219 eightEq_16219_16303

def eightRefs_16303_16387 : List (ClauseReference 52) := [
  .projected 127 47,
  .projected 127 48,
  .projected 127 49,
  .projected 127 50,
  .projected 127 51,
  .projected 127 52,
  .projected 127 53,
  .projected 127 54,
  .projected 127 55,
  .projected 127 56,
  .projected 127 57,
  .projected 127 58,
  .projected 127 59,
  .projected 127 60,
  .projected 127 61,
  .projected 127 62,
  .projected 127 63,
  .projected 127 64,
  .projected 127 65,
  .projected 127 66,
  .projected 127 67,
  .projected 127 68,
  .projected 127 69,
  .projected 127 70,
  .projected 127 71,
  .projected 127 72,
  .projected 127 73,
  .projected 127 74,
  .projected 127 75,
  .projected 127 76,
  .projected 127 77,
  .projected 127 78,
  .projected 127 79,
  .projected 127 80,
  .projected 127 81,
  .projected 127 82,
  .projected 127 83,
  .projected 127 84,
  .projected 127 85,
  .projected 127 86,
  .projected 127 87,
  .projected 127 88,
  .projected 127 89,
  .projected 127 90,
  .projected 127 91,
  .projected 127 92,
  .projected 127 93,
  .projected 127 94,
  .projected 127 95,
  .projected 127 96,
  .projected 127 97,
  .projected 127 98,
  .projected 127 99,
  .projected 127 100,
  .projected 127 101,
  .projected 127 102,
  .projected 127 103,
  .projected 127 104,
  .projected 127 105,
  .projected 127 106,
  .projected 127 107,
  .projected 127 108,
  .projected 127 109,
  .projected 127 110,
  .projected 127 111,
  .projected 127 112,
  .projected 127 113,
  .projected 127 114,
  .projected 127 115,
  .projected 127 116,
  .projected 127 117,
  .projected 127 118,
  .projected 127 119,
  .projected 127 120,
  .projected 127 121,
  .projected 127 122,
  .projected 127 123,
  .projected 127 124,
  .projected 127 125,
  .projected 127 126,
  .projected 127 127,
  .projected 128 0,
  .projected 128 1,
  .projected 128 2]

def eightModel_16303_16387 : Sat.Fmla := eightRefs_16303_16387.map eightInterpret

theorem eightMap_16303_16387 : eightRefs_16303_16387.map eightInterpret = eightModel_16303_16387 := rfl

theorem eightEq_16303_16387 : eightModel_16303_16387 = ThirteenPhaseSAT.eight_refutation.node_16303_16387 := by
  rfl

def eightRefs_16387_16471 : List (ClauseReference 52) := [
  .projected 128 3,
  .projected 128 4,
  .projected 128 5,
  .projected 128 6,
  .projected 128 7,
  .projected 128 8,
  .projected 128 9,
  .projected 128 10,
  .projected 128 11,
  .projected 128 12,
  .projected 128 13,
  .projected 128 14,
  .projected 128 15,
  .projected 128 16,
  .projected 128 17,
  .projected 128 18,
  .projected 128 19,
  .projected 128 20,
  .projected 128 21,
  .projected 128 22,
  .projected 128 23,
  .projected 128 24,
  .projected 128 25,
  .projected 128 26,
  .projected 128 27,
  .projected 128 28,
  .projected 128 29,
  .projected 128 30,
  .projected 128 31,
  .projected 128 32,
  .projected 128 33,
  .projected 128 34,
  .projected 128 35,
  .projected 128 36,
  .projected 128 37,
  .projected 128 38,
  .projected 128 39,
  .projected 128 40,
  .projected 128 41,
  .projected 128 42,
  .projected 128 43,
  .projected 128 44,
  .projected 128 45,
  .projected 128 46,
  .projected 128 47,
  .projected 128 48,
  .projected 128 49,
  .projected 128 50,
  .projected 128 51,
  .projected 128 52,
  .projected 128 53,
  .projected 128 54,
  .projected 128 55,
  .projected 128 56,
  .projected 128 57,
  .projected 128 58,
  .projected 128 59,
  .projected 128 60,
  .projected 128 61,
  .projected 128 62,
  .projected 128 63,
  .projected 128 64,
  .projected 128 65,
  .projected 128 66,
  .projected 128 67,
  .projected 128 68,
  .projected 128 69,
  .projected 128 70,
  .projected 128 71,
  .projected 128 72,
  .projected 128 73,
  .projected 128 74,
  .projected 128 75,
  .projected 128 76,
  .projected 128 77,
  .projected 128 78,
  .projected 128 79,
  .projected 128 80,
  .projected 128 81,
  .projected 128 82,
  .projected 128 83,
  .projected 128 84,
  .projected 128 85,
  .projected 128 86]

def eightModel_16387_16471 : Sat.Fmla := eightRefs_16387_16471.map eightInterpret

theorem eightMap_16387_16471 : eightRefs_16387_16471.map eightInterpret = eightModel_16387_16471 := rfl

theorem eightEq_16387_16471 : eightModel_16387_16471 = ThirteenPhaseSAT.eight_refutation.node_16387_16471 := by
  rfl

def eightRefs_16303_16471 : List (ClauseReference 52) := eightRefs_16303_16387 ++ eightRefs_16387_16471

def eightModel_16303_16471 : Sat.Fmla := eightModel_16303_16387 ++ eightModel_16387_16471

theorem eightMap_16303_16471 : eightRefs_16303_16471.map eightInterpret = eightModel_16303_16471 := by
  change (eightRefs_16303_16387 ++ eightRefs_16387_16471).map eightInterpret = eightModel_16303_16387 ++ eightModel_16387_16471
  rw [List.map_append, eightMap_16303_16387, eightMap_16387_16471]

theorem eightEq_16303_16471 : eightModel_16303_16471 = ThirteenPhaseSAT.eight_refutation.node_16303_16471 := by
  change eightModel_16303_16387 ++ eightModel_16387_16471 =
    ThirteenPhaseSAT.eight_refutation.node_16303_16387 ++
      ThirteenPhaseSAT.eight_refutation.node_16387_16471
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16303_16387 eightEq_16387_16471

def eightRefs_16135_16471 : List (ClauseReference 52) := eightRefs_16135_16303 ++ eightRefs_16303_16471

def eightModel_16135_16471 : Sat.Fmla := eightModel_16135_16303 ++ eightModel_16303_16471

theorem eightMap_16135_16471 : eightRefs_16135_16471.map eightInterpret = eightModel_16135_16471 := by
  change (eightRefs_16135_16303 ++ eightRefs_16303_16471).map eightInterpret = eightModel_16135_16303 ++ eightModel_16303_16471
  rw [List.map_append, eightMap_16135_16303, eightMap_16303_16471]

theorem eightEq_16135_16471 : eightModel_16135_16471 = ThirteenPhaseSAT.eight_refutation.node_16135_16471 := by
  change eightModel_16135_16303 ++ eightModel_16303_16471 =
    ThirteenPhaseSAT.eight_refutation.node_16135_16303 ++
      ThirteenPhaseSAT.eight_refutation.node_16303_16471
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16135_16303 eightEq_16303_16471

def eightRefs_16471_16555 : List (ClauseReference 52) := [
  .projected 128 87,
  .projected 128 88,
  .projected 128 89,
  .projected 128 90,
  .projected 128 91,
  .projected 128 92,
  .projected 128 93,
  .projected 128 94,
  .projected 128 95,
  .projected 128 96,
  .projected 128 97,
  .projected 128 98,
  .projected 128 99,
  .projected 128 100,
  .projected 128 101,
  .projected 128 102,
  .projected 128 103,
  .projected 128 104,
  .projected 128 105,
  .projected 128 106,
  .projected 128 107,
  .projected 128 108,
  .projected 128 109,
  .projected 128 110,
  .projected 128 111,
  .projected 128 112,
  .projected 128 113,
  .projected 128 114,
  .projected 128 115,
  .projected 128 116,
  .projected 128 117,
  .projected 128 118,
  .projected 128 119,
  .projected 128 120,
  .projected 128 121,
  .projected 128 122,
  .projected 128 123,
  .projected 128 124,
  .projected 128 125,
  .projected 128 126,
  .projected 128 127,
  .projected 129 0,
  .projected 129 1,
  .projected 129 2,
  .projected 129 3,
  .projected 129 4,
  .projected 129 5,
  .projected 129 6,
  .projected 129 7,
  .projected 129 8,
  .projected 129 9,
  .projected 129 10,
  .projected 129 11,
  .projected 129 12,
  .projected 129 13,
  .projected 129 14,
  .projected 129 15,
  .projected 129 16,
  .projected 129 17,
  .projected 129 18,
  .projected 129 19,
  .projected 129 20,
  .projected 129 21,
  .projected 129 22,
  .projected 129 23,
  .projected 129 24,
  .projected 129 25,
  .projected 129 26,
  .projected 129 27,
  .projected 129 28,
  .projected 129 29,
  .projected 129 30,
  .projected 129 31,
  .projected 129 32,
  .projected 129 33,
  .projected 129 34,
  .projected 129 35,
  .projected 129 36,
  .projected 129 37,
  .projected 129 38,
  .projected 129 39,
  .projected 129 40,
  .projected 129 41,
  .projected 129 42]

def eightModel_16471_16555 : Sat.Fmla := eightRefs_16471_16555.map eightInterpret

theorem eightMap_16471_16555 : eightRefs_16471_16555.map eightInterpret = eightModel_16471_16555 := rfl

theorem eightEq_16471_16555 : eightModel_16471_16555 = ThirteenPhaseSAT.eight_refutation.node_16471_16555 := by
  rfl

def eightRefs_16555_16639 : List (ClauseReference 52) := [
  .projected 129 43,
  .projected 129 44,
  .projected 129 45,
  .projected 129 46,
  .projected 129 47,
  .projected 129 48,
  .projected 129 49,
  .projected 129 50,
  .projected 129 51,
  .projected 129 52,
  .projected 129 53,
  .projected 129 54,
  .projected 129 55,
  .projected 129 56,
  .projected 129 57,
  .projected 129 58,
  .projected 129 59,
  .projected 129 60,
  .projected 129 61,
  .projected 129 62,
  .projected 129 63,
  .projected 129 64,
  .projected 129 65,
  .projected 129 66,
  .projected 129 67,
  .projected 129 68,
  .projected 129 69,
  .projected 129 70,
  .projected 129 71,
  .projected 129 72,
  .projected 129 73,
  .projected 129 74,
  .projected 129 75,
  .projected 129 76,
  .projected 129 77,
  .projected 129 78,
  .projected 129 79,
  .projected 129 80,
  .projected 129 81,
  .projected 129 82,
  .projected 129 83,
  .projected 129 84,
  .projected 129 85,
  .projected 129 86,
  .projected 129 87,
  .projected 129 88,
  .projected 129 89,
  .projected 129 90,
  .projected 129 91,
  .projected 129 92,
  .projected 129 93,
  .projected 129 94,
  .projected 129 95,
  .projected 129 96,
  .projected 129 97,
  .projected 129 98,
  .projected 129 99,
  .projected 129 100,
  .projected 129 101,
  .projected 129 102,
  .projected 129 103,
  .projected 129 104,
  .projected 129 105,
  .projected 129 106,
  .projected 129 107,
  .projected 129 108,
  .projected 129 109,
  .projected 129 110,
  .projected 129 111,
  .projected 129 112,
  .projected 129 113,
  .projected 129 114,
  .projected 129 115,
  .projected 129 116,
  .projected 129 117,
  .projected 129 118,
  .projected 129 119,
  .projected 129 120,
  .projected 129 121,
  .projected 129 122,
  .projected 129 123,
  .projected 129 124,
  .projected 129 125,
  .projected 129 126]

def eightModel_16555_16639 : Sat.Fmla := eightRefs_16555_16639.map eightInterpret

theorem eightMap_16555_16639 : eightRefs_16555_16639.map eightInterpret = eightModel_16555_16639 := rfl

theorem eightEq_16555_16639 : eightModel_16555_16639 = ThirteenPhaseSAT.eight_refutation.node_16555_16639 := by
  rfl

def eightRefs_16471_16639 : List (ClauseReference 52) := eightRefs_16471_16555 ++ eightRefs_16555_16639

def eightModel_16471_16639 : Sat.Fmla := eightModel_16471_16555 ++ eightModel_16555_16639

theorem eightMap_16471_16639 : eightRefs_16471_16639.map eightInterpret = eightModel_16471_16639 := by
  change (eightRefs_16471_16555 ++ eightRefs_16555_16639).map eightInterpret = eightModel_16471_16555 ++ eightModel_16555_16639
  rw [List.map_append, eightMap_16471_16555, eightMap_16555_16639]

theorem eightEq_16471_16639 : eightModel_16471_16639 = ThirteenPhaseSAT.eight_refutation.node_16471_16639 := by
  change eightModel_16471_16555 ++ eightModel_16555_16639 =
    ThirteenPhaseSAT.eight_refutation.node_16471_16555 ++
      ThirteenPhaseSAT.eight_refutation.node_16555_16639
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16471_16555 eightEq_16555_16639

def eightRefs_16639_16723 : List (ClauseReference 52) := [
  .projected 129 127,
  .projected 130 0,
  .projected 130 1,
  .projected 130 2,
  .projected 130 3,
  .projected 130 4,
  .projected 130 5,
  .projected 130 6,
  .projected 130 7,
  .projected 130 8,
  .projected 130 9,
  .projected 130 10,
  .projected 130 11,
  .projected 130 12,
  .projected 130 13,
  .projected 130 14,
  .projected 130 15,
  .projected 130 16,
  .projected 130 17,
  .projected 130 18,
  .projected 130 19,
  .projected 130 20,
  .projected 130 21,
  .projected 130 22,
  .projected 130 23,
  .projected 130 24,
  .projected 130 25,
  .projected 130 26,
  .projected 130 27,
  .projected 130 28,
  .projected 130 29,
  .projected 130 30,
  .projected 130 31,
  .projected 130 32,
  .projected 130 33,
  .projected 130 34,
  .projected 130 35,
  .projected 130 36,
  .projected 130 37,
  .projected 130 38,
  .projected 130 39,
  .projected 130 40,
  .projected 130 41,
  .projected 130 42,
  .projected 130 43,
  .projected 130 44,
  .projected 130 45,
  .projected 130 46,
  .projected 130 47,
  .projected 130 48,
  .projected 130 49,
  .projected 130 50,
  .projected 130 51,
  .projected 130 52,
  .projected 130 53,
  .projected 130 54,
  .projected 130 55,
  .projected 130 56,
  .projected 130 57,
  .projected 130 58,
  .projected 130 59,
  .projected 130 60,
  .projected 130 61,
  .projected 130 62,
  .projected 130 63,
  .projected 130 64,
  .projected 130 65,
  .projected 130 66,
  .projected 130 67,
  .projected 130 68,
  .projected 130 69,
  .projected 130 70,
  .projected 130 71,
  .projected 130 72,
  .projected 130 73,
  .projected 130 74,
  .projected 130 75,
  .projected 130 76,
  .projected 130 77,
  .projected 130 78,
  .projected 130 79,
  .projected 130 80,
  .projected 130 81,
  .projected 130 82]

def eightModel_16639_16723 : Sat.Fmla := eightRefs_16639_16723.map eightInterpret

theorem eightMap_16639_16723 : eightRefs_16639_16723.map eightInterpret = eightModel_16639_16723 := rfl

theorem eightEq_16639_16723 : eightModel_16639_16723 = ThirteenPhaseSAT.eight_refutation.node_16639_16723 := by
  rfl

def eightRefs_16723_16807 : List (ClauseReference 52) := [
  .projected 130 83,
  .projected 130 84,
  .projected 130 85,
  .projected 130 86,
  .projected 130 87,
  .projected 130 88,
  .projected 130 89,
  .projected 130 90,
  .projected 130 91,
  .projected 130 92,
  .projected 130 93,
  .projected 130 94,
  .projected 130 95,
  .projected 130 96,
  .projected 130 97,
  .projected 130 98,
  .projected 130 99,
  .projected 130 100,
  .projected 130 101,
  .projected 130 102,
  .projected 130 103,
  .projected 130 104,
  .projected 130 105,
  .projected 130 106,
  .projected 130 107,
  .projected 130 108,
  .projected 130 109,
  .projected 130 110,
  .projected 130 111,
  .projected 130 112,
  .projected 130 113,
  .projected 130 114,
  .projected 130 115,
  .projected 130 116,
  .projected 130 117,
  .projected 130 118,
  .projected 130 119,
  .projected 130 120,
  .projected 130 121,
  .projected 130 122,
  .projected 130 123,
  .projected 130 124,
  .projected 130 125,
  .projected 130 126,
  .projected 130 127,
  .projected 131 0,
  .projected 131 1,
  .projected 131 2,
  .projected 131 3,
  .projected 131 4,
  .projected 131 5,
  .projected 131 6,
  .projected 131 7,
  .projected 131 8,
  .projected 131 9,
  .projected 131 10,
  .projected 131 11,
  .projected 131 12,
  .projected 131 13,
  .projected 131 14,
  .projected 131 15,
  .projected 131 16,
  .projected 131 17,
  .projected 131 18,
  .projected 131 19,
  .projected 131 20,
  .projected 131 21,
  .projected 131 22,
  .projected 131 23,
  .projected 131 24,
  .projected 131 25,
  .projected 131 26,
  .projected 131 27,
  .projected 131 28,
  .projected 131 29,
  .projected 131 30,
  .projected 131 31,
  .projected 131 32,
  .projected 131 33,
  .projected 131 34,
  .projected 131 35,
  .projected 131 36,
  .projected 131 37,
  .projected 131 38]

def eightModel_16723_16807 : Sat.Fmla := eightRefs_16723_16807.map eightInterpret

theorem eightMap_16723_16807 : eightRefs_16723_16807.map eightInterpret = eightModel_16723_16807 := rfl

theorem eightEq_16723_16807 : eightModel_16723_16807 = ThirteenPhaseSAT.eight_refutation.node_16723_16807 := by
  rfl

def eightRefs_16639_16807 : List (ClauseReference 52) := eightRefs_16639_16723 ++ eightRefs_16723_16807

def eightModel_16639_16807 : Sat.Fmla := eightModel_16639_16723 ++ eightModel_16723_16807

theorem eightMap_16639_16807 : eightRefs_16639_16807.map eightInterpret = eightModel_16639_16807 := by
  change (eightRefs_16639_16723 ++ eightRefs_16723_16807).map eightInterpret = eightModel_16639_16723 ++ eightModel_16723_16807
  rw [List.map_append, eightMap_16639_16723, eightMap_16723_16807]

theorem eightEq_16639_16807 : eightModel_16639_16807 = ThirteenPhaseSAT.eight_refutation.node_16639_16807 := by
  change eightModel_16639_16723 ++ eightModel_16723_16807 =
    ThirteenPhaseSAT.eight_refutation.node_16639_16723 ++
      ThirteenPhaseSAT.eight_refutation.node_16723_16807
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16639_16723 eightEq_16723_16807

def eightRefs_16471_16807 : List (ClauseReference 52) := eightRefs_16471_16639 ++ eightRefs_16639_16807

def eightModel_16471_16807 : Sat.Fmla := eightModel_16471_16639 ++ eightModel_16639_16807

theorem eightMap_16471_16807 : eightRefs_16471_16807.map eightInterpret = eightModel_16471_16807 := by
  change (eightRefs_16471_16639 ++ eightRefs_16639_16807).map eightInterpret = eightModel_16471_16639 ++ eightModel_16639_16807
  rw [List.map_append, eightMap_16471_16639, eightMap_16639_16807]

theorem eightEq_16471_16807 : eightModel_16471_16807 = ThirteenPhaseSAT.eight_refutation.node_16471_16807 := by
  change eightModel_16471_16639 ++ eightModel_16639_16807 =
    ThirteenPhaseSAT.eight_refutation.node_16471_16639 ++
      ThirteenPhaseSAT.eight_refutation.node_16639_16807
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16471_16639 eightEq_16639_16807

def eightRefs_16135_16807 : List (ClauseReference 52) := eightRefs_16135_16471 ++ eightRefs_16471_16807

def eightModel_16135_16807 : Sat.Fmla := eightModel_16135_16471 ++ eightModel_16471_16807

theorem eightMap_16135_16807 : eightRefs_16135_16807.map eightInterpret = eightModel_16135_16807 := by
  change (eightRefs_16135_16471 ++ eightRefs_16471_16807).map eightInterpret = eightModel_16135_16471 ++ eightModel_16471_16807
  rw [List.map_append, eightMap_16135_16471, eightMap_16471_16807]

theorem eightEq_16135_16807 : eightModel_16135_16807 = ThirteenPhaseSAT.eight_refutation.node_16135_16807 := by
  change eightModel_16135_16471 ++ eightModel_16471_16807 =
    ThirteenPhaseSAT.eight_refutation.node_16135_16471 ++
      ThirteenPhaseSAT.eight_refutation.node_16471_16807
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16135_16471 eightEq_16471_16807

def eightRefs_16807_16891 : List (ClauseReference 52) := [
  .projected 131 39,
  .projected 131 40,
  .projected 131 41,
  .projected 131 42,
  .projected 131 43,
  .projected 131 44,
  .projected 131 45,
  .projected 131 46,
  .projected 131 47,
  .projected 131 48,
  .projected 131 49,
  .projected 131 50,
  .projected 131 51,
  .projected 131 52,
  .projected 131 53,
  .projected 131 54,
  .projected 131 55,
  .projected 131 56,
  .projected 131 57,
  .projected 131 58,
  .projected 131 59,
  .projected 131 60,
  .projected 131 61,
  .projected 131 62,
  .projected 131 63,
  .projected 131 64,
  .projected 131 65,
  .projected 131 66,
  .projected 131 67,
  .projected 131 68,
  .projected 131 69,
  .projected 131 70,
  .projected 131 71,
  .projected 131 72,
  .projected 131 73,
  .projected 131 74,
  .projected 131 75,
  .projected 131 76,
  .projected 131 77,
  .projected 131 78,
  .projected 131 79,
  .projected 131 80,
  .projected 131 81,
  .projected 131 82,
  .projected 131 83,
  .projected 131 84,
  .projected 131 85,
  .projected 131 86,
  .projected 131 87,
  .projected 131 88,
  .projected 131 89,
  .projected 131 90,
  .projected 131 91,
  .projected 131 92,
  .projected 131 93,
  .projected 131 94,
  .projected 131 95,
  .projected 131 96,
  .projected 131 97,
  .projected 131 98,
  .projected 131 99,
  .projected 131 100,
  .projected 131 101,
  .projected 131 102,
  .projected 131 103,
  .projected 131 104,
  .projected 131 105,
  .projected 131 106,
  .projected 131 107,
  .projected 131 108,
  .projected 131 109,
  .projected 131 110,
  .projected 131 111,
  .projected 131 112,
  .projected 131 113,
  .projected 131 114,
  .projected 131 115,
  .projected 131 116,
  .projected 131 117,
  .projected 131 118,
  .projected 131 119,
  .projected 131 120,
  .projected 131 121,
  .projected 131 122]

def eightModel_16807_16891 : Sat.Fmla := eightRefs_16807_16891.map eightInterpret

theorem eightMap_16807_16891 : eightRefs_16807_16891.map eightInterpret = eightModel_16807_16891 := rfl

theorem eightEq_16807_16891 : eightModel_16807_16891 = ThirteenPhaseSAT.eight_refutation.node_16807_16891 := by
  rfl

def eightRefs_16891_16975 : List (ClauseReference 52) := [
  .projected 131 123,
  .projected 131 124,
  .projected 131 125,
  .projected 131 126,
  .projected 131 127,
  .projected 132 0,
  .projected 132 1,
  .projected 132 2,
  .projected 132 3,
  .projected 132 4,
  .projected 132 5,
  .projected 132 6,
  .projected 132 7,
  .projected 132 8,
  .projected 132 9,
  .projected 132 10,
  .projected 132 11,
  .projected 132 12,
  .projected 132 13,
  .projected 132 14,
  .projected 132 15,
  .projected 132 16,
  .projected 132 17,
  .projected 132 18,
  .projected 132 19,
  .projected 132 20,
  .projected 132 21,
  .projected 132 22,
  .projected 132 23,
  .projected 132 24,
  .projected 132 25,
  .projected 132 26,
  .projected 132 27,
  .projected 132 28,
  .projected 132 29,
  .projected 132 30,
  .projected 132 31,
  .projected 132 32,
  .projected 132 33,
  .projected 132 34,
  .projected 132 35,
  .projected 132 36,
  .projected 132 37,
  .projected 132 38,
  .projected 132 39,
  .projected 132 40,
  .projected 132 41,
  .projected 132 42,
  .projected 132 43,
  .projected 132 44,
  .projected 132 45,
  .projected 132 46,
  .projected 132 47,
  .projected 132 48,
  .projected 132 49,
  .projected 132 50,
  .projected 132 51,
  .projected 132 52,
  .projected 132 53,
  .projected 132 54,
  .projected 132 55,
  .projected 132 56,
  .projected 132 57,
  .projected 132 58,
  .projected 132 59,
  .projected 132 60,
  .projected 132 61,
  .projected 132 62,
  .projected 132 63,
  .projected 132 64,
  .projected 132 65,
  .projected 132 66,
  .projected 132 67,
  .projected 132 68,
  .projected 132 69,
  .projected 132 70,
  .projected 132 71,
  .projected 132 72,
  .projected 132 73,
  .projected 132 74,
  .projected 132 75,
  .projected 132 76,
  .projected 132 77,
  .projected 132 78]

def eightModel_16891_16975 : Sat.Fmla := eightRefs_16891_16975.map eightInterpret

theorem eightMap_16891_16975 : eightRefs_16891_16975.map eightInterpret = eightModel_16891_16975 := rfl

theorem eightEq_16891_16975 : eightModel_16891_16975 = ThirteenPhaseSAT.eight_refutation.node_16891_16975 := by
  rfl

def eightRefs_16807_16975 : List (ClauseReference 52) := eightRefs_16807_16891 ++ eightRefs_16891_16975

def eightModel_16807_16975 : Sat.Fmla := eightModel_16807_16891 ++ eightModel_16891_16975

theorem eightMap_16807_16975 : eightRefs_16807_16975.map eightInterpret = eightModel_16807_16975 := by
  change (eightRefs_16807_16891 ++ eightRefs_16891_16975).map eightInterpret = eightModel_16807_16891 ++ eightModel_16891_16975
  rw [List.map_append, eightMap_16807_16891, eightMap_16891_16975]

theorem eightEq_16807_16975 : eightModel_16807_16975 = ThirteenPhaseSAT.eight_refutation.node_16807_16975 := by
  change eightModel_16807_16891 ++ eightModel_16891_16975 =
    ThirteenPhaseSAT.eight_refutation.node_16807_16891 ++
      ThirteenPhaseSAT.eight_refutation.node_16891_16975
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16807_16891 eightEq_16891_16975

def eightRefs_16975_17059 : List (ClauseReference 52) := [
  .projected 132 79,
  .projected 132 80,
  .projected 132 81,
  .projected 132 82,
  .projected 132 83,
  .projected 132 84,
  .projected 132 85,
  .projected 132 86,
  .projected 132 87,
  .projected 132 88,
  .projected 132 89,
  .projected 132 90,
  .projected 132 91,
  .projected 132 92,
  .projected 132 93,
  .projected 132 94,
  .projected 132 95,
  .projected 132 96,
  .projected 132 97,
  .projected 132 98,
  .projected 132 99,
  .projected 132 100,
  .projected 132 101,
  .projected 132 102,
  .projected 132 103,
  .projected 132 104,
  .projected 132 105,
  .projected 132 106,
  .projected 132 107,
  .projected 132 108,
  .projected 132 109,
  .projected 132 110,
  .projected 132 111,
  .projected 132 112,
  .projected 132 113,
  .projected 132 114,
  .projected 132 115,
  .projected 132 116,
  .projected 132 117,
  .projected 132 118,
  .projected 132 119,
  .projected 132 120,
  .projected 132 121,
  .projected 132 122,
  .projected 132 123,
  .projected 132 124,
  .projected 132 125,
  .projected 132 126,
  .projected 132 127,
  .projected 133 0,
  .projected 133 1,
  .projected 133 2,
  .projected 133 3,
  .projected 133 4,
  .projected 133 5,
  .projected 133 6,
  .projected 133 7,
  .projected 133 8,
  .projected 133 9,
  .projected 133 10,
  .projected 133 11,
  .projected 133 12,
  .projected 133 13,
  .projected 133 14,
  .projected 133 15,
  .projected 133 16,
  .projected 133 17,
  .projected 133 18,
  .projected 133 19,
  .projected 133 20,
  .projected 133 21,
  .projected 133 22,
  .projected 133 23,
  .projected 133 24,
  .projected 133 25,
  .projected 133 26,
  .projected 133 27,
  .projected 133 28,
  .projected 133 29,
  .projected 133 30,
  .projected 133 31,
  .projected 133 32,
  .projected 133 33,
  .projected 133 34]

def eightModel_16975_17059 : Sat.Fmla := eightRefs_16975_17059.map eightInterpret

theorem eightMap_16975_17059 : eightRefs_16975_17059.map eightInterpret = eightModel_16975_17059 := rfl

theorem eightEq_16975_17059 : eightModel_16975_17059 = ThirteenPhaseSAT.eight_refutation.node_16975_17059 := by
  rfl

def eightRefs_17059_17143 : List (ClauseReference 52) := [
  .projected 133 35,
  .projected 133 36,
  .projected 133 37,
  .projected 133 38,
  .projected 133 39,
  .projected 133 40,
  .projected 133 41,
  .projected 133 42,
  .projected 133 43,
  .projected 133 44,
  .projected 133 45,
  .projected 133 46,
  .projected 133 47,
  .projected 133 48,
  .projected 133 49,
  .projected 133 50,
  .projected 133 51,
  .projected 133 52,
  .projected 133 53,
  .projected 133 54,
  .projected 133 55,
  .projected 133 56,
  .projected 133 57,
  .projected 133 58,
  .projected 133 59,
  .projected 133 60,
  .projected 133 61,
  .projected 133 62,
  .projected 133 63,
  .projected 133 64,
  .projected 133 65,
  .projected 133 66,
  .projected 133 67,
  .projected 133 68,
  .projected 133 69,
  .projected 133 70,
  .projected 133 71,
  .projected 133 72,
  .projected 133 73,
  .projected 133 74,
  .projected 133 75,
  .projected 133 76,
  .projected 133 77,
  .projected 133 78,
  .projected 133 79,
  .projected 133 80,
  .projected 133 81,
  .projected 133 82,
  .projected 133 83,
  .projected 133 84,
  .projected 133 85,
  .projected 133 86,
  .projected 133 87,
  .projected 133 88,
  .projected 133 89,
  .projected 133 90,
  .projected 133 91,
  .projected 133 92,
  .projected 133 93,
  .projected 133 94,
  .projected 133 95,
  .projected 133 96,
  .projected 133 97,
  .projected 133 98,
  .projected 133 99,
  .projected 133 100,
  .projected 133 101,
  .projected 133 102,
  .projected 133 103,
  .projected 133 104,
  .projected 133 105,
  .projected 133 106,
  .projected 133 107,
  .projected 133 108,
  .projected 133 109,
  .projected 133 110,
  .projected 133 111,
  .projected 133 112,
  .projected 133 113,
  .projected 133 114,
  .projected 133 115,
  .projected 133 116,
  .projected 133 117,
  .projected 133 118]

def eightModel_17059_17143 : Sat.Fmla := eightRefs_17059_17143.map eightInterpret

theorem eightMap_17059_17143 : eightRefs_17059_17143.map eightInterpret = eightModel_17059_17143 := rfl

theorem eightEq_17059_17143 : eightModel_17059_17143 = ThirteenPhaseSAT.eight_refutation.node_17059_17143 := by
  rfl

def eightRefs_16975_17143 : List (ClauseReference 52) := eightRefs_16975_17059 ++ eightRefs_17059_17143

def eightModel_16975_17143 : Sat.Fmla := eightModel_16975_17059 ++ eightModel_17059_17143

theorem eightMap_16975_17143 : eightRefs_16975_17143.map eightInterpret = eightModel_16975_17143 := by
  change (eightRefs_16975_17059 ++ eightRefs_17059_17143).map eightInterpret = eightModel_16975_17059 ++ eightModel_17059_17143
  rw [List.map_append, eightMap_16975_17059, eightMap_17059_17143]

theorem eightEq_16975_17143 : eightModel_16975_17143 = ThirteenPhaseSAT.eight_refutation.node_16975_17143 := by
  change eightModel_16975_17059 ++ eightModel_17059_17143 =
    ThirteenPhaseSAT.eight_refutation.node_16975_17059 ++
      ThirteenPhaseSAT.eight_refutation.node_17059_17143
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16975_17059 eightEq_17059_17143

def eightRefs_16807_17143 : List (ClauseReference 52) := eightRefs_16807_16975 ++ eightRefs_16975_17143

def eightModel_16807_17143 : Sat.Fmla := eightModel_16807_16975 ++ eightModel_16975_17143

theorem eightMap_16807_17143 : eightRefs_16807_17143.map eightInterpret = eightModel_16807_17143 := by
  change (eightRefs_16807_16975 ++ eightRefs_16975_17143).map eightInterpret = eightModel_16807_16975 ++ eightModel_16975_17143
  rw [List.map_append, eightMap_16807_16975, eightMap_16975_17143]

theorem eightEq_16807_17143 : eightModel_16807_17143 = ThirteenPhaseSAT.eight_refutation.node_16807_17143 := by
  change eightModel_16807_16975 ++ eightModel_16975_17143 =
    ThirteenPhaseSAT.eight_refutation.node_16807_16975 ++
      ThirteenPhaseSAT.eight_refutation.node_16975_17143
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16807_16975 eightEq_16975_17143

def eightRefs_17143_17227 : List (ClauseReference 52) := [
  .projected 133 119,
  .projected 133 120,
  .projected 133 121,
  .projected 133 122,
  .projected 133 123,
  .projected 133 124,
  .projected 133 125,
  .projected 133 126,
  .projected 133 127,
  .projected 134 0,
  .projected 134 1,
  .projected 134 2,
  .projected 134 3,
  .projected 134 4,
  .projected 134 5,
  .projected 134 6,
  .projected 134 7,
  .projected 134 8,
  .projected 134 9,
  .projected 134 10,
  .projected 134 11,
  .projected 134 12,
  .projected 134 13,
  .projected 134 14,
  .projected 134 15,
  .projected 134 16,
  .projected 134 17,
  .projected 134 18,
  .projected 134 19,
  .projected 134 20,
  .projected 134 21,
  .projected 134 22,
  .projected 134 23,
  .projected 134 24,
  .projected 134 25,
  .projected 134 26,
  .projected 134 27,
  .projected 134 28,
  .projected 134 29,
  .projected 134 30,
  .projected 134 31,
  .projected 134 32,
  .projected 134 33,
  .projected 134 34,
  .projected 134 35,
  .projected 134 36,
  .projected 134 37,
  .projected 134 38,
  .projected 134 39,
  .projected 134 40,
  .projected 134 41,
  .projected 134 42,
  .projected 134 43,
  .projected 134 44,
  .projected 134 45,
  .projected 134 46,
  .projected 134 47,
  .projected 134 48,
  .projected 134 49,
  .projected 134 50,
  .projected 134 51,
  .projected 134 52,
  .projected 134 53,
  .projected 134 54,
  .projected 134 55,
  .projected 134 56,
  .projected 134 57,
  .projected 134 58,
  .projected 134 59,
  .projected 134 60,
  .projected 134 61,
  .projected 134 62,
  .projected 134 63,
  .projected 134 64,
  .projected 134 65,
  .projected 134 66,
  .projected 134 67,
  .projected 134 68,
  .projected 134 69,
  .projected 134 70,
  .projected 134 71,
  .projected 134 72,
  .projected 134 73,
  .projected 134 74]

def eightModel_17143_17227 : Sat.Fmla := eightRefs_17143_17227.map eightInterpret

theorem eightMap_17143_17227 : eightRefs_17143_17227.map eightInterpret = eightModel_17143_17227 := rfl

theorem eightEq_17143_17227 : eightModel_17143_17227 = ThirteenPhaseSAT.eight_refutation.node_17143_17227 := by
  rfl

def eightRefs_17227_17311 : List (ClauseReference 52) := [
  .projected 134 75,
  .projected 134 76,
  .projected 134 77,
  .projected 134 78,
  .projected 134 79,
  .projected 134 80,
  .projected 134 81,
  .projected 134 82,
  .projected 134 83,
  .projected 134 84,
  .projected 134 85,
  .projected 134 86,
  .projected 134 87,
  .projected 134 88,
  .projected 134 89,
  .projected 134 90,
  .projected 134 91,
  .projected 134 92,
  .projected 134 93,
  .projected 134 94,
  .projected 134 95,
  .projected 134 96,
  .projected 134 97,
  .projected 134 98,
  .projected 134 99,
  .projected 134 100,
  .projected 134 101,
  .projected 134 102,
  .projected 134 103,
  .projected 134 104,
  .projected 134 105,
  .projected 134 106,
  .projected 134 107,
  .projected 134 108,
  .projected 134 109,
  .projected 134 110,
  .projected 134 111,
  .projected 134 112,
  .projected 134 113,
  .projected 134 114,
  .projected 134 115,
  .projected 134 116,
  .projected 134 117,
  .projected 134 118,
  .projected 134 119,
  .projected 134 120,
  .projected 134 121,
  .projected 134 122,
  .projected 134 123,
  .projected 134 124,
  .projected 134 125,
  .projected 134 126,
  .projected 134 127,
  .projected 135 0,
  .projected 135 1,
  .projected 135 2,
  .projected 135 3,
  .projected 135 4,
  .projected 135 5,
  .projected 135 6,
  .projected 135 7,
  .projected 135 8,
  .projected 135 9,
  .projected 135 10,
  .projected 135 11,
  .projected 135 12,
  .projected 135 13,
  .projected 135 14,
  .projected 135 15,
  .projected 135 16,
  .projected 135 17,
  .projected 135 18,
  .projected 135 19,
  .projected 135 20,
  .projected 135 21,
  .projected 135 22,
  .projected 135 23,
  .projected 135 24,
  .projected 135 25,
  .projected 135 26,
  .projected 135 27,
  .projected 135 28,
  .projected 135 29,
  .projected 135 30]

def eightModel_17227_17311 : Sat.Fmla := eightRefs_17227_17311.map eightInterpret

theorem eightMap_17227_17311 : eightRefs_17227_17311.map eightInterpret = eightModel_17227_17311 := rfl

theorem eightEq_17227_17311 : eightModel_17227_17311 = ThirteenPhaseSAT.eight_refutation.node_17227_17311 := by
  rfl

def eightRefs_17143_17311 : List (ClauseReference 52) := eightRefs_17143_17227 ++ eightRefs_17227_17311

def eightModel_17143_17311 : Sat.Fmla := eightModel_17143_17227 ++ eightModel_17227_17311

theorem eightMap_17143_17311 : eightRefs_17143_17311.map eightInterpret = eightModel_17143_17311 := by
  change (eightRefs_17143_17227 ++ eightRefs_17227_17311).map eightInterpret = eightModel_17143_17227 ++ eightModel_17227_17311
  rw [List.map_append, eightMap_17143_17227, eightMap_17227_17311]

theorem eightEq_17143_17311 : eightModel_17143_17311 = ThirteenPhaseSAT.eight_refutation.node_17143_17311 := by
  change eightModel_17143_17227 ++ eightModel_17227_17311 =
    ThirteenPhaseSAT.eight_refutation.node_17143_17227 ++
      ThirteenPhaseSAT.eight_refutation.node_17227_17311
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17143_17227 eightEq_17227_17311

def eightRefs_17311_17395 : List (ClauseReference 52) := [
  .projected 135 31,
  .projected 135 32,
  .projected 135 33,
  .projected 135 34,
  .projected 135 35,
  .projected 135 36,
  .projected 135 37,
  .projected 135 38,
  .projected 135 39,
  .projected 135 40,
  .projected 135 41,
  .projected 135 42,
  .projected 135 43,
  .projected 135 44,
  .projected 135 45,
  .projected 135 46,
  .projected 135 47,
  .projected 135 48,
  .projected 135 49,
  .projected 135 50,
  .projected 135 51,
  .projected 135 52,
  .projected 135 53,
  .projected 135 54,
  .projected 135 55,
  .projected 135 56,
  .projected 135 57,
  .projected 135 58,
  .projected 135 59,
  .projected 135 60,
  .projected 135 61,
  .projected 135 62,
  .projected 135 63,
  .projected 135 64,
  .projected 135 65,
  .projected 135 66,
  .projected 135 67,
  .projected 135 68,
  .projected 135 69,
  .projected 135 70,
  .projected 135 71,
  .projected 135 72,
  .projected 135 73,
  .projected 135 74,
  .projected 135 75,
  .projected 135 76,
  .projected 135 77,
  .projected 135 78,
  .projected 135 79,
  .projected 135 80,
  .projected 135 81,
  .projected 135 82,
  .projected 135 83,
  .projected 135 84,
  .projected 135 85,
  .projected 135 86,
  .projected 135 87,
  .projected 135 88,
  .projected 135 89,
  .projected 135 90,
  .projected 135 91,
  .projected 135 92,
  .projected 135 93,
  .projected 135 94,
  .projected 135 95,
  .projected 135 96,
  .projected 135 97,
  .projected 135 98,
  .projected 135 99,
  .projected 135 100,
  .projected 135 101,
  .projected 135 102,
  .projected 135 103,
  .projected 135 104,
  .projected 135 105,
  .projected 135 106,
  .projected 135 107,
  .projected 135 108,
  .projected 135 109,
  .projected 135 110,
  .projected 135 111,
  .projected 135 112,
  .projected 135 113,
  .projected 135 114]

def eightModel_17311_17395 : Sat.Fmla := eightRefs_17311_17395.map eightInterpret

theorem eightMap_17311_17395 : eightRefs_17311_17395.map eightInterpret = eightModel_17311_17395 := rfl

theorem eightEq_17311_17395 : eightModel_17311_17395 = ThirteenPhaseSAT.eight_refutation.node_17311_17395 := by
  rfl

def eightRefs_17395_17479 : List (ClauseReference 52) := [
  .projected 135 115,
  .projected 135 116,
  .projected 135 117,
  .projected 135 118,
  .projected 135 119,
  .projected 135 120,
  .projected 135 121,
  .projected 135 122,
  .projected 135 123,
  .projected 135 124,
  .projected 135 125,
  .projected 135 126,
  .projected 135 127,
  .projected 136 0,
  .projected 136 1,
  .projected 136 2,
  .projected 136 3,
  .projected 136 4,
  .projected 136 5,
  .projected 136 6,
  .projected 136 7,
  .projected 136 8,
  .projected 136 9,
  .projected 136 10,
  .projected 136 11,
  .projected 136 12,
  .projected 136 13,
  .projected 136 14,
  .projected 136 15,
  .projected 136 16,
  .projected 136 17,
  .projected 136 18,
  .projected 136 19,
  .projected 136 20,
  .projected 136 21,
  .projected 136 22,
  .projected 136 23,
  .projected 136 24,
  .projected 136 25,
  .projected 136 26,
  .projected 136 27,
  .projected 136 28,
  .projected 136 29,
  .projected 136 30,
  .projected 136 31,
  .projected 136 32,
  .projected 136 33,
  .projected 136 34,
  .projected 136 35,
  .projected 136 36,
  .projected 136 37,
  .projected 136 38,
  .projected 136 39,
  .projected 136 40,
  .projected 136 41,
  .projected 136 42,
  .projected 136 43,
  .projected 136 44,
  .projected 136 45,
  .projected 136 46,
  .projected 136 47,
  .projected 136 48,
  .projected 136 49,
  .projected 136 50,
  .projected 136 51,
  .projected 136 52,
  .projected 136 53,
  .projected 136 54,
  .projected 136 55,
  .projected 136 56,
  .projected 136 57,
  .projected 136 58,
  .projected 136 59,
  .projected 136 60,
  .projected 136 61,
  .projected 136 62,
  .projected 136 63,
  .projected 136 64,
  .projected 136 65,
  .projected 136 66,
  .projected 136 67,
  .projected 136 68,
  .projected 136 69,
  .projected 136 70]

def eightModel_17395_17479 : Sat.Fmla := eightRefs_17395_17479.map eightInterpret

theorem eightMap_17395_17479 : eightRefs_17395_17479.map eightInterpret = eightModel_17395_17479 := rfl

theorem eightEq_17395_17479 : eightModel_17395_17479 = ThirteenPhaseSAT.eight_refutation.node_17395_17479 := by
  rfl

def eightRefs_17311_17479 : List (ClauseReference 52) := eightRefs_17311_17395 ++ eightRefs_17395_17479

def eightModel_17311_17479 : Sat.Fmla := eightModel_17311_17395 ++ eightModel_17395_17479

theorem eightMap_17311_17479 : eightRefs_17311_17479.map eightInterpret = eightModel_17311_17479 := by
  change (eightRefs_17311_17395 ++ eightRefs_17395_17479).map eightInterpret = eightModel_17311_17395 ++ eightModel_17395_17479
  rw [List.map_append, eightMap_17311_17395, eightMap_17395_17479]

theorem eightEq_17311_17479 : eightModel_17311_17479 = ThirteenPhaseSAT.eight_refutation.node_17311_17479 := by
  change eightModel_17311_17395 ++ eightModel_17395_17479 =
    ThirteenPhaseSAT.eight_refutation.node_17311_17395 ++
      ThirteenPhaseSAT.eight_refutation.node_17395_17479
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17311_17395 eightEq_17395_17479

def eightRefs_17143_17479 : List (ClauseReference 52) := eightRefs_17143_17311 ++ eightRefs_17311_17479

def eightModel_17143_17479 : Sat.Fmla := eightModel_17143_17311 ++ eightModel_17311_17479

theorem eightMap_17143_17479 : eightRefs_17143_17479.map eightInterpret = eightModel_17143_17479 := by
  change (eightRefs_17143_17311 ++ eightRefs_17311_17479).map eightInterpret = eightModel_17143_17311 ++ eightModel_17311_17479
  rw [List.map_append, eightMap_17143_17311, eightMap_17311_17479]

theorem eightEq_17143_17479 : eightModel_17143_17479 = ThirteenPhaseSAT.eight_refutation.node_17143_17479 := by
  change eightModel_17143_17311 ++ eightModel_17311_17479 =
    ThirteenPhaseSAT.eight_refutation.node_17143_17311 ++
      ThirteenPhaseSAT.eight_refutation.node_17311_17479
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17143_17311 eightEq_17311_17479

def eightRefs_16807_17479 : List (ClauseReference 52) := eightRefs_16807_17143 ++ eightRefs_17143_17479

def eightModel_16807_17479 : Sat.Fmla := eightModel_16807_17143 ++ eightModel_17143_17479

theorem eightMap_16807_17479 : eightRefs_16807_17479.map eightInterpret = eightModel_16807_17479 := by
  change (eightRefs_16807_17143 ++ eightRefs_17143_17479).map eightInterpret = eightModel_16807_17143 ++ eightModel_17143_17479
  rw [List.map_append, eightMap_16807_17143, eightMap_17143_17479]

theorem eightEq_16807_17479 : eightModel_16807_17479 = ThirteenPhaseSAT.eight_refutation.node_16807_17479 := by
  change eightModel_16807_17143 ++ eightModel_17143_17479 =
    ThirteenPhaseSAT.eight_refutation.node_16807_17143 ++
      ThirteenPhaseSAT.eight_refutation.node_17143_17479
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16807_17143 eightEq_17143_17479

def eightRefs_16135_17479 : List (ClauseReference 52) := eightRefs_16135_16807 ++ eightRefs_16807_17479

def eightModel_16135_17479 : Sat.Fmla := eightModel_16135_16807 ++ eightModel_16807_17479

theorem eightMap_16135_17479 : eightRefs_16135_17479.map eightInterpret = eightModel_16135_17479 := by
  change (eightRefs_16135_16807 ++ eightRefs_16807_17479).map eightInterpret = eightModel_16135_16807 ++ eightModel_16807_17479
  rw [List.map_append, eightMap_16135_16807, eightMap_16807_17479]

theorem eightEq_16135_17479 : eightModel_16135_17479 = ThirteenPhaseSAT.eight_refutation.node_16135_17479 := by
  change eightModel_16135_16807 ++ eightModel_16807_17479 =
    ThirteenPhaseSAT.eight_refutation.node_16135_16807 ++
      ThirteenPhaseSAT.eight_refutation.node_16807_17479
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16135_16807 eightEq_16807_17479

def eightRefs_17479_17563 : List (ClauseReference 52) := [
  .projected 136 71,
  .projected 136 72,
  .projected 136 73,
  .projected 136 74,
  .projected 136 75,
  .projected 136 76,
  .projected 136 77,
  .projected 136 78,
  .projected 136 79,
  .projected 136 80,
  .projected 136 81,
  .projected 136 82,
  .projected 136 83,
  .projected 136 84,
  .projected 136 85,
  .projected 136 86,
  .projected 136 87,
  .projected 136 88,
  .projected 136 89,
  .projected 136 90,
  .projected 136 91,
  .projected 136 92,
  .projected 136 93,
  .projected 136 94,
  .projected 136 95,
  .projected 136 96,
  .projected 136 97,
  .projected 136 98,
  .projected 136 99,
  .projected 136 100,
  .projected 136 101,
  .projected 136 102,
  .projected 136 103,
  .projected 136 104,
  .projected 136 105,
  .projected 136 106,
  .projected 136 107,
  .projected 136 108,
  .projected 136 109,
  .projected 136 110,
  .projected 136 111,
  .projected 136 112,
  .projected 136 113,
  .projected 136 114,
  .projected 136 115,
  .projected 136 116,
  .projected 136 117,
  .projected 136 118,
  .projected 136 119,
  .projected 136 120,
  .projected 136 121,
  .projected 136 122,
  .projected 136 123,
  .projected 136 124,
  .projected 136 125,
  .projected 136 126,
  .projected 136 127,
  .projected 137 0,
  .projected 137 1,
  .projected 137 2,
  .projected 137 3,
  .projected 137 4,
  .projected 137 5,
  .projected 137 6,
  .projected 137 7,
  .projected 137 8,
  .projected 137 9,
  .projected 137 10,
  .projected 137 11,
  .projected 137 12,
  .projected 137 13,
  .projected 137 14,
  .projected 137 15,
  .projected 137 16,
  .projected 137 17,
  .projected 137 18,
  .projected 137 19,
  .projected 137 20,
  .projected 137 21,
  .projected 137 22,
  .projected 137 23,
  .projected 137 24,
  .projected 137 25,
  .projected 137 26]

def eightModel_17479_17563 : Sat.Fmla := eightRefs_17479_17563.map eightInterpret

theorem eightMap_17479_17563 : eightRefs_17479_17563.map eightInterpret = eightModel_17479_17563 := rfl

theorem eightEq_17479_17563 : eightModel_17479_17563 = ThirteenPhaseSAT.eight_refutation.node_17479_17563 := by
  rfl

def eightRefs_17563_17647 : List (ClauseReference 52) := [
  .projected 137 27,
  .projected 137 28,
  .projected 137 29,
  .projected 137 30,
  .projected 137 31,
  .projected 137 32,
  .projected 137 33,
  .projected 137 34,
  .projected 137 35,
  .projected 137 36,
  .projected 137 37,
  .projected 137 38,
  .projected 137 39,
  .projected 137 40,
  .projected 137 41,
  .projected 137 42,
  .projected 137 43,
  .projected 137 44,
  .projected 137 45,
  .projected 137 46,
  .projected 137 47,
  .projected 137 48,
  .projected 137 49,
  .projected 137 50,
  .projected 137 51,
  .projected 137 52,
  .projected 137 53,
  .projected 137 54,
  .projected 137 55,
  .projected 137 56,
  .projected 137 57,
  .projected 137 58,
  .projected 137 59,
  .projected 137 60,
  .projected 137 61,
  .projected 137 62,
  .projected 137 63,
  .projected 137 64,
  .projected 137 65,
  .projected 137 66,
  .projected 137 67,
  .projected 137 68,
  .projected 137 69,
  .projected 137 70,
  .projected 137 71,
  .projected 137 72,
  .projected 137 73,
  .projected 137 74,
  .projected 137 75,
  .projected 137 76,
  .projected 137 77,
  .projected 137 78,
  .projected 137 79,
  .projected 137 80,
  .projected 137 81,
  .projected 137 82,
  .projected 137 83,
  .projected 137 84,
  .projected 137 85,
  .projected 137 86,
  .projected 137 87,
  .projected 137 88,
  .projected 137 89,
  .projected 137 90,
  .projected 137 91,
  .projected 137 92,
  .projected 137 93,
  .projected 137 94,
  .projected 137 95,
  .projected 137 96,
  .projected 137 97,
  .projected 137 98,
  .projected 137 99,
  .projected 137 100,
  .projected 137 101,
  .projected 137 102,
  .projected 137 103,
  .projected 137 104,
  .projected 137 105,
  .projected 137 106,
  .projected 137 107,
  .projected 137 108,
  .projected 137 109,
  .projected 137 110]

def eightModel_17563_17647 : Sat.Fmla := eightRefs_17563_17647.map eightInterpret

theorem eightMap_17563_17647 : eightRefs_17563_17647.map eightInterpret = eightModel_17563_17647 := rfl

theorem eightEq_17563_17647 : eightModel_17563_17647 = ThirteenPhaseSAT.eight_refutation.node_17563_17647 := by
  rfl

def eightRefs_17479_17647 : List (ClauseReference 52) := eightRefs_17479_17563 ++ eightRefs_17563_17647

def eightModel_17479_17647 : Sat.Fmla := eightModel_17479_17563 ++ eightModel_17563_17647

theorem eightMap_17479_17647 : eightRefs_17479_17647.map eightInterpret = eightModel_17479_17647 := by
  change (eightRefs_17479_17563 ++ eightRefs_17563_17647).map eightInterpret = eightModel_17479_17563 ++ eightModel_17563_17647
  rw [List.map_append, eightMap_17479_17563, eightMap_17563_17647]

theorem eightEq_17479_17647 : eightModel_17479_17647 = ThirteenPhaseSAT.eight_refutation.node_17479_17647 := by
  change eightModel_17479_17563 ++ eightModel_17563_17647 =
    ThirteenPhaseSAT.eight_refutation.node_17479_17563 ++
      ThirteenPhaseSAT.eight_refutation.node_17563_17647
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17479_17563 eightEq_17563_17647

def eightRefs_17647_17731 : List (ClauseReference 52) := [
  .projected 137 111,
  .projected 137 112,
  .projected 137 113,
  .projected 137 114,
  .projected 137 115,
  .projected 137 116,
  .projected 137 117,
  .projected 137 118,
  .projected 137 119,
  .projected 137 120,
  .projected 137 121,
  .projected 137 122,
  .projected 137 123,
  .projected 137 124,
  .projected 137 125,
  .projected 137 126,
  .projected 137 127,
  .projected 138 0,
  .projected 138 1,
  .projected 138 2,
  .projected 138 3,
  .projected 138 4,
  .projected 138 5,
  .projected 138 6,
  .projected 138 7,
  .projected 138 8,
  .projected 138 9,
  .projected 138 10,
  .projected 138 11,
  .projected 138 12,
  .projected 138 13,
  .projected 138 14,
  .projected 138 15,
  .projected 138 16,
  .projected 138 17,
  .projected 138 18,
  .projected 138 19,
  .projected 138 20,
  .projected 138 21,
  .projected 138 22,
  .projected 138 23,
  .projected 138 24,
  .projected 138 25,
  .projected 138 26,
  .projected 138 27,
  .projected 138 28,
  .projected 138 29,
  .projected 138 30,
  .projected 138 31,
  .projected 138 32,
  .projected 138 33,
  .projected 138 34,
  .projected 138 35,
  .projected 138 36,
  .projected 138 37,
  .projected 138 38,
  .projected 138 39,
  .projected 138 40,
  .projected 138 41,
  .projected 138 42,
  .projected 138 43,
  .projected 138 44,
  .projected 138 45,
  .projected 138 46,
  .projected 138 47,
  .projected 138 48,
  .projected 138 49,
  .projected 138 50,
  .projected 138 51,
  .projected 138 52,
  .projected 138 53,
  .projected 138 54,
  .projected 138 55,
  .projected 138 56,
  .projected 138 57,
  .projected 138 58,
  .projected 138 59,
  .projected 138 60,
  .projected 138 61,
  .projected 138 62,
  .projected 138 63,
  .projected 138 64,
  .projected 138 65,
  .projected 138 66]

def eightModel_17647_17731 : Sat.Fmla := eightRefs_17647_17731.map eightInterpret

theorem eightMap_17647_17731 : eightRefs_17647_17731.map eightInterpret = eightModel_17647_17731 := rfl

theorem eightEq_17647_17731 : eightModel_17647_17731 = ThirteenPhaseSAT.eight_refutation.node_17647_17731 := by
  rfl

def eightRefs_17731_17815 : List (ClauseReference 52) := [
  .projected 138 67,
  .projected 138 68,
  .projected 138 69,
  .projected 138 70,
  .projected 138 71,
  .projected 138 72,
  .projected 138 73,
  .projected 138 74,
  .projected 138 75,
  .projected 138 76,
  .projected 138 77,
  .projected 138 78,
  .projected 138 79,
  .projected 138 80,
  .projected 138 81,
  .projected 138 82,
  .projected 138 83,
  .projected 138 84,
  .projected 138 85,
  .projected 138 86,
  .projected 138 87,
  .projected 138 88,
  .projected 138 89,
  .projected 138 90,
  .projected 138 91,
  .projected 138 92,
  .projected 138 93,
  .projected 138 94,
  .projected 138 95,
  .projected 138 96,
  .projected 138 97,
  .projected 138 98,
  .projected 138 99,
  .projected 138 100,
  .projected 138 101,
  .projected 138 102,
  .projected 138 103,
  .projected 138 104,
  .projected 138 105,
  .projected 138 106,
  .projected 138 107,
  .projected 138 108,
  .projected 138 109,
  .projected 138 110,
  .projected 138 111,
  .projected 138 112,
  .projected 138 113,
  .projected 138 114,
  .projected 138 115,
  .projected 138 116,
  .projected 138 117,
  .projected 138 118,
  .projected 138 119,
  .projected 138 120,
  .projected 138 121,
  .projected 138 122,
  .projected 138 123,
  .projected 138 124,
  .projected 138 125,
  .projected 138 126,
  .projected 138 127,
  .projected 139 0,
  .projected 139 1,
  .projected 139 2,
  .projected 139 3,
  .projected 139 4,
  .projected 139 5,
  .projected 139 6,
  .projected 139 7,
  .projected 139 8,
  .projected 139 9,
  .projected 139 10,
  .projected 139 11,
  .projected 139 12,
  .projected 139 13,
  .projected 139 14,
  .projected 139 15,
  .projected 139 16,
  .projected 139 17,
  .projected 139 18,
  .projected 139 19,
  .projected 139 20,
  .projected 139 21,
  .projected 139 22]

def eightModel_17731_17815 : Sat.Fmla := eightRefs_17731_17815.map eightInterpret

theorem eightMap_17731_17815 : eightRefs_17731_17815.map eightInterpret = eightModel_17731_17815 := rfl

theorem eightEq_17731_17815 : eightModel_17731_17815 = ThirteenPhaseSAT.eight_refutation.node_17731_17815 := by
  rfl

def eightRefs_17647_17815 : List (ClauseReference 52) := eightRefs_17647_17731 ++ eightRefs_17731_17815

def eightModel_17647_17815 : Sat.Fmla := eightModel_17647_17731 ++ eightModel_17731_17815

theorem eightMap_17647_17815 : eightRefs_17647_17815.map eightInterpret = eightModel_17647_17815 := by
  change (eightRefs_17647_17731 ++ eightRefs_17731_17815).map eightInterpret = eightModel_17647_17731 ++ eightModel_17731_17815
  rw [List.map_append, eightMap_17647_17731, eightMap_17731_17815]

theorem eightEq_17647_17815 : eightModel_17647_17815 = ThirteenPhaseSAT.eight_refutation.node_17647_17815 := by
  change eightModel_17647_17731 ++ eightModel_17731_17815 =
    ThirteenPhaseSAT.eight_refutation.node_17647_17731 ++
      ThirteenPhaseSAT.eight_refutation.node_17731_17815
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17647_17731 eightEq_17731_17815

def eightRefs_17479_17815 : List (ClauseReference 52) := eightRefs_17479_17647 ++ eightRefs_17647_17815

def eightModel_17479_17815 : Sat.Fmla := eightModel_17479_17647 ++ eightModel_17647_17815

theorem eightMap_17479_17815 : eightRefs_17479_17815.map eightInterpret = eightModel_17479_17815 := by
  change (eightRefs_17479_17647 ++ eightRefs_17647_17815).map eightInterpret = eightModel_17479_17647 ++ eightModel_17647_17815
  rw [List.map_append, eightMap_17479_17647, eightMap_17647_17815]

theorem eightEq_17479_17815 : eightModel_17479_17815 = ThirteenPhaseSAT.eight_refutation.node_17479_17815 := by
  change eightModel_17479_17647 ++ eightModel_17647_17815 =
    ThirteenPhaseSAT.eight_refutation.node_17479_17647 ++
      ThirteenPhaseSAT.eight_refutation.node_17647_17815
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17479_17647 eightEq_17647_17815

def eightRefs_17815_17899 : List (ClauseReference 52) := [
  .projected 139 23,
  .projected 139 24,
  .projected 139 25,
  .projected 139 26,
  .projected 139 27,
  .projected 139 28,
  .projected 139 29,
  .projected 139 30,
  .projected 139 31,
  .projected 139 32,
  .projected 139 33,
  .projected 139 34,
  .projected 139 35,
  .projected 139 36,
  .projected 139 37,
  .projected 139 38,
  .projected 139 39,
  .projected 139 40,
  .projected 139 41,
  .projected 139 42,
  .projected 139 43,
  .projected 139 44,
  .projected 139 45,
  .projected 139 46,
  .projected 139 47,
  .projected 139 48,
  .projected 139 49,
  .projected 139 50,
  .projected 139 51,
  .projected 139 52,
  .projected 139 53,
  .projected 139 54,
  .projected 139 55,
  .projected 139 56,
  .projected 139 57,
  .projected 139 58,
  .projected 139 59,
  .projected 139 60,
  .projected 139 61,
  .projected 139 62,
  .projected 139 63,
  .projected 139 64,
  .projected 139 65,
  .projected 139 66,
  .projected 139 67,
  .projected 139 68,
  .projected 139 69,
  .projected 139 70,
  .projected 139 71,
  .projected 139 72,
  .projected 139 73,
  .projected 139 74,
  .projected 139 75,
  .projected 139 76,
  .projected 139 77,
  .projected 139 78,
  .projected 139 79,
  .projected 139 80,
  .projected 139 81,
  .projected 139 82,
  .projected 139 83,
  .projected 139 84,
  .projected 139 85,
  .projected 139 86,
  .projected 139 87,
  .projected 139 88,
  .projected 139 89,
  .projected 139 90,
  .projected 139 91,
  .projected 139 92,
  .projected 139 93,
  .projected 139 94,
  .projected 139 95,
  .projected 139 96,
  .projected 139 97,
  .projected 139 98,
  .projected 139 99,
  .projected 139 100,
  .projected 139 101,
  .projected 139 102,
  .projected 139 103,
  .projected 139 104,
  .projected 139 105,
  .projected 139 106]

def eightModel_17815_17899 : Sat.Fmla := eightRefs_17815_17899.map eightInterpret

theorem eightMap_17815_17899 : eightRefs_17815_17899.map eightInterpret = eightModel_17815_17899 := rfl

theorem eightEq_17815_17899 : eightModel_17815_17899 = ThirteenPhaseSAT.eight_refutation.node_17815_17899 := by
  rfl

def eightRefs_17899_17983 : List (ClauseReference 52) := [
  .projected 139 107,
  .projected 139 108,
  .projected 139 109,
  .projected 139 110,
  .projected 139 111,
  .projected 139 112,
  .projected 139 113,
  .projected 139 114,
  .projected 139 115,
  .projected 139 116,
  .projected 139 117,
  .projected 139 118,
  .projected 139 119,
  .projected 139 120,
  .projected 139 121,
  .projected 139 122,
  .projected 139 123,
  .projected 139 124,
  .projected 139 125,
  .projected 139 126,
  .projected 139 127,
  .projected 140 0,
  .projected 140 1,
  .projected 140 2,
  .projected 140 3,
  .projected 140 4,
  .projected 140 5,
  .projected 140 6,
  .projected 140 7,
  .projected 140 8,
  .projected 140 9,
  .projected 140 10,
  .projected 140 11,
  .projected 140 12,
  .projected 140 13,
  .projected 140 14,
  .projected 140 15,
  .projected 140 16,
  .projected 140 17,
  .projected 140 18,
  .projected 140 19,
  .projected 140 20,
  .projected 140 21,
  .projected 140 22,
  .projected 140 23,
  .projected 140 24,
  .projected 140 25,
  .projected 140 26,
  .projected 140 27,
  .projected 140 28,
  .projected 140 29,
  .projected 140 30,
  .projected 140 31,
  .projected 140 32,
  .projected 140 33,
  .projected 140 34,
  .projected 140 35,
  .projected 140 36,
  .projected 140 37,
  .projected 140 38,
  .projected 140 39,
  .projected 140 40,
  .projected 140 41,
  .projected 140 42,
  .projected 140 43,
  .projected 140 44,
  .projected 140 45,
  .projected 140 46,
  .projected 140 47,
  .projected 140 48,
  .projected 140 49,
  .projected 140 50,
  .projected 140 51,
  .projected 140 52,
  .projected 140 53,
  .projected 140 54,
  .projected 140 55,
  .projected 140 56,
  .projected 140 57,
  .projected 140 58,
  .projected 140 59,
  .projected 140 60,
  .projected 140 61,
  .projected 140 62]

def eightModel_17899_17983 : Sat.Fmla := eightRefs_17899_17983.map eightInterpret

theorem eightMap_17899_17983 : eightRefs_17899_17983.map eightInterpret = eightModel_17899_17983 := rfl

theorem eightEq_17899_17983 : eightModel_17899_17983 = ThirteenPhaseSAT.eight_refutation.node_17899_17983 := by
  rfl

def eightRefs_17815_17983 : List (ClauseReference 52) := eightRefs_17815_17899 ++ eightRefs_17899_17983

def eightModel_17815_17983 : Sat.Fmla := eightModel_17815_17899 ++ eightModel_17899_17983

theorem eightMap_17815_17983 : eightRefs_17815_17983.map eightInterpret = eightModel_17815_17983 := by
  change (eightRefs_17815_17899 ++ eightRefs_17899_17983).map eightInterpret = eightModel_17815_17899 ++ eightModel_17899_17983
  rw [List.map_append, eightMap_17815_17899, eightMap_17899_17983]

theorem eightEq_17815_17983 : eightModel_17815_17983 = ThirteenPhaseSAT.eight_refutation.node_17815_17983 := by
  change eightModel_17815_17899 ++ eightModel_17899_17983 =
    ThirteenPhaseSAT.eight_refutation.node_17815_17899 ++
      ThirteenPhaseSAT.eight_refutation.node_17899_17983
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17815_17899 eightEq_17899_17983

def eightRefs_17983_18067 : List (ClauseReference 52) := [
  .projected 140 63,
  .projected 140 64,
  .projected 140 65,
  .projected 140 66,
  .projected 140 67,
  .projected 140 68,
  .projected 140 69,
  .projected 140 70,
  .projected 140 71,
  .projected 140 72,
  .projected 140 73,
  .projected 140 74,
  .projected 140 75,
  .projected 140 76,
  .projected 140 77,
  .projected 140 78,
  .projected 140 79,
  .projected 140 80,
  .projected 140 81,
  .projected 140 82,
  .projected 140 83,
  .projected 140 84,
  .projected 140 85,
  .projected 140 86,
  .projected 140 87,
  .projected 140 88,
  .projected 140 89,
  .projected 140 90,
  .projected 140 91,
  .projected 140 92,
  .projected 140 93,
  .projected 140 94,
  .projected 140 95,
  .projected 140 96,
  .projected 140 97,
  .projected 140 98,
  .projected 140 99,
  .projected 140 100,
  .projected 140 101,
  .projected 140 102,
  .projected 140 103,
  .projected 140 104,
  .projected 140 105,
  .projected 140 106,
  .projected 140 107,
  .projected 140 108,
  .projected 140 109,
  .projected 140 110,
  .projected 140 111,
  .projected 140 112,
  .projected 140 113,
  .projected 140 114,
  .projected 140 115,
  .projected 140 116,
  .projected 140 117,
  .projected 140 118,
  .projected 140 119,
  .projected 140 120,
  .projected 140 121,
  .projected 140 122,
  .projected 140 123,
  .projected 140 124,
  .projected 140 125,
  .projected 140 126,
  .projected 140 127,
  .projected 141 0,
  .projected 141 1,
  .projected 141 2,
  .projected 141 3,
  .projected 141 4,
  .projected 141 5,
  .projected 141 6,
  .projected 141 7,
  .projected 141 8,
  .projected 141 9,
  .projected 141 10,
  .projected 141 11,
  .projected 141 12,
  .projected 141 13,
  .projected 141 14,
  .projected 141 15,
  .projected 141 16,
  .projected 141 17,
  .projected 141 18]

def eightModel_17983_18067 : Sat.Fmla := eightRefs_17983_18067.map eightInterpret

theorem eightMap_17983_18067 : eightRefs_17983_18067.map eightInterpret = eightModel_17983_18067 := rfl

theorem eightEq_17983_18067 : eightModel_17983_18067 = ThirteenPhaseSAT.eight_refutation.node_17983_18067 := by
  rfl

def eightRefs_18067_18151 : List (ClauseReference 52) := [
  .projected 141 19,
  .projected 141 20,
  .projected 141 21,
  .projected 141 22,
  .projected 141 23,
  .projected 141 24,
  .projected 141 25,
  .projected 141 26,
  .projected 141 27,
  .projected 141 28,
  .projected 141 29,
  .projected 141 30,
  .projected 141 31,
  .projected 141 32,
  .projected 141 33,
  .projected 141 34,
  .projected 141 35,
  .projected 141 36,
  .projected 141 37,
  .projected 141 38,
  .projected 141 39,
  .projected 141 40,
  .projected 141 41,
  .projected 141 42,
  .projected 141 43,
  .projected 141 44,
  .projected 141 45,
  .projected 141 46,
  .projected 141 47,
  .projected 141 48,
  .projected 141 49,
  .projected 141 50,
  .projected 141 51,
  .projected 141 52,
  .projected 141 53,
  .projected 141 54,
  .projected 141 55,
  .projected 141 56,
  .projected 141 57,
  .projected 141 58,
  .projected 141 59,
  .projected 141 60,
  .projected 141 61,
  .projected 141 62,
  .projected 141 63,
  .projected 141 64,
  .projected 141 65,
  .projected 141 66,
  .projected 141 67,
  .projected 141 68,
  .projected 141 69,
  .projected 141 70,
  .projected 141 71,
  .projected 141 72,
  .projected 141 73,
  .projected 141 74,
  .projected 141 75,
  .projected 141 76,
  .projected 141 77,
  .projected 141 78,
  .projected 141 79,
  .projected 141 80,
  .projected 141 81,
  .projected 141 82,
  .projected 141 83,
  .projected 141 84,
  .projected 141 85,
  .projected 141 86,
  .projected 141 87,
  .projected 141 88,
  .projected 141 89,
  .projected 141 90,
  .projected 141 91,
  .projected 141 92,
  .projected 141 93,
  .projected 141 94,
  .projected 141 95,
  .projected 141 96,
  .projected 141 97,
  .projected 141 98,
  .projected 141 99,
  .projected 141 100,
  .projected 141 101,
  .projected 141 102]

def eightModel_18067_18151 : Sat.Fmla := eightRefs_18067_18151.map eightInterpret

theorem eightMap_18067_18151 : eightRefs_18067_18151.map eightInterpret = eightModel_18067_18151 := rfl

theorem eightEq_18067_18151 : eightModel_18067_18151 = ThirteenPhaseSAT.eight_refutation.node_18067_18151 := by
  rfl

def eightRefs_17983_18151 : List (ClauseReference 52) := eightRefs_17983_18067 ++ eightRefs_18067_18151

def eightModel_17983_18151 : Sat.Fmla := eightModel_17983_18067 ++ eightModel_18067_18151

theorem eightMap_17983_18151 : eightRefs_17983_18151.map eightInterpret = eightModel_17983_18151 := by
  change (eightRefs_17983_18067 ++ eightRefs_18067_18151).map eightInterpret = eightModel_17983_18067 ++ eightModel_18067_18151
  rw [List.map_append, eightMap_17983_18067, eightMap_18067_18151]

theorem eightEq_17983_18151 : eightModel_17983_18151 = ThirteenPhaseSAT.eight_refutation.node_17983_18151 := by
  change eightModel_17983_18067 ++ eightModel_18067_18151 =
    ThirteenPhaseSAT.eight_refutation.node_17983_18067 ++
      ThirteenPhaseSAT.eight_refutation.node_18067_18151
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17983_18067 eightEq_18067_18151

def eightRefs_17815_18151 : List (ClauseReference 52) := eightRefs_17815_17983 ++ eightRefs_17983_18151

def eightModel_17815_18151 : Sat.Fmla := eightModel_17815_17983 ++ eightModel_17983_18151

theorem eightMap_17815_18151 : eightRefs_17815_18151.map eightInterpret = eightModel_17815_18151 := by
  change (eightRefs_17815_17983 ++ eightRefs_17983_18151).map eightInterpret = eightModel_17815_17983 ++ eightModel_17983_18151
  rw [List.map_append, eightMap_17815_17983, eightMap_17983_18151]

theorem eightEq_17815_18151 : eightModel_17815_18151 = ThirteenPhaseSAT.eight_refutation.node_17815_18151 := by
  change eightModel_17815_17983 ++ eightModel_17983_18151 =
    ThirteenPhaseSAT.eight_refutation.node_17815_17983 ++
      ThirteenPhaseSAT.eight_refutation.node_17983_18151
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17815_17983 eightEq_17983_18151

def eightRefs_17479_18151 : List (ClauseReference 52) := eightRefs_17479_17815 ++ eightRefs_17815_18151

def eightModel_17479_18151 : Sat.Fmla := eightModel_17479_17815 ++ eightModel_17815_18151

theorem eightMap_17479_18151 : eightRefs_17479_18151.map eightInterpret = eightModel_17479_18151 := by
  change (eightRefs_17479_17815 ++ eightRefs_17815_18151).map eightInterpret = eightModel_17479_17815 ++ eightModel_17815_18151
  rw [List.map_append, eightMap_17479_17815, eightMap_17815_18151]

theorem eightEq_17479_18151 : eightModel_17479_18151 = ThirteenPhaseSAT.eight_refutation.node_17479_18151 := by
  change eightModel_17479_17815 ++ eightModel_17815_18151 =
    ThirteenPhaseSAT.eight_refutation.node_17479_17815 ++
      ThirteenPhaseSAT.eight_refutation.node_17815_18151
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17479_17815 eightEq_17815_18151

def eightRefs_18151_18235 : List (ClauseReference 52) := [
  .projected 141 103,
  .projected 141 104,
  .projected 141 105,
  .projected 141 106,
  .projected 141 107,
  .projected 141 108,
  .projected 141 109,
  .projected 141 110,
  .projected 141 111,
  .projected 141 112,
  .projected 141 113,
  .projected 141 114,
  .projected 141 115,
  .projected 141 116,
  .projected 141 117,
  .projected 141 118,
  .projected 141 119,
  .projected 141 120,
  .projected 141 121,
  .projected 141 122,
  .projected 141 123,
  .projected 141 124,
  .projected 141 125,
  .projected 141 126,
  .projected 141 127,
  .projected 142 0,
  .projected 142 1,
  .projected 142 2,
  .projected 142 3,
  .projected 142 4,
  .projected 142 5,
  .projected 142 6,
  .projected 142 7,
  .projected 142 8,
  .projected 142 9,
  .projected 142 10,
  .projected 142 11,
  .projected 142 12,
  .projected 142 13,
  .projected 142 14,
  .projected 142 15,
  .projected 142 16,
  .projected 142 17,
  .projected 142 18,
  .projected 142 19,
  .projected 142 20,
  .projected 142 21,
  .projected 142 22,
  .projected 142 23,
  .projected 142 24,
  .projected 142 25,
  .projected 142 26,
  .projected 142 27,
  .projected 142 28,
  .projected 142 29,
  .projected 142 30,
  .projected 142 31,
  .projected 142 32,
  .projected 142 33,
  .projected 142 34,
  .projected 142 35,
  .projected 142 36,
  .projected 142 37,
  .projected 142 38,
  .projected 142 39,
  .projected 142 40,
  .projected 142 41,
  .projected 142 42,
  .projected 142 43,
  .projected 142 44,
  .projected 142 45,
  .projected 142 46,
  .projected 142 47,
  .projected 142 48,
  .projected 142 49,
  .projected 142 50,
  .projected 142 51,
  .projected 142 52,
  .projected 142 53,
  .projected 142 54,
  .projected 142 55,
  .projected 142 56,
  .projected 142 57,
  .projected 142 58]

def eightModel_18151_18235 : Sat.Fmla := eightRefs_18151_18235.map eightInterpret

theorem eightMap_18151_18235 : eightRefs_18151_18235.map eightInterpret = eightModel_18151_18235 := rfl

theorem eightEq_18151_18235 : eightModel_18151_18235 = ThirteenPhaseSAT.eight_refutation.node_18151_18235 := by
  rfl

def eightRefs_18235_18319 : List (ClauseReference 52) := [
  .projected 142 59,
  .projected 142 60,
  .projected 142 61,
  .projected 142 62,
  .projected 142 63,
  .projected 142 64,
  .projected 142 65,
  .projected 142 66,
  .projected 142 67,
  .projected 142 68,
  .projected 142 69,
  .projected 142 70,
  .projected 142 71,
  .projected 142 72,
  .projected 142 73,
  .projected 142 74,
  .projected 142 75,
  .projected 142 76,
  .projected 142 77,
  .projected 142 78,
  .projected 142 79,
  .projected 142 80,
  .projected 142 81,
  .projected 142 82,
  .projected 142 83,
  .projected 142 84,
  .projected 142 85,
  .projected 142 86,
  .projected 142 87,
  .projected 142 88,
  .projected 142 89,
  .projected 142 90,
  .projected 142 91,
  .projected 142 92,
  .projected 142 93,
  .projected 142 94,
  .projected 142 95,
  .projected 142 96,
  .projected 142 97,
  .projected 142 98,
  .projected 142 99,
  .projected 142 100,
  .projected 142 101,
  .projected 142 102,
  .projected 142 103,
  .projected 142 104,
  .projected 142 105,
  .projected 142 106,
  .projected 142 107,
  .projected 142 108,
  .projected 142 109,
  .projected 142 110,
  .projected 142 111,
  .projected 142 112,
  .projected 142 113,
  .projected 142 114,
  .projected 142 115,
  .projected 142 116,
  .projected 142 117,
  .projected 142 118,
  .projected 142 119,
  .projected 142 120,
  .projected 142 121,
  .projected 142 122,
  .projected 142 123,
  .projected 142 124,
  .projected 142 125,
  .projected 142 126,
  .projected 142 127,
  .projected 143 0,
  .projected 143 1,
  .projected 143 2,
  .projected 143 3,
  .projected 143 4,
  .projected 143 5,
  .projected 143 6,
  .projected 143 7,
  .projected 143 8,
  .projected 143 9,
  .projected 143 10,
  .projected 143 11,
  .projected 143 12,
  .projected 143 13,
  .projected 143 14]

def eightModel_18235_18319 : Sat.Fmla := eightRefs_18235_18319.map eightInterpret

theorem eightMap_18235_18319 : eightRefs_18235_18319.map eightInterpret = eightModel_18235_18319 := rfl

theorem eightEq_18235_18319 : eightModel_18235_18319 = ThirteenPhaseSAT.eight_refutation.node_18235_18319 := by
  rfl

def eightRefs_18151_18319 : List (ClauseReference 52) := eightRefs_18151_18235 ++ eightRefs_18235_18319

def eightModel_18151_18319 : Sat.Fmla := eightModel_18151_18235 ++ eightModel_18235_18319

theorem eightMap_18151_18319 : eightRefs_18151_18319.map eightInterpret = eightModel_18151_18319 := by
  change (eightRefs_18151_18235 ++ eightRefs_18235_18319).map eightInterpret = eightModel_18151_18235 ++ eightModel_18235_18319
  rw [List.map_append, eightMap_18151_18235, eightMap_18235_18319]

theorem eightEq_18151_18319 : eightModel_18151_18319 = ThirteenPhaseSAT.eight_refutation.node_18151_18319 := by
  change eightModel_18151_18235 ++ eightModel_18235_18319 =
    ThirteenPhaseSAT.eight_refutation.node_18151_18235 ++
      ThirteenPhaseSAT.eight_refutation.node_18235_18319
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18151_18235 eightEq_18235_18319

def eightRefs_18319_18403 : List (ClauseReference 52) := [
  .projected 143 15,
  .projected 143 16,
  .projected 143 17,
  .projected 143 18,
  .projected 143 19,
  .projected 143 20,
  .projected 143 21,
  .projected 143 22,
  .projected 143 23,
  .projected 143 24,
  .projected 143 25,
  .projected 143 26,
  .projected 143 27,
  .projected 143 28,
  .projected 143 29,
  .projected 143 30,
  .projected 143 31,
  .projected 143 32,
  .projected 143 33,
  .projected 143 34,
  .projected 143 35,
  .projected 143 36,
  .projected 143 37,
  .projected 143 38,
  .projected 143 39,
  .projected 143 40,
  .projected 143 41,
  .projected 143 42,
  .projected 143 43,
  .projected 143 44,
  .projected 143 45,
  .projected 143 46,
  .projected 143 47,
  .projected 143 48,
  .projected 143 49,
  .projected 143 50,
  .projected 143 51,
  .projected 143 52,
  .projected 143 53,
  .projected 143 54,
  .projected 143 55,
  .projected 143 56,
  .projected 143 57,
  .projected 143 58,
  .projected 143 59,
  .projected 143 60,
  .projected 143 61,
  .projected 143 62,
  .projected 143 63,
  .projected 143 64,
  .projected 143 65,
  .projected 143 66,
  .projected 143 67,
  .projected 143 68,
  .projected 143 69,
  .projected 143 70,
  .projected 143 71,
  .projected 143 72,
  .projected 143 73,
  .projected 143 74,
  .projected 143 75,
  .projected 143 76,
  .projected 143 77,
  .projected 143 78,
  .projected 143 79,
  .projected 143 80,
  .projected 143 81,
  .projected 143 82,
  .projected 143 83,
  .projected 143 84,
  .projected 143 85,
  .projected 143 86,
  .projected 143 87,
  .projected 143 88,
  .projected 143 89,
  .projected 143 90,
  .projected 143 91,
  .projected 143 92,
  .projected 143 93,
  .projected 143 94,
  .projected 143 95,
  .projected 143 96,
  .projected 143 97,
  .projected 143 98]

def eightModel_18319_18403 : Sat.Fmla := eightRefs_18319_18403.map eightInterpret

theorem eightMap_18319_18403 : eightRefs_18319_18403.map eightInterpret = eightModel_18319_18403 := rfl

theorem eightEq_18319_18403 : eightModel_18319_18403 = ThirteenPhaseSAT.eight_refutation.node_18319_18403 := by
  rfl

def eightRefs_18403_18487 : List (ClauseReference 52) := [
  .projected 143 99,
  .projected 143 100,
  .projected 143 101,
  .projected 143 102,
  .projected 143 103,
  .projected 143 104,
  .projected 143 105,
  .projected 143 106,
  .projected 143 107,
  .projected 143 108,
  .projected 143 109,
  .projected 143 110,
  .projected 143 111,
  .projected 143 112,
  .projected 143 113,
  .projected 143 114,
  .projected 143 115,
  .projected 143 116,
  .projected 143 117,
  .projected 143 118,
  .projected 143 119,
  .projected 143 120,
  .projected 143 121,
  .projected 143 122,
  .projected 143 123,
  .projected 143 124,
  .projected 143 125,
  .projected 143 126,
  .projected 143 127,
  .projected 144 0,
  .projected 144 1,
  .projected 144 2,
  .projected 144 3,
  .projected 144 4,
  .projected 144 5,
  .projected 144 6,
  .projected 144 7,
  .projected 144 8,
  .projected 144 9,
  .projected 144 10,
  .projected 144 11,
  .projected 144 12,
  .projected 144 13,
  .projected 144 14,
  .projected 144 15,
  .projected 144 16,
  .projected 144 17,
  .projected 144 18,
  .projected 144 19,
  .projected 144 20,
  .projected 144 21,
  .projected 144 22,
  .projected 144 23,
  .projected 144 24,
  .projected 144 25,
  .projected 144 26,
  .projected 144 27,
  .projected 144 28,
  .projected 144 29,
  .projected 144 30,
  .projected 144 31,
  .projected 144 32,
  .projected 144 33,
  .projected 144 34,
  .projected 144 35,
  .projected 144 36,
  .projected 144 37,
  .projected 144 38,
  .projected 144 39,
  .projected 144 40,
  .projected 144 41,
  .projected 144 42,
  .projected 144 43,
  .projected 144 44,
  .projected 144 45,
  .projected 144 46,
  .projected 144 47,
  .projected 144 48,
  .projected 144 49,
  .projected 144 50,
  .projected 144 51,
  .projected 144 52,
  .projected 144 53,
  .projected 144 54]

def eightModel_18403_18487 : Sat.Fmla := eightRefs_18403_18487.map eightInterpret

theorem eightMap_18403_18487 : eightRefs_18403_18487.map eightInterpret = eightModel_18403_18487 := rfl

theorem eightEq_18403_18487 : eightModel_18403_18487 = ThirteenPhaseSAT.eight_refutation.node_18403_18487 := by
  rfl

def eightRefs_18319_18487 : List (ClauseReference 52) := eightRefs_18319_18403 ++ eightRefs_18403_18487

def eightModel_18319_18487 : Sat.Fmla := eightModel_18319_18403 ++ eightModel_18403_18487

theorem eightMap_18319_18487 : eightRefs_18319_18487.map eightInterpret = eightModel_18319_18487 := by
  change (eightRefs_18319_18403 ++ eightRefs_18403_18487).map eightInterpret = eightModel_18319_18403 ++ eightModel_18403_18487
  rw [List.map_append, eightMap_18319_18403, eightMap_18403_18487]

theorem eightEq_18319_18487 : eightModel_18319_18487 = ThirteenPhaseSAT.eight_refutation.node_18319_18487 := by
  change eightModel_18319_18403 ++ eightModel_18403_18487 =
    ThirteenPhaseSAT.eight_refutation.node_18319_18403 ++
      ThirteenPhaseSAT.eight_refutation.node_18403_18487
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18319_18403 eightEq_18403_18487

def eightRefs_18151_18487 : List (ClauseReference 52) := eightRefs_18151_18319 ++ eightRefs_18319_18487

def eightModel_18151_18487 : Sat.Fmla := eightModel_18151_18319 ++ eightModel_18319_18487

theorem eightMap_18151_18487 : eightRefs_18151_18487.map eightInterpret = eightModel_18151_18487 := by
  change (eightRefs_18151_18319 ++ eightRefs_18319_18487).map eightInterpret = eightModel_18151_18319 ++ eightModel_18319_18487
  rw [List.map_append, eightMap_18151_18319, eightMap_18319_18487]

theorem eightEq_18151_18487 : eightModel_18151_18487 = ThirteenPhaseSAT.eight_refutation.node_18151_18487 := by
  change eightModel_18151_18319 ++ eightModel_18319_18487 =
    ThirteenPhaseSAT.eight_refutation.node_18151_18319 ++
      ThirteenPhaseSAT.eight_refutation.node_18319_18487
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18151_18319 eightEq_18319_18487

def eightRefs_18487_18571 : List (ClauseReference 52) := [
  .projected 144 55,
  .projected 144 56,
  .projected 144 57,
  .projected 144 58,
  .projected 144 59,
  .projected 144 60,
  .projected 144 61,
  .projected 144 62,
  .projected 144 63,
  .projected 144 64,
  .projected 144 65,
  .projected 144 66,
  .projected 144 67,
  .projected 144 68,
  .projected 144 69,
  .projected 144 70,
  .projected 144 71,
  .projected 144 72,
  .projected 144 73,
  .projected 144 74,
  .projected 144 75,
  .projected 144 76,
  .projected 144 77,
  .projected 144 78,
  .projected 144 79,
  .projected 144 80,
  .projected 144 81,
  .projected 144 82,
  .projected 144 83,
  .projected 144 84,
  .projected 144 85,
  .projected 144 86,
  .projected 144 87,
  .projected 144 88,
  .projected 144 89,
  .projected 144 90,
  .projected 144 91,
  .projected 144 92,
  .projected 144 93,
  .projected 144 94,
  .projected 144 95,
  .projected 144 96,
  .projected 144 97,
  .projected 144 98,
  .projected 144 99,
  .projected 144 100,
  .projected 144 101,
  .projected 144 102,
  .projected 144 103,
  .projected 144 104,
  .projected 144 105,
  .projected 144 106,
  .projected 144 107,
  .projected 144 108,
  .projected 144 109,
  .projected 144 110,
  .projected 144 111,
  .projected 144 112,
  .projected 144 113,
  .projected 144 114,
  .projected 144 115,
  .projected 144 116,
  .projected 144 117,
  .projected 144 118,
  .projected 144 119,
  .projected 144 120,
  .projected 144 121,
  .projected 144 122,
  .projected 144 123,
  .projected 144 124,
  .projected 144 125,
  .projected 144 126,
  .projected 144 127,
  .projected 145 0,
  .projected 145 1,
  .projected 145 2,
  .projected 145 3,
  .projected 145 4,
  .projected 145 5,
  .projected 145 6,
  .projected 145 7,
  .projected 145 8,
  .projected 145 9,
  .projected 145 10]

def eightModel_18487_18571 : Sat.Fmla := eightRefs_18487_18571.map eightInterpret

theorem eightMap_18487_18571 : eightRefs_18487_18571.map eightInterpret = eightModel_18487_18571 := rfl

theorem eightEq_18487_18571 : eightModel_18487_18571 = ThirteenPhaseSAT.eight_refutation.node_18487_18571 := by
  rfl

def eightRefs_18571_18655 : List (ClauseReference 52) := [
  .projected 145 11,
  .projected 145 12,
  .projected 145 13,
  .projected 145 14,
  .projected 145 15,
  .projected 145 16,
  .projected 145 17,
  .projected 145 18,
  .projected 145 19,
  .projected 145 20,
  .projected 145 21,
  .projected 145 22,
  .projected 145 23,
  .projected 145 24,
  .projected 145 25,
  .projected 145 26,
  .projected 145 27,
  .projected 145 28,
  .projected 145 29,
  .projected 145 30,
  .projected 145 31,
  .projected 145 32,
  .projected 145 33,
  .projected 145 34,
  .projected 145 35,
  .projected 145 36,
  .projected 145 37,
  .projected 145 38,
  .projected 145 39,
  .projected 145 40,
  .projected 145 41,
  .projected 145 42,
  .projected 145 43,
  .projected 145 44,
  .projected 145 45,
  .projected 145 46,
  .projected 145 47,
  .projected 145 48,
  .projected 145 49,
  .projected 145 50,
  .projected 145 51,
  .projected 145 52,
  .projected 145 53,
  .projected 145 54,
  .projected 145 55,
  .projected 145 56,
  .projected 145 57,
  .projected 145 58,
  .projected 145 59,
  .projected 145 60,
  .projected 145 61,
  .projected 145 62,
  .projected 145 63,
  .projected 145 64,
  .projected 145 65,
  .projected 145 66,
  .projected 145 67,
  .projected 145 68,
  .projected 145 69,
  .projected 145 70,
  .projected 145 71,
  .projected 145 72,
  .projected 145 73,
  .projected 145 74,
  .projected 145 75,
  .projected 145 76,
  .projected 145 77,
  .projected 145 78,
  .projected 145 79,
  .projected 145 80,
  .projected 145 81,
  .projected 145 82,
  .projected 145 83,
  .projected 145 84,
  .projected 145 85,
  .projected 145 86,
  .projected 145 87,
  .projected 145 88,
  .projected 145 89,
  .projected 145 90,
  .projected 145 91,
  .projected 145 92,
  .projected 145 93,
  .projected 145 94]

def eightModel_18571_18655 : Sat.Fmla := eightRefs_18571_18655.map eightInterpret

theorem eightMap_18571_18655 : eightRefs_18571_18655.map eightInterpret = eightModel_18571_18655 := rfl

theorem eightEq_18571_18655 : eightModel_18571_18655 = ThirteenPhaseSAT.eight_refutation.node_18571_18655 := by
  rfl

def eightRefs_18487_18655 : List (ClauseReference 52) := eightRefs_18487_18571 ++ eightRefs_18571_18655

def eightModel_18487_18655 : Sat.Fmla := eightModel_18487_18571 ++ eightModel_18571_18655

theorem eightMap_18487_18655 : eightRefs_18487_18655.map eightInterpret = eightModel_18487_18655 := by
  change (eightRefs_18487_18571 ++ eightRefs_18571_18655).map eightInterpret = eightModel_18487_18571 ++ eightModel_18571_18655
  rw [List.map_append, eightMap_18487_18571, eightMap_18571_18655]

theorem eightEq_18487_18655 : eightModel_18487_18655 = ThirteenPhaseSAT.eight_refutation.node_18487_18655 := by
  change eightModel_18487_18571 ++ eightModel_18571_18655 =
    ThirteenPhaseSAT.eight_refutation.node_18487_18571 ++
      ThirteenPhaseSAT.eight_refutation.node_18571_18655
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18487_18571 eightEq_18571_18655

def eightRefs_18655_18739 : List (ClauseReference 52) := [
  .projected 145 95,
  .projected 145 96,
  .projected 145 97,
  .projected 145 98,
  .projected 145 99,
  .projected 145 100,
  .projected 145 101,
  .projected 145 102,
  .projected 145 103,
  .projected 145 104,
  .projected 145 105,
  .projected 145 106,
  .projected 145 107,
  .projected 145 108,
  .projected 145 109,
  .projected 145 110,
  .projected 145 111,
  .projected 145 112,
  .projected 145 113,
  .projected 145 114,
  .projected 145 115,
  .projected 145 116,
  .projected 145 117,
  .projected 145 118,
  .projected 145 119,
  .projected 145 120,
  .projected 145 121,
  .projected 145 122,
  .projected 145 123,
  .projected 145 124,
  .projected 145 125,
  .projected 145 126,
  .projected 145 127,
  .projected 146 0,
  .projected 146 1,
  .projected 146 2,
  .projected 146 3,
  .projected 146 4,
  .projected 146 5,
  .projected 146 6,
  .projected 146 7,
  .projected 146 8,
  .projected 146 9,
  .projected 146 10,
  .projected 146 11,
  .projected 146 12,
  .projected 146 13,
  .projected 146 14,
  .projected 146 15,
  .projected 146 16,
  .projected 146 17,
  .projected 146 18,
  .projected 146 19,
  .projected 146 20,
  .projected 146 21,
  .projected 146 22,
  .projected 146 23,
  .projected 146 24,
  .projected 146 25,
  .projected 146 26,
  .projected 146 27,
  .projected 146 28,
  .projected 146 29,
  .projected 146 30,
  .projected 146 31,
  .projected 146 32,
  .projected 146 33,
  .projected 146 34,
  .projected 146 35,
  .projected 146 36,
  .projected 146 37,
  .projected 146 38,
  .projected 146 39,
  .projected 146 40,
  .projected 146 41,
  .projected 146 42,
  .projected 146 43,
  .projected 146 44,
  .projected 146 45,
  .projected 146 46,
  .projected 146 47,
  .projected 146 48,
  .projected 146 49,
  .projected 146 50]

def eightModel_18655_18739 : Sat.Fmla := eightRefs_18655_18739.map eightInterpret

theorem eightMap_18655_18739 : eightRefs_18655_18739.map eightInterpret = eightModel_18655_18739 := rfl

theorem eightEq_18655_18739 : eightModel_18655_18739 = ThirteenPhaseSAT.eight_refutation.node_18655_18739 := by
  rfl

def eightRefs_18739_18824 : List (ClauseReference 52) := [
  .projected 146 51,
  .projected 146 52,
  .projected 146 53,
  .projected 146 54,
  .projected 146 55,
  .projected 146 56,
  .projected 146 57,
  .projected 146 58,
  .projected 146 59,
  .projected 146 60,
  .projected 146 61,
  .projected 146 62,
  .projected 146 63,
  .projected 146 64,
  .projected 146 65,
  .projected 146 66,
  .projected 146 67,
  .projected 146 68,
  .projected 146 69,
  .projected 146 70,
  .projected 146 71,
  .projected 146 72,
  .projected 146 73,
  .projected 146 74,
  .projected 146 75,
  .projected 146 76,
  .projected 146 77,
  .projected 146 78,
  .projected 146 79,
  .projected 146 80,
  .projected 146 81,
  .projected 146 82,
  .projected 146 83,
  .projected 146 84,
  .projected 146 85,
  .projected 146 86,
  .projected 146 87,
  .projected 146 88,
  .projected 146 89,
  .projected 146 90,
  .projected 146 91,
  .projected 146 92,
  .projected 146 93,
  .projected 146 94,
  .projected 146 95,
  .projected 146 96,
  .projected 146 97,
  .projected 146 98,
  .projected 146 99,
  .projected 146 100,
  .projected 146 101,
  .projected 146 102,
  .projected 146 103,
  .projected 146 104,
  .projected 146 105,
  .projected 146 106,
  .projected 146 107,
  .projected 146 108,
  .projected 146 109,
  .projected 146 110,
  .projected 146 111,
  .projected 146 112,
  .projected 146 113,
  .projected 146 114,
  .projected 146 115,
  .projected 146 116,
  .projected 146 117,
  .projected 146 118,
  .projected 146 119,
  .projected 146 120,
  .projected 146 121,
  .projected 146 122,
  .projected 146 123,
  .projected 146 124,
  .projected 146 125,
  .projected 146 126,
  .projected 146 127,
  .projected 147 0,
  .projected 147 1,
  .projected 147 2,
  .projected 147 3,
  .projected 147 4,
  .projected 147 5,
  .projected 147 6,
  .projected 147 7]

def eightModel_18739_18824 : Sat.Fmla := eightRefs_18739_18824.map eightInterpret

theorem eightMap_18739_18824 : eightRefs_18739_18824.map eightInterpret = eightModel_18739_18824 := rfl

theorem eightEq_18739_18824 : eightModel_18739_18824 = ThirteenPhaseSAT.eight_refutation.node_18739_18824 := by
  rfl

def eightRefs_18655_18824 : List (ClauseReference 52) := eightRefs_18655_18739 ++ eightRefs_18739_18824

def eightModel_18655_18824 : Sat.Fmla := eightModel_18655_18739 ++ eightModel_18739_18824

theorem eightMap_18655_18824 : eightRefs_18655_18824.map eightInterpret = eightModel_18655_18824 := by
  change (eightRefs_18655_18739 ++ eightRefs_18739_18824).map eightInterpret = eightModel_18655_18739 ++ eightModel_18739_18824
  rw [List.map_append, eightMap_18655_18739, eightMap_18739_18824]

theorem eightEq_18655_18824 : eightModel_18655_18824 = ThirteenPhaseSAT.eight_refutation.node_18655_18824 := by
  change eightModel_18655_18739 ++ eightModel_18739_18824 =
    ThirteenPhaseSAT.eight_refutation.node_18655_18739 ++
      ThirteenPhaseSAT.eight_refutation.node_18739_18824
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18655_18739 eightEq_18739_18824

def eightRefs_18487_18824 : List (ClauseReference 52) := eightRefs_18487_18655 ++ eightRefs_18655_18824

def eightModel_18487_18824 : Sat.Fmla := eightModel_18487_18655 ++ eightModel_18655_18824

theorem eightMap_18487_18824 : eightRefs_18487_18824.map eightInterpret = eightModel_18487_18824 := by
  change (eightRefs_18487_18655 ++ eightRefs_18655_18824).map eightInterpret = eightModel_18487_18655 ++ eightModel_18655_18824
  rw [List.map_append, eightMap_18487_18655, eightMap_18655_18824]

theorem eightEq_18487_18824 : eightModel_18487_18824 = ThirteenPhaseSAT.eight_refutation.node_18487_18824 := by
  change eightModel_18487_18655 ++ eightModel_18655_18824 =
    ThirteenPhaseSAT.eight_refutation.node_18487_18655 ++
      ThirteenPhaseSAT.eight_refutation.node_18655_18824
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18487_18655 eightEq_18655_18824

def eightRefs_18151_18824 : List (ClauseReference 52) := eightRefs_18151_18487 ++ eightRefs_18487_18824

def eightModel_18151_18824 : Sat.Fmla := eightModel_18151_18487 ++ eightModel_18487_18824

theorem eightMap_18151_18824 : eightRefs_18151_18824.map eightInterpret = eightModel_18151_18824 := by
  change (eightRefs_18151_18487 ++ eightRefs_18487_18824).map eightInterpret = eightModel_18151_18487 ++ eightModel_18487_18824
  rw [List.map_append, eightMap_18151_18487, eightMap_18487_18824]

theorem eightEq_18151_18824 : eightModel_18151_18824 = ThirteenPhaseSAT.eight_refutation.node_18151_18824 := by
  change eightModel_18151_18487 ++ eightModel_18487_18824 =
    ThirteenPhaseSAT.eight_refutation.node_18151_18487 ++
      ThirteenPhaseSAT.eight_refutation.node_18487_18824
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18151_18487 eightEq_18487_18824

def eightRefs_17479_18824 : List (ClauseReference 52) := eightRefs_17479_18151 ++ eightRefs_18151_18824

def eightModel_17479_18824 : Sat.Fmla := eightModel_17479_18151 ++ eightModel_18151_18824

theorem eightMap_17479_18824 : eightRefs_17479_18824.map eightInterpret = eightModel_17479_18824 := by
  change (eightRefs_17479_18151 ++ eightRefs_18151_18824).map eightInterpret = eightModel_17479_18151 ++ eightModel_18151_18824
  rw [List.map_append, eightMap_17479_18151, eightMap_18151_18824]

theorem eightEq_17479_18824 : eightModel_17479_18824 = ThirteenPhaseSAT.eight_refutation.node_17479_18824 := by
  change eightModel_17479_18151 ++ eightModel_18151_18824 =
    ThirteenPhaseSAT.eight_refutation.node_17479_18151 ++
      ThirteenPhaseSAT.eight_refutation.node_18151_18824
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_17479_18151 eightEq_18151_18824

def eightRefs_16135_18824 : List (ClauseReference 52) := eightRefs_16135_17479 ++ eightRefs_17479_18824

def eightModel_16135_18824 : Sat.Fmla := eightModel_16135_17479 ++ eightModel_17479_18824

theorem eightMap_16135_18824 : eightRefs_16135_18824.map eightInterpret = eightModel_16135_18824 := by
  change (eightRefs_16135_17479 ++ eightRefs_17479_18824).map eightInterpret = eightModel_16135_17479 ++ eightModel_17479_18824
  rw [List.map_append, eightMap_16135_17479, eightMap_17479_18824]

theorem eightEq_16135_18824 : eightModel_16135_18824 = ThirteenPhaseSAT.eight_refutation.node_16135_18824 := by
  change eightModel_16135_17479 ++ eightModel_17479_18824 =
    ThirteenPhaseSAT.eight_refutation.node_16135_17479 ++
      ThirteenPhaseSAT.eight_refutation.node_17479_18824
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16135_17479 eightEq_17479_18824

def eightRefs_18824_18908 : List (ClauseReference 52) := [
  .projected 147 8,
  .projected 147 9,
  .projected 147 10,
  .projected 147 11,
  .projected 147 12,
  .projected 147 13,
  .projected 147 14,
  .projected 147 15,
  .projected 147 16,
  .projected 147 17,
  .projected 147 18,
  .projected 147 19,
  .projected 147 20,
  .projected 147 21,
  .projected 147 22,
  .projected 147 23,
  .projected 147 24,
  .projected 147 25,
  .projected 147 26,
  .projected 147 27,
  .projected 147 28,
  .projected 147 29,
  .projected 147 30,
  .projected 147 31,
  .projected 147 32,
  .projected 147 33,
  .projected 147 34,
  .projected 147 35,
  .projected 147 36,
  .projected 147 37,
  .projected 147 38,
  .projected 147 39,
  .projected 147 40,
  .projected 147 41,
  .projected 147 42,
  .projected 147 43,
  .projected 147 44,
  .projected 147 45,
  .projected 147 46,
  .projected 147 47,
  .projected 147 48,
  .projected 147 49,
  .projected 147 50,
  .projected 147 51,
  .projected 147 52,
  .projected 147 53,
  .projected 147 54,
  .projected 147 55,
  .projected 147 56,
  .projected 147 57,
  .projected 147 58,
  .projected 147 59,
  .projected 147 60,
  .projected 147 61,
  .projected 147 62,
  .projected 147 63,
  .projected 147 64,
  .projected 147 65,
  .projected 147 66,
  .projected 147 67,
  .projected 147 68,
  .projected 147 69,
  .projected 147 70,
  .projected 147 71,
  .projected 147 72,
  .projected 147 73,
  .projected 147 74,
  .projected 147 75,
  .projected 147 76,
  .projected 147 77,
  .projected 147 78,
  .projected 147 79,
  .projected 147 80,
  .projected 147 81,
  .projected 147 82,
  .projected 147 83,
  .projected 147 84,
  .projected 147 85,
  .projected 147 86,
  .projected 147 87,
  .projected 147 88,
  .projected 147 89,
  .projected 147 90,
  .projected 147 91]

def eightModel_18824_18908 : Sat.Fmla := eightRefs_18824_18908.map eightInterpret

theorem eightMap_18824_18908 : eightRefs_18824_18908.map eightInterpret = eightModel_18824_18908 := rfl

theorem eightEq_18824_18908 : eightModel_18824_18908 = ThirteenPhaseSAT.eight_refutation.node_18824_18908 := by
  rfl

def eightRefs_18908_18992 : List (ClauseReference 52) := [
  .projected 147 92,
  .projected 147 93,
  .projected 147 94,
  .projected 147 95,
  .projected 147 96,
  .projected 147 97,
  .projected 147 98,
  .projected 147 99,
  .projected 147 100,
  .projected 147 101,
  .projected 147 102,
  .projected 147 103,
  .projected 147 104,
  .projected 147 105,
  .projected 147 106,
  .projected 147 107,
  .projected 147 108,
  .projected 147 109,
  .projected 147 110,
  .projected 147 111,
  .projected 147 112,
  .projected 147 113,
  .projected 147 114,
  .projected 147 115,
  .projected 147 116,
  .projected 147 117,
  .projected 147 118,
  .projected 147 119,
  .projected 147 120,
  .projected 147 121,
  .projected 147 122,
  .projected 147 123,
  .projected 147 124,
  .projected 147 125,
  .projected 147 126,
  .projected 147 127,
  .projected 148 0,
  .projected 148 1,
  .projected 148 2,
  .projected 148 3,
  .projected 148 4,
  .projected 148 5,
  .projected 148 6,
  .projected 148 7,
  .projected 148 8,
  .projected 148 9,
  .projected 148 10,
  .projected 148 11,
  .projected 148 12,
  .projected 148 13,
  .projected 148 14,
  .projected 148 15,
  .projected 148 16,
  .projected 148 17,
  .projected 148 18,
  .projected 148 19,
  .projected 148 20,
  .projected 148 21,
  .projected 148 22,
  .projected 148 23,
  .projected 148 24,
  .projected 148 25,
  .projected 148 26,
  .projected 148 27,
  .projected 148 28,
  .projected 148 29,
  .projected 148 30,
  .projected 148 31,
  .projected 148 32,
  .projected 148 33,
  .projected 148 34,
  .projected 148 35,
  .projected 148 36,
  .projected 148 37,
  .projected 148 38,
  .projected 148 39,
  .projected 148 40,
  .projected 148 41,
  .projected 148 42,
  .projected 148 43,
  .projected 148 44,
  .projected 148 45,
  .projected 148 46,
  .projected 148 47]

def eightModel_18908_18992 : Sat.Fmla := eightRefs_18908_18992.map eightInterpret

theorem eightMap_18908_18992 : eightRefs_18908_18992.map eightInterpret = eightModel_18908_18992 := rfl

theorem eightEq_18908_18992 : eightModel_18908_18992 = ThirteenPhaseSAT.eight_refutation.node_18908_18992 := by
  rfl

def eightRefs_18824_18992 : List (ClauseReference 52) := eightRefs_18824_18908 ++ eightRefs_18908_18992

def eightModel_18824_18992 : Sat.Fmla := eightModel_18824_18908 ++ eightModel_18908_18992

theorem eightMap_18824_18992 : eightRefs_18824_18992.map eightInterpret = eightModel_18824_18992 := by
  change (eightRefs_18824_18908 ++ eightRefs_18908_18992).map eightInterpret = eightModel_18824_18908 ++ eightModel_18908_18992
  rw [List.map_append, eightMap_18824_18908, eightMap_18908_18992]

theorem eightEq_18824_18992 : eightModel_18824_18992 = ThirteenPhaseSAT.eight_refutation.node_18824_18992 := by
  change eightModel_18824_18908 ++ eightModel_18908_18992 =
    ThirteenPhaseSAT.eight_refutation.node_18824_18908 ++
      ThirteenPhaseSAT.eight_refutation.node_18908_18992
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18824_18908 eightEq_18908_18992

def eightRefs_18992_19076 : List (ClauseReference 52) := [
  .projected 148 48,
  .projected 148 49,
  .projected 148 50,
  .projected 148 51,
  .projected 148 52,
  .projected 148 53,
  .projected 148 54,
  .projected 148 55,
  .projected 148 56,
  .projected 148 57,
  .projected 148 58,
  .projected 148 59,
  .projected 148 60,
  .projected 148 61,
  .projected 148 62,
  .projected 148 63,
  .projected 148 64,
  .projected 148 65,
  .projected 148 66,
  .projected 148 67,
  .projected 148 68,
  .projected 148 69,
  .projected 148 70,
  .projected 148 71,
  .projected 148 72,
  .projected 148 73,
  .projected 148 74,
  .projected 148 75,
  .projected 148 76,
  .projected 148 77,
  .projected 148 78,
  .projected 148 79,
  .projected 148 80,
  .projected 148 81,
  .projected 148 82,
  .projected 148 83,
  .projected 148 84,
  .projected 148 85,
  .projected 148 86,
  .projected 148 87,
  .projected 148 88,
  .projected 148 89,
  .projected 148 90,
  .projected 148 91,
  .projected 148 92,
  .projected 148 93,
  .projected 148 94,
  .projected 148 95,
  .projected 148 96,
  .projected 148 97,
  .projected 148 98,
  .projected 148 99,
  .projected 148 100,
  .projected 148 101,
  .projected 148 102,
  .projected 148 103,
  .projected 148 104,
  .projected 148 105,
  .projected 148 106,
  .projected 148 107,
  .projected 148 108,
  .projected 148 109,
  .projected 148 110,
  .projected 148 111,
  .projected 148 112,
  .projected 148 113,
  .projected 148 114,
  .projected 148 115,
  .projected 148 116,
  .projected 148 117,
  .projected 148 118,
  .projected 148 119,
  .projected 148 120,
  .projected 148 121,
  .projected 148 122,
  .projected 148 123,
  .projected 148 124,
  .projected 148 125,
  .projected 148 126,
  .projected 148 127,
  .projected 149 0,
  .projected 149 1,
  .projected 149 2,
  .projected 149 3]

def eightModel_18992_19076 : Sat.Fmla := eightRefs_18992_19076.map eightInterpret

theorem eightMap_18992_19076 : eightRefs_18992_19076.map eightInterpret = eightModel_18992_19076 := rfl

theorem eightEq_18992_19076 : eightModel_18992_19076 = ThirteenPhaseSAT.eight_refutation.node_18992_19076 := by
  rfl

def eightRefs_19076_19160 : List (ClauseReference 52) := [
  .projected 149 4,
  .projected 149 5,
  .projected 149 6,
  .projected 149 7,
  .projected 149 8,
  .projected 149 9,
  .projected 149 10,
  .projected 149 11,
  .projected 149 12,
  .projected 149 13,
  .projected 149 14,
  .projected 149 15,
  .projected 149 16,
  .projected 149 17,
  .projected 149 18,
  .projected 149 19,
  .projected 149 20,
  .projected 149 21,
  .projected 149 22,
  .projected 149 23,
  .projected 149 24,
  .projected 149 25,
  .projected 149 26,
  .projected 149 27,
  .projected 149 28,
  .projected 149 29,
  .projected 149 30,
  .projected 149 31,
  .projected 149 32,
  .projected 149 33,
  .projected 149 34,
  .projected 149 35,
  .projected 149 36,
  .projected 149 37,
  .projected 149 38,
  .projected 149 39,
  .projected 149 40,
  .projected 149 41,
  .projected 149 42,
  .projected 149 43,
  .projected 149 44,
  .projected 149 45,
  .projected 149 46,
  .projected 149 47,
  .projected 149 48,
  .projected 149 49,
  .projected 149 50,
  .projected 149 51,
  .projected 149 52,
  .projected 149 53,
  .projected 149 54,
  .projected 149 55,
  .projected 149 56,
  .projected 149 57,
  .projected 149 58,
  .projected 149 59,
  .projected 149 60,
  .projected 149 61,
  .projected 149 62,
  .projected 149 63,
  .projected 149 64,
  .projected 149 65,
  .projected 149 66,
  .projected 149 67,
  .projected 149 68,
  .projected 149 69,
  .projected 149 70,
  .projected 149 71,
  .projected 149 72,
  .projected 149 73,
  .projected 149 74,
  .projected 149 75,
  .projected 149 76,
  .projected 149 77,
  .projected 149 78,
  .projected 149 79,
  .projected 149 80,
  .projected 149 81,
  .projected 149 82,
  .projected 149 83,
  .projected 149 84,
  .projected 149 85,
  .projected 149 86,
  .projected 149 87]

def eightModel_19076_19160 : Sat.Fmla := eightRefs_19076_19160.map eightInterpret

theorem eightMap_19076_19160 : eightRefs_19076_19160.map eightInterpret = eightModel_19076_19160 := rfl

theorem eightEq_19076_19160 : eightModel_19076_19160 = ThirteenPhaseSAT.eight_refutation.node_19076_19160 := by
  rfl

def eightRefs_18992_19160 : List (ClauseReference 52) := eightRefs_18992_19076 ++ eightRefs_19076_19160

def eightModel_18992_19160 : Sat.Fmla := eightModel_18992_19076 ++ eightModel_19076_19160

theorem eightMap_18992_19160 : eightRefs_18992_19160.map eightInterpret = eightModel_18992_19160 := by
  change (eightRefs_18992_19076 ++ eightRefs_19076_19160).map eightInterpret = eightModel_18992_19076 ++ eightModel_19076_19160
  rw [List.map_append, eightMap_18992_19076, eightMap_19076_19160]

theorem eightEq_18992_19160 : eightModel_18992_19160 = ThirteenPhaseSAT.eight_refutation.node_18992_19160 := by
  change eightModel_18992_19076 ++ eightModel_19076_19160 =
    ThirteenPhaseSAT.eight_refutation.node_18992_19076 ++
      ThirteenPhaseSAT.eight_refutation.node_19076_19160
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18992_19076 eightEq_19076_19160

def eightRefs_18824_19160 : List (ClauseReference 52) := eightRefs_18824_18992 ++ eightRefs_18992_19160

def eightModel_18824_19160 : Sat.Fmla := eightModel_18824_18992 ++ eightModel_18992_19160

theorem eightMap_18824_19160 : eightRefs_18824_19160.map eightInterpret = eightModel_18824_19160 := by
  change (eightRefs_18824_18992 ++ eightRefs_18992_19160).map eightInterpret = eightModel_18824_18992 ++ eightModel_18992_19160
  rw [List.map_append, eightMap_18824_18992, eightMap_18992_19160]

theorem eightEq_18824_19160 : eightModel_18824_19160 = ThirteenPhaseSAT.eight_refutation.node_18824_19160 := by
  change eightModel_18824_18992 ++ eightModel_18992_19160 =
    ThirteenPhaseSAT.eight_refutation.node_18824_18992 ++
      ThirteenPhaseSAT.eight_refutation.node_18992_19160
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18824_18992 eightEq_18992_19160

def eightRefs_19160_19244 : List (ClauseReference 52) := [
  .projected 149 88,
  .projected 149 89,
  .projected 149 90,
  .projected 149 91,
  .projected 149 92,
  .projected 149 93,
  .projected 149 94,
  .projected 149 95,
  .projected 149 96,
  .projected 149 97,
  .projected 149 98,
  .projected 149 99,
  .projected 149 100,
  .projected 149 101,
  .projected 149 102,
  .projected 149 103,
  .projected 149 104,
  .projected 149 105,
  .projected 149 106,
  .projected 149 107,
  .projected 149 108,
  .projected 149 109,
  .projected 149 110,
  .projected 149 111,
  .projected 149 112,
  .projected 149 113,
  .projected 149 114,
  .projected 149 115,
  .projected 149 116,
  .projected 149 117,
  .projected 149 118,
  .projected 149 119,
  .projected 149 120,
  .projected 149 121,
  .projected 149 122,
  .projected 149 123,
  .projected 149 124,
  .projected 149 125,
  .projected 149 126,
  .projected 149 127,
  .projected 150 0,
  .projected 150 1,
  .projected 150 2,
  .projected 150 3,
  .projected 150 4,
  .projected 150 5,
  .projected 150 6,
  .projected 150 7,
  .projected 150 8,
  .projected 150 9,
  .projected 150 10,
  .projected 150 11,
  .projected 150 12,
  .projected 150 13,
  .projected 150 14,
  .projected 150 15,
  .projected 150 16,
  .projected 150 17,
  .projected 150 18,
  .projected 150 19,
  .projected 150 20,
  .projected 150 21,
  .projected 150 22,
  .projected 150 23,
  .projected 150 24,
  .projected 150 25,
  .projected 150 26,
  .projected 150 27,
  .projected 150 28,
  .projected 150 29,
  .projected 150 30,
  .projected 150 31,
  .projected 150 32,
  .projected 150 33,
  .projected 150 34,
  .projected 150 35,
  .projected 150 36,
  .projected 150 37,
  .projected 150 38,
  .projected 150 39,
  .projected 150 40,
  .projected 150 41,
  .projected 150 42,
  .projected 150 43]

def eightModel_19160_19244 : Sat.Fmla := eightRefs_19160_19244.map eightInterpret

theorem eightMap_19160_19244 : eightRefs_19160_19244.map eightInterpret = eightModel_19160_19244 := rfl

theorem eightEq_19160_19244 : eightModel_19160_19244 = ThirteenPhaseSAT.eight_refutation.node_19160_19244 := by
  rfl

def eightRefs_19244_19328 : List (ClauseReference 52) := [
  .projected 150 44,
  .projected 150 45,
  .projected 150 46,
  .projected 150 47,
  .projected 150 48,
  .projected 150 49,
  .projected 150 50,
  .projected 150 51,
  .projected 150 52,
  .projected 150 53,
  .projected 150 54,
  .projected 150 55,
  .projected 150 56,
  .projected 150 57,
  .projected 150 58,
  .projected 150 59,
  .projected 150 60,
  .projected 150 61,
  .projected 150 62,
  .projected 150 63,
  .projected 150 64,
  .projected 150 65,
  .projected 150 66,
  .projected 150 67,
  .projected 150 68,
  .projected 150 69,
  .projected 150 70,
  .projected 150 71,
  .projected 150 72,
  .projected 150 73,
  .projected 150 74,
  .projected 150 75,
  .projected 150 76,
  .projected 150 77,
  .projected 150 78,
  .projected 150 79,
  .projected 150 80,
  .projected 150 81,
  .projected 150 82,
  .projected 150 83,
  .projected 150 84,
  .projected 150 85,
  .projected 150 86,
  .projected 150 87,
  .projected 150 88,
  .projected 150 89,
  .projected 150 90,
  .projected 150 91,
  .projected 150 92,
  .projected 150 93,
  .projected 150 94,
  .projected 150 95,
  .projected 150 96,
  .projected 150 97,
  .projected 150 98,
  .projected 150 99,
  .projected 150 100,
  .projected 150 101,
  .projected 150 102,
  .projected 150 103,
  .projected 150 104,
  .projected 150 105,
  .projected 150 106,
  .projected 150 107,
  .projected 150 108,
  .projected 150 109,
  .projected 150 110,
  .projected 150 111,
  .projected 150 112,
  .projected 150 113,
  .projected 150 114,
  .projected 150 115,
  .projected 150 116,
  .projected 150 117,
  .projected 150 118,
  .projected 150 119,
  .projected 150 120,
  .projected 150 121,
  .projected 150 122,
  .projected 150 123,
  .projected 150 124,
  .projected 150 125,
  .projected 150 126,
  .projected 150 127]

def eightModel_19244_19328 : Sat.Fmla := eightRefs_19244_19328.map eightInterpret

theorem eightMap_19244_19328 : eightRefs_19244_19328.map eightInterpret = eightModel_19244_19328 := rfl

theorem eightEq_19244_19328 : eightModel_19244_19328 = ThirteenPhaseSAT.eight_refutation.node_19244_19328 := by
  rfl

def eightRefs_19160_19328 : List (ClauseReference 52) := eightRefs_19160_19244 ++ eightRefs_19244_19328

def eightModel_19160_19328 : Sat.Fmla := eightModel_19160_19244 ++ eightModel_19244_19328

theorem eightMap_19160_19328 : eightRefs_19160_19328.map eightInterpret = eightModel_19160_19328 := by
  change (eightRefs_19160_19244 ++ eightRefs_19244_19328).map eightInterpret = eightModel_19160_19244 ++ eightModel_19244_19328
  rw [List.map_append, eightMap_19160_19244, eightMap_19244_19328]

theorem eightEq_19160_19328 : eightModel_19160_19328 = ThirteenPhaseSAT.eight_refutation.node_19160_19328 := by
  change eightModel_19160_19244 ++ eightModel_19244_19328 =
    ThirteenPhaseSAT.eight_refutation.node_19160_19244 ++
      ThirteenPhaseSAT.eight_refutation.node_19244_19328
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_19160_19244 eightEq_19244_19328

def eightRefs_19328_19412 : List (ClauseReference 52) := [
  .projected 151 0,
  .projected 151 1,
  .projected 151 2,
  .projected 151 3,
  .projected 151 4,
  .projected 151 5,
  .projected 151 6,
  .projected 151 7,
  .projected 151 8,
  .projected 151 9,
  .projected 151 10,
  .projected 151 11,
  .projected 151 12,
  .projected 151 13,
  .projected 151 14,
  .projected 151 15,
  .projected 151 16,
  .projected 151 17,
  .projected 151 18,
  .projected 151 19,
  .projected 151 20,
  .projected 151 21,
  .projected 151 22,
  .projected 151 23,
  .projected 151 24,
  .projected 151 25,
  .projected 151 26,
  .projected 151 27,
  .projected 151 28,
  .projected 151 29,
  .projected 151 30,
  .projected 151 31,
  .projected 151 32,
  .projected 151 33,
  .projected 151 34,
  .projected 151 35,
  .projected 151 36,
  .projected 151 37,
  .projected 151 38,
  .projected 151 39,
  .projected 151 40,
  .projected 151 41,
  .projected 151 42,
  .projected 151 43,
  .projected 151 44,
  .projected 151 45,
  .projected 151 46,
  .projected 151 47,
  .projected 151 48,
  .projected 151 49,
  .projected 151 50,
  .projected 151 51,
  .projected 151 52,
  .projected 151 53,
  .projected 151 54,
  .projected 151 55,
  .projected 151 56,
  .projected 151 57,
  .projected 151 58,
  .projected 151 59,
  .projected 151 60,
  .projected 151 61,
  .projected 151 62,
  .projected 151 63,
  .projected 151 64,
  .projected 151 65,
  .projected 151 66,
  .projected 151 67,
  .projected 151 68,
  .projected 151 69,
  .projected 151 70,
  .projected 151 71,
  .projected 151 72,
  .projected 151 73,
  .projected 151 74,
  .projected 151 75,
  .projected 151 76,
  .projected 151 77,
  .projected 151 78,
  .projected 151 79,
  .projected 151 80,
  .projected 151 81,
  .projected 151 82,
  .projected 151 83]

def eightModel_19328_19412 : Sat.Fmla := eightRefs_19328_19412.map eightInterpret

theorem eightMap_19328_19412 : eightRefs_19328_19412.map eightInterpret = eightModel_19328_19412 := rfl

theorem eightEq_19328_19412 : eightModel_19328_19412 = ThirteenPhaseSAT.eight_refutation.node_19328_19412 := by
  rfl

def eightRefs_19412_19496 : List (ClauseReference 52) := [
  .projected 151 84,
  .projected 151 85,
  .projected 151 86,
  .projected 151 87,
  .projected 151 88,
  .projected 151 89,
  .projected 151 90,
  .projected 151 91,
  .projected 151 92,
  .projected 151 93,
  .projected 151 94,
  .projected 151 95,
  .projected 151 96,
  .projected 151 97,
  .projected 151 98,
  .projected 151 99,
  .projected 151 100,
  .projected 151 101,
  .projected 151 102,
  .projected 151 103,
  .projected 151 104,
  .projected 151 105,
  .projected 151 106,
  .projected 151 107,
  .projected 151 108,
  .projected 151 109,
  .projected 151 110,
  .projected 151 111,
  .projected 151 112,
  .projected 151 113,
  .projected 151 114,
  .projected 151 115,
  .projected 151 116,
  .projected 151 117,
  .projected 151 118,
  .projected 151 119,
  .projected 151 120,
  .projected 151 121,
  .projected 151 122,
  .projected 151 123,
  .projected 151 124,
  .projected 151 125,
  .projected 151 126,
  .projected 151 127,
  .projected 152 0,
  .projected 152 1,
  .projected 152 2,
  .projected 152 3,
  .projected 152 4,
  .projected 152 5,
  .projected 152 6,
  .projected 152 7,
  .projected 152 8,
  .projected 152 9,
  .projected 152 10,
  .projected 152 11,
  .projected 152 12,
  .projected 152 13,
  .projected 152 14,
  .projected 152 15,
  .projected 152 16,
  .projected 152 17,
  .projected 152 18,
  .projected 152 19,
  .projected 152 20,
  .projected 152 21,
  .projected 152 22,
  .projected 152 23,
  .projected 152 24,
  .projected 152 25,
  .projected 152 26,
  .projected 152 27,
  .projected 152 28,
  .projected 152 29,
  .projected 152 30,
  .projected 152 31,
  .projected 152 32,
  .projected 152 33,
  .projected 152 34,
  .projected 152 35,
  .projected 152 36,
  .projected 152 37,
  .projected 152 38,
  .projected 152 39]

def eightModel_19412_19496 : Sat.Fmla := eightRefs_19412_19496.map eightInterpret

theorem eightMap_19412_19496 : eightRefs_19412_19496.map eightInterpret = eightModel_19412_19496 := rfl

theorem eightEq_19412_19496 : eightModel_19412_19496 = ThirteenPhaseSAT.eight_refutation.node_19412_19496 := by
  rfl

def eightRefs_19328_19496 : List (ClauseReference 52) := eightRefs_19328_19412 ++ eightRefs_19412_19496

def eightModel_19328_19496 : Sat.Fmla := eightModel_19328_19412 ++ eightModel_19412_19496

theorem eightMap_19328_19496 : eightRefs_19328_19496.map eightInterpret = eightModel_19328_19496 := by
  change (eightRefs_19328_19412 ++ eightRefs_19412_19496).map eightInterpret = eightModel_19328_19412 ++ eightModel_19412_19496
  rw [List.map_append, eightMap_19328_19412, eightMap_19412_19496]

theorem eightEq_19328_19496 : eightModel_19328_19496 = ThirteenPhaseSAT.eight_refutation.node_19328_19496 := by
  change eightModel_19328_19412 ++ eightModel_19412_19496 =
    ThirteenPhaseSAT.eight_refutation.node_19328_19412 ++
      ThirteenPhaseSAT.eight_refutation.node_19412_19496
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_19328_19412 eightEq_19412_19496

def eightRefs_19160_19496 : List (ClauseReference 52) := eightRefs_19160_19328 ++ eightRefs_19328_19496

def eightModel_19160_19496 : Sat.Fmla := eightModel_19160_19328 ++ eightModel_19328_19496

theorem eightMap_19160_19496 : eightRefs_19160_19496.map eightInterpret = eightModel_19160_19496 := by
  change (eightRefs_19160_19328 ++ eightRefs_19328_19496).map eightInterpret = eightModel_19160_19328 ++ eightModel_19328_19496
  rw [List.map_append, eightMap_19160_19328, eightMap_19328_19496]

theorem eightEq_19160_19496 : eightModel_19160_19496 = ThirteenPhaseSAT.eight_refutation.node_19160_19496 := by
  change eightModel_19160_19328 ++ eightModel_19328_19496 =
    ThirteenPhaseSAT.eight_refutation.node_19160_19328 ++
      ThirteenPhaseSAT.eight_refutation.node_19328_19496
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_19160_19328 eightEq_19328_19496

def eightRefs_18824_19496 : List (ClauseReference 52) := eightRefs_18824_19160 ++ eightRefs_19160_19496

def eightModel_18824_19496 : Sat.Fmla := eightModel_18824_19160 ++ eightModel_19160_19496

theorem eightMap_18824_19496 : eightRefs_18824_19496.map eightInterpret = eightModel_18824_19496 := by
  change (eightRefs_18824_19160 ++ eightRefs_19160_19496).map eightInterpret = eightModel_18824_19160 ++ eightModel_19160_19496
  rw [List.map_append, eightMap_18824_19160, eightMap_19160_19496]

theorem eightEq_18824_19496 : eightModel_18824_19496 = ThirteenPhaseSAT.eight_refutation.node_18824_19496 := by
  change eightModel_18824_19160 ++ eightModel_19160_19496 =
    ThirteenPhaseSAT.eight_refutation.node_18824_19160 ++
      ThirteenPhaseSAT.eight_refutation.node_19160_19496
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18824_19160 eightEq_19160_19496

def eightRefs_19496_19580 : List (ClauseReference 52) := [
  .projected 152 40,
  .projected 152 41,
  .projected 152 42,
  .projected 152 43,
  .projected 152 44,
  .projected 152 45,
  .projected 152 46,
  .projected 152 47,
  .projected 152 48,
  .projected 152 49,
  .projected 152 50,
  .projected 152 51,
  .projected 152 52,
  .projected 152 53,
  .projected 152 54,
  .projected 152 55,
  .projected 152 56,
  .projected 152 57,
  .projected 152 58,
  .projected 152 59,
  .projected 152 60,
  .projected 152 61,
  .projected 152 62,
  .projected 152 63,
  .projected 152 64,
  .projected 152 65,
  .projected 152 66,
  .projected 152 67,
  .projected 152 68,
  .projected 152 69,
  .projected 152 70,
  .projected 152 71,
  .projected 152 72,
  .projected 152 73,
  .projected 152 74,
  .projected 152 75,
  .projected 152 76,
  .projected 152 77,
  .projected 152 78,
  .projected 152 79,
  .projected 152 80,
  .projected 152 81,
  .projected 152 82,
  .projected 152 83,
  .projected 152 84,
  .projected 152 85,
  .projected 152 86,
  .projected 152 87,
  .projected 152 88,
  .projected 152 89,
  .projected 152 90,
  .projected 152 91,
  .projected 152 92,
  .projected 152 93,
  .projected 152 94,
  .projected 152 95,
  .projected 152 96,
  .projected 152 97,
  .projected 152 98,
  .projected 152 99,
  .projected 152 100,
  .projected 152 101,
  .projected 152 102,
  .projected 152 103,
  .projected 152 104,
  .projected 152 105,
  .projected 152 106,
  .projected 152 107,
  .projected 152 108,
  .projected 152 109,
  .projected 152 110,
  .projected 152 111,
  .projected 152 112,
  .projected 152 113,
  .projected 152 114,
  .projected 152 115,
  .projected 152 116,
  .projected 152 117,
  .projected 152 118,
  .projected 152 119,
  .projected 152 120,
  .projected 152 121,
  .projected 152 122,
  .projected 152 123]

def eightModel_19496_19580 : Sat.Fmla := eightRefs_19496_19580.map eightInterpret

theorem eightMap_19496_19580 : eightRefs_19496_19580.map eightInterpret = eightModel_19496_19580 := rfl

theorem eightEq_19496_19580 : eightModel_19496_19580 = ThirteenPhaseSAT.eight_refutation.node_19496_19580 := by
  rfl

def eightRefs_19580_19664 : List (ClauseReference 52) := [
  .projected 152 124,
  .projected 152 125,
  .projected 152 126,
  .projected 152 127,
  .projected 153 0,
  .projected 153 1,
  .projected 153 2,
  .projected 153 3,
  .projected 153 4,
  .projected 153 5,
  .projected 153 6,
  .projected 153 7,
  .projected 153 8,
  .projected 153 9,
  .projected 153 10,
  .projected 153 11,
  .projected 153 12,
  .projected 153 13,
  .projected 153 14,
  .projected 153 15,
  .projected 153 16,
  .projected 153 17,
  .projected 153 18,
  .projected 153 19,
  .projected 153 20,
  .projected 153 21,
  .projected 153 22,
  .projected 153 23,
  .projected 153 24,
  .projected 153 25,
  .projected 153 26,
  .projected 153 27,
  .projected 153 28,
  .projected 153 29,
  .projected 153 30,
  .projected 153 31,
  .projected 153 32,
  .projected 153 33,
  .projected 153 34,
  .projected 153 35,
  .projected 153 36,
  .projected 153 37,
  .projected 153 38,
  .projected 153 39,
  .projected 153 40,
  .projected 153 41,
  .projected 153 42,
  .projected 153 43,
  .projected 153 44,
  .projected 153 45,
  .projected 153 46,
  .projected 153 47,
  .projected 153 48,
  .projected 153 49,
  .projected 153 50,
  .projected 153 51,
  .projected 153 52,
  .projected 153 53,
  .projected 153 54,
  .projected 153 55,
  .projected 153 56,
  .projected 153 57,
  .projected 153 58,
  .projected 153 59,
  .projected 153 60,
  .projected 153 61,
  .projected 153 62,
  .projected 153 63,
  .projected 153 64,
  .projected 153 65,
  .projected 153 66,
  .projected 153 67,
  .projected 153 68,
  .projected 153 69,
  .projected 153 70,
  .projected 153 71,
  .projected 153 72,
  .projected 153 73,
  .projected 153 74,
  .projected 153 75,
  .projected 153 76,
  .projected 153 77,
  .projected 153 78,
  .projected 153 79]

def eightModel_19580_19664 : Sat.Fmla := eightRefs_19580_19664.map eightInterpret

theorem eightMap_19580_19664 : eightRefs_19580_19664.map eightInterpret = eightModel_19580_19664 := rfl

theorem eightEq_19580_19664 : eightModel_19580_19664 = ThirteenPhaseSAT.eight_refutation.node_19580_19664 := by
  rfl

def eightRefs_19496_19664 : List (ClauseReference 52) := eightRefs_19496_19580 ++ eightRefs_19580_19664

def eightModel_19496_19664 : Sat.Fmla := eightModel_19496_19580 ++ eightModel_19580_19664

theorem eightMap_19496_19664 : eightRefs_19496_19664.map eightInterpret = eightModel_19496_19664 := by
  change (eightRefs_19496_19580 ++ eightRefs_19580_19664).map eightInterpret = eightModel_19496_19580 ++ eightModel_19580_19664
  rw [List.map_append, eightMap_19496_19580, eightMap_19580_19664]

theorem eightEq_19496_19664 : eightModel_19496_19664 = ThirteenPhaseSAT.eight_refutation.node_19496_19664 := by
  change eightModel_19496_19580 ++ eightModel_19580_19664 =
    ThirteenPhaseSAT.eight_refutation.node_19496_19580 ++
      ThirteenPhaseSAT.eight_refutation.node_19580_19664
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_19496_19580 eightEq_19580_19664

def eightRefs_19664_19748 : List (ClauseReference 52) := [
  .projected 153 80,
  .projected 153 81,
  .projected 153 82,
  .projected 153 83,
  .projected 153 84,
  .projected 153 85,
  .projected 153 86,
  .projected 153 87,
  .projected 153 88,
  .projected 153 89,
  .projected 153 90,
  .projected 153 91,
  .projected 153 92,
  .projected 153 93,
  .projected 153 94,
  .projected 153 95,
  .projected 153 96,
  .projected 153 97,
  .projected 153 98,
  .projected 153 99,
  .projected 153 100,
  .projected 153 101,
  .projected 153 102,
  .projected 153 103,
  .projected 153 104,
  .projected 153 105,
  .projected 153 106,
  .projected 153 107,
  .projected 153 108,
  .projected 153 109,
  .projected 153 110,
  .projected 153 111,
  .projected 153 112,
  .projected 153 113,
  .projected 153 114,
  .projected 153 115,
  .projected 153 116,
  .projected 153 117,
  .projected 153 118,
  .projected 153 119,
  .projected 153 120,
  .projected 153 121,
  .projected 153 122,
  .projected 153 123,
  .projected 153 124,
  .projected 153 125,
  .projected 153 126,
  .projected 153 127,
  .projected 154 0,
  .projected 154 1,
  .projected 154 2,
  .projected 154 3,
  .projected 154 4,
  .projected 154 5,
  .projected 154 6,
  .projected 154 7,
  .projected 154 8,
  .projected 154 9,
  .projected 154 10,
  .projected 154 11,
  .projected 154 12,
  .projected 154 13,
  .projected 154 14,
  .projected 154 15,
  .projected 154 16,
  .projected 154 17,
  .projected 154 18,
  .projected 154 19,
  .projected 154 20,
  .projected 154 21,
  .projected 154 22,
  .projected 154 23,
  .projected 154 24,
  .projected 154 25,
  .projected 154 26,
  .projected 154 27,
  .projected 154 28,
  .projected 154 29,
  .projected 154 30,
  .projected 154 31,
  .projected 154 32,
  .projected 154 33,
  .projected 154 34,
  .projected 154 35]

def eightModel_19664_19748 : Sat.Fmla := eightRefs_19664_19748.map eightInterpret

theorem eightMap_19664_19748 : eightRefs_19664_19748.map eightInterpret = eightModel_19664_19748 := rfl

theorem eightEq_19664_19748 : eightModel_19664_19748 = ThirteenPhaseSAT.eight_refutation.node_19664_19748 := by
  rfl

def eightRefs_19748_19832 : List (ClauseReference 52) := [
  .projected 154 36,
  .projected 154 37,
  .projected 154 38,
  .projected 154 39,
  .projected 154 40,
  .projected 154 41,
  .projected 154 42,
  .projected 154 43,
  .projected 154 44,
  .projected 154 45,
  .projected 154 46,
  .projected 154 47,
  .projected 154 48,
  .projected 154 49,
  .projected 154 50,
  .projected 154 51,
  .projected 154 52,
  .projected 154 53,
  .projected 154 54,
  .projected 154 55,
  .projected 154 56,
  .projected 154 57,
  .projected 154 58,
  .projected 154 59,
  .projected 154 60,
  .projected 154 61,
  .projected 154 62,
  .projected 154 63,
  .projected 154 64,
  .projected 154 65,
  .projected 154 66,
  .projected 154 67,
  .projected 154 68,
  .projected 154 69,
  .projected 154 70,
  .projected 154 71,
  .projected 154 72,
  .projected 154 73,
  .projected 154 74,
  .projected 154 75,
  .projected 154 76,
  .projected 154 77,
  .projected 154 78,
  .projected 154 79,
  .projected 154 80,
  .projected 154 81,
  .projected 154 82,
  .projected 154 83,
  .projected 154 84,
  .projected 154 85,
  .projected 154 86,
  .projected 154 87,
  .projected 154 88,
  .projected 154 89,
  .projected 154 90,
  .projected 154 91,
  .projected 154 92,
  .projected 154 93,
  .projected 154 94,
  .projected 154 95,
  .projected 154 96,
  .projected 154 97,
  .projected 154 98,
  .projected 154 99,
  .projected 154 100,
  .projected 154 101,
  .projected 154 102,
  .projected 154 103,
  .projected 154 104,
  .projected 154 105,
  .projected 154 106,
  .projected 154 107,
  .projected 154 108,
  .projected 154 109,
  .projected 154 110,
  .projected 154 111,
  .projected 154 112,
  .projected 154 113,
  .projected 154 114,
  .projected 154 115,
  .projected 154 116,
  .projected 154 117,
  .projected 154 118,
  .projected 154 119]

def eightModel_19748_19832 : Sat.Fmla := eightRefs_19748_19832.map eightInterpret

theorem eightMap_19748_19832 : eightRefs_19748_19832.map eightInterpret = eightModel_19748_19832 := rfl

theorem eightEq_19748_19832 : eightModel_19748_19832 = ThirteenPhaseSAT.eight_refutation.node_19748_19832 := by
  rfl

def eightRefs_19664_19832 : List (ClauseReference 52) := eightRefs_19664_19748 ++ eightRefs_19748_19832

def eightModel_19664_19832 : Sat.Fmla := eightModel_19664_19748 ++ eightModel_19748_19832

theorem eightMap_19664_19832 : eightRefs_19664_19832.map eightInterpret = eightModel_19664_19832 := by
  change (eightRefs_19664_19748 ++ eightRefs_19748_19832).map eightInterpret = eightModel_19664_19748 ++ eightModel_19748_19832
  rw [List.map_append, eightMap_19664_19748, eightMap_19748_19832]

theorem eightEq_19664_19832 : eightModel_19664_19832 = ThirteenPhaseSAT.eight_refutation.node_19664_19832 := by
  change eightModel_19664_19748 ++ eightModel_19748_19832 =
    ThirteenPhaseSAT.eight_refutation.node_19664_19748 ++
      ThirteenPhaseSAT.eight_refutation.node_19748_19832
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_19664_19748 eightEq_19748_19832

def eightRefs_19496_19832 : List (ClauseReference 52) := eightRefs_19496_19664 ++ eightRefs_19664_19832

def eightModel_19496_19832 : Sat.Fmla := eightModel_19496_19664 ++ eightModel_19664_19832

theorem eightMap_19496_19832 : eightRefs_19496_19832.map eightInterpret = eightModel_19496_19832 := by
  change (eightRefs_19496_19664 ++ eightRefs_19664_19832).map eightInterpret = eightModel_19496_19664 ++ eightModel_19664_19832
  rw [List.map_append, eightMap_19496_19664, eightMap_19664_19832]

theorem eightEq_19496_19832 : eightModel_19496_19832 = ThirteenPhaseSAT.eight_refutation.node_19496_19832 := by
  change eightModel_19496_19664 ++ eightModel_19664_19832 =
    ThirteenPhaseSAT.eight_refutation.node_19496_19664 ++
      ThirteenPhaseSAT.eight_refutation.node_19664_19832
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_19496_19664 eightEq_19664_19832

def eightRefs_19832_19916 : List (ClauseReference 52) := [
  .projected 154 120,
  .projected 154 121,
  .projected 154 122,
  .projected 154 123,
  .projected 154 124,
  .projected 154 125,
  .projected 154 126,
  .projected 154 127,
  .projected 155 0,
  .projected 155 1,
  .projected 155 2,
  .projected 155 3,
  .projected 155 4,
  .projected 155 5,
  .projected 155 6,
  .projected 155 7,
  .projected 155 8,
  .projected 155 9,
  .projected 155 10,
  .projected 155 11,
  .projected 155 12,
  .projected 155 13,
  .projected 155 14,
  .projected 155 15,
  .projected 155 16,
  .projected 155 17,
  .projected 155 18,
  .projected 155 19,
  .projected 155 20,
  .projected 155 21,
  .projected 155 22,
  .projected 155 23,
  .projected 155 24,
  .projected 155 25,
  .projected 155 26,
  .projected 155 27,
  .projected 155 28,
  .projected 155 29,
  .projected 155 30,
  .projected 155 31,
  .projected 155 32,
  .projected 155 33,
  .projected 155 34,
  .projected 155 35,
  .projected 155 36,
  .projected 155 37,
  .projected 155 38,
  .projected 155 39,
  .projected 155 40,
  .projected 155 41,
  .projected 155 42,
  .projected 155 43,
  .projected 155 44,
  .projected 155 45,
  .projected 155 46,
  .projected 155 47,
  .projected 155 48,
  .projected 155 49,
  .projected 155 50,
  .projected 155 51,
  .projected 155 52,
  .projected 155 53,
  .projected 155 54,
  .projected 155 55,
  .projected 155 56,
  .projected 155 57,
  .projected 155 58,
  .projected 155 59,
  .projected 155 60,
  .projected 155 61,
  .projected 155 62,
  .projected 155 63,
  .projected 155 64,
  .projected 155 65,
  .projected 155 66,
  .projected 155 67,
  .projected 155 68,
  .projected 155 69,
  .projected 155 70,
  .projected 155 71,
  .projected 155 72,
  .projected 155 73,
  .projected 155 74,
  .projected 155 75]

def eightModel_19832_19916 : Sat.Fmla := eightRefs_19832_19916.map eightInterpret

theorem eightMap_19832_19916 : eightRefs_19832_19916.map eightInterpret = eightModel_19832_19916 := rfl

theorem eightEq_19832_19916 : eightModel_19832_19916 = ThirteenPhaseSAT.eight_refutation.node_19832_19916 := by
  rfl

def eightRefs_19916_20000 : List (ClauseReference 52) := [
  .projected 155 76,
  .projected 155 77,
  .projected 155 78,
  .projected 155 79,
  .projected 155 80,
  .projected 155 81,
  .projected 155 82,
  .projected 155 83,
  .projected 155 84,
  .projected 155 85,
  .projected 155 86,
  .projected 155 87,
  .projected 155 88,
  .projected 155 89,
  .projected 155 90,
  .projected 155 91,
  .projected 155 92,
  .projected 155 93,
  .projected 155 94,
  .projected 155 95,
  .projected 155 96,
  .projected 155 97,
  .projected 155 98,
  .projected 155 99,
  .projected 155 100,
  .projected 155 101,
  .projected 155 102,
  .projected 155 103,
  .projected 155 104,
  .projected 155 105,
  .projected 155 106,
  .projected 155 107,
  .projected 155 108,
  .projected 155 109,
  .projected 155 110,
  .projected 155 111,
  .projected 155 112,
  .projected 155 113,
  .projected 155 114,
  .projected 155 115,
  .projected 155 116,
  .projected 155 117,
  .projected 155 118,
  .projected 155 119,
  .projected 155 120,
  .projected 155 121,
  .projected 155 122,
  .projected 155 123,
  .projected 155 124,
  .projected 155 125,
  .projected 155 126,
  .projected 155 127,
  .projected 156 0,
  .projected 156 1,
  .projected 156 2,
  .projected 156 3,
  .projected 156 4,
  .projected 156 5,
  .projected 156 6,
  .projected 156 7,
  .projected 156 8,
  .projected 156 9,
  .projected 156 10,
  .projected 156 11,
  .projected 156 12,
  .projected 156 13,
  .projected 156 14,
  .projected 156 15,
  .projected 156 16,
  .projected 156 17,
  .projected 156 18,
  .projected 156 19,
  .projected 156 20,
  .projected 156 21,
  .projected 156 22,
  .projected 156 23,
  .projected 156 24,
  .projected 156 25,
  .projected 156 26,
  .projected 156 27,
  .projected 156 28,
  .projected 156 29,
  .projected 156 30,
  .projected 156 31]

def eightModel_19916_20000 : Sat.Fmla := eightRefs_19916_20000.map eightInterpret

theorem eightMap_19916_20000 : eightRefs_19916_20000.map eightInterpret = eightModel_19916_20000 := rfl

theorem eightEq_19916_20000 : eightModel_19916_20000 = ThirteenPhaseSAT.eight_refutation.node_19916_20000 := by
  rfl

def eightRefs_19832_20000 : List (ClauseReference 52) := eightRefs_19832_19916 ++ eightRefs_19916_20000

def eightModel_19832_20000 : Sat.Fmla := eightModel_19832_19916 ++ eightModel_19916_20000

theorem eightMap_19832_20000 : eightRefs_19832_20000.map eightInterpret = eightModel_19832_20000 := by
  change (eightRefs_19832_19916 ++ eightRefs_19916_20000).map eightInterpret = eightModel_19832_19916 ++ eightModel_19916_20000
  rw [List.map_append, eightMap_19832_19916, eightMap_19916_20000]

theorem eightEq_19832_20000 : eightModel_19832_20000 = ThirteenPhaseSAT.eight_refutation.node_19832_20000 := by
  change eightModel_19832_19916 ++ eightModel_19916_20000 =
    ThirteenPhaseSAT.eight_refutation.node_19832_19916 ++
      ThirteenPhaseSAT.eight_refutation.node_19916_20000
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_19832_19916 eightEq_19916_20000

def eightRefs_20000_20084 : List (ClauseReference 52) := [
  .projected 156 32,
  .projected 156 33,
  .projected 156 34,
  .projected 156 35,
  .projected 156 36,
  .projected 156 37,
  .projected 156 38,
  .projected 156 39,
  .projected 156 40,
  .projected 156 41,
  .projected 156 42,
  .projected 156 43,
  .projected 156 44,
  .projected 156 45,
  .projected 156 46,
  .projected 156 47,
  .projected 156 48,
  .projected 156 49,
  .projected 156 50,
  .projected 156 51,
  .projected 156 52,
  .projected 156 53,
  .projected 156 54,
  .projected 156 55,
  .projected 156 56,
  .projected 156 57,
  .projected 156 58,
  .projected 156 59,
  .projected 156 60,
  .projected 156 61,
  .projected 156 62,
  .projected 156 63,
  .projected 156 64,
  .projected 156 65,
  .projected 156 66,
  .projected 156 67,
  .projected 156 68,
  .projected 156 69,
  .projected 156 70,
  .projected 156 71,
  .projected 156 72,
  .projected 156 73,
  .projected 156 74,
  .projected 156 75,
  .projected 156 76,
  .projected 156 77,
  .projected 156 78,
  .projected 156 79,
  .projected 156 80,
  .projected 156 81,
  .projected 156 82,
  .projected 156 83,
  .projected 156 84,
  .projected 156 85,
  .projected 156 86,
  .projected 156 87,
  .projected 156 88,
  .projected 156 89,
  .projected 156 90,
  .projected 156 91,
  .projected 156 92,
  .projected 156 93,
  .projected 156 94,
  .projected 156 95,
  .projected 156 96,
  .projected 156 97,
  .projected 156 98,
  .projected 156 99,
  .projected 156 100,
  .projected 156 101,
  .projected 156 102,
  .projected 156 103,
  .projected 156 104,
  .projected 156 105,
  .projected 156 106,
  .projected 156 107,
  .projected 156 108,
  .projected 156 109,
  .projected 156 110,
  .projected 156 111,
  .projected 156 112,
  .projected 156 113,
  .projected 156 114,
  .projected 156 115]

def eightModel_20000_20084 : Sat.Fmla := eightRefs_20000_20084.map eightInterpret

theorem eightMap_20000_20084 : eightRefs_20000_20084.map eightInterpret = eightModel_20000_20084 := rfl

theorem eightEq_20000_20084 : eightModel_20000_20084 = ThirteenPhaseSAT.eight_refutation.node_20000_20084 := by
  rfl

def eightRefs_20084_20169 : List (ClauseReference 52) := [
  .projected 156 116,
  .projected 156 117,
  .projected 156 118,
  .projected 156 119,
  .projected 156 120,
  .projected 156 121,
  .projected 156 122,
  .projected 156 123,
  .projected 156 124,
  .projected 156 125,
  .projected 156 126,
  .projected 156 127,
  .projected 157 0,
  .projected 157 1,
  .projected 157 2,
  .projected 157 3,
  .projected 157 4,
  .projected 157 5,
  .projected 157 6,
  .projected 157 7,
  .projected 157 8,
  .projected 157 9,
  .projected 157 10,
  .projected 157 11,
  .projected 157 12,
  .projected 157 13,
  .projected 157 14,
  .projected 157 15,
  .projected 157 16,
  .projected 157 17,
  .projected 157 18,
  .projected 157 19,
  .projected 157 20,
  .projected 157 21,
  .projected 157 22,
  .projected 157 23,
  .projected 157 24,
  .projected 157 25,
  .projected 157 26,
  .projected 157 27,
  .projected 157 28,
  .projected 157 29,
  .projected 157 30,
  .projected 157 31,
  .projected 157 32,
  .projected 157 33,
  .projected 157 34,
  .projected 157 35,
  .projected 157 36,
  .projected 157 37,
  .projected 157 38,
  .projected 157 39,
  .projected 157 40,
  .projected 157 41,
  .projected 157 42,
  .projected 157 43,
  .projected 157 44,
  .projected 157 45,
  .projected 157 46,
  .projected 157 47,
  .projected 157 48,
  .projected 157 49,
  .projected 157 50,
  .projected 157 51,
  .projected 157 52,
  .projected 157 53,
  .projected 157 54,
  .projected 157 55,
  .projected 157 56,
  .projected 157 57,
  .projected 157 58,
  .projected 157 59,
  .projected 157 60,
  .projected 157 61,
  .projected 157 62,
  .projected 157 63,
  .projected 157 64,
  .projected 157 65,
  .projected 157 66,
  .projected 157 67,
  .projected 157 68,
  .projected 157 69,
  .projected 157 70,
  .projected 157 71,
  .projected 157 72]

def eightModel_20084_20169 : Sat.Fmla := eightRefs_20084_20169.map eightInterpret

theorem eightMap_20084_20169 : eightRefs_20084_20169.map eightInterpret = eightModel_20084_20169 := rfl

theorem eightEq_20084_20169 : eightModel_20084_20169 = ThirteenPhaseSAT.eight_refutation.node_20084_20169 := by
  rfl

def eightRefs_20000_20169 : List (ClauseReference 52) := eightRefs_20000_20084 ++ eightRefs_20084_20169

def eightModel_20000_20169 : Sat.Fmla := eightModel_20000_20084 ++ eightModel_20084_20169

theorem eightMap_20000_20169 : eightRefs_20000_20169.map eightInterpret = eightModel_20000_20169 := by
  change (eightRefs_20000_20084 ++ eightRefs_20084_20169).map eightInterpret = eightModel_20000_20084 ++ eightModel_20084_20169
  rw [List.map_append, eightMap_20000_20084, eightMap_20084_20169]

theorem eightEq_20000_20169 : eightModel_20000_20169 = ThirteenPhaseSAT.eight_refutation.node_20000_20169 := by
  change eightModel_20000_20084 ++ eightModel_20084_20169 =
    ThirteenPhaseSAT.eight_refutation.node_20000_20084 ++
      ThirteenPhaseSAT.eight_refutation.node_20084_20169
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20000_20084 eightEq_20084_20169

def eightRefs_19832_20169 : List (ClauseReference 52) := eightRefs_19832_20000 ++ eightRefs_20000_20169

def eightModel_19832_20169 : Sat.Fmla := eightModel_19832_20000 ++ eightModel_20000_20169

theorem eightMap_19832_20169 : eightRefs_19832_20169.map eightInterpret = eightModel_19832_20169 := by
  change (eightRefs_19832_20000 ++ eightRefs_20000_20169).map eightInterpret = eightModel_19832_20000 ++ eightModel_20000_20169
  rw [List.map_append, eightMap_19832_20000, eightMap_20000_20169]

theorem eightEq_19832_20169 : eightModel_19832_20169 = ThirteenPhaseSAT.eight_refutation.node_19832_20169 := by
  change eightModel_19832_20000 ++ eightModel_20000_20169 =
    ThirteenPhaseSAT.eight_refutation.node_19832_20000 ++
      ThirteenPhaseSAT.eight_refutation.node_20000_20169
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_19832_20000 eightEq_20000_20169

def eightRefs_19496_20169 : List (ClauseReference 52) := eightRefs_19496_19832 ++ eightRefs_19832_20169

def eightModel_19496_20169 : Sat.Fmla := eightModel_19496_19832 ++ eightModel_19832_20169

theorem eightMap_19496_20169 : eightRefs_19496_20169.map eightInterpret = eightModel_19496_20169 := by
  change (eightRefs_19496_19832 ++ eightRefs_19832_20169).map eightInterpret = eightModel_19496_19832 ++ eightModel_19832_20169
  rw [List.map_append, eightMap_19496_19832, eightMap_19832_20169]

theorem eightEq_19496_20169 : eightModel_19496_20169 = ThirteenPhaseSAT.eight_refutation.node_19496_20169 := by
  change eightModel_19496_19832 ++ eightModel_19832_20169 =
    ThirteenPhaseSAT.eight_refutation.node_19496_19832 ++
      ThirteenPhaseSAT.eight_refutation.node_19832_20169
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_19496_19832 eightEq_19832_20169

def eightRefs_18824_20169 : List (ClauseReference 52) := eightRefs_18824_19496 ++ eightRefs_19496_20169

def eightModel_18824_20169 : Sat.Fmla := eightModel_18824_19496 ++ eightModel_19496_20169

theorem eightMap_18824_20169 : eightRefs_18824_20169.map eightInterpret = eightModel_18824_20169 := by
  change (eightRefs_18824_19496 ++ eightRefs_19496_20169).map eightInterpret = eightModel_18824_19496 ++ eightModel_19496_20169
  rw [List.map_append, eightMap_18824_19496, eightMap_19496_20169]

theorem eightEq_18824_20169 : eightModel_18824_20169 = ThirteenPhaseSAT.eight_refutation.node_18824_20169 := by
  change eightModel_18824_19496 ++ eightModel_19496_20169 =
    ThirteenPhaseSAT.eight_refutation.node_18824_19496 ++
      ThirteenPhaseSAT.eight_refutation.node_19496_20169
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18824_19496 eightEq_19496_20169

def eightRefs_20169_20253 : List (ClauseReference 52) := [
  .projected 157 73,
  .projected 157 74,
  .projected 157 75,
  .projected 157 76,
  .projected 157 77,
  .projected 157 78,
  .projected 157 79,
  .projected 157 80,
  .projected 157 81,
  .projected 157 82,
  .projected 157 83,
  .projected 157 84,
  .projected 157 85,
  .projected 157 86,
  .projected 157 87,
  .projected 157 88,
  .projected 157 89,
  .projected 157 90,
  .projected 157 91,
  .projected 157 92,
  .projected 157 93,
  .projected 157 94,
  .projected 157 95,
  .projected 157 96,
  .projected 157 97,
  .projected 157 98,
  .projected 157 99,
  .projected 157 100,
  .projected 157 101,
  .projected 157 102,
  .projected 157 103,
  .projected 157 104,
  .projected 157 105,
  .projected 157 106,
  .projected 157 107,
  .projected 157 108,
  .projected 157 109,
  .projected 157 110,
  .projected 157 111,
  .projected 157 112,
  .projected 157 113,
  .projected 157 114,
  .projected 157 115,
  .projected 157 116,
  .projected 157 117,
  .projected 157 118,
  .projected 157 119,
  .projected 157 120,
  .projected 157 121,
  .projected 157 122,
  .projected 157 123,
  .projected 157 124,
  .projected 157 125,
  .projected 157 126,
  .projected 157 127,
  .projected 158 0,
  .projected 158 1,
  .projected 158 2,
  .projected 158 3,
  .projected 158 4,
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
  .cover 23]

def eightModel_20169_20253 : Sat.Fmla := eightRefs_20169_20253.map eightInterpret

theorem eightMap_20169_20253 : eightRefs_20169_20253.map eightInterpret = eightModel_20169_20253 := rfl

theorem eightEq_20169_20253 : eightModel_20169_20253 = ThirteenPhaseSAT.eight_refutation.node_20169_20253 := by
  rfl

def eightRefs_20253_20337 : List (ClauseReference 52) := [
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
  .cover 37,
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
  .counter 0,
  .counter 1,
  .counter 2,
  .counter 4,
  .counter 15,
  .counter 16,
  .counter 17,
  .counter 18,
  .counter 20,
  .counter 29,
  .counter 30,
  .counter 31,
  .counter 32,
  .counter 33,
  .counter 34,
  .counter 36,
  .counter 43,
  .counter 44,
  .counter 45,
  .counter 46,
  .counter 47,
  .counter 48,
  .counter 49,
  .counter 50,
  .counter 52,
  .counter 57,
  .counter 58,
  .counter 59,
  .counter 60,
  .counter 61,
  .counter 62,
  .counter 63,
  .counter 64,
  .counter 65,
  .counter 66,
  .counter 68,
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
  .counter 85,
  .counter 86,
  .counter 87,
  .counter 88,
  .counter 89,
  .counter 90,
  .counter 91,
  .counter 92]

def eightModel_20253_20337 : Sat.Fmla := eightRefs_20253_20337.map eightInterpret

theorem eightMap_20253_20337 : eightRefs_20253_20337.map eightInterpret = eightModel_20253_20337 := rfl

theorem eightEq_20253_20337 : eightModel_20253_20337 = ThirteenPhaseSAT.eight_refutation.node_20253_20337 := by
  rfl

def eightRefs_20169_20337 : List (ClauseReference 52) := eightRefs_20169_20253 ++ eightRefs_20253_20337

def eightModel_20169_20337 : Sat.Fmla := eightModel_20169_20253 ++ eightModel_20253_20337

theorem eightMap_20169_20337 : eightRefs_20169_20337.map eightInterpret = eightModel_20169_20337 := by
  change (eightRefs_20169_20253 ++ eightRefs_20253_20337).map eightInterpret = eightModel_20169_20253 ++ eightModel_20253_20337
  rw [List.map_append, eightMap_20169_20253, eightMap_20253_20337]

theorem eightEq_20169_20337 : eightModel_20169_20337 = ThirteenPhaseSAT.eight_refutation.node_20169_20337 := by
  change eightModel_20169_20253 ++ eightModel_20253_20337 =
    ThirteenPhaseSAT.eight_refutation.node_20169_20253 ++
      ThirteenPhaseSAT.eight_refutation.node_20253_20337
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20169_20253 eightEq_20253_20337

def eightRefs_20337_20421 : List (ClauseReference 52) := [
  .counter 93,
  .counter 94,
  .counter 95,
  .counter 96,
  .counter 98,
  .counter 99,
  .counter 100,
  .counter 101,
  .counter 102,
  .counter 103,
  .counter 104,
  .counter 105,
  .counter 106,
  .counter 107,
  .counter 108,
  .counter 109,
  .counter 110,
  .counter 111,
  .counter 113,
  .counter 114,
  .counter 115,
  .counter 116,
  .counter 117,
  .counter 118,
  .counter 119,
  .counter 120,
  .counter 121,
  .counter 122,
  .counter 123,
  .counter 124,
  .counter 125,
  .counter 126,
  .counter 127,
  .counter 128,
  .counter 129,
  .counter 130,
  .counter 131,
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
  .counter 180]

def eightModel_20337_20421 : Sat.Fmla := eightRefs_20337_20421.map eightInterpret

theorem eightMap_20337_20421 : eightRefs_20337_20421.map eightInterpret = eightModel_20337_20421 := rfl

theorem eightEq_20337_20421 : eightModel_20337_20421 = ThirteenPhaseSAT.eight_refutation.node_20337_20421 := by
  rfl

def eightRefs_20421_20505 : List (ClauseReference 52) := [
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
  .counter 198,
  .counter 199,
  .counter 200,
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
  .counter 240,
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
  .counter 260,
  .counter 261,
  .counter 262,
  .counter 263,
  .counter 264]

def eightModel_20421_20505 : Sat.Fmla := eightRefs_20421_20505.map eightInterpret

theorem eightMap_20421_20505 : eightRefs_20421_20505.map eightInterpret = eightModel_20421_20505 := rfl

theorem eightEq_20421_20505 : eightModel_20421_20505 = ThirteenPhaseSAT.eight_refutation.node_20421_20505 := by
  rfl

def eightRefs_20337_20505 : List (ClauseReference 52) := eightRefs_20337_20421 ++ eightRefs_20421_20505

def eightModel_20337_20505 : Sat.Fmla := eightModel_20337_20421 ++ eightModel_20421_20505

theorem eightMap_20337_20505 : eightRefs_20337_20505.map eightInterpret = eightModel_20337_20505 := by
  change (eightRefs_20337_20421 ++ eightRefs_20421_20505).map eightInterpret = eightModel_20337_20421 ++ eightModel_20421_20505
  rw [List.map_append, eightMap_20337_20421, eightMap_20421_20505]

theorem eightEq_20337_20505 : eightModel_20337_20505 = ThirteenPhaseSAT.eight_refutation.node_20337_20505 := by
  change eightModel_20337_20421 ++ eightModel_20421_20505 =
    ThirteenPhaseSAT.eight_refutation.node_20337_20421 ++
      ThirteenPhaseSAT.eight_refutation.node_20421_20505
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20337_20421 eightEq_20421_20505

def eightRefs_20169_20505 : List (ClauseReference 52) := eightRefs_20169_20337 ++ eightRefs_20337_20505

def eightModel_20169_20505 : Sat.Fmla := eightModel_20169_20337 ++ eightModel_20337_20505

theorem eightMap_20169_20505 : eightRefs_20169_20505.map eightInterpret = eightModel_20169_20505 := by
  change (eightRefs_20169_20337 ++ eightRefs_20337_20505).map eightInterpret = eightModel_20169_20337 ++ eightModel_20337_20505
  rw [List.map_append, eightMap_20169_20337, eightMap_20337_20505]

theorem eightEq_20169_20505 : eightModel_20169_20505 = ThirteenPhaseSAT.eight_refutation.node_20169_20505 := by
  change eightModel_20169_20337 ++ eightModel_20337_20505 =
    ThirteenPhaseSAT.eight_refutation.node_20169_20337 ++
      ThirteenPhaseSAT.eight_refutation.node_20337_20505
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20169_20337 eightEq_20337_20505

def eightRefs_20505_20589 : List (ClauseReference 52) := [
  .counter 265,
  .counter 266,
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
  .counter 320,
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
  .counter 332,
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
  .counter 348]

def eightModel_20505_20589 : Sat.Fmla := eightRefs_20505_20589.map eightInterpret

theorem eightMap_20505_20589 : eightRefs_20505_20589.map eightInterpret = eightModel_20505_20589 := rfl

theorem eightEq_20505_20589 : eightModel_20505_20589 = ThirteenPhaseSAT.eight_refutation.node_20505_20589 := by
  rfl

def eightRefs_20589_20673 : List (ClauseReference 52) := [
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
  .counter 397,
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
  .counter 432]

def eightModel_20589_20673 : Sat.Fmla := eightRefs_20589_20673.map eightInterpret

theorem eightMap_20589_20673 : eightRefs_20589_20673.map eightInterpret = eightModel_20589_20673 := rfl

theorem eightEq_20589_20673 : eightModel_20589_20673 = ThirteenPhaseSAT.eight_refutation.node_20589_20673 := by
  rfl

def eightRefs_20505_20673 : List (ClauseReference 52) := eightRefs_20505_20589 ++ eightRefs_20589_20673

def eightModel_20505_20673 : Sat.Fmla := eightModel_20505_20589 ++ eightModel_20589_20673

theorem eightMap_20505_20673 : eightRefs_20505_20673.map eightInterpret = eightModel_20505_20673 := by
  change (eightRefs_20505_20589 ++ eightRefs_20589_20673).map eightInterpret = eightModel_20505_20589 ++ eightModel_20589_20673
  rw [List.map_append, eightMap_20505_20589, eightMap_20589_20673]

theorem eightEq_20505_20673 : eightModel_20505_20673 = ThirteenPhaseSAT.eight_refutation.node_20505_20673 := by
  change eightModel_20505_20589 ++ eightModel_20589_20673 =
    ThirteenPhaseSAT.eight_refutation.node_20505_20589 ++
      ThirteenPhaseSAT.eight_refutation.node_20589_20673
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20505_20589 eightEq_20589_20673

def eightRefs_20673_20757 : List (ClauseReference 52) := [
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
  .counter 460,
  .counter 461,
  .counter 462,
  .counter 463,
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
  .counter 500,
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
  .counter 516]

def eightModel_20673_20757 : Sat.Fmla := eightRefs_20673_20757.map eightInterpret

theorem eightMap_20673_20757 : eightRefs_20673_20757.map eightInterpret = eightModel_20673_20757 := rfl

theorem eightEq_20673_20757 : eightModel_20673_20757 = ThirteenPhaseSAT.eight_refutation.node_20673_20757 := by
  rfl

def eightRefs_20757_20841 : List (ClauseReference 52) := [
  .counter 517,
  .counter 518,
  .counter 519,
  .counter 520,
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
  .counter 531,
  .counter 532,
  .counter 533,
  .counter 534,
  .counter 535,
  .counter 536,
  .counter 537,
  .counter 538,
  .counter 539,
  .counter 540,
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
  .counter 597,
  .counter 598,
  .counter 599,
  .counter 600]

def eightModel_20757_20841 : Sat.Fmla := eightRefs_20757_20841.map eightInterpret

theorem eightMap_20757_20841 : eightRefs_20757_20841.map eightInterpret = eightModel_20757_20841 := rfl

theorem eightEq_20757_20841 : eightModel_20757_20841 = ThirteenPhaseSAT.eight_refutation.node_20757_20841 := by
  rfl

def eightRefs_20673_20841 : List (ClauseReference 52) := eightRefs_20673_20757 ++ eightRefs_20757_20841

def eightModel_20673_20841 : Sat.Fmla := eightModel_20673_20757 ++ eightModel_20757_20841

theorem eightMap_20673_20841 : eightRefs_20673_20841.map eightInterpret = eightModel_20673_20841 := by
  change (eightRefs_20673_20757 ++ eightRefs_20757_20841).map eightInterpret = eightModel_20673_20757 ++ eightModel_20757_20841
  rw [List.map_append, eightMap_20673_20757, eightMap_20757_20841]

theorem eightEq_20673_20841 : eightModel_20673_20841 = ThirteenPhaseSAT.eight_refutation.node_20673_20841 := by
  change eightModel_20673_20757 ++ eightModel_20757_20841 =
    ThirteenPhaseSAT.eight_refutation.node_20673_20757 ++
      ThirteenPhaseSAT.eight_refutation.node_20757_20841
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20673_20757 eightEq_20757_20841

def eightRefs_20505_20841 : List (ClauseReference 52) := eightRefs_20505_20673 ++ eightRefs_20673_20841

def eightModel_20505_20841 : Sat.Fmla := eightModel_20505_20673 ++ eightModel_20673_20841

theorem eightMap_20505_20841 : eightRefs_20505_20841.map eightInterpret = eightModel_20505_20841 := by
  change (eightRefs_20505_20673 ++ eightRefs_20673_20841).map eightInterpret = eightModel_20505_20673 ++ eightModel_20673_20841
  rw [List.map_append, eightMap_20505_20673, eightMap_20673_20841]

theorem eightEq_20505_20841 : eightModel_20505_20841 = ThirteenPhaseSAT.eight_refutation.node_20505_20841 := by
  change eightModel_20505_20673 ++ eightModel_20673_20841 =
    ThirteenPhaseSAT.eight_refutation.node_20505_20673 ++
      ThirteenPhaseSAT.eight_refutation.node_20673_20841
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20505_20673 eightEq_20673_20841

def eightRefs_20169_20841 : List (ClauseReference 52) := eightRefs_20169_20505 ++ eightRefs_20505_20841

def eightModel_20169_20841 : Sat.Fmla := eightModel_20169_20505 ++ eightModel_20505_20841

theorem eightMap_20169_20841 : eightRefs_20169_20841.map eightInterpret = eightModel_20169_20841 := by
  change (eightRefs_20169_20505 ++ eightRefs_20505_20841).map eightInterpret = eightModel_20169_20505 ++ eightModel_20505_20841
  rw [List.map_append, eightMap_20169_20505, eightMap_20505_20841]

theorem eightEq_20169_20841 : eightModel_20169_20841 = ThirteenPhaseSAT.eight_refutation.node_20169_20841 := by
  change eightModel_20169_20505 ++ eightModel_20505_20841 =
    ThirteenPhaseSAT.eight_refutation.node_20169_20505 ++
      ThirteenPhaseSAT.eight_refutation.node_20505_20841
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20169_20505 eightEq_20505_20841

def eightRefs_20841_20925 : List (ClauseReference 52) := [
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
  .counter 620,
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
  .counter 663,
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
  .counter 684]

def eightModel_20841_20925 : Sat.Fmla := eightRefs_20841_20925.map eightInterpret

theorem eightMap_20841_20925 : eightRefs_20841_20925.map eightInterpret = eightModel_20841_20925 := rfl

theorem eightEq_20841_20925 : eightModel_20841_20925 = ThirteenPhaseSAT.eight_refutation.node_20841_20925 := by
  rfl

def eightRefs_20925_21009 : List (ClauseReference 52) := [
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
  .counter 700,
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
  .counter 729,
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
  .counter 768]

def eightModel_20925_21009 : Sat.Fmla := eightRefs_20925_21009.map eightInterpret

theorem eightMap_20925_21009 : eightRefs_20925_21009.map eightInterpret = eightModel_20925_21009 := rfl

theorem eightEq_20925_21009 : eightModel_20925_21009 = ThirteenPhaseSAT.eight_refutation.node_20925_21009 := by
  rfl

def eightRefs_20841_21009 : List (ClauseReference 52) := eightRefs_20841_20925 ++ eightRefs_20925_21009

def eightModel_20841_21009 : Sat.Fmla := eightModel_20841_20925 ++ eightModel_20925_21009

theorem eightMap_20841_21009 : eightRefs_20841_21009.map eightInterpret = eightModel_20841_21009 := by
  change (eightRefs_20841_20925 ++ eightRefs_20925_21009).map eightInterpret = eightModel_20841_20925 ++ eightModel_20925_21009
  rw [List.map_append, eightMap_20841_20925, eightMap_20925_21009]

theorem eightEq_20841_21009 : eightModel_20841_21009 = ThirteenPhaseSAT.eight_refutation.node_20841_21009 := by
  change eightModel_20841_20925 ++ eightModel_20925_21009 =
    ThirteenPhaseSAT.eight_refutation.node_20841_20925 ++
      ThirteenPhaseSAT.eight_refutation.node_20925_21009
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20841_20925 eightEq_20925_21009

def eightRefs_21009_21093 : List (ClauseReference 52) := [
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
  .counter 794,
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
  .counter 852]

def eightModel_21009_21093 : Sat.Fmla := eightRefs_21009_21093.map eightInterpret

theorem eightMap_21009_21093 : eightRefs_21009_21093.map eightInterpret = eightModel_21009_21093 := rfl

theorem eightEq_21009_21093 : eightModel_21009_21093 = ThirteenPhaseSAT.eight_refutation.node_21009_21093 := by
  rfl

def eightRefs_21093_21177 : List (ClauseReference 52) := [
  .counter 853,
  .counter 854,
  .counter 855,
  .counter 856,
  .counter 857,
  .counter 858,
  .counter 859,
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
  .counter 924,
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
  .counter 936]

def eightModel_21093_21177 : Sat.Fmla := eightRefs_21093_21177.map eightInterpret

theorem eightMap_21093_21177 : eightRefs_21093_21177.map eightInterpret = eightModel_21093_21177 := rfl

theorem eightEq_21093_21177 : eightModel_21093_21177 = ThirteenPhaseSAT.eight_refutation.node_21093_21177 := by
  rfl

def eightRefs_21009_21177 : List (ClauseReference 52) := eightRefs_21009_21093 ++ eightRefs_21093_21177

def eightModel_21009_21177 : Sat.Fmla := eightModel_21009_21093 ++ eightModel_21093_21177

theorem eightMap_21009_21177 : eightRefs_21009_21177.map eightInterpret = eightModel_21009_21177 := by
  change (eightRefs_21009_21093 ++ eightRefs_21093_21177).map eightInterpret = eightModel_21009_21093 ++ eightModel_21093_21177
  rw [List.map_append, eightMap_21009_21093, eightMap_21093_21177]

theorem eightEq_21009_21177 : eightModel_21009_21177 = ThirteenPhaseSAT.eight_refutation.node_21009_21177 := by
  change eightModel_21009_21093 ++ eightModel_21093_21177 =
    ThirteenPhaseSAT.eight_refutation.node_21009_21093 ++
      ThirteenPhaseSAT.eight_refutation.node_21093_21177
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_21009_21093 eightEq_21093_21177

def eightRefs_20841_21177 : List (ClauseReference 52) := eightRefs_20841_21009 ++ eightRefs_21009_21177

def eightModel_20841_21177 : Sat.Fmla := eightModel_20841_21009 ++ eightModel_21009_21177

theorem eightMap_20841_21177 : eightRefs_20841_21177.map eightInterpret = eightModel_20841_21177 := by
  change (eightRefs_20841_21009 ++ eightRefs_21009_21177).map eightInterpret = eightModel_20841_21009 ++ eightModel_21009_21177
  rw [List.map_append, eightMap_20841_21009, eightMap_21009_21177]

theorem eightEq_20841_21177 : eightModel_20841_21177 = ThirteenPhaseSAT.eight_refutation.node_20841_21177 := by
  change eightModel_20841_21009 ++ eightModel_21009_21177 =
    ThirteenPhaseSAT.eight_refutation.node_20841_21009 ++
      ThirteenPhaseSAT.eight_refutation.node_21009_21177
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20841_21009 eightEq_21009_21177

def eightRefs_21177_21261 : List (ClauseReference 52) := [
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
  .counter 983,
  .counter 984,
  .counter 985,
  .counter 986,
  .counter 987,
  .counter 988,
  .counter 989,
  .counter 990,
  .counter 991,
  .counter 992,
  .counter 993,
  .counter 994,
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
  .counter 1029,
  .counter 1030,
  .counter 1031,
  .counter 1032,
  .counter 1033,
  .counter 1034]

def eightModel_21177_21261 : Sat.Fmla := eightRefs_21177_21261.map eightInterpret

theorem eightMap_21177_21261 : eightRefs_21177_21261.map eightInterpret = eightModel_21177_21261 := rfl

theorem eightEq_21177_21261 : eightModel_21177_21261 = ThirteenPhaseSAT.eight_refutation.node_21177_21261 := by
  rfl

def eightRefs_21261_21345 : List (ClauseReference 52) := [
  .counter 1035,
  .counter 1036,
  .counter 1045,
  .counter 1046,
  .counter 1047,
  .counter 1048,
  .counter 1049,
  .counter 1050,
  .counter 1061,
  .counter 1062,
  .counter 1063,
  .counter 1064,
  .counter 1077,
  .counter 1078,
  .counter 1079,
  .projected 158 5,
  .projected 158 6,
  .projected 158 7,
  .projected 158 8,
  .projected 158 9,
  .projected 158 10,
  .projected 158 11,
  .projected 158 12,
  .projected 158 13,
  .projected 158 14,
  .projected 158 15,
  .projected 158 16,
  .projected 158 17,
  .projected 158 18,
  .projected 158 19,
  .projected 158 20,
  .projected 158 21,
  .projected 158 22,
  .projected 158 23,
  .projected 158 24,
  .projected 158 25,
  .projected 158 26,
  .projected 158 27,
  .projected 158 28,
  .projected 158 29,
  .projected 158 30,
  .projected 158 31,
  .projected 158 32,
  .projected 158 33,
  .projected 158 34,
  .projected 158 35,
  .projected 158 36,
  .projected 158 37,
  .projected 158 38,
  .projected 158 39,
  .projected 158 40,
  .projected 158 41,
  .projected 158 42,
  .projected 158 43,
  .projected 158 44,
  .projected 158 45,
  .projected 158 46,
  .projected 158 47,
  .projected 158 48,
  .projected 158 49,
  .projected 158 50,
  .projected 158 51,
  .projected 158 52,
  .projected 158 53,
  .projected 158 54,
  .projected 158 55,
  .projected 158 56,
  .projected 158 57,
  .projected 158 58,
  .projected 158 59,
  .projected 158 60,
  .projected 158 61,
  .projected 158 62,
  .projected 158 63,
  .projected 158 64,
  .projected 158 65,
  .projected 158 66,
  .projected 158 67,
  .projected 158 68,
  .projected 158 69,
  .projected 158 70,
  .projected 158 71,
  .projected 158 72,
  .projected 158 73]

def eightModel_21261_21345 : Sat.Fmla := eightRefs_21261_21345.map eightInterpret

theorem eightMap_21261_21345 : eightRefs_21261_21345.map eightInterpret = eightModel_21261_21345 := rfl

theorem eightEq_21261_21345 : eightModel_21261_21345 = ThirteenPhaseSAT.eight_refutation.node_21261_21345 := by
  rfl

def eightRefs_21177_21345 : List (ClauseReference 52) := eightRefs_21177_21261 ++ eightRefs_21261_21345

def eightModel_21177_21345 : Sat.Fmla := eightModel_21177_21261 ++ eightModel_21261_21345

theorem eightMap_21177_21345 : eightRefs_21177_21345.map eightInterpret = eightModel_21177_21345 := by
  change (eightRefs_21177_21261 ++ eightRefs_21261_21345).map eightInterpret = eightModel_21177_21261 ++ eightModel_21261_21345
  rw [List.map_append, eightMap_21177_21261, eightMap_21261_21345]

theorem eightEq_21177_21345 : eightModel_21177_21345 = ThirteenPhaseSAT.eight_refutation.node_21177_21345 := by
  change eightModel_21177_21261 ++ eightModel_21261_21345 =
    ThirteenPhaseSAT.eight_refutation.node_21177_21261 ++
      ThirteenPhaseSAT.eight_refutation.node_21261_21345
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_21177_21261 eightEq_21261_21345

def eightRefs_21345_21429 : List (ClauseReference 52) := [
  .projected 158 74,
  .projected 158 75,
  .projected 158 76,
  .projected 158 77,
  .projected 158 78,
  .projected 158 79,
  .projected 158 80,
  .projected 158 81,
  .projected 158 82,
  .projected 158 83,
  .projected 158 84,
  .projected 158 85,
  .projected 158 86,
  .projected 158 87,
  .projected 158 88,
  .projected 158 89,
  .projected 158 90,
  .projected 158 91,
  .projected 158 92,
  .projected 158 93,
  .projected 158 94,
  .projected 158 95,
  .projected 158 96,
  .projected 158 97,
  .projected 158 98,
  .projected 158 99,
  .projected 158 100,
  .projected 158 101,
  .projected 158 102,
  .projected 158 103,
  .projected 158 104,
  .projected 158 105,
  .projected 158 106,
  .projected 158 107,
  .projected 158 108,
  .projected 158 109,
  .projected 158 110,
  .projected 158 111,
  .projected 158 112,
  .projected 158 113,
  .projected 158 114,
  .projected 158 115,
  .projected 158 116,
  .projected 158 117,
  .projected 158 118,
  .projected 158 119,
  .projected 158 120,
  .projected 158 121,
  .projected 158 122,
  .projected 158 123,
  .projected 158 124,
  .projected 158 125,
  .projected 158 126,
  .projected 158 127,
  .projected 159 0,
  .projected 159 1,
  .projected 159 2,
  .projected 159 3,
  .projected 159 4,
  .projected 159 5,
  .projected 159 6,
  .projected 159 7,
  .projected 159 8,
  .projected 159 9,
  .projected 159 10,
  .projected 159 11,
  .projected 159 12,
  .projected 159 13,
  .projected 159 14,
  .projected 159 15,
  .projected 159 16,
  .projected 159 17,
  .projected 159 18,
  .projected 159 19,
  .projected 159 20,
  .projected 159 21,
  .projected 159 22,
  .projected 159 23,
  .projected 159 24,
  .projected 159 25,
  .projected 159 26,
  .projected 159 27,
  .projected 159 28,
  .projected 159 29]

def eightModel_21345_21429 : Sat.Fmla := eightRefs_21345_21429.map eightInterpret

theorem eightMap_21345_21429 : eightRefs_21345_21429.map eightInterpret = eightModel_21345_21429 := rfl

theorem eightEq_21345_21429 : eightModel_21345_21429 = ThirteenPhaseSAT.eight_refutation.node_21345_21429 := by
  rfl

def eightRefs_21429_21514 : List (ClauseReference 52) := [
  .projected 159 30,
  .projected 159 31,
  .projected 159 32,
  .projected 159 33,
  .projected 159 34,
  .projected 159 35,
  .projected 159 36,
  .projected 159 37,
  .projected 159 38,
  .projected 159 39,
  .projected 159 40,
  .projected 159 41,
  .projected 159 42,
  .projected 159 43,
  .projected 159 44,
  .projected 159 45,
  .projected 159 46,
  .projected 159 47,
  .projected 159 48,
  .projected 159 49,
  .projected 159 50,
  .projected 159 51,
  .projected 159 52,
  .projected 159 53,
  .projected 159 54,
  .projected 159 55,
  .projected 159 56,
  .projected 159 57,
  .projected 159 58,
  .projected 159 59,
  .projected 159 60,
  .projected 159 61,
  .projected 159 62,
  .projected 159 63,
  .projected 159 64,
  .projected 159 65,
  .projected 159 66,
  .projected 159 67,
  .projected 159 68,
  .projected 159 69,
  .projected 159 70,
  .projected 159 71,
  .projected 159 72,
  .projected 159 73,
  .projected 159 74,
  .projected 159 75,
  .projected 159 76,
  .projected 159 77,
  .projected 159 78,
  .projected 159 79,
  .projected 159 80,
  .projected 159 81,
  .projected 159 82,
  .projected 159 83,
  .projected 159 84,
  .projected 159 85,
  .projected 159 86,
  .projected 159 87,
  .projected 159 88,
  .projected 159 89,
  .projected 159 90,
  .projected 159 91,
  .projected 159 92,
  .projected 159 93,
  .projected 159 94,
  .projected 159 95,
  .projected 159 96,
  .projected 159 97,
  .projected 159 98,
  .projected 159 99,
  .projected 159 100,
  .projected 159 101,
  .projected 159 102,
  .projected 159 103,
  .projected 159 104,
  .projected 159 105,
  .projected 159 106,
  .projected 159 107,
  .projected 159 108,
  .projected 159 109,
  .projected 159 110,
  .projected 159 111,
  .projected 159 112,
  .projected 159 113,
  .projected 159 114]

def eightModel_21429_21514 : Sat.Fmla := eightRefs_21429_21514.map eightInterpret

theorem eightMap_21429_21514 : eightRefs_21429_21514.map eightInterpret = eightModel_21429_21514 := rfl

theorem eightEq_21429_21514 : eightModel_21429_21514 = ThirteenPhaseSAT.eight_refutation.node_21429_21514 := by
  rfl

def eightRefs_21345_21514 : List (ClauseReference 52) := eightRefs_21345_21429 ++ eightRefs_21429_21514

def eightModel_21345_21514 : Sat.Fmla := eightModel_21345_21429 ++ eightModel_21429_21514

theorem eightMap_21345_21514 : eightRefs_21345_21514.map eightInterpret = eightModel_21345_21514 := by
  change (eightRefs_21345_21429 ++ eightRefs_21429_21514).map eightInterpret = eightModel_21345_21429 ++ eightModel_21429_21514
  rw [List.map_append, eightMap_21345_21429, eightMap_21429_21514]

theorem eightEq_21345_21514 : eightModel_21345_21514 = ThirteenPhaseSAT.eight_refutation.node_21345_21514 := by
  change eightModel_21345_21429 ++ eightModel_21429_21514 =
    ThirteenPhaseSAT.eight_refutation.node_21345_21429 ++
      ThirteenPhaseSAT.eight_refutation.node_21429_21514
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_21345_21429 eightEq_21429_21514

def eightRefs_21177_21514 : List (ClauseReference 52) := eightRefs_21177_21345 ++ eightRefs_21345_21514

def eightModel_21177_21514 : Sat.Fmla := eightModel_21177_21345 ++ eightModel_21345_21514

theorem eightMap_21177_21514 : eightRefs_21177_21514.map eightInterpret = eightModel_21177_21514 := by
  change (eightRefs_21177_21345 ++ eightRefs_21345_21514).map eightInterpret = eightModel_21177_21345 ++ eightModel_21345_21514
  rw [List.map_append, eightMap_21177_21345, eightMap_21345_21514]

theorem eightEq_21177_21514 : eightModel_21177_21514 = ThirteenPhaseSAT.eight_refutation.node_21177_21514 := by
  change eightModel_21177_21345 ++ eightModel_21345_21514 =
    ThirteenPhaseSAT.eight_refutation.node_21177_21345 ++
      ThirteenPhaseSAT.eight_refutation.node_21345_21514
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_21177_21345 eightEq_21345_21514

def eightRefs_20841_21514 : List (ClauseReference 52) := eightRefs_20841_21177 ++ eightRefs_21177_21514

def eightModel_20841_21514 : Sat.Fmla := eightModel_20841_21177 ++ eightModel_21177_21514

theorem eightMap_20841_21514 : eightRefs_20841_21514.map eightInterpret = eightModel_20841_21514 := by
  change (eightRefs_20841_21177 ++ eightRefs_21177_21514).map eightInterpret = eightModel_20841_21177 ++ eightModel_21177_21514
  rw [List.map_append, eightMap_20841_21177, eightMap_21177_21514]

theorem eightEq_20841_21514 : eightModel_20841_21514 = ThirteenPhaseSAT.eight_refutation.node_20841_21514 := by
  change eightModel_20841_21177 ++ eightModel_21177_21514 =
    ThirteenPhaseSAT.eight_refutation.node_20841_21177 ++
      ThirteenPhaseSAT.eight_refutation.node_21177_21514
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20841_21177 eightEq_21177_21514

def eightRefs_20169_21514 : List (ClauseReference 52) := eightRefs_20169_20841 ++ eightRefs_20841_21514

def eightModel_20169_21514 : Sat.Fmla := eightModel_20169_20841 ++ eightModel_20841_21514

theorem eightMap_20169_21514 : eightRefs_20169_21514.map eightInterpret = eightModel_20169_21514 := by
  change (eightRefs_20169_20841 ++ eightRefs_20841_21514).map eightInterpret = eightModel_20169_20841 ++ eightModel_20841_21514
  rw [List.map_append, eightMap_20169_20841, eightMap_20841_21514]

theorem eightEq_20169_21514 : eightModel_20169_21514 = ThirteenPhaseSAT.eight_refutation.node_20169_21514 := by
  change eightModel_20169_20841 ++ eightModel_20841_21514 =
    ThirteenPhaseSAT.eight_refutation.node_20169_20841 ++
      ThirteenPhaseSAT.eight_refutation.node_20841_21514
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_20169_20841 eightEq_20841_21514

def eightRefs_18824_21514 : List (ClauseReference 52) := eightRefs_18824_20169 ++ eightRefs_20169_21514

def eightModel_18824_21514 : Sat.Fmla := eightModel_18824_20169 ++ eightModel_20169_21514

theorem eightMap_18824_21514 : eightRefs_18824_21514.map eightInterpret = eightModel_18824_21514 := by
  change (eightRefs_18824_20169 ++ eightRefs_20169_21514).map eightInterpret = eightModel_18824_20169 ++ eightModel_20169_21514
  rw [List.map_append, eightMap_18824_20169, eightMap_20169_21514]

theorem eightEq_18824_21514 : eightModel_18824_21514 = ThirteenPhaseSAT.eight_refutation.node_18824_21514 := by
  change eightModel_18824_20169 ++ eightModel_20169_21514 =
    ThirteenPhaseSAT.eight_refutation.node_18824_20169 ++
      ThirteenPhaseSAT.eight_refutation.node_20169_21514
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_18824_20169 eightEq_20169_21514

def eightRefs_16135_21514 : List (ClauseReference 52) := eightRefs_16135_18824 ++ eightRefs_18824_21514

def eightModel_16135_21514 : Sat.Fmla := eightModel_16135_18824 ++ eightModel_18824_21514

theorem eightMap_16135_21514 : eightRefs_16135_21514.map eightInterpret = eightModel_16135_21514 := by
  change (eightRefs_16135_18824 ++ eightRefs_18824_21514).map eightInterpret = eightModel_16135_18824 ++ eightModel_18824_21514
  rw [List.map_append, eightMap_16135_18824, eightMap_18824_21514]

theorem eightEq_16135_21514 : eightModel_16135_21514 = ThirteenPhaseSAT.eight_refutation.node_16135_21514 := by
  change eightModel_16135_18824 ++ eightModel_18824_21514 =
    ThirteenPhaseSAT.eight_refutation.node_16135_18824 ++
      ThirteenPhaseSAT.eight_refutation.node_18824_21514
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_16135_18824 eightEq_18824_21514

def eightRefs_10757_21514 : List (ClauseReference 52) := eightRefs_10757_16135 ++ eightRefs_16135_21514

def eightModel_10757_21514 : Sat.Fmla := eightModel_10757_16135 ++ eightModel_16135_21514

theorem eightMap_10757_21514 : eightRefs_10757_21514.map eightInterpret = eightModel_10757_21514 := by
  change (eightRefs_10757_16135 ++ eightRefs_16135_21514).map eightInterpret = eightModel_10757_16135 ++ eightModel_16135_21514
  rw [List.map_append, eightMap_10757_16135, eightMap_16135_21514]

theorem eightEq_10757_21514 : eightModel_10757_21514 = ThirteenPhaseSAT.eight_refutation.node_10757_21514 := by
  change eightModel_10757_16135 ++ eightModel_16135_21514 =
    ThirteenPhaseSAT.eight_refutation.node_10757_16135 ++
      ThirteenPhaseSAT.eight_refutation.node_16135_21514
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_10757_16135 eightEq_16135_21514

def eightRefs_0_21514 : List (ClauseReference 52) := eightRefs_0_10757 ++ eightRefs_10757_21514

def eightModel_0_21514 : Sat.Fmla := eightModel_0_10757 ++ eightModel_10757_21514

theorem eightMap_0_21514 : eightRefs_0_21514.map eightInterpret = eightModel_0_21514 := by
  change (eightRefs_0_10757 ++ eightRefs_10757_21514).map eightInterpret = eightModel_0_10757 ++ eightModel_10757_21514
  rw [List.map_append, eightMap_0_10757, eightMap_10757_21514]

theorem eightEq_0_21514 : eightModel_0_21514 = ThirteenPhaseSAT.eight_refutation.node_0_21514 := by
  change eightModel_0_10757 ++ eightModel_10757_21514 =
    ThirteenPhaseSAT.eight_refutation.node_0_10757 ++
      ThirteenPhaseSAT.eight_refutation.node_10757_21514
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) eightEq_0_10757 eightEq_10757_21514

def eightInitialReferences : List (ClauseReference 52) := eightRefs_0_21514

def eightModelFormula : Sat.Fmla := eightModel_0_21514

theorem eightInitialReferences_map :
    eightInitialReferences.map eightInterpret = eightModelFormula := eightMap_0_21514

theorem eightModelFormula_eq :
    eightModelFormula = ThirteenPhaseSAT.eight_refutation.formula := eightEq_0_21514

#print axioms eightModelFormula_eq

end JSP000404Research.ThirteenPhase
