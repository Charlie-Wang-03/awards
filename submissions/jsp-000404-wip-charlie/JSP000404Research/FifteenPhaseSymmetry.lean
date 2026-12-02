import JSP000404Research.FifteenPhaseOrder

/-!
# Finite phase symmetries of the three-event order relation

The bit correction is explicit: rotating or reflecting a phase changes the
parity used to untwist the row bit. These finite statements concern arbitrary
triangle directions, before selecting any particular catalog rows.
-/

namespace JSP000404Research.FifteenPhase.Symmetry

def rotate (t : Fin 15) : Fin 15 := ⟨(t.val + 1) % 15, by omega⟩

def rotateBack (t : Fin 15) : Fin 15 := ⟨(t.val + 14) % 15, by omega⟩

def reflect (t : Fin 15) : Fin 15 := ⟨(15 - t.val) % 15, by omega⟩

def retwist (t u : Fin 15) (direction : Bool) : Bool :=
  if t.val % 2 = u.val % 2 then direction else !direction

theorem rotate_inverse : ∀ t, rotateBack (rotate t) = t ∧ rotate (rotateBack t) = t := by
  decide +kernel

theorem reflect_inverse : ∀ t, reflect (reflect t) = t := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem ordered_rotate : ∀ (a b c : Fin 15) (x y z : Bool),
    OrderedPhases a.val b.val c.val x y z ↔
      OrderedPhases (rotate a).val (rotate b).val (rotate c).val
        (retwist a (rotate a) x) (retwist b (rotate b) y) (retwist c (rotate c) z) := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem ordered_reflect : ∀ (a b c : Fin 15) (x y z : Bool),
    OrderedPhases a.val b.val c.val x y z ↔
      OrderedPhases (reflect a).val (reflect b).val (reflect c).val
        (retwist a (reflect a) x) (retwist b (reflect b) y) (retwist c (reflect c) z) := by
  decide +kernel

#print axioms ordered_rotate
#print axioms ordered_reflect

end JSP000404Research.FifteenPhase.Symmetry
