import OuterFourQuasiPlanar.Core

namespace OuterFourQuasiPlanar

/-- Put the forty non-pole vertices of an open sector in the parent's gap.
In both chosen gaps the next poles encountered cyclically are u, then v. -/
def satelliteTemplate (parent : List Chord) (g u v : Nat) : List Chord :=
  let childRank (x : Nat) :=
    if x = 0 then liftRank g 40 u else if x = 1 then liftRank g 40 v else g+(x-2)
  let childEdge (e : Chord) :=
    (min (childRank e.1) (childRank e.2), max (childRank e.1) (childRank e.2))
  -- The pole edge of the open child is already the parent's satellite edge.
  parent.map (liftEdge g 40) ++ normalRows.map childEdge

def satelliteNormal := satelliteTemplate normalRows 9 10 25
def satelliteLast := satelliteTemplate lastRows 30 10 29
def satelliteRing (q : Nat) :=
  listed (2+79*q) (ringBlocks 79 satelliteNormal satelliteLast q).flatten

private theorem ordinary_checked : Free satelliteNormal 4 :=
  checked_free (by decide +kernel)
private theorem closing_checked : Free satelliteLast 4 :=
  checked_free (by decide +kernel)

/-- An open 42-vertex child on each satellite edge of an arbitrary closed ring. -/
theorem satellite_ring_outer4 (q : Nat) (hq : 2 ≤ q) :
    IsOuterKQuasiPlanar (satelliteRing q) 4 := by
  apply listed_outer
  apply ring_templates_free 79 q (by decide) hq _ _ ordinary_checked closing_checked
  have bounds : (satelliteNormal ++ satelliteLast).all
      (fun e => decide (e.1 < e.2 ∧ e.2 ≤ 79+2)) = true := by decide +kernel
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp bounds e he)

#print axioms satellite_ring_outer4
#print axioms ring_templates_free
#print axioms listed_outer

end OuterFourQuasiPlanar
