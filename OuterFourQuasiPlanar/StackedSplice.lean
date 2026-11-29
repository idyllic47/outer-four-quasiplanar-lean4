import OuterFourQuasiPlanar.Core

namespace OuterFourQuasiPlanar

open GraphBase (Pair Edge)

private abbrev Faces := List (List Nat)
private def tetraFaces : Faces := [[2,4,7],[2,4,10],[2,7,10],[4,7,10]]

/-- Accept only a fresh vertex and a current triangular face. Face triples
are kept sorted, so the same face has a unique representation. -/
private def stackInto (faces : Faces) (step : Nat × List Nat) : Option Faces := do
  let (x, face) := step
  let [a,b,c] := face | none
  if face ∈ faces ∧ x ∉ faces.flatten then
    let triangle (u v : Nat) := if x < u then [x,u,v] else if x < v then [u,x,v] else [u,v,x]
    return faces.erase face ++ [triangle a b, triangle a c, triangle b c]
  else none

private def trace12 : List (Nat × List Nat) :=
  [(1,[2,4,10]),(5,[1,2,10]),(8,[1,2,5]),(11,[1,2,8]),
   (0,[1,2,4]),(3,[0,1,4]),(6,[0,1,3]),(9,[0,1,6])]

private def stackFaces (steps : List (Nat × List Nat)) := steps.foldlM stackInto tetraFaces
private def trace13 := trace12 ++ [(12,[0,3,6])]
private def stackRows (steps : List (Nat × List Nat)) : List Chord :=
  ((stackFaces steps).getD [] |>.flatMap fun
    | [a,b,c] => [(a,b),(a,c),(b,c)]
    | _ => []).eraseDups

def stackedParent := listed 12 (stackRows trace12)
def stackedExtension := listed 13 (stackRows trace13)

/-- Both traces pass all face and vertex checks, including the last insertion. -/
theorem stacked_trace_valid : (stackFaces trace12).isSome ∧ (stackFaces trace13).isSome := by
  decide +kernel

private theorem parent_free : Free (stackRows trace12) 4 := checked_free (by decide +kernel)

theorem stacked_parent_fixed : ¬ HasKCrossing stackedParent Fin.val 4 :=
  listed_fixed parent_free

theorem stacked_face_every_gap_fails (g : Fin 13) :
    HasKCrossing stackedExtension (lockRank g) 4 := by
  have sub : ∀ a b : Fin 13, Edge lockExtension (a,b) → Edge stackedExtension (a,b) := by
    unfold Edge
    decide +kernel
  obtain ⟨es,hl,he,hp⟩ := lock_every_gap_fails g
  exact ⟨es,hl,fun e hem => sub e.1 e.2 (he e hem),hp⟩

private def stackRank (v : Fin 13) : Nat :=
  #[0,1,2,9,8,5,11,7,4,12,6,3,10][v.val]!

private def stackPage (e : Pair 13) : Nat :=
  if (e.1.val,e.2.val) ∈ ([(0,2),(0,3),(0,4),(0,6),(0,12),
      (2,4),(2,5),(2,7),(2,8),(2,10)] : List Chord) then 1 else 0

theorem stacked_reordered_two_pages : HasBookEmbedding stackedExtension 2 := by
  refine ⟨stackRank,⟨?_,?_,?_⟩,stackPage,?_,?_⟩
  · decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · intro e _
    unfold stackPage
    split <;> decide
  · have check : ∀ a b c d : Fin 13, Edge stackedExtension (a,b) → Edge stackedExtension (c,d) →
        meets stackRank (a,b) (c,d) → stackPage (a,b) ≠ stackPage (c,d) := by
      unfold Edge
      decide +kernel
    exact fun (a,b) (c,d) => check a b c d

#print axioms listed_fixed
#print axioms stacked_trace_valid
#print axioms stacked_parent_fixed
#print axioms stacked_face_every_gap_fails
#print axioms stacked_reordered_two_pages

end OuterFourQuasiPlanar
