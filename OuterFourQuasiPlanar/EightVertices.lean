import OuterFourQuasiPlanar.Core

namespace OuterFourQuasiPlanar

open GraphBase (Graph Pair Edge)

/-- Exchange two ranks, first placing u at zero, then v at four. -/
private def exchange (a b x : Nat) := if x = a then b else if x = b then a else x
private def antipodal (u v w : Fin 8) : Nat :=
  exchange (exchange u 0 v) 4 (exchange u 0 w)

private theorem antipodal_spec (u v : Fin 8) (h : u < v) :
    IsOrder (antipodal u v) ∧ antipodal u v u = 0 ∧ antipodal u v v = 4 := by
  have all : ∀ a b : Fin 8, a < b →
      ((∀ w, antipodal a b w < 8) ∧
       (∀ x y, antipodal a b x = antipodal a b y → x = y) ∧
       ∀ j : Fin 8, ∃ w, antipodal a b w = j.val) ∧
      antipodal a b a = 0 ∧ antipodal a b b = 4 := by decide +kernel
  exact all u v h

/-- On eight vertices every proper subgraph of the complete graph has a
witness order: put the ends of one missing edge diametrically opposite. -/
theorem eight_fails_iff_complete (G : Graph 8) :
    ¬ IsOuterKQuasiPlanar G 4 ↔ ∀ u v : Fin 8, u < v → Edge G (u,v) := by
  constructor
  · intro fail u v huv
    apply Classical.byContradiction
    intro missing
    let r := antipodal u v
    obtain ⟨hr,hu,hv⟩ := antipodal_spec u v huv
    change r u = 0 at hu
    change r v = 4 at hv
    apply fail
    refine ⟨r,hr,?_⟩
    intro bad
    obtain ⟨a,b,c,d,ha,_,_,_,tw⟩ := four_iff_twist.mp bad
    have top : hi r d < 8 := Nat.max_lt.mpr ⟨hr.1 _,hr.1 _⟩
    unfold Twist4 at tw
    have low : lo r a = 0 := by omega
    have high : hi r a = 4 := by omega
    unfold lo at low
    unfold hi at high
    by_cases cmp : r a.1 ≤ r a.2
    · rw [Nat.min_eq_left cmp] at low
      rw [Nat.max_eq_right cmp] at high
      have e₁ := hr.2.1 (low.trans hu.symm)
      have e₂ := hr.2.1 (high.trans hv.symm)
      exact missing (by simpa [← e₁,← e₂] using ha)
    · have rev : r a.2 ≤ r a.1 := by omega
      rw [Nat.min_eq_right rev] at low
      rw [Nat.max_eq_left rev] at high
      have e₁ := hr.2.1 (low.trans hu.symm)
      have e₂ := hr.2.1 (high.trans hv.symm)
      have alt : v < u := e₁ ▸ e₂ ▸ ha.1
      exact (Nat.lt_asymm huv alt)
  · intro full h
    exact not_outer4_K8 (outer_quasiplanar_mono_subgraph
      (G := G) (H := complete 8) (fun (u,v) he => full u v he.1) h)

#print axioms eight_fails_iff_complete

end OuterFourQuasiPlanar
