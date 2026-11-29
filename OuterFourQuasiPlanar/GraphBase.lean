import Std

namespace OuterFourQuasiPlanar.GraphBase

/-- Only the strict upper triangle is read. Every matrix represents a simple graph. -/
structure Graph (n : Nat) where
  upper : Fin n → Fin n → Bool

def Graph.adj (G : Graph n) (u v : Fin n) : Bool :=
  u != v && G.upper (min u v) (max u v)

def IsBipartite (G : Graph n) : Prop :=
  ∃ side : Fin n → Bool, ∀ u v, G.adj u v → side u ≠ side v

def degree (G : Graph n) (u : Fin n) := ((List.finRange n).filter (G.adj u)).length
def maxDegree (G : Graph n) := ((List.finRange n).map (degree G)).foldl max 0

def Crosses (a b c d : Nat) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)
instance (a b c d : Nat) : Decidable (Crosses a b c d) := by unfold Crosses; infer_instance

abbrev Pair (n : Nat) := Fin n × Fin n
def Edge (G : Graph n) (e : Pair n) := e.1 < e.2 ∧ G.upper e.1 e.2 = true

def DisjointEnds (e f : Pair n) := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
def MatchingPage (p : Pair n → Prop) :=
  ∀ e f, p e → p f → e ≠ f → DisjointEnds e f
def NonCrossing (pos : Fin n → Fin n) (p : Pair n → Prop) :=
  ∀ e f, p e → p f → ¬ Crosses (pos e.1).val (pos e.2).val (pos f.1).val (pos f.2).val

def IsDispersable (G : Graph n) (k : Nat) : Prop :=
  ∃ pos : Fin n → Fin n, (∀ a b, pos a = pos b → a = b) ∧ (∀ b, ∃ a, pos a = b) ∧
    ∃ col : {e // Edge G e} → Fin k, ∀ c,
      let page := fun e => ∃ h : Edge G e, col ⟨e,h⟩ = c
      MatchingPage page ∧ NonCrossing pos page

/-- Move the cut of a circular order to position t, for 0 ≤ t ≤ n. -/
def cut (n t x : Nat) := if x < t then x + n - t else x - t

set_option maxHeartbeats 5000000 in
theorem crosses_cut {n t a b c d : Nat} (ht : t ≤ n)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    Crosses (cut n t a) (cut n t b) (cut n t c) (cut n t d) ↔ Crosses a b c d := by
  unfold cut
  split <;> split <;> split <;> split <;> unfold Crosses <;> omega

theorem crosses_reverse {n a b c d : Nat} (ha : a ≤ n) (hb : b ≤ n)
    (hc : c ≤ n) (hd : d ≤ n) :
    Crosses (n-a) (n-b) (n-c) (n-d) ↔ Crosses a b c d := by unfold Crosses; omega

theorem adj_symm (G : Graph n) (u v : Fin n) : G.adj u v = G.adj v u := by
  have a : min u v = min v u := Fin.ext (Nat.min_comm _ _)
  have b : max u v = max v u := Fin.ext (Nat.max_comm _ _)
  by_cases eq : u = v
  · subst v; rfl
  · have h : (u != v) = true := by simpa using eq
    have j : (v != u) = true := by simpa using Ne.symm eq
    simp [Graph.adj, a, b, h, j]

end OuterFourQuasiPlanar.GraphBase
