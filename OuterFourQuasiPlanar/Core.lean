import OuterFourQuasiPlanar.GraphBase

namespace OuterFourQuasiPlanar

open GraphBase (Graph Pair Edge Crosses cut)
abbrev SimpleGraph := Graph
abbrev ChordsCross := Crosses
abbrev Rank (n : Nat) := Fin n → Nat
def IsOrder (r : Rank n) := (∀ v, r v < n) ∧ Function.Injective r ∧
  ∀ j : Fin n, ∃ v, r v = j.val
def meets (r : Rank n) (e f : Pair n) :=
  Crosses (r e.1) (r e.2) (r f.1) (r f.2)

instance (r : Rank n) (e f : Pair n) : Decidable (meets r e f) := inferInstanceAs (Decidable (Crosses ..))

def HasKCrossing (G : Graph n) (r : Rank n) (k : Nat) :=
  ∃ es : List (Pair n), es.length = k ∧ (∀ e ∈ es, Edge G e) ∧ es.Pairwise (meets r)
abbrev HasClique (G : Graph n) := HasKCrossing G
def IsOuterKQuasiPlanar (G : Graph n) (k : Nat) :=
  ∃ r, IsOrder r ∧ ¬ HasKCrossing G r k
def BookAt (G : Graph n) (r : Rank n) (p : Nat) :=
  ∃ color : Pair n → Nat, (∀ e, Edge G e → color e < p) ∧
    ∀ e f, Edge G e → Edge G f → meets r e f → color e ≠ color f

def HasBookEmbedding (G : Graph n) (p : Nat) := ∃ r, IsOrder r ∧ BookAt G r p

private theorem naturalOrder (n : Nat) : IsOrder (Fin.val (n := n)) :=
  ⟨Fin.isLt, fun _ _ h => Fin.ext h, fun j => ⟨j,rfl⟩⟩

theorem book_implies_outer_quasiplanar {G : Graph n}
    (h : HasBookEmbedding G p) : IsOuterKQuasiPlanar G (p+1) := by
  obtain ⟨r,hr,c,hbound,hc⟩ := h
  refine ⟨r,hr,?_⟩
  rintro ⟨es,hlen,hedges,hpair⟩
  have nd : (es.map c).Nodup := by
    apply List.pairwise_map.mpr
    exact hpair.imp_of_mem fun ha hb hab => hc _ _ (hedges _ ha) (hedges _ hb) hab
  have bound := nd.length_le_of_subset (l₂ := List.range p) (by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hbound e (hedges e he)))
  simp [hlen] at bound <;> omega

theorem outer_quasiplanar_mono_subgraph {G H : Graph n}
    (sub : ∀ e, Edge H e → Edge G e) (h : IsOuterKQuasiPlanar G k) :
    IsOuterKQuasiPlanar H k := by
  obtain ⟨r,hr,hn⟩ := h
  exact ⟨r,hr,fun ⟨es,hl,he,hp⟩ => hn ⟨es,hl,fun e h => sub e (he e h),hp⟩⟩

private theorem transport {G : Graph n} {r s : Rank n}
    (h : ∀ e f, meets r e f ↔ meets s e f) :
    HasKCrossing G r k ↔ HasKCrossing G s k := by
  constructor
  · rintro ⟨es,hl,he,hp⟩
    exact ⟨es,hl,he,hp.imp (fun {_ _} => (h _ _).mp)⟩
  · rintro ⟨es,hl,he,hp⟩
    exact ⟨es,hl,he,hp.imp (fun {_ _} => (h _ _).mpr)⟩

theorem outer_quasiplanar_shift_inv {G : Graph n} {r : Rank n} (hr : IsOrder r)
    (ht : t ≤ n) : HasKCrossing G (fun v => cut n t (r v)) k ↔ HasKCrossing G r k :=
  transport fun e f => GraphBase.crosses_cut ht (hr.1 e.1) (hr.1 e.2) (hr.1 f.1) (hr.1 f.2)

theorem outer_quasiplanar_rev_inv {G : Graph n} {r : Rank n} (hr : IsOrder r) :
    HasKCrossing G (fun v => n-1-r v) k ↔ HasKCrossing G r k :=
  transport fun e f => GraphBase.crosses_reverse (by have := hr.1 e.1; omega)
    (by have := hr.1 e.2; omega) (by have := hr.1 f.1; omega) (by have := hr.1 f.2; omega)

private theorem endpoints {G : Graph n} {r : Rank n} {es : List (Pair n)}
    (he : ∀ e ∈ es, Edge G e) (hp : es.Pairwise (meets r)) :
    (es.flatMap (fun e => [e.1,e.2])).Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hall,ht⟩ := List.pairwise_cons.mp hp
    have hne := (he e (by simp)).1
    have tail := ih (fun f hf => he f (by simp [hf])) ht
    have sep (u : Fin n) (hu : u = e.1 ∨ u = e.2) :
        u ∉ es.flatMap (fun f => [f.1,f.2]) := by
      intro hu'
      obtain ⟨f,hf,huf⟩ := List.mem_flatMap.mp hu'
      have hx := hall f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at huf
      unfold meets Crosses at hx
      rcases hu with h|h <;> rcases huf with g|g <;> rw [← h,g] at hx <;> omega
    simp [List.nodup_cons, tail, sep _ (.inl rfl), sep _ (.inr rfl), Fin.ne_of_lt hne]

theorem outer_quasiplanar_of_small (G : Graph n) (h : n < 2*k) :
    IsOuterKQuasiPlanar G k := by
  refine ⟨Fin.val,naturalOrder n,?_⟩
  rintro ⟨es,hl,he,hp⟩
  have bound := (endpoints he hp).length_le_of_subset (l₂ := List.finRange n)
    (fun {_} _ => List.mem_finRange _)
  have size (xs : List (Pair n)) : (xs.flatMap (fun e => [e.1,e.2])).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons e xs ih => simp [ih]; omega
  rw [size,hl,List.length_finRange] at bound
  omega

abbrev Chord := Nat × Nat
def inter (e f : Chord) := Crosses e.1 e.2 f.1 f.2
instance (e f : Chord) : Decidable (inter e f) := inferInstanceAs (Decidable (Crosses ..))
def Free (rows : List Chord) (k : Nat) :=
  ∀ xs : List Chord, xs.length = k → xs ⊆ rows → xs.Pairwise inter → False

/-- Retain the common crossing neighbors after each choice. The proof below
accepts a clique supplied in an arbitrary order. -/
def avoids : Nat → List Chord → Bool
  | 0, _ => false
  | k+1, rows => rows.all fun e =>
      avoids k (rows.filter fun f => decide (inter e f))

theorem checked_free {k rows} (h : avoids k rows = true) : Free rows k := by
  induction k generalizing rows with
  | zero => simp [avoids] at h
  | succ k ih =>
    intro xs hl hsub hp
    cases xs with
    | nil => simp at hl
    | cons e tail =>
      have head := List.all_eq_true.mp h e (hsub (by simp))
      apply ih head tail (by simpa using hl) _ hp.of_cons
      intro f hf
      exact List.mem_filter.mpr ⟨hsub (by simp [hf]),decide_eq_true (List.rel_of_pairwise_cons hp hf)⟩

def listed (n : Nat) (rows : List Chord) : Graph n :=
  ⟨fun a b => decide ((a.val,b.val) ∈ rows)⟩

theorem listed_fixed (h : Free rows k) : ¬ HasKCrossing (listed n rows) Fin.val k := by
  rintro ⟨xs,hl,he,hp⟩
  let cv (e : Pair n) : Chord := (e.1.val,e.2.val)
  apply h (xs.map cv) (by simpa using hl) _ (List.pairwise_map.mpr hp)
  intro f hf
  obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hf
  exact of_decide_eq_true (he e hem).2

theorem listed_outer (h : Free rows k) : IsOuterKQuasiPlanar (listed n rows) k :=
  ⟨Fin.val,naturalOrder n,listed_fixed h⟩

/-- An interval may share boundary vertices with other sectors. The first h
vertices may be shared by every sector. -/
theorem sector_composition {blocks : List (List Chord)} {h k : Nat} (hk : h < k)
    (localFree : ∀ b ∈ blocks, Free b k)
    (localize : ∀ e ∈ blocks.flatten, h ≤ e.1 →
      ∃ b ∈ blocks, e ∈ b ∧ ∀ f ∈ blocks.flatten, inter e f → f ∈ b) :
    Free blocks.flatten k := by
  intro xs hl hs hp
  have large : ∃ e ∈ xs, h ≤ e.1 := by
    apply Classical.byContradiction
    intro hn
    have nd : (xs.map Prod.fst).Nodup := by
      apply List.pairwise_map.mpr
      apply hp.imp
      intro e f hx eq
      -- Rows are oriented in the applications. Even for unoriented rows,
      -- equal first endpoints prevent a strict interior crossing.
      unfold inter Crosses at hx
      rw [eq] at hx
      omega
    have bound := nd.length_le_of_subset (l₂ := List.range h) (by
      intro x hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (by have bad : ¬ h ≤ e.1 := fun hh => hn ⟨e,he,hh⟩; omega))
    simp [hl] at bound
    omega
  obtain ⟨e,hem,he⟩ := large
  obtain ⟨b,hb,heb,loc⟩ := localize e (hs hem) he
  apply localFree b hb xs hl _ hp
  intro f hf
  let R (a b : Chord) := a = b ∨ inter a b
  have all := List.Pairwise.forall_of_forall_of_flip (R := R) (l := xs)
    (fun _ _ => Or.inl rfl) (hp.imp (fun hx => Or.inr hx))
    (hp.imp (fun hx => Or.inr (show inter _ _ from hx.elim Or.inr Or.inl)))
  rcases all hem hf with eq|hx
  · exact eq ▸ heb
  · exact loc f (hs hf) hx

/-- Insert a gap immediately before local rank t. -/
def liftRank (t d x : Nat) := if x < t then x else x+d
def liftEdge (t d : Nat) (e : Chord) : Chord := (liftRank t d e.1,liftRank t d e.2)

private theorem liftLt (t d a b : Nat) : liftRank t d a < liftRank t d b ↔ a < b := by
  unfold liftRank
  split <;> split <;> omega

private theorem liftFree (rows : List Chord) (h : Free rows k) (t d : Nat) :
    Free (rows.map (liftEdge t d)) k := by
  let undo (x : Nat) := if x < t then x else x-d
  let back (e : Chord) : Chord := (undo e.1, undo e.2)
  have inv (x : Nat) : undo (liftRank t d x) = x := by
    dsimp [undo,liftRank]; split <;> (try split) <;> omega
  have invE (e : Chord) : back (liftEdge t d e) = e := by simp [back,liftEdge,inv]
  intro xs hl hs hp
  apply h (xs.map back) (by simpa using hl) _ (List.pairwise_map.mpr ?_)
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (hs he)
    simpa [invE] using hu
  · apply hp.imp_of_mem
    intro e f he hf hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (hs he)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (hs hf)
    rw [invE,invE]
    have mono (a b : Nat) : a ≤ b → liftRank t d a ≤ liftRank t d b := by
      intro hab
      have := liftLt t d b a
      omega
    have mn (a b : Nat) : min (liftRank t d a) (liftRank t d b) = liftRank t d (min a b) := by
      by_cases hab : a ≤ b
      · simp [Nat.min_eq_left hab,Nat.min_eq_left (mono _ _ hab)]
      · have hba : b ≤ a := by omega
        simp [Nat.min_eq_right hba,Nat.min_eq_right (mono _ _ hba)]
    have mx (a b : Nat) : max (liftRank t d a) (liftRank t d b) = liftRank t d (max a b) := by
      by_cases hab : a ≤ b
      · simp [Nat.max_eq_right hab,Nat.max_eq_right (mono _ _ hab)]
      · have hba : b ≤ a := by omega
        simp [Nat.max_eq_left hba,Nat.max_eq_left (mono _ _ hba)]
    simpa only [inter,Crosses,liftEdge,mn,mx,liftLt] using hx

def normalRows : List Chord := [
  (0, 2), (0, 3), (0, 5), (0, 8), (0, 10), (0, 37), (0, 38), (0, 40),
  (0, 41), (1, 2), (1, 9), (1, 21), (1, 22), (1, 25), (1, 26), (1, 27),
  (1, 28), (1, 41), (2, 3), (2, 4), (2, 5), (2, 7), (2, 9), (2, 10),
  (2, 12), (2, 13), (2, 15), (2, 17), (2, 18), (2, 21), (2, 25), (3, 5),
  (4, 5), (4, 6), (4, 7), (4, 10), (5, 6), (5, 7), (5, 8), (5, 10),
  (6, 10), (8, 10), (9, 21), (10, 11), (10, 12), (10, 13), (10, 14), (10, 19),
  (10, 20), (10, 25), (10, 34), (10, 35), (10, 36), (10, 37), (10, 38), (10, 39),
  (10, 41), (11, 13), (11, 14), (12, 13), (13, 14), (13, 15), (13, 16), (13, 25),
  (14, 16), (14, 25), (15, 25), (16, 25), (17, 18), (17, 21), (17, 24), (17, 25),
  (18, 21), (19, 20), (19, 34), (20, 23), (20, 25), (20, 34), (21, 22), (21, 24),
  (21, 25), (22, 25), (23, 25), (23, 34), (24, 25), (25, 26), (25, 27), (25, 29),
  (25, 31), (25, 33), (25, 34), (25, 41), (26, 27), (27, 28), (27, 29), (27, 30),
  (27, 31), (27, 41), (28, 41), (29, 31), (30, 31), (30, 41), (31, 41), (32, 36),
  (32, 38), (32, 41), (33, 34), (33, 41), (34, 35), (34, 41), (35, 41), (36, 38),
  (36, 39), (36, 41), (37, 38), (38, 39), (38, 40), (38, 41), (40, 41)]
def lastRows : List Chord := [
  (0, 2), (0, 3), (0, 25), (0, 26), (0, 28), (0, 29), (0, 39), (0, 40),
  (0, 41), (1, 2), (1, 3), (1, 4), (1, 6), (1, 8), (1, 10), (1, 15),
  (1, 23), (1, 24), (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (2, 29),
  (2, 32), (2, 33), (2, 35), (2, 36), (2, 38), (2, 40), (2, 41), (3, 10),
  (3, 11), (3, 13), (3, 14), (3, 18), (3, 20), (3, 21), (3, 22), (3, 23),
  (3, 24), (3, 25), (3, 28), (3, 29), (4, 6), (5, 6), (5, 7), (6, 7),
  (6, 8), (6, 9), (6, 10), (7, 9), (7, 10), (8, 10), (9, 10), (10, 12),
  (10, 13), (10, 14), (10, 15), (10, 16), (10, 17), (10, 18), (10, 23), (10, 29),
  (10, 30), (10, 31), (10, 32), (10, 33), (11, 13), (11, 23), (12, 13), (12, 23),
  (13, 23), (14, 18), (15, 23), (16, 17), (16, 18), (17, 18), (17, 19), (17, 29),
  (18, 19), (18, 20), (18, 29), (19, 29), (20, 29), (21, 22), (21, 25), (21, 27),
  (21, 29), (22, 25), (23, 24), (25, 26), (25, 27), (25, 28), (25, 29), (26, 29),
  (27, 29), (29, 31), (29, 32), (29, 34), (29, 35), (29, 37), (29, 38), (29, 39),
  (29, 40), (30, 31), (30, 32), (31, 32), (31, 34), (32, 33), (32, 34), (32, 35),
  (36, 38), (36, 40), (37, 38), (37, 40), (38, 40), (39, 40), (40, 41)]
def goldnerRows : List Chord := [
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 8), (0, 9),
  (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (1, 9), (1, 10), (2, 3),
  (2, 5), (2, 6), (2, 7), (2, 8), (2, 10), (3, 4), (3, 5), (3, 6),
  (7, 8), (7, 9), (7, 10)]

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem normal_free : Free normalRows 4 := checked_free (by decide +kernel)
private theorem last_free : Free lastRows 4 := checked_free (by decide +kernel)
theorem goldner_outer4 : IsOuterKQuasiPlanar (listed 11 goldnerRows) 4 :=
  listed_outer (checked_free (by decide +kernel))

/-- Local ranks 0,1 are the poles; on the closing sector rank 2 is also fixed. -/
def ringSector (width : Nat) (normal last : List Chord) (q i : Nat) :=
  if i+1=q then last.map (liftEdge 3 (width*i-1))
  else normal.map (liftEdge 2 (width*i))

def ringBlocks (width : Nat) (normal last : List Chord) (q : Nat) :=
  (List.range q).map (ringSector width normal last q)

def sector := ringSector 39 normalRows lastRows
def blocks := ringBlocks 39 normalRows lastRows
def bekosRing (q : Nat) := listed (2+39*q) (blocks q).flatten
def Within (i x : Nat) := x < 3 ∨ (2+39*i ≤ x ∧ x ≤ 41+39*i)

/-- The interior of each sector interval is disjoint from every other
sector interval. Width and both local templates may be chosen freely. -/
theorem ring_templates_free (w q : Nat) (hw : 0 < w) (hq : 2 ≤ q)
    (ordinary closing : List Chord) (fo : Free ordinary 4) (fc : Free closing 4)
    (bound : ∀ e ∈ ordinary ++ closing, e.1 < e.2 ∧ e.2 ≤ w+2) :
    Free (ringBlocks w ordinary closing q).flatten 4 := by
  let inside (i x : Nat) := x < 3 ∨ (2+w*i ≤ x ∧ x ≤ 2+w*i+w)
  have bounds {i : Nat} {e : Chord} (he : e ∈ ringSector w ordinary closing q i) :
      e.1 < e.2 ∧ inside i e.1 ∧ inside i e.2 := by
    unfold ringSector at he
    split at he
    · rename_i seam
      have pos : 0 < w*i := Nat.mul_pos hw (by omega)
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      have hh := bound u (List.mem_append_right _ hu)
      refine ⟨(liftLt ..).mpr hh.1,?_,?_⟩ <;> dsimp [inside,liftEdge,liftRank] <;> split <;> omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      have hh := bound u (List.mem_append_left _ hu)
      refine ⟨(liftLt ..).mpr hh.1,?_,?_⟩ <;> dsimp [inside,liftEdge,liftRank] <;> split <;> omega
  have index {e : Chord} (he : e ∈ (ringBlocks w ordinary closing q).flatten) :
      ∃ i, i < q ∧ e ∈ ringSector w ordinary closing q i := by
    obtain ⟨b,hb,he⟩ := List.mem_flatten.mp he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact ⟨i,List.mem_range.mp hi,he⟩
  have sep {i j : Nat} (h : i < j) : w*i+w ≤ w*j := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left w (show i+1 ≤ j from h)
  apply sector_composition (h := 3) (by decide)
  · intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    unfold ringSector
    split
    · exact liftFree _ fc _ _
    · exact liftFree _ fo _ _
  · intro e he hlarge
    obtain ⟨i,hi,hei⟩ := index he
    refine ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,hei,?_⟩
    intro f hf hx
    obtain ⟨j,_,hfj⟩ := index hf
    obtain ⟨helt,ha,hb⟩ := bounds hei
    obtain ⟨hflt,hc,hd⟩ := bounds hfj
    have eq : i = j := by
      dsimp [inside] at ha hb hc hd
      unfold inter Crosses at hx
      have := @sep i j
      have := @sep j i
      omega
    exact eq ▸ hfj

theorem bekos_ring_fixed (q : Nat) (hq : 2 ≤ q) : ¬ HasKCrossing (bekosRing q) Fin.val 4 :=
  listed_fixed (ring_templates_free 39 q (by decide) hq normalRows lastRows normal_free last_free
    (by decide +kernel))

theorem bekos_ring_outer4 (q : Nat) (hq : 2 ≤ q) : IsOuterKQuasiPlanar (bekosRing q) 4 :=
  ⟨Fin.val,naturalOrder _,bekos_ring_fixed q hq⟩

theorem bekos_275_outer4 : IsOuterKQuasiPlanar (bekosRing 7) 4 := bekos_ring_outer4 7 (by decide)

def lo (r : Rank n) (e : Pair n) := min (r e.1) (r e.2)
def hi (r : Rank n) (e : Pair n) := max (r e.1) (r e.2)
def Twist4 (r : Rank n) (a b c d : Pair n) :=
  lo r a < lo r b ∧ lo r b < lo r c ∧ lo r c < lo r d ∧ lo r d < hi r a ∧
  hi r a < hi r b ∧ hi r b < hi r c ∧ hi r c < hi r d

private theorem sorted_four {r : Rank n} {a b c d : Pair n}
    (h : lo r a ≤ lo r b ∧ lo r b ≤ lo r c ∧ lo r c ≤ lo r d) :
    [a,b,c,d].Pairwise (meets r) ↔ Twist4 r a b c d := by
  have form (u v : Pair n) : meets r u v ↔
      (lo r u < lo r v ∧ lo r v < hi r u ∧ hi r u < hi r v) ∨
      (lo r v < lo r u ∧ lo r u < hi r v ∧ hi r v < hi r u) := Iff.rfl
  simp [List.pairwise_cons,form,Twist4]
  omega

private theorem length_four {xs : List α} (h : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => simp at h
    | cons b xs =>
      cases xs with
      | nil => simp at h
      | cons c xs =>
        cases xs with
        | nil => simp at h
        | cons d xs =>
          cases xs with
          | nil => exact ⟨_,_,_,_,rfl⟩
          | cons => simp at h

theorem four_iff_twist {G : Graph n} {r : Rank n} : HasKCrossing G r 4 ↔
    ∃ a b c d, Edge G a ∧ Edge G b ∧ Edge G c ∧ Edge G d ∧ Twist4 r a b c d := by
  constructor
  · rintro ⟨xs,hl,he,hp⟩
    let le (a b : Pair n) := decide (lo r a ≤ lo r b)
    let ys := xs.mergeSort le
    have perm : ys.Perm xs := List.mergeSort_perm ..
    have len : ys.length = 4 := perm.length_eq.trans hl
    have edges (e) (h : e ∈ ys) := he e (perm.mem_iff.mp h)
    have pw := perm.symm.pairwise hp (fun h => h.elim Or.inr Or.inl)
    have sorted : ys.Pairwise (fun a b => lo r a ≤ lo r b) := by
      have h := List.pairwise_mergeSort (le := le)
        (by simp [le]; omega) (by simp [le]; omega) xs
      exact h.imp (fun h => of_decide_eq_true h)
    obtain ⟨a,b,c,d,hy⟩ := length_four len
    rw [hy] at edges pw sorted
    refine ⟨a,b,c,d,edges _ (by simp),edges _ (by simp),edges _ (by simp),edges _ (by simp),?_⟩
    apply (sorted_four ?_).mp pw
    simp [List.pairwise_cons] at sorted
    grind
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,tw⟩
    refine ⟨[a,b,c,d],rfl,by simpa using And.intro ha ⟨hb,hc,hd⟩,?_⟩
    apply (sorted_four ?_).mpr tw
    unfold Twist4 at tw
    omega

def complete (n : Nat) : Graph n := ⟨fun _ _ => true⟩

theorem not_outer4_K8 : ¬ IsOuterKQuasiPlanar (complete 8) 4 := by
  rintro ⟨r,hr,hn⟩
  apply hn
  apply four_iff_twist.mpr
  let v (i : Fin 8) := Classical.choose (hr.2.2 i)
  have hv (i : Fin 8) : r (v i) = i.val := Classical.choose_spec (hr.2.2 i)
  let chord (i j : Fin 8) : Pair 8 := if v i < v j then (v i,v j) else (v j,v i)
  have ok (i j : Fin 8) (h : i < j) : Edge (complete 8) (chord i j) ∧
      lo r (chord i j) = i.val ∧ hi r (chord i j) = j.val := by
    have neq : v i ≠ v j := by
      intro eq
      have := congrArg r eq
      rw [hv,hv] at this
      omega
    dsimp [chord]; split <;> simp [Edge,complete,lo,hi,hv] <;> omega
  have h₀ := ok 0 4 (by decide)
  have h₁ := ok 1 5 (by decide)
  have h₂ := ok 2 6 (by decide)
  have h₃ := ok 3 7 (by decide)
  exact ⟨_,_,_,_,h₀.1,h₁.1,h₂.1,h₃.1,by
    simp only [Twist4,h₀.2.1,h₀.2.2,h₁.2.1,h₁.2.2,h₂.2.1,h₂.2.2,h₃.2.1,h₃.2.2]
    decide⟩

private def labels : List Nat := (
  "02222222203111111301313000000103011003300210031213223233331000232333033330220203012200033220003220130113010101131100000" ++
  "22222222233111111101313000000103011003300210331213223333321000232333033330220203010200023220003330100111110000010000210" ++
  "22222222211333333103313000000302011003300230123231222211123002213111011110220201033200012220002220010333130000030300330" ++
  "22222222213111111303333000000102011003200210332213333333322000132333033330220203002200033330003220130111110000010000110" ++
  "22222222233111111301333000000103011003200210331213322233321000232333033330220203000200023330003330120011100000030000210" ++
  "22222222233111111303311000000102011003300210031213333333331000232333033330220203000200023330003330120101110000000000110" ++
  "02111223003333311100000000000002111222222222301032221300220002303333130332302030020000000000023331012222102010223301000").toList.map (fun c => c.toNat - 48)
private def page (c : Nat) : List Chord :=
  ((((blocks 7).flatten.zip labels).filter fun p => p.2 == c).map Prod.fst)
private theorem smallCore (r : Pair 275 → Nat)
    (h : ∀ e, Edge (bekosRing 7) e → r e < 3)
    (diff : ∀ e f, Edge (bekosRing 7) e → Edge (bekosRing 7) f → meets Fin.val e f → r e ≠ r f) : False := by
  let e0 : Pair 275 := (217, 220)
  have h0 : Edge (bekosRing 7) e0 := by unfold Edge; exact ⟨by decide,by decide⟩
  have b0 := h _ h0
  let e1 : Pair 275 := (215, 220)
  have h1 : Edge (bekosRing 7) e1 := by unfold Edge; exact ⟨by decide,by decide⟩
  have b1 := h _ h1
  let e2 : Pair 275 := (204, 216)
  have h2 : Edge (bekosRing 7) e2 := by unfold Edge; exact ⟨by decide,by decide⟩
  have b2 := h _ h2
  let e3 : Pair 275 := (216, 219)
  have h3 : Edge (bekosRing 7) e3 := by unfold Edge; exact ⟨by decide,by decide⟩
  have b3 := h _ h3
  let e4 : Pair 275 := (212, 219)
  have h4 : Edge (bekosRing 7) e4 := by unfold Edge; exact ⟨by decide,by decide⟩
  have b4 := h _ h4
  let e5 : Pair 275 := (218, 229)
  have h5 : Edge (bekosRing 7) e5 := by unfold Edge; exact ⟨by decide,by decide⟩
  have b5 := h _ h5
  let e6 : Pair 275 := (215, 218)
  have h6 : Edge (bekosRing 7) e6 := by unfold Edge; exact ⟨by decide,by decide⟩
  have b6 := h _ h6
  have d21 := diff _ _ h2 h1 (by decide)
  have d30 := diff _ _ h3 h0 (by decide)
  have d40 := diff _ _ h4 h0 (by decide)
  have d41 := diff _ _ h4 h1 (by decide)
  have d42 := diff _ _ h4 h2 (by decide)
  have d50 := diff _ _ h5 h0 (by decide)
  have d51 := diff _ _ h5 h1 (by decide)
  have d53 := diff _ _ h5 h3 (by decide)
  have d54 := diff _ _ h5 h4 (by decide)
  have d60 := diff _ _ h6 h0 (by decide)
  have d62 := diff _ _ h6 h2 (by decide)
  have d63 := diff _ _ h6 h3 (by decide)
  omega

theorem bekos_layout_not_three_pages : ¬ BookAt (bekosRing 7) Fin.val 3 := by
  rintro ⟨r,h,diff⟩
  exact smallCore r h diff

private theorem page_cover (e : Pair 275) (he : Edge (bekosRing 7) e) :
    ∃ c : Fin 4, (e.1.val,e.2.val) ∈ page c.val := by
  have hem : (e.1.val,e.2.val) ∈ (blocks 7).flatten := of_decide_eq_true he.2
  have eq := List.map_fst_zip (l₁ := (blocks 7).flatten) (l₂ := labels) (by decide)
  rw [← eq] at hem
  obtain ⟨⟨f,c⟩,hm,eqf⟩ := List.mem_map.mp hem
  have allSmall : labels.all (fun x => decide (x < 4)) = true := by decide +kernel
  have hc : c < 4 := of_decide_eq_true (List.all_eq_true.mp allSmall c (List.of_mem_zip hm).2)
  exact ⟨⟨c,hc⟩,List.mem_map.mpr ⟨(f,c),List.mem_filter.mpr ⟨hm,by simp⟩,eqf⟩⟩

private def pageCheck : List Chord → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !decide (inter x y)) && pageCheck xs

private theorem pageCheck_sound {xs} (h : pageCheck xs = true) :
    xs.Pairwise (fun e f => ¬ inter e f) := by
  induction xs with
  | nil => constructor
  | cons e xs ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (fun f hf => by simpa using List.all_eq_true.mp ha f hf) (ih hb)

private theorem pages_disjoint (c : Fin 4) :
    (page c.val).Pairwise (fun e f => ¬ inter e f) := by
  have finite : ∀ i : Fin 4, pageCheck (page i.val) = true := by decide +kernel
  exact pageCheck_sound (finite c)

theorem bekos_layout_four_pages : BookAt (bekosRing 7) Fin.val 4 := by
  classical
  let col (e : Pair 275) := if h : Edge (bekosRing 7) e then (page_cover e h).choose else (0 : Fin 4)
  have mem (e) (h : Edge (bekosRing 7) e) : (e.1.val,e.2.val) ∈ page (col e).val := by
    simpa [col,h] using (page_cover e h).choose_spec
  refine ⟨fun e => (col e).val,fun e _ => (col e).isLt,?_⟩
  intro e f he hf hx eq
  have m := mem f hf
  change (col e).val = (col f).val at eq
  rw [← eq] at m
  have pw := pages_disjoint (col e)
  have all := List.Pairwise.forall_of_forall_of_flip (R := fun a b => ¬ inter a b)
    (l := page (col e).val) (fun a _ hx => by unfold inter Crosses at hx; omega) pw
    (pw.imp (fun h hx => h (hx.elim Or.inr Or.inl)))
  exact all (mem e he) m hx

def tetra2Rows : List Chord := [
  (0, 1), (0, 9), (0, 13), (0, 17), (0, 18), (0, 19), (1, 2), (1, 3),
  (1, 4), (1, 5), (1, 7), (1, 9), (1, 10), (1, 12), (1, 13), (1, 17),
  (1, 18), (2, 3), (2, 10), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9),
  (3, 10), (3, 13), (3, 14), (3, 15), (3, 16), (4, 7), (4, 13), (5, 7),
  (6, 9), (6, 10), (7, 8), (7, 13), (8, 13), (9, 10), (9, 11), (9, 12),
  (9, 13), (9, 14), (9, 16), (9, 17), (9, 19), (10, 12), (11, 13), (11, 14),
  (13, 14), (13, 15), (13, 18), (13, 19), (14, 15), (14, 16)]
theorem tetra2_outer4 : IsOuterKQuasiPlanar (listed 20 tetra2Rows) 4 :=
  listed_outer (checked_free (by decide +kernel))
def icosaRows : List Chord := [
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 11), (0, 23), (0, 26), (0, 28),
  (0, 29), (0, 31), (1, 3), (1, 11), (1, 16), (1, 18), (1, 19), (1, 26),
  (1, 27), (1, 29), (1, 30), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8),
  (2, 11), (2, 15), (2, 23), (2, 31), (3, 11), (4, 23), (5, 8), (5, 23),
  (6, 8), (6, 15), (7, 11), (7, 15), (8, 9), (8, 10), (8, 14), (8, 15),
  (8, 21), (8, 22), (8, 23), (9, 14), (9, 21), (10, 14), (10, 15), (11, 12),
  (11, 15), (11, 27), (11, 30), (11, 31), (12, 15), (12, 27), (13, 14), (13, 15),
  (13, 27), (14, 15), (14, 17), (14, 19), (14, 20), (14, 21), (14, 27), (15, 27),
  (16, 19), (16, 27), (17, 19), (17, 27), (18, 19), (18, 26), (19, 20), (19, 21),
  (19, 24), (19, 26), (19, 27), (20, 21), (21, 22), (21, 23), (21, 24), (21, 25),
  (21, 26), (22, 23), (23, 25), (23, 26), (23, 28), (24, 26), (25, 26), (26, 28),
  (26, 29), (27, 30)]
theorem icosa_outer4 : IsOuterKQuasiPlanar (listed 32 icosaRows) 4 :=
  listed_outer (checked_free (by decide +kernel))
def open2Rows : List Chord := [
  (0, 1), (0, 10), (0, 30), (0, 36), (0, 38), (0, 39), (0, 40), (0, 41),
  (1, 30), (1, 39), (2, 4), (2, 12), (2, 39), (3, 4), (3, 10), (3, 39),
  (4, 6), (4, 8), (4, 9), (4, 10), (4, 12), (4, 39), (5, 7), (5, 12),
  (5, 16), (5, 20), (5, 24), (5, 26), (5, 29), (5, 30), (5, 37), (5, 39),
  (6, 9), (6, 10), (7, 12), (7, 16), (8, 9), (8, 12), (9, 10), (9, 12),
  (10, 11), (10, 12), (10, 13), (10, 14), (10, 15), (10, 30), (10, 31), (10, 33),
  (10, 34), (10, 35), (10, 36), (10, 37), (10, 39), (10, 40), (10, 41), (11, 12),
  (11, 15), (12, 15), (12, 16), (12, 18), (12, 19), (12, 22), (12, 37), (12, 39),
  (13, 14), (13, 15), (14, 15), (14, 17), (14, 37), (15, 17), (15, 22), (15, 37),
  (16, 18), (16, 19), (16, 20), (16, 21), (16, 37), (17, 37), (18, 19), (18, 21),
  (18, 37), (20, 37), (21, 37), (22, 37), (23, 24), (23, 25), (23, 30), (24, 25),
  (24, 26), (24, 27), (24, 29), (24, 30), (24, 37), (25, 27), (25, 30), (25, 37),
  (26, 30), (27, 37), (28, 30), (28, 31), (28, 37), (29, 37), (30, 31), (30, 35),
  (30, 36), (30, 37), (30, 38), (30, 39), (31, 32), (31, 33), (31, 34), (31, 35),
  (31, 37), (32, 34), (32, 37), (33, 34), (34, 37), (36, 38), (36, 40), (39, 41)]
theorem open2_outer4 : IsOuterKQuasiPlanar (listed 42 open2Rows) 4 :=
  listed_outer (checked_free (by decide +kernel))

theorem bekos_layout_has_triangle : HasKCrossing (bekosRing 7) Fin.val 3 := by
  refine ⟨[(48,60),(56,64),(59,73)],rfl,?_,by decide⟩
  simp
  exact ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩

/-- All four statements concern the very same circular order. -/
theorem bekos_275_layout :
    HasKCrossing (bekosRing 7) Fin.val 3 ∧ ¬ HasKCrossing (bekosRing 7) Fin.val 4 ∧
    BookAt (bekosRing 7) Fin.val 4 ∧ ¬ BookAt (bekosRing 7) Fin.val 3 := by
  refine ⟨bekos_layout_has_triangle,?_,bekos_layout_four_pages,bekos_layout_not_three_pages⟩
  exact bekos_ring_fixed 7 (by decide)

theorem shift_isOrder {r : Rank n} (hr : IsOrder r) (ht : t ≤ n) :
    IsOrder (fun v => cut n t (r v)) := by
  refine ⟨fun v => ?_,?_,?_⟩
  · have := hr.1 v
    dsimp [cut]; split <;> omega
  · intro a b eq
    apply hr.2.1
    have := hr.1 a
    have := hr.1 b
    dsimp [cut] at eq
    split at eq <;> split at eq <;> omega
  · intro j
    let z : Fin n := ⟨if j.val < n-t then j.val+t else j.val-(n-t), by split <;> omega⟩
    obtain ⟨v,hv⟩ := hr.2.2 z
    refine ⟨v,?_⟩
    simp only [cut,hv,z]
    split <;> split <;> omega

theorem reverse_isOrder {r : Rank n} (hr : IsOrder r) :
    IsOrder (fun v => n-1-r v) := by
  refine ⟨fun v => by dsimp; have := hr.1 v; omega,?_,?_⟩
  · intro a b eq
    apply hr.2.1
    have := hr.1 a
    have := hr.1 b
    dsimp at eq
    omega
  · intro j
    obtain ⟨v,hv⟩ := hr.2.2 ⟨n-1-j.val,by omega⟩
    exact ⟨v,by dsimp at hv ⊢; omega⟩

private theorem compress (s : Rank m) (inj : Function.Injective s) :
    ∃ t : Rank m, IsOrder t ∧ ∀ a b, t a < t b ↔ s a < s b := by
  let le (a b : Fin m) := decide (s a ≤ s b)
  let vs := (List.finRange m).mergeSort le
  have perm : vs.Perm (List.finRange m) := List.mergeSort_perm ..
  have len : vs.length = m := by simpa using perm.length_eq
  have nd := perm.symm.nodup_iff.mp (List.nodup_finRange m)
  have bound (v : Fin m) : vs.idxOf v < vs.length :=
    List.idxOf_lt_length_of_mem (perm.mem_iff.mpr (List.mem_finRange v))
  have eqv (v : Fin m) := List.getElem_idxOf (bound v)
  have inj' : Function.Injective vs.idxOf := by
    intro a b hab
    rw [← eqv a,← eqv b]
    congr
  refine ⟨vs.idxOf,⟨fun v => by simpa only [len] using bound v,inj',?_⟩,?_⟩
  · intro j
    have hj : j.val < vs.length := by omega
    exact ⟨vs[j.val],nd.idxOf_getElem _ hj⟩
  · have pw := List.pairwise_mergeSort (le := le)
        (by simp [le]; omega) (by simp [le]; omega) (List.finRange m)
    have mono (a b : Fin m) (h : vs.idxOf a < vs.idxOf b) : s a < s b := by
      have hab := List.pairwise_iff_getElem.mp pw _ _ (bound a) (bound b) h
      change decide (s (vs[vs.idxOf a]'(bound a)) ≤ s (vs[vs.idxOf b]'(bound b))) = true at hab
      simp only [eqv,decide_eq_true_eq] at hab
      have hne : s a ≠ s b := fun e => (Nat.ne_of_lt h) (congrArg vs.idxOf (inj e))
      omega
    intro a b
    change vs.idxOf a < vs.idxOf b ↔ _
    refine ⟨mono a b,?_⟩
    intro h
    by_cases hba : vs.idxOf b < vs.idxOf a
    · have := mono b a hba
      omega
    · have neq : vs.idxOf a ≠ vs.idxOf b := fun eq => (Nat.ne_of_lt h) (congrArg s (inj' eq))
      omega

def imageEdge (v : Fin m → Fin n) (e : Pair m) : Pair n :=
  if v e.1 < v e.2 then (v e.1,v e.2) else (v e.2,v e.1)

/-- An arbitrary vertex injection, including deletions and relabellings.
The large graph stores edges in vertex-label order. -/
theorem outer_of_subgraph_embedding {G : Graph n} {H : Graph m} (v : Fin m → Fin n)
    (inj : Function.Injective v)
    (edges : ∀ e, Edge H e → Edge G (imageEdge v e))
    (outer : IsOuterKQuasiPlanar G k) : IsOuterKQuasiPlanar H k := by
  obtain ⟨r,hr,hn⟩ := outer
  let s (a : Fin m) := r (v a)
  obtain ⟨t,ht,order⟩ := compress s (fun _ _ h => inj (hr.2.1 h))
  refine ⟨t,ht,?_⟩
  rintro ⟨xs,hl,he,hp⟩
  let lift := imageEdge v
  apply hn
  refine ⟨xs.map lift,by simpa using hl,?_,List.pairwise_map.mpr ?_⟩
  · intro f hf
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hf
    exact edges _ (he _ hem)
  · apply hp.imp
    intro e f hx
    have preserve (a b c d : Fin m) : Crosses (t a) (t b) (t c) (t d) →
        Crosses (s a) (s b) (s c) (s d) := by
      intro hab
      have cmp (x y : Fin m) : s x ≤ s y ↔ t x ≤ t y := by have := order y x; omega
      unfold Crosses at hab ⊢
      simp only [Nat.min_def,Nat.max_def,cmp] at hab ⊢
      by_cases h : t a ≤ t b <;> by_cases j : t c ≤ t d <;>
        simpa only [h,j,ite_true,ite_false,order] using hab
    have cr := preserve _ _ _ _ hx
    dsimp [meets,lift,imageEdge]
    split <;> split <;> dsimp [s] at cr ⊢ <;> unfold Crosses at * <;> omega

#print axioms outer_of_subgraph_embedding
#print axioms book_implies_outer_quasiplanar
#print axioms outer_quasiplanar_mono_subgraph
#print axioms outer_quasiplanar_shift_inv
#print axioms outer_quasiplanar_rev_inv
#print axioms outer_quasiplanar_of_small
#print axioms checked_free
#print axioms sector_composition
#print axioms goldner_outer4
#print axioms bekos_ring_fixed
#print axioms bekos_ring_outer4
#print axioms bekos_275_outer4
#print axioms four_iff_twist
#print axioms not_outer4_K8
#print axioms bekos_layout_not_three_pages
#print axioms bekos_layout_four_pages
#print axioms tetra2_outer4
#print axioms icosa_outer4
#print axioms open2_outer4
#print axioms bekos_layout_has_triangle
#print axioms bekos_275_layout
#print axioms shift_isOrder
#print axioms reverse_isOrder


/-- Chords short on either circular arc cannot participate in a four-twist. -/
def ShortAt (n : Nat) (e : Chord) : Prop :=
  e.2 < e.1 + 4 ∨ n + e.1 < e.2 + 4

instance (n : Nat) (e : Chord) : Decidable (ShortAt n e) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem add_short_rows {n : Nat} {rows extra : List Chord}
    (base : ¬ HasKCrossing (listed n rows) Fin.val 4)
    (short : ∀ e ∈ extra, ShortAt n e) :
    ¬ HasKCrossing (listed n (rows ++ extra)) Fin.val 4 := by
  intro bad
  obtain ⟨a,b,c,d,ha,hb,hc,hd,tw⟩ := four_iff_twist.mp bad
  have keep (e : Pair n) (he : Edge (listed n (rows ++ extra)) e)
      (h : ¬ ShortAt n (e.1.val,e.2.val)) : Edge (listed n rows) e := by
    have mem := of_decide_eq_true he.2
    exact ⟨he.1,decide_eq_true (List.mem_append.mp mem |>.resolve_right (fun hx => h (short _ hx)))⟩
  have clean (e : Pair n) (he : e.1 < e.2) :
      lo Fin.val e = e.1.val ∧ hi Fin.val e = e.2.val :=
    ⟨Nat.min_eq_left (Nat.le_of_lt he),Nat.max_eq_right (Nat.le_of_lt he)⟩
  apply base
  apply four_iff_twist.mpr
  refine ⟨a,b,c,d,keep _ ha ?_,keep _ hb ?_,keep _ hc ?_,keep _ hd ?_,tw⟩ <;>
    unfold Twist4 at tw <;>
    simp only [(clean a ha.1).1,(clean a ha.1).2,(clean b hb.1).1,(clean b hb.1).2,
      (clean c hc.1).1,(clean c hc.1).2,(clean d hd.1).1,(clean d hd.1).2] at tw <;>
    have := d.2.isLt <;> unfold ShortAt <;> dsimp <;> omega

/-- Add one new vertex at gap g, joined to old ranks a and b. -/
def spoke (g u : Nat) : Chord :=
  let v := liftRank g 1 u
  (min g v, max g v)

def triangleSplice (rows : List Chord) (g a b : Nat) :=
  rows.map (liftEdge g 1) ++ [spoke g a, spoke g b]

/-- On at most eleven old vertices one can always choose a gap making both
new edges short. The old vertices can be any distance apart. -/
theorem small_splice_extends {n : Nat} (hn : n ≤ 11) (a b : Fin n)
    (rows : List Chord) (hf : Free rows 4) :
    ∃ g ≤ n, ¬ HasKCrossing (listed (n+1) (triangleSplice rows g a.val b.val)) Fin.val 4 := by
  have gaps : ∀ m : Fin 12, ∀ u v : Fin m.val, ∃ g : Fin (m.val+1),
      ShortAt (m.val+1) (spoke g.val u.val) ∧ ShortAt (m.val+1) (spoke g.val v.val) := by
    decide +kernel
  obtain ⟨g,h₁,h₂⟩ := gaps ⟨n,by omega⟩ a b
  exact ⟨g.val,Nat.le_of_lt_succ g.isLt,add_short_rows
    (listed_fixed (liftFree rows hf g.val 1)) (by simpa using And.intro h₁ h₂)⟩

/-- Three disjoint 4-cycles of step three modulo twelve, and one diagonal. -/
def lockRows : List Chord := [(0,3),(1,4),(2,5),(3,6),(4,7),(5,8),(6,9),
  (7,10),(8,11),(0,9),(1,10),(2,11),(0,6)]

def lockExtension := listed 13 (lockRows ++ [(0,12),(6,12)])

theorem lock_parent_fixed : ¬ HasKCrossing (listed 12 lockRows) Fin.val 4 :=
  listed_fixed (checked_free (by decide +kernel))

def lockRank (gap : Fin 13) (v : Fin 13) :=
  if v.val = 12 then gap.val else liftRank gap.val 1 v.val

theorem lock_gap_isOrder (gap : Fin 13) : IsOrder (lockRank gap) := by
  have all : ∀ g : Fin 13, (∀ v, lockRank g v < 13) ∧
      (∀ u v, lockRank g u = lockRank g v → u = v) ∧
      (∀ j : Fin 13, ∃ v, lockRank g v = j.val) := by decide +kernel
  exact all gap

local instance {G : SimpleGraph n} (e : Pair n) : Decidable (Edge G e) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def lockWitness (g : Fin 13) : List (Pair 13) :=
  let cycleEdge (i : Nat) : Pair 13 :=
    let a : Fin 13 := ⟨i % 12,by omega⟩
    let b : Fin 13 := ⟨(i+3) % 12,by omega⟩
    (min a b,max a b)
  [cycleEdge (g.val+9), cycleEdge (g.val+10), cycleEdge (g.val+11),
   (if 4 ≤ g.val ∧ g.val ≤ 9 then 0 else 6,12)]

theorem lock_every_gap_fails (gap : Fin 13) : HasKCrossing lockExtension (lockRank gap) 4 := by
  have cert : ∀ g : Fin 13, (lockWitness g).length = 4 ∧
      ((lockWitness g).all (fun e => decide (Edge lockExtension e)) = true) ∧
      (lockWitness g).Pairwise (meets (lockRank g)) := by decide +kernel
  obtain ⟨hl,he,hp⟩ := cert gap
  exact ⟨lockWitness gap,hl,fun e h => of_decide_eq_true (List.all_eq_true.mp he e h),hp⟩

private def unlockedRank (v : Fin 13) : Nat :=
  #[0,5,9,1,6,10,2,7,11,3,8,12,4][v.val]!

theorem lock_reordered_two_pages : HasBookEmbedding lockExtension 2 := by
  let page (e : Pair 13) : Nat := if e = (6,12) then 1 else 0
  refine ⟨unlockedRank,⟨?_,?_,?_⟩,page,?_,?_⟩
  · decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · dsimp [page]; intros; split <;> decide
  · have check : ∀ a b c d : Fin 13, Edge lockExtension (a,b) → Edge lockExtension (c,d) →
        meets unlockedRank (a,b) (c,d) → page (a,b) ≠ page (c,d) := by
      dsimp [page]
      decide +kernel
    exact fun (a,b) (c,d) => check a b c d

#print axioms add_short_rows
#print axioms small_splice_extends
#print axioms lock_parent_fixed
#print axioms lock_gap_isOrder
#print axioms lock_every_gap_fails
#print axioms lock_reordered_two_pages

end OuterFourQuasiPlanar
