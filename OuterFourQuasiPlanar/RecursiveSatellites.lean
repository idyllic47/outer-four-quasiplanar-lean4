import OuterFourQuasiPlanar.SatelliteRing

namespace OuterFourQuasiPlanar.Recursive
open GraphBase (Crosses)

/-- Chords are stored with the smaller endpoint first. -/
private def alt (e f : Chord) :=
  (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨
  (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

private theorem alt_iff {e f : Chord} (he : e.1 ≤ e.2) (hf : f.1 ≤ f.2) :
    alt e f ↔ inter e f := by
  simp [alt, inter, Crosses, Nat.min_eq_left he, Nat.max_eq_right he,
    Nat.min_eq_left hf, Nat.max_eq_right hf]

private def Safe (E : Chord → Prop) :=
  ∀ xs : List Chord, xs.length = 4 → (∀ e ∈ xs, E e) → xs.Pairwise alt → False

private theorem simulate {E F : Chord → Prop} (h : Safe F)
    (R : Chord → Chord → Prop)
    (cover : ∀ e, E e → ∃ f, F f ∧ R e f)
    (cross : ∀ e f a b, R e a → R f b → alt e f → alt a b) : Safe E := by
  intro xs hl he hp
  classical
  let rep (e : Chord) := if h : E e then (cover e h).choose else e
  have spec (e) (hh : E e) : F (rep e) ∧ R e (rep e) := by
    simpa [rep,hh] using (cover e hh).choose_spec
  apply h (xs.map rep) (by simpa using hl)
  · intro f hf
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hf
    exact (spec e (he e hem)).1
  · exact List.pairwise_map.mpr (hp.imp_of_mem fun ha hb hx =>
      cross _ _ _ _ (spec _ (he _ ha)).2 (spec _ (he _ hb)).2 hx)

private def remap (r : Nat → Nat) (e : Chord) : Chord := (r e.1, r e.2)
private def Inc (r : Nat → Nat) := ∀ ⦃i j⦄, i < j → r i < r j

private theorem mapped {E : Chord → Prop} (h : Safe E) {r : Nat → Nat} (hr : Inc r) :
    Safe (fun e => ∃ f, E f ∧ e = remap r f) := by
  apply simulate h (fun e f => e = remap r f) (fun _ he => he)
  intro e f a b ha hb hx
  have back {i j} (hij : r i < r j) : i < j := by
    by_cases hji : j < i
    · have := hr hji; omega
    · by_cases eq : i = j
      · simp [eq] at hij
      · omega
  subst e; subst f
  exact hx.elim (fun ⟨h₁,h₂,h₃⟩ => Or.inl ⟨back h₁,back h₂,back h₃⟩)
    (fun ⟨h₁,h₂,h₃⟩ => Or.inr ⟨back h₁,back h₂,back h₃⟩)

private theorem symmAlt {e f} (h : alt e f) : alt f e := h.elim Or.inr Or.inl

private theorem adjacent {xs : List Chord} (hp : xs.Pairwise alt)
    {e f} (he : e ∈ xs) (hf : f ∈ xs) : e = f ∨ alt e f :=
  List.Pairwise.forall_of_forall_of_flip (R := fun a b => a = b ∨ alt a b)
    (fun _ _ => Or.inl rfl) (hp.imp fun h => Or.inr h)
    (hp.imp fun h => Or.inr (symmAlt h)) he hf

/-- Glue an interval of private vertices to two poles on its right.
The exterior test replaces all attaching edges by two mutually crossing spokes. -/
private theorem interval_glue {outer inner : Chord → Prop} {l h u v : Nat}
    (hu : h < u) (hv : u < v)
    (oldEnds : ∀ e, outer e → (e.1 < l ∨ h < e.1) ∧ (e.2 < l ∨ h < e.2))
    (newEnds : ∀ e, inner e →
      (l ≤ e.1 ∧ e.1 ≤ h ∧ l ≤ e.2 ∧ e.2 ≤ h) ∨
      (l ≤ e.1 ∧ e.1 ≤ h ∧ (e.2 = u ∨ e.2 = v)))
    (hi : Safe inner)
    (test : Safe (fun e => outer e ∨ e = (l,u) ∨ e = (h,v))) :
    Safe (fun e => outer e ∨ inner e) := by
  intro xs hl he hp
  by_cases hidden : ∃ e ∈ xs, l ≤ e.1 ∧ e.1 ≤ h ∧ l ≤ e.2 ∧ e.2 ≤ h
  · obtain ⟨e,hem,ha,hb,hc,hd⟩ := hidden
    apply hi xs hl _ hp
    intro f hf
    rcases he f hf with ho|hn
    · obtain ⟨h₁,h₂⟩ := oldEnds f ho
      rcases adjacent hp hem hf with eq|hx
      · subst f; omega
      · unfold alt at hx; omega
    · exact hn
  · let R (e a : Chord) := (((e.1 < l ∨ h < e.1) ∧ (e.2 < l ∨ h < e.2)) ∧ a = e) ∨
        (l ≤ e.1 ∧ e.1 ≤ h ∧ ((e.2 = u ∧ a = (l,u)) ∨ (e.2 = v ∧ a = (h,v))))
    apply simulate test R (E := fun e => e ∈ xs) ?_ ?_ xs hl (fun _ hh => hh) hp
    · intro e hem
      rcases he e hem with ho|hn
      · exact ⟨e,Or.inl ho, Or.inl ⟨oldEnds e ho,rfl⟩⟩
      · rcases newEnds e hn with hh|⟨ha,hb,eq|eq⟩
        · exact False.elim (hidden ⟨e,hem,hh⟩)
        · exact ⟨_,Or.inr (Or.inl rfl),Or.inr ⟨ha,hb,Or.inl ⟨eq,rfl⟩⟩⟩
        · exact ⟨_,Or.inr (Or.inr rfl),Or.inr ⟨ha,hb,Or.inr ⟨eq,rfl⟩⟩⟩
    · intro e f a b ha hb hx
      rcases ha with ⟨eo,rfl⟩|⟨ea,eb,⟨ec,rfl⟩|⟨ec,rfl⟩⟩ <;>
        rcases hb with ⟨fo,rfl⟩|⟨fa,fb,⟨fc,rfl⟩|⟨fc,rfl⟩⟩ <;>
        simp only [alt] at hx ⊢ <;> omega


/-- Each private chord either stays in the interval or goes from it to one
of the two poles. Shared pole-to-pole edges belong to the exterior. -/
def IntervalChild (l h u v : Nat) (rows : List Chord) : Prop :=
  (∀ e ∈ rows, e.1 ≤ e.2) ∧ Free rows 4 ∧ ∀ e ∈ rows,
    (l ≤ e.1 ∧ e.1 ≤ h ∧ l ≤ e.2 ∧ e.2 ≤ h) ∨
    (l ≤ e.1 ∧ e.1 ≤ h ∧ (e.2 = u ∨ e.2 = v))

/-- Exact fixed-interval criterion, quantifying over every admissible child. -/
theorem all_interval_children_iff (old : List Chord) (l h u v : Nat)
    (lh : l ≤ h) (hu : h < u) (uv : u < v)
    (ordered : ∀ e ∈ old, e.1 ≤ e.2)
    (outside : ∀ e ∈ old, (e.1 < l ∨ h < e.1) ∧ (e.2 < l ∨ h < e.2)) :
    (∀ child, IntervalChild l h u v child → Free (old ++ child) 4) ↔
    Free (old ++ [(l,u),(h,v)]) 4 := by
  constructor
  · intro all
    apply all
    refine ⟨?_,?_,?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl <;> dsimp <;> omega
    · intro xs hl hs hp
      have nd : xs.Nodup := hp.imp (by
        intro a b hx eq; subst b; unfold inter Crosses at hx; omega)
      have bound := nd.length_le_of_subset hs
      simp [hl] at bound
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl <;> right <;> dsimp <;> omega
  · intro test child ⟨co,cf,ends⟩ xs hl hs hp
    have orderedAll (e) (hh : e ∈ xs) : e.1 ≤ e.2 := by
      rcases List.mem_append.mp (hs hh) with ho|hc
      · exact ordered e ho
      · exact co e hc
    apply interval_glue hu uv outside ends (inner := (· ∈ child)) ?_ ?_ xs hl
      (fun _ hh => List.mem_append.mp (hs hh))
      (hp.imp_of_mem fun ha hb hx => (alt_iff (orderedAll _ ha) (orderedAll _ hb)).mpr hx)
    · intro ys hy hm hq
      exact cf ys hy (fun {_} => hm _) (hq.imp_of_mem fun ha hb hx =>
        (alt_iff (co _ (hm _ ha)) (co _ (hm _ hb))).mp hx)
    · intro ys hy hm hq
      have mem (e) (he : e ∈ ys) : e ∈ old ++ [(l,u),(h,v)] := by
        simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] using hm e he
      have ord (e) (he : e ∈ ys) : e.1 ≤ e.2 := by
        rcases hm e he with ho|rfl|rfl
        · exact ordered e ho
        all_goals dsimp; omega
      exact test ys hy (fun {_} => mem _) (hq.imp_of_mem fun ha hb hx =>
        (alt_iff (ord _ ha) (ord _ hb)).mp hx)

/-- Private positions precede the two poles. The shared pole edge is stored once,
at the top level. -/
private structure Layout where
  width : Nat
  room : 2 ≤ width
  rows : List Chord
  bounds : ∀ e ∈ rows, e.1 < width ∧ e.1 < e.2 ∧ e.2 ≤ width+1
  safe : Safe (· ∈ rows)

private def rotate (x : Nat) := if x < 2 then x+40 else x-2
private def base := normalRows.map fun e =>
  (min (rotate e.1) (rotate e.2), max (rotate e.1) (rotate e.2))
private def shell := base.map (liftEdge 7 2)
private def proxy := shell ++ [(7,10),(8,25)]

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem fromFree {rows : List Chord} (h : Free rows 4)
    (ordered : ∀ e ∈ rows, e.1 ≤ e.2) : Safe (· ∈ rows) :=
  fun xs hl he hp => h xs hl he (hp.imp_of_mem fun ha hb hx =>
    (alt_iff (ordered _ (he _ ha)) (ordered _ (he _ hb))).mp hx)

private theorem shellSpec (e : Chord) (he : e ∈ shell) :
    e.1 < 42 ∧ e.1 < e.2 ∧ e.2 ≤ 43 ∧
    (e.1 < 7 ∨ 8 < e.1) ∧ (e.2 < 7 ∨ 8 < e.2) := by
  have h : shell.all (fun p => decide (p.1 < 42 ∧ p.1 < p.2 ∧ p.2 ≤ 43 ∧
    (p.1 < 7 ∨ 8 < p.1) ∧ (p.2 < 7 ∨ 8 < p.2))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

private theorem proxySafe : Safe (· ∈ proxy) := by
  apply fromFree (checked_free (by decide +kernel))
  intro e he
  have h : proxy.all (fun p => decide (p.1 ≤ p.2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

private def bare : Layout where
  width := 40
  room := by decide
  rows := base
  bounds := by
    have h : base.all (fun p => decide (p.1 < 40 ∧ p.1 < p.2 ∧ p.2 ≤ 41)) = true := by decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)
  safe := by
    apply fromFree (checked_free (by decide +kernel))
    have h : base.all (fun p => decide (p.1 ≤ p.2)) = true := by decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

private theorem mapSafe (s : List Chord) (h : Safe (· ∈ s)) {r} (hr : Inc r) :
    Safe (· ∈ s.map (remap r)) := by
  apply fun xs hl he hp => mapped h hr xs hl ?_ hp
  intro e hem
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp (he e hem)
  exact ⟨f,hf,eq.symm⟩

private def grow (child : Layout) : Layout := by
  let w := child.width
  have room : 2 ≤ w := child.room
  let spread (x : Nat) := if x < 8 then x else x+(w-2)
  let place (x : Nat) := if x < w then 7+x else if x = w then 8+x else 22+x
  have incS : Inc spread := by
    intro i j hij; dsimp [spread]; split <;> split <;> omega
  have incP : Inc place := by
    intro i j hij; dsimp [place]; split <;> split <;> (try split) <;> (try split) <;> omega
  let old := shell.map (remap spread)
  let newRows := child.rows.map (remap place)
  have oldSpec (e) (he : e ∈ old) :
      e.1 < 40+w ∧ e.1 < e.2 ∧ e.2 ≤ 40+w+1 ∧
      (e.1 < 7 ∨ 6+w < e.1) ∧ (e.2 < 7 ∨ 6+w < e.2) := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    have := shellSpec f hf
    dsimp [remap,spread]; split <;> split <;> omega
  have newSpec (e) (he : e ∈ newRows) :
      e.1 < e.2 ∧ 7 ≤ e.1 ∧ e.1 ≤ 6+w ∧
      ((7 ≤ e.2 ∧ e.2 ≤ 6+w) ∨ e.2 = 8+w ∨ e.2 = 23+w) := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,hb,hc⟩ := child.bounds f hf
    change f.1 < w at ha
    change f.2 ≤ w+1 at hc
    dsimp [remap,place]; split <;> split <;> (try split) <;> (try split) <;> omega
  refine ⟨40+w,by omega,old ++ newRows,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with ho|hn
    · have := oldSpec e ho; omega
    · have := newSpec e hn; omega
  · intro xs hl he hp
    apply interval_glue (outer := (· ∈ old)) (inner := (· ∈ newRows))
      (l := 7) (h := 6+w) (u := 8+w) (v := 23+w) (by omega) (by omega)
      (fun e hh => (oldSpec e hh).2.2.2) ?_ (mapSafe _ child.safe incP) ?_
      xs hl (fun e hm => List.mem_append.mp (he e hm)) hp
    · intro e hn
      have := newSpec e hn; grind
    · intro ys hy hm hpair
      apply mapSafe proxy proxySafe incS ys hy _ hpair
      intro e hem
      rcases hm e hem with ho|rfl|rfl
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho
        exact List.mem_map.mpr ⟨f,List.mem_append_left _ hf,rfl⟩
      · apply List.mem_map.mpr
        refine ⟨(7,10),List.mem_append_right _ (by simp),?_⟩
        simp [remap,spread,Prod.ext_iff]; omega
      · apply List.mem_map.mpr
        refine ⟨(8,25),List.mem_append_right _ (by simp),?_⟩
        simp [remap,spread,Prod.ext_iff]; omega


private def beside (shareTerminal : Bool) (left right : Layout) : Layout := by
  let a := left.width
  let b := right.width
  let offset := if shareTerminal then a-1 else a
  have ha : 2 ≤ a := left.room
  have hb : 2 ≤ b := right.room
  have gap : offset ≤ a ∧ a ≤ offset+1 := by dsimp [offset]; split <;> omega
  let move (i : Nat) := if i < a then i else i+(offset+b-a)
  have incL : Inc move := by
    intro i j hij; dsimp [move]; split <;> split <;> omega
  let L := left.rows.map (remap move)
  let R := right.rows.map (remap (fun x => offset+x))
  have ls (e) (he : e ∈ L) :
      e.1 < a ∧ e.1 < e.2 ∧ (e.2 < a ∨ e.2 = offset+b ∨ e.2 = offset+b+1) := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨fa,fb,fc⟩ := left.bounds f hf
    change f.1 < a at fa
    change f.2 ≤ a+1 at fc
    dsimp [remap,move]; split <;> split <;> omega
  have rs (e) (he : e ∈ R) :
      offset ≤ e.1 ∧ e.1 < offset+b ∧ e.1 < e.2 ∧ e.2 ≤ offset+b+1 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨fa,fb,fc⟩ := right.bounds f hf
    change f.1 < b at fa
    change f.2 ≤ b+1 at fc
    dsimp [remap]; omega
  refine ⟨offset+b,by omega,L ++ R,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with h|h
    · have := ls e h; omega
    · have := rs e h; omega
  · intro xs hl he hp
    by_cases leftOnly : xs ⊆ L
    · exact mapSafe _ left.safe incL xs hl (fun _ hh => leftOnly hh) hp
    by_cases rightOnly : xs ⊆ R
    · exact mapSafe _ right.safe (r := fun x => offset+x) (by intro i j hij; exact Nat.add_lt_add_left hij offset)
        xs hl (fun _ hh => rightOnly hh) hp
    have poles (e) (hem : e ∈ xs) : e.2 ∈ [offset+b,offset+b+1] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rcases List.mem_append.mp (he e hem) with ho|hn
      · have es := ls e ho
        apply Classical.byContradiction
        intro bad
        apply leftOnly
        intro f hf
        rcases List.mem_append.mp (he f hf) with hh|hh
        · exact hh
        · have fs := rs f hh
          rcases adjacent hp hem hf with eq|hx
          · subst f; omega
          · unfold alt at hx; omega
      · have es := rs e hn
        apply Classical.byContradiction
        intro bad
        apply rightOnly
        intro f hf
        rcases List.mem_append.mp (he f hf) with hh|hh
        · have fs := ls f hh
          rcases adjacent hp hem hf with eq|hx
          · subst f; omega
          · unfold alt at hx; omega
        · exact hh
    have nd : (xs.map Prod.snd).Nodup := List.pairwise_map.mpr (hp.imp (by
      intro e f hx; unfold alt at hx; dsimp; omega))
    have bound := nd.length_le_of_subset (l₂ := [offset+b,offset+b+1]) (by
      intro x hx
      obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hx
      exact poles e hem)
    simp [hl] at bound

/-- A leaf is one open Bekos Q₂. A satellite replaces the pole edge of
the child by the identified satellite edge of a fresh Q₂. Parallel composition
identifies the two pairs of poles, with independent private vertices. -/
inductive SatelliteTree
  | leaf
  | satellite (child : SatelliteTree)
  | parallel (left right : SatelliteTree)
  /-- Additionally identify the last private terminal of the left sector with
  the first private terminal of the right sector, as in the open Qₖ strip. -/
  | chain (left right : SatelliteTree)

private def layout : SatelliteTree → Layout
  | .leaf => bare
  | .satellite t => grow (layout t)
  | .parallel l r => beside false (layout l) (layout r)
  | .chain l r => beside true (layout l) (layout r)

def privateCount (t : SatelliteTree) := (layout t).width
def satelliteRows (t : SatelliteTree) : List Chord :=
  (privateCount t,privateCount t+1) :: (layout t).rows
def satelliteGraph (t : SatelliteTree) := listed (privateCount t+2) (satelliteRows t)

theorem recursive_satellites_outer4 (t : SatelliteTree) :
    IsOuterKQuasiPlanar (satelliteGraph t) 4 := by
  apply listed_outer
  intro xs hl he hp
  let w := privateCount t
  have ord (e) (hem : e ∈ xs) : e.1 ≤ e.2 := by
    rcases List.mem_cons.mp (he hem) with rfl|hh
    · dsimp; omega
    · exact Nat.le_of_lt ((layout t).bounds e hh).2.1
  have pair := hp.imp_of_mem (fun ha hb hx => (alt_iff (ord _ ha) (ord _ hb)).mpr hx)
  apply (layout t).safe xs hl _ pair
  intro e hem
  rcases List.mem_cons.mp (he hem) with eq|hh
  · have allSame (f) (hf : f ∈ xs) : f = e := by
      rcases adjacent pair hem hf with h|h
      · exact h.symm
      · rw [eq] at h
        unfold alt at h
        have bd : f.2 ≤ privateCount t + 1 := by
          rcases List.mem_cons.mp (he hf) with rfl|hh
          · exact Nat.le_refl _
          · exact ((layout t).bounds f hh).2.2
        dsimp at h
        omega
    have nd : xs.Nodup := pair.imp (by
      intro x y hx eq'; subst y; unfold alt at hx; omega)
    have := nd.length_le_of_subset (l₂ := [e]) (fun {f} hf => by simp [allSame f hf])
    simp [hl] at this
  · exact hh

/-- Both counters count additional copies. Eight joins give the nine sectors
of Q₁₀, and n parallel joins give N = n+1 copies sharing the pole edge. -/
def openStrip (sector : SatelliteTree) : Nat → SatelliteTree
  | 0 => sector
  | j+1 => .chain (openStrip sector j) sector

def poleBundle (strip : SatelliteTree) : Nat → SatelliteTree
  | 0 => strip
  | j+1 => .parallel (poleBundle strip j) strip

/-- Depth zero is G_N. At each subsequent depth attach the preceding network
to every satellite edge of a new G_N. -/
def bekosHierarchy (n : Nat) : Nat → SatelliteTree
  | 0 => poleBundle (openStrip .leaf 8) n
  | d+1 => poleBundle (openStrip (.satellite (bekosHierarchy n d)) 8) n

theorem bekos_hierarchy_outer4 (n d : Nat) :
    IsOuterKQuasiPlanar (satelliteGraph (bekosHierarchy n d)) 4 :=
  recursive_satellites_outer4 _

#print axioms bekos_hierarchy_outer4
#print axioms recursive_satellites_outer4
end OuterFourQuasiPlanar.Recursive

