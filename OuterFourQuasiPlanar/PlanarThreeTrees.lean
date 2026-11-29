import OuterFourQuasiPlanar.Core

namespace OuterFourQuasiPlanar.Stacked
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open GraphBase (Crosses cut Edge Pair)

/-- Empty face or a vertex inserted into it, with its three remaining faces. -/
inductive FaceTree
  | empty
  | insert (h f g : FaceTree)

private structure Wire where
  x : Nat
  y : Nat
  page : Fin 3
  deriving DecidableEq, Repr

private def hits (e f : Wire) := Crosses e.x e.y f.x f.y
private def liftWire (r : Nat → Nat) (p : Fin 3 → Fin 3) (e : Wire) : Wire :=
  ⟨r e.x,r e.y,p e.page⟩

/-- The private interval is followed by the corners c,a,b in circular order.
All edges to a use page zero and all edges to b use page one. -/
private structure Patch where
  width : Nat
  wires : List Wire
  bounds : ∀ e ∈ wires, e.x < width ∧ e.y < width+3 ∧
    (e.y = width+1 → e.page = 0) ∧ (e.y = width+2 → e.page = 1)
  book : ∀ e ∈ wires, ∀ f ∈ wires, hits e f → e.page ≠ f.page

private abbrev Part := Fin 4
private def localWidth (h f g : Nat) (i : Part) : Nat :=
  match i with | 0 => h | 1 => f | 2 => g | 3 => 0
private def total (h f g : Nat) := h+1+f+g

/-- h | d | f | g | c | a | b. In the middle child the private order is reversed.
The three local corner triples (c,a,b) are respectively (d,c,a), (d,b,a), (c,b,d). -/
private def position (h f g : Nat) (i : Part) (x : Nat) : Nat :=
  let w := total h f g
  match i with
  | 0 => if x < h then x else if x = h then h else if x = h+1 then w else w+1
  | 1 => if x < f then h+f-x else if x = f then h else if x = f+1 then w+2 else w+1
  | 2 => if x < g then h+1+f+x else if x = g then w else if x = g+1 then w+2 else h
  | 3 => x

private def paint (i : Part) (p : Fin 3) : Fin 3 :=
  match i, p with
  | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0
  | 3, p => p

private theorem increasing_cross {r : Nat → Nat} (hr : ∀ ⦃i j⦄, i < j → r i < r j) :
    Crosses (r a) (r b) (r c) (r d) → Crosses a b c d := by
  have lt (x y : Nat) : r x < r y ↔ x < y := by
    refine ⟨fun hh => ?_,fun hh => hr hh⟩
    by_cases h : y < x
    · have := hr h; omega
    · by_cases eq : x = y
      · simp [eq] at hh
      · omega
  have le (x y : Nat) (hh : x ≤ y) : r x ≤ r y := by have := lt y x; omega
  have mn (x y) : min (r x) (r y) = r (min x y) := by
    by_cases hh : x ≤ y
    · simp [Nat.min_eq_left hh,Nat.min_eq_left (le _ _ hh)]
    · have hh' : y ≤ x := by omega
      simp [Nat.min_eq_right hh',Nat.min_eq_right (le _ _ hh')]
  have mx (x y) : max (r x) (r y) = r (max x y) := by
    by_cases hh : x ≤ y
    · simp [Nat.max_eq_right hh,Nat.max_eq_right (le _ _ hh)]
    · have hh' : y ≤ x := by omega
      simp [Nat.max_eq_left hh',Nat.max_eq_left (le _ _ hh')]
  simp only [Crosses,mn,mx,lt,imp_self]

private theorem child_cross (h f g : Nat) (i : Part)
    {a b c d : Nat} (ha : a < localWidth h f g i+3) (hb : b < localWidth h f g i+3)
    (hc : c < localWidth h f g i+3) (hd : d < localWidth h f g i+3)
    (hx : Crosses (position h f g i a) (position h f g i b)
      (position h f g i c) (position h f g i d)) : Crosses a b c d := by
  match i with
  | 0 =>
    let r (x : Nat) := if x ≤ h then x else x+f+g
    have eq (x) (hh : x < h+3) : position h f g 0 x = r x := by
      simp only [position,total,r]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
    rw [eq _ ha,eq _ hb,eq _ hc,eq _ hd] at hx
    exact increasing_cross (r := r) (by intro x y hh; dsimp [r]; split <;> split <;> omega) hx
  | 1 =>
    let r (x : Nat) := if x ≤ f then h+x else h+1+g+x
    let rot (x : Nat) := cut (f+3) 2 (f+2-x)
    have eq (x) (hh : x < f+3) : position h f g 1 x = r (rot x) := by
      simp only [position,total,r,rot,cut]; split <;> (try split) <;> (try split) <;>
        (try split) <;> (try split) <;> omega
    rw [eq _ ha,eq _ hb,eq _ hc,eq _ hd] at hx
    have hh := increasing_cross (r := r) (by intro x y hxy; dsimp [r]; split <;> split <;> omega) hx
    change a < f+3 at ha
    change b < f+3 at hb
    change c < f+3 at hc
    change d < f+3 at hd
    have rev := (GraphBase.crosses_cut (n := f+3) (t := 2) (by omega)
      (a := f+2-a) (b := f+2-b) (c := f+2-c) (d := f+2-d)
      (by omega) (by omega) (by omega) (by omega)).mp hh
    exact (GraphBase.crosses_reverse (by omega) (by omega) (by omega) (by omega)).mp rev
  | 2 =>
    let r (x : Nat) := if x = 0 then h else if x ≤ g+1 then h+f+x else h+f+1+x
    have eq (x) (hh : x < g+3) : position h f g 2 x = r (cut (g+3) (g+2) x) := by
      simp only [position,total,r,cut]; split <;> (try split) <;> (try split) <;>
        (try split) <;> (try split) <;> (try split) <;> omega
    rw [eq _ ha,eq _ hb,eq _ hc,eq _ hd] at hx
    have hh := increasing_cross (r := r) (by intro x y hxy; dsimp [r]; split <;>
      split <;> (try split) <;> (try split) <;> omega) hx
    exact (GraphBase.crosses_cut (n := g+3) (t := g+2) (by omega) ha hb hc hd).mp hh
  | 3 => exact hx


private def zone (h f g x : Nat) : Nat :=
  if x < h then 0 else if x = h then 1 else if x ≤ h+f then 2
  else if x < total h f g then 3 else if x = total h f g then 4
  else if x = total h f g+1 then 5 else 6

private def sourceZone (i : Part) : Nat :=
  match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1

private def targets (i : Part) (p : Fin 3) : List Nat :=
  match i, p with
  | 0, 0 => [0,1,5] | 0, 1 => [0,1] | 0, 2 => [0,1,4]
  | 1, 0 => [2,1,5] | 1, 1 => [2,1,6] | 1, 2 => [2,1]
  | 2, 0 => [3,4] | 2, 1 => [3,4,6] | 2, 2 => [3,4,1]
  | 3, 0 => [5] | 3, 1 => [6] | 3, 2 => [4]

private def Fits (h f g : Nat) (i : Part) (e : Wire) :=
  zone h f g e.x = sourceZone i ∧ zone h f g e.y ∈ targets i e.page ∧
  e.x < total h f g ∧ e.y < total h f g+3

private theorem fit_child (h f g : Nat) (i : Part) (hi : i ≠ 3)
    (e : Wire) (hx : e.x < localWidth h f g i) (hy : e.y < localWidth h f g i+3)
    (ha : e.y = localWidth h f g i+1 → e.page = 0)
    (hb : e.y = localWidth h f g i+2 → e.page = 1) :
    Fits h f g i (liftWire (position h f g i) (paint i) e) := by
  obtain ⟨x,y,p⟩ := e
  have casesY : y < localWidth h f g i ∨ y = localWidth h f g i ∨
      y = localWidth h f g i+1 ∨ y = localWidth h f g i+2 := by dsimp at hy; omega
  match i, p with
  | 3, _ => exact False.elim (hi rfl)
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [localWidth] at hx hy ha hb casesY
    rcases casesY with hh|rfl|rfl|rfl <;>
      simp (disch := omega) [Fits,liftWire,position,sourceZone,paint,targets,zone,total,ite_eq_left,ite_eq_right] <;> omega

private theorem zones_mono (h f g : Nat) {x y : Nat} (hxy : x ≤ y) :
    zone h f g x ≤ zone h f g y := by
  unfold zone total
  repeat' split
  all_goals omega

private theorem cross_zones (h f g : Nat) {i j : Part} (hne : i ≠ j) {e t : Wire}
    (he : Fits h f g i e) (ht : Fits h f g j t) (same : e.page = t.page) :
    ¬ hits e t := by
  let z := zone h f g
  have separate : ∀ (i j : Part) (p : Fin 3), i ≠ j →
      ∀ x : Fin 7, (x.val = sourceZone i ∨ x.val ∈ targets i p) →
      (x.val = sourceZone j ∨ x.val ∈ targets j p) →
      x.val = 1 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 := by decide +kernel
  have disjoint : ∀ (i j : Part) (p : Fin 3) (y v : Fin 7),
      i ≠ j → y.val ∈ targets i p → v.val ∈ targets j p →
      ¬ Crosses (sourceZone i) y.val (sourceZone j) v.val := by decide +kernel
  obtain ⟨ex,ey,eb,ec⟩ := he
  obtain ⟨tx,ty,tb,tc⟩ := ht
  rw [← same] at ty
  have bound (x) : z x < 7 := by
    dsimp [z,zone]
    repeat' split
    all_goals decide
  have unique (x y : Nat) (xb : x < total h f g+3) (yb : y < total h f g+3)
      (hx : z x = sourceZone i ∨ z x ∈ targets i e.page)
      (hy : z y = sourceZone j ∨ z y ∈ targets j e.page)
      (hh : z x = z y) : x = y := by
    have k := separate i j e.page hne ⟨z x,bound x⟩ hx (by simpa only [hh] using hy)
    change z x = 1 ∨ z x = 4 ∨ z x = 5 ∨ z x = 6 at k
    have spec (n) (hn : n < total h f g+3) :
        (z n = 1 → n = h) ∧ (z n = 4 → n = total h f g) ∧
        (z n = 5 → n = total h f g+1) ∧ (z n = 6 → n = total h f g+2) := by
      dsimp [z,zone]
      repeat' split
      all_goals omega
    have sx := spec x xb
    have sy := spec y yb
    omega
  have lt (x y) (hx : x = e.x ∨ x = e.y) (hy : y = t.x ∨ y = t.y) :
      (z x < z y ↔ x < y) ∧ (z y < z x ↔ y < x) := by
    have eq : z x = z y → x = y := by
      apply unique
      · rcases hx with rfl|rfl <;> omega
      · rcases hy with rfl|rfl <;> omega
      · rcases hx with rfl|rfl; exact Or.inl ex; exact Or.inr ey
      · rcases hy with rfl|rfl; exact Or.inl tx; exact Or.inr ty
    have mono := @zones_mono h f g x y
    have rev := @zones_mono h f g y x
    change x ≤ y → z x ≤ z y at mono
    change y ≤ x → z y ≤ z x at rev
    omega
  have ban := disjoint i j e.page ⟨z e.y,bound _⟩ ⟨z t.y,bound _⟩ hne ey ty
  rw [← ex,← tx] at ban
  change ¬ Crosses (z e.x) (z e.y) (z t.x) (z t.y) at ban
  have aa := lt e.x t.x (.inl rfl) (.inl rfl)
  have ab := lt e.x t.y (.inl rfl) (.inr rfl)
  have ba := lt e.y t.x (.inr rfl) (.inl rfl)
  have bb := lt e.y t.y (.inr rfl) (.inr rfl)
  have eqx := @zones_mono h f g e.x e.y
  have eqy := @zones_mono h f g t.x t.y
  have rx := @zones_mono h f g e.y e.x
  have ry := @zones_mono h f g t.y t.x
  change e.x ≤ e.y → z e.x ≤ z e.y at eqx
  change t.x ≤ t.y → z t.x ≤ z t.y at eqy
  change e.y ≤ e.x → z e.y ≤ z e.x at rx
  change t.y ≤ t.x → z t.y ≤ z t.x at ry
  unfold hits Crosses at *
  omega


private def middle (h f g : Nat) : List Wire :=
  let w := total h f g
  [⟨h,w,2⟩,⟨h,w+1,0⟩,⟨h,w+2,1⟩]

private def combine (H F G : Patch) : Patch := by
  let h := H.width
  let f := F.width
  let g := G.width
  let w := total h f g
  let image (i : Part) (s : Patch) := s.wires.map (liftWire (position h f g i) (paint i))
  let chunk (i : Part) := match i with
    | 0 => image 0 H | 1 => image 1 F | 2 => image 2 G | 3 => middle h f g
  have fitsImage (s : Patch) (i : Part) (hn : i ≠ 3) (hw : s.width = localWidth h f g i)
      (e) (he : e ∈ image i s) : Fits h f g i e := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    obtain ⟨aa,bb,cc,dd⟩ := s.bounds k hk
    rw [hw] at aa bb cc dd
    exact fit_child _ _ _ _ hn _ aa bb cc dd
  have fits (i) (e) (he : e ∈ chunk i) : Fits h f g i e := by
    match i with
    | 0 => exact fitsImage H 0 (by decide) rfl _ he
    | 1 => exact fitsImage F 1 (by decide) rfl _ he
    | 2 => exact fitsImage G 2 (by decide) rfl _ he
    | 3 =>
      change e ∈ middle h f g at he
      simp [middle] at he
      rcases he with rfl|rfl|rfl <;>
        simp (disch := omega) [Fits,sourceZone,targets,zone,total,ite_eq_right] <;> omega
  have imageBook (s : Patch) (i : Part) (hw : s.width = localWidth h f g i)
      (e) (he : e ∈ image i s) (t) (ht : t ∈ image i s) (hx : hits e t) : e.page ≠ t.page := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    obtain ⟨ax,ay,_⟩ := s.bounds a ha
    obtain ⟨bx,by',_⟩ := s.bounds b hb
    rw [hw] at ax ay bx by'
    have hcross := child_cross h f g i (a := a.x) (b := a.y) (c := b.x) (d := b.y)
      (by omega) ay (by omega) by' hx
    have inject : ∀ (j : Part) (x y : Fin 3), paint j x = paint j y → x = y := by decide
    exact fun eq => s.book a ha b hb hcross (inject i _ _ eq)
  let allRows := (List.finRange 4).flatMap chunk
  have part (e) (he : e ∈ allRows) : ∃ i, e ∈ chunk i := by
    obtain ⟨i,_,hh⟩ := List.mem_flatMap.mp he
    exact ⟨i,hh⟩
  refine ⟨w,allRows,?_,?_⟩
  · intro e he
    obtain ⟨i,hh⟩ := part e he
    obtain ⟨_,ey,xb,yb⟩ := fits i e hh
    have pa : ∀ (i : Part) (p : Fin 3), 5 ∈ targets i p → p = 0 := by decide
    have pb : ∀ (i : Part) (p : Fin 3), 6 ∈ targets i p → p = 1 := by decide
    refine ⟨xb,yb,fun eq => pa i _ ?_,fun eq => pb i _ ?_⟩
    all_goals rw [eq] at ey; simpa (disch := omega) [zone,w,total,ite_eq_left,ite_eq_right] using ey
  · intro e he t ht hx eq
    obtain ⟨i,ei⟩ := part e he
    obtain ⟨j,tj⟩ := part t ht
    by_cases ij : i = j
    · subst j
      match i with
      | 0 => exact imageBook H 0 rfl _ ei _ tj hx eq
      | 1 => exact imageBook F 1 rfl _ ei _ tj hx eq
      | 2 => exact imageBook G 2 rfl _ ei _ tj hx eq
      | 3 =>
        change e ∈ middle h f g at ei
        change t ∈ middle h f g at tj
        simp [middle] at ei tj
        rcases ei with rfl|rfl|rfl <;> rcases tj with rfl|rfl|rfl <;>
          simp [hits,Crosses,total] at hx <;> omega
    · exact cross_zones h f g ij (fits i _ ei) (fits j _ tj) eq hx

private def draw : FaceTree → Patch
  | .empty => ⟨0,[],by simp,by simp⟩
  | .insert h f g => combine (draw h) (draw f) (draw g)

/-- Close the outer triangle. Its only nonconsecutive chord spans corner a.
That corner's interior spokes are all on page zero. -/
private def boundary (w : Nat) : List Wire :=
  [⟨w,w+1,2⟩,⟨w+1,w+2,2⟩,⟨w,w+2,2⟩]
private def row (e : Wire) : Chord := (min e.x e.y,max e.x e.y)
private def full (t : FaceTree) := (draw t).wires ++ boundary (draw t).width

/-- Uncoloured face subdivision. Child interiors occupy disjoint ranks and the
three child corner triples are (d,c,a), (d,b,a), (c,b,d). The only new edges
at this node join d to the three old corners. -/
def interiorSize : FaceTree → Nat
  | .empty => 0
  | .insert h f g => total (interiorSize h) (interiorSize f) (interiorSize g)

private def ends (e : Wire) : Chord := (e.x,e.y)
private def innerEdges : FaceTree → List Chord
  | .empty => []
  | .insert h f g =>
    let a := interiorSize h
    let b := interiorSize f
    let c := interiorSize g
    let w := total a b c
    let embed (i : Part) (e : Chord) := (position a b c i e.1,position a b c i e.2)
    (innerEdges h).map (embed 0) ++ (innerEdges f).map (embed 1) ++
      (innerEdges g).map (embed 2) ++ [(a,w),(a,w+1),(a,w+2)]

private theorem width_eq (t : FaceTree) : (draw t).width = interiorSize t := by
  induction t with
  | empty => rfl
  | insert h f g ih ij ik =>
    change total (draw h).width (draw f).width (draw g).width = _
    simp [interiorSize,ih,ij,ik]

private theorem edges_eq (t : FaceTree) : (draw t).wires.map ends = innerEdges t := by
  induction t with
  | empty => rfl
  | insert h f g ih ij ik =>
    let a := (draw h).width
    let b := (draw f).width
    let c := (draw g).width
    let partMap (i : Part) (p : Patch) := p.wires.map (liftWire (position a b c i) (paint i))
    change (partMap 0 (draw h) ++ (partMap 1 (draw f) ++
      (partMap 2 (draw g) ++ (middle a b c ++ [])))).map ends = _
    simp only [innerEdges,List.map_append,List.append_nil,List.append_assoc]
    rw [← ih,← ij,← ik]
    simp [partMap,List.map_map,Function.comp_def,ends,liftWire,a,b,c,width_eq,middle]

def faceRows (t : FaceTree) : List Chord :=
  let w := interiorSize t
  ((innerEdges t).map fun e => (min e.1 e.2,max e.1 e.2)) ++
    [(w,w+1),(w+1,w+2),(w,w+2)]

private theorem full_eq (t : FaceTree) : (full t).map row = faceRows t := by
  simp only [full,List.map_append,faceRows,← edges_eq]
  simp [row,ends,List.map_map,Function.comp_def,boundary,width_eq]

/-- Rank-labelled graph of the stacked disk, including its three outer edges. -/
def faceGraph (t : FaceTree) := listed (interiorSize t+3) (faceRows t)

/-- Includes arbitrary vertex labellings of the recursively triangulated disk. -/
def IsPlanarThreeTree (G : GraphBase.Graph n) : Prop :=
  ∃ t : FaceTree, ∃ r : Rank n, IsOrder r ∧ n = interiorSize t+3 ∧
    ∀ p : Pair n, p.1 < p.2 → (Edge G p ↔ (min (r p.1) (r p.2),max (r p.1) (r p.2)) ∈
      faceRows t)

private theorem wholeBook (t : FaceTree) (e) (he : e ∈ full t) (k) (hk : k ∈ full t) :
    hits e k → e.page ≠ k.page := by
  let w := (draw t).width
  have outerInner (x y : Wire) (hx : x ∈ boundary w) (hy : y ∈ (draw t).wires) :
      hits x y → x.page ≠ y.page := by
    obtain ⟨yb,ym,pa,_⟩ := (draw t).bounds y hy
    change y.x < w at yb
    change y.y < w+3 at ym
    change y.y = w+1 → y.page = 0 at pa
    simp [boundary] at hx
    rcases hx with rfl|rfl|rfl <;> simp [hits,Crosses] <;> omega
  rcases List.mem_append.mp he with hi|ho <;> rcases List.mem_append.mp hk with ki|ko
  · exact (draw t).book _ hi _ ki
  · intro hx eq
    exact outerInner _ _ ko hi (hx.elim Or.inr Or.inl) eq.symm
  · exact outerInner _ _ ho ki
  · simp [boundary] at ho ko
    rcases ho with rfl|rfl|rfl <;> rcases ko with rfl|rfl|rfl <;>
      simp [hits,Crosses] <;> omega

theorem planar_three_tree_book {G : GraphBase.Graph n} (h : IsPlanarThreeTree G) :
    HasBookEmbedding G 3 := by
  obtain ⟨t,r,hr,_,edges⟩ := h
  classical
  have pick (e) (he : Edge G e) : ∃ k ∈ full t,
      row k = (min (r e.1) (r e.2),max (r e.1) (r e.2)) :=
    List.mem_map.mp (by rw [full_eq]; exact (edges e he.1).mp he)
  let wire (e : Pair n) := if hh : Edge G e then (pick e hh).choose else ⟨0,0,0⟩
  have spec (e) (he : Edge G e) : wire e ∈ full t ∧
      row (wire e) = (min (r e.1) (r e.2),max (r e.1) (r e.2)) := by
    simpa [wire,he] using (pick e he).choose_spec
  refine ⟨r,hr,fun e => (wire e).page.val,fun e _ => (wire e).page.isLt,?_⟩
  intro e f he hf hx eq
  obtain ⟨em,ee⟩ := spec e he
  obtain ⟨fm,ff⟩ := spec f hf
  have aa := congrArg Prod.fst ee
  have ab := congrArg Prod.snd ee
  have ba := congrArg Prod.fst ff
  have bb := congrArg Prod.snd ff
  dsimp [row] at aa ab ba bb
  apply wholeBook t _ em _ fm _ (Fin.ext eq)
  simpa only [hits,Crosses,aa,ab,ba,bb] using (show Crosses .. from hx)

theorem face_graph_is_planar_three_tree (t : FaceTree) : IsPlanarThreeTree (faceGraph t) := by
  refine ⟨t,Fin.val,⟨Fin.isLt,fun _ _ hh => Fin.ext hh,fun j => ⟨j,rfl⟩⟩,rfl,?_⟩
  intro p hp
  have ord : p.1.val ≤ p.2.val := Nat.le_of_lt hp
  simp [Edge,faceGraph,listed,hp,Nat.min_eq_left ord,Nat.max_eq_right ord]

theorem planar_three_tree_outer4 {G : GraphBase.Graph n} (h : IsPlanarThreeTree G) :
    IsOuterKQuasiPlanar G 4 := book_implies_outer_quasiplanar (planar_three_tree_book h)

theorem outer4_of_at_most_three_pages {G : GraphBase.Graph n} {p : Nat}
    (h : HasBookEmbedding G p) (bound : p ≤ 3) : IsOuterKQuasiPlanar G 4 := by
  obtain ⟨r,hr,color,small,proper⟩ := h
  apply book_implies_outer_quasiplanar (p := 3)
  exact ⟨r,hr,color,fun e he => Nat.lt_of_lt_of_le (small e he) bound,proper⟩

#print axioms planar_three_tree_book
#print axioms planar_three_tree_outer4
end OuterFourQuasiPlanar.Stacked

