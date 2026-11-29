import OuterFourQuasiPlanar.EightVertices

namespace OuterFourQuasiPlanar.Nine
open GraphBase (Graph Pair Edge)

private abbrev V := Fin 9
private def first (k : Fin 3) : V := ⟨2*k.val,by omega⟩
private def second (k : Fin 3) : V := ⟨2*k.val+1,by omega⟩
private def remaining (k : Fin 3) (i : Fin 5) : V := ⟨2*k.val+i.val,by omega⟩
private def swap (a b x : V) := if x = a then b else if x = b then a else x
private def selectPair (k : Fin 3) (i j : Fin 5) : V → V :=
  let x := remaining k i
  let y := remaining k j
  let s := swap (first k) x
  fun z => s (swap (second k) (s y) z)

private theorem shuffle (k : Fin 3) (i j : Fin 5) (hh : i < j) :
    let f := selectPair k i j
    (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) ∧
    f (first k) = remaining k i ∧ f (second k) = remaining k j ∧
    (∀ t : Fin 3, t < k → f (first t) = first t ∧ f (second t) = second t) := by
  have cert : ∀ (k : Fin 3) (i j : Fin 5), i < j →
      let f := selectPair k i j
      (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) ∧
      f (first k) = remaining k i ∧ f (second k) = remaining k j ∧
      (∀ t : Fin 3, t < k → f (first t) = first t ∧ f (second t) = second t) := by decide +kernel
  exact cert k i j hh

/-- Every injection of five vertices has a missing pair. -/
def K5Free (G : Graph 9) := ∀ s : Fin 5 → V, Function.Injective s →
    ∃ i j, i < j ∧ G.adj (s i) (s j) = false

private def Packed (G : Graph 9) (m : Nat) := ∃ s : V → V,
    Function.Injective s ∧ (∀ y, ∃ x, s x = y) ∧
    ∀ k : Fin 3, k.val < m → G.adj (s (first k)) (s (second k)) = false

private theorem step {G} (hg : K5Free G) (k : Fin 3) (h : Packed G k.val) : Packed G (k.val+1) := by
  obtain ⟨s,si,ss,missing⟩ := h
  obtain ⟨i,j,lt,bad⟩ := hg (fun i => s (remaining k i)) (by
    intro i j eq; have he := congrArg Fin.val (si eq); apply Fin.ext
    dsimp [remaining] at he; omega)
  obtain ⟨inj,onto,fi,fj,keep⟩ := shuffle k i j lt
  refine ⟨fun x => s (selectPair k i j x),fun _ _ eq => inj _ _ (si eq),?_,?_⟩
  · intro y
    obtain ⟨u,rfl⟩ := ss y
    obtain ⟨v,hv⟩ := onto u
    exact ⟨v,congrArg s hv⟩
  · intro t ht
    by_cases eq : t = k
    · subst t; simpa [fi,fj] using bad
    · have lt' : t < k := by have ne := Fin.val_ne_of_ne eq; omega
      simpa only [(keep t lt').1,(keep t lt').2] using missing t lt'

private def host : Graph 9 := ⟨fun a b =>
  !((a == 0 && b == 1) || (a == 2 && b == 3) || (a == 4 && b == 5))⟩

/-- In the 9-cycle of long diagonals, deleting these three edges leaves three
disjoint 3-vertex paths. The remaining short chords cannot occur in a four-crossing. -/
private def rows := ((List.range 9).flatMap fun a => (List.range 9).map fun b => (a,b)).filter
  fun (a,b) => decide (a < b ∧ (a,b) ≠ (0,4) ∧ (a,b) ≠ (3,7) ∧ (a,b) ≠ (1,6))

private theorem host_outer : IsOuterKQuasiPlanar host 4 := by
  let rank (x : V) : V := [0,4,3,7,1,6,2,5,8][x.val]!
  apply outer_of_subgraph_embedding (G := listed 9 rows) rank
  · have inj : ∀ x y, rank x = rank y → x = y := by decide +kernel
    exact fun _ _ => inj _ _
  · have cert : ∀ a b : V, Edge host (a,b) → Edge (listed 9 rows) (imageEdge rank (a,b)) := by
      unfold Edge; decide +kernel
    exact fun (a,b) => cert a b
  · exact listed_outer (checked_free (by decide +kernel))

theorem nine_vertices (G : Graph 9) (hg : K5Free G) : IsOuterKQuasiPlanar G 4 := by
  have start : Packed G 0 := ⟨id,fun _ _ eq => eq,fun x => ⟨x,rfl⟩,by simp⟩
  obtain ⟨s,si,ss,missing⟩ := step hg 2 (step hg 1 (step hg 0 start))
  let inv (y : V) := (ss y).choose
  have right (v : V) : s (inv v) = v := (ss v).choose_spec
  apply outer_of_subgraph_embedding (G := host) inv
  · intro a b eq
    simpa only [right] using congrArg s eq
  · intro e he
    have adj : G.adj e.1 e.2 = true := by
      obtain ⟨hab,edge⟩ := he
      have mn : min e.1 e.2 = e.1 := Fin.ext (Nat.min_eq_left (Nat.le_of_lt hab))
      have mx : max e.1 e.2 = e.2 := Fin.ext (Nat.max_eq_right (Nat.le_of_lt hab))
      simp [GraphBase.Graph.adj,Fin.ne_of_lt hab,mn,mx,edge]
    have deny (a b : V) (ha : s a = e.1 ∧ s b = e.2 ∨ s a = e.2 ∧ s b = e.1) :
        (a,b) ≠ (0,1) ∧ (a,b) ≠ (2,3) ∧ (a,b) ≠ (4,5) := by
      have ok : G.adj (s a) (s b) = true := by
        rcases ha with ⟨x,y⟩|⟨x,y⟩
        · simpa [x,y] using adj
        · simpa [x,y,GraphBase.adj_symm G e.2 e.1] using adj
      have miss (k : Fin 3) : (a,b) ≠ (first k,second k) := by
        rintro eq
        have aa := congrArg Prod.fst eq
        have bb := congrArg Prod.snd eq
        dsimp at aa bb
        rw [aa,bb,missing k k.isLt] at ok
        contradiction
      exact ⟨miss 0,miss 1,miss 2⟩
    have allowed : ∀ a b : V, (a,b) ≠ (0,1) ∧ (a,b) ≠ (2,3) ∧ (a,b) ≠ (4,5) →
        host.upper a b = true := by decide
    unfold imageEdge
    split <;> rename_i h
    · have d := deny _ _ (.inl ⟨right _,right _⟩)
      exact ⟨h,allowed _ _ d⟩
    · have hne : inv e.1 ≠ inv e.2 := fun eq => (Fin.ne_of_lt he.1) (by
        simpa only [right] using congrArg s eq)
      have rev : ∀ a b : V, ¬a < b → a ≠ b → b < a := by decide
      have lt := rev _ _ h hne
      have d := deny _ _ (.inr ⟨right _,right _⟩)
      exact ⟨lt,allowed _ _ d⟩
  · exact host_outer

/-- The four-page hypothesis alone cannot lower the twist bound. On eight
cyclic ranks, pair consecutive endpoint-sum residues to form each page. -/
theorem four_pages_alone_insufficient :
    HasBookEmbedding (complete 8) 4 ∧ ¬ IsOuterKQuasiPlanar (complete 8) 4 := by
  refine ⟨?_,not_outer4_K8⟩
  let color (e : Pair 8) := ((e.1.val + e.2.val) % 8) / 2
  refine ⟨Fin.val,⟨Fin.isLt,fun _ _ hh => Fin.ext hh,fun j => ⟨j,rfl⟩⟩,color,?_,?_⟩
  · intro e _; dsimp [color]; omega
  · have cert : ∀ a b c d : Fin 8, meets Fin.val (a,b) (c,d) →
        color (a,b) ≠ color (c,d) := by decide +kernel
    exact fun (a,b) (c,d) _ _ => cert a b c d

#print axioms four_pages_alone_insufficient
#print axioms nine_vertices
end OuterFourQuasiPlanar.Nine

