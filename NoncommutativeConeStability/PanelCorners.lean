import NoncommutativeConeStability.PanelCode

noncomputable section
namespace ConeStability.Spike.Data

private abbrev Grid := Fin 5 → Int

private def pack (f : Grid) : L := (f 0,f 1,f 2,f 3,f 4)

private theorem coordinate (f : Grid) (j : Fin 5) :
    point (pack f) j = (f j : ℝ) / 65536 := by
  fin_cases j <;> rfl

private def found (n : Nat) (f g : Grid) : Bool :=
  (base n).any fun p => decide (vertex p.1 = pack f ∧ vertex p.2 = pack g)

private theorem found_mem {n : Nat} {f g : Grid} (h : found n f g = true) :
    (point (pack f),point (pack g)) ∈ cloud (base n) := by
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp h
  obtain ⟨r,s⟩ := of_decide_eq_true e
  exact ⟨p,hp,by rw [decode,r,s]⟩

private def top (i : Fin 3) : Grid := fun j => 8192 * (digits i j : Int)

private def cut (i : Fin 3) (b : Fin 5 → Bool) : Grid :=
  fun j => if b j then top i j else 0

private def spare (i : Fin 3) (b : Fin 5 → Bool) : Grid :=
  fun j => if b j then 65536 - top i j else 0

private def partsOK (i : Fin 3) (b : Fin 5 → Bool) : Bool :=
  found i.val (cut i b) (fun j => top i j - cut i b j)

private def shiftsOK (i : Fin 3) (b : Fin 5 → Bool) : Bool :=
  found (i.val+3) (fun j => top i j + spare i b j) (fun j => spare i b (swapIndex j))

private theorem vectorBits (b : Fin 5 → Bool) : ![b 0,b 1,b 2,b 3,b 4] = b := by
  funext j
  fin_cases j <;> rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem checkParts (i : Fin 3) (b : Fin 5 → Bool) : partsOK i b = true := by
  have h : ∀ k : Fin 3, ∀ a c d e f : Bool, partsOK k ![a,c,d,e,f] = true := by decide
  rw [← vectorBits b]
  exact h i _ _ _ _ _

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem checkShifts (i : Fin 3) (b : Fin 5 → Bool) : shiftsOK i b = true := by
  have h : ∀ k : Fin 3, ∀ a c d e f : Bool, shiftsOK k ![a,c,d,e,f] = true := by decide
  rw [← vectorBits b]
  exact h i _ _ _ _ _

private theorem topReal (i : Fin 3) (j : Fin 5) :
    (top i j : ℝ) / 65536 = leaf i j := by
  unfold top leaf
  push_cast
  ring

private theorem cutReal (i : Fin 3) (b : Fin 5 → Bool) (j : Fin 5) :
    (cut i b j : ℝ) / 65536 = if b j then leaf i j else 0 := by
  unfold cut
  split <;> simp [topReal]

private theorem spareReal (i : Fin 3) (b : Fin 5 → Bool) (j : Fin 5) :
    (spare i b j : ℝ) / 65536 = if b j then room i j else 0 := by
  unfold spare
  split
  · rw [Int.cast_sub,sub_div,topReal,room]
    norm_num
  · simp

private theorem partCorners (i : Fin 3) :
    corners (leaf i) (splitPair i) ⊆ cloud (base i.val) := by
  rintro _ ⟨b,rfl⟩
  have h := found_mem (show found i.val (cut i b) (fun j => top i j - cut i b j) = true
    from checkParts i b)
  refine Set.mem_of_eq_of_mem ?_ h
  apply Prod.ext
  · funext j
    exact ((coordinate _ j).trans (cutReal i b j)).symm
  · funext j
    simp only [splitPair,Pi.sub_apply,coordinate,Int.cast_sub,sub_div,topReal,cutReal]

private theorem shiftCorners (i : Fin 3) :
    corners (room i) (shiftPair i) ⊆ cloud (base (i.val+3)) := by
  rintro _ ⟨b,rfl⟩
  have h := found_mem (show found (i.val+3) (fun j => top i j + spare i b j)
    (fun j => spare i b (swapIndex j)) = true from checkShifts i b)
  refine Set.mem_of_eq_of_mem ?_ h
  apply Prod.ext
  · funext j
    simp only [shiftPair,Pi.add_apply,coordinate,Int.cast_add,add_div,topReal,spareReal]
  · funext j
    exact ((coordinate _ j).trans (spareReal i b (swapIndex j))).symm

private theorem edgeCorners (i k : Fin 3) :
    ∃ n : Fin 9, ({(leaf i,0),(leaf k,0)} : Set Vertex) ⊆ cloud (base n.val) := by
  have test : ∀ a b : Fin 3, ∃ n : Fin 9,
      found n.val (top a) (fun _ => 0) = true ∧ found n.val (top b) (fun _ => 0) = true := by
    decide
  obtain ⟨n,u,v⟩ := test i k
  have single (a : Fin 3) (h : found n.val (top a) (fun _ => 0) = true) :
      (leaf a, (0 : Space)) ∈ cloud (base n.val) := by
    refine Set.mem_of_eq_of_mem ?_ (found_mem h)
    apply Prod.ext
    · funext j
      exact ((coordinate _ j).trans (topReal a j)).symm
    · funext j
      simp [coordinate]
  refine ⟨n,?_⟩
  rintro x (rfl|h)
  · exact single i u
  rw [Set.mem_singleton_iff] at h
  exact h.symm ▸ single k v

theorem certified (roots : ∀ n : Fin 9, panels.Covered (cloud (base n))) :
    panels.Certificate := by
  constructor
  · intro i
    exact .restrict (partCorners i) (roots ⟨i.val,by omega⟩)
  · intro i
    exact .restrict (shiftCorners i) (roots ⟨i.val+3,by omega⟩)
  · intro i k
    obtain ⟨n,h⟩ := edgeCorners i k
    exact .restrict h (roots n)

end ConeStability.Spike.Data
