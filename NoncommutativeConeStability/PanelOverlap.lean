import NoncommutativeConeStability.PanelMasks

namespace ConeStability.Spike.Masks

private theorem bit_mem (l : List Nat) (i : Nat) :
    (encode l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [encode]
  | cons j l ih =>
    simp only [encode, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem mask_mem (p : List Nat × List Nat) (hp : p ∈ rows) :
    (encode p.1, encode p.2) ∈ masks := by
  rw [← encoded]
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

private theorem witness (x : Nat) (h : (x != 0) = true) :
    ∃ i, x.testBit i = true := by
  by_contra hn
  have e : x = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : x.testBit i ≠ true := fun hi => hn ⟨i, hi⟩
    simpa using hi
  simp [e] at h

theorem shared (p q : List Nat × List Nat) (hp : p ∈ rows) (hq : q ∈ rows) :
    (∃ i, i ∈ p.1 ∧ i ∈ q.2) ∨ (∃ i, i ∈ p.2 ∧ i ∈ q.1) := by
  have row := List.all_eq_true.mp crossed _ (mask_mem p hp)
  have h := List.all_eq_true.mp row _ (mask_mem q hq)
  unfold check at h
  obtain ⟨i, hi⟩ := witness _ h
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
    Bool.and_eq_true, bit_mem] at hi
  exact hi.imp (fun a => ⟨i, a⟩) (fun a => ⟨i, a⟩)

end ConeStability.Spike.Masks
