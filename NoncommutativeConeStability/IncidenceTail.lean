import NoncommutativeConeStability.IncidenceScales

noncomputable section
namespace ConeStability.Incidence
open Finset

/-- Coordinates are all r-element subsets of the N block labels. -/
abbrev Points (N r : ℕ) := ↥(powersetCard r (univ : Finset (Fin N)))

def labels (N r : ℕ) (a : Points N r) : Finset (Fin N) := a.val

theorem completeMeets {N r : ℕ} (hr : r ≤ N) : Meets (labels N r) r := by
  intro S hs
  obtain ⟨T,ht,hu,he⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (show r ≤ (univ : Finset (Fin N)).card by simpa)
  exact ⟨⟨T,mem_powersetCard.mpr ⟨hu,he⟩⟩,ht⟩

theorem completeBound {N d L : ℕ} (hl : 1 ≤ L) (hn : 2^L ≤ N)
    (hd : N.choose (2^L) ≤ d) {K : ℝ} (hk : ClassicalBound (Fin d) K) :
    (3 * (N : ℝ) - 4*2^L) * L ≤ N * ((L : ℝ)+1) * K := by
  have h := completeMeets hn
  obtain ⟨p,_⟩ := h ∅ (by simp)
  haveI : Nonempty (Points N (2^L)) := ⟨p⟩
  haveI : NeZero N := ⟨(lt_of_lt_of_le (by positivity : 0 < 2^L) hn).ne'⟩
  have hc : Fintype.card (Points N (2^L)) ≤ Fintype.card (Fin d) := by
    simpa [Points,Fintype.card_coe,card_powersetCard] using hd
  have reg : ∀ a, (labels N (2^L) a).card = 2^L := fun a =>
    (mem_powersetCard.mp a.property).2
  simpa using multiBound h hl reg (dimension hc hk)

def threshold (L : ℕ) := (4 * 2^L * L).choose (2^L)

theorem lowerTail {L d : ℕ} (hl : 1 ≤ L) (hd : threshold L ≤ d)
    {K : ℝ} (hk : ClassicalBound (Fin d) K) : 3 - 4/((L : ℝ)+1) ≤ K := by
  have hn : 2^L ≤ 4 * 2^L * L := by
    calc
      _ ≤ 4 * 2^L := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ hl
  have h := completeBound hl hn hd hk
  push_cast at h
  have p : 0 < (4 : ℝ) * 2^L * L := by positivity
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ p
  linarith only [h]

theorem asymptotic (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K, ClassicalBound (Fin d) K → 3 - ε < K := by
  obtain ⟨L,hL⟩ := exists_nat_gt (4/ε)
  have h : 0 < (L : ℝ) := lt_trans (by positivity) hL
  have hl : 1 ≤ L := by exact_mod_cast (show 0 < L by exact_mod_cast h)
  refine ⟨threshold L,fun d hd K hk => lt_of_lt_of_le ?_ (lowerTail hl hd hk)⟩
  have u : 4/((L : ℝ)+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ he).mp hL]
  linarith

end ConeStability.Incidence
