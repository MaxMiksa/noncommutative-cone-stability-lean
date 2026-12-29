import NoncommutativeConeStability.Barrier
import NoncommutativeConeStability.Pencil

noncomputable section
namespace ConeStability.Ramanujan

variable {V : Type} [DecidableEq V]
variable {f g : (V → ℂ) → ℂ}

def contract (L : List (V × V)) (f : (V → ℂ) → ℂ) :=
  L.foldr (fun e => transform e.1 e.2 1) f

private lemma affine_diff (h : Affine f) (j : V) : Affine (diff j f) := by
  intro i z t
  simp only [diff, add_right_comm z (Pi.single i t) (Pi.single j 1)]
  rw [h i _ t, h i z t]
  simp only [diff, add_right_comm z (Pi.single i (1:ℂ)) (Pi.single j 1)]
  ring

private lemma affine_transform (h : Affine f) (i j : V) (a : ℝ) :
    Affine (transform i j a f) := by
  intro k z t
  unfold transform
  rw [h, affine_diff (affine_diff h j) i]
  simp only [diff]
  ring

theorem contract_affine (L : List (V × V)) (ha : Affine f) : Affine (contract L f) := by
  induction L with
  | nil => exact ha
  | cons e _ ih => exact affine_transform ih e.1 e.2 1

theorem contract_stable (L : List (V × V)) (hl : ∀ e ∈ L, e.1 ≠ e.2)
    (ha : Affine f) (hs : Stable f) : Stable (contract L f) := by
  suffices Affine (contract L f) ∧ Stable (contract L f) from this.2
  induction L with
  | nil => exact ⟨ha,hs⟩
  | cons e L ih =>
    obtain ⟨h,k⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    exact ⟨affine_transform h e.1 e.2 1,
      preserve h k e.1 e.2 (hl e (by simp)) 1 zero_le_one⟩

theorem contract_pair (L : List (V × V)) (a b : ℂ) (f g : (V → ℂ) → ℂ) :
    contract L (fun z => a * f z + b * g z) =
      fun z => a * contract L f z + b * contract L g z := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [contract, List.foldr_cons] at *
    rw [ih]
    funext z
    simp only [transform, diff]
    ring

private lemma contract_diff (L : List (V × V)) (i : V) (f : (V → ℂ) → ℂ) :
    contract L (diff i f) = diff i (contract L f) := by
  suffices contract L (fun z => f (z + Pi.single i 1)) =
      fun z => contract L f (z + Pi.single i 1) by
    have q := contract_pair L 1 (-1) (fun z => f (z + Pi.single i 1)) f
    rw [this] at q
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using q
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [contract, List.foldr_cons] at *
    rw [ih]
    funext z
    simp only [transform, diff]
    congr 1
    congr 1
    simp only [add_assoc, add_comm, add_left_comm]

theorem contract_transform (L : List (V × V)) (i j : V) (a : ℝ)
    (f : (V → ℂ) → ℂ) :
    contract L (transform i j a f) = transform i j a (contract L f) := by
  have h := contract_pair L 1 (-(a : ℂ)) f (diff i (diff j f))
  rw [contract_diff, contract_diff] at h
  simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using h

end ConeStability.Ramanujan
