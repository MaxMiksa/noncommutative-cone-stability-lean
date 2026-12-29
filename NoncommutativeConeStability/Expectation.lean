import NoncommutativeConeStability.Contraction
import NoncommutativeConeStability.Resolvent
import NoncommutativeConeStability.Rayleigh
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
namespace ConeStability.Ramanujan

open Polynomial Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Conditional expectation over the still unsigned edges, including multiplicities. -/
def average : List (V × V) → Matrix V V ℝ → Polynomial ℝ
  | [], A => A.charpoly
  | e :: L, A =>
    C (1/2) * average L (A + edge e.1 e.2) +
    C (1-1/2) * average L (A - edge e.1 e.2)

theorem average_degree (L : List (V × V)) (A : Matrix V V ℝ) :
    (average L A).Monic ∧ (average L A).natDegree = Fintype.card V := by
  induction L generalizing A with
  | nil => exact ⟨A.charpoly_monic, A.charpoly_natDegree_eq_dim⟩
  | cons e L ih =>
    obtain ⟨hp,dp⟩ := ih (A + edge e.1 e.2)
    obtain ⟨hq,dq⟩ := ih (A - edge e.1 e.2)
    have deg : (average (e :: L) A).natDegree ≤ Fintype.card V := by
      rw [average]
      exact (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans dp.le) ((natDegree_C_mul_le _ _).trans dq.le))
    have coeff : (average (e :: L) A).coeff (Fintype.card V) = 1 := by
      have p := hp.coeff_natDegree
      have q := hq.coeff_natDegree
      rw [dp] at p
      rw [dq] at q
      rw [average, coeff_add, coeff_C_mul, coeff_C_mul, p, q]
      ring
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ deg coeff,
      natDegree_eq_of_le_of_coeff_ne_zero deg (by rw [coeff]; exact one_ne_zero)⟩

private lemma mix_eval {L : List (V × V)} (A : Matrix V V ℝ) (i j : V) (hne : i ≠ j)
    (t : ℝ) (z : ℂ)
    (ih : ∀ B, (average L B).eval₂ (algebraMap ℝ ℂ) z =
      contract L (pencil B) (fun _ => z)) :
    (C t * average L (A + edge i j) + C (1-t) * average L (A - edge i j)).eval₂
        (algebraMap ℝ ℂ) z =
      contract L (transform i j (1-(2*t-1)^2) (pencil (A + (2*t-1) • edge i j)))
        (fun _ => z) := by
  rw [← pencil_mix A i j hne t, contract_pair]
  simp only [eval₂_add, eval₂_mul, eval₂_C, ih, Complex.coe_algebraMap, Complex.ofReal_sub, Complex.ofReal_one]

theorem average_eval (L : List (V × V)) (hl : ∀ e ∈ L, e.1 ≠ e.2) (A : Matrix V V ℝ)
    (z : ℂ) :
    (average L A).eval₂ (algebraMap ℝ ℂ) z = contract L (pencil A) (fun _ => z) := by
  induction L generalizing A with
  | nil => exact pencil_eval A z
  | cons e L ih =>
    rw [average, mix_eval A _ _ (hl e (by simp)) _ z
      (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))), contract_transform]
    norm_num
    rfl

theorem average_matching (L : List (V × V)) (hl : ∀ e ∈ L, e.1 ≠ e.2) (z : ℂ) :
    (average L 0).eval₂ (algebraMap ℝ ℂ) z = matching L (fun _ => z) := by
  have hz : pencil (0 : Matrix V V ℝ) = fun w => ∏ i, w i := by
    funext w
    have hzero : (0 : Matrix V V ℝ).map (algebraMap ℝ ℂ) = 0 := by ext; simp
    rw [pencil, hzero, sub_zero, det_diagonal]
  rw [average_eval L hl, hz]
  rfl

theorem average_rooted (L : List (V × V)) (hl : ∀ e ∈ L, e.1 ≠ e.2)
    (A : Matrix V V ℝ) (ha : A.IsHermitian) : Rooted (average L A) := by
  intro z hz
  rw [average_eval L hl]
  exact contract_stable L hl (pencil_affine _) (pencil_stable _ ha) _ (fun _ => hz)

theorem mixture_rooted (L : List (V × V)) (hl : ∀ e ∈ L, e.1 ≠ e.2)
    (A : Matrix V V ℝ) (ha : A.IsHermitian) (i j : V) (hne : i ≠ j)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Rooted (C t * average L (A + edge i j) + C (1-t) * average L (A - edge i j)) := by
  intro z hz
  rw [mix_eval A i j hne t z (fun B => average_eval L hl B z), contract_transform]
  have hb : (A + (2*t-1) • edge i j).IsHermitian := by
    apply ha.add
    rw [IsHermitian, conjTranspose_smul, (edge_symm i j).eq, star_trivial]
  have hc : 0 ≤ 1-(2*t-1)^2 := by nlinarith
  exact preserve (contract_affine L (pencil_affine _))
    (contract_stable L hl (pencil_affine _) (pencil_stable _ hb)) i j hne _ hc _
    (fun _ => hz)

end ConeStability.Ramanujan
