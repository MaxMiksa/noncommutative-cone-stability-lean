import NoncommutativeConeStability.HittingCost

noncomputable section
namespace ConeStability.Hitting
open Finset Incidence

variable {α I J : Type} [Fintype α] [Fintype I] [Fintype J]

omit [Fintype α] in
/-- Turn coordinate domination into equality without increasing any negative leaf. -/
theorem contract {x : α → ℝ} {Y : J → α → ℝ} {q : J → ℝ}
    (hx : 0 ≤ x) (hy : ∀ j, 0 ≤ Y j) (h : x ≤ ∑ j, q j • Y j) :
    ∃ Z : J → α → ℝ, x = ∑ j, q j • Z j ∧ ∀ j, 0 ≤ Z j ∧ Z j ≤ Y j := by
  let y := ∑ j, q j • Y j
  have ratio (a : α) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x a = t * y a := by
    have lo : 0 ≤ x a := hx a
    have hi : x a ≤ y a := h a
    rcases (lo.trans hi).eq_or_lt with e|e
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    exact ⟨x a / y a,div_nonneg lo e.le,(div_le_one e).mpr hi,
      (div_mul_cancel₀ _ e.ne').symm⟩
  choose t ht hu he using ratio
  refine ⟨fun j a => t a * Y j a,?_,fun j => ⟨fun a => mul_nonneg (ht a) (hy j a),
    fun a => mul_le_of_le_one_left (hy j a) (hu a)⟩⟩
  funext a
  rw [he a]
  simp only [y,sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm (t a)]

variable [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty α]
  {D : α → Finset I} {B : α → Finset J} {w : α → ℝ} {δ : ℝ}

theorem weighted (h : Meets D 2) (hd : 0 ≤ δ) (hs : (2+δ)*(2+δ-1) ≤ 1+(2+δ))
    (hw : ∀ a, 0 ≤ w a) (budget : δ * ∑ a, w a ≤ 1)
    (cover : ∀ i, 1 ≤ ∑ a ∈ support D i, w a)
    (hit : ∀ i j, ∃ a, i ∈ D a ∧ j ∈ B a)
    (t : J → ℝ) (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1 ∧ (2+δ)*t j ≤ 1 ∧
      2*t j + δ*((support B j).card * t j) ≤ 1)
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (balance : ∑ i, p i • block D i ≤ ∑ j, q j • other B (1-t j) j)
    {K : ℝ} (hk : ClassicalBound α K) :
    (∑ i, p i) * (2+δ-K) ≤ (∑ j, q j) * (1+K) := by
  have single := h.down (show 1 ≤ 2 by decide)
  let P := cost B w δ
  let F := envelope D (2+δ) P
  have lower : ∀ x, 0 ≤ x → (2+δ-2) * level D 1 x ≤ P x :=
    costLower single hd hw cover hit
  obtain ⟨l,hl⟩ := hk F 1 zero_le_one
    (fun r x hr _ => homogeneous single r hr (costSmul B w hd x hr))
    (fun x y hx hy => defect h (by linarith) hs hx hy lower
      (costUpper B hd hw budget _) (costAdd B w hd _ _))
  simp only [mul_one] at hl
  have kn : 0 ≤ K := by
    have pos : 0 < ‖(1 : α → ℝ)‖ := norm_pos_iff.mpr one_ne_zero
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hl 1 (fun _ => zero_le_one))) pos
  have high (i : I) : 2+δ-K ≤ l (block D i) := by
    obtain ⟨a,b⟩ := blockUnit D i
    have e : (2+δ) * level D 1 (block D i) ≤ F (block D i) :=
      (le_max_left ..).trans (le_max_right ..)
    linarith only [e,(abs_le.mp (hl _ a)).2,mul_le_mul_of_nonneg_left b kn,
      mul_le_mul_of_nonneg_left (blockHigh single le_rfl i) (by linarith : 0 ≤ 2+δ)]
  have pos : 0 ≤ ∑ i, p i • block D i := by
    intro a
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact sum_nonneg fun i _ => mul_nonneg (hp i) ((blockUnit D i).1 a)
  have unit (j : J) := otherUnit B (sub_nonneg.mpr (ht j).2.1) (sub_le_self 1 (ht j).1) j
  obtain ⟨Z,eq,hz⟩ := contract pos (fun j => (unit j).1) balance
  have upper (j : J) : l (Z j) ≤ 1+K := by
    obtain ⟨a,b,c,d⟩ := ht j
    obtain ⟨u,v⟩ := hz j
    have mono : P (Z j) ≤ P (other B (1-t j) j) := by
      let z := other B (1-t j) j - Z j
      have nz : 0 ≤ z := fun i => sub_nonneg.mpr (v i)
      have s := costAdd B w hd (Z j) z
      rw [show Z j + z = other B (1-t j) j by unfold z; abel] at s
      have pn : 0 ≤ P z := (mul_nonneg (by linarith : 0 ≤ 2+δ-2)
        (basic single nz).1).trans (lower z nz)
      exact (le_add_of_nonneg_right pn).trans s
    have f : F (Z j) ≤ 1 := (increasing single (by linarith : 0 ≤ 2+δ) u v mono).trans
      (low single hd w hit j a b c d)
    linarith only [f,(abs_le.mp (hl _ u)).1,
      mul_le_mul_of_nonneg_left ((normMono u v).trans (unit j).2) kn]
  rw [sum_mul,sum_mul]
  calc
    _ ≤ ∑ i, p i * l (block D i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (high i) (hp i)
    _ = ∑ j, q j * l (Z j) := by
      simpa only [map_sum,map_smul,smul_eq_mul] using congrArg l eq
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (upper j) (hq j)

end ConeStability.Hitting
