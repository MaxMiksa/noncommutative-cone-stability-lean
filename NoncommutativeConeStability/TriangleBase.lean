import NoncommutativeConeStability.TriangleClip
import NoncommutativeConeStability.SpinLaws

noncomputable section
namespace ConeStability.Spin

def base (i : Bool) (x : X) :=
  project (fun j => T i j x) (fun j => T (!i) j x) (size x)

variable {i : Bool} {x y : X}

theorem sum_pos (hx : pos x) (hy : pos y) : pos (x+y) :=
  (norm_add_le x.2 y.2).trans (add_le_add hx hy)

theorem base_flip (hx : pos x) (i : Bool) : -base i x = base (!i) x := by
  unfold base
  rw [Bool.not_not]
  exact project_neg (T_pair hx i)

theorem base_upper (i : Bool) (j : Fin 3) (x : X) : base i x ≤ T i j x :=
  project_le (fun k => T i k x) (fun k => T (!i) k x) (size x) j

theorem base_lower (hx : pos x) (i : Bool) (j : Fin 3) :
    T i j x - size x ≤ base i x ∨ ∃ k, base i x = T i k x :=
  project_lower (t := fun k => T i k x) (u := fun k => T (!i) k x)
    (fun a b => (T_pair hx i a b).2) j

theorem base_bound (hx : pos x) (i : Bool) : base i x ≤ 0.184*‖x.2‖ := by
  have h : base i x ≤ f*‖x.2‖ :=
    project_bound (t := fun j => T i j x) (u := fun j => T (!i) j x)
      (mul_nonneg f_range.1 (norm_nonneg _)) (fun j => (T_range hx i j).2)
      (fun j => (T_range hx (!i) j).1)
  exact h.trans (mul_le_mul_of_nonneg_right f_range.2.le (norm_nonneg _))

theorem base_nonpos (ht : ∀ j, T i j x ≤ size x) (hu : ∀ j, 0 ≤ T (!i) j x) :
    base i x ≤ 0 :=
  project_bound (t := fun j => T i j x) (u := fun j => T (!i) j x)
    (le_refl 0) (fun j => by simpa only [add_zero] using ht j)
    (fun j => by simpa only [neg_zero] using hu j)

theorem base_scale {a : ℝ} (ha : 0 ≤ a) (i : Bool) (x : X) :
    base i (a • x) = a*base i x := by
  simp only [base,T_scale,size_scale ha]
  exact project_scale ha (fun j => T i j x) (fun j => T (!i) j x) (size x)

theorem size_nonneg_of_pos (hx : pos x) : 0 ≤ size x :=
  div_nonneg (add_nonneg (pos_time hx) (norm_nonneg _)) (by norm_num)

theorem edge_budget (hx : pos x) (h : n*x.1 ≤ size x) :
    0 ≤ c*x.1 - size x ∧ c*x.1 - size x ≤ 0.333*x.1 := by
  have ht := pos_time hx
  constructor
  · linarith only [size_le hx,mul_le_mul_of_nonneg_right (show 1 ≤ c by
      linarith only [c_range]) ht]
  · linarith only [h,mul_le_mul_of_nonneg_right edge_cost.le ht]

end ConeStability.Spin
