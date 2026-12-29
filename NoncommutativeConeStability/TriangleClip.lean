import NoncommutativeConeStability.SpinCore

noncomputable section
namespace ConeStability.Spin

def peak (t : Fin 3 → ℝ) := max (t 0) (max (t 1) (t 2))
def trough (t : Fin 3 → ℝ) := min (t 0) (min (t 1) (t 2))

theorem peak_attained (t : Fin 3 → ℝ) : ∃ j, peak t = t j := by
  unfold peak
  rcases max_choice (t 0) (max (t 1) (t 2)) with h|h
  · exact ⟨0,h⟩
  rcases max_choice (t 1) (t 2) with e|e
  · exact ⟨1,h.trans e⟩
  · exact ⟨2,h.trans e⟩

theorem trough_attained (t : Fin 3 → ℝ) : ∃ j, trough t = t j := by
  unfold trough
  rcases min_choice (t 0) (min (t 1) (t 2)) with h|h
  · exact ⟨0,h⟩
  rcases min_choice (t 1) (t 2) with e|e
  · exact ⟨1,h.trans e⟩
  · exact ⟨2,h.trans e⟩

theorem le_peak (t : Fin 3 → ℝ) (j : Fin 3) : t j ≤ peak t := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

theorem trough_le (t : Fin 3 → ℝ) (j : Fin 3) : trough t ≤ t j := by
  fin_cases j
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

def clamp (a b z : ℝ) := min b (max a z)

/-- Project successively, without requiring the two intervals to intersect. -/
def project (t u : Fin 3 → ℝ) (r : ℝ) :=
  clamp (-trough u) (trough t) (clamp (peak t-r) (-(peak u-r)) 0)

theorem clamp_neg {a b : ℝ} (h : a ≤ b) (z : ℝ) :
    -clamp a b z = clamp (-b) (-a) (-z) := by
  unfold clamp
  rcases le_total z a with k|k
  · rw [max_eq_left k,min_eq_right h,max_eq_right (neg_le_neg (k.trans h)),
      min_eq_left (neg_le_neg k)]
  rw [max_eq_right k]
  rcases le_total z b with j|j
  · rw [min_eq_right j,max_eq_right (neg_le_neg j),min_eq_right (neg_le_neg k)]
  rw [min_eq_left j,max_eq_left (neg_le_neg j),min_eq_right (neg_le_neg h)]

variable {t u : Fin 3 → ℝ} {r : ℝ}

theorem project_neg (h : ∀ j k, 0 ≤ t j + u k ∧ t j + u k ≤ 2*r) :
    -project t u r = project u t r := by
  obtain ⟨j,hj⟩ := peak_attained t
  obtain ⟨k,hk⟩ := peak_attained u
  obtain ⟨a,ha⟩ := trough_attained t
  obtain ⟨b,hb⟩ := trough_attained u
  have hi : peak t-r ≤ -(peak u-r) := by linarith only [hj,hk,(h j k).2]
  have ho : -trough u ≤ trough t := by linarith only [ha,hb,(h a b).1]
  unfold project
  rw [clamp_neg ho,clamp_neg hi,neg_neg,neg_neg,neg_zero]

theorem project_le (t u : Fin 3 → ℝ) (r : ℝ) (j : Fin 3) : project t u r ≤ t j :=
  (min_le_left _ _).trans (trough_le t j)

theorem project_bound {d : ℝ} (hd : 0 ≤ d) (ht : ∀ j, t j ≤ r + d)
    (hu : ∀ j, -d ≤ u j) : project t u r ≤ d := by
  obtain ⟨j,hj⟩ := peak_attained t
  obtain ⟨k,hk⟩ := trough_attained u
  exact (min_le_right _ _).trans (max_le (by linarith only [hk,hu k])
    ((min_le_right _ _).trans (max_le (by linarith only [hj,ht j]) hd)))

theorem project_lower (h : ∀ j k, t j + u k ≤ 2*r) (j : Fin 3) :
    t j - r ≤ project t u r ∨ ∃ k, project t u r = t k := by
  obtain ⟨a,ha⟩ := trough_attained t
  obtain ⟨b,hb⟩ := peak_attained u
  have e : t j-r ≤ max (-trough u) (clamp (peak t-r) (-(peak u-r)) 0) :=
    le_max_of_le_right (le_min (by linarith only [hb,h j b])
      (le_max_of_le_left (sub_le_sub (le_peak t j) le_rfl)))
  rcases le_total (t j-r) (trough t) with z|z
  · exact .inl (le_min z e)
  · exact .inr ⟨a,(min_eq_left (z.trans e)).trans ha⟩

theorem project_scale {a : ℝ} (ha : 0 ≤ a) (t u : Fin 3 → ℝ) (r : ℝ) :
    project (fun j => a*t j) (fun j => a*u j) (a*r) = a*project t u r := by
  simp only [project,clamp,peak,trough,mul_min_of_nonneg _ _ ha,mul_max_of_nonneg _ _ ha,
    mul_sub,mul_neg,mul_zero]

end ConeStability.Spin
