import NoncommutativeConeStability.Chart

noncomputable section

namespace ConeStability.SimplexFamily
variable {ι : Type} [Fintype ι] [Nonempty ι]

private theorem top_exists (t : ι → ℝ) : ∃ j, ∀ k, t k ≤ t j := by
  obtain ⟨j,_,e⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  exact ⟨j,fun k => e k (Finset.mem_univ k)⟩

def peak (t : ι → ℝ) := t (top_exists t).choose
def trough (t : ι → ℝ) := -peak (fun j => -t j)

theorem peak_attained (t : ι → ℝ) : ∃ j, peak t = t j := ⟨_,rfl⟩
theorem trough_attained (t : ι → ℝ) : ∃ j, trough t = t j := by
  unfold trough
  obtain ⟨j,e⟩ := peak_attained (fun j => -t j)
  exact ⟨j,by rw [e,neg_neg]⟩

theorem le_peak (t : ι → ℝ) (j : ι) : t j ≤ peak t := (top_exists t).choose_spec j
theorem trough_le (t : ι → ℝ) (j : ι) : trough t ≤ t j :=
  neg_le.mp (le_peak (fun j => -t j) j)

def clamp (a b z : ℝ) := min b (max a z)

/-- Project successively, without requiring the two intervals to intersect. -/
def project (t u : ι → ℝ) (r : ℝ) :=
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

variable {t u : ι → ℝ} {r : ℝ}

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

theorem project_le (t u : ι → ℝ) (r : ℝ) (j : ι) : project t u r ≤ t j :=
  (min_le_left _ _).trans (trough_le t j)

theorem project_bound {d : ℝ} (hd : 0 ≤ d) (ht : ∀ j, t j ≤ r + d)
    (hu : ∀ j, -d ≤ u j) : project t u r ≤ d := by
  obtain ⟨j,hj⟩ := peak_attained t
  obtain ⟨k,hk⟩ := trough_attained u
  exact (min_le_right _ _).trans (max_le (by linarith only [hk,hu k])
    ((min_le_right _ _).trans (max_le (by linarith only [hj,ht j]) hd)))

theorem project_lower (h : ∀ j k, t j + u k ≤ 2*r) (j : ι) :
    t j - r ≤ project t u r ∨ ∃ k, project t u r = t k := by
  obtain ⟨a,ha⟩ := trough_attained t
  obtain ⟨b,hb⟩ := peak_attained u
  have e : t j-r ≤ max (-trough u) (clamp (peak t-r) (-(peak u-r)) 0) :=
    le_max_of_le_right (le_min (by linarith only [hb,h j b])
      (le_max_of_le_left (sub_le_sub (le_peak t j) le_rfl)))
  rcases le_total (t j-r) (trough t) with z|z
  · exact .inl (le_min z e)
  · exact .inr ⟨a,(min_eq_left (z.trans e)).trans ha⟩

theorem project_scale {a : ℝ} (ha : 0 ≤ a) (t u : ι → ℝ) (r : ℝ) :
    project (fun j => a*t j) (fun j => a*u j) (a*r) = a*project t u r := by
  have hi (v : ι → ℝ) : peak (fun j => a*v j) = a*peak v := by
    obtain ⟨j,e⟩ := peak_attained (fun j => a*v j)
    obtain ⟨k,f⟩ := peak_attained v
    apply le_antisymm
    · rw [e]
      exact mul_le_mul_of_nonneg_left (le_peak v j) ha
    · rw [f]
      exact le_peak (fun j => a*v j) k
  have lo (v : ι → ℝ) : trough (fun j => a*v j) = a*trough v := by
    unfold trough
    simp only [← mul_neg,hi, neg_neg]
  simp only [project,clamp,hi,lo,mul_min_of_nonneg _ _ ha,mul_max_of_nonneg _ _ ha,
    mul_sub,mul_neg,mul_zero]
end ConeStability.SimplexFamily
