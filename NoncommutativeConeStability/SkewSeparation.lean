import NoncommutativeConeStability.Center

noncomputable section
open Finset
namespace ConeStability.Skew
open Center

variable {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Separate a single load. Only its own support inequality is needed,
rather than a center estimate for the entire dual unit ball. -/
theorem closureOfSupport (G : Graph V E) {b : ℝ} (hb : 0 < b) (x : V → X)
    (bound : ∀ φ : V → X →L[ℝ] ℝ, ∑ v, φ v (x v) ≤ b * variation G φ) :
    x ∈ closure (feasible G b) := by
  by_contra bad
  obtain ⟨f, u, hu, hlt⟩ := geometric_hahn_banach_closed_point
    (feasibleConvex G b).closure isClosed_closure bad
  let φ := fun v => f.comp (spike v)
  have eq : ∑ v, φ v (x v) = f x := by
    simp only [φ, ContinuousLinearMap.comp_apply, ← map_sum, reconstruct]
  have hφ := bound φ
  rw [eq] at hφ
  apply (not_le.mpr hlt) (hφ.trans _)
  apply edgeSupport (fun e => φ (G.src e) - φ (G.dst e)) hb
  intro J hJ
  have hu' := (hu (divergence G J) (subset_closure ⟨J, hJ, rfl⟩)).le
  change f (∑ e, (spike (G.src e) (J e) - spike (G.dst e) (J e))) ≤ u at hu'
  simpa only [map_sum, map_sub, ContinuousLinearMap.sub_apply, φ,
    ContinuousLinearMap.comp_apply] using hu'

theorem flowOfSupport (G : Graph V E) (o : V) (conn : Connected G o)
    {b η : ℝ} (hb : 0 < b) (hη : 0 < η) (x : V → X) (hx : ∑ v, x v = 0)
    (bound : ∀ φ : V → X →L[ℝ] ℝ, ∑ v, φ v (x v) ≤ b * variation G φ) :
    ∃ J : E → X, divergence G J = x ∧ ∀ e, ‖J e‖ ≤ b + η := by
  obtain ⟨C, hc, repair⟩ := boundedRepair (X := X) G o conn
  have hp : 0 < C + 1 := by linarith
  obtain ⟨_, ⟨J, hJ, rfl⟩, ht⟩ := Metric.mem_closure_iff.mp (closureOfSupport G hb x bound)
    (η / (C + 1)) (div_pos hη hp)
  rw [dist_eq_norm, lt_div_iff₀ hp] at ht
  obtain ⟨A, hA, bA⟩ := repair (x - divergence G J) (by
    simp only [Pi.sub_apply, sum_sub_distrib, hx, divergenceZero, sub_zero])
  refine ⟨J + A, by rw [map_add, hA, add_comm, sub_add_cancel], fun e => ?_⟩
  rw [Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hJ e) ((bA e).trans
    (by nlinarith [norm_nonneg (x - divergence G J)])))

end ConeStability.Skew
