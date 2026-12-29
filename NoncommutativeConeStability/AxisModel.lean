import NoncommutativeConeStability.Axis
import NoncommutativeConeStability.Chart

noncomputable section
namespace ConeStability.Two.AxisModel

open FiveRays.Bloch
open scoped RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 3)

def vec : Hermitian →ₗ[ℝ] V where
  toFun x := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![z x,u x,v x]
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' r x := by
    ext i
    fin_cases i <;> rfl

theorem vec_norm (x : Hermitian) : ‖vec x‖ = ‖x.snd‖ := by
  have h : ‖vec x‖ ^ 2 = ‖x.snd‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, space_sq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (z x)^2 + (u x)^2 + (v x)^2 = _
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def assemble (a : ℝ) (w : V) : Hermitian :=
  (WithLp.equiv 1 (ℝ × Space)).symm (a,
    (WithLp.equiv 2 (ℝ × Plane)).symm (w 0,
      (WithLp.equiv 2 (ℝ × ℝ)).symm (w 1,w 2)))

theorem vec_assemble (a : ℝ) (w : V) : vec (assemble a w) = w := by
  ext i
  fin_cases i <;> rfl

theorem time_assemble (a : ℝ) (w : V) : time (assemble a w) = a := rfl

theorem unit_axis (w : V) : ∃ n : V, ‖n‖ = 1 ∧ w = ‖w‖ • n := by
  by_cases hz : w = 0
  · subst w
    obtain ⟨n,hn⟩ := exists_ne (0 : V)
    exact ⟨‖n‖⁻¹ • n,norm_smul_inv_norm hn,by simp⟩
  · refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hz, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

def axial (n : V) : Hermitian →ₗ[ℝ] ℝ where
  toFun x := ⟪n, vec x⟫
  map_add' x y := by rw [map_add,inner_add_right]
  map_smul' r x := by rw [map_smul, real_inner_smul_right]; rfl

def transverse (n : V) : Hermitian →ₗ[ℝ] V :=
  vec - (axial n).smulRight n

theorem transverse_apply (n : V) (x : Hermitian) :
    transverse n x = vec x - (axial n x) • n := rfl

theorem axial_eq {n : V} (hn : ‖n‖ = 1) {x : Hermitian} {a : ℝ}
    (h : vec x = a • n) : axial n x = a := by
  change ⟪n, vec x⟫ = a
  rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

theorem transverse_zero {n : V} (hn : ‖n‖ = 1) {x : Hermitian} {a : ℝ}
    (h : vec x = a • n) : transverse n x = 0 := by
  rw [transverse_apply, axial_eq hn h, h, sub_self]

theorem axial_bound {n : V} (hn : ‖n‖ = 1) (x : Hermitian) :
    |axial n x| ≤ ‖x.snd‖ := by
  change |⟪n, vec x⟫| ≤ _
  simpa [hn, vec_norm] using abs_real_inner_le_norm n (vec x)

theorem pythagoras {n : V} (hn : ‖n‖ = 1) (x : Hermitian) :
    ‖transverse n x‖^2 = ‖x.snd‖^2 - (axial n x)^2 := by
  rw [transverse_apply, norm_sub_sq_real, real_inner_smul_right,
    real_inner_comm, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, vec_norm]
  change _ - 2 * (axial n x * axial n x) + _ = _
  ring

theorem radius_estimate {n : V} (hn : ‖n‖ = 1) (x : Hermitian) :
    ‖x.snd‖ ≤ ‖transverse n x‖ + |axial n x| := by
  have h := norm_add_le (transverse n x) ((axial n x) • n)
  rw [transverse_apply, sub_add_cancel, vec_norm, norm_smul, hn, mul_one,
    Real.norm_eq_abs] at h
  exact h

theorem variance_estimate {n : V} (hn : ‖n‖ = 1) {x : Hermitian} (hx : cone x) :
    (‖x‖ - (time x + axial n x)) ^ 2 + ‖transverse n x‖ ^ 2 ≤
      ‖x‖ * (‖x‖ - (time x + axial n x)) := by
  rw [positive_norm hx, pythagoras hn]
  have hr : ‖x.snd‖ ≤ time x := hx
  have ha := (abs_le.mp (axial_bound hn x)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ha)]

structure Exact {S : Hermitian} (A : Axis cone S) : Prop where
  trace_le : ∀ x, cone x → ‖x‖ ≤ A.p x + A.q x
  boundary : ∀ x, cone x → ‖A.u x‖^2 = (‖x‖-A.p x)*(‖x‖-A.q x)
  positive : ∀ x, 0 ≤ A.p x → 0 ≤ A.q x → ‖A.u x‖^2 ≤ A.p x * A.q x → cone x

theorem exactAxis (S : Hermitian) (hs : cone S) (hunit : ‖S‖ = 1) :
    ∃ A : Axis cone S, Exact A := by
  obtain ⟨n, hn, hd⟩ := unit_axis (vec S)
  let Q := assemble (1/2) ((-1/2 : ℝ) • n)
  have hq : time Q = 1/2 := rfl
  have hv : vec Q = (-1/2 : ℝ) • n := vec_assemble _ _
  have hr : ‖Q.snd‖ = 1/2 := by
    rw [← vec_norm, hv, norm_smul, hn]
    norm_num
  have hpos : cone Q := by
    change ‖Q.snd‖ ≤ time Q
    exact le_of_eq (hr.trans hq.symm)
  refine ⟨{ p := time + axial n
            q := time - axial n
            u := transverse n
            Q := Q
            top := ?_
            diag := transverse_zero hn hd
            proj := hpos
            size := ?_
            pQ := ?_
            qQ := ?_
            uQ := transverse_zero hn hv
            bounds := ?_
            variance := fun _ hx => variance_estimate hn hx
            inside := ?_
            norm := ?_ }, ?_⟩
  · rw [LinearMap.add_apply, axial_eq hn hd, vec_norm, ← positive_norm hs, hunit]
  · rw [positive_norm hpos, hq, hr]
    norm_num
  · rw [LinearMap.add_apply, hq, axial_eq hn hv]
    norm_num
  · rw [LinearMap.sub_apply, hq, axial_eq hn hv]
    norm_num
  · intro x hx
    rw [LinearMap.add_apply, LinearMap.sub_apply, positive_norm hx]
    have hxt : ‖x.snd‖ ≤ time x := hx
    obtain ⟨lo,hi⟩ := abs_le.mp (axial_bound hn x)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro x hp hm
    rw [LinearMap.add_apply] at hp
    rw [LinearMap.sub_apply] at hm
    change ‖x.snd‖ ≤ time x
    have h := radius_estimate hn x
    rcases le_total 0 (axial n x) with ha|ha
    · rw [abs_of_nonneg ha] at h
      linarith
    · rw [abs_of_nonpos ha] at h
      linarith
  · intro x hx
    rw [LinearMap.add_apply, LinearMap.sub_apply, positive_norm hx]
    have h := radius_estimate hn x
    rcases le_total 0 (axial n x) with ha|ha
    · rw [abs_of_nonneg ha] at h
      linarith [le_max_left (time x + axial n x) (time x - axial n x)]
    · rw [abs_of_nonpos ha] at h
      linarith [le_max_right (time x + axial n x) (time x - axial n x)]

  · constructor
    · intro x hx
      change ‖x‖ ≤ time x + axial n x + (time x - axial n x)
      linarith only [(range hx).1, tr_eq x]
    · intro x hx
      change ‖transverse n x‖^2 = (‖x‖-(time x + axial n x))*(‖x‖-(time x - axial n x))
      rw [pythagoras hn, positive_norm hx]
      ring
    · intro x
      change 0 ≤ time x + axial n x → 0 ≤ time x - axial n x →
        ‖transverse n x‖^2 ≤ (time x + axial n x)*(time x - axial n x) →
        ‖x.snd‖ ≤ time x
      rw [pythagoras hn]
      intro h k e
      nlinarith [norm_nonneg x.snd]

theorem axis_nonempty (S : Hermitian) (hs : cone S) (hunit : ‖S‖ = 1) :
    Nonempty (Axis cone S) := by
  obtain ⟨A,_⟩ := exactAxis S hs hunit
  exact ⟨A⟩

end ConeStability.Two.AxisModel
