import NoncommutativeConeStability.SpinCore
import NoncommutativeConeStability.Trees

noncomputable section
namespace ConeStability.Spin
open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix RealInnerProductSpace

private def pencil (v : V) : Mat 4 :=
  !![(v 4 : ℂ), v 2 - v 3 * Complex.I, v 0 - v 1 * Complex.I, 0;
     v 2 + v 3 * Complex.I, -(v 4 : ℂ), 0, v 0 - v 1 * Complex.I;
     v 0 + v 1 * Complex.I, 0, -(v 4 : ℂ), -(v 2 : ℂ) + v 3 * Complex.I;
     0, v 0 + v 1 * Complex.I, -(v 2 : ℂ) - v 3 * Complex.I, (v 4 : ℂ)]

set_option maxHeartbeats 1200000 in
def gamma : V →ₗ[ℝ] Mat 4 where
  toFun := pencil
  map_add' v w := by
    ext i j
    all_goals fin_cases i <;> fin_cases j <;> simp [pencil] <;> ring
  map_smul' t v := by
    ext i j
    all_goals fin_cases i <;> fin_cases j <;> simp [pencil,Complex.real_smul] <;> ring

private lemma gamma_eq (v : V) : gamma v = pencil v := rfl

theorem gamma_star (v : V) : IsSelfAdjoint (gamma v) := by
  change (gamma v)ᴴ = gamma v
  ext i j
  all_goals fin_cases i <;> fin_cases j <;> simp [gamma_eq,pencil,Complex.star_def] <;> ring

set_option maxHeartbeats 2000000 in
theorem gamma_sq (v : V) : gamma v * gamma v = ‖v‖^2 • (1 : Mat 4) := by
  rw [PiLp.norm_sq_eq_of_L2]
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [gamma_eq,pencil,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
      Complex.real_smul,Real.norm_eq_abs] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem gamma_trace (v : V) : (gamma v).trace = 0 := by
  simp [gamma_eq,pencil,Matrix.trace,Fin.sum_univ_succ]

theorem gamma_norm (v : V) : ‖gamma v‖ = ‖v‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (gamma v)
  have e : (gamma v)ᴴ = gamma v := gamma_star v
  rw [e,gamma_sq,norm_smul,norm_one,mul_one,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg (gamma v),norm_nonneg v]

theorem gamma_diag (v w : V) (h : v 4 = w 4) (i : Fin 4) :
    gamma v i i = gamma w i i := by
  fin_cases i <;> simp [gamma_eq,pencil,h]

end ConeStability.Spin
