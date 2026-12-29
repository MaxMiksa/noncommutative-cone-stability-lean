import NoncommutativeConeStability.SimplexMaps
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Matrix.Rank

noncomputable section
namespace ConeStability.SimplexClifford
open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix RealInnerProductSpace

variable {m : ℕ}

theorem gamma_diag (v w : Space (m+1)) (e : v none = w none) (i : Fin (2^(m+1))) :
    gamma v i i = gamma w i i := pencil_diag v w e i

theorem J_diag (v w : Space (m+1)) (h : v none = w none) (i : Fin (2^(m+1))) :
    J (1,v) i i = J (1,w) i i := by
  simp only [J_apply,Matrix.smul_apply,Matrix.add_apply,gamma_diag v w h]

private lemma unit_square (v : Space (m+1)) (hv : ‖v‖ = 1) : gamma v * gamma v = 1 := by
  rw [gamma_sq,hv,one_pow,one_smul]

theorem J_idempotent (v : Space (m+1)) (hv : ‖v‖ = 1) : J (1,v) * J (1,v) = J (1,v) := by
  simp only [J_apply,one_smul,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,
    one_mul,mul_one,unit_square v hv]
  rw [← smul_add,show (1 : Mat (2^(m+1))) + gamma v + (gamma v + 1) = (2:ℝ) • (1 + gamma v) by
    rw [two_smul]; abel,inv_smul_smul₀ (by norm_num)]

theorem J_projection (v : Space (m+1)) (hv : ‖v‖ = 1) :
    (J (1,v))ᴴ = J (1,v) ∧ J (1,v) * J (1,v) = J (1,v) :=
  ⟨Matrix.PosSemidef.isHermitian (J_pos (1,v) hv.le),J_idempotent v hv⟩

private lemma trace_rank (P : Mat (2^(m+1))) (h : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  have p : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    constructor
    · exact LinearMap.mem_range_self _
    · rintro _ ⟨x,rfl⟩
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,h]
  have t := p.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (2^(m+1)))),
    LinearMap.toMatrix_eq_toMatrix'] at t
  change (LinearMap.toMatrix' (Matrix.toLin' P)).trace = (P.rank : ℂ) at t
  rwa [LinearMap.toMatrix'_toLin'] at t

theorem J_rank (v : Space (m+1)) (hv : ‖v‖ = 1) : (J (1,v)).rank = 2^m := by
  have h := trace_rank _ (J_idempotent v hv)
  rw [J_trace] at h
  norm_num at h
  exact_mod_cast h.symm

theorem gamma_anticommutator (v w : Space (m+1)) :
    gamma v * gamma w + gamma w * gamma v = (2 * ⟪v,w⟫) • (1 : Mat (2^(m+1))) := by
  have e := gamma_sq (v+w)
  rw [map_add,add_mul,mul_add,mul_add,gamma_sq,gamma_sq,norm_add_sq_real,
    add_smul,add_smul] at e
  apply add_left_cancel (a := ‖v‖^2 • (1 : Mat (2^(m+1))))
  apply add_right_cancel (b := ‖w‖^2 • (1 : Mat (2^(m+1))))
  convert e using 1
  abel

theorem J_not_commute (v w : Space (m+1)) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : |⟪v,w⟫| < 1) : J (1,v) * J (1,w) ≠ J (1,w) * J (1,v) := by
  intro eq
  have g (u : Space (m+1)) : gamma u = (2:ℝ) • J (1,u) - 1 := by
    simp only [J_apply,one_smul,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    abel
  have comm : gamma v * gamma w = gamma w * gamma v := by
    rw [g v,g w]
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,eq]
    abel
  have a := gamma_anticommutator v w
  rw [← comm,← two_smul ℝ,mul_smul] at a
  have b := smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) a
  have d : gamma w = ⟪v,w⟫ • gamma v := by
    calc
      _ = gamma v * (gamma v * gamma w) := by rw [← mul_assoc,unit_square v hv,one_mul]
      _ = _ := by rw [b,mul_smul_comm,mul_one]
  have z := congrArg norm d
  rw [norm_smul,gamma_norm,gamma_norm,hv,hw,Real.norm_eq_abs,mul_one] at z
  exact h.ne z.symm

end ConeStability.SimplexClifford
