import NoncommutativeConeStability.CliffordMatrix

noncomputable section
namespace ConeStability.Spin
open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix RealInnerProductSpace

/-- The spin factor in the complex four-dimensional representation. -/
def J : X →ₗ[ℝ] Mat 4 where
  toFun x := (2:ℝ)⁻¹ • (x.1 • (1 : Mat 4) + gamma x.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add,smul_add]
    abel
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,map_smul,RingHom.id_apply]
    rw [← smul_add,smul_comm]

theorem J_apply (x : X) : J x = (2:ℝ)⁻¹ • (x.1 • (1 : Mat 4) + gamma x.2) := rfl

private def pairing (H : Mat 4) : V →ₗ[ℝ] ℝ where
  toFun v := (H * gamma v).trace.re / 2
  map_add' v w := by simp [mul_add,add_div]
  map_smul' t v := by simp [mul_smul_comm,mul_div_assoc]

private def basisVec (i : Fin 5) : V := EuclideanSpace.single i 1

/-- Real trace coordinates, defined even for non-Hermitian inputs. -/
def R : Mat 4 →ₗ[ℝ] X where
  toFun H := (H.trace.re / 2, (WithLp.equiv 2 (Fin 5 → ℝ)).symm (fun i => pairing H (basisVec i)))
  map_add' H K := by
    apply Prod.ext
    · simp [add_div]
    · ext i
      simp [pairing,add_mul,add_div]
  map_smul' t H := by
    apply Prod.ext
    · simp [mul_div_assoc]
    · ext i
      simp [pairing,smul_mul_assoc,mul_div_assoc]

theorem R_time (H : Mat 4) : (R H).1 = H.trace.re / 2 := rfl

theorem R_inner (H : Mat 4) (v : V) :
    ⟪v,(R H).2⟫ = (H * gamma v).trace.re / 2 := by
  have e : v = ∑ i, v i • basisVec i := by
    ext j
    simp [basisVec,Fin.sum_univ_succ]
    fin_cases j <;> simp
  change ⟪v,(R H).2⟫ = pairing H v
  rw [e,sum_inner,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,map_smul,smul_eq_mul]
  simp only [basisVec,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

private theorem trace_square (v : V) :
    (gamma v * gamma v).trace.re = 4 * ‖v‖^2 := by
  rw [gamma_sq,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,Matrix.trace_one]
  norm_num
  ring

theorem gamma_pair (v w : V) :
    (gamma v * gamma w).trace.re = 4 * ⟪v,w⟫ := by
  have e := trace_square (v+w)
  rw [map_add,add_mul,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_add,Matrix.trace_mul_comm (gamma w) (gamma v),
    Complex.add_re,Complex.add_re,Complex.add_re,trace_square,trace_square,
    norm_add_sq_real] at e
  linarith

theorem J_trace (x : X) : (J x).trace = 2 * (x.1 : ℂ) := by
  rw [J_apply,Matrix.trace_smul,Matrix.trace_add,gamma_trace,Matrix.trace_smul,Matrix.trace_one]
  norm_num [Complex.real_smul]
  ring

theorem R_J (x : X) : R (J x) = x := by
  apply Prod.ext
  · rw [R_time,J_trace]
    simp
  · apply ext_inner_left ℝ
    intro v
    rw [R_inner,J_apply,smul_mul_assoc,add_mul,smul_mul_assoc,one_mul,
      Matrix.trace_smul,Matrix.trace_add,Matrix.trace_smul,gamma_trace,smul_zero,zero_add,
      Complex.smul_re,smul_eq_mul,gamma_pair,real_inner_comm]
    ring

theorem R_one : R 1 = ((2:ℝ), (0:V)) := by
  rw [← R_J (2,0)]
  congr 1
  simp [J_apply,← mul_smul]

end ConeStability.Spin
