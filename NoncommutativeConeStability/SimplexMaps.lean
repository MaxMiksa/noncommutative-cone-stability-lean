import NoncommutativeConeStability.SimplexClifford
import NoncommutativeConeStability.Trees

noncomputable section

namespace ConeStability.SimplexClifford
variable {h : ℕ}
open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix RealInnerProductSpace

abbrev Cone (k : ℕ) := ℝ × Space k
def pos {k : ℕ} (x : Cone k) := ‖x.2‖ ≤ x.1
def size {k : ℕ} (x : Cone k) := (x.1 + ‖x.2‖)/2

def gamma : Space (h+1) →ₗ[ℝ] Mat (2^(h+1)) := (pencil (h+1)).G
theorem gamma_star (v : Space (h+1)) : IsSelfAdjoint (gamma v) :=
  (pencil (h+1)).starEq v
theorem gamma_sq (v : Space (h+1)) : gamma v * gamma v = ‖v‖^2 • (1 : Mat (2^(h+1))) :=
  (pencil (h+1)).square v
theorem gamma_trace (v : Space (h+1)) : (gamma v).trace = 0 := traceless v
theorem gamma_norm (v : Space (h+1)) : ‖gamma v‖ = ‖v‖ := by
  have t := Matrix.l2_opNorm_conjTranspose_mul_self (gamma v)
  have e : (gamma v)ᴴ = gamma v := gamma_star v
  rw [e,gamma_sq,norm_smul,norm_one,mul_one,
    Real.norm_of_nonneg (sq_nonneg _)] at t
  nlinarith [norm_nonneg (gamma v),norm_nonneg v]

/-- The spin factor in the complex recursive representation. -/
def J : Cone (h+1) →ₗ[ℝ] Mat (2^(h+1)) where
  toFun x := (2:ℝ)⁻¹ • (x.1 • (1 : Mat (2^(h+1))) + gamma x.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add,smul_add]
    abel
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,map_smul,RingHom.id_apply]
    rw [← smul_add,smul_comm]

theorem J_apply (x : Cone (h+1)) : J x = (2:ℝ)⁻¹ • (x.1 • (1 : Mat (2^(h+1))) + gamma x.2) := rfl

private def pairing (H : Mat (2^(h+1))) : Space (h+1) →ₗ[ℝ] ℝ where
  toFun v := (H * gamma v).trace.re / 2^h
  map_add' v w := by simp [mul_add,add_div]
  map_smul' t v := by simp [mul_smul_comm,mul_div_assoc]

private def basisVec (i : Index (h+1)) : Space (h+1) := EuclideanSpace.single i 1

/-- Real trace coordinates, defined even for non-Hermitian inputs. -/
def R : Mat (2^(h+1)) →ₗ[ℝ] Cone (h+1) where
  toFun H := (H.trace.re / 2^h, (WithLp.equiv 2 (Index (h+1) → ℝ)).symm (fun i => pairing H (basisVec i)))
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

theorem R_time (H : Mat (2^(h+1))) : (R H).1 = H.trace.re / 2^h := rfl

theorem R_inner (H : Mat (2^(h+1))) (v : Space (h+1)) :
    ⟪v,(R H).2⟫ = (H * gamma v).trace.re / 2^h := by
  have e : v = ∑ i, v i • basisVec i := by
    ext j
    change v j = (PiLp.proj 2 (fun _ : Index (h+1) => ℝ) j : Space (h+1) →L[ℝ] ℝ) (∑ i, v i • basisVec i)
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,basisVec,PiLp.proj_apply,EuclideanSpace.single_apply]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change ⟪v,(R H).2⟫ = pairing H v
  rw [e,sum_inner,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,map_smul,smul_eq_mul]
  simp only [basisVec,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

private theorem trace_square (v : Space (h+1)) :
    (gamma v * gamma v).trace.re = 2^(h+1) * ‖v‖^2 := by
  rw [gamma_sq,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,Matrix.trace_one]
  simp [pow_succ,← Complex.ofReal_ofNat,← Complex.ofReal_pow]
  ring

theorem gamma_pair (v w : Space (h+1)) :
    (gamma v * gamma w).trace.re = 2^(h+1) * ⟪v,w⟫ := by
  have e := trace_square (v+w)
  rw [map_add,add_mul,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_add,Matrix.trace_mul_comm (gamma w) (gamma v),
    Complex.add_re,Complex.add_re,Complex.add_re,trace_square,trace_square,
    norm_add_sq_real] at e
  linarith

theorem J_trace (x : Cone (h+1)) : (J x).trace = 2^h * (x.1 : ℂ) := by
  rw [J_apply,Matrix.trace_smul,Matrix.trace_add,gamma_trace,Matrix.trace_smul,Matrix.trace_one]
  simp [Complex.real_smul,pow_succ]
  ring

theorem R_J (x : Cone (h+1)) : R (J x) = x := by
  apply Prod.ext
  · rw [R_time,J_trace]
    simp [← Complex.ofReal_ofNat,← Complex.ofReal_pow]
  · apply ext_inner_left ℝ
    intro v
    rw [R_inner,J_apply,smul_mul_assoc,add_mul,smul_mul_assoc,one_mul,
      Matrix.trace_smul,Matrix.trace_add,Matrix.trace_smul,gamma_trace,smul_zero,zero_add,
      Complex.smul_re,smul_eq_mul,gamma_pair,real_inner_comm,pow_succ]
    field_simp
    ring

theorem R_one : R (h := h) 1 = ((2:ℝ), (0:Space (h+1))) := by
  rw [← R_J (h := h) (2,0)]
  congr 1
  simp [J_apply,← mul_smul]
end ConeStability.SimplexClifford

namespace ConeStability.SimplexClifford
variable {h : ℕ}
open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix RealInnerProductSpace

local instance : CStarAlgebra (Mat (2^(h+1))) where
  norm_mul_self_le := CStarRing.norm_mul_self_le

private lemma matrix_order (H : Mat (2^(h+1))) : 0 ≤ H ↔ psd H := by
  change 0 ≤ H ↔ Matrix.PosSemidef H
  rw [Matrix.posSemidef_iff_eq_transpose_mul_self]
  constructor
  · intro h
    refine ⟨CFC.sqrt H,?_⟩
    change H = star (CFC.sqrt H) * CFC.sqrt H
    rw [(IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq,CFC.sqrt_mul_sqrt_self _ h]
  · rintro ⟨y,hy⟩
    rw [hy]
    exact star_mul_self_nonneg y

private lemma trace_pos (H : Mat (2^(h+1))) (hH : psd H) : 0 ≤ H.trace.re := by
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have h := Matrix.PosSemidef.re_dotProduct_nonneg hH (Pi.single i 1)
  simpa [Matrix.mulVec_single,dotProduct,Pi.single_apply] using h

private lemma pairing_pos (H K : Mat (2^(h+1))) (hH : psd H) (hK : 0 ≤ K) :
    0 ≤ (H * K).trace.re := by
  obtain ⟨Y,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hH
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact trace_pos _ (Matrix.PosSemidef.mul_mul_conjTranspose_same ((matrix_order K).mp hK) Y)

theorem J_pos (x : Cone (h+1)) (hx : pos x) : psd (J x) := by
  apply (matrix_order _).mp
  rw [J_apply]
  apply smul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)
  have h := (gamma_star x.2).neg_algebraMap_norm_le_self
  rw [gamma_norm,Algebra.algebraMap_eq_smul_one] at h
  apply neg_le_iff_add_nonneg'.mp
  exact (neg_le_neg (smul_le_smul_of_nonneg_right hx zero_le_one)).trans h

theorem R_pos (H : Mat (2^(h+1))) (hH : psd H) : pos (R H) := by
  let v := (R H).2
  have k := (gamma_star v).le_algebraMap_norm_self
  rw [gamma_norm,Algebra.algebraMap_eq_smul_one] at k
  have e := pairing_pos H _ hH (sub_nonneg.mpr k)
  rw [mul_sub,mul_smul_comm,mul_one,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul] at e
  have u : ‖v‖^2 = (H * gamma v).trace.re / 2^h := by
    rw [← R_inner]
    exact (real_inner_self_eq_norm_sq v).symm
  change ‖v‖ ≤ (R H).1
  rw [R_time]
  rcases (norm_nonneg v).eq_or_lt with h|hv
  · rw [← h]
    exact div_nonneg (trace_pos H hH) (by positivity)
  · apply le_of_mul_le_mul_left _ hv
    rw [eq_div_iff (by positivity : (2:ℝ)^h ≠ 0)] at u
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < 2^h)]
    nlinarith only [e,u]

theorem R_size (H : Mat (2^(h+1))) (hH : psd H) : size (R H) ≤ ‖H‖ := by
  have k := (IsSelfAdjoint.of_nonneg ((matrix_order H).mpr hH)).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at k
  have e := R_pos _ ((matrix_order _).mp (sub_nonneg.mpr k))
  rw [map_sub,map_smul,R_one] at e
  simp only [pos,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_zero,zero_sub,norm_neg,smul_eq_mul] at e
  unfold size
  linarith

theorem J_norm (x : Cone (h+1)) (hx : pos x) : ‖J x‖ = size x := by
  apply le_antisymm
  · rw [J_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    have h := norm_add_le (x.1 • (1 : Mat (2^(h+1)))) (gamma x.2)
    rw [norm_smul,norm_one,mul_one,Real.norm_of_nonneg ((norm_nonneg x.2).trans hx),
      gamma_norm] at h
    unfold size
    linarith
  · simpa only [R_J] using R_size (J x) (J_pos x hx)
end ConeStability.SimplexClifford
