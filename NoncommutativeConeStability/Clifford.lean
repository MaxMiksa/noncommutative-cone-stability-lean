import NoncommutativeConeStability.CliffordMaps

noncomputable section
namespace ConeStability.Spin
open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix RealInnerProductSpace

local instance : CStarAlgebra (Mat 4) where
  norm_mul_self_le := CStarRing.norm_mul_self_le

private lemma matrix_order (H : Mat 4) : 0 ≤ H ↔ psd H := by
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

private lemma trace_pos (H : Mat 4) (hH : psd H) : 0 ≤ H.trace.re := by
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have h := Matrix.PosSemidef.re_dotProduct_nonneg hH (Pi.single i 1)
  simpa [Matrix.mulVec_single,dotProduct,Pi.single_apply] using h

private lemma pairing_pos (H K : Mat 4) (hH : psd H) (hK : 0 ≤ K) :
    0 ≤ (H * K).trace.re := by
  obtain ⟨Y,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hH
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact trace_pos _ (Matrix.PosSemidef.mul_mul_conjTranspose_same ((matrix_order K).mp hK) Y)

theorem J_pos (x : X) (hx : pos x) : psd (J x) := by
  apply (matrix_order _).mp
  rw [J_apply]
  apply smul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)
  have h := (gamma_star x.2).neg_algebraMap_norm_le_self
  rw [gamma_norm,Algebra.algebraMap_eq_smul_one] at h
  apply neg_le_iff_add_nonneg'.mp
  exact (neg_le_neg (smul_le_smul_of_nonneg_right hx zero_le_one)).trans h

theorem R_pos (H : Mat 4) (hH : psd H) : pos (R H) := by
  let v := (R H).2
  have k := (gamma_star v).le_algebraMap_norm_self
  rw [gamma_norm,Algebra.algebraMap_eq_smul_one] at k
  have e := pairing_pos H _ hH (sub_nonneg.mpr k)
  rw [mul_sub,mul_smul_comm,mul_one,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul] at e
  have u : ‖v‖^2 = (H * gamma v).trace.re / 2 := by
    rw [← R_inner]
    exact (real_inner_self_eq_norm_sq v).symm
  change ‖v‖ ≤ (R H).1
  rw [R_time]
  rcases (norm_nonneg v).eq_or_lt with h|h
  · rw [← h]
    exact div_nonneg (trace_pos H hH) (by norm_num)
  · apply le_of_mul_le_mul_left _ h
    nlinarith only [e,u]

theorem R_size (H : Mat 4) (hH : psd H) : size (R H) ≤ ‖H‖ := by
  have k := (IsSelfAdjoint.of_nonneg ((matrix_order H).mpr hH)).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at k
  have e := R_pos _ ((matrix_order _).mp (sub_nonneg.mpr k))
  rw [map_sub,map_smul,R_one] at e
  simp only [pos,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_zero,zero_sub,norm_neg,smul_eq_mul] at e
  unfold size
  linarith

theorem J_norm (x : X) (hx : pos x) : ‖J x‖ = size x := by
  apply le_antisymm
  · rw [J_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    have h := norm_add_le (x.1 • (1 : Mat 4)) (gamma x.2)
    rw [norm_smul,norm_one,mul_one,Real.norm_of_nonneg ((norm_nonneg x.2).trans hx),
      gamma_norm] at h
    unfold size
    linarith
  · simpa only [R_J] using R_size (J x) (J_pos x hx)

end ConeStability.Spin
