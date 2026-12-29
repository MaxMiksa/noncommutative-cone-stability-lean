import NoncommutativeConeStability.Singular
import Mathlib.Analysis.InnerProductSpace.l2Space

open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace ConeStability.Singular
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : ℕ → H}

def complexDiagonal (e : ℕ → H) (T : Op H) (n : ℕ) := ⟪e n,T (e n)⟫

theorem limitComplex (he : Orthonormal ℂ e) (T : Op H) :
    ∃ z : ℂ, Tendsto (complexDiagonal e T) (tailU : Filter ℕ) (𝓝 z) ∧ ‖z‖ ≤ ‖T‖ := by
  have h : Metric.closedBall (0:ℂ) ‖T‖ ∈ tailU.map (complexDiagonal e T) := by
    change _ ∈ (↑(tailU.map (complexDiagonal e T)) : Filter ℂ)
    rw [Ultrafilter.coe_map,Filter.mem_map]
    apply Eventually.of_forall
    intro n
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (norm_inner_le_norm _ _).trans
    simpa [he.1 n] using T.le_opNorm (e n)
  obtain ⟨a,ha,ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ h
  rw [Ultrafilter.coe_map] at ht
  exact ⟨a,ht,by simpa [Metric.mem_closedBall] using ha⟩

def singularForm (he : Orthonormal ℂ e) : Op H →ₗ[ℂ] ℂ where
  toFun T := (limitComplex he T).choose
  map_add' T S := by
    apply tendsto_nhds_unique (limitComplex he (T+S)).choose_spec.1
    apply ((limitComplex he T).choose_spec.1.add (limitComplex he S).choose_spec.1).congr'
    exact Eventually.of_forall fun n => by simp [complexDiagonal,inner_add_right]
  map_smul' r T := by
    apply tendsto_nhds_unique (limitComplex he (r • T)).choose_spec.1
    apply ((limitComplex he T).choose_spec.1.const_mul r).congr'
    exact Eventually.of_forall fun n => by simp [complexDiagonal,inner_smul_right]

def singularState (he : Orthonormal ℂ e) : Op H →L[ℂ] ℂ :=
  (singularForm he).mkContinuous 1 fun T =>
    (limitComplex he T).choose_spec.2.trans_eq (one_mul _).symm

theorem singularReal (he : Orthonormal ℂ e) (T : Op H) :
    (singularState he T).re = omega he T :=
  tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp
    (limitComplex he T).choose_spec.1) (omega_limit he T)

theorem singularSymmetric (he : Orthonormal ℂ e) {T : Op H} (ht : Symmetric T) :
    singularState he T = (omega he T : ℂ) := by
  apply tendsto_nhds_unique (limitComplex he T).choose_spec.1
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (omega_limit he T)).congr'
  apply Eventually.of_forall
  intro n
  have eq : star ⟪e n,T (e n)⟫ = ⟪e n,T (e n)⟫ :=
    (inner_conj_symm _ _).trans (ht _ _)
  have im := congrArg Complex.im eq
  rw [Complex.star_def,Complex.conj_im] at im
  change (⟪e n,T (e n)⟫.re : ℂ) = ⟪e n,T (e n)⟫
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  linarith

theorem singularVanishes (he : Orthonormal ℂ e) (T : Op H)
    (hc : IsCompact (closure (T '' Metric.closedBall 0 1))) : singularState he T = 0 := by
  have h : IsCompact (closure ((Complex.I • T) '' Metric.closedBall 0 1)) := by
    have k := hc.image (continuous_const.smul continuous_id :
      Continuous (fun x : H => Complex.I • x))
    apply k.of_isClosed_subset isClosed_closure
    apply closure_minimal _ k.isClosed
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨T x,subset_closure ⟨x,hx,rfl⟩,rfl⟩
  have m := (singularReal he _).trans (omega_compact he _ h)
  rw [map_smul,smul_eq_mul,Complex.mul_re,Complex.I_re,Complex.I_im] at m
  apply Complex.ext
  · exact (singularReal he T).trans (omega_compact he T hc)
  · simp at m; exact m

abbrev SequenceHilbert := lp (fun _ : ℕ => ℂ) 2
def standard : HilbertBasis ℕ ℂ SequenceHilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

theorem sequenceCounterexample :
    ∃ f : Op SequenceHilbert →L[ℂ] ℂ, f 1 = 1 ∧
      (∀ T, Symmetric T → Positive T → ∃ a : ℝ, 0 ≤ a ∧ f T = a) ∧
      (∀ T : Op SequenceHilbert, IsCompact (closure (T '' Metric.closedBall 0 1)) → f T = 0) ∧
      (∀ A B, f (A+B)-f A-f B = 0) ∧
      ∃ w : Op SequenceHilbert →ₗ[ℝ] ℝ, (∀ T, (f T).re = w T) ∧
        State w ∧ ¬ Normal standard w ∧ ∀ D, Density standard D →
          ∃ g, TracePairing standard D g ∧ State g ∧ Normal standard g ∧
            gap Effect w g = 1 ∧ gap Ball w g = 2 := by
  have he := standard.orthonormal
  have hd := standard.dense_span
  refine ⟨singularState he,?_,?_,singularVanishes he,?_,omega he,singularReal he,
    omega_state he,omega_not_normal he,?_⟩
  · rw [singularSymmetric he (show Symmetric (1:Op SequenceHilbert) from fun x y => rfl),
      (omega_state he).1,Complex.ofReal_one]
  · intro T ht hp
    exact ⟨_,(omega_state he).2 T hp,singularSymmetric he ht⟩
  · intro A B; rw [map_add,add_sub_cancel_left,sub_self]
  intro D hD
  obtain ⟨hg,ht⟩ := density_state he hd hD
  exact ⟨_,ht,hg,normal_of_trace he hg ht,density_distances he hd hD⟩

end ConeStability.Singular
