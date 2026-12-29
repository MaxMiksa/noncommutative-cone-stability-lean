import NoncommutativeConeStability.Outer
import NoncommutativeConeStability.Averages
import NoncommutativeConeStability.AxisModel

namespace ConeStability.Two
open FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix
open AxisModel

theorem quadrilateral {a b c d p q r : ℝ}
    (hd : 0 ≤ a+b+c+d)
    (h1 : p ≤ a+b) (h2 : p ≤ d+c)
    (h3 : q ≤ a+c) (h4 : q ≤ d+b)
    (h5 : r ≤ b+c) (h6 : r ≤ d+a)
    (eq : p^2+q^2+r^2 = a^2+b^2+c^2+d^2) : p+q+r ≤ a+b+c+d := by
  rcases hd.eq_or_lt with h|h
  · linarith
  apply le_of_mul_le_mul_left _ h
  linarith only [eq,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4),
    mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h6)]

theorem hlawka (x y z : Hermitian) (hx : cone x) (hy : cone y) (hz : cone z) :
    ‖x+y‖ + ‖x+z‖ + ‖y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖ := by
  have eq : ‖(x+y).snd‖^2 + ‖(x+z).snd‖^2 + ‖(y+z).snd‖^2 =
      ‖x.snd‖^2 + ‖y.snd‖^2 + ‖z.snd‖^2 + ‖(x+y+z).snd‖^2 := by
    simp only [space_sq,map_add]
    ring
  have l (u v w : Hermitian) : ‖(u+v).snd‖ ≤ ‖(u+v+w).snd‖ + ‖w.snd‖ := by
    simpa only [WithLp.add_snd,add_sub_cancel_right] using
      norm_sub_le (u.snd+v.snd+w.snd) w.snd
  have a := l x z y
  have b := l y z x
  rw [show x+z+y = x+y+z by abel] at a
  rw [show y+z+x = x+y+z by abel] at b
  have e := quadrilateral (by positivity) (norm_add_le x.snd y.snd) (l x y z)
    (norm_add_le x.snd z.snd) a (norm_add_le y.snd z.snd) b eq
  rw [positive_norm (cone_add hx hy),positive_norm (cone_add hx hz),
    positive_norm (cone_add hy hz),positive_norm hx,positive_norm hy,positive_norm hz,
    positive_norm (cone_add (cone_add hx hy) hz)]
  simp only [map_add,WithLp.add_snd] at e ⊢
  linarith

theorem blochUpper : ConeBound cone (20009/15027) := by
  have zero : cone 0 := by simp [cone]
  have sm := fun (a : ℝ) (x : Hermitian) (ha : 0 ≤ a) (hx : cone x) => cone_smul ha hx
  have add := fun (x y : Hermitian) (hx : cone x) (hy : cone y) => cone_add hx hy
  apply upperTwo cone zero sm add _ _ (nearBound sm add zero axis_nonempty) hlawka
  · intro x y hx hy e
    have h := monotone hx hy
    rw [e,norm_zero] at h
    exact norm_le_zero_iff.mp h
  · rw [(WithLp.linearEquiv 1 ℝ (ℝ × Space)).finrank_eq,Module.finrank_prod,
      (WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq,Module.finrank_prod,
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq,Module.finrank_prod,Module.finrank_self]

theorem matrixUpper : ConeBound (@psd 2) (20009/15027) := by
  intro F δ hd hom defect
  obtain ⟨l,hl⟩ := blochUpper (fun x => F (encode x)) δ hd
    (by intro t x ht hx; dsimp only; rw [map_smul]; exact hom _ _ ht (encode_pos hx))
    (by
      intro x y hx hy
      have d := defect _ _ (encode_pos hx) (encode_pos hy)
      rw [← map_add,encode_norm (cone_add hx hy)] at d
      exact d)
  refine ⟨l.comp decode,fun x hx => ?_⟩
  have e := encode_decode (Matrix.PosSemidef.isHermitian hx)
  have p : cone (decode x) := decode_pos (by rw [e]; exact hx)
  have t := hl _ p
  rw [e,← encode_norm p,e] at t
  exact t

theorem strictTwo :
    IsLeast {K : ℝ | ConeBound (fun x : Fin 2 → ℝ => 0 ≤ x) K} (1/2) ∧
    ConeBound (@psd 2) (20009/15027) ∧
    ∀ K, ConeBound (@psd 2) K → (1:ℝ)/2 < 41/40 ∧ 41/40 ≤ K :=
  ⟨Diagonal.exactTwo,matrixUpper,fun _ h => ⟨by norm_num,matrix_lower_all le_rfl h⟩⟩

theorem strictThree :
    ConeBound (fun x : Fin 3 → ℝ => 0 ≤ x) 1 ∧
    ∀ K, ConeBound (@psd 3) K → (1:ℝ) < 41/40 ∧ 41/40 ≤ K :=
  ⟨Diagonal.upperThree,fun _ h => ⟨by norm_num,matrix_lower_all (by decide) h⟩⟩

end ConeStability.Two
