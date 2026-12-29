import NoncommutativeConeStability.FiniteDepth
import NoncommutativeConeStability.Extended

noncomputable section
namespace ConeStability.FiniteDepth
open Effects Finset
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {u : X} {v : X → ℝ} {ε : ℝ}

theorem shortUpper (a : ConeData C E) (o : OrderUnit C u)
    (h : Input E u v ε) {ι : Type} (x : ι → X) (p : ι → ℝ)
    (hx : ∀ i, E (x i)) (hp : ∀ i, 0 ≤ p i)
    (s : Finset ι) {k : ℕ} (hs : s.card ≤ 2^k) :
    ∑ i ∈ s, p i * (v (x i) - (4*k+4)*ε) ≤ ‖∑ i ∈ s, p i • x i‖ := by
  have he := (abs_nonneg _).trans h.near
  have hu := h.upper (interval_of_unit a o)
  obtain ⟨F,hom,err⟩ := homogeneous_approx a h.defect he (B:=1+2*ε)
    (fun y hy => by rw [abs_of_nonneg (h.nonneg y hy)]; exact hu y hy)
  have z : F 0 = 0 := by simpa using hom 0 0 le_rfl a.zero
  have top (y : X) (hy : C y) : F y ≤ (1+3*ε)*‖y‖ := by
    by_cases e : y = 0
    · simp [e,z]
    have t := norm_pos_iff.mpr e
    have i := scaled_member a hy t le_rfl
    have f : F (‖y‖⁻¹ • y) ≤ 1+3*ε := by
      linarith only [hu _ i,(abs_le.mp (err _ i)).1]
    rw [hom _ _ (inv_nonneg.mpr t.le) hy,inv_mul_le_iff₀ t,mul_comm] at f
    exact f
  have pos (i) := a.scale _ _ (hp i) ((a.effects _).mp (hx i)).1
  have size : ∑ i ∈ s, ‖p i • x i‖ ≤ ∑ i ∈ s, p i := by
    apply sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_of_nonneg (hp i)]
    exact mul_le_of_le_one_right (hp i) ((a.effects _).mp (hx i)).2
  have b := binary a.zero a.add (show 0 ≤ 4*ε by positivity) z
    (fun y t hy ht => (homogeneous_defect a h.defect hom err y t hy ht).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))) pos k s hs
  have leaf : ∑ i ∈ s, p i * (v (x i) - (4*k+4)*ε) ≤
      ∑ i ∈ s, (F (p i • x i) - p i*((4*k+3)*ε)) := by
    apply sum_le_sum
    intro i _
    rw [hom _ _ (hp i) ((a.effects _).mp (hx i)).1,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    linarith only [(abs_le.mp (err _ (hx i))).2]
  rw [sum_sub_distrib,← sum_mul] at leaf
  have ns := (norm_sum_le s (fun i => p i • x i)).trans size
  linarith only [leaf,(abs_le.mp b).1,top _ (cone_sum a s _ pos),
    mul_le_mul_of_nonneg_left ns he,
    mul_le_mul_of_nonneg_left size (show 0 ≤ (k:ℝ)*ε by positivity)]

theorem stateDepthDirect [Module.Finite ℝ X] (a : ConeData C E) (o : OrderUnit C u)
    {k : ℕ} (dim : Module.finrank ℝ X + 1 ≤ 2^k) :
    StateBound E u (4*k+6) := by
  intro v ε h
  have bound : WeightedUpper E v ((4*k+4)*ε) := by
    intro ι _ x p hx hp hw
    let b := (4*(k:ℝ)+4)*ε
    obtain ⟨s,c,hs,hc,e⟩ := Diagonal.compressSum univ
      (fun i => (p i • x i,p i*(v (x i)-b)))
    rw [Module.finrank_prod,Module.finrank_self] at hs
    have g := shortUpper a o h x (fun i => c i*p i) hx
      (fun i => mul_nonneg (hc i) (hp i)) s (hs.trans dim)
    have ef := congrArg Prod.fst e
    have eg := congrArg Prod.snd e
    simp only [Prod.fst_sum,Prod.smul_fst,Prod.snd_sum,Prod.smul_snd,smul_eq_mul,
      smul_smul,← mul_assoc] at ef eg
    change ∑ i ∈ s, c i*p i * (v (x i)-b) ≤ _ at g
    dsimp only at g
    rw [ef,eg] at g
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hw,one_mul] at g
    exact sub_le_iff_le_add.mp g
  obtain ⟨ρ,t,_,q⟩ := weighted_state a o h bound
  exact ⟨ρ,t,fun x hx => (q x hx).trans_eq (by ring)⟩

open Trees
open scoped Matrix.L2OpNorm ComplexOrder Matrix
attribute [local instance] Effects.densityMatrixAlgebra

theorem densityDirect {n : ℕ} [NeZero n] (h : n ≤ 724) :
    MatrixDensityBound n 82 ∧ best (MatrixDensityBound n) < 84.412 := by
  letI := finiteSelf (Mat n)
  have dim : Module.finrank ℝ (selfAdjoint (Mat n)) + 1 ≤ 2^19 :=
    (Nat.add_le_add_right ((matrixDim n).trans (Nat.mul_le_mul h h)) 1).trans (by norm_num)
  have t := matrix_density_iff.mpr (density_bound_iff.mpr
    (stateDepthDirect algebra_cone algebra_order_unit dim))
  norm_num at t
  exact ⟨t,(best_le (by norm_num) t).trans_lt (by norm_num)⟩

end ConeStability.FiniteDepth
