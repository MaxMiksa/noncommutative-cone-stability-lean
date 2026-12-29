import NoncommutativeConeStability.EnvelopeBisector

noncomputable section
namespace ConeStability.Two.Envelope
open FiveRays.Bloch AxisModel Finset
open scoped RealInnerProductSpace

variable {P : Hermitian → Prop} {F : Hermitian → ℝ} {δ A B : ℝ}

/-- Conversion from trace-one leaves to an inequality separately homogeneous
in the two inputs. No choice of a normalized zero leaf is needed. -/
private theorem weighted
    (pos : ∀ x, P x → cone x)
    (sm : ∀ (r : ℝ) x, 0 ≤ r → P x → P (r • x))
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (pair : ∀ x y, P x → P y → trace x = 1 → trace y = 1 →
      |F x-F y| ≤ 2*δ*(A+B*((‖x‖+‖y‖-1)/2-2*⟪vec x,vec y⟫)))
    (x y : Hermitian) (hx : P x) (hy : P y) :
    trace y * F x - trace x * F y ≤
      δ*(2*A*trace x*trace y+B*(‖x‖*trace y+trace x*‖y‖-trace x*trace y-4*⟪vec x,vec y⟫)) := by
  have zero : F 0 = 0 := by simpa using hom 0 0 le_rfl (by simp [cone])
  by_cases ex : x = 0
  · simp [ex,zero]
  by_cases ey : y = 0
  · simp [ey,zero]
  have px := (norm_pos_iff.mpr ex).trans_le (range (pos _ hx)).1
  have py := (norm_pos_iff.mpr ey).trans_le (range (pos _ hy)).1
  let X := (trace x)⁻¹ • x
  let Y := (trace y)⁻¹ • y
  have hX : P X := sm _ _ (inv_pos.mpr px).le hx
  have hY : P Y := sm _ _ (inv_pos.mpr py).le hy
  have tx : trace X = 1 := by
    unfold X
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ px.ne']
  have ty : trace Y = 1 := by
    unfold Y
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ py.ne']
  have rx : trace x • X = x := by
    unfold X
    rw [smul_smul,mul_inv_cancel₀ px.ne',one_smul]
  have ry : trace y • Y = y := by
    unfold Y
    rw [smul_smul,mul_inv_cancel₀ py.ne',one_smul]
  have fx : F x = trace x * F X := (congrArg F rx.symm).trans (hom _ X px.le (pos _ hX))
  have fy : F y = trace y * F Y := (congrArg F ry.symm).trans (hom _ Y py.le (pos _ hY))
  have nx : ‖x‖ = trace x * ‖X‖ := by
    calc
      _ = ‖trace x • X‖ := congrArg norm rx.symm
      _ = _ := by rw [norm_smul,Real.norm_of_nonneg px.le]
  have ny : ‖y‖ = trace y * ‖Y‖ := by
    calc
      _ = ‖trace y • Y‖ := congrArg norm ry.symm
      _ = _ := by rw [norm_smul,Real.norm_of_nonneg py.le]
  have vx : vec x = trace x • vec X := (congrArg vec rx.symm).trans (map_smul _ _ _)
  have vy : vec y = trace y • vec Y := (congrArg vec ry.symm).trans (map_smul _ _ _)
  rw [fx,fy,nx,ny,vx,vy,real_inner_smul_left,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (pair X Y hX hY tx ty)) (mul_pos px py).le]

variable {ι : Type} {v : ι → Hermitian}

/-- Independent averaging in homogeneous coordinates. -/
theorem momentBound
    (pos : ∀ x, P x → cone x)
    (sm : ∀ (r : ℝ) x, 0 ≤ r → P x → P (r • x))
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (pair : ∀ x y, P x → P y → trace x = 1 → trace y = 1 →
      |F x-F y| ≤ 2*δ*(A+B*((‖x‖+‖y‖-1)/2-2*⟪vec x,vec y⟫)))
    (s t : Finset ι) (hv : ∀ i, P (v i))
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    let S := ∑ i ∈ s, v i
    trace S * ((∑ i ∈ s, F (v i))-(∑ i ∈ t, F (v i))) ≤
      δ*(2*A*trace S*trace S+B*((∑ i ∈ s, ‖v i‖)*trace S+
        trace S*(∑ i ∈ t, ‖v i‖)-trace S*trace S-4*‖vec S‖^2)) := by
  have h := sum_le_sum (s := s) fun i _ => sum_le_sum (s := t) fun j _ =>
    weighted pos sm hom pair _ _ (hv i) (hv j)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,← inner_sum,
    ← sum_inner,← map_sum,← eq,real_inner_self_eq_norm_sq] at h
  dsimp only
  linarith only [h]

theorem sumCone (s : Finset ι) (hv : ∀ i, cone (v i)) : cone (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cone]
  | @insert i s hi ih => rw [sum_insert hi]; exact cone_add (hv i) ih

theorem sumTrace (s : Finset ι) (hv : ∀ i, Ray (v i)) :
    ∑ i ∈ s, ‖v i‖ = trace (∑ i ∈ s, v i) := by
  rw [map_sum]
  exact sum_congr rfl fun i _ => (hv i).norm

end ConeStability.Two.Envelope
