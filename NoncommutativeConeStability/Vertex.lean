import NoncommutativeConeStability.Dyadic

noncomputable section
open Finset Set Filter Topology
namespace ConeStability.Dyadic
open Effects
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {u : X} {v : X → ℝ} {ε : ℝ}

private theorem pair_algebra {R t e p m z y V A B : ℝ}
    (hr : 1 ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : 0 ≤ e)
    (hp : 2*z ≤ A-B + p + 2*e)
    (hm : p ≤ y+2*e)
    (hy : y - ((R+1)⁻¹*(2*t))*m ≤ (1+(R+1)⁻¹*(2*t))*e)
    (hz : (R+1)⁻¹*V-z ≤ (1+(R+1)⁻¹)*e) (hu : m ≤ 1+e) :
    V ≤ t + (7/2*(R+1)+3)*e + (R+1)/2*(A-B) := by
  have h : 0 < R+1 := by linarith
  have eq := mul_inv_cancel₀ h.ne'
  have k : 2*((R+1)⁻¹*V) ≤ A-B + ((R+1)⁻¹*(2*t))*m +
      (7+(R+1)⁻¹*(2*t)+2*(R+1)⁻¹)*e := by linarith
  have l := mul_le_mul_of_nonneg_left k h.le
  linarith [congrArg (fun r : ℝ => r*V) eq,congrArg (fun r : ℝ => r*t*m) eq,
    congrArg (fun r : ℝ => r*t*e) eq,congrArg (fun r : ℝ => r*e) eq,
    mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_right ht' he]

/-- The two copies of a single effect, centered at the same mean. -/
theorem vertex (a : ConeData C E) (o : OrderUnit C u) (h : Input E u v ε)
    {R : ℝ} (hr : 1 ≤ R) {M x : X} (hM : E M) (hx : E x) :
    v x ≤ ‖M‖ + (7/2*(R+1)+3)*ε +
      (R+1)/2*(v (shifted u R (x-M)) - v (shifted u R (M-x))) := by
  let t := ‖M‖
  let s := (R+1)⁻¹
  have ht : 0 ≤ t := norm_nonneg M
  have ht' : t ≤ 1 := ((a.effects _).mp hM).2
  have hT : 0 < R+1 := by linarith
  have hs : 0 ≤ s := (inv_pos.mpr hT).le
  have eq : s*(R+1) = 1 := inv_mul_cancel₀ hT.ne'
  have scale {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ R+1) : s*r ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs lo,(mul_le_mul_of_nonneg_left hi hs).trans_eq eq⟩
  have i := interval_of_unit a o
  have em := shift_effect a o hr (x := -M) (by rw [norm_neg]; exact ht')
  have ep := shift_effect a o hr (x := M) ht'
  have h2 := scale (show 0 ≤ 2*t by linarith) (by linarith)
  have e2 := scale_effect a i.unit h2
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs,by nlinarith⟩
  have ex := scale_effect a hx hs'
  have pm := shift_effect a o hr (diff_le_one a o hx hM)
  have mp := shift_effect a o hr (diff_le_one a o hM hx)
  have plus : shifted u R (-M)+s • x = shifted u R (x-M) := by
    unfold shifted s
    rw [← smul_add]
    congr 1
    abel
  have minus : shifted u R (M-x)+s • x = shifted u R M := by
    unfold shifted s
    rw [← smul_add]
    congr 1
    abel
  have p := h.defect _ _ em ex (by rwa [plus])
  have m := h.defect _ _ mp ex (by rwa [minus])
  rw [plus] at p
  rw [minus] at m
  have sm : 0 ≤ s*2 := by positivity
  have cm := a.scale _ _ sm ((a.effects _).mp hM).1
  have eM : E ((s*2) • M) := by
    apply (a.effects _).mpr
    rw [norm_smul,Real.norm_of_nonneg sm,mul_assoc]
    exact ⟨cm,h2.2⟩
  have add : shifted u R (-M) + (s*2) • M = shifted u R M := by
    unfold shifted s
    rw [mul_smul,two_smul,← smul_add]
    congr 1
    abel
  have d := h.defect _ _ em eM (by rwa [add])
  rw [add] at d
  have cz := a.scale _ _ sm ((o.ball M t).mp le_rfl).2
  have add' : (s*2) • M + (s*2) • (t • u - M) = (s*(2*t)) • u := by
    rw [← smul_add,add_sub_cancel,smul_smul,mul_assoc]
  have ez : E ((s*2) • (t • u - M)) := by
    have htotal := ((a.effects _).mp (add'.symm ▸ e2 : E ((s*2) • M + (s*2) • (t • u - M)))).2
    rw [add_comm] at htotal
    exact (a.effects _).mpr ⟨cz,(a.mono _ _ cz cm).trans htotal⟩
  have comp := h.defect _ _ eM ez (by rwa [add'])
  rw [add'] at comp
  refine pair_algebra (p := v (shifted u R M) - v (shifted u R (-M)))
    (m := v u) (z := v (s • x)) (y := v ((s*(2*t)) • u)) hr ht ht'
    ((abs_nonneg _).trans h.near) ?_ ?_ (abs_le.mp (radial_input a o h i.unit h2)).2 ?_ ?_
  · linarith only [(abs_le.mp p).1,(abs_le.mp m).1]
  · linarith only [(abs_le.mp d).2,(abs_le.mp comp).1,h.nonneg _ ez]
  · change s*v x-v (s • x) ≤ (1+s)*ε
    linarith only [(abs_le.mp (radial_input a o h hx hs')).1]
  linarith only [(abs_le.mp h.near).2]

end ConeStability.Dyadic
