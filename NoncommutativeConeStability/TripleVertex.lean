import NoncommutativeConeStability.State

noncomputable section
open Finset Set Filter Topology
namespace ConeStability.Triple
open Effects
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {u : X} {v : X → ℝ} {ε : ℝ}

private theorem pair_algebra {T t e p m z y V A B : ℝ}
    (hr : 1 ≤ T) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : 0 ≤ e)
    (hp : 2*z ≤ A-B + p + 2*e)
    (hm : p ≤ y+2*e)
    (hy : y - (T⁻¹*(2*t))*m ≤ (1+T⁻¹*(2*t))*e)
    (hz : T⁻¹*V-z ≤ (1+T⁻¹)*e) (hu : m ≤ 1+e) :
    V ≤ t + (7/2*T+3)*e + T/2*(A-B) := by
  have h : 0 < T := by linarith
  have eq := mul_inv_cancel₀ h.ne'
  have k : 2*(T⁻¹*V) ≤ A-B + (T⁻¹*(2*t))*m +
      (7+T⁻¹*(2*t)+2*T⁻¹)*e := by linarith
  have l := mul_le_mul_of_nonneg_left k h.le
  linarith [congrArg (fun r : ℝ => r*V) eq,congrArg (fun r : ℝ => r*t*m) eq,
    congrArg (fun r : ℝ => r*t*e) eq,congrArg (fun r : ℝ => r*e) eq,
    mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_right ht' he]

def translate (u : X) (R T : ℝ) (x : X) := T⁻¹ • (R • u + x)

theorem member (a : ConeData C E) (o : OrderUnit C u) {R T : ℝ} (hr : 1 ≤ R)
    (ht : R+1 ≤ T) {x : X} (hx : ‖x‖ ≤ 1) : E (translate u R T x) := by
  apply scaled_member a ((o.ball _ _).mp (hx.trans hr)).1 (by linarith)
  have e : ‖R • u‖ = R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ R),o.norm,mul_one]
  linarith [norm_add_le (R • u) x]

/-- The two copies of a single effect, centered at the same mean. -/
theorem vertex (a : ConeData C E) (o : OrderUnit C u) (h : Input E u v ε)
    {R T : ℝ} (hr : 1 ≤ R) (hRT : R+1 ≤ T) {M x : X} (hM : E M) (hx : E x) :
    v x ≤ ‖M‖ + (7/2*T+3)*ε +
      T/2*(v (translate u R T (x-M)) - v (translate u R T (M-x))) := by
  let t := ‖M‖
  let s := T⁻¹
  have ht : 0 ≤ t := norm_nonneg M
  have ht' : t ≤ 1 := ((a.effects _).mp hM).2
  have hT : 0 < T := by linarith
  have hs : 0 ≤ s := (inv_pos.mpr hT).le
  have eq : s*T = 1 := inv_mul_cancel₀ hT.ne'
  have scale {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ T) : s*r ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs lo,(mul_le_mul_of_nonneg_left hi hs).trans_eq eq⟩
  have i := interval_of_unit a o
  have em := member a o hr hRT (x := -M) (by rw [norm_neg]; exact ht')
  have ep := member a o hr hRT (x := M) ht'
  have h2 := scale (show 0 ≤ 2*t by linarith) (by linarith)
  have e2 := scale_effect a i.unit h2
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs,by nlinarith⟩
  have ex := scale_effect a hx hs'
  have pm := member a o hr hRT (diff_le_one a o hx hM)
  have mp := member a o hr hRT (diff_le_one a o hM hx)
  have plus : translate u R T (-M)+s • x = translate u R T (x-M) := by
    unfold translate s
    rw [← smul_add]
    congr 1
    abel
  have minus : translate u R T (M-x)+s • x = translate u R T M := by
    unfold translate s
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
  have add : translate u R T (-M) + (s*2) • M = translate u R T M := by
    unfold translate s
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
  refine pair_algebra (p := v (translate u R T M) - v (translate u R T (-M)))
    (m := v u) (z := v (s • x)) (y := v ((s*(2*t)) • u)) (by linarith : 1 ≤ T) ht ht'
    ((abs_nonneg _).trans h.near) ?_ ?_ (abs_le.mp (radial_input a o h i.unit h2)).2 ?_ ?_
  · linarith only [(abs_le.mp p).1,(abs_le.mp m).1]
  · linarith only [(abs_le.mp d).2,(abs_le.mp comp).1,h.nonneg _ ez]
  · change s*v x-v (s • x) ≤ (1+s)*ε
    linarith only [(abs_le.mp (radial_input a o h hx hs')).1]
  linarith only [(abs_le.mp h.near).2]

end ConeStability.Triple
