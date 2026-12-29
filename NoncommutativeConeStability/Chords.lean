import NoncommutativeConeStability.ChordsScaled

noncomputable section
namespace ConeStability.FiveRays.Bloch.Chords
open scoped Matrix.L2OpNorm ComplexOrder Matrix

/-- The perturbation stays positive. No value of the extension at zero
perturbation is used to pass to the endpoint. -/
theorem endpoint {K : ℝ} (k : ∀ h, Small h → c ≤ K*(1+14*h)) : c ≤ K := by
  by_contra! e
  have pos : 0 < K := by
    linarith only [k 0.001 ⟨by norm_num,le_rfl⟩,cb.1]
  let t := min 0.001 ((c-K)/(28*K))
  have kp : 0 < 28*K := by linarith
  have d : Small t := ⟨lt_min (by norm_num) (div_pos (sub_pos.mpr e) kp),min_le_left _ _⟩
  have l : t ≤ (c-K)/(28*K) := min_le_right _ _
  linarith only [k t d,(le_div_iff₀ kp).mp l,e]

theorem lower {K : ℝ} (hk : ConeBound cone K) : (5+Real.sqrt 15)/8 ≤ K := by
  apply endpoint
  intro h d
  obtain ⟨hom,add,_,dist⟩ := witness d
  obtain ⟨l,hl⟩ := hk _ _ (by linarith [d.pos] : 0 ≤ 1+14*h) hom add
  obtain ⟨x,hx,hn,he⟩ := dist l
  simpa only [hn,mul_one] using he.trans (hl x hx)

theorem sa_lower {K : ℝ} (hk : ConeBound (@saCone 2) K) : (5+Real.sqrt 15)/8 ≤ K :=
  lower ((bound_iff K).mp hk)

theorem matrix_lower_all {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hk : ConeBound (@psd n) K) :
    (5+Real.sqrt 15)/8 ≤ K := by
  apply endpoint
  intro h d
  obtain ⟨G,hom,add,_,dist⟩ := matrix_witness hn d
  obtain ⟨l,hl⟩ := hk G 1 zero_le_one hom (by simpa using add)
  obtain ⟨x,hx,hu,he⟩ := dist l
  have k := hl x hx
  rw [hu,mul_one,mul_one] at k
  have pos : 0 < 1+14*h := by linarith [d.pos]
  exact (div_le_iff₀ pos).mp (he.trans k)

theorem sa_lower_all {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hk : ConeBound (@saCone n) K) :
    (5+Real.sqrt 15)/8 ≤ K := by
  apply matrix_lower_all hn
  intro G δ hd hom add
  obtain ⟨l,hl⟩ := hk (fun x => G x.val) δ hd
    (fun a x ha hx => hom a x.val ha hx)
    (fun x y hx hy => add x.val y.val hx hy)
  refine ⟨l.comp realProjection,fun x hx => ?_⟩
  have h : saCone (realProjection x) := by
    unfold saCone
    rwa [fixed hx]
  have k := hl (realProjection x) h
  change |G (realProjection x).val - l (realProjection x)| ≤ K * δ * ‖(realProjection x).val‖ at k
  rw [fixed hx] at k
  exact k

theorem matrix_lower {K : ℝ} (hk : ConeBound positive K) : (5+Real.sqrt 15)/8 ≤ K :=
  matrix_lower_all (n := 2) le_rfl hk

theorem strict : 1.10912 < (5+Real.sqrt 15)/8 := by
  nlinarith [Real.sqrt_nonneg 15,Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)]

end ConeStability.FiveRays.Bloch.Chords
