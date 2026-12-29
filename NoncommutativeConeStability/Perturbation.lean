import NoncommutativeConeStability.Diagonal
import NoncommutativeConeStability.Effects

noncomputable section
open Finset
namespace ConeStability.Effects
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {C E : X → Prop} {u : X}

/-- A finite sum of absolute coordinate functionals is dominated on the
effect interval by a single positive linear functional. -/
theorem majorant (d : ConeData C E) (o : OrderUnit C u) :
    ∃ p : X →ₗ[ℝ] ℝ, ∀ x, E x → ‖x‖ ≤ p x := by
  let b := Module.finBasis ℝ X
  let j := fun i => Classical.choice (jordan_exists (φ := b.coord i) d o
    (b.coord i).continuous_of_finiteDimensional)
  refine ⟨∑ i, ‖b i‖ • ((j i).pos + (j i).neg),fun x hx => ?_⟩
  rw [LinearMap.sum_apply]
  calc
    ‖x‖ = ‖∑ i, b.repr x i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,LinearMap.smul_apply,smul_eq_mul,LinearMap.add_apply,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      change |b.coord i x| ≤ _
      rw [(j i).split]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg ((j i).pos_nonneg x hx),abs_of_nonneg ((j i).neg_nonneg x hx)])

theorem roughFinite (d : ConeData C E) :
    ConeBound C ((Module.finrank ℝ X : ℝ)+1) := by
  classical
  intro F δ hd hom defect
  apply Diagonal.ofSmallRelations C d.scale F hom _ (by positivity)
  intro s t v hv _card _eq
  have step (r : Finset (Subtype C)) :
      C (∑ i ∈ r, v i) ∧
      |F (∑ i ∈ r, v i) - ∑ i ∈ r, F (v i)| ≤ (r.card:ℝ)*δ*∑ i ∈ r, ‖v i‖ := by
    induction r using Finset.induction_on with
    | empty =>
      have hz : F 0 = 0 := by simpa using hom 0 0 le_rfl d.zero
      simp [hz,d.zero]
    | @insert i r hi ih =>
      rw [sum_insert hi,sum_insert hi,sum_insert hi,card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
      refine ⟨d.add _ _ (hv i) ih.1,?_⟩
      have h := defect _ _ (hv i) ih.1
      have b := mul_le_mul_of_nonneg_left
        ((norm_add_le (v i) _).trans (add_le_add le_rfl (norm_sum_le r v))) hd
      have p : 0 ≤ (r.card:ℝ)*δ*‖v i‖ := by positivity
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp h,abs_le.mp ih.2,b,p]
  have l := (step s).2
  have r := (step t).2
  rw [_eq] at l
  have b (w : Finset (Subtype C)) (h : w.card ≤ Module.finrank ℝ X+1) :
      (w.card:ℝ)*δ*(∑ i ∈ w, ‖v i‖) ≤ ((Module.finrank ℝ X : ℝ)+1)*δ*(∑ i ∈ w, ‖v i‖) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd)
      (sum_nonneg (fun _ _ => norm_nonneg _))
  linarith only [abs_le.mp l,abs_le.mp r,b s (by omega),b t (by omega)]

/-- The reverse implication even for data capped at one. -/
def CappedBound (E : X → Prop) (u : X) (K : ℝ) : Prop :=
  ∀ (v : X → ℝ) (ε : ℝ), Input E u v ε → (∀ x, E x → v x ≤ 1) →
    ∃ ρ, IsState E u ρ ∧ ∀ x, E x → |v x - ρ x| ≤ K*ε

theorem cappedToCone (d : ConeData C E) (o : OrderUnit C u)
    {K : ℝ} (k : CappedBound E u K) : ConeBound C K := by
  intro F δ hd hom defect
  let L := (Module.finrank ℝ X:ℝ)+1
  obtain ⟨l,hl⟩ := roughFinite d F δ hd hom defect
  obtain ⟨p,hp⟩ := majorant d o
  obtain ⟨ρ,hr⟩ := state_exists d o
  let φ := (L*δ) • p - l + ρ
  let G := fun x => F x + φ x
  have lower (x) (hx : E x) : ρ x ≤ G x := by
    have he : L*δ*‖x‖ ≤ L*δ*p x :=
      mul_le_mul_of_nonneg_left (hp x hx) (by unfold L; positivity)
    have lo : -(L*δ*‖x‖) ≤ F x - l x := (abs_le.mp (hl _ ((d.effects _).mp hx).1)).1
    simp only [G,φ,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith only [lo,he]
  have hu := (interval_of_unit d o).unit
  have h1 : 1 ≤ G u := hr.1 ▸ lower _ hu
  let N := G u + δ
  have pg : 0 < N := by unfold N; linarith
  let v := fun x => N⁻¹ * G x
  have h : Input E u v (N⁻¹ * δ) := by
    refine ⟨fun x hx => mul_nonneg (inv_nonneg.mpr pg.le) ((hr.2 x hx).trans (lower x hx)),?_,?_⟩
    · have q : v u - 1 = -(N⁻¹ * δ) := by
        have t := inv_mul_cancel₀ pg.ne'
        change N⁻¹ * (G u + δ) = 1 at t
        unfold v
        linarith
      rw [q,abs_neg,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr pg.le) hd)]
    intro x y hx hy hxy
    have e : v (x+y)-v x-v y = N⁻¹ * (F (x+y)-F x-F y) := by
      simp only [v,G,map_add]
      ring
    rw [e,abs_mul,abs_of_pos (inv_pos.mpr pg)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr pg).le
    exact (defect _ _ ((d.effects _).mp hx).1 ((d.effects _).mp hy).1).trans
      (mul_le_of_le_one_right hd ((d.effects _).mp hxy).2)
  have cap (x) (hx : E x) : v x ≤ 1 := by
    have r := h.defect (u-x) x ((interval_of_unit d o).compl _ hx) hx (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at r
    have e : v u + N⁻¹ * δ = 1 := by unfold v; rw [← mul_add]; exact inv_mul_cancel₀ pg.ne'
    linarith [abs_le.mp r,h.nonneg _ ((interval_of_unit d o).compl _ hx)]
  obtain ⟨r,_,hres⟩ := k _ _ h cap
  let f := N • r - φ
  have fit (x) (hx : E x) : |F x - f x| ≤ K*δ := by
    have e : F x - f x = N * (v x - r x) := by
      rw [show v x = N⁻¹ * G x from rfl,mul_sub,mul_inv_cancel_left₀ pg.ne']
      simp only [G,f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      ring
    rw [e,abs_mul,abs_of_pos pg]
    apply (mul_le_mul_of_nonneg_left (hres x hx) pg.le).trans_eq
    rw [mul_left_comm,mul_inv_cancel_left₀ pg.ne']
  refine ⟨f, fun x hx => ?_⟩
  by_cases e : x = 0
  · have hz : F 0 = 0 := by simpa using hom 0 0 le_rfl d.zero
    simp [e,hz]
  have px := norm_pos_iff.mpr e
  have q := fit _ (scaled_member d hx px le_rfl)
  rw [hom _ _ (inv_pos.mpr px).le hx,map_smul,smul_eq_mul,← mul_sub,
    abs_mul,abs_of_pos (inv_pos.mpr px)] at q
  exact ((inv_mul_le_iff₀ px).mp q).trans_eq (mul_comm _ _)

end ConeStability.Effects
