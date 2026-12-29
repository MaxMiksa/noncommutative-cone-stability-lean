import NoncommutativeConeStability.Offset
import NoncommutativeConeStability.PortInterval

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Effects Improved
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {F : selfAdjoint A → ℝ} {δ c h R u : ℝ}

theorem twoFamilies [Fintype I] (x y : I → selfAdjoint A) (hu : 1 < u) :
    ∃ U : selfAdjoint A, Positive U ∧ ‖U‖ ≤ u ∧
      (∀ i, Positive (‖x i‖ • U - x i)) ∧ (∀ i, Positive (‖y i‖ • U - y i)) := by
  let z := Sum.elim x y
  let D := fun i => -(‖z i‖⁻¹ • z i)
  have h (i) : ‖D i‖ < u := by
    dsimp only [D]
    rw [norm_neg,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z i‖⁻¹)]
    by_cases eq : z i = 0
    · simp [eq]; linarith
    · rwa [inv_mul_cancel₀ (norm_ne_zero_iff.mpr eq)]
  obtain ⟨U,p,b,g⟩ := nonunitalDominant (A := A) _ D u (by linarith) h
  have ok (i) : Positive (‖z i‖ • U - z i) := by
    by_cases eq : z i = 0
    · simpa [eq] using (positiveData (A := A)).zero
    have a := scalePos (norm_nonneg (z i)) (g i)
    simpa only [D,smul_add,smul_neg,smul_inv_smul₀ (norm_ne_zero_iff.mpr eq),sub_eq_add_neg] using a
  exact ⟨U,p,b,fun i => ok (.inl i),fun i => ok (.inr i)⟩

set_option maxHeartbeats 1200000 in
theorem packet (oracle : IntervalCenter A) (add : Merge F δ) (hom : Hom F) (hd : 0 ≤ δ)
    [Fintype I] (x y : I → selfAdjoint A)
    (hx : ∀ i, Positive (x i)) (hy : ∀ i, Positive (y i)) (eq : ∑ i, x i = ∑ i, y i)
    {b f : ℝ} (hc : 0 < c) (hh : 0 < h) (le : h ≤ c) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (cx : ∑ i, ‖x i‖ = c) (by' : ∑ i, ‖y i‖ = b)
    (mass : (1-f)+f*c/(c+h)+b/(c+h)=1) (offset : (f*c/(c+h))*h = (b/(c+h))*c)
    (hu : 1 < u) :
    let R := price c h * u
    |(∑ i, F (x i)) - ∑ i, F (y i)| ≤ (1-f)*(7*R*δ) +
      (f*c/(c+h))*((8*R+2*h*u)*δ) + (b/(c+h))*((8*R+2*c*u)*δ) := by
  classical
  intro R
  obtain ⟨U,p,bn,dx,dy⟩ := twoFamilies x y hu
  have pu : 0 < u := by linarith
  have hr : 0 < R := by
    have hp : 0 < load 16 := load_pos (by norm_num)
    unfold R price
    positivity
  have avg := intervalAverage oracle hd add hc hh le pu U p bn
  let a := fun i => (1-f)*‖x i‖/c
  let l := fun i => f*‖x i‖/(c+h)
  let r := fun i => ‖y i‖/(c+h)
  have sa : ∑ i, a i = 1-f := by
    unfold a
    rw [← sum_div,← mul_sum,cx,mul_div_cancel_right₀ _ hc.ne']
  have sl : ∑ i, l i = f*c/(c+h) := by unfold l; rw [← sum_div,← mul_sum,cx]
  have sr : ∑ i, r i = b/(c+h) := by unfold r; rw [← sum_div,by']
  let J := I ⊕ I ⊕ I
  let w : J → ℝ := Sum.elim a (Sum.elim l r)
  let z : J → selfAdjoint A := Sum.elim (fun i => (1-f) • x i)
    (Sum.elim (fun i => f • x i - (l i*h) • U) (fun i => (r i*c) • U - y i))
  let g : J → ℝ := Sum.elim (fun i => (1-f)*F (x i))
    (Sum.elim (fun i => f*F (x i) - l i*h*F U) (fun i => r i*c*F U - F (y i)))
  let K : J → ℝ := Sum.elim (fun _ => 7*R*δ)
    (Sum.elim (fun _ => (8*R+2*h*u)*δ) (fun _ => (8*R+2*c*u)*δ))
  have h1 : 0 ≤ 1-f := sub_nonneg.mpr hf'
  have hw (j) : 0 ≤ w j := by
    rcases j with i|i|i <;> simp only [w,Sum.elim_inl,Sum.elim_inr,a,l,r] <;> positivity
  have hK (j) : 0 ≤ K j := by
    rcases j with i|i|i <;> simp only [K,Sum.elim_inl,Sum.elim_inr] <;> positivity
  have sz : ∑ j, w j = 1 := by
    simp only [w,J,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sa,sl,sr,← add_assoc,mass]
  have zero : ∑ j, z j = 0 := by
    simp only [J,z,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_sub_distrib,← smul_sum,
      ← sum_smul,← sum_mul,sl,sr,offset,eq]
    module
  have value : ∑ j, g j = (∑ i, F (x i)) - ∑ i, F (y i) := by
    simp only [J,g,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_sub_distrib,← mul_sum,
      ← sum_mul,sl,sr,offset]
    ring
  have cost : ∑ j, w j * K j = (1-f)*(7*R*δ) +
      (f*c/(c+h))*((8*R+2*h*u)*δ) + (b/(c+h))*((8*R+2*c*u)*δ) := by
    simp only [J,w,K,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← sum_mul,sa,sl,sr,add_assoc]
  have pad : Sample F δ c h R U 0 0 (7*R*δ) := by
    have z0 : Positive (0 : selfAdjoint A) := le_rfl
    simpa only [zero_smul,zero_mul] using plain (R := R) add hom hd p z0
      (by simpa using z0) hh (a := 0) le_rfl (by simpa using hc.le)
  rw [← value,← cost]
  apply weighted avg pad (by positivity) z g w K hw hK sz zero
  intro j t ht small
  rcases j with i|i|i <;> simp only [z,g,K,w,Sum.elim_inl,Sum.elim_inr,smul_sub,smul_smul,
    ← mul_assoc] at small ⊢
  · apply plain add hom hd p (hx i) (dx i) hh (mul_nonneg ht h1)
    unfold a at small
    rw [← mul_div_assoc,div_le_iff₀ hc,one_mul,← mul_assoc] at small
    exact small
  · simp only [mul_sub, ← mul_assoc]
    apply forward add hom hd p bn (hx i) (dx i) hh hc (mul_nonneg ht hf) _ small
    unfold l
    field_simp
    ring
  · simp only [mul_sub, ← mul_assoc]
    apply backward add hom hd p bn (hy i) (dy i) hh hc ht _ small
    unfold r
    field_simp

end ConeStability.Ports
