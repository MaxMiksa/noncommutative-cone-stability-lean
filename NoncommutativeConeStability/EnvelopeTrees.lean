import NoncommutativeConeStability.EnvelopeMoments
import NoncommutativeConeStability.Envelope

noncomputable section
namespace ConeStability.Two.Envelope
open FiveRays.Bloch AxisModel Finset

variable {F : Hermitian → ℝ} {δ : ℝ} {ι : Type} {v : ι → Hermitian}

private theorem triple
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (x y z : Hermitian) (hx : cone x) (hy : cone y) (hz : cone z) :
    |F (x+y+z) - (F x+F y+F z)| ≤ δ * (‖x+y+z‖ + ‖x+y‖) := by
  have a := abs_le.mp (defect _ _ hx hy)
  have b := abs_le.mp (defect _ _ (cone_add hx hy) hz)
  rw [abs_le]
  constructor <;> linarith only [a,b]

/-- The unnormalized tree bound keeps the total norm on the three-leaf side. -/
theorem outer
    (hd : 0 ≤ δ)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (s t : Finset ι) (hv : ∀ i, cone (v i))
    (hs : s.card = 2) (ht : t.card = 3)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      δ*((7*‖∑ i ∈ s, v i‖+(∑ i ∈ t, ‖v i‖))/3) := by
  classical
  have pair := Diagonal.pairCost defect hv s hs
  rw [eq] at pair ⊢
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp ht
  simp only [sum_insert (show i ∉ ({j,k} : Finset ι) by simp [hij,hik]),
    sum_insert (show j ∉ ({k} : Finset ι) by simp [hjk]),sum_singleton,
    ← add_assoc] at pair ⊢
  have a := triple defect _ _ _ (hv i) (hv j) (hv k)
  have b := triple defect _ _ _ (hv i) (hv k) (hv j)
  have c := triple defect _ _ _ (hv j) (hv k) (hv i)
  rw [add_right_comm (v i) (v k) (v j),add_right_comm (F (v i)) (F (v k)) (F (v j))] at b
  rw [add_comm (v j+v k) (v i),← add_assoc (v i) (v j) (v k),
    add_comm (F (v j)+F (v k)) (F (v i)),← add_assoc (F (v i)) (F (v j)) (F (v k))] at c
  have h := mul_le_mul_of_nonneg_left (hlawka _ _ _ (hv i) (hv j) (hv k)) hd
  rw [abs_le] at a b c pair ⊢
  constructor <;> linarith only [a,b,c,pair,h]

private theorem pureArithmetic (A C T r : ℝ)
    (ht : 0 < T) (hr : 0.965485*T ≤ 2*r)
    (cert : A+4.5*0.03392 ≤ C) :
    2*A*T*T+4.5*(T*T+T*T-T*T-4*r^2) ≤ T*(C*(T+T)) := by
  linarith only [mul_le_mul_of_nonneg_right cert (sq_nonneg T),
    mul_self_le_mul_self (by positivity) hr,sq_nonneg T]

open scoped RealInnerProductSpace

private theorem pureTwoThree (A C : ℝ)
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (pair : ∀ x y, Ray x → Ray y → trace x = 1 → trace y = 1 →
      |F x-F y| ≤ 2*δ*(A+4.5*((‖x‖+‖y‖-1)/2-2*⟪vec x,vec y⟫)))
    (cert : A+4.5*0.03392 ≤ C) (hc : 1.3132 ≤ C)
    (s t : Finset ι) (hv : ∀ i, Ray (v i))
    (hs : s.card = 2) (ht : t.card = 3)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      C*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) := by
  let S := ∑ i ∈ s, v i
  have hp : cone S := sumCone s fun i => (hv i).pos
  have tr : 0 ≤ trace S := (norm_nonneg _).trans (range hp).1
  have ns : ‖S‖ = trace S/2+‖vec S‖ := by
    rw [positive_norm hp,tr_eq,vec_norm]; ring
  rw [sumTrace s hv,sumTrace t hv,← eq]
  rcases lt_or_ge (0.965485*trace S) (2*‖vec S‖) with near|far
  swap
  · have tree := outer hd defect s t (fun i => (hv i).pos) hs ht eq
    rw [sumTrace t hv,← eq] at tree
    apply tree.trans
    have cost : (7*‖S‖+trace S)/3 ≤ C*(trace S+trace S) := by
      linarith only [ns,far,tr,mul_le_mul_of_nonneg_right hc tr]
    change δ*((7*‖S‖+trace S)/3) ≤ C*δ*(trace S+trace S)
    linarith only [mul_le_mul_of_nonneg_left cost hd]
  have tp : 0 < trace S := by
    by_contra! h
    linarith only [near,ns,tr,h,(range hp).1]
  have cost := pureArithmetic A C _ _ tp near.le cert
  have m := momentBound (fun _ h => Ray.pos h) (fun _ _ h p => Ray.smul p h) hom pair s t hv eq
  have n := momentBound (fun _ h => Ray.pos h) (fun _ _ h p => Ray.smul p h) hom pair t s hv eq.symm
  dsimp only at m n
  rw [sumTrace s hv,sumTrace t hv,← eq] at m n
  unfold S at tp cost
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ tp <;>
    linarith only [m,n,mul_le_mul_of_nonneg_left cost hd]


/-- Reduction on the boundary uses the full cone only at internal tree nodes. -/
theorem pureRelation (A C : ℝ)
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (pair : ∀ x y, Ray x → Ray y → trace x = 1 → trace y = 1 →
      |F x-F y| ≤ 2*δ*(A+4.5*((‖x‖+‖y‖-1)/2-2*⟪vec x,vec y⟫)))
    (cert : A+4.5*0.03392 ≤ C) (hc : 1.3132 ≤ C)
    (s t : Finset ι) (hv : ∀ i, Ray (v i))
    (card : s.card+t.card ≤ 5)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      C*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) := by
  classical
  wlog order : s.card ≤ t.card generalizing s t
  · rw [abs_sub_comm,add_comm (∑ i ∈ s, ‖v i‖)]
    exact this t s (by omega) eq.symm (by omega)
  have zero : cone 0 := by simp [cone]
  have hz : F 0 = 0 := by simpa using hom 0 0 le_rfl zero
  have add := fun (x y : Hermitian) (hx : cone x) (hy : cone y) => cone_add hx hy
  have pointed : ∀ x y, cone x → cone y → x+y = 0 → x = 0 := by
    intro x y hx hy e
    have h := monotone hx hy
    rw [e,norm_zero] at h
    exact norm_le_zero_iff.mp h
  have hp (i) := (hv i).pos
  by_cases few : s.card+t.card ≤ 4
  · exact Diagonal.smallTreeBound zero add pointed hd hz defect hp s t card C
      (by linarith) (by intro; linarith) (by intro; linarith) (by omega) eq
  by_cases empty : s.card = 0
  · have h := Diagonal.smallTreeBound zero add pointed hd hz defect hp s t card (4/3)
      (by norm_num) (by intro; norm_num) (by intro; norm_num) (by intro; norm_num) eq
    rw [sumTrace s hv,sumTrace t hv,← eq,card_eq_zero.mp empty] at h ⊢
    simpa using h
  by_cases single : s.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp single
    have h := Diagonal.quadCost hd defect hp (fun u => sumCone u hp) t (by omega)
    rw [sum_singleton] at eq
    rw [← eq,← mul_add] at h
    rw [sum_singleton,sum_singleton]
    have nn : 0 ≤ ‖v i‖ + ∑ j ∈ t, ‖v j‖ :=
      add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hd,mul_le_mul_of_nonneg_right hc hd]) nn)
  exact pureTwoThree A C hd hom defect pair cert hc s t hv (by omega) (by omega) eq

end ConeStability.Two.Envelope
