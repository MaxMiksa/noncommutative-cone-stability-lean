import NoncommutativeConeStability.FlagCAR

noncomputable section
namespace ConeStability.Flag
open Matrix Wedge Finset Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m n : ℕ}

theorem lowerClosed {X : Full m} {u v : V m} (h : v ∈ occupied X)
    (z : star u ⬝ᵥ v = 0) : v ∈ occupied ((raise u)ᴴ * X) := by
  change raise v * X = 0 at h
  change raise v * ((raise u)ᴴ * X) = 0
  rw [← mul_assoc,← neg_neg (raise v * _),← vanish z,neg_mul,mul_assoc,h,mul_zero,neg_zero]

theorem orthProduct {n : ℕ} {X Y : Full m} (gx : Grade n X) (gy : Grade n Y)
    (U W : Space m) (hx : U ≤ occupied X) (hy : W ≤ occupied Y)
    (orth : ∀ u ∈ U, ∀ v ∈ W, star u ⬝ᵥ v = 0)
    (size : n < finrank ℂ U + finrank ℂ W) : Xᴴ * Y = 0 := by
  by_cases nx : X = 0
  · simp [nx]
  by_cases ny : Y = 0
  · simp [ny]
  have nz : U ≠ ⊥ := by
    intro e
    rw [e,finrank_bot,zero_add] at size
    exact not_lt.mpr (occupiedBound gy ny W hy) size
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨_,b,c⟩ := dropAxis gx nx (hx hu) nu
  have a : ((raise u)ᴴ * X)ᴴ * ((raise u)ᴴ * Y) = 0 := by
    by_cases k : (raise u)ᴴ * Y = 0
    · rw [k,mul_zero]
    have g : Grade (n-1) ((raise u)ᴴ * Y) := by
      intro S T h
      have := lowered gy u h
      omega
    have db := dropBound U u
    exact orthProduct c g (U ⊓ LinearMap.ker (testLin u)) W
      (fun _ hv => lowerClosed (hx hv.1) hv.2)
      (fun v hv => lowerClosed (hy hv) (orth u hu v hv))
      (fun v hv => orth v hv.1) (by omega)
  rw [← mul_assoc,← conjTranspose_mul,recover (hx hu),conjTranspose_smul,smul_mul_assoc] at a
  exact (smul_eq_zero.mp a).resolve_left (star_ne_zero.mpr (selfNe nu))
termination_by n
decreasing_by omega

def clearOf (Z : Set (V m)) (X : Full m) := ∀ z ∈ Z, (raise z)ᴴ * X = 0

theorem push {X : Full m} {Z : Set (V m)} (cl : clearOf Z X)
    {u : V m} (h : ∀ z ∈ Z, star z ⬝ᵥ u = 0) :
    clearOf Z (raise u * X) ∧ occupied X ≤ occupied (raise u * X) ∧
    u ∈ occupied (raise u * X) := by
  refine ⟨fun z hz => ?_,fun v hv => ?_,?_⟩
  · rw [← mul_assoc,vanish (h z hz),neg_mul,mul_assoc,cl z hz,mul_zero,neg_zero]
  · change raise v * X = 0 at hv
    change raise v * (raise u * X) = 0
    rw [← mul_assoc,swap,neg_mul,mul_assoc,hv,mul_zero,neg_zero]
  · change raise u * (raise u * X) = 0
    rw [← mul_assoc,square,zero_mul]

theorem grow {X : Full m} (g : Grade n X) (ne : X ≠ 0)
    {Z : Set (V m)} (cl : clearOf Z X) (D : Space m) (dim : n < finrank ℂ D)
    (good : ∀ u ∈ D, ∀ z ∈ Z, star z ⬝ᵥ u = 0) (v : V m)
    (hv : ∀ z ∈ Z, star z ⬝ᵥ v = 0) :
    ∃ Y : Full m, Y ≠ 0 ∧ Grade (n+1) Y ∧ clearOf Z Y ∧ occupied X ≤ occupied Y ∧
      v ∈ occupied Y := by
  by_cases e : v ∈ occupied X
  · have k : ¬ D ≤ occupied X := fun h => not_le.mpr dim (occupiedBound g ne D h)
    obtain ⟨u,hu,nu⟩ := Set.not_subset.mp k
    obtain ⟨a,b,_⟩ := push cl (good u hu)
    exact ⟨_,nu,raised g u,a,b,b e⟩
  obtain ⟨a,b,c⟩ := push cl hv
  exact ⟨_,e,raised g v,a,b,c⟩

theorem build (n : ℕ) (D : Space m) (dim : n ≤ finrank ℂ D)
    (Z : Set (V m)) (good : ∀ u ∈ D, ∀ z ∈ Z, star z ⬝ᵥ u = 0)
    (L : Finset (V m)) (size : L.card ≤ n)
    (ok : ∀ u ∈ L, ∀ z ∈ Z, star z ⬝ᵥ u = 0) :
    ∃ X : Full m, X ≠ 0 ∧ Grade n X ∧ clearOf Z X ∧ ∀ u ∈ L, u ∈ occupied X := by
  classical
  induction n generalizing L with
  | zero =>
    let X : Full m := Matrix.of fun S _ => if S = ∅ then 1 else 0
    have g : Grade 0 X := by
      intro S T he
      by_cases a : S = ∅
      · simp [a]
      · simp [X,a] at he
    refine ⟨X,fun e => ?_,g,?_,?_⟩
    · have t := congrArg (fun M : Full m => M ∅ ∅) e
      simp [X] at t
    · intro z _
      ext S T
      by_contra k
      have := lowered g z (S := S) (T := T) k
      omega
    · simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero size)]
  | succ n ih =>
    by_cases a : L.Nonempty
    · obtain ⟨u,hu⟩ := a
      obtain ⟨X,nx,g,cl,o⟩ := ih (by omega) (L.erase u)
        (by rw [card_erase_of_mem hu]; omega) (fun v hv => ok v (mem_erase.mp hv).2)
      obtain ⟨Y,ny,p,q,b,c⟩ := grow g nx cl D dim good u (ok u hu)
      refine ⟨Y,ny,p,q,fun v hv => ?_⟩
      by_cases e : v = u
      · exact e.symm ▸ c
      exact b (o v (mem_erase.mpr ⟨e,hv⟩))
    · obtain ⟨X,nx,g,cl,o⟩ := ih (by omega) L
        (by simp [not_nonempty_iff_eq_empty.mp a]) ok
      obtain ⟨Y,ny,p,q,b,_⟩ := grow g nx cl D dim good 0 (by simp)
      exact ⟨Y,ny,p,q,fun v hv => b (o v hv)⟩

end ConeStability.Flag
