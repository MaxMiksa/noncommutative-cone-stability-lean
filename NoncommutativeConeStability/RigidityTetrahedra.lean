import NoncommutativeConeStability.Rigidity

noncomputable section
open Filter Topology
namespace ConeStability.FiveRays.Bloch.Rigidity

theorem twoPairs {F : Hermitian → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ * ‖x+y‖)
    {x w y d} (hx : cone x) (hw : cone w) (hy : cone y) (he : cone d)
    (hs : x+w = y+d) :
    |F x + F w - (F y + F d)| ≤ δ * (‖x‖+‖w‖+‖y‖+‖d‖) := by
  have h := defect _ _ hx hw
  have k := defect _ _ hy he
  have h1 := abs_le.mp (h.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd))
  have h2 := abs_le.mp (k.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd))
  rw [hs] at h1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def face (F : Hermitian → ℝ) (t a b : ℝ) :=
  F (coord t a b b) + F (coord t a (-b) (-b))

def crossFace (F : Hermitian → ℝ) (t a b : ℝ) :=
  F (coord t a b (-b)) + F (coord t a (-b) b)

theorem squareFace {F : Hermitian → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ * ‖x+y‖)
    {t a b : ℝ} (h : a^2 + 2*b^2 ≤ t^2) (ht : 0 ≤ t) :
    |face F t a b - crossFace F t a b| ≤
      δ * (face norm t a b + crossFace norm t a b) := by
  have pos (c d : ℝ) (hc : c^2 = b^2) (he : d^2 = b^2) : cone (coord t a c d) := by
    change ‖(coord t a c d).snd‖ ≤ t
    apply le_of_sq_le_sq _ ht
    rw [space_sq]
    change a^2+(c^2+d^2) ≤ t^2
    linarith
  have hs : coord t a b b + coord t a (-b) (-b) =
      coord t a b (-b) + coord t a (-b) b := by
    apply Bloch.ext <;> simp [tr_eq,first_eq,coord,time,z,u,v]
  unfold face crossFace
  rw [← add_assoc (‖coord t a b b‖ + ‖coord t a (-b) (-b)‖)]
  exact twoPairs hd defect (pos _ _ rfl rfl) (pos _ _ (neg_sq _) (neg_sq _))
    (pos _ _ rfl (neg_sq _)) (pos _ _ (neg_sq _) rfl) hs

def evenOrbit (F : Hermitian → ℝ) (t a : ℝ) :=
  face F t a a + crossFace F t (-a) a

def oddOrbit (F : Hermitian → ℝ) (t a : ℝ) :=
  crossFace F t a a + face F t (-a) a

/-- The two parity classes split into balanced pairs on both parallel faces.
    Constancy on either class is unnecessary. -/
theorem dualTetrahedra {F : Hermitian → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ * ‖x+y‖)
    {t a : ℝ} (h : 3*a^2 ≤ t^2) (ht : 0 ≤ t) :
    |evenOrbit F t a - oddOrbit F t a| ≤
      δ * (evenOrbit norm t a + oddOrbit norm t a) := by
  have h1 := abs_le.mp (squareFace hd defect (a := a) (b := a) (by linarith) ht)
  have h2 := abs_le.mp (squareFace hd defect (a := -a) (b := a) (by linarith) ht)
  unfold evenOrbit oddOrbit
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ConeStability.FiveRays.Bloch.Rigidity
