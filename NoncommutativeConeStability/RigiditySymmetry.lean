import NoncommutativeConeStability.Rigidity

noncomputable section
open Filter Topology
namespace ConeStability.FiveRays.Bloch.Rigidity

def halfTurn (x : Hermitian) := coord (time x) (z x) (-u x) (-v x)
def opposite (x : Hermitian) := coord (time x) (-z x) (-u x) (-v x)
def pole (x : Hermitian) := coord (time x) (z x) 0 0
def center (x : Hermitian) := coord (time x) 0 0 0

theorem reflect {x y : Hermitian} (hx : cone x) (ht : time y = time x)
    (hz : (z y)^2 = (z x)^2) (hu : (u y)^2 = (u x)^2) (hv : (v y)^2 = (v x)^2) :
    cone y ∧ ‖y‖ = ‖x‖ := by
  have e : ‖y.snd‖^2 = ‖x.snd‖^2 := by rw [space_sq,space_sq,hz,hu,hv]
  have g : ‖y.snd‖ = ‖x.snd‖ := by nlinarith [norm_nonneg x.snd,norm_nonneg y.snd]
  exact ⟨show ‖y.snd‖ ≤ time y by rw [g,ht]; exact hx,by rw [norm_eq,norm_eq,g,ht]⟩

theorem halfTurn_size {x} (hx : cone x) : cone (halfTurn x) ∧ ‖halfTurn x‖ = ‖x‖ :=
  reflect hx rfl rfl (neg_sq _) (neg_sq _)

theorem opposite_size {x} (hx : cone x) : cone (opposite x) ∧ ‖opposite x‖ = ‖x‖ :=
  reflect hx rfl (neg_sq _) (neg_sq _) (neg_sq _)

theorem halfTurn_sum (x) : x + halfTurn x = (2:ℝ) • pole x := by
  apply Bloch.ext <;> simp [tr_eq,first_eq,halfTurn,pole,coord,time,z,u,v] <;> ring

theorem opposite_sum (x) : x + opposite x = (2:ℝ) • center x := by
  apply Bloch.ext <;> simp [tr_eq,first_eq,opposite,center,coord,time,z,u,v] <;> ring

theorem pole_eq (x) : pole x =
    time x • coord 1 0 0 0 + z x • coord 0 1 0 0 := by
  apply Bloch.ext <;> simp [tr_eq,first_eq,pole,coord,time,z,u,v]

theorem center_eq (x) : center x = time x • coord 1 0 0 0 := by
  apply Bloch.ext <;> simp [tr_eq,first_eq,center,coord,time,z,u,v]
  ring

theorem coefficients {F : Hermitian → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ * ‖x+y‖)
    (symm : RotationInvariant F) :
    ∃ α β : ℝ, ∀ x, cone x → |F x - (α*time x + β*z x)| ≤ δ * ‖x‖ := by
  obtain ⟨l,hl⟩ := axial hd hom defect symm
  refine ⟨l (coord 1 0 0 0),l (coord 0 1 0 0),fun x hx => ?_⟩
  have h := hl _ (halfTurn_size hx).1
  have e := symm x (halfTurn x) hx rfl rfl (-1) 0 (by norm_num)
    (show -u x = _ by ring) (show -v x = _ by ring)
  rw [e,(halfTurn_size hx).2] at h
  have g := congrArg l (halfTurn_sum x)
  rw [pole_eq,map_add,map_smul,map_add,map_smul,map_smul] at g
  simp only [smul_eq_mul] at g
  have h1 := abs_le.mp h
  have h2 := abs_le.mp (hl _ hx)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem midpoint {F : Hermitian → ℝ} {δ : ℝ}
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ * ‖x+y‖)
    {x y m} (hx : cone x) (hy : cone y) (hs : x+y = (2:ℝ) • m) (he : F y = F x) :
    |F x-F m| ≤ δ * ‖m‖ := by
  have hm := cone_smul (show (0:ℝ) ≤ 1/2 by norm_num) (cone_add hx hy)
  rw [hs,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at hm
  have h := defect _ _ hx hy
  rw [hs,he,hom _ _ (by norm_num) hm,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  have h' := abs_le.mp h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem halfTurn_bound {F : Hermitian → ℝ} {δ : ℝ}
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ * ‖x+y‖)
    {x} (hx : cone x) (he : F (halfTurn x) = F x) :
    |F x-F (pole x)| ≤ δ * ‖pole x‖ :=
  midpoint hom defect hx (halfTurn_size hx).1 (halfTurn_sum x) he

theorem antipodal {F : Hermitian → ℝ} {δ : ℝ}
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ * ‖x+y‖)
    {x} (hx : cone x) (he : F (opposite x) = F x) :
    |F x - time x * F (coord 1 0 0 0)| ≤ δ * (trace x / 2) := by
  have h := midpoint hom defect hx (opposite_size hx).1 (opposite_sum x) he
  have hc : cone (coord 1 0 0 0) := by
    change ‖(0:Space)‖ ≤ (1:ℝ)
    simp
  have hn : ‖coord 1 0 0 0‖ = 1 := by
    rw [positive_norm hc]
    change (1:ℝ)+‖(0:Space)‖ = 1
    simp
  rw [center_eq,hom _ _ (time_nonneg hx) hc,norm_smul,hn,
    Real.norm_of_nonneg (time_nonneg hx),mul_one] at h
  rw [tr_eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h

end ConeStability.FiveRays.Bloch.Rigidity
