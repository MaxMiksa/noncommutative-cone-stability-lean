import NoncommutativeConeStability.RigidityCycle

noncomputable section
open Filter Topology
namespace ConeStability.FiveRays.Bloch.Rigidity

def cost (F : Hermitian → ℝ) (x w y z' d : Hermitian) :=
  F x + F w - F y - F z' - F d

def mass (x w y z' d : Hermitian) := ‖x‖+‖w‖+‖y‖+‖z'‖+‖d‖

def Balanced (x w y z' d : Hermitian) := x+w = y+z'+d

def Hom (F : Hermitian → ℝ) :=
  ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x

theorem reduce (F : Hermitian → ℝ) (hom : Hom F) (err : UnitError F) :
    ∃ G, Controlled G ∧ Hom G ∧ ∀ x w y z' d, Balanced x w y z' d →
      cost F x w y z' d = cost G x w y z' d := by
  obtain ⟨l,hl⟩ := coarse F 1 zero_le_one hom (by simpa [UnitError] using err)
  refine ⟨fun x => F x - l x, ⟨?_,?_⟩,?_,?_⟩
  · intro x y hx hy
    dsimp only
    rw [map_add,show F (x+y)-(l x+l y)-(F x-l x)-(F y-l y) =
      F (x+y)-F x-F y by ring]
    exact err _ _ hx hy
  · intro x hx
    simpa using hl x hx
  · intro r x hr hx
    dsimp only
    rw [hom _ _ hr hx,map_smul,smul_eq_mul,mul_sub]
  · intro x w y z' d h
    have e := congrArg l (show x+w = y+z'+d from h)
    simp only [map_add] at e
    simp only [cost]
    linarith

theorem tree {F} (err : UnitError F) {x w y z' d}
    (a : cone x) (b : cone w) (c : cone y) (g : cone z') (e : cone d)
    (h : Balanced x w y z' d) :
    |cost F x w y z' d| ≤ 2*‖x+w‖+‖y‖+‖z'‖ := by
  have p := abs_le.mp (err _ _ a b)
  have q := abs_le.mp (err _ _ c g)
  have r := abs_le.mp (err _ _ (cone_add c g) e)
  unfold Balanced at h
  rw [← h] at r
  unfold cost
  apply abs_le.mpr
  constructor <;> linarith [norm_add_le y z']

def budget (k a b p e : ℝ) (x w d : Hermitian) :=
  p*(4*k) + |a-p| * (4/3*‖x‖) + |b-p| * (4/3*‖w‖) + |p-e| * (4/3*‖d‖)

theorem scaled {t : ℝ} (ht : 0 ≤ t) (x : Hermitian) : ‖t • x‖ = t * ‖x‖ := by
  rw [norm_smul,Real.norm_of_nonneg ht]

theorem weight {F : Hermitian → ℝ} (hf : Controlled F) (hom : Hom F)
    {x w y z' d} (hx : cone x) (hw : cone w) (hy : cone y) (hz : cone z') (hd : cone d)
    {a b p q e k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e)
    (h : |gap F x w y d| ≤ 4*k) (h' : |gap F x w z' d| ≤ 4*k) :
    |cost F (a • x) (b • w) (p • y) (q • z') (e • d)| ≤ budget k a b (p+q) e x w d := by
  unfold cost
  rw [hom _ _ ha hx,hom _ _ hb hw,hom _ _ hp hy,hom _ _ hq hz,hom _ _ he hd]
  rw [show a*F x+b*F w-p*F y-q*F z'-e*F d =
      p*gap F x w y d+q*gap F x w z' d+(a-(p+q))*F x+(b-(p+q))*F w+
      (p+q-e)*F d by unfold gap; ring]
  have prod (r t s : ℝ) (u : |t| ≤ s) : |r*t| ≤ |r| * s := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left u (abs_nonneg _)
  have h1 := prod p _ _ h
  have h2 := prod q _ _ h'
  rw [abs_of_nonneg hp] at h1
  rw [abs_of_nonneg hq] at h2
  unfold budget
  rw [add_mul p q]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add h1 h2)) (prod _ _ _ (hf.size _ hx))))
      (prod _ _ _ (hf.size _ hw))))
    (prod _ _ _ (hf.size _ hd)))

end ConeStability.FiveRays.Bloch.Rigidity
