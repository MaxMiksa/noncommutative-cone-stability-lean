import NoncommutativeConeStability.Chart
import NoncommutativeConeStability.Diagonal

noncomputable section
namespace ConeStability.FiveRays.Bloch.Rigidity

theorem origin : cone 0 := by
  change ‖(0 : Space)‖ ≤ (0 : ℝ)
  simp

theorem pointed {x y : Hermitian} (hx : cone x) (hy : cone y) (h : x+y = 0) : x = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa [h] using monotone hx hy) (norm_nonneg _)

theorem coarse : ConeBound cone (4/3) := by
  let p := first.prod (u.prod (v.prod trace))
  have hi : Function.Injective p := by
    intro x y e
    change (first x, u x, v x, trace x) = (first y, u y, v y, trace y) at e
    simp only [Prod.mk.injEq] at e
    exact Bloch.ext e.1 e.2.1 e.2.2.1 e.2.2.2
  letI : Module.Finite ℝ Hermitian := Module.Finite.of_injective p hi
  have dim : Module.finrank ℝ Hermitian ≤ 4 := by
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi
  exact Diagonal.lowRankBound cone origin (fun _ _ ha hx => cone_smul ha hx)
    (fun _ _ hx hy => cone_add hx hy) (fun _ _ hx hy => pointed hx hy)
    dim _ (by norm_num) (by intros; norm_num) (by intros; norm_num) (fun _ => le_rfl)

abbrev Slice := LinearMap.ker v

def sliceCone (x : Slice) := cone x.val

theorem sliceBound : ConeBound sliceCone 1 := by
  let p := (first.prod (u.prod trace)).comp (LinearMap.ker v).subtype
  have hi : Function.Injective p := by
    intro x y e
    change (first x.val, u x.val, trace x.val) = (first y.val, u y.val, trace y.val) at e
    simp only [Prod.mk.injEq] at e
    have hx : v x.val = 0 := x.property
    have hy : v y.val = 0 := y.property
    exact Subtype.ext (Bloch.ext e.1 e.2.1 (hx.trans hy.symm) e.2.2)
  letI : Module.Finite ℝ Slice := Module.Finite.of_injective p hi
  have dim : Module.finrank ℝ Slice ≤ 3 := by
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi
  exact Diagonal.lowRankBound sliceCone origin (fun _ _ ha hx => cone_smul ha hx)
    (fun _ _ hx hy => cone_add hx hy)
    (fun _ _ hx hy h => Subtype.ext (pointed hx hy (congrArg Subtype.val h)))
    (by omega) 1 zero_le_one (by intros; norm_num) (fun _ => le_rfl) (by intro h; omega)

def coord (t a b c : ℝ) : Hermitian :=
  (WithLp.equiv 1 (ℝ × Space)).symm (t,
    (WithLp.equiv 2 (ℝ × Plane)).symm (a,(WithLp.equiv 2 (ℝ × ℝ)).symm (b,c)))

def meridian (t a b : ℝ) : Slice := ⟨coord t a b 0, rfl⟩

def axis : Hermitian →ₗ[ℝ] Slice where
  toFun x := meridian (time x) (z x) 0
  map_add' x y := by
    apply Subtype.ext
    change coord _ _ 0 0 = coord _ _ 0 0 + coord _ _ 0 0
    apply Bloch.ext <;> simp only [first_eq,tr_eq,map_add] <;>
      simp [coord,time,z,u,v] <;> ring
  map_smul' r x := by
    apply Subtype.ext
    change coord _ _ 0 0 = r • coord _ _ 0 0
    apply Bloch.ext <;> simp only [first_eq,tr_eq,map_smul] <;>
      simp [coord,time,z,u,v] <;> ring

def RotationInvariant (F : Hermitian → ℝ) : Prop :=
  ∀ x y, cone x → time y = time x → z y = z x →
    ∀ c s : ℝ, c^2+s^2 = 1 →
      u y = c*u x - s*v x → v y = s*u x + c*v x → F y = F x

theorem orbit {F} (h : RotationInvariant F) {x y} (hx : cone x)
    (ht : time y = time x) (hz : z y = z x)
    (hr : (u y)^2+(v y)^2 = (u x)^2+(v x)^2) :
    cone y ∧ ‖y‖ = ‖x‖ ∧ F y = F x := by
  have hn : ‖y.snd‖ = ‖x.snd‖ := by
    have e : ‖y.snd‖^2 = ‖x.snd‖^2 := by rw [space_sq,space_sq,hz,hr]
    nlinarith [norm_nonneg y.snd,norm_nonneg x.snd]
  refine ⟨show ‖y.snd‖ ≤ time y by rw [hn,ht]; exact hx,
    by rw [norm_eq,norm_eq,hn,ht],?_⟩
  by_cases he : (u x)^2+(v x)^2 = 0
  · have zero (a b : ℝ) (e : a^2+b^2 = 0) : a = 0 ∧ b = 0 := by
      constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]
    obtain ⟨ha,hb⟩ := zero _ _ he
    obtain ⟨hc,hd⟩ := zero _ _ (hr.trans he)
    exact h x y hx ht hz 1 0 (by norm_num) (by simp [ha,hc]) (by simp [hb,hd])
  apply h x y hx ht hz ((u y*u x+v y*v x)/((u x)^2+(v x)^2))
    ((v y*u x-u y*v x)/((u x)^2+(v x)^2))
  · field_simp
    linarith only [congrArg (fun r => r*((u x)^2+(v x)^2)) hr]
  · field_simp
    ring
  · field_simp
    ring

theorem axial {F : Hermitian → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → cone x → F (r • x) = r * F x)
    (defect : ∀ x y, cone x → cone y → |F (x+y)-F x-F y| ≤ δ * ‖x+y‖)
    (symm : RotationInvariant F) :
    ∃ l : Hermitian →ₗ[ℝ] ℝ, ∀ x, cone x → |F x-l x| ≤ δ * ‖x‖ := by
  obtain ⟨g,hg⟩ := sliceBound (fun x => F x.val) δ hd
    (fun r x hr hx => hom r x.val hr hx)
    (fun x y hx hy => defect x.val y.val hx hy)
  refine ⟨g.comp axis,fun x hx => ?_⟩
  let m := meridian (time x) (z x)
  let a := Real.sqrt ((u x)^2+(v x)^2)
  have ha : a^2 = (u x)^2+(v x)^2 := Real.sq_sqrt (by positivity)
  have step (b : ℝ) (hb : b^2 = a^2) : |F x - g (m b)| ≤ δ * ‖x‖ := by
    obtain ⟨hy,hn,hf⟩ := orbit symm (y := (m b).val) hx rfl rfl
      (show b^2+(0:ℝ)^2 = _ by simp [hb,ha])
    have he : |F (m b).val - g (m b)| ≤ 1 * δ * ‖(m b).val‖ := hg _ hy
    rwa [hn,hf,one_mul] at he
  have he : m a + m (-a) = axis x + axis x := by
    apply Subtype.ext
    change coord _ _ a 0 + coord _ _ (-a) 0 = coord _ _ 0 0 + coord _ _ 0 0
    apply Bloch.ext <;> simp only [map_add] <;>
      simp [tr_eq,first_eq,coord,time,z,u,v]
  have h := congrArg g he
  rw [map_add,map_add] at h
  rw [LinearMap.comp_apply]
  have hp := abs_le.mp (step a rfl)
  have hm := abs_le.mp (step (-a) (neg_sq _))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ConeStability.FiveRays.Bloch.Rigidity
