import NoncommutativeConeStability.CycleNear

noncomputable section
namespace ConeStability.Diagonal.Cycle

variable {F : V → ℝ} {δ : ℝ} {a d u v w : V}

theorem normCap {r : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (h : ∀ i, a i ≤ r) :
    ‖a‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (ha i)]
  exact h i

theorem normMono (ha : 0 ≤ a) (h : a ≤ d) : ‖a‖ ≤ ‖d‖ :=
  normCap (norm_nonneg _) ha fun i => (h i).trans (coord d i)

theorem splitRoot (df : Defect F δ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (e : a+d = u) : |F u-F a-F d| ≤ δ*‖u‖ := by
  rw [← e]
  exact df _ _ ha hd

theorem contained (hd : 0 ≤ δ) (df : Defect F δ)
    (_ha : 0 ≤ a) (hd' : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eq : a+d = u+v+w) (h : w ≤ a) :
    |F a+F d-(F u+F v+F w)| ≤ δ*(‖a‖+‖d‖+2*(‖u‖+‖v‖)) := by
  let z := a-w
  have hz : 0 ≤ z := sub_nonneg.mpr h
  have ez : z+d = u+v := by rw [show z = a-w from rfl,sub_add_eq_add_sub,eq,add_sub_cancel_right]
  let x := z ⊓ u
  let y := z-x
  have hx : 0 ≤ x := le_inf hz hu
  have hy : 0 ≤ y := sub_nonneg.mpr inf_le_left
  have ux : 0 ≤ u-x := sub_nonneg.mpr inf_le_right
  have vy : 0 ≤ v-y := by
    apply sub_nonneg.mpr
    change z-x ≤ v
    rw [sub_le_comm]
    apply le_inf (sub_le_self _ hv)
    exact sub_le_iff_le_add.mpr (ez ▸ le_add_of_nonneg_right hd' : z ≤ u+v)
  have e : u-x+(v-y) = d := by
    rw [sub_add_sub_comm,show x+y = z from add_sub_cancel _ _,← ez,add_sub_cancel_left]
  have b := splitRoot df hz hw (show z+w = a from sub_add_cancel _ _)
  have c := splitRoot df hx hy (show x+y = z from add_sub_cancel _ _)
  have f := splitRoot df ux vy e
  have g := splitRoot df hx ux (add_sub_cancel x u)
  have k := splitRoot df hy vy (add_sub_cancel y v)
  have l : ‖z‖ ≤ ‖u‖+‖v‖ :=
    (normMono hz (show z ≤ u+v by rw [← ez]; exact le_add_of_nonneg_right hd')).trans
      (norm_add_le u v)
  rw [abs_le] at b c f g k ⊢
  constructor <;> linarith only [b,c,f,g,k,mul_le_mul_of_nonneg_left l hd]

theorem regroup (hd : 0 ≤ δ) (df : Defect F δ)
    (ha : 0 ≤ a) (hd' : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eq : a+d = u+v+w) {p q r : ℝ}
    (pa : ‖a‖ ≤ p) (pu : ‖u‖ ≤ p) (qd : ‖d‖ ≤ q) (qv : ‖v‖+‖w‖ ≤ q)
    (rv : ‖v‖ ≤ r) (rd : ∀ i, d i-w i ≤ r) :
    |F a+F d-(F u+F v+F w)| ≤ δ*(2*p+2*q+r) := by
  let X := a ⊔ u
  let E := X-a
  let Z := X-u
  have he : 0 ≤ E := sub_nonneg.mpr le_sup_left
  have hz : 0 ≤ Z := sub_nonneg.mpr le_sup_right
  have hX : ‖X‖ ≤ p := normCap ((norm_nonneg _).trans pa) (ha.trans le_sup_left)
    fun i => max_le ((coord a i).trans pa) ((coord u i).trans pu)
  have e : v+E+w = d+Z := by
    unfold E Z
    rw [add_right_comm,← add_sub_assoc,add_comm (v+w),← sub_add_eq_add_sub]
    rw [add_assoc u] at eq
    rw [show v+w = a+d-u by rw [eq,add_sub_cancel_left]]
    abel
  have hE (i) : (v+E) i = max (v i) (d i-w i) := by
    have b : a i+d i = u i+v i+w i := congrFun eq i
    change v i + (max (a i) (u i)-a i) = _
    rw [← max_sub_sub_right,add_max]
    congr 1 <;> linarith
  have hY : ‖v+E‖ ≤ r := normCap ((norm_nonneg _).trans rv) (add_nonneg hv he)
    fun i => by rw [hE]; exact max_le ((coord v i).trans rv) (rd i)
  have hQ : ‖v+E+w‖ ≤ q := by
    apply normCap ((norm_nonneg _).trans qd) (add_nonneg (add_nonneg hv he) hw)
    intro i
    rw [Pi.add_apply,hE,← max_add_add_right]
    exact max_le (by linarith only [coord v i,coord w i,qv]) (by linarith only [coord d i,qd])
  have b := splitRoot df ha he (add_sub_cancel a X)
  have c := splitRoot df hu hz (add_sub_cancel u X)
  have f := df _ _ hv he
  have g := df _ _ (add_nonneg hv he) hw
  have k := splitRoot df hd' hz e.symm
  rw [abs_le] at b c f g k ⊢
  constructor <;> linarith only [b,c,f,g,k,mul_le_mul_of_nonneg_left hX hd,
    mul_le_mul_of_nonneg_left hY hd,mul_le_mul_of_nonneg_left hQ hd]

theorem deduct (hd : 0 ≤ δ) (hom : LinearRays F) (df : Defect F δ)
    (_ha : 0 ≤ a) (hd' : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eq : a+d = u+v+w) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : t • w ≤ a) :
    |F a+F d-(F u+F v+F w)| ≤
      δ*(‖a‖ + 4/3*(‖a-t • w‖+‖d‖+‖u‖+‖v‖+(1-t)*‖w‖)) := by
  let x := a-t • w
  let y := (1-t) • w
  have hx : 0 ≤ x := sub_nonneg.mpr h
  have hy : 0 ≤ y := fun i => mul_nonneg (sub_nonneg.mpr ht') (hw i)
  have e : x+d = u+v+y := by
    unfold x y
    rw [sub_add_eq_add_sub,eq,sub_smul,one_smul,add_sub_assoc]
  have b := treeMean hd df hx hd' hu hv hy e
  have row := norm_add_le x d
  have col : ‖x+d‖ ≤ ‖u‖+‖v‖+‖y‖ := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have yn : ‖y‖ = (1-t)*‖w‖ := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht')]
  rw [yn] at col b
  rw [show F y = (1-t)*F w from hom _ _ (sub_nonneg.mpr ht') hw] at b
  have k := splitRoot df hx (show 0 ≤ t • w from fun i => mul_nonneg ht (hw i))
    (show x+t • w = a from sub_add_cancel _ _)
  rw [hom _ _ ht hw] at k
  change _ ≤ δ*(‖a‖ + 4/3*(‖x‖+‖d‖+‖u‖+‖v‖+(1-t)*‖w‖))
  rw [abs_le] at b k ⊢
  constructor <;> linarith only [b,k,mul_le_mul_of_nonneg_left row hd,
    mul_le_mul_of_nonneg_left col hd]

end ConeStability.Diagonal.Cycle
