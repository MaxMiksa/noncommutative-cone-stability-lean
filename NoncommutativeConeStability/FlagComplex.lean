import NoncommutativeConeStability.FlagSix

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {J : Type} [Fintype J]

def together (u v : J → ℂ) := u - Complex.I • v

theorem magnitude {y : Fin 6 → J → ℂ} (h : RealBasis y) {i j : Fin 6} (ne : i ≠ j) :
    len (together (y i) (y j)) ^ 2 = 2 := by
  let z := together (y i) (y j)
  have a : star z ⬝ᵥ z = 2 := by
    simp only [z,together,star_sub,star_smul,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,h.unit,h.orth i j ne,h.orth j i (Ne.symm ne),
      smul_eq_mul,Complex.star_def,Complex.conj_I]
    norm_num [Complex.I_mul_I]
  have eq : star z ⬝ᵥ z = (len z : ℂ)^2 := by
    rw [dotProduct_comm]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((EuclideanSpace.equiv J ℂ).symm z)
  rw [a] at eq
  exact_mod_cast eq.symm

theorem togetherEnergy {y : Fin 6 → J → ℂ} (h : RealBasis y) {i j : Fin 6} (ne : i ≠ j)
    (w : Probe J) :
    evalAt w.val (rankOne (normal (together (y i) (y j)))) =
      energy (star (y i) ⬝ᵥ normal w.val) (star (y j) ⬝ᵥ normal w.val) := by
  rw [evalRank,normal,star_smul,smul_dotProduct,smul_eq_mul,map_mul]
  have e : Complex.normSq (star ((len (together (y i) (y j)) : ℂ)⁻¹)) = (2:ℝ)⁻¹ := by
    rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,map_inv₀]
    simp [Complex.normSq_ofReal,← pow_two,magnitude h ne]
  rw [e,together,star_sub,star_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    Complex.star_def,Complex.conj_I,neg_mul,sub_neg_eq_add,energy]
  ring

theorem realCoefficient {x y : J → ℂ} (hx : star x = x) (hy : star y = y) :
    (star x ⬝ᵥ normal y).im = 0 := by
  have h : star (star x ⬝ᵥ normal y) = star x ⬝ᵥ normal y := by
    rw [← star_dotProduct,normalReal hy,hx,dotProduct_comm]
  have k := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at k
  linarith

theorem annihilate (w : Probe J) (u : J → ℂ) (h : star u ⬝ᵥ w.val = 0) :
    evalAt w.val (rankOne u) = 0 := by
  rw [evalRank,normal,dotProduct_smul,h,smul_zero,map_zero]

theorem completion {m r : ℕ} (hr : 4 ≤ r) (hm : 4*r ≤ m) : CanComplete m r := by
  intro x real orth
  have d : 6 ≤ Fintype.card (Slice m r) := by
    rw [dimension]
    have t := dimensionLower hr hm
    nlinarith
  obtain ⟨y,h,e,f⟩ := six x real orth d
  let i : Bool → Fin 6 := fun b => if b then 0 else 2
  let j : Bool → Fin 6 := fun b => if b then 1 else 3
  have ne (b : Bool) : i b ≠ j b := by cases b <;> decide
  let z := fun b => normal (x b).val
  let u := fun b => together (y (i b)) (y (j b))
  have nz (b : Bool) : u b ≠ 0 := by
    intro k
    have a : len (u b)^2 = 2 := magnitude h (ne b)
    simp [k,len] at a
  let M : Matrix (Fin 4) (Slice m r) ℂ :=
    Matrix.of ![star (z true),star (z false),star (normal (u true)),star (normal (u false))]
  refine ⟨⟨fun b => rankOne (z b),fun b => rankOne (normal (u b)),
    fun b w => star (y (i b)) ⬝ᵥ normal w.val,fun b w => star (y (j b)) ⬝ᵥ normal w.val,
    fun b => projPos (normed (x b).property),fun b => projPos (normed (nz b)),
    fun b => normalFix (x b).property,fun b => ⟨⟨u b,nz b⟩,normalFix (nz b)⟩,
    fun b w => togetherEnergy h (ne b) w,fun w a b =>
      ⟨realCoefficient (h.real _) a,realCoefficient (h.real _) a⟩,?_,M.mulVecLin,?_⟩⟩
  · intro w
    have t := bessel y h.unit h.orth w
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,Fin.sum_univ_zero,add_zero] at t
    norm_num [evalRank] at t
    simp only [evalRank,i,j,z,← e,← f,if_true,Bool.false_eq_true,if_false]
    simp only [show (2 : Fin 3).succ = 3 by decide,show (3 : Fin 4).succ = 4 by decide,
      show (2 : Fin 5).succ = 3 by decide,show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 5).succ = 4 by decide,
      show (4 : Fin 5).succ = 5 by decide] at t
    linarith only [t]
  · intro w hw b
    cases b
    · exact ⟨annihilate w _ (congrFun hw 1),annihilate w _ (congrFun hw 3)⟩
    · exact ⟨annihilate w _ (congrFun hw 0),annihilate w _ (congrFun hw 2)⟩

theorem complementBound {m r : ℕ} [Nonempty (Slice m r)] (hr : 4 ≤ r) (hm : 4*r ≤ m)
    {F : Block m r → ℝ}
    (f : Certificate (tests (exteriorFlat (m := m) (r := r) (by omega) (by omega))) F)
    (v : Signs m) : |F (1-proj r v)| ≤ 1 := by
  have h := exteriorFlat (m := m) (r := r) (by omega) (by omega)
  obtain ⟨g⟩ := deterministic hr hm h (completion hr hm)
  exact negativeLeaf h hr hm (rigidity (by omega) (by omega) h) g f v

end ConeStability.Flag
