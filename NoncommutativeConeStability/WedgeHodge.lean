import NoncommutativeConeStability.WedgeFlat

noncomputable section
namespace ConeStability.Wedge
open Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

abbrev Signs (m : ℕ) := Fin m → Bool
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

variable {m : ℕ}

def sg (s : Signs m) (i : Fin m) : ℂ := if s i then -1 else 1

@[simp] theorem sg_sq (s : Signs m) (i : Fin m) : sg s i * sg s i = 1 := by
  unfold sg
  split <;> norm_num

@[simp] theorem sg_star (s : Signs m) (i : Fin m) : star (sg s i) = sg s i := by
  unfold sg
  split <;> simp

def toggle (i : Fin m) (s : Signs m) : Signs m := fun j => if i = j then !(s j) else s j

theorem sg_toggle (i j : Fin m) (s : Signs m) :
    sg (toggle i s) j = if i = j then -sg s j else sg s j := by
  by_cases e : i = j <;> cases h : s j <;> simp [sg,toggle,h,e]

def swapSign (i : Fin m) : Signs m ≃ Signs m :=
  Function.Involutive.toPerm (toggle i) (by
    intro s
    funext j
    by_cases e : i = j <;> simp [toggle,e])

theorem sg_cross {i j : Fin m} (h : i ≠ j) : ∑ s : Signs m, sg s i * sg s j = 0 := by
  let f := fun s => sg s i * sg s j
  have e : ∑ s, f s = ∑ s, -f s := by
    refine Fintype.sum_equiv (swapSign i) _ _ ?_
    intro s
    change sg s i * sg s j = -(sg (toggle i s) i * sg (toggle i s) j)
    simp [sg_toggle,h]
  rw [sum_neg_distrib] at e
  have z : (2 : ℂ) * (∑ s, f s) = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

/-- The outer product of a sign vector normalized by the square root of m. -/
def line (s : Signs m) : Mat m := Matrix.of fun i j => (m : ℂ)⁻¹ * (sg s i * sg s j)

def hodge (s : Signs m) : Mat m := 1-line s

theorem line_mul (s t : Signs m) (i j : Fin m) :
    (line s * line t) i j = ((m : ℂ)⁻¹)^2 * sg s i * sg t j * ∑ k, sg s k * sg t k := by
  rw [mul_apply,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [line,of_apply]
  ring

theorem line_idem (hm : 0 < m) (s : Signs m) : line s * line s = line s := by
  have ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  ext i j
  rw [line_mul]
  simp [sg_sq,line]
  field_simp
  ring

theorem hodge_adj (s : Signs m) : (hodge s)ᴴ = hodge s := by
  rw [hodge,conjTranspose_sub,conjTranspose_one]
  congr 1
  ext i j
  simp [line,mul_comm]

theorem hodge_diag (s : Signs m) (i : Fin m) :
    hodge s i i = ((1-(m : ℝ)⁻¹ : ℝ) : ℂ) := by
  simp [hodge,line]

theorem hodge_total (m : ℕ) :
    ∑ s : Signs m, hodge s =
      ((Fintype.card (Signs m) : ℝ)*(1-(m : ℝ)⁻¹)) • (1 : Mat m) := by
  ext i j
  rw [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  by_cases e : i = j
  · subst j
    simp [hodge_diag]
    ring
  · simp only [hodge,sub_apply,one_apply,if_neg e,line,of_apply,zero_sub,
      sum_neg_distrib,← mul_sum,sg_cross e,mul_zero,neg_zero]

theorem hodge_meets (S : Finset (Signs m)) (hs : S.card < m) :
    ∃ x : Fin m → ℂ, x ≠ 0 ∧ ∀ s ∈ S, hodge s *ᵥ x = x := by
  let B : Matrix S (Fin m) ℂ := Matrix.of fun s i => sg s.val i
  have hk : LinearMap.ker B.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_pi] using hs
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨x,hn,?_⟩
  intro s h
  have k : ∑ i, sg s i * x i = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨s,h⟩
  have e : line s *ᵥ x = 0 := by
    funext i
    simp only [mulVec,dotProduct,line,of_apply,mul_assoc,← mul_sum,k,mul_zero,Pi.zero_apply]
  rw [hodge,sub_mulVec,one_mulVec,e,sub_zero]

def plus (m : ℕ) : Signs m := fun _ => false

theorem oneFlip (i : Fin m) :
    ∑ k, sg (plus m) k * sg (toggle i (plus m)) k = (m : ℂ)-2 := by
  calc
    _ = ∑ k : Fin m, ((1 : ℂ) - if i = k then 2 else 0) := by
      apply sum_congr rfl
      intro k _
      rw [sg_toggle]
      by_cases e : i = k <;> simp [e,sg,plus]
      ring
    _ = _ := by simp [sum_sub_distrib]

theorem hodge_distinct (hm : 3 ≤ m) :
    ∃ s t : Signs m, hodge s * hodge t ≠ hodge t * hodge s := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let s := plus m
  let t := toggle i s
  refine ⟨s,t,?_⟩
  intro eq
  have e : line s * line t = line t * line s := by
    simp only [hodge,sub_mul,mul_sub,one_mul,mul_one] at eq
    apply sub_eq_zero.mp
    calc
      _ = (1-line s-(line t-line s*line t))-(1-line t-(line s-line t*line s)) := by abel
      _ = 0 := sub_eq_zero.mpr eq
  have f := congrArg (fun X : Mat m => X i j) e
  change (line s * line t) i j = (line t * line s) i j at f
  have h₁ : ∑ k, sg s k * sg t k = (m : ℂ)-2 := oneFlip i
  have h₂ : ∑ k, sg t k * sg s k = (m : ℂ)-2 := by
    simpa only [mul_comm] using h₁
  rw [line_mul,line_mul,h₁,h₂] at f
  have ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have ne' : (m : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 2))
  have e' := mul_right_cancel₀ ne' f
  simp only [t,sg_toggle,if_pos rfl,if_neg hij] at e'
  have u : sg s i = 1 := rfl
  have v : sg s j = 1 := rfl
  rw [u,v] at e'
  field_simp at e'
  norm_num at e'

theorem hodgeFlat (hm : 3 ≤ m) : Flat (@hodge m) (1-(m : ℝ)⁻¹) (m-1) := by
  have h : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  refine ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ h), sub_lt_self _ (by positivity),
    hodge_adj,?_,hodge_diag,hodge_total m,?_,hodge_distinct hm⟩
  · intro s
    rw [hodge,sub_mul,one_mul,mul_sub,mul_one,line_idem (by omega),sub_self,sub_zero]
  · intro S hS
    exact hodge_meets S (by omega)

theorem hodge_rank (hm : 3 ≤ m) (s : Signs m) : (hodge s).rank = m-1 := by
  have h := (hodgeFlat hm).rank s
  rw [Fintype.card_fin,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,
    Complex.ofReal_natCast,mul_sub,mul_one,mul_inv_cancel₀ (by exact_mod_cast (by omega : m ≠ 0)),
    ← Nat.cast_one (R := ℂ),← Nat.cast_sub (by omega : 1 ≤ m)] at h
  exact_mod_cast h

end ConeStability.Wedge
