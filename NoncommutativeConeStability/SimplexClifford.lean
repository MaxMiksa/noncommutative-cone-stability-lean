import NoncommutativeConeStability.Chart

noncomputable section
namespace ConeStability.SimplexClifford
open Matrix
open scoped Matrix ComplexConjugate

abbrev Index (h : ℕ) := Option (Bool × Fin h)
abbrev Space (h : ℕ) := EuclideanSpace ℝ (Index h)
abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {h d : ℕ}

def tail : Space (h+1) →ₗ[ℝ] Space h where
  toFun v := (WithLp.equiv 2 _).symm fun i => v (i.map fun a => (a.1,a.2.succ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coord (v : Space (h+1)) : ℂ :=
  (v (some (true,0)) : ℂ) + v (some (false,0)) * Complex.I

lemma split_norm (v : Space (h+1)) :
    coord v * conj (coord v) = ((‖v‖^2 - ‖tail v‖^2 : ℝ) : ℂ) := by
  have e : ‖v‖^2 - ‖tail v‖^2 = v (some (true,0))^2 + v (some (false,0))^2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Index, Fintype.sum_option,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := h) (fun j => v (some (false,j))^2)]
    simp [tail]
    ring
  rw [e]
  simp [coord]
  ring_nf
  rw [Complex.I_sq]
  ring

private def block (A : Square d) (z : ℂ) :=
  fromBlocks A (z • (1 : Square d)) (conj z • (1 : Square d)) (-A)

private lemma block_sq (A : Square d) (z : ℂ) (a b : ℝ)
    (ha : A*A = a • (1 : Square d)) (hz : z * conj z = ((b-a : ℝ) : ℂ)) :
    block A z * block A z = b • 1 := by
  have e : z • (conj z • (1 : Square d)) = (b-a) • (1 : Square d) := by
    rw [smul_smul,hz]
    ext i j
    simp [Complex.real_smul]
  unfold block
  rw [fromBlocks_multiply, ← fromBlocks_one (l := Fin d) (m := Fin d) (α := ℂ),
    fromBlocks_smul]
  simp only [mul_neg,neg_mul,neg_neg,ha,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    add_neg_cancel,smul_zero]
  rw [smul_comm (conj z) z, e, ← add_smul, add_sub_cancel,smul_neg,add_neg_cancel,← add_smul,sub_add_cancel]

private def flatten (h : ℕ) : Fin (2^(h+1)) ≃ Fin (2^h) ⊕ Fin (2^h) :=
  Fintype.equivOfCardEq (by simp [pow_succ,mul_two])

private def liftMap (G : Space h →ₗ[ℝ] Square (2^h)) :
    Space (h+1) →ₗ[ℝ] Square (2^(h+1)) where
  toFun v := (block (G (tail v)) (coord v)).submatrix (flatten h) (flatten h)
  map_add' v w := by
    have e : coord (v+w) = coord v + coord w := by simp [coord]; ring
    simp only [map_add,e,block,map_add,add_smul,neg_add,← fromBlocks_add]
    rfl
  map_smul' t v := by
    have e : coord (t • v) = (t : ℂ) * coord v := by simp [coord]; ring
    have eq (z : ℂ) : ((t : ℂ) * z) • (1 : Square (2^h)) = t • z • (1 : Square (2^h)) := by
      ext i j
      simp [Complex.real_smul,mul_assoc]
    simp only [map_smul,e,block,map_mul,Complex.conj_ofReal,eq,
      RingHom.id_apply,← smul_neg,← fromBlocks_smul]
    rfl

structure Pencil (h : ℕ) where
  G : Space h →ₗ[ℝ] Square (2^h)
  starEq : ∀ v, (G v)ᴴ = G v
  square : ∀ v, G v * G v = ‖v‖^2 • (1 : Square (2^h))

/-- Add a complex coordinate as scalar off-diagonal blocks. The opposite
diagonal blocks cancel both the mixed terms in the square and the trace. -/
def extend (P : Pencil h) : Pencil (h+1) where
  G := liftMap P.G
  starEq v := by
    change ((block _ _).submatrix _ _)ᴴ = (block _ _).submatrix _ _
    simp [conjTranspose_submatrix,block,fromBlocks_conjTranspose,P.starEq,Complex.star_def]
  square v := by
    let A := block (P.G (tail v)) (coord v)
    change A.submatrix (flatten h) (flatten h) * A.submatrix (flatten h) (flatten h) = _
    rw [submatrix_mul_equiv,show A * A = ‖v‖^2 • 1 from
      block_sq _ _ _ _ (P.square _) (split_norm v),submatrix_smul,Pi.smul_apply,Pi.smul_apply,submatrix_one_equiv]

def pencil : (h : ℕ) → Pencil h
  | 0 => {
    G := {
      toFun := fun v => (v none) • (1 : Square (2^0))
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [MulAction.mul_smul] }
    starEq := by intro v; simp
    square := by
      intro v
      simp [PiLp.norm_sq_eq_of_L2,Index,Fintype.sum_option,Fintype.sum_prod_type,
        Real.norm_eq_abs,smul_mul_assoc,mul_smul_comm,smul_smul]
      rw [sq]
      rfl }
  | h+1 => extend (pencil h)

lemma traceless (v : Space (h+1)) : ((pencil (h+1)).G v).trace = 0 := by
  let A := block ((pencil h).G (tail v)) (coord v)
  change trace (A.submatrix (flatten h) (flatten h)) = 0
  change ∑ i, A (flatten h i) (flatten h i) = 0
  rw [Equiv.sum_comp (flatten h) (fun i => A i i), Fintype.sum_sum_type]
  simp [A,block]

lemma pencil_diag (v w : Space h) (e : v none = w none) (i : Fin (2^h)) :
    (pencil h).G v i i = (pencil h).G w i i := by
  induction h with
  | zero => simp [pencil,e]
  | succ h ih =>
    change block ((pencil h).G (tail v)) (coord v) (flatten h i) (flatten h i) =
      block ((pencil h).G (tail w)) (coord w) (flatten h i) (flatten h i)
    have t : tail v none = tail w none := e
    cases flatten h i with
    | inl j => exact ih (tail v) (tail w) t j
    | inr j => exact congrArg Neg.neg (ih (tail v) (tail w) t j)

end ConeStability.SimplexClifford
