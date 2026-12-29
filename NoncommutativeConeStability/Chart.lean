import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import NoncommutativeConeStability.FiveRays
import Mathlib.Analysis.Normed.Lp.ProdLp

noncomputable section

namespace ConeStability.FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix

/-- A Hermitian matrix with diagonal entries t+z and t-z and lower left
    entry u+iv. Its operator norm is the sum of the absolute scalar
    part and the Euclidean length of the vector part. -/
abbrev Plane := WithLp 2 (ℝ × ℝ)
abbrev Space := WithLp 2 (ℝ × Plane)
abbrev Hermitian := WithLp 1 (ℝ × Space)

def cone (x : Hermitian) := ‖x.snd‖ ≤ x.fst

def time : Hermitian →ₗ[ℝ] ℝ where
  toFun := fun x => x.fst
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def z : Hermitian →ₗ[ℝ] ℝ where
  toFun := fun x => x.snd.fst
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def u : Hermitian →ₗ[ℝ] ℝ where
  toFun := fun x => x.snd.snd.fst
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def v : Hermitian →ₗ[ℝ] ℝ where
  toFun := fun x => x.snd.snd.snd
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def trace := (2 : ℝ) • time
def first := time + z

theorem tr_eq (x) : trace x = 2 * time x := rfl
theorem first_eq (x) : first x = time x + z x := rfl

theorem ext {x y : Hermitian} (hp : first x = first y) (hu : u x = u y)
    (hv : v x = v y) (ht : trace x = trace y) : x = y := by
  rw [tr_eq,tr_eq] at ht
  rw [first_eq,first_eq] at hp
  have he : time x = time y := by linarith
  have hz : z x = z y := by linarith
  apply (WithLp.equiv 1 (ℝ × Space)).injective
  refine Prod.ext he ?_
  apply (WithLp.equiv 2 (ℝ × Plane)).injective
  refine Prod.ext hz ?_
  apply (WithLp.equiv 2 (ℝ × ℝ)).injective
  exact Prod.ext hu hv

theorem space_sq (x : Hermitian) : ‖x.snd‖^2 = (z x)^2 + ((u x)^2 + (v x)^2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem norm_eq (x : Hermitian) : ‖x‖ = |time x| + ‖x.snd‖ := by
  rw [WithLp.prod_norm_eq_of_L1,Real.norm_eq_abs]
  rfl

theorem time_nonneg {x} (hx : cone x) : 0 ≤ time x := (norm_nonneg _).trans hx

theorem positive_norm {x} (hx : cone x) : ‖x‖ = time x + ‖x.snd‖ := by
  rw [norm_eq,abs_of_nonneg (time_nonneg hx)]

theorem cone_add {x y} (hx : cone x) (hy : cone y) : cone (x+y) := by
  exact (norm_add_le x.snd y.snd).trans (add_le_add hx hy)

theorem cone_smul {a : ℝ} {x} (ha : 0 ≤ a) (hx : cone x) : cone (a • x) := by
  unfold cone
  rw [WithLp.smul_fst,WithLp.smul_snd,norm_smul,Real.norm_of_nonneg ha,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hx ha

theorem monotone {x y} (hx : cone x) (hy : cone y) : ‖x‖ ≤ ‖x+y‖ := by
  rw [positive_norm hx,positive_norm (cone_add hx hy),map_add,WithLp.add_snd]
  have h : ‖y.snd‖ ≤ time y := hy
  have ht := norm_sub_le (x.snd + y.snd) y.snd
  rw [add_sub_cancel_right] at ht
  linarith

theorem range {x} (hx : cone x) : ‖x‖ ≤ trace x ∧ trace x ≤ 2 * ‖x‖ := by
  rw [positive_norm hx,tr_eq]
  have h : ‖x.snd‖ ≤ time x := hx
  constructor <;> linarith [norm_nonneg x.snd]

theorem bound {x} (hx : cone x) : first x ≤ ‖x‖ := by
  rw [positive_norm hx,first_eq]
  apply add_le_add_left
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [space_sq]
  linarith [sq_nonneg (u x),sq_nonneg (v x)]

def rank (a b : ℝ) : Hermitian :=
  (WithLp.equiv 1 (ℝ × Space)).symm ((1+a^2+b^2)/2,
    (WithLp.equiv 2 (ℝ × Plane)).symm ((1-a^2-b^2)/2,
      (WithLp.equiv 2 (ℝ × ℝ)).symm (a,b)))

theorem rank_time (a b) : time (rank a b) = (1+a^2+b^2)/2 := rfl
theorem rank_z (a b) : z (rank a b) = (1-a^2-b^2)/2 := rfl
theorem rank_u (a b) : u (rank a b) = a := rfl
theorem rank_v (a b) : v (rank a b) = b := rfl

theorem rank_trace (a b) : trace (rank a b) = 1+a^2+b^2 := by
  rw [tr_eq,rank_time]
  ring

theorem rank_first (a b) : first (rank a b) = 1 := by
  rw [first_eq,rank_time,rank_z]
  ring

theorem rank_radius (a b) : ‖(rank a b).snd‖ = time (rank a b) := by
  have h : ‖(rank a b).snd‖ ^ 2 = time (rank a b) ^ 2 := by
    rw [space_sq,rank_time,rank_z,rank_u,rank_v]
    ring
  have ht : 0 ≤ time (rank a b) := by rw [rank_time]; linarith [Model.denominator a b]
  exact le_antisymm (le_of_sq_le_sq h.le ht) (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem rank_pos (a b) : cone (rank a b) := (rank_radius a b).le

theorem rank_size (a b) : ‖rank a b‖ = 1+a^2+b^2 := by
  rw [positive_norm (rank_pos a b),rank_radius,rank_time]
  ring

def B : Hermitian →ₗ[ℝ] Hermitian →ₗ[ℝ] ℝ :=
  (4 : ℝ) • (z.smulRight z + (u.smulRight u + v.smulRight v))

theorem bilinear (x y) :
    B x y = 4 * (z x * z y + (u x * u y + v x * v y)) := rfl

theorem symmetric (x y) : B x y = B y x := by
  rw [bilinear,bilinear]
  ring

theorem diagonal (x) : B x x = 4 * ‖x.snd‖^2 := by
  rw [bilinear,space_sq]
  ring

theorem nonnegative (x) : 0 ≤ B x x := by
  rw [diagonal]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

theorem faithful (x) (ht : trace x = 0) (hb : B x x = 0) : x = 0 := by
  rw [tr_eq] at ht
  rw [diagonal] at hb
  have hs : ‖x.snd‖^2 = 0 := by linarith
  have hn : ‖x.snd‖ = 0 := by nlinarith
  apply norm_eq_zero.mp
  rw [norm_eq,hn,show time x = 0 by linarith]
  simp

theorem radius {x} (hx : cone x) : B x x = (2 * ‖x‖ - trace x)^2 := by
  rw [diagonal,positive_norm hx,tr_eq]
  ring

theorem cauchy (w x) : (B w x)^2 ≤ B w w * B x x := by
  have h : ∀ t : ℝ, 0 ≤ B w w * (t*t) + 2 * B w x * t + B x x := by
    intro t
    have ht := nonnegative (t • w + x)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at ht
    rw [symmetric x w] at ht
    linarith only [ht]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

def test (a b : ℝ) : Hermitian →ₗ[ℝ] ℝ :=
  time + (2*(1+a^2+b^2))⁻¹ • B (rank a b)

theorem pairing (a b x) :
    B (rank a b) x = (1+a^2+b^2)*(2*test a b x - trace x) := by
  rw [tr_eq]
  change _ = _ * (2 * (time x + (2*(1+a^2+b^2))⁻¹ * B (rank a b) x) - _)
  have hn : 2*(1+a^2+b^2) ≠ 0 := (mul_pos (by norm_num) (Model.denominator a b)).ne'
  calc
    _ = (2*(1+a^2+b^2)) * ((2*(1+a^2+b^2))⁻¹ * B (rank a b) x) :=
      (mul_inv_cancel_left₀ hn _).symm
    _ = _ := by ring

theorem value (a b x) : (1+a^2+b^2) * test a b x =
    first x + 2*(a*u x+b*v x) + (a^2+b^2)*(trace x - first x) := by
  have h := pairing a b x
  rw [bilinear,rank_z,rank_u,rank_v,tr_eq] at h
  rw [first_eq,tr_eq]
  linarith only [h]

theorem test_bound (a b x) : |test a b x - time x| ≤ ‖x.snd‖ := by
  have h := cauchy (rank a b) x
  rw [diagonal,diagonal,rank_radius,rank_time,pairing,tr_eq] at h
  have hp := sq_pos_of_pos (Model.denominator a b)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

theorem eval (a b) {x} (hx : cone x) :
    0 ≤ test a b x ∧ test a b x ≤ ‖x‖ ∧ trace x - test a b x ≤ ‖x‖ := by
  obtain ⟨h1,h2⟩ := abs_le.mp (test_bound a b x)
  have ht : ‖x.snd‖ ≤ time x := hx
  rw [positive_norm hx,tr_eq]
  exact ⟨by linarith,by linarith,by linarith⟩

def model : Model cone where
  add := cone_add
  mul := cone_smul
  mono := monotone
  tr := trace
  p := first
  u := u
  v := v
  ext := ext
  bound := bound
  range := range
  rank := rank
  pos := rank_pos
  first := rank_first
  realPart := rank_u
  imagPart := rank_v
  trace := rank_trace
  size := rank_size
  test := test
  value := value
  eval := eval
  B := B
  symm := symmetric
  nonneg := nonnegative
  faithful := faithful
  radius := radius
  pairing := pairing

theorem witness :
    ∃ F : Hermitian → ℝ,
      (∀ (a : ℝ) x, 0 ≤ a → cone x → F (a • x) = a * F x) ∧
      (∀ x y, cone x → cone y → |F (x+y) - F x - F y| ≤ ‖x+y‖) ∧
      (∀ x, cone x → |F x| ≤ 41/40 * ‖x‖) ∧
      (∀ l : Hermitian →ₗ[ℝ] ℝ, ∃ x, cone x ∧ ‖x‖ = 1 ∧ 41/40 ≤ |F x - l x|) :=
  model.frame.witness model.chart

theorem lower {K : ℝ} (hk : ConeBound cone K) : 41/40 ≤ K :=
  Model.lower hk model

theorem strict {K : ℝ} (hk : ConeBound cone K) : 1/2 < K := by
  linarith [lower hk]


abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

def spin (x : Hermitian) : Two :=
  !![(z x : ℂ), (u x : ℂ) - (v x : ℂ)*Complex.I;
    (u x : ℂ) + (v x : ℂ)*Complex.I, -(z x : ℂ)]

theorem spin_star (x) : (spin x)ᴴ = spin x := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;> simp [spin,Complex.star_def,sub_eq_add_neg]

theorem spin_sq (x) : spin x * spin x = ‖x.snd‖^2 • (1 : Two) := by
  rw [space_sq]
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [spin,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.real_smul] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem spin_norm (x) : ‖spin x‖ = ‖x.snd‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (spin x)
  rw [spin_star,spin_sq,norm_smul,norm_one,mul_one,Real.norm_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg (spin x),norm_nonneg x.snd]

def encode : Hermitian →ₗ[ℝ] Two where
  toFun := fun x => time x • (1 : Two) + spin x
  map_add' := by
    intro x y
    have h : spin (x+y) = spin x + spin y := by
      ext i j
      all_goals fin_cases i <;> fin_cases j <;> simp [spin] <;> ring
    rw [map_add,add_smul,h,add_add_add_comm]
  map_smul' := by
    intro a x
    have h : spin (a • x) = a • spin x := by
      ext i j
      all_goals fin_cases i <;> fin_cases j <;> simp [spin,Complex.real_smul] <;> ring
    simp only [map_smul,smul_eq_mul,mul_smul,h,smul_add,RingHom.id_apply]

theorem encode_eq x : encode x = time x • (1 : Two) + spin x := rfl

theorem encode_star x : (encode x)ᴴ = encode x := by
  rw [encode_eq,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,spin_star]
  simp

theorem psd_scale {A : Two} (h : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  have hp := h.conjTranspose_mul_mul_same (Real.sqrt c • (1 : Two))
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_one,smul_mul_assoc,
      one_mul,mul_smul_comm,mul_one,smul_smul,Real.mul_self_sqrt hc] at hp
  exact hp

theorem diagonal_sum {A : Two} (h : A.PosSemidef) : 0 ≤ (A 0 0).re + (A 1 1).re := by
  have h0 := h.re_dotProduct_nonneg ![1,0]
  have h1 := h.re_dotProduct_nonneg ![0,1]
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two] at h0 h1
  exact add_nonneg h0 h1

theorem sum_eq (x) (a b : ℝ) :
    let A := a • (1 : Two) + b • spin x
    (A 0 0).re + (A 1 1).re = 2*a := by
  simp [spin,Complex.real_smul]
  ring

def shift (x : Hermitian) (s : ℝ) := s • (1 : Two) + spin x

theorem shift_star (x s) : (shift x s)ᴴ = shift x s := by
  unfold shift
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,spin_star]
  simp

theorem shift_sum x s : (shift x s 0 0).re + (shift x s 1 1).re = 2*s := by
  simpa [shift] using sum_eq x s 1

theorem shift_mul (x : Hermitian) (s t : ℝ) (h : s^2 = ‖x.snd‖^2) :
    shift x s * shift x t = (s+t) • shift x s := by
  unfold shift
  rw [add_mul,mul_add,mul_add,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one,spin_sq,← h,smul_add,smul_smul,smul_smul,
    add_comm (t • spin x),add_add_add_comm,← add_smul,← add_smul]
  rw [show s*t+s^2 = (s+t)*s by ring]

theorem spin_zero {x : Hermitian} (h : ‖x.snd‖ = 0) : spin x = 0 :=
  norm_eq_zero.mp ((spin_norm x).trans h)

theorem psd_shift (x : Hermitian) : (shift x ‖x.snd‖).PosSemidef := by
  rcases (norm_nonneg x.snd).eq_or_lt with h | h
  · rw [shift,spin_zero h.symm,← h,zero_smul,add_zero]
    exact Matrix.PosSemidef.zero
  have ha := Matrix.posSemidef_conjTranspose_mul_self (shift x ‖x.snd‖)
  rw [shift_star,shift_mul x _ _ rfl] at ha
  have hp := add_pos h h
  have hb := psd_scale ha (inv_pos.mpr hp).le
  rwa [inv_smul_smul₀ hp.ne'] at hb

theorem encode_pos {x} (hx : cone x) : (encode x).PosSemidef := by
  have ht : ‖x.snd‖ ≤ time x := hx
  have h := (psd_scale Matrix.PosSemidef.one (sub_nonneg.mpr ht)).add (psd_shift x)
  rw [shift,← add_assoc,← add_smul,sub_add_cancel] at h
  exact h

theorem decode_pos {x} (hx : (encode x).PosSemidef) : cone x := by
  change ‖x.snd‖ ≤ time x
  rcases (norm_nonneg x.snd).eq_or_lt with h | h
  · have ha := diagonal_sum hx
    change 0 ≤ (shift x (time x) 0 0).re + (shift x (time x) 1 1).re at ha
    rw [shift_sum] at ha
    linarith
  have ha := hx.conjTranspose_mul_mul_same (shift x (-‖x.snd‖))
  change ((shift x (-‖x.snd‖))ᴴ * shift x (time x) * shift x (-‖x.snd‖)).PosSemidef at ha
  rw [shift_star,shift_mul x _ _ (neg_sq _),smul_mul_assoc,shift_mul x _ _ (neg_sq _),
    smul_smul] at ha
  have ht := diagonal_sum ha
  simp only [Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,← mul_add,shift_sum] at ht
  by_contra! hn
  have h1 : -‖x.snd‖ + time x < 0 := by linarith
  have h2 := mul_pos_of_neg_of_neg h1 (add_neg (neg_neg_of_pos h) (neg_neg_of_pos h))
  exact (not_lt_of_ge ht) (mul_neg_of_pos_of_neg h2 (by linarith))

theorem norm_nonnegative_time {x} (ht : 0 ≤ time x) : ‖encode x‖ = ‖x‖ := by
  rw [norm_eq,abs_of_nonneg ht]
  apply le_antisymm
  · rw [encode_eq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_one,mul_one,Real.norm_of_nonneg ht,spin_norm]
  rcases (norm_nonneg x.snd).eq_or_lt with h | h
  · rw [encode_eq,spin_zero h.symm,add_zero,norm_smul,norm_one,mul_one,Real.norm_of_nonneg ht]
    linarith
  have hn : shift x ‖x.snd‖ ≠ 0 := by
    intro hz
    have ha := shift_sum x ‖x.snd‖
    rw [hz] at ha
    simp at ha
    exact (norm_pos_iff.mp h) ha
  have he := norm_mul_le (shift x ‖x.snd‖) (shift x (time x))
  rw [shift_mul x _ _ rfl,norm_smul,Real.norm_of_nonneg (add_nonneg h.le ht),mul_comm,
    add_comm] at he
  exact le_of_mul_le_mul_left he (norm_pos_iff.mpr hn)

theorem encode_norm {x} (hx : cone x) : ‖encode x‖ = ‖x‖ :=
  norm_nonnegative_time (time_nonneg hx)

def unpack (A : Two) : Hermitian :=
  (WithLp.equiv 1 (ℝ × Space)).symm (((A 0 0).re + (A 1 1).re)/2,
    (WithLp.equiv 2 (ℝ × Plane)).symm (((A 0 0).re - (A 1 1).re)/2,
      (WithLp.equiv 2 (ℝ × ℝ)).symm ((A 1 0).re,(A 1 0).im)))

theorem unpack_time (A) : time (unpack A) = ((A 0 0).re + (A 1 1).re)/2 := rfl
theorem unpack_z (A) : z (unpack A) = ((A 0 0).re - (A 1 1).re)/2 := rfl
theorem unpack_u (A) : u (unpack A) = (A 1 0).re := rfl
theorem unpack_v (A) : v (unpack A) = (A 1 0).im := rfl

def decode : Two →ₗ[ℝ] Hermitian where
  toFun := unpack
  map_add' := by
    intro A B
    apply ext <;> simp [map_add,first_eq,tr_eq,unpack_time,unpack_z,unpack_u,unpack_v] <;> ring
  map_smul' := by
    intro a A
    apply ext <;> simp [map_smul,first_eq,tr_eq,unpack_time,unpack_z,unpack_u,unpack_v,
      Complex.real_smul] <;> ring

theorem decode_encode (x) : decode (encode x) = x := by
  change unpack (encode x) = x
  apply ext <;> simp [first_eq,tr_eq,unpack_time,unpack_z,unpack_u,unpack_v,
    encode_eq,spin,Matrix.one_apply,Complex.real_smul] <;> ring

theorem encode_decode {A : Two} (h : A.IsHermitian) : encode (decode A) = A := by
  change encode (unpack A) = A
  have ha := congrArg Complex.im (h.apply 0 0)
  have hb := congrArg Complex.im (h.apply 1 1)
  have hc := congrArg Complex.re (h.apply 0 1)
  have hd := congrArg Complex.im (h.apply 0 1)
  simp [Complex.star_def] at ha hb hc hd
  ext i j
  all_goals apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;>
    simp [encode_eq,spin,Matrix.one_apply,unpack_time,unpack_z,unpack_u,unpack_v,
      Complex.real_smul] <;> linarith

theorem positive_iff (x) : (encode x).PosSemidef ↔ cone x := ⟨decode_pos,encode_pos⟩

def positive (A : Two) : Prop := A.PosSemidef


abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def psd {n : ℕ} (A : Square n) : Prop := A.PosSemidef

variable {n : ℕ}

def inclusion (h : 2 ≤ n) : Matrix (Fin n) (Fin 2) ℂ :=
  fun i j => if i = Fin.castLE h j then 1 else 0

theorem columns (h : 2 ≤ n) : (inclusion h)ᴴ * inclusion h = (1 : Two) := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (Fin.castLE h i)]
  · simp [inclusion,Matrix.one_apply,Fin.ext_iff]
  · intro k _ hk
    simp [inclusion,hk]
  · simp

theorem inclusion_norm (h : 2 ≤ n) : ‖inclusion h‖ = 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self (inclusion h)
  rw [columns,norm_one] at e
  nlinarith [norm_nonneg (inclusion h)]

def compress (h : 2 ≤ n) : Square n →ₗ[ℝ] Two where
  toFun := fun A => (inclusion h)ᴴ * A * inclusion h
  map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

def expand (h : 2 ≤ n) : Two →ₗ[ℝ] Square n where
  toFun := fun A => inclusion h * A * (inclusion h)ᴴ
  map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem retract (h : 2 ≤ n) (A) : compress h (expand h A) = A := by
  change (inclusion h)ᴴ * (inclusion h * A * (inclusion h)ᴴ) * inclusion h = A
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,columns,Matrix.one_mul,Matrix.mul_assoc,
    columns,Matrix.mul_one]

theorem compress_pos (h : 2 ≤ n) {A} (ha : psd A) : positive (compress h A) :=
  Matrix.PosSemidef.conjTranspose_mul_mul_same ha (inclusion h)

theorem expand_pos (h : 2 ≤ n) {A} (ha : positive A) : psd (expand h A) :=
  Matrix.PosSemidef.mul_mul_conjTranspose_same ha (inclusion h)

theorem contract (h : 2 ≤ n) (A) : ‖compress h A‖ ≤ ‖A‖ := by
  have ht := Matrix.l2_opNorm_mul ((inclusion h)ᴴ * A) (inclusion h)
  have hu := Matrix.l2_opNorm_mul (inclusion h)ᴴ A
  rw [Matrix.l2_opNorm_conjTranspose,inclusion_norm,one_mul] at hu
  rw [inclusion_norm,mul_one] at ht
  exact ht.trans hu

theorem expand_norm (h : 2 ≤ n) (A) : ‖expand h A‖ = ‖A‖ := by
  have ht := Matrix.l2_opNorm_mul (inclusion h * A) (inclusion h)ᴴ
  have hu := Matrix.l2_opNorm_mul (inclusion h) A
  rw [inclusion_norm,one_mul] at hu
  rw [Matrix.l2_opNorm_conjTranspose,inclusion_norm,mul_one] at ht
  have hb := contract h (expand h A)
  rw [retract] at hb
  exact le_antisymm (ht.trans hu) hb

theorem corner_pos (h : 2 ≤ n) {A} (ha : psd A) : cone (decode (compress h A)) := by
  apply decode_pos
  have hp := compress_pos h ha
  rw [encode_decode (Matrix.PosSemidef.isHermitian hp)]
  exact hp

theorem corner_bound (h : 2 ≤ n) {A} (ha : psd A) : ‖decode (compress h A)‖ ≤ ‖A‖ := by
  rw [← encode_norm (corner_pos h ha),encode_decode
    (Matrix.PosSemidef.isHermitian (compress_pos h ha))]
  exact contract h _

theorem matrix_witness (h : 2 ≤ n) :
    ∃ F : Square n → ℝ,
      (∀ (a : ℝ) x, 0 ≤ a → psd x → F (a • x) = a * F x) ∧
      (∀ x y, psd x → psd y → |F (x+y) - F x - F y| ≤ ‖x+y‖) ∧
      (∀ x, psd x → |F x| ≤ 41/40 * ‖x‖) ∧
      (∀ l : Square n →ₗ[ℝ] ℝ, ∃ x, psd x ∧ ‖x‖ = 1 ∧ 41/40 ≤ |F x - l x|) := by
  obtain ⟨F,hom,add,bnd,dist⟩ := witness
  refine ⟨fun A => F (decode (compress h A)), ?_, ?_, ?_, ?_⟩
  · intro a A ha hA
    simp only [map_smul]
    exact hom _ _ ha (corner_pos h hA)
  · intro A B hA hB
    have he := add _ _ (corner_pos h hA) (corner_pos h hB)
    have hb := corner_bound h (Matrix.PosSemidef.add hA hB)
    simp only [map_add] at hb ⊢
    exact he.trans hb
  · intro A hA
    exact (bnd _ (corner_pos h hA)).trans
      (mul_le_mul_of_nonneg_left (corner_bound h hA) (by norm_num))
  · intro l
    obtain ⟨x,hx,hu,he⟩ := dist (l.comp ((expand h).comp encode))
    refine ⟨expand h (encode x), expand_pos h (encode_pos hx), ?_, ?_⟩
    · rw [expand_norm,encode_norm hx,hu]
    · simp only [retract,decode_encode]
      exact he

theorem matrix_lower_all (h : 2 ≤ n) {K : ℝ} (hk : ConeBound (@psd n) K) : 41/40 ≤ K := by
  obtain ⟨F,hh,hd,_,hl⟩ := matrix_witness h
  obtain ⟨l,hb⟩ := hk F 1 zero_le_one hh (by simpa using hd)
  obtain ⟨x,hx,hu,he⟩ := hl l
  have ht := hb x hx
  rw [hu,mul_one,mul_one] at ht
  exact he.trans ht

theorem matrix_lower {K : ℝ} (hk : ConeBound positive K) : 41/40 ≤ K :=
  matrix_lower_all (le_refl 2) hk

theorem three_strict {K : ℝ} (hk : ConeBound (@psd 3) K) : 1 < K := by
  linarith [matrix_lower_all (by norm_num : 2 ≤ 3) hk]


def saCone (A : selfAdjoint (Square n)) : Prop := psd A.val

def realProjection : Square n →ₗ[ℝ] selfAdjoint (Square n) where
  toFun := fun A => ⟨(2:ℝ)⁻¹ • (A + Aᴴ), by
    change ((2:ℝ)⁻¹ • (A + Aᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose,add_comm]⟩
  map_add' := by
    intro A B
    apply Subtype.ext
    change (2:ℝ)⁻¹ • (A+B+(A+B)ᴴ) = (2:ℝ)⁻¹ • (A+Aᴴ) + (2:ℝ)⁻¹ • (B+Bᴴ)
    rw [Matrix.conjTranspose_add,add_add_add_comm,smul_add]
  map_smul' := by
    intro a A
    apply Subtype.ext
    change (2:ℝ)⁻¹ • (a • A + (a • A)ᴴ) = a • ((2:ℝ)⁻¹ • (A+Aᴴ))
    rw [Matrix.conjTranspose_smul,star_trivial,← smul_add,smul_comm]

theorem fixed {A : Square n} (h : psd A) : (realProjection A).val = A := by
  change (2:ℝ)⁻¹ • (A+Aᴴ) = A
  rw [show Aᴴ = A from Matrix.PosSemidef.isHermitian h,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

theorem sa_witness (h : 2 ≤ n) :
    ∃ F : selfAdjoint (Square n) → ℝ,
      (∀ (a : ℝ) x, 0 ≤ a → saCone x → F (a • x) = a * F x) ∧
      (∀ x y, saCone x → saCone y → |F (x+y) - F x - F y| ≤ ‖x+y‖) ∧
      (∀ x, saCone x → |F x| ≤ 41/40 * ‖x‖) ∧
      (∀ l : selfAdjoint (Square n) →ₗ[ℝ] ℝ,
        ∃ x, saCone x ∧ ‖x‖ = 1 ∧ 41/40 ≤ |F x - l x|) := by
  obtain ⟨F,hom,add,bnd,dist⟩ := matrix_witness h
  refine ⟨fun A => F A.val,fun a A ha hA => hom a A.val ha hA,
    fun A B hA hB => add A.val B.val hA hB,fun A hA => bnd A.val hA,?_⟩
  intro l
  obtain ⟨x,hx,hu,he⟩ := dist (l.comp realProjection)
  refine ⟨realProjection x, ?_, ?_, ?_⟩
  · unfold saCone
    rwa [fixed hx]
  · change ‖(realProjection x).val‖ = 1
    rwa [fixed hx]
  · simp only [fixed hx]
    exact he

scoped instance saNormedSpace : NormedSpace ℝ (selfAdjoint (Square n)) where
  norm_smul_le t x := norm_smul_le t x.val

theorem sa_lower (h : 2 ≤ n) {K : ℝ} (hk : ConeBound (@saCone n) K) : 41/40 ≤ K := by
  obtain ⟨F,hh,hd,_,hl⟩ := sa_witness h
  obtain ⟨l,hb⟩ := hk F 1 zero_le_one hh (by simpa using hd)
  obtain ⟨x,hx,hu,he⟩ := hl l
  have ht := hb x hx
  rw [hu,mul_one,mul_one] at ht
  exact he.trans ht


theorem norm_encode_all (x : Hermitian) : ‖encode x‖ = ‖x‖ := by
  rcases le_total 0 (time x) with h | h
  · exact norm_nonnegative_time h
  simpa using norm_nonnegative_time (x := -x) (by rw [map_neg]; exact neg_nonneg.mpr h)

def coordinates : Hermitian ≃ₗᵢ[ℝ] selfAdjoint Two where
  toFun := fun x => ⟨encode x,encode_star x⟩
  invFun := fun A => decode A.val
  left_inv := decode_encode
  right_inv := fun A => Subtype.ext (encode_decode (show A.val.IsHermitian from A.property))
  map_add' := fun x y => Subtype.ext (map_add encode x y)
  map_smul' := fun a x => Subtype.ext (map_smul encode a x)
  norm_map' := norm_encode_all

theorem cone_coordinates (x : Hermitian) : saCone (coordinates x) ↔ cone x :=
  positive_iff x

theorem transport {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : X → Prop} {D : Y → Prop}
    (e : X ≃ₗᵢ[ℝ] Y) (hc : ∀ x, D (e x) ↔ C x) {K : ℝ} (hb : ConeBound C K) :
    ConeBound D K := by
  intro F δ hd hom add
  have hh : ∀ (a : ℝ) x, 0 ≤ a → C x → F (e (a • x)) = a * F (e x) := by
    intro a x ha hx
    rw [map_smul,hom a _ ha ((hc x).mpr hx)]
  have ha : ∀ x y, C x → C y → |F (e (x+y)) - F (e x) - F (e y)| ≤ δ * ‖x+y‖ := by
    intro x y hx hy
    have h := add _ _ ((hc x).mpr hx) ((hc y).mpr hy)
    rwa [← map_add,e.norm_map] at h
  obtain ⟨l,hl⟩ := hb (fun x => F (e x)) δ hd hh ha
  refine ⟨l.comp e.symm.toLinearEquiv.toLinearMap,fun y hy => ?_⟩
  have hx : C (e.symm y) := (hc _).mp (by simpa using hy)
  simpa using hl _ hx

theorem bound_iff (K : ℝ) : ConeBound (@saCone 2) K ↔ ConeBound cone K := by
  constructor
  · apply transport coordinates.symm
    intro y
    simpa using (cone_coordinates (coordinates.symm y)).symm
  exact transport coordinates cone_coordinates

/-- Failure of assigning zero to every ordinary input. -/
theorem zero_extension_fails (F : Hermitian → ℝ)
    (special : ∀ x, model.frame.Leaf true x → F x = 41/40 * ‖x‖)
    (ordinary : ∀ x, (∀ s, ¬ model.frame.Leaf s x) → F x = 0) :
    ∃ x y, cone x ∧ cone y ∧ ‖x+y‖ = 2 ∧
      |F (x+y) - F x - F y| = 1.189 * ‖x+y‖ := by
  let x := rank (2/5) 0
  let y := rank (-2/5) 0
  have hx : model.frame.Leaf true x := by
    refine ⟨0, ?_⟩
    change x = ‖x‖ • model.projection (2/5) 0
    unfold x
    rw [rank_size,Model.projection,smul_inv_smul₀ (Model.denominator _ _).ne']
    rfl
  have hy : model.frame.Leaf true y := by
    refine ⟨1, ?_⟩
    change y = ‖y‖ • model.projection (-2/5) 0
    unfold y
    rw [rank_size,Model.projection,smul_inv_smul₀ (Model.denominator _ _).ne']
    rfl
  have hs : ‖(x+y).snd‖^2 = (0.84:ℝ)^2 := by
    rw [space_sq]
    norm_num [x,y,map_add,rank_z,rank_u,rank_v]
  have hr : ‖(x+y).snd‖ = 0.84 := by nlinarith [norm_nonneg (x+y).snd]
  have hn : ‖x+y‖ = 2 := by
    rw [positive_norm (cone_add (rank_pos _ _) (rank_pos _ _)),hr]
    norm_num [x,y,map_add,rank_time]
  have ho : ∀ s, ¬ model.frame.Leaf s (x+y) := by
    intro s hl
    have ht : trace (x+y) = ‖x+y‖ := model.frame.leaf_trace hl
    rw [hn] at ht
    norm_num [x,y,map_add,rank_trace] at ht
  refine ⟨x,y,rank_pos _ _,rank_pos _ _,hn,?_⟩
  rw [special x hx,special y hy,ordinary _ ho,hn]
  norm_num [x,y,rank_size]

end ConeStability.FiveRays.Bloch

namespace ConeStability.FiveRays.Bloch

/- The unperturbed symmetric weights also have an exact algebraic
   realization. The rational certificate above avoids radicals. -/
def epsilon : ℝ := 1/1000
def root : ℝ := Real.sqrt (1+epsilon^4) - epsilon^2

theorem root_identity : root^2 + 2*epsilon^2*root = 1 := by
  unfold root
  have hs := Real.sq_sqrt (show 0 ≤ 1 + epsilon^4 by norm_num [epsilon])
  linarith only [hs]

theorem root_bounds : 1 - 2*epsilon^2 < root ∧ root < 1 := by
  have h := root_identity
  have hp : 1 ≤ Real.sqrt (1+epsilon^4) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num [epsilon])]
    norm_num [epsilon]
  have hl : 1 - 2*epsilon^2 < root := by
    unfold root
    have he : 0 < epsilon^2 := by norm_num [epsilon]
    linarith
  have hr : 0 < root := lt_trans (by norm_num [epsilon]) hl
  have he : 0 < epsilon^2 * root := mul_pos (by norm_num [epsilon]) hr
  exact ⟨hl,by nlinarith⟩

theorem edge_heights :
    root + epsilon^2*root/(1+root) < 1 ∧ 1 < root + 4*epsilon^2*root/(1+root) := by
  have hr : 0 < root := lt_trans (by norm_num [epsilon]) root_bounds.1
  have hd : 0 < 1 + root := by linarith
  have hp : 0 < epsilon^2 * root := mul_pos (by norm_num [epsilon]) hr
  constructor
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ hd]
    linarith only [root_identity,hp]
  · rw [← sub_lt_iff_lt_add',lt_div_iff₀ hd]
    linarith only [root_identity,hp]

theorem radical_balance :
    ((1 + root)/2) • (rank (2/5) 0 + rank (-2/5) 0) =
    (2*root/3) • rank (2/5*epsilon) (2/5) +
    (root/3) • rank (-4/5*epsilon) (2/5) + rank 0 (-2/5*root) := by
  apply ext <;>
    simp only [map_add,map_smul,smul_eq_mul,rank_first,rank_u,rank_v,rank_trace] <;>
    linarith only [root_identity]

end ConeStability.FiveRays.Bloch

namespace ConeStability.FiveRays.Bloch

/-- The five columns have a one-dimensional space of relations, and
    no proper subset supports a nonzero relation. -/
theorem radical_rigidity (a b c d e : ℝ)
    (h : a • rank (2/5) 0 + b • rank (-2/5) 0 =
      c • rank (2/5*epsilon) (2/5) + d • rank (-4/5*epsilon) (2/5) +
      e • rank 0 (-2/5*root)) :
    a = (1+root)/2*e ∧ b = (1+root)/2*e ∧ c = 2*root/3*e ∧ d = root/3*e := by
  have hp := congrArg first h
  have hu := congrArg u h
  have hv := congrArg v h
  have ht := congrArg trace h
  simp only [map_add,map_smul,smul_eq_mul,rank_first,rank_u,rank_v,rank_trace] at hp hu hv ht
  have hc : c = 2*d := by
    apply mul_left_cancel₀ (show epsilon^2 ≠ 0 by norm_num [epsilon])
    linarith only [ht,hp,congrArg (fun t : ℝ => epsilon^2*t) hv,
      congrArg (fun t : ℝ => t*e) root_identity]
  have ha : a = b := by rw [hc] at hu; linarith only [hu]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hc,hp,hv]

theorem radical_separation (a b c d e : ℝ)
    (h : a • rank (2/5) 0 + b • rank (-2/5) 0 =
      c • rank (2/5*epsilon) (2/5) + d • rank (-4/5*epsilon) (2/5) +
      e • rank 0 (-2/5*root))
    (hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := radical_rigidity a b c d e h
  have hr : 0 < root := lt_trans (by norm_num [epsilon]) root_bounds.1
  have hp : (1+root)/2 ≠ 0 := by linarith
  have hq : 2*root/3 ≠ 0 := by linarith
  have hs : root/3 ≠ 0 := by linarith
  rw [ha,hb,hc,hd] at hz ⊢
  have he : e = 0 := by simpa [hp,hq,hs] using hz
  simp [he]

end ConeStability.FiveRays.Bloch
