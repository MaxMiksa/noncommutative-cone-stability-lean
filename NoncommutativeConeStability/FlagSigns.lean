import NoncommutativeConeStability.FlagTests

noncomputable section
namespace ConeStability.Flag
open Wedge Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {m r : ℕ}

def flip (a s : Signs m) : Signs m := fun i => Bool.xor (a i) (s i)

theorem twice (a s : Signs m) : flip a (flip a s) = s := by
  funext i
  simp only [flip]
  cases a i <;> cases s i <;> rfl

theorem flip_sg (a s : Signs m) (i : Fin m) :
    sg (flip a s) i = sg a i * sg s i := by
  unfold sg flip
  cases a i <;> cases s i <;> norm_num

def phase (a : Signs m) (S : Index m) := ∏ i ∈ S, sg a i

theorem phase_sq (a : Signs m) (S : Index m) : phase a S * phase a S = 1 := by
  simp [phase,← prod_mul_distrib]

theorem entry (a s : Signs m) (S T : Slice m r) :
    proj r (flip a s) S T * phase a T.val = phase a S.val * proj r s S T := by
  rw [proj_apply,proj_apply,kernel_entry,kernel_entry]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : (create i * (create j)ᴴ) S.val T.val = 0
  · simp [e]
  obtain ⟨hi,hj,h⟩ := hop_support e
  have t : phase a T.val = sg a j * phase a (S.val.erase i) := by
    rw [← h,phase,prod_insert hj]; rfl
  have u : phase a S.val = sg a i * phase a (S.val.erase i) :=
    (mul_prod_erase _ (sg a) hi).symm
  rw [flip_sg,flip_sg,t,u]
  linear_combination ((m:ℂ)⁻¹ * sg a i * sg s i * sg s j *
    (create i * (create j)ᴴ) S.val T.val * phase a (S.val.erase i)) * sg_sq a j

def twist (a : Signs m) (x : Slice m r → ℂ) := fun S => phase a S.val * x S

theorem twist_twice (a : Signs m) (x : Slice m r → ℂ) : twist a (twist a x) = x := by
  funext S
  simp [twist,← mul_assoc,phase_sq]

theorem twist_ne (a : Signs m) {x : Slice m r → ℂ} (hx : x ≠ 0) : twist a x ≠ 0 := by
  intro e
  apply hx
  rw [← twist_twice a x,e]
  ext
  simp [twist]

theorem intertwine (a s : Signs m) (x : Slice m r → ℂ) :
    proj r (flip a s) *ᵥ twist a x = twist a (proj r s *ᵥ x) := by
  funext S
  simp only [twist,mulVec,dotProduct,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_assoc,entry,mul_assoc]

theorem invariant (a : Signs m) (x y : Slice m r → ℂ) :
    star (twist a x) ⬝ᵥ twist a y = star x ⬝ᵥ y := by
  refine sum_congr rfl fun i _ => ?_
  have h : star (phase a i.val) = phase a i.val := by simp [phase,star_prod]
  simp only [Pi.star_apply,twist,StarMul.star_mul,h]
  rw [mul_assoc,← mul_assoc (phase a i.val),phase_sq,one_mul]

theorem lengthEq (x : Slice m r → ℂ) :
    ‖(EuclideanSpace.equiv (Slice m r) ℂ).symm x‖^2 = (star x ⬝ᵥ x).re := by
  let u := (EuclideanSpace.equiv (Slice m r) ℂ).symm x
  rw [dotProduct_comm]
  change ‖u‖^2 = (inner u u : ℂ).re
  rw [inner_self_eq_norm_sq_to_K]
  change ‖u‖^2 = ((‖u‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem evalFlip (a s : Signs m) (x : Slice m r → ℂ) :
    evalAt (twist a x) (proj r (flip a s)) = evalAt x (proj r s) := by
  simp only [evalAt,LinearMap.coe_mk,AddHom.coe_mk,intertwine,lengthEq,invariant]

theorem floorsFlip (a s : Signs m) (j : ℕ) :
    floors (proj r) (1-proj r s) j ⊆ floors (proj r) (1-proj r (flip a s)) j := by
  classical
  rintro t ⟨S,⟨L,hl,rfl⟩,h⟩
  refine ⟨_,⟨L.image (flip a),card_image_le.trans hl,rfl⟩,?_⟩
  intro w hw
  let v : Probe (Slice m r) := ⟨twist a w.val,twist_ne a w.property⟩
  have hv : v ∈ joint (proj r) L := by
    intro i hi
    have y := hw (flip a i) (mem_image_of_mem _ hi)
    have z := intertwine a (flip a i) w.val
    rw [twice,y] at z
    exact z
  have e := h v hv
  rw [map_sub,evalFix v.property (one_mulVec _)] at e
  rw [map_sub,evalFix w.property (one_mulVec _)]
  have u := evalFlip a (flip a s) w.val
  rw [twice] at u
  rwa [← u]

theorem symmetry [Nonempty (Slice m r)] (f : Flat (@proj m r) ((r:ℝ)/m) r)
    (s t : Signs m) (j : ℕ) :
    (tests f).stat (1-proj r s) j = (tests f).stat (1-proj r t) j := by
  have sub (i k : Signs m) : floors (proj r) (1-proj r i) j ⊆ floors (proj r) (1-proj r k) j := by
    have e : flip (flip k i) i = k := by
      funext u
      simp only [flip]
      cases k u <;> cases i u <;> rfl
    simpa only [e] using floorsFlip (r := r) (flip k i) i j
  exact congrArg sSup (Set.Subset.antisymm (sub s t) (sub t s))

end ConeStability.Flag
