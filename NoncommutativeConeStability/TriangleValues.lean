import NoncommutativeConeStability.TriangleBase
import NoncommutativeConeStability.SpinFaces

noncomputable section
namespace ConeStability.Spin
open Classical

def faceValue (i : Bool) (x : X) :=
  if Tip i x then c*x.1 else c*x.1-size x

/-- The two orientations give opposite values on the cone. -/
def F (i : Bool) (x : X) :=
  if Face i x then faceValue i x else
  if Face (!i) x then -faceValue (!i) x else base i x

variable {i : Bool} {x : X} {a : ℝ}

theorem generic (h : ¬Face i x) (k : ¬Face (!i) x) : F i x = base i x := by
  rw [F,if_neg h,if_neg k]

theorem edgeValue (h : Face i x) (k : ¬Tip i x) : F i x = c*x.1-size x := by
  rw [F,if_pos h,faceValue,if_neg k]

theorem face_time (h : Face i x) : 0 < x.1 := by
  obtain ⟨j,k,_,b,d,_,_,hp,rfl⟩ := h
  simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,ray,mul_one] using hp

private theorem scale_tip (ha : 0 < a) (h : Tip i x) : Tip i (a • x) := by
  obtain ⟨j,hx,e⟩ := h
  refine ⟨j,mul_pos ha hx,?_⟩
  change a • x = (a*x.1) • ray i j
  rw [mul_smul,← e]

private theorem scale_face (ha : 0 < a) (h : Face i x) : Face i (a • x) := by
  obtain ⟨j,k,hjk,b,d,hb,hd,hp,rfl⟩ := h
  refine ⟨j,k,hjk,a*b,a*d,mul_nonneg ha.le hb,mul_nonneg ha.le hd,?_,?_⟩
  · rw [← mul_add]
    exact mul_pos ha hp
  · rw [smul_add,mul_smul,mul_smul]

theorem F_zero (i : Bool) : F i 0 = 0 := by
  have hn (b) : ¬Face b 0 := fun g => (lt_irrefl (0:ℝ)) (face_time g)
  rw [generic (hn i) (hn (!i))]
  simpa only [zero_smul,zero_mul] using base_scale (le_refl (0:ℝ)) i (0 : X)

theorem homogeneous (i : Bool) (ha : 0 ≤ a) (x : X) : F i (a • x) = a*F i x := by
  rcases ha.eq_or_lt with e|hp
  · subst a
    rw [zero_smul,F_zero,zero_mul]
  have hf (b) : Face b (a • x) ↔ Face b x :=
    ⟨fun g => by simpa only [inv_smul_smul₀ hp.ne'] using scale_face (inv_pos.mpr hp) g,
      scale_face hp⟩
  have ht (b) : Tip b (a • x) ↔ Tip b x :=
    ⟨fun g => by simpa only [inv_smul_smul₀ hp.ne'] using scale_tip (inv_pos.mpr hp) g,
      scale_tip hp⟩
  have hv (b) : faceValue b (a • x) = a*faceValue b x := by
    simp only [faceValue,ht,Prod.smul_fst,smul_eq_mul,size_scale ha]
    split <;> ring
  simp only [F,hf,hv,base_scale ha,mul_ite,mul_neg]

end ConeStability.Spin
