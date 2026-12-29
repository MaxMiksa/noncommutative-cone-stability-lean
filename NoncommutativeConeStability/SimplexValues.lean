import NoncommutativeConeStability.SimplexClip
import NoncommutativeConeStability.SimplexGeometry

noncomputable section
namespace ConeStability.SimplexFamily
open SimplexClifford
variable (D : Scheme)
def base (i : Bool) (x : X D) :=
  project (fun j => T D i j x) (fun j => T D (!i) j x) (size x)

variable {i : Bool} {x y : X D}

theorem sum_pos (hx : pos x) (hy : pos y) : pos (x+y) :=
  (norm_add_le x.2 y.2).trans (add_le_add hx hy)

theorem base_flip (hx : pos x) (i : Bool) : -base D i x = base D (!i) x := by
  unfold base
  rw [Bool.not_not]
  exact project_neg (T_pair D hx i)

theorem base_upper (i : Bool) (j : Vertex D.toParameters) (x : X D) : base D i x ≤ T D i j x :=
  project_le (fun k => T D i k x) (fun k => T D (!i) k x) (size x) j

theorem base_lower (hx : pos x) (i : Bool) (j : Vertex D.toParameters) :
    T D i j x - size x ≤ base D i x ∨ ∃ k, base D i x = T D i k x :=
  project_lower (t := fun k => T D i k x) (u := fun k => T D (!i) k x)
    (fun a b => (T_pair D hx i a b).2) j

theorem base_bound (hx : pos x) (i : Bool) : base D i x ≤ 0.208*‖x.2‖ := by
  have h : base D i x ≤ (f D)*‖x.2‖ :=
    project_bound (t := fun j => T D i j x) (u := fun j => T D (!i) j x)
      (mul_nonneg (f_range D).1 (norm_nonneg _)) (fun j => (T_range D hx i j).2)
      (fun j => (T_range D hx (!i) j).1)
  exact h.trans (mul_le_mul_of_nonneg_right (f_range D).2.le (norm_nonneg _))

theorem base_nonpos (ht : ∀ j, T D i j x ≤ size x) (hu : ∀ j, 0 ≤ T D (!i) j x) :
    base D i x ≤ 0 :=
  project_bound (t := fun j => T D i j x) (u := fun j => T D (!i) j x)
    (le_refl 0) (fun j => by simpa only [add_zero] using ht j)
    (fun j => by simpa only [neg_zero] using hu j)

theorem base_scale {a : ℝ} (ha : 0 ≤ a) (i : Bool) (x : X D) :
    base D i (a • x) = a*base D i x := by
  simp only [base,(T_scale D),size_scale D ha]
  exact project_scale ha (fun j => T D i j x) (fun j => T D (!i) j x) (size x)

theorem size_nonneg_of_pos (hx : pos x) : 0 ≤ size x :=
  div_nonneg (add_nonneg (pos_time D hx) (norm_nonneg _)) (by norm_num)

theorem edge_budget (hx : pos x) (h : D.n*x.1 ≤ size x) :
    0 ≤ (c D)*x.1 - size x ∧ (c D)*x.1 - size x ≤ (r D)*x.1 := by
  have ht := pos_time D hx
  constructor
  · linarith only [size_le D hx,mul_le_mul_of_nonneg_right (show 1 ≤ (c D) by
      linarith only [(c_range D)]) ht]
  · linarith only [h,mul_le_mul_of_nonneg_right (show c D-D.n ≤ r D from D.edge_cost.le) ht]
end ConeStability.SimplexFamily
namespace ConeStability.SimplexFamily
open SimplexClifford
variable (D : Scheme)
open Classical

def faceValue (i : Bool) (x : X D) :=
  if Tip D i x then (c D)*x.1 else (c D)*x.1-size x

/-- The two orientations give opposite values on the cone. -/
def F (i : Bool) (x : X D) :=
  if Face D i x then faceValue D i x else
  if Face D (!i) x then -faceValue D (!i) x else base D i x

variable {i : Bool} {x : X D} {a : ℝ}

theorem generic (h : ¬Face D i x) (k : ¬Face D (!i) x) : F D i x = base D i x := by
  rw [F,if_neg h,if_neg k]

theorem edgeValue (h : Face D i x) (k : ¬Tip D i x) : F D i x = (c D)*x.1-size x := by
  rw [F,if_pos h,faceValue,if_neg k]

theorem face_time (h : Face D i x) : 0 < x.1 := by
  obtain ⟨j,k,_,b,d,_,_,hp,rfl⟩ := h
  simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,ray,mul_one] using hp

private theorem scale_tip (ha : 0 < a) (h : Tip D i x) : Tip D i (a • x) := by
  obtain ⟨j,hx,e⟩ := h
  refine ⟨j,mul_pos ha hx,?_⟩
  change a • x = (a*x.1) • ray D i j
  rw [mul_smul,← e]

private theorem scale_face (ha : 0 < a) (h : Face D i x) : Face D i (a • x) := by
  obtain ⟨j,k,hjk,b,d,hb,hd,hp,rfl⟩ := h
  refine ⟨j,k,hjk,a*b,a*d,mul_nonneg ha.le hb,mul_nonneg ha.le hd,?_,?_⟩
  · rw [← mul_add]
    exact mul_pos ha hp
  · rw [smul_add,mul_smul,mul_smul]

theorem F_zero (i : Bool) : F D i 0 = 0 := by
  have hn (b) : ¬Face D b 0 := fun g => (lt_irrefl (0:ℝ)) (face_time D g)
  rw [generic D (hn i) (hn (!i))]
  simpa only [zero_smul,zero_mul] using base_scale D (le_refl (0:ℝ)) i (0 : X D)

theorem homogeneous (i : Bool) (ha : 0 ≤ a) (x : X D) : F D i (a • x) = a*F D i x := by
  rcases ha.eq_or_lt with e|hp
  · subst a
    rw [zero_smul,(F_zero D),zero_mul]
  have hf (b) : Face D b (a • x) ↔ Face D b x :=
    ⟨fun g => by simpa only [inv_smul_smul₀ hp.ne'] using scale_face D (inv_pos.mpr hp) g,
      scale_face D hp⟩
  have ht (b) : Tip D b (a • x) ↔ Tip D b x :=
    ⟨fun g => by simpa only [inv_smul_smul₀ hp.ne'] using scale_tip D (inv_pos.mpr hp) g,
      scale_tip D hp⟩
  have hv (b) : faceValue D b (a • x) = a*faceValue D b x := by
    simp only [faceValue,ht,Prod.smul_fst,smul_eq_mul,size_scale D ha]
    split <;> ring
  simp only [F,hf,hv,base_scale D ha,mul_ite,mul_neg]
end ConeStability.SimplexFamily
namespace ConeStability.SimplexFamily
open SimplexClifford
variable (D : Scheme)
variable {i : Bool} {x y : X D}

theorem swap (i : Bool) (hx : pos x) : F D (!i) x = -F D i x := by
  unfold F
  rw [Bool.not_not]
  by_cases h : Face D i x
  · rw [if_neg (face_disjoint D h),if_pos h,if_pos h]
  rw [if_neg h,if_neg h]
  split
  · simp
  · exact (base_flip D hx i).symm

theorem tipValue (h : Tip D i x) : F D i x = (c D)*x.1 := by
  rw [F,if_pos (tip_face D h),faceValue,if_pos h]

theorem rayValue (i : Bool) (j : Vertex D.toParameters) : F D i (ray D i j) = (c D) := by
  have ht : Tip D i (ray D i j) := ⟨j,zero_lt_one,by change _ = (1:ℝ) • _; rw [one_smul]⟩
  rw [tipValue D ht]
  exact mul_one _

theorem otherRayValue (i : Bool) (j : Vertex D.toParameters) : F D i (ray D (!i) j) = -(c D) := by
  have h := swap D i (ray_pos D (!i) j)
  rw [(rayValue D)] at h
  linarith only [h]

theorem face_nonneg (hx : pos x) (h : Face D i x) : 0 ≤ F D i x := by
  by_cases t : Tip D i x
  · rw [tipValue D t]
    exact mul_nonneg (by linarith only [(c_range D)]) (pos_time D hx)
  rw [edgeValue D h t]
  exact (edge_budget D hx (face_size D h)).1

theorem ordinary (hx : pos x) (ht : ¬Tip D i x) : F D i x ≤ (r D)*x.1 := by
  by_cases h : Face D i x
  · rw [edgeValue D h ht]
    exact (edge_budget D hx (face_size D h)).2
  by_cases k : Face D (!i) x
  · have hn := face_nonneg D hx k
    rw [swap D i hx] at hn
    linarith only [hn,mul_nonneg (show 0 ≤ r D by linarith [r_range D]) (pos_time D hx)]
  rw [generic D h k]
  linarith only [base_bound D hx i,show ‖x.2‖ ≤ x.1 from hx,pos_time D hx,
    mul_le_mul_of_nonneg_right (r_range D).1.le (pos_time D hx)]

/-- A single family of upper barriers covers both signs away from the chosen tips. -/
theorem barrier (hx : pos x) (ht : ¬Tip D i x) (j : Vertex D.toParameters) : F D i x ≤ T D i j x := by
  by_cases h : Face D i x
  · linarith only [ordinary D hx ht,(face_T D h j).1,pos_time D hx]
  by_cases k : Face D (!i) x
  · have hn := face_nonneg D hx k
    have hc := face_cross D k j
    rw [Bool.not_not] at hc
    rw [swap D i hx] at hn
    linarith only [hn,hc]
  rw [generic D h k]
  exact base_upper D i j x

theorem tip_support (h : Tip D i x) :
    ∃ j, F D i x = T D i j x ∧ ∀ k, F D i x ≤ L D i j x + T D i k x ∨ j = k := by
  rw [tipValue D h]
  obtain ⟨j,hp,e⟩ := h
  refine ⟨j,?_,?_⟩
  · calc
      (c D)*x.1 = T D i j (x.1 • ray D i j) := by rw [(T_scale D),(T_ray D),mul_comm]
      _ = T D i j x := congrArg (T D i j) e.symm
  intro k
  by_cases ne : j = k
  · exact .inr ne
  left
  calc
    (c D)*x.1 ≤ L D i j (x.1 • ray D i j) + T D i k (x.1 • ray D i j) := by
      rw [(L_scale D),(T_scale D),← mul_add,mul_comm (c D)]
      exact mul_le_mul_of_nonneg_left (LT_ray D i ne) hp.le
    _ = L D i j x + T D i k x := congrArg (fun z => L D i j z + T D i k z) e.symm

/-- At a clipping conflict the unused support controls the second summand
directly; only the tip needs the auxiliary functional. -/
theorem clipped_sum (hx : pos x) (hy : pos y) (h : Tip D i x) (k : ¬Tip D i y) :
    F D i x + F D i y ≤ size (x+y) + base D i (x+y) := by
  obtain ⟨j,hj,g⟩ := tip_support D h
  have hw := sum_pos D hx hy
  have u : F D i x + F D i y ≤ T D i j (x+y) := by
    rw [(T_add D),hj]
    exact add_le_add le_rfl (barrier D hy k j)
  rcases base_lower D hw i j with v|⟨r,hr⟩
  · linarith only [u,v]
  rw [hr]
  rcases g r with w|rfl
  · have b := (L_bounds D hw i j).2
    rw [(L_add D)] at b
    rw [(T_add D)]
    linarith only [w,b,(L_bounds D hy i j).1,barrier D hy k r]
  · linarith only [u,size_nonneg_of_pos D hw]
end ConeStability.SimplexFamily
