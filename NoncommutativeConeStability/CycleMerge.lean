import NoncommutativeConeStability.CycleTrees

noncomputable section
namespace ConeStability.Diagonal.Cycle
open Finset

variable {n : ℕ} {F : Vec n → ℝ} {δ : ℝ}

theorem coord (x : Vec n) (i : Fin n) : x i ≤ ‖x‖ :=
  (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ i)

theorem peak {m : ℕ} [NeZero m] (x : Vec m) (hx : 0 ≤ x) :
    ∃ i, x i = ‖x‖ := by
  obtain ⟨i,_,h⟩ := univ.exists_max_image x univ_nonempty
  refine ⟨i,le_antisymm (coord x i) ((pi_norm_le_iff_of_nonneg (hx i)).mpr ?_)⟩
  intro j
  rw [Real.norm_eq_abs,abs_of_nonneg (hx j)]
  exact h j (mem_univ j)

private def carry (a c u w : Vec n) : Vec n :=
  fun i => max 0 (max (c i-w i) (u i-a i))

private theorem carryEq (a b c u v w : ℝ) (e : a+b+c = u+v+w) :
    a + max 0 (max (c-w) (u-a)) = u + max 0 (max (a-u) (v-b)) := by
  simp only [add_max,add_zero,add_sub_cancel]
  have h : a+(c-w) = u+(v-b) := by linarith
  rw [h, max_comm _ u, max_left_comm]

private theorem step (hd : 0 ≤ δ) (df : Defect F δ)
    {a b c u v w : Vec n} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (eq : a+b+c = u+v+w) {r : ℝ}
    (p : ‖a‖ ≤ r) (q : ‖u‖ ≤ r) (h : ∀ i, a i + c i - w i ≤ r) :
    |F a + F (carry a c u w) - F u - F (carry b a v u)| ≤ 2*δ*r := by
  have e : a + carry a c u w = u + carry b a v u := by
    funext i
    exact carryEq _ _ _ _ _ _ (congrFun eq i)
  have hn : ‖a + carry a c u w‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans p)).mpr
    intro i
    have nh : 0 ≤ a i := ha i
    change ‖a i + max 0 (max (c i-w i) (u i-a i))‖ ≤ r
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg nh (le_max_left _ _)),add_max,add_max]
    exact max_le (by simpa using (coord a i).trans p)
      (max_le (by linarith only [h i]) (by linarith only [coord u i,q]))
  have f := df _ _ ha (show 0 ≤ carry a c u w from fun _ => le_max_left _ _)
  have g := df _ _ hu (show 0 ≤ carry b a v u from fun _ => le_max_left _ _)
  rw [← e] at g
  rw [abs_le] at f g ⊢
  constructor <;> linarith only [f,g,mul_le_mul_of_nonneg_left hn hd]

theorem merge (hd : 0 ≤ δ) (df : Defect F δ)
    {a b c u v w : Vec n} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (eq : a+b+c = u+v+w)
    {r t z : ℝ}
    (ar : ‖a‖ ≤ r) (ur : ‖u‖ ≤ r) (hr : ∀ i, a i+c i-w i ≤ r)
    (bt : ‖b‖ ≤ t) (vt : ‖v‖ ≤ t) (ht : ∀ i, b i+a i-u i ≤ t)
    (cz : ‖c‖ ≤ z) (wz : ‖w‖ ≤ z) (hz : ∀ i, c i+b i-v i ≤ z) :
    |F a+F b+F c-(F u+F v+F w)| ≤ 2*δ*(r+t+z) := by
  have e : b+c+a = v+w+u := by rw [add_comm _ a,← add_assoc,eq,add_assoc,add_comm u]
  have f : c+a+b = w+u+v := by rw [add_assoc,add_comm c,eq,add_assoc w,add_comm w]
  have l := step hd df ha hu eq ar ur hr
  have m := step hd df hb hv e bt vt ht
  have k := step hd df hc hw f cz wz hz
  rw [abs_le] at l m k ⊢
  constructor <;> linarith only [l,m,k]

end ConeStability.Diagonal.Cycle
