import NoncommutativeConeStability.CycleFourTrees

noncomputable section
namespace ConeStability.Diagonal.Cycle

structure Near (a d u v w : V) : Prop where
  left : 0 ≤ a
  right : 0 ≤ d
  first : 0 ≤ u
  second : 0 ≤ v
  third : 0 ≤ w
  balance : a+d = u+v+w
  order : ‖a‖ ≤ ‖d‖
  rows : ‖a‖+‖d‖ ≤ 3
  one : ‖u‖ ≤ 1
  two : ‖v‖ ≤ 1
  three : ‖w‖ ≤ 1
  high : 2.988 < ‖a+d‖

variable {F : V → ℝ} {δ : ℝ} {a d u v w : V}

def LocalBound :=
  ∀ (F : V → ℝ) (δ : ℝ), 0 ≤ δ → LinearRays F → Defect F δ →
    ∀ a d u v w, Near a d u v w → |F a+F d-(F u+F v+F w)| ≤ δ*7.973

theorem Near.top (h : Near a d u v w) :
    ∃ i, ‖a‖-0.012 < a i ∧ ‖d‖-0.012 < d i ∧
      0.988 < u i ∧ 0.988 < v i ∧ 0.988 < w i := by
  obtain ⟨i,e⟩ := peak (a+d) (add_nonneg h.left h.right)
  have s : a i + d i = u i + v i + w i := congrFun h.balance i
  change a i + d i = _ at e
  refine ⟨i,?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [e,s,h.high,h.rows,coord a i,coord d i,
    (coord u i).trans h.one,(coord v i).trans h.two,(coord w i).trans h.three]

private theorem normalize (localBound : LocalBound) (hd : 0 ≤ δ)
    (hom : LinearRays F) (df : Defect F δ)
    (ha : 0 ≤ a) (hd' : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (eq : a+d = u+v+w) (ord : ‖a‖ ≤ ‖d‖)
    (M : ℝ) (pos : 0 < M) (r : ‖a‖+‖d‖ ≤ 3*M)
    (p : ‖u‖ ≤ M) (q : ‖v‖ ≤ M) (t : ‖w‖ ≤ M) (s : 2.988*M < ‖a+d‖) :
    |F a+F d-(F u+F v+F w)| ≤ δ*7.973*M := by
  let c := M⁻¹
  have cp : 0 < c := inv_pos.mpr pos
  have ce : c*M = 1 := inv_mul_cancel₀ pos.ne'
  have nn (x : V) (hx : 0 ≤ x) : 0 ≤ c • x := fun i => mul_nonneg cp.le (hx i)
  have hn (x : V) : ‖c • x‖ = c * ‖x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp]
  have e : Near (c • a) (c • d) (c • u) (c • v) (c • w) := by
    refine ⟨nn _ ha,nn _ hd',nn _ hu,nn _ hv,nn _ hw,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [← smul_add,eq,smul_add,smul_add]
    · rw [hn,hn]; exact mul_le_mul_of_nonneg_left ord cp.le
    · rw [hn,hn]; linarith only [ce,mul_le_mul_of_nonneg_left r cp.le]
    · rw [hn]; linarith only [ce,mul_le_mul_of_nonneg_left p cp.le]
    · rw [hn]; linarith only [ce,mul_le_mul_of_nonneg_left q cp.le]
    · rw [hn]; linarith only [ce,mul_le_mul_of_nonneg_left t cp.le]
    · rw [← smul_add,hn]; linarith only [ce,mul_lt_mul_of_pos_left s cp]
  have b := localBound F δ hd hom df _ _ _ _ _ e
  rw [hom _ _ cp.le ha,hom _ _ cp.le hd',hom _ _ cp.le hu,hom _ _ cp.le hv,
    hom _ _ cp.le hw,← mul_add,← mul_add c (F u),← mul_add c (F u+F v),
    ← mul_sub,abs_mul,abs_of_pos cp] at b
  apply le_of_mul_le_mul_left _ cp
  rw [← mul_assoc c, mul_right_comm c,ce,one_mul]
  exact b

theorem ofLocal (localBound : LocalBound) :
    ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) (7997/6000) := by
  apply ofTwoThree (by norm_num)
  intro F δ hd hom df a d u v w ha hd' hu hv hw eq ord
  let T := ‖a‖+‖d‖+(‖u‖+‖v‖+‖w‖)
  let M := 1003/6000*T
  have row := norm_add_le a d
  have col : ‖a+d‖ ≤ ‖u‖+‖v‖+‖w‖ := by
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have cut (b c : ℝ) (h : |F a+F d-(F u+F v+F w)| ≤ δ*(2*‖a+d‖+b+c))
      (bad : ¬ |F a+F d-(F u+F v+F w)| ≤ 7997/6000*δ*T) :
      7997/6000*T < 2*‖a+d‖+b+c := by
    apply lt_of_not_ge
    intro e
    apply bad
    exact h.trans ((mul_le_mul_of_nonneg_left e hd).trans_eq (by ring))
  change _ ≤ 7997/6000*δ*T
  apply Classical.byContradiction
  intro bad
  have l := treePair hd df ha hd' hv hw hu (by rw [eq,add_assoc,add_comm u])
  have k := treePair hd df ha hd' hu hw hv (eq.trans (add_right_comm _ _ _))
  rw [add_comm (F v+F w),← add_assoc (F u)] at l
  rw [add_right_comm (F u)] at k
  have x := cut _ _ l bad
  have y := cut _ _ k bad
  have z := cut _ _ (treePair hd df ha hd' hu hv hw eq) bad
  have pos : 0 < M := by
    dsimp [M,T] at x y z ⊢
    linarith only [x,y,z,row,col,norm_nonneg (a+d)]
  apply bad
  refine (normalize localBound hd hom df ha hd' hu hv hw eq ord M pos ?_ ?_ ?_ ?_ ?_).trans ?_
  all_goals try
    dsimp [M,T] at x y z ⊢
    linarith only [x,y,z,row,col,norm_nonneg (a+d)]
  have ht : 0 ≤ T := by unfold T; positivity
  calc
    _ = (7.973 * (1003/6000)) * (δ*T) := by unfold M; ring
    _ ≤ (7997/6000) * (δ*T) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hd ht)
    _ = _ := by ring

end ConeStability.Diagonal.Cycle
