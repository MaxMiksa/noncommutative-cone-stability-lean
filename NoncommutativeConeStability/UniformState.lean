import NoncommutativeConeStability.Vertex
import NoncommutativeConeStability.Budgets

noncomputable section
open Finset Filter Topology
namespace ConeStability.Dyadic
open Effects Improved Expanders

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P D : Y → Prop} {e : Y} {R ε : ℝ} {j : ℕ}

theorem rootOfFan (a : ConeData P D) (o : OrderUnit P e) (hr : 1 ≤ R)
    {x : Y} {A : (Y → ℝ) → ℝ} (fan : Fan (j+2) R x A) (hx : ‖x‖ ≤ 1)
    {t : ℝ} (ht : |t| = 1) :
    Root D (j+1) (shifted e R (t • x))
      (fun f => A (fun z => f (pairedPort e R ((2^(j+1))*t) z)) / (2^(j+1))) := by
  refine ⟨shift_effect a o hr (by rw [norm_smul,Real.norm_eq_abs,ht,one_mul]; exact hx),?_⟩
  cases fan with
  | @join k B x y A B' l r =>
    have h : |t| * (R/2) ≤ R/2 := by rw [ht,one_mul]
    refine ⟨_,_,_,_,port_tree a o hr l t h,port_tree a o hr r t h,?_,?_⟩
    · unfold pairedPort shifted
      rw [← smul_add,add_add_add_comm,← add_smul,add_halves,smul_add t]
    intro f
    simp only [add_div]

/-- Use the same fan twice. Reversing every load exchanges the two leaf tests. -/
theorem bothRoots (a : ConeData P D) (o : OrderUnit P e) (hr : 1 ≤ R)
    {I : Type} [Fintype I] (x : I → Y) (hx : ∀ i, ‖x i‖ ≤ 1)
    (A : I → (Y → ℝ) → ℝ) (fan : ∀ i, Fan (j+2) R (x i) (A i))
    (cancel : ∀ f : Y → ℝ, (∀ z, f (-z) = -f z) → ∑ i, A i f = 0) :
    ∃ L U : I → (Y → ℝ) → ℝ,
      (∀ i, Root D (j+1) (shifted e R (x i)) (L i)) ∧
      (∀ i, Root D (j+1) (shifted e R (-x i)) (U i)) ∧
      ∀ f, ∑ i, L i f = ∑ i, U i f := by
  let L := fun i (f : Y → ℝ) => A i (fun z => f (pairedPort e R (2^(j+1)) z)) / (2^(j+1))
  let U := fun i (f : Y → ℝ) => A i (fun z => f (pairedPort e R (-(2^(j+1))) z)) / (2^(j+1))
  refine ⟨L,U,fun i => ?_,fun i => ?_,fun f => ?_⟩
  · simpa [L] using rootOfFan a o hr (fan i) (hx i) (show |(1:ℝ)|=1 by norm_num)
  · simpa [U] using rootOfFan a o hr (fan i) (hx i) (show |(-1:ℝ)|=1 by norm_num)
  let p := fun z => f (pairedPort e R (2^(j+1)) z)
  let n := fun z => f (pairedPort e R (-(2^(j+1))) z)
  have odd (z : Y) : p (-z) - n (-z) = -(p z - n z) := by
    simp [p,n,pairedPort,neg_smul,smul_neg]
  have eq := cancel (fun z => p z - n z) odd
  simp only [fun i => fan_sub (fan i) p n,sum_sub_distrib,sub_eq_zero] at eq
  change ∑ i, A i p / (2^(j+1)) = ∑ i, A i n / (2^(j+1))
  rw [← sum_div,← sum_div,eq]

variable {w : Y → ℝ} {I : Type} [Fintype I]

theorem localPair (a : ConeData P D) (o : OrderUnit P e) (h : Input D e w ε)
    (hr : 1 ≤ R) {M x : Y} (hM : D M) (hx : D x)
    {L U : (Y → ℝ) → ℝ} (l : Root D (j+1) (shifted e R (x-M)) L)
    (r : Root D (j+1) (shifted e R (M-x)) U) :
    w x ≤ ‖M‖ + ((4*j+13/2)*(R+1)+3)*ε + (R+1)/2*(L (retained w) - U (retained w)) := by
  have p := root a h.defect l
  have n := root a h.defect r

  have k := sub_le_sub (abs_le.mp p).2 (abs_le.mp n).1
  linarith [vertex a o h hr hM hx,
    mul_le_mul_of_nonneg_left k (show 0 ≤ R+1 by linarith)]

theorem sumPair (a : ConeData P D) (o : OrderUnit P e) (h : Input D e w ε)
    (hr : 1 ≤ R) (x : I → Y) (hx : ∀ i, D (x i))
    {M : Y} (hM : D M) (hm : (Fintype.card I : ℝ) • M = ∑ i, x i)
    (L U : I → (Y → ℝ) → ℝ)
    (l : ∀ i, Root D (j+1) (shifted e R (x i - M)) (L i))
    (r : ∀ i, Root D (j+1) (shifted e R (-(x i - M))) (U i))
    (cancel : ∀ f, ∑ i, L i f = ∑ i, U i f) :
    ∑ i, w (x i) ≤ ‖∑ i, x i‖ + (Fintype.card I : ℝ)*(((4*j+13/2)*(R+1)+3)*ε) := by
  have p (i : I) := localPair a o h hr hM (hx i) (l i)
    (show Root D (j+1) (shifted e R (M-x i)) (U i) by simpa only [neg_sub] using r i)
  have k := sum_le_sum (s := univ) (fun i _ => p i)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,cancel (retained w),sub_self,mul_zero,add_zero,
    sum_const,card_univ,nsmul_eq_mul,mul_add] at k
  rw [← hm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact k

theorem empirical (a : ConeData P D) (o : OrderUnit P e) (h : Input D e w ε)
    (hr : 1 ≤ R) (supply : FlowSupply Y (j+2) R) :
    EmpiricalUpper D w (((4*j+13/2)*(R+1)+3)*ε) := by
  intro N
  obtain ⟨n,hn,flow⟩ := supply 0 N
  refine ⟨n,hn,?_⟩
  intro I _ size x hx
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  let M := (n:ℝ)⁻¹ • ∑ i, x i
  have hM : D M := by
    apply scaled_member a (cone_sum a univ x (fun i => ((a.effects _).mp (hx i)).1)) pn
    calc
      _ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : I, (1:ℝ) := sum_le_sum (fun i _ => ((a.effects _).mp (hx i)).2)
      _ = n := by simp [size]
  have hm : (Fintype.card I : ℝ) • M = ∑ i, x i := by
    rw [size]
    exact smul_inv_smul₀ pn.ne' _
  have hc (i : I) := diff_le_one a o (hx i) hM
  have hz : ∑ i, (x i - M) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,hm,sub_self]
  have estimate (η : ℝ) (hη : 0 < η) :
      ∑ i, w (x i) ≤ ‖∑ i, x i‖ + (n:ℝ)*(((4*j+13/2)*(R+η+1)+3)*ε) := by
    obtain ⟨A,ha,cancel⟩ := flow I (by simpa using size) (fun i => x i-M) hc hz η hη
    have hR : 1 ≤ R+η := by linarith
    obtain ⟨L,U,l,r,c⟩ := bothRoots a o hR _ hc A ha cancel
    rw [← size]
    exact sumPair a o h hR x hx hM hm L U l r c
  have ct : Continuous (fun η : ℝ => ‖∑ i, x i‖ + (n:ℝ)*(((4*j+13/2)*(R+η+1)+3)*ε)) :=
    continuous_const.add (continuous_const.mul
      (((continuous_const.mul ((continuous_const.add continuous_id).add continuous_const)).add
        continuous_const).mul continuous_const))
  have lim := (ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  simp only [add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun η hp => estimate η hp)


theorem dyadicState (a : ConeData P D) (o : OrderUnit P e)
    (hr : 1 ≤ R) (supply : FlowSupply Y (j+2) R) :
    StateBound D e ((4*j+13/2)*(R+1)+5) := by
  intro w δ h
  obtain ⟨ρ,hs,_,hu⟩ := weighted_state a o h
    (empirical_weighted a o h (empirical a o h hr supply))
  exact ⟨ρ,hs,fun x hx => (hu x hx).trans_eq (by ring)⟩

theorem uniformState (M : MSS (j+2)) (T : ∀ i, TraceBase Y (Fin (M.order i)))
    (s : ∀ i, regularity (T i)) (a : ConeData P D) (o : OrderUnit P e) :
    StateBound D e ((4*j+13/2)*(load (2^(j+2))+1)+5) := by
  have h : (2:ℝ) < 2^(j+2) := by
    rw [pow_add]
    have b : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    linarith
  exact dyadicState a o (load_one h) (Improved.flowSupply (by omega) M T s)

section Unital
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

theorem stateBound (M : MSS 4) (T : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i)))
    (s : ∀ i, regularity (T i)) :
    StateBound Effect (1 : selfAdjoint A) (29/2*(1+load 16)+5) ∧
    best (StateBound Effect (1 : selfAdjoint A)) < 84.412 := by
  have main := uniformState (j:=2) M T s algebra_cone algebra_order_unit
  norm_num at main
  have b : StateBound Effect (1 : selfAdjoint A) (29/2*(1+load 16)+5) := by
    convert main using 1
    ring
  have h := load_pos (by norm_num : (2:ℝ)<16)
  exact ⟨b,(best_le (by positivity) b).trans_lt stateBudget⟩

theorem generalState (M : MSS 4) (T : ∀ i, TraceBase (selfAdjoint A) (Fin (M.order i)))
    (s : ∀ i, regularity (T i)) {v : selfAdjoint A → ℝ} (h : Input Effect (1 : selfAdjoint A) v ε) :
    ∃ f : A →L[ℂ] ℂ, f 1 = 1 ∧ (∀ x : A, 0 ≤ x → ∃ t : ℝ, 0 ≤ t ∧ f x = t) ∧
      ∀ x : selfAdjoint A, Effect x → ‖(v x : ℂ) - f x.val‖ ≤ (29/2*(1+load 16)+5)*ε := by
  obtain ⟨ρ,hs,hu⟩ := (stateBound M T s).1 v ε h
  obtain ⟨f,hf,hp,eq⟩ := complex_state hs
  refine ⟨f,hf,hp,fun x hx => ?_⟩
  rw [eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hu x hx

end Unital
end ConeStability.Dyadic
