import NoncommutativeConeStability.TriplePorts
import NoncommutativeConeStability.Ramanujan
import NoncommutativeConeStability.Capacity

noncomputable section
namespace ConeStability.Triple
open Finset Filter Topology Effects Improved Expanders Center

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {u : X} {v : X → ℝ} {ε : ℝ}

theorem loadLower : 3 ≤ load 36 := by
  have b : 11/5 ≤ factor := by
    rw [factor,le_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have c : 5 ≤ Real.sqrt 35 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 35),Real.sqrt_nonneg 35]
  rw [load,le_div_iff₀ (positiveGap (by norm_num : (2:ℝ) < 36)),gap]
  norm_num
  linarith

theorem graphBound {n : ℕ} (hn : 0 < n) {F : Type} [Fintype F]
    (G : Graph (Fin n) F) (reg : Regular G 36) (spec : AdjacencyUpper G 36)
    (T : TraceBase X (Fin n)) (s : regularity T)
    (a : ConeData C E) (o : OrderUnit C u) (h : Input E u v ε)
    (x : Fin n → X) (hx : ∀ i, E (x i)) :
    ∑ i, v (x i) ≤ ‖∑ i, x i‖ + (n:ℝ)*((16*(4*load 36/3)+3)*ε) := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  let M := (n:ℝ)⁻¹ • ∑ i, x i
  have hM : E M := by
    apply scaled_member a (cone_sum a univ x (fun i => ((a.effects _).mp (hx i)).1)) pn
    calc
      _ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, (1:ℝ) := sum_le_sum (fun i _ => ((a.effects _).mp (hx i)).2)
      _ = n := by simp
  have hm : (Fintype.card (Fin n) : ℝ) • M = ∑ i, x i := by
    rw [Fintype.card_fin]
    exact smul_inv_smul₀ pn.ne' _
  have hc (i : Fin n) := diff_le_one a o (hx i) hM
  have hz : ∑ i, (x i - M) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,hm,sub_self]
  have hg : Gap G ℝ (36 * gap 36) := by
    simpa only [Nat.cast_ofNat] using scalarGap G (by decide : 0 < 36) reg spec
  have hp : (0:ℝ) < 36 := by norm_num
  have hk := mul_pos hp (positiveGap (by norm_num : (2:ℝ) < 36))
  have estimate (η : ℝ) (hη : 0 < η) :
      ∑ i, v (x i) ≤ ‖∑ i, x i‖ + (n:ℝ)*((16*(4*(load 36+η)/3)+3)*ε) := by
    obtain ⟨J,eq,cap⟩ := Improved.flow G T s ⟨0,hn⟩ hk (div_pos hη hp) hg
      (fun i => x i - M) hz hc
    have hb := sharpBudget (η := η) hp
    have hr : 1 ≤ load 36+η := by linarith [loadLower]
    have ht : load 36+η+1 ≤ 4*(load 36+η)/3 := by linarith [loadLower]
    have hs : 48*(factor/(36*gap 36)+η/36) ≤ 4*(load 36+η)/3 := by linarith only [hb]
    simpa only [Fintype.card_fin] using sumCost a o h hr ht hb hs G reg x hx hM hm J cap eq
  have ct : Continuous (fun η : ℝ =>
      ‖∑ i, x i‖ + (n:ℝ)*((16*(4*(load 36+η)/3)+3)*ε)) := by fun_prop
  have lim := (ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  simp only [add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun η hη => estimate η hη)

theorem empirical (T : ∀ n : ℕ, TraceBase X (Fin n)) (s : ∀ n, regularity (T n))
    (a : ConeData C E) (o : OrderUnit C u) (h : Input E u v ε) :
    EmpiricalUpper E v ((16*(4*load 36/3)+3)*ε) := by
  intro N
  obtain ⟨F,f,G,_,reg,_,_,spec,_⟩ := Ramanujan.bipartite (d := 36) (by decide) N
  letI := f
  let n := 2^N * (2*36)
  have hn : N < n := lt_of_lt_of_le N.lt_two_pow_self (Nat.le_mul_of_pos_right _ (by decide))
  refine ⟨n,hn,?_⟩
  intro I _ size x hx
  let e : Fin n ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin,size])
  have bound := graphBound (Nat.zero_lt_of_lt hn) G reg spec (T n) (s n) a o h
    (x ∘ e) (fun i => hx (e i))
  change ∑ i, v (x (e i)) ≤ ‖∑ i, x (e i)‖ + _ at bound
  rwa [e.sum_comp (fun i => v (x i)),e.sum_comp x] at bound

theorem state {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (T : ∀ n : ℕ, TraceBase (selfAdjoint A) (Fin n)) (s : ∀ n, regularity (T n)) :
    StateBound Effect (1 : selfAdjoint A) (5+64*load 36/3) := by
  intro w δ h
  have emp := empirical T s algebra_cone algebra_order_unit h
  obtain ⟨ρ,hs,_,hu⟩ := weighted_state algebra_cone algebra_order_unit h
    (empirical_weighted algebra_cone algebra_order_unit h emp)
  exact ⟨ρ,hs,fun x hx => (hu x hx).trans_eq (by ring)⟩

end ConeStability.Triple
