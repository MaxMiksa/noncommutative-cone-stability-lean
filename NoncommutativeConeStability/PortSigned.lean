import NoncommutativeConeStability.PortTransfer
import NoncommutativeConeStability.BalancedPorts
import NoncommutativeConeStability.SixLeaves
import NoncommutativeConeStability.UniformSigned

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Effects Improved
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {C E : X → Prop} {v : X → ℝ} {ε B : ℝ}

def SignedSample (E : X → Prop) (v : X → ℝ) (x : X) (g : ℝ) : Prop :=
  ∃ (z : X) (t : ℝ), E z ∧ (|t| = 1 ∨ t = 0) ∧ x = (t : ℝ) • z ∧ g = t*v z

theorem signedTest (d : ConeData C E) (dom : CommonDominant C)
    (base : ∀ n : ℕ, TraceBase X (Fin n)) (s : ∀ n, regularity (base n))
    (hd : Defect E v ε) (he : 0 ≤ ε) (hb : ∀ x, E x → |v x| ≤ B) :
    Test (SignedSample E v) ((1+10*load 12)*ε) := by
  classical
  apply transfer (r := 12) ⟨0,0,(d.effects 0).mpr ⟨d.zero,by simp⟩,
    Or.inr rfl,by simp,by simp⟩ (by decide)
  intro n I _ G p reg spec o x g rel hz
  choose z t h ht ex eg using rel
  have hn (i) : ‖x i‖ ≤ 1 := by
    rw [ex i,norm_smul,Real.norm_eq_abs]
    rcases ht i with a|a
    · rw [a,one_mul]
      exact ((d.effects _).mp (h i)).2
    · simp [a]
  suffices ∀ η : ℝ, 0 < η → |∑ i, g i| ≤ n*((1+10*(load 12+η))*ε) by
    have ct : Continuous (fun η : ℝ => (n:ℝ)*((1+10*(load 12+η))*ε)) := by fun_prop
    have lim := (ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    simp only [add_zero] at lim
    exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun η hp => this η hp)
  intro η hη
  let T := load 12+η
  have q := load_one (by norm_num : (2:ℝ) < 12)
  have ht' : 1 ≤ T := by unfold T; linarith
  have bt : 0 < T/12 := by linarith
  obtain ⟨J,div,cap⟩ := capFlow (base n) (s n) o (by norm_num : 2 < ((12:ℕ):ℝ))
    reg spec x hn hz hη
  push_cast at cap
  obtain ⟨u,w,l,r,hu,hw,sz,diff,cancel⟩ := paired (r := 6) p reg dom bt J cap
  let f := fun y => v ((2:ℝ) • T⁻¹ • y)/2
  let a := fun i => p.side i * ((∑ j ∈ l i, f (u j)) - ∑ j ∈ r i, f (w j))
  have b (i) : |g i - T*a i| ≤ (10*T+1)*ε := by
    rw [eg i]
    exact costPair d hd he hb ht' (h i) (p.unit i) (ht i)
      (by rw [← ex,← div];exact diff i)
      (sixScaled d hd ht' u _ (sz i).1 hu) (sixScaled d hd ht' w _ (sz i).2 hw)
  have bound := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => b i)
  rw [sum_sub_distrib,← mul_sum,show ∑ i, a i = 0 from cancel f,mul_zero,sub_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_comm (10*T)] at bound
  exact bound

theorem signedLinear (d : ConeData C E) (dom : CommonDominant C) (gen : Generating C)
    (base : ∀ n : ℕ, TraceBase X (Fin n)) (s : ∀ n, regularity (base n))
    (hd : Defect E v ε) (he : 0 ≤ ε) (hb : ∀ x, E x → |v x| ≤ B) :
    ∃ φ : X →ₗ[ℝ] ℝ, Continuous φ ∧ ∀ x, E x →
      |v x - φ x| ≤ (1+10*load 12)*ε := by
  let D := (1+10*load 12)*ε
  have h : SignedEstimate E v D := by
    intro m N
    obtain ⟨k,hk,b⟩ := signedTest d dom base s hd he hb m N
    refine ⟨k,hk,?_⟩
    intro V _ hv x t hx ht hz
    exact b V hv (fun i => t i • x i) (fun i => t i*v (x i))
      (fun i => ⟨x i,t i,hx i,ht i,rfl,rfl⟩) hz
  have hp : 0 < load 12 := load_pos (by norm_num)
  have hD : 0 ≤ D := by unfold D; positivity
  let u : Subtype E → X := Subtype.val
  obtain ⟨l,hl⟩ := (relationCriterion u (fun i => v (u i)) (fun _ => D) (fun _ => hD)).mpr
    (by
      intro c hc
      simp only [Finsupp.linearCombination_apply,Finsupp.sum,cost,smul_eq_mul] at hc ⊢
      have r := fractionalCopies d hd he hb h (fun i : c.support => u i.val)
        (fun i => c i.val) (fun i => i.val.property) (by
          rw [univ_eq_attach,sum_attach c.support (fun i => c i • u i)]
          exact hc)
      rw [univ_eq_attach,sum_attach c.support (fun i => c i * v (u i)),
        sum_attach c.support (fun i => |c i|),mul_comm,sum_mul] at r
      exact r)
  have approx (x) (hx : E x) : |v x - l x| ≤ D := hl ⟨x,hx⟩
  refine ⟨l,continuous_on_span (B := B+D) d gen ?_,approx⟩
  intro x hx
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (hb x hx),abs_le.mp (approx x hx)]

theorem signed {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (T : ∀ n : ℕ, TraceBase (selfAdjoint A) (Fin n)) (s : ∀ n, regularity (T n)) :
    Dyadic.SignedBound A (1+10*load 12) := by
  apply Dyadic.liftSigned
  intro v ε B hd he hb
  exact signedLinear positiveData nonunitalDominant positiveGenerating T s hd he hb

end ConeStability.Ports
