import NoncommutativeConeStability.PortCone
import NoncommutativeConeStability.SkewSeparation

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Effects Improved
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {F : selfAdjoint A → ℝ} {δ c h R u : ℝ}

theorem intervalAverage (oracle : IntervalCenter A) (hd : 0 ≤ δ) (add : Merge F δ)
    (hc : 0 < c) (hh : 0 < h) (le : h ≤ c) (hu : 0 < u)
    (U : selfAdjoint A) (pos : Positive U) (bn : ‖U‖ ≤ u) :
    Averaged (Sample F δ c h (price c h * u) U) := by
  classical
  intro N
  have net := network 16 (by decide) 0 N
  simp only [Nat.add_zero] at net
  obtain ⟨n,hn,I,fi,G,⟨p⟩,reg,spec⟩ := net
  letI := fi
  let o : Fin n := ⟨0,by omega⟩
  letI : Nonempty (Fin n) := ⟨o⟩
  refine ⟨n,hn,?_⟩
  intro x g K hq hz
  have hg : Gap G ℝ (16 * gap 16) := by simpa using scalarGap G (by decide) reg spec
  have hk : 0 < (16:ℝ)*gap 16 := mul_pos (by norm_num) radiusSixteen.1
  let R := price c h * u
  have hr : 0 < R := by
    have z := load_pos (by norm_num : (2:ℝ) < 16)
    unfold R price
    positivity
  have bound := oracle G reg hg c h u hc hh le hu U pos bn x hz
    (fun i => ⟨(hq i).low,(hq i).high⟩)
  suffices ∀ η : ℝ, 0 < η → |∑ i, g i| ≤ (∑ i, K i) + n*(8*η*δ) by
    have ct : Continuous (fun η : ℝ => (∑ i, K i) + n*(8*η*δ)) := by fun_prop
    have lim := (ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    simp only [mul_zero,zero_mul,add_zero] at lim
    exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun η hp => this η hp)
  intro η hη
  obtain ⟨J,div,cap⟩ := Skew.flowOfSupport G o (gapConnected G hk hg o)
    (show 0 < R/16 by positivity) (show 0 < η/32 by positivity) x hz bound
  let T := R+η
  have ht : 0 < T/16 := by unfold T; positivity
  obtain ⟨a,b,l,t,ha,hb,sz,diff,cancel⟩ := paired (r := 8) p reg nonunitalDominant ht J
    (fun i => by unfold T;linarith [cap i])
  have sums (y : I ⊕ I → selfAdjoint A) (f : Finset (I ⊕ I)) (hf : f.card = 8)
      (hy : ∀ i, Positive (y i) ∧ ‖y i‖ ≤ 2*(T/16)) :
      Positive (∑ i ∈ f, y i) ∧ ‖∑ i ∈ f, y i‖ ≤ T ∧
      |F (∑ i ∈ f, y i) - ∑ i ∈ f, F (y i)| ≤ 3*δ*T := by
    have h := costs hd add (k := 3) y f hf hy
    rw [show (2:ℝ)^3 * (2*(T/16)) = T by ring] at h
    exact_mod_cast h
  have hq' (i) := vertexCost (hq i) (p.unit i)
    (show R ≤ T by unfold T;linarith) (sums a _ (sz i).1 ha) (sums b _ (sz i).2 hb)
    (by rw [← div];exact diff i)
  have q := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => hq' i)
  rw [sum_sub_distrib,cancel F,sub_zero,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,show T - price c h * u = η from add_sub_cancel_left _ _] at q
  exact q

end ConeStability.Ports
