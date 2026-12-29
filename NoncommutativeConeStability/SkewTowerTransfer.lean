import NoncommutativeConeStability.Center

noncomputable section
open Finset Filter Topology
namespace ConeStability.SkewTower
open Center

variable {V E : Type} [Fintype V] [Fintype E]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Test the dual potential before taking the limit, so no limiting
choice of centers or compactness of their range is needed. -/
theorem extendBound (G : Graph V E) (f : V → Y → ℝ) (hf : ∀ v, Continuous (f v))
    {b : ℝ} (y : V → Y) (a : ℕ → V → Y)
    (ha : ∀ v, Tendsto (fun n => a n v) atTop (𝓝 (y v)))
    (bound : ∀ n, ∑ v, f v (a n v) ≤ b * Center.variation G (a n)) :
    ∑ v, f v (y v) ≤ b * Center.variation G y := by
  have left : Tendsto (fun n => ∑ v, f v (a n v)) atTop (𝓝 (∑ v, f v (y v))) :=
    tendsto_finset_sum univ fun v _ => ((hf v).tendsto _).comp (ha v)
  have right : Tendsto (fun n => Center.variation G (a n)) atTop
      (𝓝 (Center.variation G y)) :=
    tendsto_finset_sum univ fun e _ => ((ha (G.src e)).sub (ha (G.dst e))).norm
  exact le_of_tendsto_of_tendsto left (right.const_mul b) (Eventually.of_forall bound)

variable {Z : ℕ → Type*} [∀ n, NormedAddCommGroup (Z n)]

theorem towerBound (G : Graph V E) (T : HJX X Y Z) (f : V → X → ℝ)
    (hf : ∀ v, Continuous (f v)) {b : ℝ}
    (bound : ∀ n (z : V → Z n),
      ∑ v, f v (T.retract (T.layer n (z v))) ≤ b * Center.variation G z)
    (x : V → X) : ∑ v, f v (x v) ≤ b * Center.variation G x := by
  choose z hz using fun v => approximate T.dense (T.embed (x v))
  let a := fun n v => T.layer (z v n).1 (z v n).2
  have hr : Continuous T.retract :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using T.contract)).continuous
  have he : ∑ v, f v (T.retract (T.embed (x v))) = ∑ v, f v (x v) :=
    sum_congr rfl fun v _ => congrArg (f v) (T.left _)
  rw [← he, ← variationIsometry G T.iso x]
  refine extendBound G (fun v => f v ∘ T.retract) (fun v => (hf v).comp hr)
    (T.embed ∘ x) a hz fun n => ?_
  let m := univ.sup (fun v => (z v n).1)
  have common (v : V) : a n v ∈ Set.range (T.layer m) :=
    T.nested _ m (le_sup (f := fun v => (z v n).1) (mem_univ v)) ⟨(z v n).2, rfl⟩
  choose w hw using common
  have eq : T.layer m ∘ w = a n := funext hw
  rw [← eq, variationIsometry G (T.isometric m)]
  exact bound m w

end ConeStability.SkewTower
