import NoncommutativeConeStability.RigidityLimits

noncomputable section
open Filter Topology
namespace ConeStability.FiveRays.Bloch.Rigidity

namespace Sample
variable (s : Sample) (F : ℕ → Hermitian → ℝ)

theorem total_nonneg (n : ℕ) : 0 ≤ s.total n := by
  unfold total mass
  positivity

theorem score_nonneg (n : ℕ) : 0 ≤ s.score F n :=
  div_nonneg (abs_nonneg _) (s.total_nonneg n)

theorem rootBound (err : ∀ n, UnitError (F n)) (n : ℕ) :
    s.score F n ≤ s.roots n / s.total n :=
  div_le_div_of_nonneg_right (tree (err n)
    (cone_smul (s.ha n) (s.hx.pos n)) (cone_smul (s.hb n) (s.hw.pos n))
    (cone_smul (s.hp n) (s.hy.pos n)) (cone_smul (s.hq n) (s.hz.pos n))
    (cone_smul (s.he n) (s.hd.pos n)) (s.balance n)) (s.total_nonneg n)

theorem cycleBound (hom : ∀ n, Hom (F n)) (err : ∀ n, UnitError (F n))
    {k : ℝ} (hk : curve ‖(s.x+s.w).snd‖ < k) :
    ∀ᶠ n in atTop, s.score F n ≤ s.adjusted k n / s.total n := by
  choose G hg hG he using fun n => reduce (F n) (hom n) (err n)
  filter_upwards [representative hg s.hx s.hw s.hy s.hd s.chord hk,
    representative hg s.hx s.hw s.hz s.hd s.chord hk] with n h1 h2
  unfold score
  rw [he n _ _ _ _ _ (s.balance n)]
  exact div_le_div_of_nonneg_right (weight (hg n) (hG n)
    (s.hx.pos n) (s.hw.pos n) (s.hy.pos n) (s.hz.pos n) (s.hd.pos n)
    (s.ha n) (s.hb n) (s.hp n) (s.hq n) (s.he n) h1 h2) (s.total_nonneg n)

theorem upper (hom : ∀ n, Hom (F n)) (err : ∀ n, UnitError (F n))
    {k : ℝ} (hk : min (3/4+‖(s.x+s.w).snd‖/2) (curve ‖(s.x+s.w).snd‖) < k) :
    ∀ᶠ n in atTop, s.score F n < k := by
  rcases min_lt_iff.mp hk with hk | hk
  · have h := s.rootsLimit.div s.denominator (by norm_num)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    filter_upwards [h.eventually (gt_mem_nhds hk)] with n hn
    exact lt_of_le_of_lt (s.rootBound F err n) hn
  · obtain ⟨l,hl,hl'⟩ := exists_between hk
    have h := (s.adjustedLimit l).div s.denominator (by norm_num)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    filter_upwards [h.eventually (gt_mem_nhds hl'),s.cycleBound F hom err hl] with n hn he
    exact lt_of_le_of_lt he hn

theorem profile (hom : ∀ n, Hom (F n)) (err : ∀ n, UnitError (F n)) :
    limsup (s.score F) atTop ≤ min (3/4+‖(s.x+s.w).snd‖/2) (curve ‖(s.x+s.w).snd‖) := by
  by_contra! h
  obtain ⟨k,hk,hk'⟩ := exists_between h
  apply not_le.mpr hk'
  have hc : IsCoboundedUnder (· ≤ ·) atTop (s.score F) :=
    isCoboundedUnder_le_of_le atTop (s.score_nonneg F)
  exact limsup_le_of_le hc ((s.upper F hom err hk).mono fun _ h => h.le)

/-- No regularity of the sequence of functions or of the split weights is required. -/
theorem pureChord (hom : ∀ n, Hom (F n)) (err : ∀ n, UnitError (F n)) :
    limsup (s.score F) atTop ≤ (5+Real.sqrt 15)/8 :=
  (s.profile F hom err).trans (envelope _)

end Sample

end ConeStability.FiveRays.Bloch.Rigidity
