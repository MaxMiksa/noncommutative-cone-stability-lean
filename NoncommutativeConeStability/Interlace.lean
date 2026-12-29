import NoncommutativeConeStability.Signing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Set
open scoped ComplexConjugate

namespace ConeStability.Ramanujan


theorem realSplits {p : ℝ[X]} (h : Rooted p) :
    p.Splits (RingHom.id ℝ) := by
  apply splits_id_of_splits (algebraMap ℝ ℂ) (IsAlgClosed.splits_codomain p)
  intro z hz
  have he : p.eval₂ (algebraMap ℝ ℂ) z = 0 := by
    rw [eval₂_eq_eval_map]
    exact (mem_roots (map_ne_zero (show p ≠ 0 by
      intro e
      exact h Complex.I (by simp) (by simp [e])))).mp hz
  have hc : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ :=
    RingHom.ext fun x => Complex.conj_ofReal x
  have hi : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with hn | heq | hp
    · have hh := hom_eval₂ p (algebraMap ℝ ℂ) (starRingEnd ℂ) z
      rw [hc, he, map_zero] at hh
      exact (h (conj z) (by simpa using hn) hh.symm).elim
    · exact heq
    · exact (h z hp he).elim
  exact ⟨z.re, Complex.ext rfl (by change (z.re : ℂ).im = z.im; simp [hi])⟩

private theorem factorBounds (s : Multiset ℝ) {x y : ℝ} (hxy : x ≤ y)
    (hs : ∀ a ∈ s, a < x) :
    0 < (s.map fun a => x - a).prod ∧
      (s.map fun a => x - a).prod ≤ (s.map fun a => y - a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨hp, hl⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ha := sub_pos.mpr (hs a (Multiset.mem_cons_self _ _))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨mul_pos ha hp, mul_le_mul (sub_le_sub_right hxy a) hl hp.le
      (ha.le.trans (sub_le_sub_right hxy a))⟩

private theorem rayBound {p : ℝ[X]} (h : Rooted p) {x y : ℝ} (hxy : x ≤ y)
    (hp : ∀ z, x ≤ z → 0 < p.eval z) : p.eval x ≤ p.eval y := by
  have hx := hp x le_rfl
  have hn : p ≠ 0 := by
    intro e
    simp [e] at hx
  have hs : ∀ a ∈ p.roots, a < x := by
    intro a ha
    exact lt_of_not_ge fun hax => (hp a hax).ne' ((mem_roots hn).mp ha)
  obtain ⟨hl, hb⟩ := factorBounds p.roots hxy hs
  have he := eval_eq_prod_roots_sub_of_splits_id (realSplits h)
  rw [he] at hx
  rw [he, he]
  exact mul_le_mul_of_nonneg_left hb (pos_of_mul_pos_left hx hl.le).le

private theorem eventualPositive {p : ℝ[X]} (hp : p.Monic) (h : Rooted p) :
    ∃ b : ℝ, ∀ z, b < z → 0 < p.eval z := by
  classical
  obtain ⟨b, hb⟩ := p.roots.toFinset.finite_toSet.bddAbove
  refine ⟨b, fun z hz => ?_⟩
  rw [eval_eq_prod_roots_sub_of_monic_of_splits_id hp (realSplits h)]
  exact (factorBounds p.roots (le_refl z) fun a ha =>
    lt_of_le_of_lt (hb (by simpa using ha)) hz).1

/-- A positive endpoint cannot reach zero on the ray. Minimize its
fraction of the sum, then perturb the supporting combination into one
strictly positive on the ray. Its value at the minimizer would be too small. -/
private theorem endpointPositive {p q : ℝ[X]} (hp : p.Monic)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Rooted (C t * p + C (1 - t) * q))
    {x : ℝ} (hx : 0 < p.eval x)
    (hs : ∀ z, x ≤ z → 0 < p.eval z + q.eval z) :
    ∀ z, x ≤ z → 0 < p.eval z := by
  intro w hw
  by_contra! hbad
  have hr : Rooted p := by simpa using h 1 zero_le_one le_rfl
  obtain ⟨b, hb⟩ := eventualPositive hp hr
  have hwb : w ≤ b := le_of_not_gt fun e => not_lt_of_ge hbad (hb w e)
  let s := fun z : ℝ => p.eval z + q.eval z
  let f := fun z : ℝ => p.eval z / s z
  have hc : ContinuousOn f (Icc x b) :=
    p.continuous.continuousOn.div (p.continuous.add q.continuous).continuousOn
      fun z hz => (hs z hz.1).ne'
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨w, hw, hwb⟩ hc
  have hm : f y ≤ 0 := (hmin (show w ∈ Icc x b from ⟨hw, hwb⟩)).trans
    (div_nonpos_of_nonpos_of_nonneg hbad (hs w hw).le)
  have hall : ∀ z, x ≤ z → f y ≤ f z := by
    intro z hz
    rcases le_or_gt z b with he | he
    · exact hmin (show z ∈ Icc x b from ⟨hz, he⟩)
    · exact hm.trans (div_pos (hb z he) (hs z hz)).le
  have sy : 0 < s y := hs y hy.1
  let k := p.eval x / 2 / s y - f y
  have hk : 0 < k := sub_pos.mpr (hm.trans_lt (div_pos (half_pos hx) sy))
  have hsmall : p.eval y + k * s y = p.eval x / 2 := by
    unfold k f
    rw [sub_mul, div_mul_cancel₀ _ sy.ne', div_mul_cancel₀ _ sy.ne']
    ring
  have hlarge : ∀ z, x ≤ z → 0 < p.eval z + k * s z := by
    intro z hz
    have hz' : 0 < s z := hs z hz
    have he : -k < f z := lt_of_lt_of_le (by
      unfold k
      linarith [div_pos (half_pos hx) sy]) (hall z hz)
    have hl := (lt_div_iff₀ hz').mp he
    linarith
  let d := 1 + 2 * k
  have hd : 0 < d := by unfold d; linarith
  let t := (1 + k) / d
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by unfold d; linarith)
  let u := C t * p + C (1 - t) * q
  have heval : ∀ z, d * u.eval z = p.eval z + k * s z := by
    intro z
    have he : d * t = 1 + k := mul_div_cancel₀ _ hd.ne'
    simp only [u, eval_add, eval_mul, eval_C, mul_add, ← mul_assoc, mul_sub, he, mul_one]
    unfold d s
    ring
  have hu : ∀ z, x ≤ z → 0 < u.eval z := by
    intro z hz
    exact pos_of_mul_pos_right ((heval z).symm ▸ hlarge z hz) hd.le
  have hle := mul_le_mul_of_nonneg_left (rayBound (h t ht ht') hy.1 hu) hd.le
  change d * u.eval x ≤ d * u.eval y at hle
  rw [heval, heval, hsmall] at hle
  have sx : 0 < s x := hs x le_rfl
  exact not_le_of_gt (half_lt_self hx) ((le_add_of_nonneg_right (mul_pos hk sx).le).trans hle)

/-- Binary selection for a real-rooted pencil. The common degree is
not needed: monicity at the two endpoints suffices. -/
theorem select {p q : Polynomial ℝ} {r : ℝ} (hp : p.Monic) (hq : q.Monic)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Rooted (C t * p + C (1 - t) * q))
    (hpos : ∀ x : ℝ, r < x → 0 < p.eval x + q.eval x) :
    (∀ x : ℝ, r < x → 0 < p.eval x) ∨ (∀ x : ℝ, r < x → 0 < q.eval x) := by
  by_contra! hbad
  obtain ⟨⟨a, ha, hpa⟩, ⟨b, hb, hqb⟩⟩ := hbad
  rcases le_total a b with hab | hba
  · have hrev : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Rooted (C t * q + C (1 - t) * p) := by
      intro t ht ht'
      rw [add_comm]
      simpa only [sub_sub_cancel] using h (1 - t) (sub_nonneg.mpr ht')
        (sub_le_self _ ht)
    have hqa : 0 < q.eval a := by linarith [hpos a ha]
    apply not_lt_of_ge hqb
    refine endpointPositive hq hrev hqa ?_ b hab
    intro z hz
    rw [add_comm]
    exact hpos z (ha.trans_le hz)
  · have hpb : 0 < p.eval b := by linarith [hpos b hb]
    exact not_lt_of_ge hpa (endpointPositive hp h hpb
      (fun z hz => hpos z (hb.trans_le hz)) a hba)

end ConeStability.Ramanujan
