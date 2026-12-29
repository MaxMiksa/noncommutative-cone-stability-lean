import NoncommutativeConeStability.FlagSigns
import NoncommutativeConeStability.FlagFrame
import NoncommutativeConeStability.FlagPair
import NoncommutativeConeStability.FlagBudget

noncomputable section
namespace ConeStability.Flag
open Wedge Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

theorem ratio {p A B : ℝ} (hp : 0 < p) (hu : p < 1) (ha : |A| ≤ 3) (hb : |B| ≤ 1) :
    |(1-p)*A-p*B| ≤ 3-2*p ∧ 3-2*p < 3 := by
  have k := abs_sub ((1-p)*A) (p*B)
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (sub_pos.mpr hu)] at k
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.le),
      mul_le_mul_of_nonneg_left hb hp.le]
  · linarith

variable {m r s : ℕ}

section Statistics
variable [Nonempty (Slice m r)] (h : Flat (@proj m r) ((r:ℝ)/m) r)

theorem full (v : Signs m) {j : ℕ} (lo : 1 ≤ j) (hi : j ≤ r) :
    (tests h).stat (proj r v) j = 1 := by
  apply le_antisymm (((tests h).range (h.unit v).1 j lo hi).2.trans_eq (h.unit v).2)
  apply (tests h).lower (h.unit v).1 lo hi (S := joint (proj r) {v})
    ⟨{v},by simpa,rfl⟩
  intro w hw
  exact (evalFix w.property (hw v (by simp))).symm.le

theorem low (v : Signs m) {j : ℕ} (hi : j < r)
    (S : Set (Probe (Slice m r))) (hs : S ∈ (tests h).family j) :
    ∃ w ∈ S, (tests h).ev w (1-proj r v) = 0 := by
  obtain ⟨L,hl,rfl⟩ := hs
  obtain ⟨x,hx,fx⟩ := h.meets (insert v L) ((card_insert_le _ _).trans (by omega))
  refine ⟨⟨x,hx⟩,fun i hi => fx i (mem_insert_of_mem hi),?_⟩
  change evalAt x (1-proj r v) = 0
  rw [map_sub,evalFix hx (one_mulVec _),evalFix hx (fx v (mem_insert_self _ _)),sub_self]

def Rigid : Prop := ∃ S ∈ (tests h).family r, ∃ w ∈ S,
    ∀ u ∈ S, ∀ i, evalAt u.val (proj r i) = evalAt w.val (proj r i)

theorem averageLower (hr : 1 ≤ r) (rigid : Rigid h) (v : Signs m) :
    1-(r:ℝ)/m ≤ (tests h).stat (1-proj r v) r := by
  obtain ⟨S,hS,w,_,e⟩ := rigid
  have avg : ∑ i : Signs m, evalAt w.val (proj r i) =
      Fintype.card (Signs m) * ((r:ℝ)/m) := by
    rw [← map_sum,h.total,map_smul,smul_eq_mul,evalFix w.property (one_mulVec _),mul_one]
  have ex : ∃ i : Signs m, evalAt w.val (proj r i) ≤ (r:ℝ)/m := by
    by_contra! k
    have g := sum_lt_sum_of_nonempty (univ_nonempty (α := Signs m)) (fun i _ => k i)
    rw [avg,sum_const,card_univ,nsmul_eq_mul] at g
    exact lt_irrefl _ g
  obtain ⟨i,hi⟩ := ex
  rw [symmetry h v i]
  apply (tests h).lower (h.complement i).1 hr le_rfl hS
  intro u hu
  change _ ≤ evalAt u.val (1-proj r i)
  rw [map_sub,evalFix u.property (one_mulVec _),e u hu]
  exact sub_le_sub_left hi _

theorem negativeLeaf (hr : 4 ≤ r) (hm : 4*r ≤ m) (rigid : Rigid h)
    (g : Frame (tests h)) {F : Block m r → ℝ} (f : Certificate (tests h) F)
    (v : Signs m) : |F (1-proj r v)| ≤ 1 := by
  have a : (r:ℝ)/m ≤ 1/4 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m)).mpr
    linarith [show (4:ℝ)*r ≤ m by exact_mod_cast hm]
  have b := averageLower h (by omega) rigid v
  exact g.complement (by omega) f (by linarith : 1/2 ≤ (tests h).stat (1-proj r v) r)
    (h.complement v).1 (h.complement v).2 rfl (fun _ _ hj => low h v hj)

end Statistics

section Split
variable {X Ω : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : Tests X Ω (s+s)} {x : X}

structure Cut (d : Tests X Ω (s+s)) (x : X) : Prop where
  pos : d.pos x
  avoid : ∀ S ∈ d.family s, ∃ w ∈ S, d.ev w x = 0
  contains : ∃ S ∈ d.family (s+s), ∀ w ∈ S, d.ev w x = 1

theorem Cut.middle (hs : 1 ≤ s) (c : Cut d x) (cap : ∀ w, d.ev w x ≤ 1) :
    Middle d s x := by
  obtain ⟨S,hS,h⟩ := c.contains
  have top := d.lower c.pos (by omega) le_rfl hS (fun w hw => (h w hw).ge)
  have unit := d.norm c.pos cap
  have r := (d.range c.pos _ (by omega : 1 ≤ s+s) le_rfl).2
  refine ⟨c.pos,le_antisymm unit (top.trans r),?_,le_antisymm (r.trans unit) top⟩
  apply le_antisymm _ (d.range c.pos s hs (by omega)).1
  apply d.upper c.pos hs (by omega)
  intro T hT
  obtain ⟨w,hw,hz⟩ := c.avoid T hT
  exact ⟨w,hw,hz.le⟩

theorem fromSplit (hs : 1 ≤ s) {F : X → ℝ} (f : Certificate d F)
    {q p : ℕ → X} (pair : Pair d q p) (unit : ‖x‖ = 1)
    (split : ∃ y z, y+z = x ∧ Cut d y ∧ Cut d z) : |F x| ≤ 3 := by
  obtain ⟨y,z,rfl,u,v⟩ := split
  have cap (w : Ω) := (d.bound (d.add u.pos v.pos) w).trans_eq unit
  apply positiveLeaf hs f pair _ _ unit
  · apply u.middle hs
    intro w
    have t := cap w
    rw [map_add] at t
    linarith [d.nn v.pos w]
  · apply v.middle hs
    intro w
    have t := cap w
    rw [map_add] at t
    linarith [d.nn u.pos w]

end Split

theorem obstruction [Nonempty (Slice m (s+s))] (hs : 2 ≤ s) (hm : 4*(s+s) ≤ m)
    (h : Flat (@proj m (s+s)) (((s+s:ℕ):ℝ)/m) (s+s))
    {F : Block m (s+s) → ℝ} (f : Certificate (tests h) F)
    {q p : ℕ → Block m (s+s)} (pair : Pair (tests h) q p)
    (v : Signs m) (split : ∃ y z, y+z = proj (s+s) v ∧ Cut (tests h) y ∧ Cut (tests h) z)
    (rigid : Rigid h) (g : Frame (tests h)) (i j : Signs m) :
    let t := ((s+s:ℕ):ℝ)/m
    let A := F (proj (s+s) i)
    let B := F (1-proj (s+s) j)
    |A| ≤ 3 ∧ |B| ≤ 1 ∧ |(1-t)*A-t*B| ≤ 3-2*t ∧ 3-2*t < 3 := by
  have a := fromSplit (by omega) f pair (h.unit v).2 split
  have eq := f.same (h.unit i).1 (h.unit v).1 ((h.unit i).2.trans (h.unit v).2.symm)
    (fun _ lo hi => (full h i lo hi).trans (full h v lo hi).symm)
  rw [← eq] at a
  have b := negativeLeaf h (by omega) hm rigid g f j
  exact ⟨a,b,ratio h.lower h.upper a b⟩

end ConeStability.Flag
