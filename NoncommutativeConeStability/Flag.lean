import NoncommutativeConeStability.FlagEscape

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m r s : ℕ}

/-- Data for completing two prescribed real orthogonal lines to a real
six-frame and representing the resulting four rank-one projections. -/
structure Completion (x : Bool → Probe (Slice m r)) where
  z : Bool → Block m r
  h : Bool → Block m r
  a : Bool → Probe (Slice m r) → ℂ
  c : Bool → Probe (Slice m r) → ℂ
  zp : ∀ i, (z i).PosSemidef
  hp : ∀ i, (h i).PosSemidef
  fixed : ∀ i, z i *ᵥ (x i).val = (x i).val
  peak : ∀ i, ∃ w : Probe (Slice m r), h i *ᵥ w.val = w.val
  formula : ∀ i (w : Probe (Slice m r)), evalAt w.val (h i) = energy (a i w) (c i w)
  real : ∀ w : Probe (Slice m r), star w.val = w.val → ∀ i,
    (a i w).im = 0 ∧ (c i w).im = 0
  bessel : ∀ w : Probe (Slice m r), evalAt w.val (z true) + evalAt w.val (z false) +
    (Complex.normSq (a true w) + Complex.normSq (c true w)) +
    (Complex.normSq (a false w) + Complex.normSq (c false w)) ≤ 1
  coeff : (Slice m r → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)
  vanish : ∀ w : Probe (Slice m r), coeff w.val = 0 → ∀ i,
    evalAt w.val (z i) = 0 ∧ evalAt w.val (h i) = 0

def CanComplete (m r : ℕ) : Prop :=
  ∀ x : Bool → Probe (Slice m r), (∀ i, star (x i).val = (x i).val) →
    star (x true).val ⬝ᵥ (x false).val = 0 → Nonempty (Completion x)

theorem deterministic [Nonempty (Slice m r)] (hr : 4 ≤ r) (hm : 4*r ≤ m)
    (flat : Flat (@proj m r) ((r:ℝ)/m) r) (complete : CanComplete m r) :
    Nonempty (Frame (tests flat)) := by
  obtain ⟨A,B,t,u,v,ca,cb,_,hu,hv,eu,ev,orth⟩ := orthogonalLines hr hm flat
  let x := fun i : Bool => if i then u else v
  let C := fun i : Bool => if i then A else B
  have cx (i : Bool) : (C i).card+1 = r := by cases i; exact cb; exact ca
  have fx (i : Bool) : x i ∈ joint (proj r) (directions t (C i)) := by
    cases i; exact hv; exact hu
  obtain ⟨g⟩ := complete x (by intro i; cases i; exact ev; exact eu) orth
  refine ⟨⟨g.z,g.h,g.a,g.c,g.zp,g.hp,g.formula,g.bessel,?_,?_,?_⟩⟩
  · intro i
    obtain ⟨w,hw⟩ := g.peak i
    exact ⟨w,evalFix w.property hw⟩
  · intro i
    have card : (directions t (C i)).card ≤ r :=
      (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans_eq (cx i))
    obtain ⟨j,_,hj⟩ := exists_mem_not_mem_of_card_lt_card
      (show (C i).card < (univ : Index m).card by
        rw [card_univ,Fintype.card_fin]; have := cx i; omega)
    refine ⟨_,⟨_,card,rfl⟩,?_⟩
    intro w hw
    obtain ⟨k,hk,e⟩ := uniqueLine (cx i) t hj hw (fx i)
    change evalAt w.val (g.z i) = 1
    rw [e,rescale _ _ hk]
    exact evalFix (x i).property (g.fixed i)
  · intro j _ hi S hS
    obtain ⟨L,hl,rfl⟩ := hS
    by_cases e : j = r
    · obtain ⟨w,hw,h⟩ := realJoint flat L (hl.trans hi)
      exact ⟨w,hw,Or.inr ⟨e,g.real w h⟩⟩
    obtain ⟨w,hw,h⟩ := escape (by omega : r ≤ m) L (by omega) g.coeff
      (by rw [Fintype.card_fin]; omega)
    exact ⟨w,hw,Or.inl (g.vanish w h)⟩

theorem exterior [Nonempty (Slice m (s+s))] (hs : 2 ≤ s) (hm : 4*(s+s) ≤ m)
    {F : Block m (s+s) → ℝ}
    (f : Certificate (tests (exteriorFlat (m := m) (r := s+s) (by omega) (by omega))) F)
    {q p : ℕ → Block m (s+s)}
    (pair : Pair (tests (exteriorFlat (m := m) (r := s+s) (by omega) (by omega))) q p)
    (v : Signs m) (split : ∃ y z, y+z = proj (s+s) v ∧
      Cut (tests (exteriorFlat (m := m) (r := s+s) (by omega) (by omega))) y ∧
      Cut (tests (exteriorFlat (m := m) (r := s+s) (by omega) (by omega))) z)
    (complete : CanComplete m (s+s)) (i j : Signs m) :
    let t := ((s+s:ℕ):ℝ)/m
    let A := F (proj (s+s) i)
    let B := F (1-proj (s+s) j)
    |A| ≤ 3 ∧ |B| ≤ 1 ∧ |(1-t)*A-t*B| ≤ 3-2*t ∧ 3-2*t < 3 := by
  have h := exteriorFlat (m := m) (r := s+s) (by omega) (by omega)
  obtain ⟨g⟩ := deterministic (by omega) hm h complete
  exact obstruction hs hm h f pair v split (rigidity (by omega) (by omega) h) g i j

end ConeStability.Flag
