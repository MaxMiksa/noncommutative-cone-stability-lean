import NoncommutativeConeStability.SkewTowerOrder

noncomputable section
open Finset
namespace ConeStability.SkewTower
open Center Expanders Improved Ports

variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Local data only: the positive increments in each trace layer
remain positive after restriction and extension from the supporting corner.
Contractivity already follows from the tower and corner isometries. -/
def Compatible {V : Type} [Fintype V] (T : TraceBase (selfAdjoint A) V) : Prop :=
  letI := T.cornerGroup
  letI := T.ambientGroup
  letI := T.layerGroup
  letI := T.hilbertGroup
  letI := T.domainGroup
  letI := T.domainSpace
  ∀ p n, ∃ J : Jordan (T.power p n),
    OrderReturn J.cone (T.j p ∘ (T.tower p).retract ∘ (T.tower p).layer n)

omit [StarOrderedRing A] in
theorem intervalAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [Nonempty V]
    (B : TraceBase (selfAdjoint A) V) (s : regularity B) (ord : Compatible B)
    (G : Graph V E) (reg : Regular G 16) (hg : Gap G ℝ (16 * gap 16))
    {c h u : ℝ} (hc : 0 < c) (hh : 0 < h) (le : h ≤ c) (hu : 0 < u)
    {U : selfAdjoint A} (bn : ‖U‖ ≤ u) (x : V → selfAdjoint A)
    (hx : ∑ v, x v = 0) (bounds : ∀ v, Positive (x v + h • U) ∧ Positive (c • U - x v))
    (p : V → selfAdjoint A →L[ℝ] ℝ) :
    ∑ v, p v (x v) ≤ price c h * u / 16 * Center.variation G p := by
  letI := B.cornerGroup
  letI := B.ambientGroup
  letI := B.layerGroup
  letI := B.hilbertGroup
  letI := B.hilbertSpace
  letI := B.domainGroup
  letI := B.domainSpace
  choose y hy using B.supported p
  have eq : B.j p ∘ y = p := funext hy
  rw [← eq, variationIsometry G (B.iso p)]
  refine towerBound G (B.tower p) (fun v a => B.j p a (x v))
    (fun _ => (B.iso p).continuous.clm_apply continuous_const) ?_ y
  intro n z
  obtain ⟨J, hJ⟩ := ord p n
  let r := B.j p ∘ (B.tower p).retract ∘ (B.tower p).layer n
  have short : ∀ a b, dist (r a) (r b) ≤ dist a b := by
    intro a b
    simp only [r, Function.comp_apply, (B.iso p).dist_eq]
    exact ((B.tower p).contract _ _).trans_eq (((B.tower p).isometric n).dist_eq a b)
  exact layerBound G reg hg J (s p n) r hJ short hc hh le hu bn x hx bounds z

theorem intervalOfTower (T : ∀ (V : Type) [Fintype V], TraceBase (selfAdjoint A) V)
    (s : ∀ (V : Type) [Fintype V], regularity (T V))
    (ord : ∀ (V : Type) [Fintype V], Compatible (T V)) :
    IntervalCenter A := by
  intro V E _ _ _ _ G reg hg c h u hc hh le hu U _ bn x hx bounds p
  exact intervalAt (T V) (s V) (ord V) G reg hg hc hh le hu bn x hx bounds p

/-- As for the signed estimates, one tower for each finite cardinal suffices. -/
theorem intervalOfFiniteTower (T : ∀ m, TraceBase (selfAdjoint A) (Fin m))
    (s : ∀ m, regularity (T m)) (ord : ∀ m, Compatible (T m)) :
    IntervalCenter A := by
  intro V E _ _ _ _ G reg hg c h u hc hh le hu U _ bn x hx bounds p
  let e := Fintype.equivFin V
  letI : Nonempty (Fin (Fintype.card V)) := Nonempty.map e inferInstance
  have hg' : Gap (Ramanujan.rename G e) ℝ (16 * gap 16) := by
    intro z hz
    have a := hg (fun v => z (e v)) ((e.sum_comp z).trans hz)
    rw [e.sum_comp (fun w => ‖z w‖ ^ 2)] at a
    exact a
  have h' := intervalAt (T _) (s _) (ord _) (Ramanujan.rename G e)
    (Ramanujan.renameRegular G e reg) hg' hc hh le hu bn (x ∘ e.symm)
    ((e.symm.sum_comp x).trans hx) (fun i => bounds (e.symm i)) (p ∘ e.symm)
  rw [← e.sum_comp (fun i => (p ∘ e.symm) i ((x ∘ e.symm) i))] at h'
  simpa only [Center.variation, Ramanujan.rename, Function.comp_apply,
    Equiv.symm_apply_apply] using h'

theorem coneOfFiniteTower (T : ∀ m, TraceBase (selfAdjoint A) (Fin m))
    (s : ∀ m, regularity (T m)) (ord : ∀ m, Compatible (T m)) :
    ConeBound (Positive (A := A)) (247/40*load 16) :=
  Ports.cone (intervalOfFiniteTower T s ord)

theorem coneOfTower (T : ∀ (V : Type) [Fintype V], TraceBase (selfAdjoint A) V)
    (s : ∀ (V : Type) [Fintype V], regularity (T V))
    (ord : ∀ (V : Type) [Fintype V], Compatible (T V)) :
    ConeBound (Positive (A := A)) (247/40*load 16) :=
  Ports.cone (intervalOfTower T s ord)

theorem positiveBound (T : ∀ m, TraceBase (selfAdjoint A) (Fin m))
    (s : ∀ m, regularity (T m)) (ord : ∀ m, Compatible (T m)) :
    ConeBound (Positive (A := A)) (247/40*load 16) ∧ plusK A < 27.643314 := by
  have bound := coneOfFiniteTower T s ord
  have hl := load_pos (by norm_num : (2 : ℝ) < 16)
  exact ⟨bound, (best_le (by positivity) bound).trans_lt Ports.coneBudget⟩

end ConeStability.SkewTower
