import NoncommutativeConeStability.CutAction
import NoncommutativeConeStability.FlagSector

noncomputable section
namespace ConeStability.Flag
open Matrix Wedge Finset Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m s r : ℕ}

theorem nested [NeZero m] {v : Signs m} {E : Space m} {Y : Block m r}
    (h : OnSpace (sector r (extendSpace E v)) Y) : proj r v * Y = Y := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  exact (fixed_iff _ _).mpr ((sector_iff.mp (h.image _)) (show sg v ∈ extendSpace E v from
    (le_sup_right : Submodule.span ℂ {sg v} ≤ extendSpace E v) (Submodule.mem_span_singleton_self _)))

theorem hit [NeZero m] (hm : s+s ≤ m) (L : Finset (Signs m)) (hl : L.card ≤ s)
    {v : Signs m} {E : Space m} {Y : Block m (s+s)}
    (dim : finrank ℂ E = s) (orth : E ≤ LinearMap.ker (testLin (sg v)))
    (h : OnSpace (sector (s+s) (extendSpace E v)) Y) :
    ∃ w ∈ joint (proj (s+s)) L, (proj (s+s) v - Y) *ᵥ w.val = 0 := by
  classical
  have k : finrank ℂ (signSpan L) ≤ s := by
    unfold signSpan
    exact (finrank_span_finset_le_card _).trans (card_image_le.trans hl)
  have b := Submodule.finrank_sup_add_finrank_inf_eq E (signSpan L)
  obtain ⟨w,hw⟩ := inhabitedSector (E ⊔ signSpan L) (by omega : _ ≤ s+s) hm
  have e := sector_iff.mp hw
  refine ⟨w,(sign_iff L _).mp (sector_iff.mpr (le_sup_right.trans e)),?_⟩
  have z := h.fixes _ (sector_iff.mpr (retained orth (le_sup_left.trans e)))
  have a := congrArg Matrix.conjTranspose (nested h)
  rw [conjTranspose_mul,proj_adj,h.adj] at a
  rw [mulVec_mulVec,a] at z
  rw [sub_mulVec,z,sub_self]

theorem topLeft {A : Index m} {v : Signs m} {E : Space m} {Y : Block m r}
    (sub : E ≤ axes A) (h : OnSpace (sector r (extendSpace E v)) Y)
    (x : Probe (Slice m r)) (hx : x ∈ joint (proj r) (directions v A)) :
    evalAt x.val Y = 1 := by
  apply evalFix x.property
  apply h.fixes
  apply sector_iff.mpr
  refine sup_le (sub.trans (axes_le hx)) (Submodule.span_le.mpr ?_)
  intro u hu
  have e : u = sg v := hu
  subst u
  exact killed (hx v (mem_insert_self _ _))

theorem topRight {A B : Index m} {v : Signs m} {E : Space m} {Y : Block m r}
    (sub : E ≤ axes A) (dis : Disjoint A B) (size : r < finrank ℂ E + B.card)
    (h : OnSpace (sector r (extendSpace E v)) Y)
    (x : Probe (Slice m r)) (hx : x ∈ joint (proj r) (directions v B)) :
    evalAt x.val (proj r v-Y) = 1 := by
  have e := h.kills x.val (fun y hy =>
    separate (show E ≤ extendSpace E v from le_sup_left) (W := axes B)
      (fun _ hu _ hv => axes_orth dis (sub hu) hv)
      (by rw [axes_dim]; exact size) hy (sector_iff.mpr (axes_le hx)))
  apply evalFix x.property
  rw [sub_mulVec,e,sub_zero,hx v (mem_insert_self _ _)]

end ConeStability.Flag
