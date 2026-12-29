import NoncommutativeConeStability.CutGeometry
import NoncommutativeConeStability.FlagAvoid

noncomputable section
namespace ConeStability.Flag
open Matrix Wedge Finset Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m s r : ℕ}

variable [Nonempty (Slice m (s+s))]

set_option maxHeartbeats 900000 in
theorem positiveSplit (hs : 2 ≤ s) (hm : 4*(s+s) ≤ m)
    (h : Flat (@proj m (s+s)) (((s+s:ℕ):ℝ)/m) (s+s)) :
    ∃ (v : Signs m) (y z : Block m (s+s)), y+z = proj (s+s) v ∧
      Cut (tests h) y ∧ Cut (tests h) z := by
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq (s := (univ : Index m)) (n := s+1)
    (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (s := (univ : Index m) \ A) (n := s+s-1)
    (by rw [card_sdiff ha,card_univ,Fintype.card_fin]; omega)
  have dis : Disjoint A B := disjoint_left.mpr (fun _ i j => (mem_sdiff.mp (hb j)).2 i)
  let v : Signs m := fun _ => false
  let D := axes A ⊓ LinearMap.ker (testLin (sg v))
  have dim : s ≤ finrank ℂ D := by
    have e := dropBound (axes A) (sg v)
    rw [axes_dim,ca] at e
    unfold D
    omega
  obtain ⟨f,li,sub⟩ := chooseAxes D dim
  let E := Submodule.span ℂ (Set.range f)
  have es : finrank ℂ E = s := (finrank_span_eq_card li).trans (Fintype.card_fin s)
  have ed : E ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sub i
  have ea : E ≤ axes A := ed.trans inf_le_left
  have orth : E ≤ LinearMap.ker (testLin (sg v)) := ed.trans inf_le_right
  have large := extendLarger (by omega : 0 < m) orth
  rw [es] at large
  obtain ⟨Y,g⟩ := projection (sector (s+s) (extendSpace E v))
  have pv : Projector (proj (s+s) v) := ⟨proj_adj _ _,proj_idem (by omega) _ _⟩
  have card (C : Index m) (k : C.card+1 ≤ s+s) : (directions v C).card ≤ s+s :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans k)
  refine ⟨v,Y,proj (s+s) v - Y,add_sub_cancel _ _,⟨g.pos,?_,?_⟩,
    ⟨(pv.diff g.toProjector (nested g)).pos,?_,?_⟩⟩
  · rintro _ ⟨L,hl,rfl⟩
    obtain ⟨w,hw,a,_⟩ := avoidTwo (r := s+s) (by omega) L (by omega)
      _ _ (hl.trans_lt large) (hl.trans_lt large)
    exact ⟨w,hw,vanishEval (g.kills _ a)⟩
  · exact ⟨_,⟨directions v A,card A (by omega),rfl⟩,topLeft ea g⟩
  · rintro _ ⟨L,hl,rfl⟩
    obtain ⟨w,hw,a⟩ := hit (by omega) L hl es orth g
    exact ⟨w,hw,vanishEval a⟩
  · exact ⟨_,⟨directions v B,card B (by omega),rfl⟩,topRight ea dis (by omega) g⟩

end ConeStability.Flag
