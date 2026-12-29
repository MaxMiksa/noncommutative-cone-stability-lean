import NoncommutativeConeStability.FlagChain

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {m s : ℕ} [Nonempty (Slice m (s+s))]

/-- The two chains are obtained from the paired sign families. At every
level the upper witness is constructed by avoiding a creation direction;
at the middle level two directions can be avoided simultaneously. -/
theorem paired (hs : 2 ≤ s) (hm : 4*(s+s) ≤ m)
    (h : Flat (@proj m (s+s)) (((s+s:ℕ):ℝ)/m) (s+s)) :
    ∃ q p, Pair (tests h) q p := by
  obtain ⟨P,Q,L,M,b,l,t,crossing⟩ := prefixes hm
  let U := fun i => signSpan (L (s+i))
  let W := fun i => signSpan (M (s+i))
  choose q a using fun i => projection (sector (s+s) (U i))
  choose p c using fun i => projection (sector (s+s) (W i))
  have bound : s+s+2 ≤ m := by omega
  have ud : s+1 ≤ finrank ℂ (U 1) := l.dim _ (by omega)
  have wd : s+1 ≤ finrank ℂ (W 1) := t.dim _ (by omega)
  have us (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ s) : U 1 ≤ U i :=
    signMono (l.nested _ _ (by omega) (by omega))
  have ws (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ s) : W 1 ≤ W i :=
    signMono (t.nested _ _ (by omega) (by omega))
  have gram (v : Signs m) (hv : v ∈ L (s+1)) (w : Signs m) (hw : w ∈ M (s+1)) :
      star (sg v) ⬝ᵥ sg w = b :=
    crossing v (l.scope _ (by omega) v hv) w (t.scope _ (by omega) w hw)
  have orth : q 1 * p 1 = 0 := by
    apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,zero_mulVec]
    apply (a 1).kills
    intro y hy
    exact crossSector gram (by change s+s+1 < finrank ℂ (U 1) + finrank ℂ (W 1); omega)
      hy ((c 1).image _)
  refine ⟨q,p,chainOf bound h l a,chainOf bound h t c,?_,?_⟩
  · intro w
    have tot := ((a 1).toProjector.combine (c 1).toProjector orth).cap w
    rw [map_add] at tot
    refine ⟨evalAt w.val (q 1),div_nonneg ((a 1).toProjector.pos.re_dotProduct_nonneg w.val)
      (sq_nonneg _),(a 1).toProjector.cap w,?_⟩
    intro i hi hj
    exact ⟨evalNested (us i hi hj) (a 1) (a i) w,
      (evalNested (ws i hi hj) (c 1) (c i) w).trans (by linarith only [tot])⟩
  · intro S hS
    obtain ⟨T,ht,rfl⟩ := hS
    obtain ⟨w,hw,x,y⟩ := avoidTwo bound T (by omega) (U 1) (W 1) (by omega) (by omega)
    refine ⟨w,hw,fun i hi hj => ?_⟩
    exact ⟨evalZero w ((a i).kills _ (fun z hz => x z (sectorAnti (us i hi hj) hz))),
      evalZero w ((c i).kills _ (fun z hz => y z (sectorAnti (ws i hi hj) hz)))⟩

end ConeStability.Flag
