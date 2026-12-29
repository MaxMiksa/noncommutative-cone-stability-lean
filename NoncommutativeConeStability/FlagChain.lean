import NoncommutativeConeStability.FlagSelection

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m r s : ℕ}

theorem sectorAnti {U W : Space m} (sub : U ≤ W) : sector r W ≤ sector r U :=
  fun _ hy => sector_iff.mpr (sub.trans (sector_iff.mp hy))

/-- The cross Gram matrix is constant, so one equation suffices to kill
the whole opposite span, even in odd ambient dimension. -/
theorem crossSector {L M : Finset (Signs m)} {b : ℂ}
    (crossing : ∀ x ∈ L, ∀ y ∈ M, star (sg x) ⬝ᵥ sg y = b)
    (size : r+1 < finrank ℂ (signSpan L) + finrank ℂ (signSpan M))
    {x y : Slice m r → ℂ} (hx : x ∈ sector r (signSpan L))
    (hy : y ∈ sector r (signSpan M)) : star x ⬝ᵥ y = 0 := by
  by_cases e : M.Nonempty
  · obtain ⟨t,ht⟩ := e
    let E := signSpan L ⊓ LinearMap.ker (testLin (sg t))
    apply separate (E := E) inf_le_left _ _ hx hy
    · intro u hu v hv
      have all : signSpan M ≤ LinearMap.ker (testLin u) := by
        apply signLe.mpr
        intro a ha
        have k : signSpan L ≤ LinearMap.ker (testLin (sg a) - testLin (sg t)) := by
          apply signLe.mpr
          intro l hl
          change star (sg a) ⬝ᵥ sg l - star (sg t) ⬝ᵥ sg l = 0
          rw [star_dotProduct (sg a) (sg l),star_dotProduct (sg t) (sg l),
            crossing l hl a ha,crossing l hl t ht,sub_self]
        have z : star (sg a) ⬝ᵥ u - star (sg t) ⬝ᵥ u = 0 := k hu.1
        have n : star (sg t) ⬝ᵥ u = 0 := hu.2
        exact orthReverse ((sub_eq_zero.mp z).trans n)
      exact all hv
    · have h := dropBound (signSpan L) (sg t)
      unfold E
      omega
  · apply separate (E := signSpan L) le_rfl _ (by omega) hx hy
    intro u _ v hv
    have z : signSpan M ≤ LinearMap.ker (testLin u) :=
      signLe.mpr fun a ha => (e ⟨a,ha⟩).elim
    exact z hv

theorem evalZero {A : Block m r} (w : Probe (Slice m r)) (h : A *ᵥ w.val = 0) :
    evalAt w.val A = 0 := by
  simp [evalAt,h]

theorem evalNested {A B : Block m r} {U W : Space m} (sub : U ≤ W)
    (a : OnSpace (sector r U) A) (b : OnSpace (sector r W) B)
    (w : Probe (Slice m r)) : evalAt w.val B ≤ evalAt w.val A := by
  have e : A * B = B := by
    apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    exact a.fixes _ (sectorAnti sub (b.image _))
  have z := (a.toProjector.diff b.toProjector e).pos
  have k : 0 ≤ evalAt w.val (A-B) :=
    div_nonneg (z.re_dotProduct_nonneg w.val) (sq_nonneg _)
  rwa [map_sub,sub_nonneg] at k

theorem chainOf [Nonempty (Slice m (s+s))] (hm : s+s+2 ≤ m)
    (h : Flat (@proj m (s+s)) (((s+s:ℕ):ℝ)/m) (s+s))
    {P : Set (Signs m)} {L : ℕ → Finset (Signs m)} (l : Prefix (s+s) P L)
    {q : ℕ → Block m (s+s)}
    (spec : ∀ i, OnSpace (sector (s+s) (signSpan (L (s+i)))) (q i)) :
    Chain (tests h) q := by
  letI : NeZero m := ⟨by omega⟩
  refine ⟨fun i _ _ => (spec i).toProjector.pos,
    fun i _ _ w => (spec i).toProjector.cap w,?_,?_⟩
  · intro j _ hj
    refine ⟨_,⟨L (s+j),l.size _ (by omega),rfl⟩,?_⟩
    intro w hw i _ hi
    apply evalFix w.property
    apply (spec i).fixes
    exact (sign_iff _ _).mpr (fun t ht => hw t (l.nested _ _ (by omega : s+i ≤ s+j)
      (by omega) ht))
  · intro j hj S hS
    obtain ⟨T,ht,rfl⟩ := hS
    let U := signSpan (L (s+(j+1)))
    have dim : T.card < finrank ℂ U :=
      lt_of_lt_of_le (by omega : T.card < s+(j+1)) (l.dim _ (by omega))
    obtain ⟨w,hw,a,_⟩ := avoidTwo hm T (by omega) U U dim dim
    refine ⟨w,hw,fun i hi hi' => evalZero w ((spec i).kills _ ?_)⟩
    intro y hy
    exact a y (sectorAnti (signMono (l.nested _ _ (by omega : s+(j+1) ≤ s+i)
      (by omega))) hy)

end ConeStability.Flag
