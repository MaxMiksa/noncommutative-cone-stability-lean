import NoncommutativeConeStability.FlagCore
import NoncommutativeConeStability.Probe
import NoncommutativeConeStability.Trees

noncomputable section
namespace ConeStability.Flag
open Wedge Matrix Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]

abbrev Probe (J : Type) := {x : J → ℂ // x ≠ 0}

section Order
local instance unital : CStarAlgebra (Matrix J J ℂ) where
  norm_mul_self_le := CStarRing.norm_mul_self_le
local instance order : PartialOrder (Matrix J J ℂ) :=
  CStarAlgebra.spectralOrder (Matrix J J ℂ)
local instance ordered : StarOrderedRing (Matrix J J ℂ) :=
  CStarAlgebra.spectralOrderedRing (Matrix J J ℂ)

private theorem positive (M : Matrix J J ℂ) : 0 ≤ M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_eq_transpose_mul_self]
  constructor
  · intro h
    refine ⟨CFC.sqrt M,?_⟩
    change M = star (CFC.sqrt M) * CFC.sqrt M
    rw [(IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq,CFC.sqrt_mul_sqrt_self _ h]
  · rintro ⟨y,hy⟩
    rw [hy]
    exact star_mul_self_nonneg y

theorem norming [Nonempty J] {M : Matrix J J ℂ} {t : ℝ} (hp : M.PosSemidef)
    (h : ∀ x : Probe J, evalAt x.val M ≤ t) : ‖M‖ ≤ t := by
  obtain ⟨i⟩ := ‹Nonempty J›
  let y : Probe J := ⟨Pi.single i 1,by intro e; simpa using congrFun e i⟩
  have ht : 0 ≤ t := le_trans (div_nonneg (hp.re_dotProduct_nonneg y.val) (sq_nonneg _)) (h y)
  apply (CStarAlgebra.norm_le_iff_le_algebraMap M ht ((positive M).mpr hp)).mpr
  rw [Algebra.algebraMap_eq_smul_one,← sub_nonneg,positive]
  let B := t • (1 : Matrix J J ℂ) - M
  have hb : B.IsHermitian := by
    simp only [B,IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,
      conjTranspose_one,hp.isHermitian.eq]
  refine ⟨hb,fun v => Complex.nonneg_iff.mpr ⟨?_,?_⟩⟩
  · by_cases hv : v = 0
    · simp [hv]
    have z : 0 ≤ evalAt v B := by
      unfold B
      rw [map_sub,map_smul,smul_eq_mul,evalFix hv (one_mulVec v),mul_one]
      exact sub_nonneg.mpr (h ⟨v,hv⟩)
    let u := (EuclideanSpace.equiv J ℂ).symm v
    have hu : u ≠ 0 := fun e => hv (congrArg (EuclideanSpace.equiv J ℂ) e)
    change 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re / ‖u‖^2 at z
    simpa only [zero_mul] using (le_div_iff₀ (by positivity : 0 < ‖u‖^2)).mp z
  · have e := star_dotProduct v (B *ᵥ v)
    rw [star_mulVec,hb.eq,← dotProduct_mulVec] at e
    have hi := congrArg Complex.im e
    rw [Complex.star_def,Complex.conj_im] at hi
    change 0 = (star v ⬝ᵥ (B *ᵥ v)).im
    linarith

end Order

variable {P : I → Matrix J J ℂ} {p : ℝ} {r : ℕ}

def joint (P : I → Matrix J J ℂ) (L : Finset I) : Set (Probe J) :=
  {x | ∀ i ∈ L, P i *ᵥ x.val = x.val}

def families (P : I → Matrix J J ℂ) (j : ℕ) : Set (Set (Probe J)) :=
  {S | ∃ L : Finset I, L.card ≤ j ∧ joint P L = S}

def floors (P : I → Matrix J J ℂ) (A : Matrix J J ℂ) (j : ℕ) : Set ℝ :=
  {t | ∃ S ∈ families P j, ∀ w ∈ S, t ≤ evalAt w.val A}

theorem floorBound (h : Flat P p r) {j : ℕ} (hj : j ≤ r) (A : Matrix J J ℂ) :
    ∀ t ∈ floors P A j, t ≤ ‖A‖ := by
  rintro t ⟨S,⟨L,hl,rfl⟩,b⟩
  obtain ⟨x,hx,fx⟩ := h.meets L (hl.trans hj)
  exact (b ⟨x,hx⟩ fx).trans ((le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]; exact evalNorm hx A))

omit [DecidableEq J] [Fintype I] in
theorem floorZero {A : Matrix J J ℂ} (hp : A.PosSemidef) (j : ℕ) :
    0 ∈ floors P A j :=
  ⟨_,⟨∅,by simp,rfl⟩,fun w _ => div_nonneg (hp.re_dotProduct_nonneg w.val) (sq_nonneg _)⟩

def tests [Nonempty J] (h : Flat P p r) : Tests (Matrix J J ℂ) (Probe J) r where
  pos A := A.PosSemidef
  zero := PosSemidef.zero
  add := fun ha hb => ha.add hb
  scale := fun ht hx => positiveScale hx ht
  ev w := evalAt w.val
  nn := fun hp w => div_nonneg (hp.re_dotProduct_nonneg w.val) (sq_nonneg _)
  bound := fun {A} _ w => (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]; exact evalNorm w.property A)
  norm := fun hp h => norming hp h
  family := families P
  stat A j := sSup (floors P A j)
  lower := fun {A j t S} _ _ hj hs e => le_csSup ⟨_,floorBound h hj A⟩ ⟨S,hs,e⟩
  upper := by
    intro A j t hp _ hj u
    apply csSup_le ⟨_,floorZero hp j⟩
    rintro z ⟨S,hS,b⟩
    obtain ⟨w,hw,e⟩ := u S hS
    exact (b w hw).trans e
  range := fun {A} hp j _ hj => ⟨le_csSup ⟨_,floorBound h hj A⟩ (floorZero hp j),
    csSup_le ⟨_,floorZero hp j⟩ (floorBound h hj A)⟩
  mono := by
    intro A i j hp _ hij hj
    apply csSup_le ⟨_,floorZero hp i⟩
    rintro t ⟨S,⟨L,hl,e⟩,b⟩
    exact le_csSup ⟨_,floorBound h hj A⟩ ⟨S,⟨L,hl.trans hij,e⟩,b⟩

end ConeStability.Flag
