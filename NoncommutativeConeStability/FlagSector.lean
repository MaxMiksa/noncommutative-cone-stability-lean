import NoncommutativeConeStability.FlagProjection

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m r : ℕ}

theorem gradeExpand (x : Slice m r → ℂ) : Grade r (expandVec x) := by
  intro S T h
  by_contra ne
  simp [expandVec,ne] at h

theorem expand_add (x y : Slice m r → ℂ) : expandVec (x+y) = expandVec x + expandVec y := by
  ext S T
  by_cases h : S.card = r <;> simp [expandVec,h]

theorem expand_scale (a : ℂ) (x : Slice m r → ℂ) :
    expandVec (a • x) = a • expandVec x := by
  ext S T
  by_cases h : S.card = r <;> simp [expandVec,h]

def sector (r : ℕ) (U : Space m) : Submodule ℂ (Slice m r → ℂ) where
  carrier := {x | U ≤ occupied (expandVec x)}
  zero_mem' := by
    intro u _
    change raise u * expandVec (0 : Slice m r → ℂ) = 0
    have e : expandVec (0 : Slice m r → ℂ) = 0 := by ext; simp [expandVec]
    rw [e,mul_zero]
  add_mem' := by
    intro x y hx hy u hu
    have a : raise u * expandVec x = 0 := hx hu
    have b : raise u * expandVec y = 0 := hy hu
    change raise u * expandVec (x+y) = 0
    rw [expand_add,mul_add,a,b,zero_add]
  smul_mem' := by
    intro a x hx u hu
    have e : raise u * expandVec x = 0 := hx hu
    change raise u * expandVec (a • x) = 0
    rw [expand_scale,mul_smul_comm,e,smul_zero]

theorem sector_iff {U : Space m} {x : Slice m r → ℂ} :
    x ∈ sector r U ↔ U ≤ occupied (expandVec x) := Iff.rfl

theorem fixed_iff [NeZero m] (v : Signs m) (x : Slice m r → ℂ) :
    proj r v *ᵥ x = x ↔ sg v ∈ occupied (expandVec x) := by
  refine ⟨fun h => killed h,fun h => ?_⟩
  change Wedge.up v * expandVec x = 0 at h
  funext S
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [mulVec,dotProduct,proj_apply,mul_assoc,← mul_sum]
  have eq := restrict_sum v S (fun V => expandVec x V ∅)
  simp only [expand_at] at eq
  rw [eq,← mul_apply,joint_action v _ h,Matrix.smul_apply,smul_eq_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast hm.ne'),expand_at]

def signSpan (L : Finset (Signs m)) : Space m :=
  by classical exact Submodule.span ℂ (↑(L.image sg) : Set (V m))

theorem sign_iff [NeZero m] (L : Finset (Signs m)) (x : Slice m r → ℂ) :
    x ∈ sector r (signSpan L) ↔ ∀ t ∈ L, proj r t *ᵥ x = x := by
  classical
  rw [sector_iff,signSpan,Submodule.span_le]
  constructor
  · intro h t ht
    exact (fixed_iff t x).mpr (h (mem_image_of_mem _ ht))
  · intro h v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact (fixed_iff t x).mp (h t ht)

theorem separate {U W E : Space m} (sub : E ≤ U)
    (orth : ∀ u ∈ E, ∀ v ∈ W, star u ⬝ᵥ v = 0)
    (size : r < finrank ℂ E + finrank ℂ W)
    {x y : Slice m r → ℂ} (hx : x ∈ sector r U) (hy : y ∈ sector r W) :
    star x ⬝ᵥ y = 0 := by
  have e := orthProduct (gradeExpand x) (gradeExpand y) E W (sub.trans (sector_iff.mp hx))
    (sector_iff.mp hy) orth size
  have z : ((expandVec x)ᴴ * expandVec y) ∅ ∅ = 0 := by rw [e]; rfl
  rw [mul_apply,← Fintype.sum_subtype_add_sum_subtype (fun S : Index m => S.card = r)
    (fun S => (expandVec x)ᴴ ∅ S * expandVec y S ∅)] at z
  have t : ∑ S : {S : Index m // ¬ S.card = r}, (expandVec x)ᴴ ∅ S.val *
      expandVec y S.val ∅ = 0 := by
    apply sum_eq_zero
    intro S _
    simp [expandVec,S.property]
  rw [t,add_zero] at z
  simpa only [conjTranspose_apply,expand_at,dotProduct,Pi.star_apply] using z

theorem column {X : Full m} (g : Grade r X) (ne : X ≠ 0) :
    ∃ w : Probe (Slice m r), occupied X ≤ occupied (expandVec w.val) := by
  obtain ⟨S,T,h⟩ := nonzero_entry ne
  let w := fun U : Slice m r => X U.val T
  have nz : w ≠ 0 := fun e => h (congrFun e ⟨S,g S T h⟩)
  refine ⟨⟨w,nz⟩,fun u hu => ?_⟩
  change raise u * expandVec w = 0
  change raise u * X = 0 at hu
  have eq (R Q : Index m) : expandVec w R Q = X R T := by
    by_cases a : R.card = r
    · simp [expandVec,a,w]
    have b : X R T = 0 := by by_contra k; exact a (g R T k)
    simp [expandVec,a,b]
  ext R Q
  rw [mul_apply]
  simp only [eq,← mul_apply,hu,zero_apply]

set_option maxHeartbeats 800000 in
theorem inhabitedSector (U : Space m) (small : finrank ℂ U ≤ r) (hm : r ≤ m) :
    ∃ w : Probe (Slice m r), w.val ∈ sector r U := by
  classical
  let b := Module.finBasis ℂ U
  let L := univ.image (fun i => (b i).val)
  have size : L.card ≤ r := card_image_le.trans (by simpa using small)
  obtain ⟨X,ne,g,_,h⟩ := build r ⊤ (by simpa [V] using hm) ∅ (by simp) L size (by simp)
  obtain ⟨w,hw⟩ := column g ne
  refine ⟨w,sector_iff.mpr (le_trans ?_ hw)⟩
  intro u hu
  have t : Submodule.span ℂ (Set.range b) ≤ (occupied X).comap U.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact h _ (mem_image_of_mem _ (mem_univ i))
  rw [b.span_eq] at t
  have z : (⟨u,hu⟩ : U) ∈ (occupied X).comap U.subtype :=
    t (Submodule.mem_top)
  exact z

end ConeStability.Flag
