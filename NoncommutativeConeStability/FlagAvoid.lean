import NoncommutativeConeStability.FlagSector

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m r : ℕ}

theorem orthReverse {u v : V m} (h : star u ⬝ᵥ v = 0) : star v ⬝ᵥ u = 0 := by
  rw [star_dotProduct,h,star_zero]

theorem axisAgainst (L : Finset (Signs m)) (U : Space m)
    (hu : L.card < finrank ℂ U) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ i ∈ L, star u ⬝ᵥ sg i = 0 := by
  let f : U →ₗ[ℂ] (L → ℂ) :=
    LinearMap.pi fun i => (testLin (sg i.val)).comp U.subtype
  have hk : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_pi] using hu
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨a.val,a.property,fun e => na (Subtype.ext e),fun i hi => orthReverse ?_⟩
  exact congrFun (LinearMap.mem_ker.mp ha) ⟨i,hi⟩

theorem emptyOrth {X Y : Full m} {u : V m} (h : u ∈ occupied X)
    (ne : u ≠ 0) (clear : (raise u)ᴴ * Y = 0) : Xᴴ * Y = 0 := by
  have e : (raise u * ((raise u)ᴴ * X))ᴴ * Y = 0 := by
    rw [conjTranspose_mul,mul_assoc,clear,mul_zero]
  rw [recover h,conjTranspose_smul,smul_mul_assoc] at e
  exact (smul_eq_zero.mp e).resolve_left (star_ne_zero.mpr (selfNe ne))

theorem clearColumn {X : Full m} (g : Grade r X) (ne : X ≠ 0) :
    ∃ w : Probe (Slice m r), ∀ M : Full m, M * X = 0 → M * expandVec w.val = 0 := by
  obtain ⟨S,T,h⟩ := nonzero_entry ne
  let w := fun U : Slice m r => X U.val T
  have nz : w ≠ 0 := fun e => h (congrFun e ⟨S,g S T h⟩)
  refine ⟨⟨w,nz⟩,fun M hu => ?_⟩
  change M * expandVec w = 0
  have eq (R Q : Index m) : expandVec w R Q = X R T := by
    by_cases a : R.card = r
    · simp [expandVec,a,w]
    have b : X R T = 0 := by by_contra k; exact a (g R T k)
    simp [expandVec,a,b]
  ext R Q
  rw [mul_apply]
  simp only [eq,← mul_apply,hu,zero_apply]

theorem dotZero {x y : Slice m r → ℂ} (e : (expandVec x)ᴴ * expandVec y = 0) :
    star x ⬝ᵥ y = 0 := by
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

theorem avoidTwo (hm : r+2 ≤ m) (L : Finset (Signs m)) (hl : L.card ≤ r)
    (U W : Space m) (hu : L.card < finrank ℂ U) (hw : L.card < finrank ℂ W) :
    ∃ w ∈ joint (@proj m r) L, (∀ y ∈ sector r U, star y ⬝ᵥ w.val = 0) ∧
      (∀ y ∈ sector r W, star y ⬝ᵥ w.val = 0) := by
  classical
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨u,mu,nu,au⟩ := axisAgainst L U hu
  obtain ⟨v,mv,nv,av⟩ := axisAgainst L W hw
  let D := LinearMap.ker (testLin u) ⊓ LinearMap.ker (testLin v)
  have dim : r ≤ finrank ℂ D := by
    have a := dropBound ⊤ u
    rw [top_inf_eq,finrank_top,show finrank ℂ (V m) = m by simp [V]] at a
    have b := dropBound (LinearMap.ker (testLin u)) v
    unfold D
    omega
  have good : ∀ t ∈ D, ∀ z ∈ ({u,v} : Set (V m)), star z ⬝ᵥ t = 0 := by
    intro t ht z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ht.1
    · exact ht.2
  have ok : ∀ t ∈ L.image sg, ∀ z ∈ ({u,v} : Set (V m)), star z ⬝ᵥ t = 0 := by
    intro t ht z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact au i hi
    · exact av i hi
  obtain ⟨X,nx,g,cl,inc⟩ := build r D dim _ good _ (card_image_le.trans hl) ok
  obtain ⟨w,hw⟩ := clearColumn g nx
  refine ⟨w,fun i hi => (fixed_iff _ _).mpr (hw _ (inc _ (mem_image_of_mem _ hi))),
    fun y hy => dotZero (emptyOrth ((sector_iff.mp hy) mu) nu (hw _ (cl u (by simp)))),
    fun y hy => dotZero (emptyOrth ((sector_iff.mp hy) mv) nv (hw _ (cl v (by simp))))⟩

end ConeStability.Flag
