import NoncommutativeConeStability.FlagComplex
import NoncommutativeConeStability.FlagGeometry

noncomputable section
namespace ConeStability.Flag
open Matrix Wedge Finset Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m n : ℕ}

abbrev V (m : ℕ) := Fin m → ℂ
abbrev Space (m : ℕ) := Submodule ℂ (V m)

def raise (u : V m) : Full m := ∑ i, u i • create i

theorem swap (u v : V m) : raise u * raise v = -(raise v * raise u) := by
  unfold raise
  rw [sum_mul,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,mul_sum,sum_mul,Finset.smul_sum,Finset.smul_sum,
    ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [mul_smul_comm,smul_mul_assoc,anti i j,smul_neg,smul_neg]

theorem square (u : V m) : raise u * raise u = 0 := by
  ext S T
  have e := congrArg (fun A : Full m => A S T) (swap u u)
  dsimp only [neg_apply] at e
  have t : (2:ℂ)*(raise u * raise u) S T = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

theorem car (u v : V m) :
    (raise u)ᴴ * raise v + raise v * (raise u)ᴴ = (star u ⬝ᵥ v) • (1 : Full m) := by
  rw [raise,conjTranspose_sum,sum_mul,mul_sum,← sum_add_distrib,dotProduct,Finset.sum_smul]
  apply sum_congr rfl
  intro i _
  rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,← smul_add,← smul_smul]
  congr 1
  rw [raise,mul_sum,sum_mul,← sum_add_distrib]
  simp only [smul_mul_assoc,mul_smul_comm,← smul_add,mixed,smul_ite,smul_zero,sum_ite_eq,
    mem_univ,if_true]

theorem vanish {u v : V m} (h : star u ⬝ᵥ v = 0) :
    (raise u)ᴴ * raise v = -(raise v * (raise u)ᴴ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [car,h,zero_smul]

def occupied (X : Full m) : Space m where
  carrier := {u | raise u * X = 0}
  zero_mem' := by simp [raise]
  add_mem' := by
    intro u v hu hv
    change raise u * X = 0 at hu
    change raise v * X = 0 at hv
    change raise (u+v) * X = 0
    simp only [raise,Pi.add_apply,add_smul,sum_add_distrib,add_mul] at *
    rw [hu,hv,zero_add]
  smul_mem' := by
    intro t u hu
    change raise u * X = 0 at hu
    change raise (t • u) * X = 0
    simp only [raise,Pi.smul_apply,smul_eq_mul,MulAction.mul_smul,← Finset.smul_sum,smul_mul_assoc] at *
    rw [hu,smul_zero]

theorem raised {X : Full m} (g : Grade n X) (u : V m) : Grade (n+1) (raise u * X) := by
  intro S T ne
  by_contra k
  apply ne
  rw [raise,sum_mul,Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc,Matrix.smul_apply]
  have e : (create i * X) S T = 0 := by
    by_contra h
    exact k (g.create_mul i S T h)
  rw [e,smul_zero]

theorem lowered {X : Full m} (g : Grade n X) (u : V m) {S T}
    (ne : ((raise u)ᴴ * X) S T ≠ 0) : S.card+1 = n := by
  by_contra k
  apply ne
  rw [raise,conjTranspose_sum,sum_mul,Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [conjTranspose_smul,smul_mul_assoc,Matrix.smul_apply,adj_mul]
  split
  · next hi =>
      rw [smul_zero]
  · next hi =>
      have e : X (insert i S) T = 0 := by
        by_contra h
        exact k ((card_insert_of_not_mem hi).symm.trans (g _ _ h))
      rw [e,mul_zero,smul_zero]

theorem recover {X : Full m} {u : V m} (h : u ∈ occupied X) :
    raise u * ((raise u)ᴴ * X) = (star u ⬝ᵥ u) • X := by
  have e := congrArg (fun M : Full m => M * X) (car u u)
  change raise u * X = 0 at h
  simpa only [add_mul,mul_assoc,h,mul_zero,zero_add,smul_mul_assoc,one_mul] using e

theorem selfNe {u : V m} (hu : u ≠ 0) : star u ⬝ᵥ u ≠ 0 := by
  intro e
  have z := normed hu
  rw [normal,star_smul,smul_dotProduct,dotProduct_smul,e,smul_zero,smul_zero] at z
  exact zero_ne_one z

theorem dropAxis {X : Full m} (g : Grade n X) (ne : X ≠ 0) {u : V m}
    (h : u ∈ occupied X) (hu : u ≠ 0) :
    (raise u)ᴴ * X ≠ 0 ∧ 0 < n ∧ Grade (n-1) ((raise u)ᴴ * X) := by
  have a : (raise u)ᴴ * X ≠ 0 := by
    intro e
    have t := recover h
    rw [e,mul_zero] at t
    exact smul_ne_zero (selfNe hu) ne t.symm
  obtain ⟨S,T,hst⟩ := nonzero_entry a
  have := lowered g u hst
  refine ⟨a,by omega,fun P Q hp => ?_⟩
  have := lowered g u hp
  omega

def testLin (u : V m) : V m →ₗ[ℂ] ℂ where
  toFun v := star u ⬝ᵥ v
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem dropBound (U : Space m) (u : V m) :
    finrank ℂ U ≤ finrank ℂ (U ⊓ LinearMap.ker (testLin u) : Space m) + 1 := by
  have k := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker (testLin u))
  have l := (testLin u).finrank_range_add_finrank_ker
  have a := (LinearMap.range (testLin u)).finrank_le
  have b := (U ⊔ LinearMap.ker (testLin u) : Space m).finrank_le
  rw [finrank_self] at a
  omega

theorem occupiedBound {n : ℕ} {X : Full m} (g : Grade n X) (ne : X ≠ 0)
    (U : Space m) (h : U ≤ occupied X) : finrank ℂ U ≤ n := by
  by_cases e : U = ⊥
  · subst U
    rw [finrank_bot]
    omega
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  obtain ⟨a,b,c⟩ := dropAxis g ne (h hu) nu
  have sub : U ⊓ LinearMap.ker (testLin u) ≤ occupied ((raise u)ᴴ * X) := by
    intro v hv
    have k : raise v * X = 0 := h hv.1
    have z : star u ⬝ᵥ v = 0 := hv.2
    change raise v * ((raise u)ᴴ * X) = 0
    rw [← mul_assoc,← neg_neg (raise v * _),← vanish z,neg_mul,mul_assoc,k,mul_zero,neg_zero]
  have t := occupiedBound c a _ sub
  have := dropBound U u
  omega
termination_by n
decreasing_by omega

end ConeStability.Flag
