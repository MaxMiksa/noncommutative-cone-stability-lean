import NoncommutativeConeStability.FlagRankOne

noncomputable section
namespace ConeStability.Flag
open Matrix Finset
variable {J : Type} [Fintype J] {n : ℕ}

structure RealBasis (x : Fin n → J → ℂ) : Prop where
  real : ∀ i, star (x i) = x i
  unit : ∀ i, star (x i) ⬝ᵥ x i = 1
  orth : ∀ i j, i ≠ j → star (x i) ⬝ᵥ x j = 0

theorem newAxis {x : Fin n → J → ℂ} (h : RealBasis x) (d : n < Fintype.card J) :
    ∃ y : J → ℂ, y ≠ 0 ∧ star y = y ∧ ∀ i, x i ⬝ᵥ y = 0 := by
  let M := Matrix.of x
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_pi] using d
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have e (i : Fin n) : x i ⬝ᵥ v = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  have g (i : Fin n) : x i ⬝ᵥ star v = 0 := by
    have t := congrArg star (e i)
    rw [← h.real i,← star_dotProduct,star_zero] at t
    simpa [h.real,dotProduct_comm] using t
  by_cases a : v + star v = 0
  · have z : star v = -v := eq_neg_of_add_eq_zero_right a
    refine ⟨Complex.I • v,smul_ne_zero Complex.I_ne_zero hn,?_,fun i => ?_⟩
    · rw [star_smul,z,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
    · rw [dotProduct_smul,e,smul_zero]
  · exact ⟨_,a,by rw [star_add,star_star,add_comm],fun i => by rw [dotProduct_add,e,g,zero_add]⟩

theorem enlarge {x : Fin n → J → ℂ} (h : RealBasis x) (d : n < Fintype.card J) :
    ∃ z : Fin (n+1) → J → ℂ, RealBasis z ∧ ∀ i, z i.succ = x i := by
  obtain ⟨v,hv,rv,ev⟩ := newAxis h d
  let z : Fin (n+1) → J → ℂ := Fin.cons (normal v) x
  have a (i : Fin n) : star (x i) ⬝ᵥ normal v = 0 := by
    rw [h.real,normal,dotProduct_smul,ev,smul_zero]
  refine ⟨z,⟨?_,?_,?_⟩,fun i => by simp [z]⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact normalReal rv
    | succ i => simpa [z] using h.real i
  · intro i
    cases i using Fin.cases with
    | zero => exact normed hv
    | succ i => simpa [z] using h.unit i
  · intro i j ne
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => contradiction
      | succ j =>
        have t := a j
        rw [h.real] at t
        simpa [z,normalReal rv,dotProduct_comm] using t
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa [z] using a i
      | succ j => simpa [z] using h.orth i j (fun e => ne (congrArg Fin.succ e))

theorem six (x : Bool → Probe J) (real : ∀ i, star (x i).val = (x i).val)
    (orth : star (x true).val ⬝ᵥ (x false).val = 0) (d : 6 ≤ Fintype.card J) :
    ∃ y : Fin 6 → J → ℂ, RealBasis y ∧ y 4 = normal (x true).val ∧
      y 5 = normal (x false).val := by
  let u : Fin 2 → J → ℂ := ![normal (x true).val,normal (x false).val]
  have e : star (x false).val ⬝ᵥ (x true).val = 0 := by
    rw [real,dotProduct_comm,← real true]
    exact orth
  have b : RealBasis u := by
    constructor
    · intro i
      fin_cases i
      · exact normalReal (real true)
      · exact normalReal (real false)
    · intro i
      fin_cases i
      · exact normed (x true).property
      · exact normed (x false).property
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first | contradiction |
        simp [u,normal,star_smul,smul_dotProduct,dotProduct_smul,orth,e]
  obtain ⟨v,bv,hv⟩ := enlarge b (by omega)
  obtain ⟨w,bw,hw⟩ := enlarge bv (by omega)
  obtain ⟨t,bt,ht⟩ := enlarge bw (by omega)
  obtain ⟨y,byy,hy⟩ := enlarge bt (by omega)
  refine ⟨y,byy,?_,?_⟩
  · exact (hy 3).trans ((ht 2).trans ((hw 1).trans (hv 0)))
  · exact (hy 4).trans ((ht 3).trans ((hw 2).trans (hv 1)))

end ConeStability.Flag
