import NoncommutativeConeStability.FlagAxes

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m r : ℕ}

/-- Every lower test escapes any family of fewer than m-r+1 linear constraints. -/
theorem escape {K : Type} [Fintype K] (hm : r ≤ m)
    (L : Finset (Signs m)) (hl : L.card < r)
    (f : (Slice m r → ℂ) →ₗ[ℂ] (K → ℂ)) (small : Fintype.card K < m-r+1) :
    ∃ w ∈ joint (@proj m r) L, f w.val = 0 := by
  classical
  obtain ⟨X,hx,hg,hL⟩ := Wedge.joint L (r := r-1) (by omega) (by omega)
  obtain ⟨S,T,ne⟩ := nonzero_entry hx
  have cs := hg S T ne
  let U := (univ : Index m) \ S
  have outside (i : U) := (mem_sdiff.mp i.property).2
  let y : U → Slice m r → ℂ := fun i V => (create i.val * X) V.val T
  have fixed (i : U) (s : Signs m) (hs : s ∈ L) : proj r s *ᵥ y i = y i := by
    have z : Wedge.up s * (create i.val * X) = 0 := by
      rw [← mul_assoc,up_anti,neg_mul,mul_assoc,hL s hs,mul_zero,neg_zero]
    funext V
    simp only [mulVec,dotProduct,proj_apply,y,mul_assoc,← mul_sum]
    rw [restrict_sum s V (fun W => (create i.val * X) W T),← mul_apply,
      joint_action s _ z,Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀
      (by exact_mod_cast (show m ≠ 0 by omega))]
  let b : (U → ℂ) →ₗ[ℂ] (Slice m r → ℂ) :=
    { toFun := fun a => ∑ i, a i • y i
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,smul_smul] }
  have hk : LinearMap.ker (f.comp b) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe]
    unfold U
    rw [card_sdiff (subset_univ _),
      card_univ,Fintype.card_fin,cs]
    omega
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have nz : b a ≠ 0 := by
    intro e
    apply na
    funext i
    let V : Slice m r := ⟨insert i.val S,by rw [card_insert_of_not_mem (outside i),cs]; omega⟩
    have z := congrFun e V
    change (∑ j, a j • y j) V = 0 at z
    rw [Finset.sum_apply,sum_eq_single i] at z
    · simp only [Pi.smul_apply,smul_eq_mul,y,V,create_mul,if_pos (mem_insert_self _ _),
        erase_insert (outside i)] at z
      exact (mul_eq_zero.mp z).resolve_right (mul_ne_zero (by simp [parity]) ne)
    · intro j _ hj
      have k : j.val ∉ insert i.val S := by
        simp [outside j,show j.val ≠ i.val from fun h => hj (Subtype.ext h)]
      simp [y,V,create_mul,k]
    · simp
  refine ⟨⟨b a,nz⟩,?_,LinearMap.mem_ker.mp ha⟩
  intro s hs
  change proj r s *ᵥ (∑ i, a i • y i) = ∑ i, a i • y i
  change (proj r s).mulVecLin (∑ i, a i • y i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (a i • ·) (fixed i s hs)

end ConeStability.Flag
