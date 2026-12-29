import NoncommutativeConeStability.FlagProjection

noncomputable section
namespace ConeStability.Flag
open Matrix Wedge Finset Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m s r : ℕ}

def axes (A : Index m) : Space m :=
  Submodule.span ℂ (Set.range fun i : ↥A => (Pi.single i.val 1 : V m))

theorem axes_dim (A : Index m) : finrank ℂ (axes A) = A.card := by
  have h := (Pi.linearIndependent_single_one (Fin m) ℂ).comp
    (fun i : ↥A => i.val) Subtype.val_injective
  unfold axes
  exact (finrank_span_eq_card h).trans (Fintype.card_coe A)

theorem axes_le {A : Index m} {v : Signs m} {x : Slice m r → ℂ}
    (h : ∀ i ∈ directions v A, proj r i *ᵥ x = x) : axes A ≤ occupied (expandVec x) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e := killCoordinate (killed (h v (mem_insert_self _ _)))
    (killed (h (toggle i.val v) (mem_insert_of_mem (mem_image_of_mem _ i.property))))
  change raise (Pi.single i.val 1) * expandVec x = 0
  simpa [raise,Pi.single_apply] using e

theorem axes_zero {A : Index m} {x : V m} (hx : x ∈ axes A) {i : Fin m}
    (h : i ∉ A) : x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j,rfl⟩
    have a : i ≠ j.val := fun e => h (e.symm ▸ j.property)
    simp [Pi.single_apply,a]
  | zero => rfl
  | add x y _ _ h k => simp [h,k]
  | smul a x _ h => simp [h]

theorem axes_orth {A B : Index m} (dis : Disjoint A B) {x y : V m}
    (hx : x ∈ axes A) (hy : y ∈ axes B) : star x ⬝ᵥ y = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases a : i ∈ A
  · rw [axes_zero hy (disjoint_left.mp dis a),mul_zero]
  simp [axes_zero hx a]

theorem chooseAxes (D : Space m) (hs : s ≤ finrank ℂ D) :
    ∃ f : Fin s → V m, LinearIndependent ℂ f ∧ ∀ i, f i ∈ D := by
  let b := finBasis ℂ D
  let e := Fin.castLE hs
  refine ⟨fun i => b (e i),?_,fun i => (b (e i)).property⟩
  exact (b.linearIndependent.comp e (Fin.castLE_injective hs)).map' D.subtype
    (LinearMap.ker_eq_bot.mpr D.subtype_injective)

def extendSpace (E : Space m) (v : Signs m) := E ⊔ Submodule.span ℂ {sg v}

theorem extendLarger (hm : 0 < m) {E : Space m} {v : Signs m}
    (e : E ≤ LinearMap.ker (testLin (sg v))) :
    finrank ℂ E < finrank ℂ (extendSpace E v) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne le_sup_left ?_
  intro be
  have bad := be.ge
  have sv : sg v ∈ E := bad (show sg v ∈ extendSpace E v from
    (le_sup_right : Submodule.span ℂ {sg v} ≤ extendSpace E v) (Submodule.mem_span_singleton_self _))
  have nz : sg v ≠ 0 := by
    intro eq
    have t := congrFun eq ⟨0,hm⟩
    simp only [sg,Pi.zero_apply] at t
    split at t <;> norm_num at t
  exact selfNe nz (e sv)

end ConeStability.Flag
