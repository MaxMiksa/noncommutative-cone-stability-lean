import NoncommutativeConeStability.IncidenceResults

noncomputable section
namespace ConeStability.Incidence.Projective
open Finset
open scoped Matrix

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (r : ℕ)

abbrev V := Fin (r+1) → F
abbrev Label := {v : V F r // v ≠ 0}

def sectionAt (x : Label F r) : Finset (Label F r) :=
  univ.filter fun v => v.val ⬝ᵥ x.val = 0

abbrev Point := ↥(univ.image (sectionAt F r))

def design (a : Point F r) := a.val

theorem count : Fintype.card (Label F r) = Fintype.card F ^ (r+1) - 1 := by
  unfold Label
  rw [Fintype.card_subtype_compl (fun x : V F r => x = 0),Fintype.card_subtype_eq]
  simp [V,Fintype.card_fun]

theorem meet : Meets (design F r) r := by
  intro S hs
  let u : V F r →ₗ[F] (↥S → F) :=
    { toFun := fun x i => i.val.val ⬝ᵥ x
      map_add' := fun x y => funext fun i => dotProduct_add _ x y
      map_smul' := fun t x => funext fun i => dotProduct_smul t _ x }
  have he : Module.finrank F (↥S → F) < Module.finrank F (V F r) := by
    simpa [V,Module.finrank_pi,Fintype.card_coe] using Nat.lt_succ_of_le hs
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := u) he)
  let p : Label F r := ⟨x,h0⟩
  refine ⟨⟨sectionAt F r p,mem_image.mpr ⟨p,mem_univ _,rfl⟩⟩,?_⟩
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩⟩

theorem pointBound :
    Fintype.card (Point F r) * (Fintype.card F - 1) ≤ Fintype.card F ^ (r+1) - 1 := by
  have rep (p : Point F r) : ∃ x, sectionAt F r x = p.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp p.property
    exact ⟨x,hx⟩
  let f := fun p => Classical.choose (rep p)
  have hf (p) : sectionAt F r (f p) = p.val := Classical.choose_spec (rep p)
  let g : Point F r × Fˣ → Label F r := fun p =>
    ⟨(p.2 : F) • (f p.1).val,smul_ne_zero p.2.ne_zero (f p.1).property⟩
  have hg (p : Point F r × Fˣ) : sectionAt F r (g p) = p.1.val := by
    rw [← hf p.1]
    ext v
    simp [sectionAt,g,dotProduct_smul,p.2.ne_zero]
  have inj : Function.Injective g := by
    rintro ⟨p,a⟩ ⟨q,b⟩ he
    have hp : p = q := Subtype.ext ((hg (p,a)).symm.trans
      ((congrArg (sectionAt F r) he).trans (hg (q,b))))
    subst q
    have hu : (a : F) • (f p).val = (b : F) • (f p).val := congrArg Subtype.val he
    have hz : ((a : F) - (b : F)) • (f p).val = 0 := by rw [sub_smul,hu,sub_self]
    have hab := Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (f p).property))
    rw [hab]
  simpa only [Fintype.card_prod,Fintype.card_units,count] using Fintype.card_le_of_injective g inj

theorem regular (p : Point F r) :
    (design F r p).card = Fintype.card F ^ r - 1 := by
  obtain ⟨x,_,hx⟩ := mem_image.mp p.property
  let l : V F r →ₗ[F] F :=
    { toFun := fun v => v ⬝ᵥ x.val
      map_add' := fun a b => add_dotProduct a b _
      map_smul' := fun t a => smul_dotProduct t a _ }
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    exact x.property (funext h)
  let e : V F r := Pi.single i (x.val i)⁻¹
  have he : l e = 1 := by
    change (Pi.single i (x.val i)⁻¹ : V F r) ⬝ᵥ x.val = 1
    rw [single_dotProduct,inv_mul_cancel₀ hi]
  let K := {v : V F r // l v = 0}
  let z : K := ⟨0,map_zero l⟩
  let eq : K × F ≃ V F r :=
    { toFun := fun a => a.1.val + a.2 • e
      invFun := fun v => (⟨v - l v • e,by simp [he]⟩,l v)
      left_inv := by
        rintro ⟨⟨v,hv⟩,t⟩
        apply Prod.ext
        · apply Subtype.ext
          simp [hv,he]
        · simp [hv,he]
      right_inv := by intro v; simp }
  have hK : Fintype.card K = Fintype.card F ^ r := by
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := F))
    rw [← Fintype.card_prod,Fintype.card_congr eq]
    simp [V,Fintype.card_fun,pow_succ]
  let eq' : {v : Label F r // v.val ⬝ᵥ x.val = 0} ≃ {v : K // v ≠ z} :=
    { toFun := fun v => ⟨⟨v.val.val,v.property⟩,
        fun h => v.val.property (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨⟨v.val.val,fun h => v.property (Subtype.ext h)⟩,v.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold design
  rw [← hx]
  unfold sectionAt
  rw [← Fintype.card_subtype,Fintype.card_congr eq',
    Fintype.card_subtype_compl (fun v : K => v = z),Fintype.card_subtype_eq,hK]

end ConeStability.Incidence.Projective
