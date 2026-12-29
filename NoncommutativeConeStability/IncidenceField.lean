import NoncommutativeConeStability.IncidenceResults

namespace ConeStability.Incidence

/-- Polynomial coefficients in binary order, reduced by X^3 + X + 1. -/
inductive Eight where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7
  deriving DecidableEq

namespace Eight

def pick {α : Type} (a b c d e f g h : α) : Eight → α
  | v0 => a
  | v1 => b
  | v2 => c
  | v3 => d
  | v4 => e
  | v5 => f
  | v6 => g
  | v7 => h

def equiv : Fin 8 ≃ Eight where
  toFun := ![v0,v1,v2,v3,v4,v5,v6,v7]
  invFun := pick 0 1 2 3 4 5 6 7
  left_inv := by decide
  right_inv := by intro x; cases x <;> rfl

instance : Fintype Eight := Fintype.ofEquiv (Fin 8) equiv

theorem size : Fintype.card Eight = 8 := (Fintype.card_congr equiv).symm.trans (Fintype.card_fin _)

def plus : Eight → Eight → Eight
  | v0 => pick v0 v1 v2 v3 v4 v5 v6 v7
  | v1 => pick v1 v0 v3 v2 v5 v4 v7 v6
  | v2 => pick v2 v3 v0 v1 v6 v7 v4 v5
  | v3 => pick v3 v2 v1 v0 v7 v6 v5 v4
  | v4 => pick v4 v5 v6 v7 v0 v1 v2 v3
  | v5 => pick v5 v4 v7 v6 v1 v0 v3 v2
  | v6 => pick v6 v7 v4 v5 v2 v3 v0 v1
  | v7 => pick v7 v6 v5 v4 v3 v2 v1 v0

def product : Eight → Eight → Eight
  | v0 => pick v0 v0 v0 v0 v0 v0 v0 v0
  | v1 => pick v0 v1 v2 v3 v4 v5 v6 v7
  | v2 => pick v0 v2 v4 v6 v3 v1 v7 v5
  | v3 => pick v0 v3 v6 v5 v7 v4 v1 v2
  | v4 => pick v0 v4 v3 v7 v6 v2 v5 v1
  | v5 => pick v0 v5 v1 v4 v2 v7 v3 v6
  | v6 => pick v0 v6 v7 v1 v5 v3 v2 v4
  | v7 => pick v0 v7 v5 v2 v1 v6 v4 v3

instance : Add Eight := ⟨plus⟩
instance : Mul Eight := ⟨product⟩
instance : Zero Eight := ⟨v0⟩
instance : One Eight := ⟨v1⟩
instance : Neg Eight := ⟨id⟩
instance : Inv Eight := ⟨pick v0 v1 v5 v6 v7 v2 v3 v4⟩

local instance (priority := high) allEight (P : Eight → Prop) [DecidablePred P] :
    Decidable (∀ x, P x) :=
  decidable_of_iff (∀ i : Fin 8, P (equiv i)) (by
    constructor
    · intro h x
      obtain ⟨i,rfl⟩ := equiv.surjective x
      exact h i
    · exact fun h i => h _)

instance : Field Eight where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  neg_add_cancel := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  exists_pair_ne := ⟨0,1,by decide⟩
  inv_zero := by decide
  mul_inv_cancel := by decide
  nnqsmul := _
  qsmul := _

end Eight
end ConeStability.Incidence
