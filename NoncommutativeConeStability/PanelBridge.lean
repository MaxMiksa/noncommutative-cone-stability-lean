import NoncommutativeConeStability.SpikePanels

noncomputable section
namespace ConeStability.Spike

abbrev L := Int × Int × Int × Int × Int
abbrev V := L

def dot (l v : L) : Int :=
  l.1 * v.1 + l.2.1 * v.2.1 + l.2.2.1 * v.2.2.1 +
    l.2.2.2.1 * v.2.2.2.1 + l.2.2.2.2 * v.2.2.2.2

def lone (l : L) : Int :=
  |l.1| + |l.2.1| + |l.2.2.1| + |l.2.2.2.1| + |l.2.2.2.2|

def opposite (l : L) : L :=
  (-l.1, -l.2.2.2.1, -l.2.2.2.2, -l.2.1, -l.2.2.1)

def linear (l : L) : Space →ₗ[ℝ] ℝ where
  toFun x := (l.1 * x 0 + l.2.1 * x 1 + l.2.2.1 * x 2 +
    l.2.2.2.1 * x 3 + l.2.2.2.2 * x 4) / 1000
  map_add' := by
    intro x y
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro r x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def point (v : L) : Space :=
  ![(v.1 : ℝ)/65536, (v.2.1 : ℝ)/65536, (v.2.2.1 : ℝ)/65536,
    (v.2.2.2.1 : ℝ)/65536, (v.2.2.2.2 : ℝ)/65536]

theorem linear_size (l : L) : size (linear l) = (lone l : ℝ)/1000 := by
  have e : (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
  rw [size, e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [linear, axis, lone, abs_div, Fin.reduceFinMk]
  ring

theorem linear_bound (l : L) (b : Int) (h : lone l ≤ b*1000) :
    size (linear l) ≤ (b : ℝ) := by
  rw [linear_size, div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  exact_mod_cast h

theorem linear_point (l v : L) :
    linear l (point v) = (dot l v : ℝ)/65536/1000 := by
  simp [linear, point, dot]
  ring

theorem linear_ge (l v : L) (a : Int) (h : 65536*a ≤ dot l v) :
    (a : ℝ)/1000 ≤ linear l (point v) := by
  rw [linear_point]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 65536), mul_comm]
  exact_mod_cast h

theorem linear_flip (l : L) (x : Space) :
    linear l x + linear (opposite l) (flipPoint x) = 0 := by
  simp [linear, opposite, flipPoint, swapIndex]
  ring

theorem linear_opp (l : L) (m : Fin 5) :
    linear l (axis m) + linear (opposite l) (flipPoint (axis m)) = 0 :=
  linear_flip l (axis m)

theorem opp_lone (l : L) : lone (opposite l) = lone l := by
  simp only [lone, opposite, abs_neg]
  ring

theorem opp_opp (l : L) : opposite (opposite l) = l := by
  simp [opposite]

end ConeStability.Spike
