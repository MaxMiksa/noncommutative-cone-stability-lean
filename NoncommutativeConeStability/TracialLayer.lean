import NoncommutativeConeStability.TracialPower
import NoncommutativeConeStability.Capacity

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open Filter Topology
namespace ConeStability.Center.Tracial
open Spectral
variable {n : ℕ}

section
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def test (u : Y) : Y →+ ℝ where
  toFun z := (3/2:ℝ)*⟪z,u⟫
  map_zero' := by simp
  map_add' x y := by rw [inner_add_left,mul_add]

theorem testZero {u : Y} (h : test u u=0) : u=0 := by
  change (3/2:ℝ)*⟪u,u⟫=0 at h
  rw [real_inner_self_eq_norm_sq,mul_eq_zero] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h.resolve_left (by norm_num)))

end

variable {V E : Type*} [Fintype V] [Fintype E]

def layer (V : Type*) [Fintype V] (n : ℕ) :
    Layer V (Space n) (Hilbert n) (Space n) where
  algebra := M n
  laws := laws n
  inc := AddMonoidHom.id _
  dense := denseRange_id
  root := root
  power := power
  bounded := Set.univ
  pairing u := test (incl u.val)
  separates := by
    intro z hz
    obtain ⟨x,hx⟩ := (show LinearMap.range (flatten (n := n)) from z).property
    have hx : incl x=z := Subtype.ext hx
    have h : test (incl x) z=0 := hz ⟨x,Set.mem_univ _⟩
    rw [hx] at h
    exact testZero h
  derivative x u := derivative x u.val
  minimum := minimum
  square := rootNorm
  cut x _ := split x
  rootLimit x y := by
    rw [rootDistance]
    exact tendsto_const_nhds
  normLimit x y := by
    rw [splitValue,splitValue,← map_sub]
    exact tendsto_const_nhds

theorem smooth (V : Type*) [Fintype V] (n : ℕ) :
    Improved.smooth (layer V n) := operations n

theorem balanced (x : V → Space n) :
    ∃ c : Space n, ∑ v, root (x v-c)=0 := meanZero (layer V n).toPower x

theorem center (G : Graph V E) {k : ℝ} (hk : 0 < k) (gap : Gap G ℝ k) (n : ℕ) :
    CenterBound G (Space n) ((4 / Real.sqrt 3) / k) :=
  Improved.sharpCenter G (layer V n) (smooth V n) hk (hilbertGap G gap (Hilbert n))

end ConeStability.Center.Tracial
