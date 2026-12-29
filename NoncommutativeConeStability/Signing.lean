import NoncommutativeConeStability.Center
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

noncomputable section
namespace ConeStability.Ramanujan

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def Good (G : Center.Graph V E) (d : ℕ) (s : E → ℝ) : Prop :=
  ∀ z : V → ℝ, 2 * ∑ e, s e * z (G.src e) * z (G.dst e) ≤
    2 * Real.sqrt ((d:ℝ)-1) * ∑ v, ‖z v‖^2

def Supply (d : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : Center.Graph V E),
    (∀ e, G.src e ≠ G.dst e) →
    (∀ v, (Finset.univ.filter fun e => G.src e = v ∨ G.dst e = v).card ≤ d) →
    ∃ s : E → ℝ, (∀ e, s e = 1 ∨ s e = -1) ∧ Good G d s

def Rooted (p : Polynomial ℝ) :=
  ∀ z : ℂ, 0 < z.im → p.eval₂ (algebraMap ℝ ℂ) z ≠ 0

def diff (i : V) (f : (V → ℂ) → ℂ) (z : V → ℂ) := f (z + Pi.single i 1) - f z

def Affine (f : (V → ℂ) → ℂ) :=
  ∀ (i : V) (z : V → ℂ) (t : ℂ), f (z + Pi.single i t) = f z + t * diff i f z

def Stable (f : (V → ℂ) → ℂ) := ∀ z, (∀ i, 0 < (z i).im) → f z ≠ 0

def edge (i j : V) : Matrix V V ℝ :=
  Matrix.stdBasisMatrix i j 1 + Matrix.stdBasisMatrix j i 1

def pencil (A : Matrix V V ℝ) (z : V → ℂ) :=
  (Matrix.diagonal z - A.map (algebraMap ℝ ℂ)).det

def transform (i j : V) (a : ℝ) (f : (V → ℂ) → ℂ) (z : V → ℂ) :=
  f z - (a:ℂ)* diff i (diff j f) z

def matching (L : List (V × V)) : (V → ℂ) → ℂ :=
  L.foldr (fun e => transform e.1 e.2 1) (fun z => ∏ i, z i)

end ConeStability.Ramanujan
