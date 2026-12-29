import NoncommutativeConeStability.Ramanujan
import NoncommutativeConeStability.ReverseRoot
import NoncommutativeConeStability.PortBudgets

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Effects Improved
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem network (r : ℕ) (hr : 3 ≤ r) (m N : ℕ) :
    ∃ k : ℕ, N < k ∧ ∃ (I : Type) (_ : Fintype I) (G : Graph (Fin (k+m)) I),
      Nonempty (Coloring G) ∧ Regular G r ∧ AdjacencyUpper G r := by
  let n : ℕ := 2 ^ (N+m) * (2*r)
  have h : N+m < n :=
    lt_of_lt_of_le (N+m).lt_two_pow_self (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨n-m,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : m ≤ n)]
  obtain ⟨E,f,G,p,reg,_,_,spec,_⟩ := Ramanujan.bipartite hr (N+m)
  exact ⟨E,f,G,⟨p⟩,reg,spec⟩

def Test (P : X → ℝ → Prop) (D : ℝ) : Prop :=
  ∀ m N : ℕ, ∃ k : ℕ, N < k ∧
    ∀ (V : Type) [Fintype V], Fintype.card V ≤ k+m →
    ∀ (x : V → X) (g : V → ℝ), (∀ i, P (x i) (g i)) → ∑ i, x i = 0 →
      |∑ i, g i| ≤ ((k:ℝ)+m)*D

omit [NormedSpace ℝ X] in
theorem transfer {P : X → ℝ → Prop} {D : ℝ} (h0 : P 0 0)
    {r : ℕ} (hr : 3 ≤ r)
    (step : ∀ (n : ℕ) (I : Type) [Fintype I] (G : Graph (Fin n) I),
      Coloring G → Regular G r → AdjacencyUpper G r → Fin n →
      ∀ (x : Fin n → X) (g : Fin n → ℝ), (∀ i, P (x i) (g i)) →
      ∑ i, x i = 0 → |∑ i, g i| ≤ n*D) :
    Test P D := by
  classical
  intro m N
  obtain ⟨k,hk,I,f,G,⟨p⟩,reg,spec⟩ := network r hr m N
  letI := f
  refine ⟨k,hk,?_⟩
  intro V _ size x g h hx
  let W := V ⊕ Fin (k+m-Fintype.card V)
  let e : Fin (k+m) ≃ W := Fintype.equivOfCardEq (by simp [W,Nat.add_sub_of_le size])
  let y : W → X := Sum.elim x (fun _ => 0)
  let u : W → ℝ := Sum.elim g (fun _ => 0)
  have q : ∀ w, P (y w) (u w) := by rintro (w|w); exact h w; exact h0
  have a := step (k+m) I G p reg spec ⟨0,by omega⟩ (y ∘ e) (u ∘ e)
    (fun i => q (e i)) ((e.sum_comp y).trans (by simp [y,W,Fintype.sum_sum_type,hx]))
  rw [show ∑ i, (u ∘ e) i = ∑ i, u i from e.sum_comp u] at a
  simpa [u,W,Fintype.sum_sum_type] using a

theorem real (T : ∀ n : ℕ, TraceBase X (Fin n)) (s : ∀ n, regularity (T n)) :
    RealBound X (1+4*load 24) := by
  intro F δ hd hom add
  have hz : F 0 = 0 := by simpa using hom 0 0
  have odd : ∀ x, F (-x) = -F x := by intro x; simpa using hom (-1) x
  have a : Test (fun x y => ‖x‖ ≤ 1 ∧ y = F x) ((1+4*load 24)*δ) := by
    apply transfer ⟨by simp,hz.symm⟩ (r := 24) (by decide)
    intro n I _ G _ reg spec o x g h hx
    rw [show g = fun i => F (x i) from funext fun i => (h i).2]
    simpa using reverseSum reg (by simpa using spec) (T n) (s n) o hd F odd add x
      (fun i => (h i).1) hx
  have h : VertexEstimate (fun _ => True) F ((1+4*load 24)*δ) := by
    intro m N
    obtain ⟨k,hk,b⟩ := a m N
    refine ⟨k,hk,?_⟩
    intro V _ size x t _ hn hx
    exact b V size (fun i => t i • x i) (fun i => t i * F (x i))
      (fun i => ⟨hn i,(hom _ _).symm⟩) hx
  have hp : 0 < load 24 := load_pos (by norm_num)
  obtain ⟨l,hl⟩ := vertexApproximation h (by positivity) (by rintro x _ rfl; exact hz)
  exact ⟨l,fun x => hl x trivial⟩

end ConeStability.Ports
