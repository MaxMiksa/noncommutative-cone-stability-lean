import NoncommutativeConeStability.Interlace
import NoncommutativeConeStability.Expectation
import NoncommutativeConeStability.Matching

noncomputable section
namespace ConeStability.Ramanujan

open Matrix Polynomial

variable {V E : Type} [Fintype V] [DecidableEq V]

theorem matching_bound {d : ℕ} (hd : 3 ≤ d) (L : List (V × V))
    (h : ∀ e ∈ L, e.1 ≠ e.2)
    (deg : ∀ v, (L.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length ≤ d)
    (x : ℝ) (hx : 2 * Real.sqrt ((d : ℝ) - 1) < x) :
    0 < (average L 0).eval x := by
  have hp := matching_positive hd L h deg x hx
  rw [← average_matching L h, ← Complex.coe_algebraMap, eval₂_at_apply] at hp
  exact hp

/-- The expected characteristic polynomial splits over the reals, with no root
above the tree spectral radius. -/
theorem heilmannLieb {d : ℕ} (hd : 3 ≤ d) (L : List (V × V))
    (h : ∀ e ∈ L, e.1 ≠ e.2)
    (deg : ∀ v, (L.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length ≤ d) :
    (average L 0).Splits (RingHom.id ℝ) ∧
      ∀ x : ℝ, (average L 0).IsRoot x → x ≤ 2 * Real.sqrt ((d : ℝ) - 1) :=
  ⟨realSplits (average_rooted L h _ isHermitian_zero),
    fun x hx => le_of_not_gt fun ht => (matching_bound hd L h deg x ht).ne' hx⟩

private lemma nextSign (A : Matrix V V ℝ) (ha : A.IsHermitian) (i j : V) (hne : i ≠ j)
    (L : List (V × V)) (hl : ∀ e ∈ L, e.1 ≠ e.2) (r : ℝ)
    (h : ∀ x, r < x → 0 < (average ((i,j) :: L) A).eval x) :
    ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      ∀ x, r < x → 0 < (average L (A + t • edge i j)).eval x := by
  have sel := select (r := r) (average_degree L (A + edge i j)).1
    (average_degree L (A - edge i j)).1 (mixture_rooted L hl A ha i j hne) (by
      intro x hx
      have u := h x hx
      simp only [average, eval_add, eval_mul, eval_C] at u
      linarith)
  rcases sel with p|q
  · exact ⟨1,Or.inl rfl,by simpa only [one_smul] using p⟩
  · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul, sub_eq_add_neg] using q⟩

theorem selectSigns [DecidableEq E] (G : Center.Graph V E)
    (hG : ∀ e, G.src e ≠ G.dst e) (l : List E) (hl : l.Nodup)
    (A : Matrix V V ℝ) (ha : A.IsHermitian) (r : ℝ)
    (h : ∀ x, r < x → 0 < (average (l.map (fun e => (G.src e, G.dst e))) A).eval x) :
    ∃ s : E → ℝ, (∀ e, s e = 1 ∨ s e = -1) ∧ ∀ x, r < x →
      0 < (A + ∑ e ∈ l.toFinset, s e • edge (G.src e) (G.dst e)).charpoly.eval x := by
  induction l generalizing A with
  | nil => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simpa [average] using h⟩
  | cons e l ih =>
    obtain ⟨he, hn⟩ := List.nodup_cons.mp hl
    have ht : ∀ u ∈ l.map (fun a => (G.src a, G.dst a)), u.1 ≠ u.2 := by
      intro u hu
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      exact hG a
    obtain ⟨t,sign,pos⟩ := nextSign A ha _ _ (hG e) _ ht r h
    have hh : (t • edge (G.src e) (G.dst e)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, (edge_symm _ _).eq]
    obtain ⟨s,hs,good⟩ := ih hn _ (ha.add hh) pos
    refine ⟨Function.update s e t, fun a => ?_, ?_⟩
    · by_cases heq : a = e
      · rw [heq, Function.update_self]
        exact sign
      · simpa [heq] using hs a
    · rw [List.toFinset_cons, Finset.sum_insert (by simpa using he),
        Function.update_self, ← add_assoc]
      have same : ∀ a ∈ l.toFinset, Function.update s e t a = s a := by
        intro a ha
        exact Function.update_of_ne (by rintro rfl; exact he (List.mem_toFinset.mp ha)) _ _
      rw [Finset.sum_congr (s₁ := l.toFinset) rfl (fun a h' => congrArg
        (fun u : ℝ => u • edge (G.src a) (G.dst a)) (same a h'))]
      exact good

end ConeStability.Ramanujan
