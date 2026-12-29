import NoncommutativeConeStability.IncidencePairs
import NoncommutativeConeStability.IncidenceTail
import NoncommutativeConeStability.IncidenceCorner

noncomputable section
namespace ConeStability.Incidence
open FiveRays.Bloch Filter Topology
open scoped Matrix.L2OpNorm ComplexOrder Matrix

theorem diagonalFinite (d : ℕ) : ClassicalBound (Fin d) (↑(d*d : ℕ)) :=
  diagonalTransfer (matrixFinite d)

theorem compare (d : ℕ) : diagonalK d ≤ matrixK d := by
  unfold matrixK
  apply le_csInf (show {t : ℝ | 0 ≤ t ∧ ConeBound (@psd d) t}.Nonempty from
    ⟨_,Nat.cast_nonneg _,matrixFinite d⟩)
  intro t ht
  exact best_le ht.1 (diagonalTransfer ht.2)

theorem diagonalMonotone : Monotone diagonalK := by
  intro m n h
  unfold diagonalK
  apply le_csInf (show {t : ℝ | 0 ≤ t ∧ ClassicalBound (Fin n) t}.Nonempty from
    ⟨_,Nat.cast_nonneg _,diagonalFinite n⟩)
  intro t ht
  rcases Nat.eq_zero_or_pos m with e|e
  · subst m
    exact (best_le (Nat.cast_nonneg _) (diagonalFinite 0)).trans (by simpa using ht.1)
  haveI : NeZero m := ⟨e.ne'⟩
  exact best_le ht.1 (dimension (by simpa using h) ht.2)

theorem tenBound {d : ℕ} (hd : 10 ≤ d) : 18/17 ≤ diagonalK d ∧ diagonalK d ≤ matrixK d :=
  ⟨best_lower (Nat.cast_nonneg _) (diagonalFinite d) (fun _ => lowerTen hd),compare d⟩

theorem nineteenBound {d : ℕ} (hd : 19 ≤ d) : 42/31 ≤ diagonalK d ∧ diagonalK d ≤ matrixK d :=
  ⟨best_lower (Nat.cast_nonneg _) (diagonalFinite d) (fun _ => lowerNineteen hd),compare d⟩

theorem quantitative {L d : ℕ} (hl : 1 ≤ L) (hd : threshold L ≤ d) :
    3 - 4/((L : ℝ)+1) ≤ diagonalK d ∧ diagonalK d ≤ matrixK d :=
  ⟨best_lower (Nat.cast_nonneg _) (diagonalFinite d) (fun _ => lowerTail hl hd),compare d⟩

theorem asymptoticThree (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, 3 - ε < diagonalK d ∧ 3 - ε < matrixK d := by
  obtain ⟨D,hD⟩ := asymptotic (ε/2) (by positivity)
  apply eventually_atTop.2
  refine ⟨D,fun d hd => ?_⟩
  have h : 3 - ε/2 ≤ diagonalK d :=
    best_lower (Nat.cast_nonneg _) (diagonalFinite d) (fun K hk => (hD d hd K hk).le)
  have u : 3 - ε < diagonalK d := by linarith
  exact ⟨u,u.trans_le (compare d)⟩

theorem limitLower {a b : ℝ} (ha : Tendsto diagonalK atTop (𝓝 a))
    (hb : Tendsto matrixK atTop (𝓝 b)) : 3 ≤ a ∧ a ≤ b := by
  refine ⟨?_,le_of_tendsto_of_tendsto ha hb (Eventually.of_forall compare)⟩
  apply le_of_forall_pos_le_add
  intro ε he
  rw [← sub_le_iff_le_add]
  exact ge_of_tendsto ha ((asymptoticThree ε he).mono fun _ h => h.1.le)

/-- No uniform upper bound is needed for convergence in the extended reals. -/
theorem extendedLimits :
    ∃ a b : EReal, Tendsto (fun d => (diagonalK d : EReal)) atTop (𝓝 a) ∧
      Tendsto (fun d => (matrixK d : EReal)) atTop (𝓝 b) ∧
      ↑(3 : ℝ) ≤ a ∧ a ≤ b := by
  have h : Monotone (fun d => (diagonalK d : EReal)) :=
    fun _ _ h => EReal.coe_le_coe_iff.mpr (diagonalMonotone h)
  have g : Monotone (fun d => (matrixK d : EReal)) :=
    fun _ _ h => EReal.coe_le_coe_iff.mpr (matrixMonotone h)
  refine ⟨_,_,tendsto_atTop_iSup h,tendsto_atTop_iSup g,?_,
    iSup_mono (fun d => EReal.coe_le_coe_iff.mpr (compare d))⟩
  have ht : Tendsto (fun x : ℝ => (x : EReal)) (𝓝[<] (3 : ℝ)) (𝓝 ↑(3 : ℝ)) :=
    EReal.tendsto_coe.mpr nhdsWithin_le_nhds
  apply le_of_tendsto ht
  apply eventually_mem_nhdsWithin.mono
  intro x hx
  obtain ⟨d,hd⟩ := (asymptoticThree (3-x) (sub_pos.mpr hx)).exists
  exact le_iSup_of_le d (EReal.coe_le_coe_iff.mpr (by linarith [hd.1]))

theorem finiteLimits (bounded : BddAbove (Set.range matrixK)) :
    ∃ a b : ℝ, Tendsto diagonalK atTop (𝓝 a) ∧ Tendsto matrixK atTop (𝓝 b) ∧
      3 ≤ a ∧ a ≤ b := by
  have bd : BddAbove (Set.range diagonalK) := by
    obtain ⟨M,hM⟩ := bounded
    refine ⟨M,?_⟩
    rintro _ ⟨d,rfl⟩
    exact (compare d).trans (hM ⟨d,rfl⟩)
  have ha := tendsto_atTop_ciSup diagonalMonotone bd
  have hb := tendsto_atTop_ciSup matrixMonotone bounded
  exact ⟨_,_,ha,hb,limitLower ha hb⟩

end ConeStability.Incidence
