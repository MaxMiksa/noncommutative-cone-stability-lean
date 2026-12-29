import NoncommutativeConeStability.IncidenceExamples

noncomputable section
namespace ConeStability.Incidence
open Finset

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable {D : α → Finset I} {k c : ℕ}

/-- The error of one specified function on the positive cone. -/
def fits (F : (α → ℝ) → ℝ) (E : ℝ) :=
  ∃ l : (α → ℝ) →ₗ[ℝ] ℝ, ∀ x, 0 ≤ x → |F x - l x| ≤ E * ‖x‖

omit [Fintype α] in
theorem hitCount (reg : ∀ a, (D a).card = k)
    (T : Finset α) (hit : ∀ i, ∃ a ∈ T, i ∈ D a) :
    Fintype.card I ≤ T.card * k := by
  have h : univ ⊆ T.biUnion D := by
    intro i _
    exact mem_biUnion.mpr (hit i)
  have u := (card_le_card h).trans card_biUnion_le
  simpa [reg] using u

theorem hitMass (reg : ∀ a, (D a).card = k)
    (size : ∀ n : ℕ, Fintype.card I ≤ n*k → k ≤ n*c)
    (T : Finset α) (hit : ∀ i, ∃ a ∈ T, i ∈ D a)
    {u : ℝ} (hu : 0 ≤ u) {v : α → ℝ} (hv : 0 ≤ v) (h : ∀ a ∈ T, u ≤ v a) :
    k * u ≤ c * ∑ a, v a := by
  have t := size T.card (hitCount reg T hit)
  have g : ∑ _a ∈ T, u ≤ ∑ a, v a :=
    (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun a _ _ => hv a))
  rw [sum_const,nsmul_eq_mul] at g
  have e : (k : ℝ) ≤ T.card * (c : ℝ) := by exact_mod_cast t
  linarith only [mul_le_mul_of_nonneg_right e hu,
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) c)]

theorem totalBounds (h : Meets D 2) (reg : ∀ a, (D a).card = k)
    (size : ∀ n : ℕ, Fintype.card I ≤ n*k → k ≤ n*c)
    (count : Fintype.card α * c ≤ Fintype.card I)
    {x : α → ℝ} (hx : 0 ≤ x) :
    k * level D 1 x ≤ c * ∑ a, x a ∧
      c * ∑ a, x a ≤ Fintype.card I * ‖x‖ - k * (‖x‖ - level D 1 x) := by
  classical
  have h1 := h.down (show 1 ≤ 2 by decide)
  obtain ⟨u,v⟩ := basic h1 hx
  constructor
  · obtain ⟨S,hs,w⟩ := attained h1 x
    apply hitMass reg size (univ.filter fun a => level D 1 x ≤ x a) _ u hx
      (fun _ ha => (mem_filter.mp ha).2)
    intro i
    obtain ⟨a,ha⟩ := h (insert i S) ((card_insert_le ..).trans (Nat.succ_le_succ hs))
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,w a ((subset_insert i S).trans ha)⟩,
      ha (mem_insert_self _ _)⟩
  · let T := univ.filter fun a => x a ≤ level D 1 x
    have hit (i : I) : ∃ a ∈ T, i ∈ D a := by
      obtain ⟨a,ha⟩ := h1 {i} (by simp)
      obtain ⟨b,hb,hm⟩ := exists_min_image (univ.filter fun j => i ∈ D j) x
        ⟨a,mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mp ha⟩⟩
      refine ⟨b,mem_filter.mpr ⟨mem_univ _,?_⟩,(mem_filter.mp hb).2⟩
      apply below h1 {i} (by simp)
      intro j hj
      exact hm j (mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mp hj⟩)
    have b := hitMass reg size T hit (sub_nonneg.mpr v)
      (v := fun a => ‖x‖ - x a) (fun a => sub_nonneg.mpr (coord x a))
      (fun a ha => sub_le_sub_left (mem_filter.mp ha).2 _)
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at b
    have e : (Fintype.card α : ℝ)*c ≤ Fintype.card I := by exact_mod_cast count
    linarith only [b,mul_le_mul_of_nonneg_right e (norm_nonneg x)]

theorem fitScalar {N k t w s : ℝ} (hn : 0 < N) (hk : 0 ≤ k) (hr : 5*k ≤ 3*N)
    (ht : 0 ≤ t) (htw : t ≤ w) (lo : k*t ≤ s) (hi : s ≤ N*w-k*(w-t)) :
    |max (2/3*w) (2*t) - 8*s/(3*N+k)| ≤ 2*(N-k)/(N+k/3)*w := by
  have hp : 0 < 3*N+k := by linarith
  have hw := ht.trans htw
  have e : 2*(N-k)/(N+k/3)*w = 6*(N-k)*w/(3*N+k) := by
    rw [div_mul_eq_mul_div,div_eq_div_iff (by linarith : N+k/3 ≠ 0) hp.ne']
    ring
  rw [e,abs_le]
  have a := mul_le_mul_of_nonneg_right hr hw
  have b := mul_le_mul_of_nonneg_right (show 0 ≤ N-k by linarith) (sub_nonneg.mpr htw)
  constructor
  · rw [le_sub_iff_add_le,← neg_div,← add_div,div_le_iff₀ hp]
    have q := mul_le_mul_of_nonneg_right (show 0 ≤ 3*N-3*k by linarith)
      (sub_nonneg.mpr (le_max_left (2/3*w) (2*t)))
    have p := mul_le_mul_of_nonneg_right (show 0 ≤ 4*k by linarith)
      (sub_nonneg.mpr (le_max_right (2/3*w) (2*t)))
    linarith only [hi,p,q]
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
    rcases max_choice (2/3*w) (2*t) with m|m <;> rw [m] <;>
      linarith only [lo,a,b,mul_nonneg hk ht]

theorem exactFit [Nonempty α] [Nonempty I] (h : Meets D 2)
    (reg : ∀ a, (D a).card = k)
    (size : ∀ n : ℕ, Fintype.card I ≤ n*k → k ≤ n*c)
    (count : Fintype.card α * c ≤ Fintype.card I)
    (ratio : 5*k ≤ 3*Fintype.card I) :
    IsLeast {E | fits (peak D (2/3)) E}
      (2*((Fintype.card I : ℝ)-k)/(Fintype.card I + (k : ℝ)/3)) := by
  let N : ℝ := Fintype.card I
  have hn : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := I))
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hr : 5*(k : ℝ) ≤ 3*N := by unfold N; exact_mod_cast ratio
  have h1 := h.down (show 1 ≤ 2 by decide)
  constructor
  · let l : (α → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => 8*(c * ∑ a, x a)/(3*N+k)
        map_add' := by
          intro x y
          simp only [Pi.add_apply,sum_add_distrib]
          ring
        map_smul' := by
          intro t x
          simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,RingHom.id_apply]
          ring }
    refine ⟨l,fun x hx => ?_⟩
    obtain ⟨lo,hi⟩ := totalBounds h reg size count hx
    exact fitScalar hn hk hr (basic h1 hx).1 (basic h1 hx).2 lo hi
  · rintro E ⟨l,hl⟩
    have u := leafComparison (A := 2) (B := 2/3) (b := 2/3) reg
      (by norm_num) (by norm_num)
      (show 0 ≤ N - 2/3*k by linarith) (peak D (2/3))
      (fun i => le_trans (by linarith [blockHigh h1 le_rfl i] :
        (2:ℝ) ≤ 2 * level D 1 (block D i)) (le_max_right ..))
      (fun i => max_le
        (by linarith [(otherUnit D (b := 2/3) (by norm_num) (by norm_num) i).2])
        (by linarith [otherLow (n := 1) h (2/3) i])) l hl
    apply (div_le_iff₀ (show 0 < N + k/3 by linarith)).mpr
    unfold N
    linarith only [u]

open Projective

/-- Exact distance of the plane witness, not the optimal constant of its cone. -/
theorem planeDistance (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    IsLeast {E | fits (peak (design F 2) (2/3)) E}
      (6 * (Fintype.card F : ℝ)^2 /
        (3*(Fintype.card F : ℝ)^2 + 4*Fintype.card F + 4)) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have h1 : 1 ≤ q^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q^3 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨x,_⟩ := meet F 2 ∅ (by simp)
  haveI : Nonempty (Point F 2) := ⟨x⟩
  haveI : Nonempty (Label F 2) := ⟨⟨1,one_ne_zero⟩⟩
  have size (n : ℕ) (hn : Fintype.card (Label F 2) ≤ n*(q^2-1)) :
      q^2-1 ≤ n*(q-1) := by
    rw [count] at hn
    change q^3-1 ≤ n*(q^2-1) at hn
    have he : q+1 ≤ n := by
      by_contra! hi
      have hb := hn.trans (Nat.mul_le_mul_right _ (show n ≤ q by omega))
      rw [Nat.mul_sub,Nat.mul_one,← pow_succ'] at hb
      change q^3-1 ≤ q^3-q at hb
      have hg : q ≤ q^3 := by
        simpa using Nat.pow_le_pow_right (n := q) (by omega) (by decide : 1 ≤ 3)
      omega
    have e : (q+1)*(q-1) = q^2-1 := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul,← sq]
      omega
    exact e ▸ Nat.mul_le_mul_right (q-1) he
  have ratio : 5*(q^2-1) ≤ 3*Fintype.card (Label F 2) := by
    rw [count]
    change 5*(q^2-1) ≤ 3*(q^3-1)
    have h := Nat.mul_le_mul_left (q^2) (show 2 ≤ q by omega)
    rw [← pow_succ] at h
    change q^2*2 ≤ q^3 at h
    omega
  have fit := exactFit (meet F 2) (regular F 2) size (by rw [count]; exact pointBound F 2) ratio
  rw [count] at fit
  have e : 2 * (↑(q^3-1 : ℕ) - (↑(q^2-1 : ℕ) : ℝ)) /
      (↑(q^3-1 : ℕ) + (↑(q^2-1 : ℕ) : ℝ)/3) =
      6*(q : ℝ)^2/(3*(q : ℝ)^2+4*q+4) := by
    rw [Nat.cast_sub h2,Nat.cast_sub h1]
    push_cast
    have p : 1 < (q : ℝ) := by exact_mod_cast hq
    have t : 0 < (q : ℝ)-1 := by linarith
    have w : 0 < (q : ℝ)^3 - 1 + ((q : ℝ)^2 - 1)/3 := by
      have h : 0 < ((q : ℝ)-1)*(3*(q : ℝ)^2+4*q+4) := by positivity
      linarith only [h]
    rw [div_eq_div_iff w.ne' (by positivity)]
    ring
  rw [← e]
  exact fit

end ConeStability.Incidence
