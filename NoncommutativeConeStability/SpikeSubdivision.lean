import NoncommutativeConeStability.SpikePanels

noncomputable section
namespace ConeStability.Spike

abbrev Vertex := Space × Space

/-- A weighted sum with its total weight recorded separately. -/
inductive Mixture (S : Set Vertex) : ℝ → Vertex → Prop
  | zero : Mixture S 0 0
  | point {x : Vertex} {a : ℝ} : x ∈ S → 0 ≤ a → Mixture S a (a • x)
  | add {a b : ℝ} {x y : Vertex} : Mixture S a x → Mixture S b y →
      Mixture S (a+b) (x+y)

namespace Mixture
variable {S T : Set Vertex} {a : ℝ} {x : Vertex}

theorem mono (h : Mixture S a x) (e : S ⊆ T) : Mixture T a x := by
  induction h with
  | zero => exact .zero
  | point p q => exact .point (e p) q
  | add _ _ u v => exact .add u v

theorem one (h : x ∈ S) : Mixture S 1 x := by
  simpa using (Mixture.point h (zero_le_one : (0:ℝ) ≤ 1))

theorem scale {b : ℝ} (h : Mixture S a x) (hb : 0 ≤ b) : Mixture S (b*a) (b • x) := by
  induction h with
  | zero => rw [mul_zero,smul_zero]; exact .zero
  | point p q => rw [smul_smul]; exact .point p (mul_nonneg hb q)
  | add _ _ u v => rw [mul_add,smul_add]; exact .add u v

theorem extract {v : Vertex} (h : Mixture (insert v S) a x) :
    ∃ b c y, 0 ≤ b ∧ Mixture S c y ∧ a = b+c ∧ x = b • v + y := by
  induction h with
  | zero => exact ⟨0,0,0,le_rfl,.zero,by simp,by simp⟩
  | @point w d p q =>
    rcases Set.mem_insert_iff.mp p with e|e
    · subst w
      exact ⟨d,0,0,q,.zero,by simp,by simp⟩
    exact ⟨0,d,d • w,le_rfl,.point e q,by simp,by simp⟩
  | add _ _ u v =>
    obtain ⟨b,c,y,hb,r,rfl,rfl⟩ := u
    obtain ⟨d,e,z,hd,s,rfl,rfl⟩ := v
    exact ⟨b+d,c+e,y+z,add_nonneg hb hd,.add r s,by ring,by rw [add_smul]; ac_rfl⟩

theorem replacePair {v w : Vertex} (h : Mixture (insert v (insert w S)) a x)
    (mid : Mixture T 2 (v+w)) (sub : S ⊆ T) :
    Mixture (insert v T) a x ∨ Mixture (insert w T) a x := by
  obtain ⟨b,c,y,hb,q,rfl,rfl⟩ := h.extract
  obtain ⟨d,e,z,hd,r,rfl,rfl⟩ := q.extract
  have core := r.mono sub
  rcases le_total d b with l|l
  · left
    have f := ((mid.scale hd).add core).mono (Set.subset_insert v T)
    have g := (Mixture.point (Set.mem_insert v T) (sub_nonneg.mpr l)).add f
    rw [smul_add,sub_smul,show b-d + (d*2+e) = b+(d+e) by ring] at g
    simpa only [← add_assoc,sub_add_cancel] using g
  · right
    have f := ((mid.scale hb).add core).mono (Set.subset_insert w T)
    have g := (Mixture.point (Set.mem_insert w T) (sub_nonneg.mpr l)).add f
    rw [smul_add,sub_smul,show d-b + (b*2+e) = b+(d+e) by ring,
      add_comm (b • v) (b • w)] at g
    simpa only [← add_assoc,sub_add_cancel,add_comm (d • w) (b • v)] using g

end Mixture

namespace Panels
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable (P : Panels I J)

/-- A cell is discharged by two rows of the envelope. Subdivision replaces
equal weights on two vertices by a midpoint or the opposite diagonal. -/
inductive Covered : Set Vertex → Prop
  | panel {S : Set Vertex} (i k : I)
      (h : ∀ v ∈ S, ∀ j l, gain ≤ P.form i j v.1 + P.form k l v.2) : Covered S
  | divide {S T : Set Vertex} (v w : Vertex) (sub : S ⊆ T)
      (mid : Mixture T 2 (v+w)) (left : Covered (insert v T)) (right : Covered (insert w T)) :
      Covered (insert v (insert w S))
  | restrict {S T : Set Vertex} (sub : S ⊆ T) (proof : Covered T) : Covered S

variable {P}

theorem Covered.sound {S : Set Vertex} (h : P.Covered S) {a : ℝ} {x : Vertex}
    (m : Mixture S a x) : a * gain ≤ P.value x.1 + P.value x.2 := by
  induction h with
  | @panel S i k r =>
    obtain ⟨_,hu,u⟩ := P.saddle x.1
    obtain ⟨_,hv,v⟩ := P.saddle x.2
    obtain ⟨j,hj⟩ := u i
    obtain ⟨l,hl⟩ := v k
    refine le_trans ?_ (add_le_add (hj.trans (P.dominates _)) (hl.trans (P.dominates _)))
    clear hj hl u v hu hv
    induction m with
    | zero => simp
    | point p q =>
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,← mul_add]
      exact mul_le_mul_of_nonneg_left (r _ p j l) q
    | add _ _ u v =>
      simp only [Prod.fst_add,Prod.snd_add,map_add,mul_add,add_mul]
      linarith
  | divide _ _ sub mid _ _ u v =>
    exact (m.replacePair mid sub).elim u v
  | restrict sub _ u => exact u (m.mono sub)

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem Covered.midpoint {S : Set Vertex} {v w : Vertex}
    (u : P.Covered (insert v (insert ((1/2:ℝ) • (v+w)) S)))
    (r : P.Covered (insert w (insert ((1/2:ℝ) • (v+w)) S))) :
    P.Covered (insert v (insert w S)) := by
  refine .divide v w (Set.subset_insert _ _) ?_ u r
  have h := Mixture.point (Set.mem_insert ((1/2:ℝ) • (v+w)) S) (by norm_num : (0:ℝ) ≤ 2)
  rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at h
  exact h

theorem Covered.diagonal {S : Set Vertex} {v w c d : Vertex} (hc : c ∈ S) (hd : d ∈ S)
    (e : v+w = c+d) (u : P.Covered (insert v S)) (r : P.Covered (insert w S)) :
    P.Covered (insert v (insert w S)) := by
  refine .divide v w (Set.Subset.refl S) ?_ u r
  rw [e,← one_add_one_eq_two]
  exact (Mixture.one hc).add (Mixture.one hd)

end Panels
end ConeStability.Spike
