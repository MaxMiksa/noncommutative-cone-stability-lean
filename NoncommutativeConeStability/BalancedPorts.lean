import NoncommutativeConeStability.FactorGraph

noncomputable section
open Finset Filter Topology
namespace ConeStability.Ports
open Center Expanders Effects
variable {V I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable [Fintype V] [Fintype I] [DecidableEq V] {G : Graph V I} {r : ℕ}

def label (c : I → Fin (r+r)) : I ⊕ I → Fin (r+r) := Sum.elim c c

theorem halfDegree (p : Coloring G) (reg : Regular G (r+r)) :
    ∃ c : I → Fin (r+r), ∀ v,
      ((incident G v).filter fun a => (label c a).val < r).card = r := by
  classical
  obtain ⟨c,h⟩ := Ramanujan.konigGraph p reg
  refine ⟨c,fun v => ?_⟩
  suffices ((incident G v).filter fun a => (label c a).val < r).card = (range r).card by
    simpa
  apply card_bij (fun a _ => (label c a).val)
  · exact fun a ha => mem_range.mpr (mem_filter.mp ha).2
  · have unique {i j : I} (hi : G.src i = v ∨ G.dst i = v)
        (hj : G.src j = v ∨ G.dst j = v) (e : c i = c j) : i = j :=
      (h (c j) v).unique ⟨e,hi⟩ ⟨rfl,hj⟩
    have no {i : I} (a : G.src i = v) (b : G.dst i = v) : False := by
      have q := p.opposite i
      rw [a,b] at q
      have z : p.side v = 0 := by linarith
      simpa [z] using p.unit v
    rintro (i|i) hi (j|j) hj eq <;>
      simp only [mem_filter,incident,endpoint,label,Sum.elim_inl,Sum.elim_inr] at hi hj eq
    · exact congrArg Sum.inl (unique (Or.inl hi.1.2) (Or.inl hj.1.2) (Fin.ext eq))
    · have e := unique (Or.inl hi.1.2) (Or.inr hj.1.2) (Fin.ext eq)
      subst j
      exact (no hi.1.2 hj.1.2).elim
    · have e := unique (Or.inr hi.1.2) (Or.inl hj.1.2) (Fin.ext eq)
      subst j
      exact (no hj.1.2 hi.1.2).elim
    · exact congrArg Sum.inr (unique (Or.inr hi.1.2) (Or.inr hj.1.2) (Fin.ext eq))
  · intro i hi
    have hlt := mem_range.mp hi
    obtain ⟨e,⟨he,src|dst⟩,_⟩ := h ⟨i,by omega⟩ v
    · exact ⟨.inl e,by simp [incident,label,endpoint,src,he,hlt],congrArg Fin.val he⟩
    · exact ⟨.inr e,by simp [incident,label,endpoint,dst,he,hlt],congrArg Fin.val he⟩

theorem cancelFilter (p : Coloring G) (s : I ⊕ I → Prop) [DecidablePred s]
    (hs : ∀ i, s (.inl i) = s (.inr i))
    (H : X) (J : I → X) (f : X → ℝ) :
    ∑ v, p.side v * (∑ a ∈ (incident G v).filter s, f (port p H J a)) = 0 := by
  simp only [incident, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, Fintype.sum_sum_type, endpoint,
    Sum.elim_inl, Sum.elim_inr, samePort p H J, p.opposite, neg_mul, sum_neg_distrib,
    neg_add_cancel,hs]
  rw [← sum_add_distrib]
  exact sum_eq_zero fun i _ => by split <;> simp

def flip (p : Coloring G) : Coloring G where
  side v := -p.side v
  unit v := by simp [p.unit]
  opposite i := by rw [p.opposite]

variable {C : X → Prop}

theorem paired (p : Coloring G) (reg : Regular G (r+r)) (dom : CommonDominant C)
    {B : ℝ} (hb : 0 < B) (J : I → X) (cap : ∀ i, ‖J i‖ < B) :
    ∃ (u w : I ⊕ I → X) (l t : V → Finset (I ⊕ I)),
      (∀ i, C (u i) ∧ ‖u i‖ ≤ 2*B) ∧ (∀ i, C (w i) ∧ ‖w i‖ ≤ 2*B) ∧
      (∀ v, (l v).card = r ∧ (t v).card = r) ∧
      (∀ v, (∑ a ∈ l v, u a) - ∑ a ∈ t v, w a = p.side v • divergence G J v) ∧
      ∀ f : X → ℝ, ∑ v, p.side v *
        ((∑ a ∈ l v, f (u a)) - ∑ a ∈ t v, f (w a)) = 0 := by
  classical
  obtain ⟨c,hc⟩ := halfDegree p reg
  let D := fun a : (I ⊕ I) ⊕ (I ⊕ I) =>
    Sum.elim (fun i => p.side (endpoint G i) • oriented J i)
      (fun i => (flip p).side (endpoint G i) • oriented J i) a
  have small (q : Coloring G) (i : I ⊕ I) :
      ‖q.side (endpoint G i) • oriented J i‖ < B := by
    rw [norm_smul,Real.norm_eq_abs,q.unit,one_mul]
    cases i with
    | inl e => exact cap e
    | inr e => simpa [oriented] using cap e
  obtain ⟨H,_,b,h⟩ := dom _ D B hb (by rintro (i|i); exact small p i; exact small (flip p) i)
  let R := fun a => (label c a).val < r
  let l := fun v => (incident G v).filter R
  let t := fun v => (incident G v).filter (fun a => ¬R a)
  have sizes (v) : (l v).card = r ∧ (t v).card = r := by
    have a := sum_filter_add_sum_filter_not (incident G v) R (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at a
    rw [reg v,show ((incident G v).filter R).card = r from hc v] at a
    exact ⟨hc v,Nat.add_left_cancel a⟩
  have bn (q : Coloring G) (i : I ⊕ I) : ‖port q H J i‖ ≤ 2*B :=
    (norm_add_le _ _).trans (by linarith [small q i])
  refine ⟨port p H J,port (flip p) H J,l,t,fun a => ⟨h (.inl a),bn _ _⟩,
    fun a => ⟨h (.inr a),bn _ _⟩,sizes,fun v => ?_,fun f => ?_⟩
  · have e (q : Coloring G) (a : I ⊕ I) (ha : a ∈ incident G v) :
        port q H J a = H + q.side v • oriented J a := by rw [port,(mem_filter.mp ha).2]
    rw [sum_congr rfl (fun i hi => e p i (mem_filter.mp hi).1),
      sum_congr rfl (fun i hi => e (flip p) i (mem_filter.mp hi).1),
      sum_add_distrib,sum_add_distrib,sum_const,sum_const,(sizes v).1,(sizes v).2,
      add_sub_add_left_eq_sub, ← smul_sum, ← smul_sum]
    change _ - (-p.side v) • _ = _
    rw [neg_smul,sub_neg_eq_add,← smul_add,show
      (∑ a ∈ l v, oriented J a) + ∑ a ∈ t v, oriented J a =
        ∑ a ∈ incident G v, oriented J a from sum_filter_add_sum_filter_not _ _ _,incidenceSum]
  · have A := cancelFilter p R (fun _ => rfl) H J f
    have Z := cancelFilter (flip p) (fun i => ¬ R i) (fun _ => rfl) H J f
    simp only [flip,neg_mul,sum_neg_distrib,neg_eq_zero] at Z
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (A.trans Z.symm)

end ConeStability.Ports
