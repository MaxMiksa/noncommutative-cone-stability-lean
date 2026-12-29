import NoncommutativeConeStability.Base
import NoncommutativeConeStability.Relations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

namespace ConeStability.Diagonal

noncomputable section

private theorem insertBetween {ι : Type} [Nonempty ι] (L U : ι → ℝ)
    (h : ∀ i j, L i ≤ U j) : ∃ a : ℝ, ∀ i, L i ≤ a ∧ a ≤ U i := by
  let j : ι := Classical.arbitrary ι
  have hb : BddAbove (Set.range L) := ⟨U j, by rintro _ ⟨i,rfl⟩; exact h i j⟩
  refine ⟨sSup (Set.range L), fun i => ⟨le_csSup hb ⟨i,rfl⟩, ?_⟩⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨k,rfl⟩; exact h k i)

private abbrev I := Set.Icc (0 : ℝ) 1
private abbrev Pair := {p : I × I // p.1.val < p.2.val}

private theorem noCross (L U : I → ℝ)
    (h : ∀ x y z : I, x.val ≤ y.val → y.val ≤ z.val →
      L y ≤ max (U x) (U z) ∧ min (L x) (L z) ≤ U y)
    (i j k l : I) (ij : i.val < j.val) (kl : k.val < l.val)
    (a : U i < L j) (b : U l < L k) : False := by
  rcases lt_or_ge (U i) (L k) with c|c
  · rcases le_total i.val k.val with d|d
    · exact (not_lt_of_ge (h i k l d kl.le).1) (max_lt c b)
    · exact (not_lt_of_ge (h k i j d ij.le).2) (lt_min c a)
  · have e : U l < L j := b.trans (c.trans_lt a)
    rcases le_total j.val l.val with d|d
    · exact (not_lt_of_ge (h i j l ij.le d).1) (max_lt a e)
    · exact (not_lt_of_ge (h k l j kl.le d).2) (lt_min b e)

private theorem fitLine (L U : I → ℝ) (hLU : ∀ x, L x ≤ U x)
    (h : ∀ (m : ℝ) (x y z : I), x.val ≤ y.val → y.val ≤ z.val →
      L y - m*y.val ≤ max (U x - m*x.val) (U z - m*z.val) ∧
      min (L x - m*x.val) (L z - m*z.val) ≤ U y - m*y.val) :
    ∃ a m : ℝ, ∀ x : I, L x ≤ a + m*x.val ∧ a + m*x.val ≤ U x := by
  letI : Nonempty I := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  letI : Nonempty Pair := ⟨⟨(⟨0,le_rfl,zero_le_one⟩, ⟨1,zero_le_one,le_rfl⟩),zero_lt_one⟩⟩
  let lo : Pair → ℝ := fun p => (L p.val.2 - U p.val.1)/(p.val.2.val - p.val.1.val)
  let hi : Pair → ℝ := fun p => (U p.val.2 - L p.val.1)/(p.val.2.val - p.val.1.val)
  have hc : ∀ p q, lo p ≤ hi q := by
    rintro ⟨⟨i,j⟩,ij⟩ ⟨⟨k,l⟩,kl⟩
    change i.val < j.val at ij
    change k.val < l.val at kl
    dsimp [lo,hi]
    by_contra! hh
    obtain ⟨m,hm,hn⟩ := exists_between hh
    rw [div_lt_iff₀ (sub_pos.mpr kl)] at hm
    rw [lt_div_iff₀ (sub_pos.mpr ij)] at hn
    exact noCross (fun x => L x - m*x.val) (fun x => U x - m*x.val)
      (h m) i j k l ij kl (by dsimp; linarith) (by dsimp; linarith)
  obtain ⟨m,hm⟩ := insertBetween lo hi hc
  have hd : ∀ x y : I, L x - m*x.val ≤ U y - m*y.val := by
    intro x y
    rcases lt_trichotomy x.val y.val with e|e|e
    · have t := (hm ⟨(x,y),e⟩).2
      dsimp [hi] at t
      rw [le_div_iff₀ (sub_pos.mpr e)] at t
      linarith
    · have eq := Subtype.ext e
      subst y
      exact sub_le_sub (hLU x) le_rfl
    · have t := (hm ⟨(y,x),e⟩).1
      dsimp [lo] at t
      rw [div_le_iff₀ (sub_pos.mpr e)] at t
      linarith
  obtain ⟨a,ha⟩ := insertBetween (fun x : I => L x - m*x.val)
    (fun x : I => U x - m*x.val) hd
  refine ⟨a,m,fun x => ?_⟩
  specialize ha x
  constructor <;> linarith

private abbrev Plane := Fin 2 → ℝ

private def ray (x : I) : Plane := fun i => if i = 0 then x.val else 1 - x.val

private theorem rayPos (x : I) : 0 ≤ ray x := by
  intro i
  change 0 ≤ if i = 0 then x.val else 1 - x.val
  split
  · exact x.property.1
  · exact sub_nonneg.mpr x.property.2

private theorem segment (x y z : I) (h : x.val ≤ y.val) (k : y.val ≤ z.val) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ a*x.val+b*z.val = y.val ∧
      a • ray x + b • ray z = ray y := by
  rcases (h.trans k).eq_or_lt with e|e
  · have eq : x = y := Subtype.ext (by linarith)
    subst y
    exact ⟨1,0,zero_le_one,le_rfl,by simp,by simp,by simp⟩
  let a := (z.val-y.val)/(z.val-x.val)
  let b := (y.val-x.val)/(z.val-x.val)
  have hp := sub_pos.mpr e
  have hs : a + b = 1 := by
    dsimp [a,b]
    rw [← add_div, div_eq_iff hp.ne']
    ring
  have ht : a*x.val + b*z.val = y.val := by
    dsimp [a,b]
    field_simp
    ring
  refine ⟨a,b,div_nonneg (sub_nonneg.mpr k) hp.le,div_nonneg (sub_nonneg.mpr h) hp.le,
    hs,ht,?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ray]
  split <;> linarith

private theorem mix {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    min u v ≤ a*u+b*v ∧ a*u+b*v ≤ max u v := by
  constructor
  · calc
      _ = a * min u v + b * min u v := by rw [← add_mul, hs, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) ha)
        (mul_le_mul_of_nonneg_left (min_le_right ..) hb)
  · calc
      _ ≤ a * max u v + b * max u v :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ha)
          (mul_le_mul_of_nonneg_left (le_max_right ..) hb)
      _ = _ := by rw [← add_mul, hs, one_mul]

private theorem strips (F : Plane → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (hom : ∀ (t : ℝ) (x : Plane), 0 ≤ t → 0 ≤ x → F (t • x) = t * F x)
    (defect : ∀ x y, 0 ≤ x → 0 ≤ y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖) :
    ∃ a m : ℝ, ∀ x : I, |F (ray x) - (a + m*x.val)| ≤ 1/2 * δ * ‖ray x‖ := by
  let L : I → ℝ := fun x => F (ray x) - 1/2 * δ * ‖ray x‖
  let U : I → ℝ := fun x => F (ray x) + 1/2 * δ * ‖ray x‖
  have hLU : ∀ x, L x ≤ U x := by
    intro x
    dsimp [L,U]
    linarith [mul_nonneg hd (norm_nonneg (ray x))]
  suffices ∃ a m : ℝ, ∀ x : I, L x ≤ a + m*x.val ∧ a + m*x.val ≤ U x by
    obtain ⟨a,m,h⟩ := this
    refine ⟨a,m,fun x => abs_le.mpr ?_⟩
    specialize h x
    dsimp [L,U] at h
    constructor <;> linarith
  apply fitLine L U hLU
  intro m x y z h k
  obtain ⟨a,b,ha,hb,hs,ht,he⟩ := segment x y z h k
  have H := defect (a • ray x) (b • ray z) (smul_nonneg ha (rayPos x))
    (smul_nonneg hb (rayPos z))
  rw [he, hom _ _ ha (rayPos x), hom _ _ hb (rayPos z), abs_le] at H
  have N := norm_add_le (a • ray x) (b • ray z)
  rw [he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb] at N
  have hn := mul_le_mul_of_nonneg_left N hd
  have hm := congrArg (fun t : ℝ => m*t) ht
  dsimp at hm
  constructor
  · apply le_trans _ (mix ha hb hs).2
    dsimp [L,U]
    linarith only [H.2, hn, hm]
  · apply le_trans (mix ha hb hs).1
    dsimp [L,U]
    linarith only [H.1, hn, hm]

theorem upperTwo : ConeBound (fun x : Fin 2 → ℝ => 0 ≤ x) (1/2) := by
  intro F δ hd hom defect
  obtain ⟨a,m,h⟩ := strips F δ hd hom defect
  let l : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => a*(x 0 + x 1) + m*x 0
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  refine ⟨l,fun x hx => ?_⟩
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  let s := x 0 + x 1
  rcases (add_nonneg h0 h1).eq_or_lt with e|e
  · have ex : x = 0 := by
      funext i
      fin_cases i <;> simp <;> linarith
    have hf := hom 0 x le_rfl hx
    simp at hf
    simp [ex,hf]
  have hs : 0 < s := e
  let t : I := ⟨x 0 / s, div_nonneg h0 hs.le,
    (div_le_one hs).mpr (by dsimp [s]; linarith)⟩
  have he : s • ray t = x := by
    funext i
    fin_cases i <;> simp [ray,t]
    all_goals field_simp
    all_goals dsimp [s]; ring
  have hl : l (ray t) = a + m*t.val := by
    change a*(ray t 0 + ray t 1) + m*ray t 0 = _
    simp [ray]
  rw [← he, hom _ _ hs.le (rayPos t), map_smul,smul_eq_mul,hl,
    ← mul_sub,abs_mul,abs_of_pos hs,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  linarith only [mul_le_mul_of_nonneg_left (h t) hs.le]

section Jump

variable {n : ℕ}

def jump (p q : Fin n) (x : Fin n → ℝ) : ℝ :=
  if x p = x q then 0 else (x p + x q)/2

theorem jumpHom (p q : Fin n) (t : ℝ) (x : Fin n → ℝ) :
    jump p q (t • x) = t * jump p q x := by
  by_cases ht : t = 0
  · simp [ht,jump]
  simp only [jump,Pi.smul_apply,smul_eq_mul,mul_right_inj' ht]
  split <;> ring

private theorem jumpRange (p q : Fin n) (x : Fin n → ℝ) (hx : 0 ≤ x) :
    0 ≤ jump p q x ∧ jump p q x ≤ (x p + x q)/2 := by
  have hp : 0 ≤ x p := hx p
  have hq : 0 ≤ x q := hx q
  unfold jump
  split <;> constructor <;> linarith

theorem jumpDefect (p q : Fin n) (x y : Fin n → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |jump p q (x+y) - jump p q x - jump p q y| ≤ 1 * ‖x+y‖ := by
  have hn (i : Fin n) : x i + y i ≤ ‖x+y‖ :=
    (le_abs_self ((x+y) i)).trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ i)
  have h := jumpRange p q (x+y) (fun i => add_nonneg (hx i) (hy i))
  simp only [Pi.add_apply] at h
  rw [abs_le]
  constructor <;> linarith [hn p,hn q,jumpRange p q x hx,jumpRange p q y hy]

private theorem unitBound (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ x ∧ ‖x‖ ≤ 1 := by
  refine ⟨fun i => (hx i).1, (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_⟩
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (hx i).1]
  exact (hx i).2

theorem lowerOfDistinct (p q : Fin n) (hpq : p ≠ q) (K : ℝ)
    (bound : ConeBound (fun x : Fin n → ℝ => 0 ≤ x) K) : 1/2 ≤ K := by
  obtain ⟨l,h⟩ := bound (jump p q) 1 zero_le_one
    (fun t x _ _ => jumpHom p q t x) (jumpDefect p q)
  have hk : 0 ≤ K := by
    have hh := h (fun _ => 1) (fun _ => zero_le_one)
    have hn : 0 < ‖(fun _ : Fin n => (1 : ℝ))‖ := by
      apply norm_pos_iff.mpr
      intro e
      have he : (1 : ℝ) = 0 := congrFun e p
      exact one_ne_zero he
    rw [mul_one] at hh
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hh) hn
  by_contra! hc
  let t := 2*K
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : t < 1 := by dsimp [t]; linarith
  let x : Fin n → ℝ := fun i => if i = p then 1 else t
  let y : Fin n → ℝ := fun i => if i = p then t else 1
  have hx := unitBound x (by intro i; dsimp [x]; split <;> constructor <;> linarith)
  have hy := unitBound y (by intro i; dsimp [y]; split <;> constructor <;> linarith)
  have ha := (h x hx.1).trans (mul_le_mul_of_nonneg_left hx.2 (by simpa using hk))
  have hb := (h y hy.1).trans (mul_le_mul_of_nonneg_left hy.2 (by simpa using hk))
  have hab := (h (x+y) (fun i => add_nonneg (hx.1 i) (hy.1 i))).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le x y).trans (add_le_add hx.2 hy.2))
      (by simpa using hk))
  have ex : jump p q x = (1+t)/2 := by simp [x,jump,hpq.symm,hu.ne']
  have ey : jump p q y = (t+1)/2 := by simp [y,jump,hpq.symm,hu.ne]
  have ez : jump p q (x+y) = 0 := by simp [x,y,jump,hpq.symm,add_comm]
  rw [ex,abs_le] at ha
  rw [ey,abs_le] at hb
  rw [ez,map_add,abs_le] at hab
  dsimp [t] at ha hb
  linarith

theorem lowerTwo (K : ℝ) (h : ConeBound (fun x : Fin 2 → ℝ => 0 ≤ x) K) :
    1/2 ≤ K := lowerOfDistinct 0 1 (by decide) K h

theorem lowerThree (K : ℝ) (h : ConeBound (fun x : Fin 3 → ℝ => 0 ≤ x) K) :
    1/2 ≤ K := lowerOfDistinct 0 1 (by decide) K h

theorem lowerFour (K : ℝ) (h : ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) K) :
    1/2 ≤ K := lowerOfDistinct 0 1 (by decide) K h

theorem exactTwo : IsLeast {K : ℝ | ConeBound (fun x : Fin 2 → ℝ => 0 ≤ x) K} (1/2) :=
  ⟨upperTwo,fun K h => lowerTwo K h⟩

end Jump

section Compression

open Finset

theorem compressSum {ι E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (s : Finset ι) (v : ι → E) :
    ∃ (t : Finset ι) (a : ι → ℝ), t.card ≤ Module.finrank ℝ E ∧
      (∀ i, 0 ≤ a i) ∧ ∑ i ∈ t, a i • v i = ∑ i ∈ s, v i := by
  classical
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases hc : s.card ≤ Module.finrank ℝ E
    · exact ⟨s,fun _ => 1,hc,fun _ => zero_le_one,by simp⟩
    have hn : ¬ LinearIndependent ℝ (fun i : s => v i.val) := by
      intro h
      exact hc (by simpa using h.fintype_card_le_finrank)
    obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
    have pos : ∃ f : s → ℝ, ∑ j : s, f j • v j.val = 0 ∧ 0 < f i := by
      rcases lt_or_gt_of_ne hi with h|h
      · exact ⟨fun j => -g j,by simp only [neg_smul,sum_neg_distrib,hg,neg_zero],neg_pos.mpr h⟩
      · exact ⟨g,hg,h⟩
    obtain ⟨f,hf,hp⟩ := pos
    obtain ⟨j,_,hj⟩ := univ.exists_max_image f ⟨i,mem_univ _⟩
    have hpos := hp.trans_le (hj i (mem_univ i))
    let b : ι → ℝ := fun k => if h : k ∈ s then 1 - (f j)⁻¹ * f ⟨k,h⟩ else 0
    have hb (k) : 0 ≤ b k := by
      dsimp [b]
      split
      next h =>
        rw [sub_nonneg,inv_mul_le_iff₀ hpos,mul_one]
        exact hj ⟨k,h⟩ (mem_univ _)
      · exact le_rfl
    have hz : b j.val = 0 := by simp [b,j.property,hpos.ne']
    obtain ⟨t,a,ht,ha,he⟩ := ih (s.erase j.val) (erase_ssubset j.property)
      (fun k => b k • v k)
    refine ⟨t,fun k => a k * b k,ht,fun k => mul_nonneg (ha k) (hb k),?_⟩
    simp only [mul_smul]
    rw [he,sum_erase_eq_sub j.property,hz,zero_smul,sub_zero]
    rw [← s.sum_coe_sort (fun k => b k • v k), ← s.sum_coe_sort v]
    simp only [b,dif_pos (Subtype.property _),sub_smul,one_smul,mul_smul,
      sum_sub_distrib,← Finset.smul_sum,hf,smul_zero,sub_zero]

end Compression

section Certificates
open Finset

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module.Finite ℝ X]

theorem ofSmallRelations (C : X → Prop)
    (sm : ∀ (a : ℝ) (x : X), 0 ≤ a → C x → C (a • x))
    (F : X → ℝ) (hom : ∀ (a : ℝ) (x : X), 0 ≤ a → C x → F (a • x) = a * F x)
    (D : ℝ) (hD : 0 ≤ D)
    (bound : ∀ (s t : Finset (Subtype C)) (v : Subtype C → X),
      (∀ i, C (v i)) → s.card + t.card ≤ Module.finrank ℝ X + 1 →
      ∑ i ∈ s, v i = ∑ i ∈ t, v i →
      ∑ i ∈ s, F (v i) - ∑ i ∈ t, F (v i) ≤
        D * ((∑ i ∈ s, ‖v i‖) + ∑ i ∈ t, ‖v i‖)) :
    ∃ l : X →ₗ[ℝ] ℝ, ∀ x, C x → |F x - l x| ≤ D * ‖x‖ := by
  classical
  let u : Subtype C → X := Subtype.val
  let f := fun i => F (u i)
  let w := fun i => D * ‖u i‖
  have step (s : Finset (Subtype C)) (c : Subtype C → ℝ)
      (hc : ∑ i ∈ s, c i • u i = 0) :
      ∑ i ∈ s, c i * f i ≤ ∑ i ∈ s, |c i| * w i := by
    let vec := fun i => (c i • u i,c i * f i - |c i| * w i)
    obtain ⟨t,a,ht,ha,he⟩ := compressSum s vec
    rw [Module.finrank_prod,Module.finrank_self] at ht
    let d := fun i => a i * c i
    have hv : ∑ i ∈ t, d i • u i = 0 := by
      have h := congrArg Prod.fst he
      simp only [Prod.fst_sum,Prod.smul_fst,vec,hc] at h
      simpa only [d,mul_smul] using h
    have hf : ∑ i ∈ t, (d i * f i - |d i| * w i) =
        (∑ i ∈ s, c i * f i) - ∑ i ∈ s, |c i| * w i := by
      have h := congrArg Prod.snd he
      simp only [Prod.snd_sum,Prod.smul_snd,vec,smul_eq_mul] at h
      rw [← sum_sub_distrib, ← h]
      apply sum_congr rfl
      intro i _
      dsimp [d]
      rw [abs_mul,abs_of_nonneg (ha i)]
      ring
    let p := fun i => 0 ≤ d i
    let A := t.filter p
    let B := t.filter fun i => ¬ p i
    let v := fun i => |d i| • u i
    have card : A.card+B.card ≤ Module.finrank ℝ X + 1 := by
      have h := sum_filter_add_sum_filter_not t p (fun _ => (1 : ℕ))
      simp only [sum_const,smul_eq_mul,mul_one] at h
      exact h.trans_le ht
    have eq : ∑ i ∈ A, v i = ∑ i ∈ B, v i := by
      rw [← sum_filter_add_sum_filter_not t p] at hv
      have e1 : ∑ i ∈ A, d i • u i = ∑ i ∈ A, v i :=
        sum_congr rfl fun i hi => by
          dsimp [v]
          rw [abs_of_nonneg (show 0 ≤ d i from (mem_filter.mp hi).2)]
      have e2 : ∑ i ∈ B, d i • u i = -∑ i ∈ B, v i := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i hi
        dsimp [v]
        rw [abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ d i from (mem_filter.mp hi).2)),
          neg_smul, neg_neg]
      change (∑ i ∈ A, d i • u i) + (∑ i ∈ B, d i • u i) = 0 at hv
      rw [e1,e2,← sub_eq_add_neg] at hv
      exact sub_eq_zero.mp hv
    have h := bound A B v (fun i => sm _ _ (abs_nonneg _) i.property) card eq
    have e1 : ∑ i ∈ A, F (v i) = ∑ i ∈ A, d i * f i := by
      apply sum_congr rfl
      intro i hi
      dsimp [v,f]
      rw [hom _ _ (abs_nonneg _) i.property,abs_of_nonneg
        (show 0 ≤ d i from (mem_filter.mp hi).2)]
    have e2 : ∑ i ∈ B, F (v i) = -∑ i ∈ B, d i * f i := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      dsimp [v,f]
      rw [hom _ _ (abs_nonneg _) i.property,abs_of_neg
        (lt_of_not_ge (show ¬ 0 ≤ d i from (mem_filter.mp hi).2)),neg_mul]
    rw [e1,e2,sub_neg_eq_add] at h
    dsimp [A,B] at h
    rw [sum_filter_add_sum_filter_not,sum_filter_add_sum_filter_not,mul_sum] at h
    apply sub_nonpos.mp
    rw [← hf,sum_sub_distrib]
    apply sub_nonpos.mpr
    refine h.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    dsimp [v,w]
    rw [norm_smul,Real.norm_eq_abs,abs_abs]
    ring
  suffices ∃ l : X →ₗ[ℝ] ℝ, ∀ i, |f i - l (u i)| ≤ w i by
    obtain ⟨l,hl⟩ := this
    exact ⟨l,fun x hx => hl ⟨x,hx⟩⟩
  apply (relationCriterion u f w (fun i => mul_nonneg hD (norm_nonneg _))).mpr
  intro c hc
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,cost,smul_eq_mul] at hc ⊢
  refine abs_le.mpr ⟨?_,step _ _ hc⟩
  have h := step c.support (fun i => -c i) (by simp only [neg_smul,sum_neg_distrib,hc,neg_zero])
  simp only [neg_mul,sum_neg_distrib,abs_neg] at h
  exact neg_le.mp h

end Certificates

section Trees

open Finset
variable {ι X : Type*} [NormedAddCommGroup X]
  {C : X → Prop} {δ : ℝ} {F : X → ℝ} {v : ι → X}

theorem pairCost
    (defect : ∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖)
    (hv : ∀ i, C (v i)) (s : Finset ι) (hs : s.card = 2) :
    |F (∑ i ∈ s, v i) - ∑ i ∈ s, F (v i)| ≤ δ * ‖∑ i ∈ s, v i‖ := by
  classical
  obtain ⟨i,j,h,rfl⟩ := card_eq_two.mp hs
  simp only [sum_insert (show i ∉ ({j} : Finset ι) by simpa using h),sum_singleton,← sub_sub]
  exact defect _ _ (hv i) (hv j)

private theorem mergeCost [DecidableEq ι]
    (defect : ∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖)
    (s t : Finset ι) (hs : C (∑ i ∈ s, v i)) (ht : C (∑ i ∈ t, v i))
    (hd : Disjoint s t) :
    |F (∑ i ∈ s ∪ t, v i) - ∑ i ∈ s ∪ t, F (v i)| ≤
      δ * ‖∑ i ∈ s ∪ t, v i‖ + |F (∑ i ∈ s, v i) - ∑ i ∈ s, F (v i)| +
      |F (∑ i ∈ t, v i) - ∑ i ∈ t, F (v i)| := by
  simp only [sum_union hd]
  have h := abs_le.mp (defect _ _ hs ht)
  rw [abs_le]
  constructor <;> linarith [le_abs_self (F (∑ i ∈ s, v i) - ∑ i ∈ s, F (v i)),
    neg_le_abs (F (∑ i ∈ s, v i) - ∑ i ∈ s, F (v i)),
    le_abs_self (F (∑ i ∈ t, v i) - ∑ i ∈ t, F (v i)),
    neg_le_abs (F (∑ i ∈ t, v i) - ∑ i ∈ t, F (v i))]

private theorem tripleCost
    (hδ : 0 ≤ δ)
    (defect : ∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖)
    (hv : ∀ i, C (v i)) (hc : ∀ s : Finset ι, C (∑ i ∈ s, v i))
    (s : Finset ι) (hs : s.card = 3) :
    |F (∑ i ∈ s, v i) - ∑ i ∈ s, F (v i)| ≤
      δ * ‖∑ i ∈ s, v i‖ + 2/3 * (δ * ∑ i ∈ s, ‖v i‖) := by
  classical
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => ‖v i‖) (card_pos.mp (by omega))
  have hp := pairCost defect hv (s.erase i) (by rw [card_erase_of_mem hi,hs])
  have he := mergeCost defect {i} (s.erase i) (hc _) (hc _) (by simp)
  have hu : {i} ∪ s.erase i = insert i (s.erase i) := by ext; simp
  rw [hu,insert_erase hi,sum_singleton,sum_singleton,sub_self,abs_zero,add_zero] at he
  have hsum : ∑ j ∈ s, ‖v j‖ ≤ 3 * ‖v i‖ := by
    simpa [hs] using sum_le_card_nsmul s (fun j => ‖v j‖) ‖v i‖ hm
  have hn := norm_sum_le (s.erase i) v
  rw [sum_erase_eq_sub (f := fun j => ‖v j‖) hi] at hn
  have hne : ‖∑ j ∈ s.erase i, v j‖ ≤ (2/3) * ∑ j ∈ s, ‖v j‖ := by linarith
  linarith only [he,hp,mul_le_mul_of_nonneg_left hne hδ]

theorem quadCost
    (hδ : 0 ≤ δ)
    (defect : ∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖)
    (hv : ∀ i, C (v i)) (hc : ∀ s : Finset ι, C (∑ i ∈ s, v i))
    (s : Finset ι) (hs : s.card = 4) :
    |F (∑ i ∈ s, v i) - ∑ i ∈ s, F (v i)| ≤
      δ * ‖∑ i ∈ s, v i‖ + δ * ∑ i ∈ s, ‖v i‖ := by
  classical
  obtain ⟨t,ht,htc⟩ := exists_subset_card_eq (s := s) (show 2 ≤ s.card by omega)
  have hu : (s \ t).card = 2 := by rw [card_sdiff ht,hs,htc]
  have he := mergeCost defect t (s \ t) (hc _) (hc _) disjoint_sdiff_self_right
  rw [union_sdiff_of_subset ht] at he
  have hp := (pairCost defect hv t htc).trans
    (mul_le_mul_of_nonneg_left (norm_sum_le t v) hδ)
  have hq := (pairCost defect hv (s \ t) hu).trans
    (mul_le_mul_of_nonneg_left (norm_sum_le (s \ t) v) hδ)
  have hr := congrArg (fun a : ℝ => δ*a) (sum_sdiff ht (f := fun i => ‖v i‖))
  dsimp at hr
  linarith only [hr,he,hp,hq]

end Trees

section LowRank

open Finset

private def Side (r : ℕ) (p a e : ℝ) : Prop :=
  p ≤ a ∧ (r = 1 → e ≤ 0) ∧ (r = 2 → e ≤ p) ∧
    (r = 3 → e ≤ p + 2/3*a) ∧ (r = 4 → e ≤ p + a)

private theorem combine {r s : ℕ} {p a b e f K : ℝ} (hp : 0 ≤ p)
    (hr : 0 < r) (hs : 0 < s) (h : r+s ≤ 5)
    (hK : 0 ≤ K) (k : 3 ≤ r+s → 1/2 ≤ K) (l : 4 ≤ r+s → 1 ≤ K)
    (m : 5 ≤ r+s → 4/3 ≤ K) (x : Side r p a e) (y : Side s p b f) :
    e+f ≤ K*(a+b) := by
  have hn := add_nonneg (hp.trans x.1) (hp.trans y.1)
  rcases x with ⟨xp,x1,x2,x3,x4⟩
  rcases y with ⟨yp,y1,y2,y3,y4⟩
  by_cases h5 : 5 ≤ r+s
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (m h5) hn)
    have hc : r = 1 ∧ s = 4 ∨ r = 2 ∧ s = 3 ∨ r = 3 ∧ s = 2 ∨ r = 4 ∧ s = 1 := by omega
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · linarith [x1 rfl,y4 rfl]
    · linarith [x2 rfl,y3 rfl]
    · linarith [x3 rfl,y2 rfl]
    · linarith [x4 rfl,y1 rfl]
  by_cases h4 : 4 ≤ r+s
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (l h4) hn)
    have hc : r = 1 ∧ s = 3 ∨ r = 2 ∧ s = 2 ∨ r = 3 ∧ s = 1 := by omega
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · linarith [x1 rfl,y3 rfl]
    · linarith [x2 rfl,y2 rfl]
    · linarith [x3 rfl,y1 rfl]
  by_cases h3 : 3 ≤ r+s
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (k h3) hn)
    have hc : r = 1 ∧ s = 2 ∨ r = 2 ∧ s = 1 := by omega
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · linarith [x1 rfl,y2 rfl]
    · linarith [x2 rfl,y1 rfl]
  exact (add_nonpos (x1 (by omega)) (y1 (by omega))).trans (mul_nonneg hK hn)

variable {ι X : Type*} [NormedAddCommGroup X]
  {C : X → Prop} {δ : ℝ} {F : X → ℝ} {v : ι → X}

private theorem sideCost (hδ : 0 ≤ δ)
    (defect : ∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖)
    (hv : ∀ i, C (v i)) (hc : ∀ s : Finset ι, C (∑ i ∈ s, v i))
    (s : Finset ι) :
    Side s.card (δ * ‖∑ i ∈ s, v i‖) (δ * ∑ i ∈ s, ‖v i‖)
      |F (∑ i ∈ s, v i) - ∑ i ∈ s, F (v i)| := by
  refine ⟨mul_le_mul_of_nonneg_left (norm_sum_le s v) hδ,?_,pairCost defect hv s,
    tripleCost hδ defect hv hc s,quadCost hδ defect hv hc s⟩
  intro h
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  simp

theorem smallTreeBound
    (zero : C 0) (add : ∀ x y, C x → C y → C (x+y))
    (pointed : ∀ x y, C x → C y → x+y = 0 → x = 0)
    (hδ : 0 ≤ δ) (hf : F 0 = 0)
    (defect : ∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ δ * ‖x+y‖)
    (hv : ∀ i, C (v i)) (s t : Finset ι)
    (h : s.card+t.card ≤ 5) (K : ℝ) (hK : 0 ≤ K)
    (k : 3 ≤ s.card+t.card → 1/2 ≤ K) (l : 4 ≤ s.card+t.card → 1 ≤ K)
    (m : 5 ≤ s.card+t.card → 4/3 ≤ K)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i) :
    |∑ i ∈ s, F (v i) - ∑ i ∈ t, F (v i)| ≤
      K * δ * ((∑ i ∈ s, ‖v i‖) + ∑ i ∈ t, ‖v i‖) := by
  classical
  have hc (u : Finset ι) : C (∑ i ∈ u, v i) := by
    induction u using Finset.induction_on with
    | empty => simpa using zero
    | @insert i u hi ih => rw [sum_insert hi]; exact add _ _ (hv i) ih
  by_cases hz : ∑ i ∈ s, v i = 0
  · have he (u : Finset ι) (hu : ∑ i ∈ u, v i = 0) : ∑ i ∈ u, F (v i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hvi := pointed _ _ (hv i) (hc (u.erase i)) ((add_sum_erase u v hi).trans hu)
      rw [hvi,hf]
    rw [he s hz,he t (eq.symm.trans hz),sub_zero,abs_zero]
    exact mul_nonneg (mul_nonneg hK hδ) (add_nonneg
      (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _))
  have hs : 0 < s.card := card_pos.mpr (nonempty_of_ne_empty (by intro e; simp [e] at hz))
  have ht : 0 < t.card := card_pos.mpr (nonempty_of_ne_empty (by intro e; simp [e] at eq; exact hz eq))
  have x := sideCost hδ defect hv hc s
  rw [eq] at x
  have z := combine (mul_nonneg hδ (norm_nonneg _)) hs ht h hK k l m
    x (sideCost hδ defect hv hc t)
  rw [mul_assoc K, mul_add δ]
  refine le_trans ?_ z
  rw [abs_sub_comm (F (∑ i ∈ t, v i)) (∑ i ∈ s, F (v i))]
  exact abs_sub_le _ _ _

variable [NormedSpace ℝ X] [Module.Finite ℝ X]

theorem lowRankBound (C : X → Prop) (zero : C 0)
    (sm : ∀ (a : ℝ) (x : X), 0 ≤ a → C x → C (a • x))
    (add : ∀ x y, C x → C y → C (x+y))
    (pointed : ∀ x y, C x → C y → x+y = 0 → x = 0)
    (dim : Module.finrank ℝ X ≤ 4) (K : ℝ) (hK : 0 ≤ K)
    (k : 2 ≤ Module.finrank ℝ X → 1/2 ≤ K)
    (l : 3 ≤ Module.finrank ℝ X → 1 ≤ K)
    (m : 4 ≤ Module.finrank ℝ X → 4/3 ≤ K) :
    ConeBound C K := by
  intro F δ hd hom defect
  have hf : F 0 = 0 := by simpa using hom 0 0 le_rfl zero
  apply ofSmallRelations C sm F hom (K*δ) (mul_nonneg hK hd)
  intro s t v hv h eq
  exact (le_abs_self _).trans (smallTreeBound zero add pointed hd hf defect hv s t
    (by omega) K hK (fun _ => k (by omega)) (fun _ => l (by omega))
    (fun _ => m (by omega)) eq)

end LowRank

theorem diagonalBound (n : ℕ) (hn : n ≤ 4) (K : ℝ) (hK : 0 ≤ K)
    (k : 2 ≤ n → 1/2 ≤ K) (l : 3 ≤ n → 1 ≤ K) (m : 4 ≤ n → 4/3 ≤ K) :
    ConeBound (fun x : Fin n → ℝ => 0 ≤ x) K := by
  refine lowRankBound _ le_rfl ?_ ?_ ?_ ?_ K hK ?_ ?_ ?_
  · exact fun a x ha hx i => mul_nonneg ha (hx i)
  · exact fun x y hx hy i => add_nonneg (hx i) (hy i)
  · intro x y hx hy h
    funext i
    have a : 0 ≤ x i := hx i
    have b : 0 ≤ y i := hy i
    have c : x i + y i = 0 := congrFun h i
    change x i = 0
    linarith
  · simpa using hn
  · simpa using k
  · simpa using l
  · simpa using m

theorem upperThree : ConeBound (fun x : Fin 3 → ℝ => 0 ≤ x) 1 := by
  apply diagonalBound <;> norm_num

theorem upperFour : ConeBound (fun x : Fin 4 → ℝ => 0 ≤ x) (4/3) := by
  apply diagonalBound <;> norm_num

theorem retractBound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : X → Prop} {E : Y → Prop} {K : ℝ}
    (p : Y →ₗ[ℝ] X) (j : X →ₗ[ℝ] Y)
    (hp : ∀ y, E y → C (p y)) (hj : ∀ x, C x → E (j x))
    (hn : ∀ y, ‖p y‖ ≤ ‖y‖) (hi : ∀ x, ‖j x‖ = ‖x‖)
    (hr : ∀ x, p (j x) = x) (h : ConeBound E K) : ConeBound C K := by
  intro F δ hd hom defect
  have hhom : ∀ (t : ℝ) y, 0 ≤ t → E y → F (p (t • y)) = t * F (p y) := by
    intro t y ht hy
    rw [map_smul,hom _ _ ht (hp _ hy)]
  have hdef : ∀ y z, E y → E z →
      |F (p (y+z)) - F (p y) - F (p z)| ≤ δ * ‖y+z‖ := by
    intro y z hy hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn (y+z)) hd)
    rw [map_add]
    exact defect _ _ (hp _ hy) (hp _ hz)
  obtain ⟨l,hl⟩ := h (fun y => F (p y)) δ hd hhom hdef
  refine ⟨l.comp j,fun x hx => ?_⟩
  simpa only [hr,hi,LinearMap.comp_apply] using hl (j x) (hj x hx)

theorem coordinateRestriction {n m : ℕ} (h : n ≤ m) (K : ℝ)
    (b : ConeBound (fun x : Fin m → ℝ => 0 ≤ x) K) :
    ConeBound (fun x : Fin n → ℝ => 0 ≤ x) K := by
  let p : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i => x (Fin.castLE h i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let j : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i => if hi : i.val < n then x ⟨i.val,hi⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases hi : i.val < n <;> simp [hi]
      map_smul' := by
        intro a x
        funext i
        by_cases hi : i.val < n <;> simp [hi] }
  have hr (x) : p (j x) = x := by
    funext i
    change (if hi : i.val < n then x ⟨i.val,hi⟩ else 0) = x i
    simp [i.isLt]
  have hn (x) : ‖p x‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (Fin.castLE h i)
  refine retractBound p j (fun y hy i => hy (Fin.castLE h i)) ?_ hn ?_ hr b
  · intro x hx i
    change 0 ≤ if hi : i.val < n then x ⟨i.val,hi⟩ else 0
    split
    · exact hx _
    · exact le_rfl
  · intro x
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) ?_
    · intro i
      change ‖if hi : i.val < n then x ⟨i.val,hi⟩ else 0‖ ≤ ‖x‖
      split
      · exact norm_le_pi_norm _ _
      · rw [norm_zero]; exact norm_nonneg _
    · simpa only [hr] using hn (j x)

end

end ConeStability.Diagonal
