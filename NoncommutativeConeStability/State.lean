import NoncommutativeConeStability.Effects
import NoncommutativeConeStability.Constants
import NoncommutativeConeStability.EffectTrees
import NoncommutativeConeStability.Expanders
import NoncommutativeConeStability.Trees
import NoncommutativeConeStability.Separation

namespace ConeStability.Effects
open Finset Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {C E : X → Prop} {u : X} {v : X → ℝ} {ε b : ℝ}

def WeightedUpper (E : X → Prop) (v : X → ℝ) (b : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → X) (p : ι → ℝ),
    (∀ i, E (x i)) → (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    ∑ i, p i * v (x i) ≤ ‖∑ i, p i • x i‖ + b

theorem weighted_conic (h : WeightedUpper E v b)
    {ι : Type} [Fintype ι] (x : ι → X) (p : ι → ℝ)
    (hx : ∀ i, E (x i)) (hp : ∀ i, 0 ≤ p i) :
    ∑ i, p i * (v (x i) - b) ≤ ‖∑ i, p i • x i‖ := by
  classical
  let s := ∑ i, p i
  have hs : 0 ≤ s := sum_nonneg (fun i _ => hp i)
  rcases hs.eq_or_lt with e|e
  · have hz (i : ι) : p i = 0 :=
      le_antisymm ((single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)).trans_eq e.symm)
        (hp i)
    simp [hz]
  have k := h ι x (fun i => s⁻¹*p i) hx
    (fun i => mul_nonneg (inv_pos.mpr e).le (hp i))
    (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ e.ne')
  simp only [mul_assoc,mul_smul,← Finset.mul_sum,← Finset.smul_sum,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr e)] at k
  have d := mul_le_mul_of_nonneg_left k e.le
  rw [mul_inv_cancel_left₀ e.ne',mul_add,mul_inv_cancel_left₀ e.ne'] at d
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul]
  change _ - s*b ≤ _
  linarith

theorem cone_sum (a : ConeData C E) {ι : Type*} (s : Finset ι)
    (x : ι → X) (h : ∀ i, C (x i)) : C (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using a.zero
  | @insert i s hi ih => rw [sum_insert hi]; exact a.add _ _ (h i) ih

/-- The cone of all finite lower tests, enlarged by positive slack. -/
private def Tests (C E : X → Prop) (w : X → ℝ) (z : X × ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (p : ι → ℝ) (y : X),
    (∀ i, E (x i)) ∧ (∀ i, 0 ≤ p i) ∧ C y ∧
    z.1 = (∑ i, p i • x i) + y ∧ z.2 = ∑ i, p i * w (x i)

private theorem tests_add (a : ConeData C E) (w : X → ℝ) (z t : X × ℝ)
    (hz : Tests C E w z) (ht : Tests C E w t) : Tests C E w (z+t) := by
  obtain ⟨ι,fi,x,p,y,hx,hp,hy,e,f⟩ := hz
  obtain ⟨κ,fk,d,q,r,hd,hq,hr,g,k⟩ := ht
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim x d,Sum.elim p q,y+r,?_,?_,a.add _ _ hy hr,?_,?_⟩
  · rintro (i|i)
    · exact hx i
    exact hd i
  · rintro (i|i)
    · exact hp i
    exact hq i
  · simp only [Prod.fst_add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,e,g]
    abel
  simp [Fintype.sum_sum_type,f,k]

private theorem tests_scale (a : ConeData C E) (w : X → ℝ) (t : ℝ) (ht : 0 < t)
    (z : X × ℝ) (hz : Tests C E w z) : Tests C E w (t • z) := by
  obtain ⟨ι,fi,x,p,y,hx,hp,hy,e,f⟩ := hz
  refine ⟨ι,fi,x,fun i => t*p i,t • y,hx,
    fun i => mul_nonneg ht.le (hp i),a.scale _ _ ht.le hy,?_,?_⟩
  · simp [e,mul_smul,smul_add,Finset.smul_sum]
  simp [f,mul_assoc,Finset.mul_sum]

private theorem tests_slack (w : X → ℝ) {x : X} (hx : C x) : Tests C E w (x,0) := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,x,fun i => i.elim,fun i => i.elim,
    hx,by simp,by simp⟩

private theorem tests_single (a : ConeData C E) (w : X → ℝ) {x : X} (hx : E x) :
    Tests C E w (x,w x) := by
  exact ⟨Unit,inferInstance,fun _ => x,fun _ => 1,0,fun _ => hx,fun _ => one_pos.le,
    a.zero,by simp,by simp⟩

theorem uniform_lower (a : ConeData C E) (o : OrderUnit C u)
    (h : WeightedUpper E v b) :
    ∃ ρ, IsState E u ρ ∧ ∀ x, E x → v x - ρ x ≤ b := by
  let w := fun x => v x - b
  obtain ⟨τ,hτ⟩ := state_exists a o
  let s : ConvexCone ℝ (X × ℝ) :=
    { carrier := {z | Tests C E w z}
      add_mem' := fun z hz t ht => tests_add a w z t hz ht
      smul_mem' := tests_scale a w }
  let D : Submodule ℝ (X × ℝ) :=
    { carrier := {z | z.1 = τ z.1 • u}
      zero_mem' := by simp
      add_mem' := by
        intro z t hz ht
        change z.1 = τ z.1 • u at hz
        change t.1 = τ t.1 • u at ht
        change z.1+t.1 = τ (z.1+t.1) • u
        rw [map_add,add_smul,← hz,← ht]
      smul_mem' := by
        intro c z hz
        change z.1 = τ z.1 • u at hz
        change c • z.1 = τ (c • z.1) • u
        rw [map_smul,smul_eq_mul,mul_smul,← hz] }
  let f : (X × ℝ) →ₗ[ℝ] ℝ :=
    τ.comp (LinearMap.fst ℝ X ℝ) - LinearMap.snd ℝ X ℝ
  have nonneg : ∀ z : D, (z : X × ℝ) ∈ s → 0 ≤ f z := by
    rintro ⟨⟨d,r⟩,(hd : d = τ d • u)⟩ hz
    obtain ⟨ι,fi,x,p,y,hx,hp,hy,e,k⟩ := (show Tests C E w (d,r) from hz)
    change d = _ at e
    change r = _ at k
    have cp := cone_sum a univ (fun i => p i • x i)
      (fun i => a.scale _ _ (hp i) ((a.effects _).mp (hx i)).1)
    have cd : C d := e.symm ▸ a.add _ _ cp hy
    have t := state_positive a hτ d cd
    have norm : ‖d‖ = τ d := by
      calc
        _ = ‖τ d • u‖ := congrArg norm hd
        _ = τ d := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t,o.norm,mul_one]
    have le := a.mono _ _ cp hy
    rw [← e,norm] at le
    change 0 ≤ τ d - r
    rw [sub_nonneg,k]
    exact (weighted_conic h x p hx hp).trans le
  have dense : ∀ z : X × ℝ, ∃ t : D, (t : X × ℝ) + z ∈ s := by
    rintro ⟨x,r⟩
    refine ⟨⟨(‖x‖ • u,-r),?_⟩,?_⟩
    · change ‖x‖ • u = τ (‖x‖ • u) • u
      rw [map_smul,smul_eq_mul,hτ.1,mul_one]
    change Tests C E w (‖x‖ • u + x,-r+r)
    rw [neg_add_cancel]
    exact tests_slack w ((o.ball x _).mp le_rfl).1
  obtain ⟨g,ext,pos⟩ := riesz_extension s (f.toPMap D) nonneg dense
  let ρ := g.comp (LinearMap.inl ℝ X ℝ)
  have axis (r : ℝ) : g (0,r) = -r := by
    have k : g (0,r) = τ 0 - r := ext ⟨(0,r),by change (0:X) = τ 0 • u; simp⟩
    simpa using k
  refine ⟨ρ,⟨?_,?_⟩,?_⟩
  · have k : g (u,0) = τ u - 0 := ext ⟨(u,0),by change u = τ u • u; rw [hτ.1,one_smul]⟩
    change g (u,0) = 1
    rw [k,hτ.1,sub_zero]
  · intro x hx
    exact pos (x,0) (tests_slack w ((a.effects _).mp hx).1)
  intro x hx
  have k := pos (x,w x) (tests_single a w hx)
  rw [show (x,w x) = (x,0) + ((0,w x) : X × ℝ) by simp,map_add,axis] at k
  change 0 ≤ g (x,0) + -(v x - b) at k
  change v x - g (x,0) ≤ b
  linarith

theorem complement_bound (i : IntervalData E u) (h : Input E u v ε)
    {ρ : X →ₗ[ℝ] ℝ} (hs : IsState E u ρ) (l : ∀ x, E x → v x - ρ x ≤ b) :
    ∀ x, E x → |v x - ρ x| ≤ b + 2*ε := by
  intro x hx
  have d := h.defect (u-x) x (i.compl x hx) hx (by simpa using i.unit)
  rw [sub_add_cancel] at d
  have c := l _ (i.compl x hx)
  rw [map_sub,hs.1] at c
  rw [abs_le]
  constructor <;> linarith [abs_le.mp d,abs_le.mp h.near,l x hx]

theorem weighted_state (a : ConeData C E) (o : OrderUnit C u)
    (h : Input E u v ε) (w : WeightedUpper E v b) :
    ∃ ρ, IsState E u ρ ∧ Continuous ρ ∧ ∀ x, E x → |v x - ρ x| ≤ b+2*ε := by
  obtain ⟨ρ,hρ,hr⟩ := uniform_lower a o w
  exact ⟨ρ,hρ,state_continuous a o hρ,complement_bound (interval_of_unit a o) h hρ hr⟩

theorem radial_input (a : ConeData C E) (o : OrderUnit C u) (h : Input E u v ε)
    {x : X} (hx : E x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |v (s • x) - s*v x| ≤ (1+s)*ε := by
  have i := interval_of_unit a o
  have bd (y : X) (hy : E y) : |v y| ≤ 1+2*ε := by
    rw [abs_of_nonneg (h.nonneg y hy)]
    exact h.upper i y hy
  obtain ⟨z,hz⟩ := effect_ray a h.defect ((abs_nonneg _).trans h.near) bd hx
  have k := hz 1 ⟨one_pos.le,le_rfl⟩
  rw [one_smul,one_mul] at k
  have d := abs_le.mp k
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hz s hs),
    mul_le_mul_of_nonneg_left d.1 hs.1,mul_le_mul_of_nonneg_left d.2 hs.1]

theorem diff_le_one (a : ConeData C E) (o : OrderUnit C u) {x y : X}
    (hx : E x) (hy : E y) : ‖x-y‖ ≤ 1 := by
  have i := interval_of_unit a o
  rw [o.ball,one_smul,show u+(x-y) = (u-y)+x by abel,show u-(x-y) = (u-x)+y by abel]
  exact ⟨a.add _ _ ((a.effects _).mp (i.compl y hy)).1 ((a.effects _).mp hx).1,
    a.add _ _ ((a.effects _).mp (i.compl x hx)).1 ((a.effects _).mp hy).1⟩

theorem merge_three (a : ConeData C E) (h : Input E u v ε)
    {x y z d : X} (hx : C x) (hy : C y) (hz : C z)
    (hd : E d) (eq : x+y+z = d) : v x + v y ≤ v d + 2*ε := by
  subst d
  have parts {p q : X} (hp : C p) (hq : C q) (e : E (p+q)) : E p ∧ E q := by
    have k := ((a.effects _).mp e).2
    have m := a.mono q p hq hp
    rw [add_comm] at m
    exact ⟨(a.effects _).mpr ⟨hp,(a.mono p q hp hq).trans k⟩,
      (a.effects _).mpr ⟨hq,m.trans k⟩⟩
  obtain ⟨hxy,ez⟩ := parts (a.add _ _ hx hy) hz hd
  obtain ⟨ex,ey⟩ := parts hx hy hxy
  linarith [(abs_le.mp (h.defect _ _ ex ey hxy)).1,
    (abs_le.mp (h.defect _ _ hxy ez hd)).1,h.nonneg _ ez]

noncomputable def shifted (u : X) (R : ℝ) (x : X) := (R+1)⁻¹ • (R • u + x)

theorem shift_effect (a : ConeData C E) (o : OrderUnit C u) {R : ℝ} (hr : 1 ≤ R)
    {x : X} (hx : ‖x‖ ≤ 1) : E (shifted u R x) := by
  apply scaled_member a ((o.ball _ _).mp (hx.trans hr)).1 (by linarith)
  have e : ‖R • u‖ = R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ R),o.norm,mul_one]
  linarith [norm_add_le (R • u) x]

private theorem pair_algebra {R t e p m z y V A B : ℝ}
    (hr : 1 ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : 0 ≤ e)
    (hp : 2*z ≤ A-B + p + 4*e)
    (hm : p ≤ y+e)
    (hy : y - ((R+1)⁻¹*(2*t))*m ≤ (1+(R+1)⁻¹*(2*t))*e)
    (hz : (R+1)⁻¹*V-z ≤ (1+(R+1)⁻¹)*e) (hu : m ≤ 1+e) :
    V ≤ t + (4*(R+1)+3)*e + (R+1)/2*(A-B) := by
  have h : 0 < R+1 := by linarith
  have eq := mul_inv_cancel₀ h.ne'
  have k : 2*((R+1)⁻¹*V) ≤ A-B + ((R+1)⁻¹*(2*t))*m +
      (8+(R+1)⁻¹*(2*t)+2*(R+1)⁻¹)*e := by linarith
  have l := mul_le_mul_of_nonneg_left k h.le
  linarith [congrArg (fun r : ℝ => r*V) eq,congrArg (fun r : ℝ => r*t*m) eq,
    congrArg (fun r : ℝ => r*t*e) eq,congrArg (fun r : ℝ => r*e) eq,
    mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_right ht' he]

/-- The two copies of a single effect, centered at the same mean. -/
theorem paired_vertex (a : ConeData C E) (o : OrderUnit C u) (h : Input E u v ε)
    {R : ℝ} (hr : 1 ≤ R) {M x : X} (hM : E M) (hx : E x) :
    v x ≤ ‖M‖ + (4*(R+1)+3)*ε +
      (R+1)/2*(v (shifted u R (x-M)) - v (shifted u R (M-x))) := by
  let t := ‖M‖
  let s := (R+1)⁻¹
  have ht : 0 ≤ t := norm_nonneg M
  have ht' : t ≤ 1 := ((a.effects _).mp hM).2
  have hT : 0 < R+1 := by linarith
  have hs : 0 ≤ s := (inv_pos.mpr hT).le
  have eq : s*(R+1) = 1 := inv_mul_cancel₀ hT.ne'
  have scale {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ R+1) : s*r ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs lo,(mul_le_mul_of_nonneg_left hi hs).trans_eq eq⟩
  have i := interval_of_unit a o
  have em := scale_effect a i.unit (scale (show 0 ≤ R-t by linarith) (by linarith))
  have ep := scale_effect a i.unit (scale (show 0 ≤ R+t by linarith) (by linarith))
  have h2 := scale (show 0 ≤ 2*t by linarith) (by linarith)
  have e2 := scale_effect a i.unit h2
  have cx := a.scale _ _ hs ((a.effects x).mp hx).1
  have cz := a.scale _ _ hs ((o.ball M t).mp le_rfl).2
  have pm := shift_effect a o hr (diff_le_one a o hx hM)
  have mp := shift_effect a o hr (diff_le_one a o hM hx)
  have p := merge_three a h ((a.effects _).mp em).1 cx cz pm (by
    change (s*(R-t)) • u + s • x + s • (t • u - M) = s • (R • u + (x-M))
    rw [mul_smul,← smul_add,← smul_add,sub_smul]
    congr 1
    abel)
  have m := merge_three a h ((a.effects _).mp mp).1 cx cz ep (by
    change s • (R • u + (M-x)) + s • x + s • (t • u - M) = (s*(R+t)) • u
    rw [mul_smul,← smul_add,← smul_add,add_smul]
    congr 1
    abel)
  have add : (s*(R-t)) • u + (s*(2*t)) • u = (s*(R+t)) • u := by
    rw [← add_smul,show s*(R-t)+s*(2*t) = s*(R+t) by ring]
  have d := h.defect _ _ em e2 (by rwa [add])
  rw [add] at d
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs,by nlinarith⟩
  refine pair_algebra (p := v ((s*(R+t)) • u) - v ((s*(R-t)) • u))
    (m := v u) (z := v (s • x)) (y := v ((s*(2*t)) • u)) hr ht ht'
    ((abs_nonneg _).trans h.near) ?_ ?_ (abs_le.mp (radial_input a o h i.unit h2)).2 ?_ ?_
  · linarith
  · linarith [(abs_le.mp d).2]
  · change s*v x-v (s • x) ≤ (1+s)*ε
    linarith [(abs_le.mp (radial_input a o h hx hs')).1]
  linarith [(abs_le.mp h.near).2]

section Paired

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P D : Y → Prop} {e : Y} {R : ℝ}

noncomputable def pairedPort (e : Y) (R t : ℝ) (x : Y) :=
  (R+1)⁻¹ • ((R/2) • e + t • x)

theorem port_effect (a : ConeData P D) (o : OrderUnit P e) (hr : 1 ≤ R)
    {x : Y} {t : ℝ} (hx : |t| * ‖x‖ ≤ R/2) : D (pairedPort e R t x) := by
  have k : ‖t • x‖ ≤ R/2 := by rwa [norm_smul,Real.norm_eq_abs]
  apply scaled_member a ((o.ball _ _).mp k).1 (by linarith)
  have h : ‖(R/2) • e‖ = R/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ R/2),o.norm,mul_one]
  linarith [norm_add_le ((R/2) • e) (t • x)]

theorem port_mean (e x y : Y) (R t : ℝ) :
    (2:ℝ)⁻¹ • (pairedPort e R (2*t) x + pairedPort e R (2*t) y) = pairedPort e R t (x+y) := by
  unfold pairedPort
  rw [← smul_add,smul_comm (2:ℝ)⁻¹,add_add_add_comm,← smul_add (2*t),
    ← two_smul ℝ ((R/2) • e),smul_add (2:ℝ)⁻¹,
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),mul_smul,
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem port_tree (a : ConeData P D) (o : OrderUnit P e) (hr : 1 ≤ R)
    {k : ℕ} {B : ℝ} {x : Y} {A : (Y → ℝ) → ℝ} (fan : Fan k B x A)
    (t : ℝ) (ht : |t| * B ≤ R/2) :
    Average D k (pairedPort e R t x)
      (fun f => A (fun z => f (pairedPort e R (2^k*t) z)) / 2^k) := by
  induction fan generalizing t with
  | leaf h =>
    have p := port_effect a o hr ((mul_le_mul_of_nonneg_left h (abs_nonneg t)).trans ht)
    simpa using Average.leaf p
  | @join k B x y A B' l r il ir =>
    have h : |2*t| * (B/2) ≤ R/2 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    have d := Average.pair (il (2*t) h) (ir (2*t) h)
    rw [port_mean] at d
    convert d using 1
    funext f
    rw [pow_succ,mul_assoc]
    ring

theorem port_root (a : ConeData P D) (o : OrderUnit P e) (hr : 1 ≤ R)
    {x : Y} {A : (Y → ℝ) → ℝ} (fan : Fan 4 R x A) (hx : ‖x‖ ≤ 1)
    {t : ℝ} (ht : |t| = 1) :
    Root D 3 (shifted e R (t • x))
      (fun f => A (fun z => f (pairedPort e R (8*t) z)) / 8) := by
  refine ⟨shift_effect a o hr (by rw [norm_smul,Real.norm_eq_abs,ht,one_mul]; exact hx),?_⟩
  cases fan with
  | @join k B x y A B' l r =>
    have h : |t| * (R/2) ≤ R/2 := by rw [ht,one_mul]
    refine ⟨_,_,_,_,port_tree a o hr l t h,port_tree a o hr r t h,?_,?_⟩
    · unfold pairedPort shifted
      rw [← smul_add,add_add_add_comm,← add_smul,add_halves,smul_add t]
    intro f
    norm_num
    ring

omit [NormedSpace ℝ Y] in
theorem fan_sub {k : ℕ} {B : ℝ} {x : Y} {A : (Y → ℝ) → ℝ}
    (fan : Fan k B x A) (f g : Y → ℝ) :
    A (fun y => f y - g y) = A f - A g := by
  induction fan with
  | leaf => rfl
  | join l r il ir => dsimp only; rw [il,ir]; ring

/-- Use the same fan twice. Reversing every load exchanges the two leaf tests. -/
theorem paired_roots (a : ConeData P D) (o : OrderUnit P e) (hr : 1 ≤ R)
    {I : Type} [Fintype I] (x : I → Y) (hx : ∀ i, ‖x i‖ ≤ 1)
    (A : I → (Y → ℝ) → ℝ) (fan : ∀ i, Fan 4 R (x i) (A i))
    (cancel : ∀ f : Y → ℝ, (∀ z, f (-z) = -f z) → ∑ i, A i f = 0) :
    ∃ L U : I → (Y → ℝ) → ℝ,
      (∀ i, Root D 3 (shifted e R (x i)) (L i)) ∧
      (∀ i, Root D 3 (shifted e R (-x i)) (U i)) ∧
      ∀ f, ∑ i, L i f = ∑ i, U i f := by
  let L := fun i (f : Y → ℝ) => A i (fun z => f (pairedPort e R 8 z)) / 8
  let U := fun i (f : Y → ℝ) => A i (fun z => f (pairedPort e R (-8) z)) / 8
  refine ⟨L,U,fun i => ?_,fun i => ?_,fun f => ?_⟩
  · simpa [L] using port_root a o hr (fan i) (hx i) (show |(1:ℝ)|=1 by norm_num)
  · simpa [U] using port_root a o hr (fan i) (hx i) (show |(-1:ℝ)|=1 by norm_num)
  let p := fun z => f (pairedPort e R 8 z)
  let n := fun z => f (pairedPort e R (-8) z)
  have odd (z : Y) : p (-z) - n (-z) = -(p z - n z) := by
    simp [p,n,pairedPort,neg_smul,smul_neg]
  have eq := cancel (fun z => p z - n z) odd
  simp only [fun i => fan_sub (fan i) p n,sum_sub_distrib,sub_eq_zero] at eq
  change ∑ i, A i p / 8 = ∑ i, A i n / 8
  rw [← sum_div,← sum_div,eq]

variable {w : Y → ℝ} {I : Type} [Fintype I]

theorem paired_cost (a : ConeData P D) (o : OrderUnit P e) (h : Input D e w ε)
    (hr : 1 ≤ R) {M x : Y} (hM : D M) (hx : D x)
    {L U : (Y → ℝ) → ℝ} (l : Root D 3 (shifted e R (x-M)) L)
    (r : Root D 3 (shifted e R (M-x)) U) :
    w x ≤ ‖M‖ + (17*(R+1)+3)*ε + (R+1)/2*(L w - U w) := by
  have p := rootCost a h.defect l
  have n := rootCost a h.defect r
  norm_num at p n
  have k := sub_le_sub (abs_le.mp p).2 (abs_le.mp n).1
  linarith [paired_vertex a o h hr hM hx,
    mul_le_mul_of_nonneg_left k (show 0 ≤ R+1 by linarith)]

theorem paired_sum (a : ConeData P D) (o : OrderUnit P e) (h : Input D e w ε)
    (hr : 1 ≤ R) (x : I → Y) (hx : ∀ i, D (x i))
    {M : Y} (hM : D M) (hm : (Fintype.card I : ℝ) • M = ∑ i, x i)
    (L U : I → (Y → ℝ) → ℝ)
    (l : ∀ i, Root D 3 (shifted e R (x i - M)) (L i))
    (r : ∀ i, Root D 3 (shifted e R (-(x i - M))) (U i))
    (cancel : ∀ f, ∑ i, L i f = ∑ i, U i f) :
    ∑ i, w (x i) ≤ ‖∑ i, x i‖ + (Fintype.card I : ℝ)*((17*(R+1)+3)*ε) := by
  have p (i : I) := paired_cost a o h hr hM (hx i) (l i)
    (show Root D 3 (shifted e R (M-x i)) (U i) by simpa only [neg_sub] using r i)
  have k := sum_le_sum (s := univ) (fun i _ => p i)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,cancel w,sub_self,mul_zero,add_zero,
    sum_const,card_univ,nsmul_eq_mul,mul_add] at k
  rw [← hm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact k

def EmpiricalUpper (D : Y → Prop) (w : Y → ℝ) (b : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    ∀ (I : Type) [Fintype I], Fintype.card I = n →
    ∀ x : I → Y, (∀ i, D (x i)) → ∑ i, w (x i) ≤ ‖∑ i, x i‖ + n*b

open Filter Topology

theorem empirical_bound (a : ConeData P D) (o : OrderUnit P e) (h : Input D e w ε)
    (hr : 1 ≤ R) (supply : FlowSupply Y 4 R) :
    EmpiricalUpper D w ((17*(R+1)+3)*ε) := by
  intro N
  obtain ⟨n,hn,flow⟩ := supply 0 N
  refine ⟨n,hn,?_⟩
  intro I _ size x hx
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  let M := (n:ℝ)⁻¹ • ∑ i, x i
  have hM : D M := by
    apply scaled_member a (cone_sum a univ x (fun i => ((a.effects _).mp (hx i)).1)) pn
    calc
      _ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : I, (1:ℝ) := sum_le_sum (fun i _ => ((a.effects _).mp (hx i)).2)
      _ = n := by simp [size]
  have hm : (Fintype.card I : ℝ) • M = ∑ i, x i := by
    rw [size]
    exact smul_inv_smul₀ pn.ne' _
  have hc (i : I) := diff_le_one a o (hx i) hM
  have hz : ∑ i, (x i - M) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,hm,sub_self]
  have estimate (η : ℝ) (hη : 0 < η) :
      ∑ i, w (x i) ≤ ‖∑ i, x i‖ + (n:ℝ)*((17*(R+η+1)+3)*ε) := by
    obtain ⟨A,ha,cancel⟩ := flow I (by simpa using size) (fun i => x i-M) hc hz η hη
    have hR : 1 ≤ R+η := by linarith
    obtain ⟨L,U,l,r,c⟩ := paired_roots a o hR _ hc A ha cancel
    rw [← size]
    exact paired_sum a o h hR x hx hM hm L U l r c
  have ct : Continuous (fun η : ℝ => ‖∑ i, x i‖ + (n:ℝ)*((17*(R+η+1)+3)*ε)) :=
    continuous_const.add (continuous_const.mul
      (((continuous_const.mul ((continuous_const.add continuous_id).add continuous_const)).add
        continuous_const).mul continuous_const))
  have lim := (ct.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  simp only [add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun η hp => estimate η hp)

/-- Rounding the multiplicities down only decreases the positive sum in order. -/
theorem empirical_weighted (a : ConeData P D) (o : OrderUnit P e) (h : Input D e w ε)
    (emp : EmpiricalUpper D w b) : WeightedUpper D w b := by
  classical
  intro J _ x p hx hp mass
  let W := ∑ i, p i * w (x i)
  let Z := ∑ i, p i • x i
  let m := Fintype.card J
  let B := 1+2*ε
  have i := interval_of_unit a o
  by_contra! bad
  have gap : 0 < W - (‖Z‖+b) := sub_pos.mpr bad
  obtain ⟨N,hN⟩ := exists_nat_gt ((m:ℝ)*B/(W-(‖Z‖+b)))
  obtain ⟨n,hn,est⟩ := emp N
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  let k := fun j => ⌊(n:ℝ)*p j⌋₊
  have le (j : J) : (k j : ℝ) ≤ n*p j := Nat.floor_le (mul_nonneg pn.le (hp j))
  let V := Σ j, Fin (k j)
  have size : Fintype.card V ≤ n := by
    have s := sum_le_sum (s := univ) (fun j _ => le j)
    rw [← mul_sum,mass,mul_one] at s
    simp only [V,Fintype.card_sigma,Fintype.card_fin]
    exact_mod_cast s
  let U := V ⊕ Fin (n-Fintype.card V)
  let z : U → Y := Sum.elim (fun j => x j.1) (fun _ => 0)
  have hz : ∀ j, D (z j) := by
    rintro (j|j)
    · exact hx j.1
    exact i.zero
  have d := est U (by simp [U,Nat.add_sub_of_le size]) z hz
  simp only [U,V,z,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma,
    sum_const,card_univ,Fintype.card_fin,smul_zero,add_zero] at d
  have small : ‖∑ j, (k j : ℝ) • x j‖ ≤ (n:ℝ)*‖Z‖ := by
    have c := cone_sum a univ (fun j => (k j : ℝ) • x j)
      (fun j => a.scale _ _ (Nat.cast_nonneg _) ((a.effects _).mp (hx j)).1)
    have r := cone_sum a univ (fun j => ((n:ℝ)*p j-k j) • x j)
      (fun j => a.scale _ _ (sub_nonneg.mpr (le j)) ((a.effects _).mp (hx j)).1)
    have l := a.mono _ _ c r
    simp only [← sum_add_distrib,← add_smul,add_sub_cancel,mul_smul,← smul_sum,
      norm_smul,Real.norm_eq_abs,abs_of_pos pn] at l
    exact l
  have cost (j : J) : (n:ℝ)*(p j*w (x j)) ≤ (k j : ℝ)*w (x j)+B := by
    have lt : (n:ℝ)*p j < k j + 1 := Nat.lt_floor_add_one _
    have q : w (x j) ≤ B := h.upper i _ (hx j)
    linarith [mul_le_mul_of_nonneg_right lt.le (h.nonneg _ (hx j))]
  have total := sum_le_sum (s := univ) (fun j _ => cost j)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at total
  have rem := mul_nonneg (Nat.cast_nonneg (n-Fintype.card V) : (0:ℝ) ≤ _)
    (h.nonneg 0 i.zero)
  simp only [← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul] at d
  have lt := (div_lt_iff₀ gap).mp (hN.trans (Nat.cast_lt.mpr hn))
  unfold W Z m at lt
  unfold V at rem
  linarith only [lt,total,small,d,rem]

theorem weighted_bound (a : ConeData P D) (o : OrderUnit P e) (h : Input D e w ε)
    (hr : 1 ≤ R) (supply : FlowSupply Y 4 R) :
    WeightedUpper D w ((17*(R+1)+3)*ε) :=
  empirical_weighted a o h (empirical_bound a o h hr supply)

theorem direct_state (a : ConeData P D) (o : OrderUnit P e)
    (hr : 1 ≤ R) (supply : FlowSupply Y 4 R) :
    StateBound D e (17*(R+1)+5) := by
  intro w δ h
  obtain ⟨ρ,hs,_,hu⟩ := weighted_state a o h (weighted_bound a o h hr supply)
  exact ⟨ρ,hs,fun x hx => (hu x hx).trans_eq (by ring)⟩

theorem state_compression (a : ConeData P D) (o : OrderUnit P e)
    (supply : FlowSupply Y 4 (radius 16)) : StateBound D e (17*scale 16+5) := by
  have hr : 1 ≤ radius 16 := by
    rw [radius,le_div_iff₀ radiusSixteen.1]
    unfold gap
    rw [one_mul]
    exact (sub_le_self _ (by positivity)).trans (by norm_num)
  rw [scale,add_comm (1:ℝ)]
  exact direct_state a o hr supply

theorem expander_state (a : ConeData P D) (o : OrderUnit P e)
    (G : Expanders.MSS 4) (T : ∀ i, Expanders.TraceBase Y (Fin (G.order i))) :
    StateBound D e (17*scale 16+5) :=
  state_compression a o (Expanders.degreeSixteen G T)

end Paired

section Algebra

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

def Effect (x : selfAdjoint A) : Prop := Positive x ∧ ‖x‖ ≤ 1

omit [Nontrivial A] in
theorem algebra_cone : ConeData (Positive (A := A)) Effect := by
  refine ⟨show (0:A) ≤ 0 from le_rfl,fun _ _ => pos_add,?_,fun _ _ => norm_left,fun _ => Iff.rfl⟩
  intro t x ht hx
  change 0 ≤ t • x.val
  exact smul_nonneg ht hx

theorem algebra_order_unit : OrderUnit (Positive (A := A)) (1 : selfAdjoint A) := by
  refine ⟨show ‖(1:A)‖ = 1 from norm_one,?_⟩
  intro x t
  change ‖x.val‖ ≤ t ↔ 0 ≤ t • (1:A) + x.val ∧ 0 ≤ t • (1:A) - x.val
  rw [← Algebra.algebraMap_eq_smul_one,add_comm _ x.val,← neg_le_iff_add_nonneg,sub_nonneg,
    ← map_neg,algebraMap_le_iff_le_spectrum x.property,le_algebraMap_iff_spectrum_le x.property]
  constructor
  · intro h
    have k (r : ℝ) (hr : r ∈ spectrum ℝ x.val) : -t ≤ r ∧ r ≤ t := by
      apply abs_le.mp
      rw [← Real.norm_eq_abs]
      exact (spectrum.norm_le_norm_of_mem hr).trans h
    exact ⟨fun r hr => (k r hr).1,fun r hr => (k r hr).2⟩
  rintro ⟨l,r⟩
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum x.property with p|p
  · exact r _ p
  exact neg_le_neg_iff.mp (l _ p)

theorem algebra_indirect {K : ℝ} (hk : 0 ≤ K) (k : ConeBound (Positive (A := A)) K) :
    StateBound Effect (1 : selfAdjoint A) (4+8*K) :=
  order_unit_state_bound algebra_cone algebra_order_unit hk k

theorem algebra_state (G : Expanders.MSS 4)
    (T : ∀ i, Expanders.TraceBase (selfAdjoint A) (Fin (G.order i))) :
    StateBound Effect (1 : selfAdjoint A) (17*scale 16+5) :=
  expander_state algebra_cone algebra_order_unit G T

theorem algebra_state_strict (G : Expanders.MSS 4)
    (T : ∀ i, Expanders.TraceBase (selfAdjoint A) (Fin (G.order i))) :
    ∃ K : ℝ, K < 153.815 ∧ StateBound Effect (1 : selfAdjoint A) K :=
  ⟨_,stateConstant,algebra_state G T⟩

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
theorem complex_extension (ρ : selfAdjoint A →ₗ[ℝ] ℝ) (hρ : Continuous ρ) :
    ∃ f : A →L[ℂ] ℂ, ∀ x : selfAdjoint A, f x.val = (ρ x : ℂ) := by
  let l := realPart.mkContinuous 1 (fun x : A => by simpa using realPart.norm_le x)
  let g : selfAdjoint A →L[ℝ] ℝ := ⟨ρ,hρ⟩
  let f : A →L[ℂ] ℂ := (g.comp l).extendTo𝕜
  refine ⟨f,fun x => ?_⟩
  change (ρ (realPart x.val) : ℂ) - Complex.I * (ρ (realPart (Complex.I • x.val)) : ℂ) = _
  have hx : IsSelfAdjoint x.val := x.property
  rw [realPart_I_smul,hx.imaginaryPart,neg_zero,map_zero,Complex.ofReal_zero,
    mul_zero,sub_zero,show realPart x.val = x from Subtype.ext hx.coe_realPart]

theorem complex_state {ρ : selfAdjoint A →ₗ[ℝ] ℝ}
    (hs : IsState Effect (1 : selfAdjoint A) ρ) :
    ∃ f : A →L[ℂ] ℂ, f 1 = 1 ∧ (∀ x : A, 0 ≤ x → ∃ t : ℝ, 0 ≤ t ∧ f x = t) ∧
      ∀ x : selfAdjoint A, f x.val = (ρ x : ℂ) := by
  obtain ⟨f,hf⟩ := complex_extension ρ (state_continuous algebra_cone algebra_order_unit hs)
  refine ⟨f,?_,?_,hf⟩
  · exact (hf 1).trans (by rw [hs.1,Complex.ofReal_one])
  intro x hx
  let y : selfAdjoint A := ⟨x,hx.isSelfAdjoint⟩
  exact ⟨ρ y,state_positive algebra_cone hs y hx,hf y⟩

theorem general_state (G : Expanders.MSS 4)
    (T : ∀ i, Expanders.TraceBase (selfAdjoint A) (Fin (G.order i)))
    {v : selfAdjoint A → ℝ} (h : Input Effect (1 : selfAdjoint A) v ε) :
    ∃ f : A →L[ℂ] ℂ, f 1 = 1 ∧ (∀ x : A, 0 ≤ x → ∃ t : ℝ, 0 ≤ t ∧ f x = t) ∧
      ∀ x : selfAdjoint A, Effect x → ‖(v x : ℂ) - f x.val‖ ≤ (17*scale 16+5)*ε := by
  obtain ⟨ρ,hs,hu⟩ := algebra_state G T v ε h
  obtain ⟨f,hf,hp,eq⟩ := complex_state hs
  refine ⟨f,hf,hp,fun x hx => ?_⟩
  rw [eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hu x hx

def Sharp (x : selfAdjoint A) : Prop := x.val * x.val = x.val

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
theorem sharp_compl (x : selfAdjoint A) (hx : Sharp x) : Sharp (1-x) := by
  change (1-x.val)*(1-x.val) = 1-x.val
  rw [mul_sub,mul_one,sub_mul,one_mul,show x.val*x.val=x.val from hx,sub_self,sub_zero]

omit [Nontrivial A] in
theorem sharp_effect (x : selfAdjoint A) (hx : Sharp x) : Effect x := by
  have p (y : selfAdjoint A) (hy : Sharp y) : 0 ≤ y.val := by
    have k := star_mul_self_nonneg y.val
    rw [(show IsSelfAdjoint y.val from y.property).star_eq,show y.val*y.val=y.val from hy] at k
    exact k
  refine ⟨p x hx,(CStarAlgebra.norm_le_one_iff_of_nonneg _ (p x hx)).mpr ?_⟩
  exact sub_nonneg.mp (p _ (sharp_compl x hx))


omit [PartialOrder A] [StarOrderedRing A] in
theorem finite_spectrum [FiniteDimensional ℝ A] (x : A) : (spectrum ℝ x).Finite := by
  obtain ⟨p,hp,hz⟩ := IsIntegral.of_finite ℝ x
  change Polynomial.aeval x p = 0 at hz
  apply (Polynomial.finite_setOf_isRoot hp.ne_zero).subset
  intro r hr
  have k := spectrum.subset_polynomial_aeval x p (show p.eval r ∈ _ from ⟨r,hr,rfl⟩)
  rw [hz] at k
  change p.eval r = 0
  simpa using k

theorem sharp_digit [FiniteDimensional ℝ A] : DigitStep (Effect (A := A)) Sharp := by
  intro x hx
  let f : ℝ → ℝ := fun r => if 1/2 ≤ r then 1 else 0
  let g : ℝ → ℝ := fun r => 2*r-f r
  have finite := finite_spectrum x.val
  have sx : IsSelfAdjoint x.val := x.property
  have hg (r : ℝ) (hr : r ∈ spectrum ℝ x.val) : 0 ≤ g r ∧ g r ≤ 1 := by
    have lo := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) x.val sx).mp hx.1 r hr
    have hi := (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans hx.2)
    unfold g f
    split <;> constructor <;> linarith
  have hp : 0 ≤ cfc g x.val := cfc_nonneg (fun r hr => (hg r hr).1)
  refine ⟨⟨cfc f x.val,cfc_predicate f x.val⟩,⟨cfc g x.val,hp.isSelfAdjoint⟩,?_,?_,?_⟩
  · change cfc f x.val * cfc f x.val = cfc f x.val
    rw [← cfc_mul f f x.val (finite.continuousOn _) (finite.continuousOn _)]
    apply cfc_congr
    intro r _
    dsimp [f]
    split <;> norm_num
  · exact ⟨hp,(CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mpr
      (cfc_le_one g x.val (fun r hr => (hg r hr).2))⟩
  apply Subtype.ext
  change (2:ℝ) • x.val = cfc f x.val + cfc g x.val
  rw [← cfc_add x.val f g (finite.continuousOn _) (finite.continuousOn _),
    ← cfc_const_mul_id (2:ℝ) x.val sx]
  apply cfc_congr
  intro r _
  dsimp [g]
  ring

theorem sharp_data [FiniteDimensional ℝ A] :
    ProjectionData Effect Sharp (1 : selfAdjoint A) :=
  ⟨sharp_effect,show (1:A)*1 = 1 from one_mul _,sharp_compl,sharp_digit⟩

theorem algebra_projection_bridge [FiniteDimensional ℝ A] {c : ℝ} (hc : 0 ≤ c)
    (pc : ProjectionBound (Sharp (A := A)) c) :
    StateBound Effect (1 : selfAdjoint A) (2*c+6) := by
  letI : FiniteDimensional ℝ (selfAdjoint A) :=
    FiniteDimensional.of_injective (selfAdjoint.submodule ℝ A).subtype
      (selfAdjoint.submodule ℝ A).subtype_injective
  exact order_unit_projection_bound algebra_cone algebra_order_unit sharp_data hc pc

omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A] in
theorem sharp_sum {p q : selfAdjoint A} (hp : Sharp p) (hq : Sharp q) :
    Sharp (p+q) ↔ p.val*q.val = 0 := by
  change (p.val+q.val)*(p.val+q.val) = p.val+q.val ↔ _
  change p.val*p.val = p.val at hp
  change q.val*q.val = q.val at hq
  rw [add_mul,mul_add,mul_add,hp,hq,← add_assoc,add_right_cancel_iff,add_assoc,
    add_eq_left]
  constructor
  · intro k
    have l := congrArg (fun z => p.val*z) k
    have r := congrArg (fun z => z*p.val) k
    dsimp only at l r
    rw [mul_add,← mul_assoc,hp,mul_zero] at l
    rw [add_mul,mul_assoc,mul_assoc,hp,zero_mul] at r
    have eq : p.val*q.val = q.val*p.val :=
      add_right_cancel (l.trans (by rw [add_comm]; exact r.symm))
    rw [← eq,← two_smul ℝ] at k
    exact (smul_eq_zero.mp k).resolve_left (by norm_num)
  intro k
  have t := congrArg star k
  rw [star_mul,(show IsSelfAdjoint p.val from p.property).star_eq,
    (show IsSelfAdjoint q.val from q.property).star_eq,star_zero] at t
  simp [k,t]

end Algebra

section Reverse

variable {F : X → ℝ} {δ : ℝ}

def ConeError (C : X → Prop) (F : X → ℝ) (δ : ℝ) : Prop :=
  ∀ x y, C x → C y → |F (x+y) - F x - F y| ≤ δ*‖x+y‖

private def CostRep (C : X → Prop) (F : X → ℝ) (δ : ℝ) (x : X) (t : ℝ) : Prop :=
  ∃ p n, C p ∧ C n ∧ p-n = x ∧ |F p| + |F n| + δ*(‖p‖+‖n‖) ≤ t

private theorem rep_add (a : ConeData C E) (hd : 0 ≤ δ) (d : ConeError C F δ)
    {x y : X} {s t : ℝ} (hx : CostRep C F δ x s) (hy : CostRep C F δ y t) :
    CostRep C F δ (x+y) (2*(s+t)) := by
  obtain ⟨p,n,hp,hn,rfl,b⟩ := hx
  obtain ⟨q,m,hq,hm,rfl,c⟩ := hy
  refine ⟨p+q,n+m,a.add _ _ hp hq,a.add _ _ hn hm,by abel,?_⟩
  have k (x y : X) (cx : C x) (cy : C y) :
      |F (x+y)| ≤ |F x| + |F y| + δ*‖x+y‖ := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (d x y cx cy),le_abs_self (F x),le_abs_self (F y),
      neg_le_abs (F x),neg_le_abs (F y)]
  linarith [k p q hp hq,k n m hn hm,mul_le_mul_of_nonneg_left (norm_add_le p q) hd,
    mul_le_mul_of_nonneg_left (norm_add_le n m) hd,abs_nonneg (F p),abs_nonneg (F q),
    abs_nonneg (F n),abs_nonneg (F m)]

private theorem rep_ray (a : ConeData C E) (hom : Homogeneous C F)
    {p n : X} (hp : C p) (hn : C n) {t r : ℝ} (ht : 0 ≤ t)
    (h : t * (|F p|+|F n|+δ*(‖p‖+‖n‖)) ≤ r) : CostRep C F δ (t • (p-n)) r := by
  refine ⟨t • p,t • n,a.scale _ _ ht hp,a.scale _ _ ht hn,(smul_sub t p n).symm,?_⟩
  rw [hom _ _ ht hp,hom _ _ ht hn,abs_mul,abs_mul,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht]
  linarith

private theorem rep_coordinate (a : ConeData C E) (o : OrderUnit C u)
    (hd : 0 ≤ δ) (hom : Homogeneous C F) (φ : X →ₗ[ℝ] ℝ) (hc : Continuous φ)
    (z : X) : ∃ l : X →ₗ[ℝ] ℝ, ∀ x, E x → CostRep C F δ (φ x • z) (l x) := by
  obtain ⟨p,n,hp,hn,_,_,rfl⟩ := generating_of_unit a o z
  obtain ⟨j⟩ := jordan_exists a o hc
  let B := |F p|+|F n|+δ*(‖p‖+‖n‖)
  have hb : 0 ≤ B := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg hd (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine ⟨B • (j.pos+j.neg),fun x hx => ?_⟩
  have k : |φ x| ≤ j.pos x+j.neg x := by
    rw [j.split x,abs_le]
    constructor <;> linarith [j.pos_nonneg x hx,j.neg_nonneg x hx]
  have m := mul_le_mul_of_nonneg_right k hb
  change CostRep C F δ _ (B*(j.pos x+j.neg x))
  rcases le_total 0 (φ x) with h|h
  · rw [abs_of_nonneg h] at m
    exact rep_ray a hom hp hn h (m.trans_eq (mul_comm _ _))
  rw [abs_of_nonpos h] at m
  rw [show φ x • (p-n) = -φ x • (n-p) by rw [neg_smul,← smul_neg,neg_sub]]
  apply rep_ray a hom hn hp (neg_nonneg.mpr h)
  rw [add_comm (|F n|),add_comm ‖n‖]
  exact m.trans_eq (mul_comm _ _)

/-- No a priori boundedness of the homogeneous input is needed. -/
theorem finite_majorant [FiniteDimensional ℝ X] (a : ConeData C E) (o : OrderUnit C u)
    (hd : 0 ≤ δ) (hom : Homogeneous C F) (d : ConeError C F δ) :
    ∃ l : X →ₗ[ℝ] ℝ, ∀ x, E x → |F x| ≤ l x := by
  classical
  let B := Module.finBasis ℝ X
  have hz : F 0 = 0 := by simpa using hom 0 0 le_rfl a.zero
  have ind (s : Finset (Fin (Module.finrank ℝ X))) :
      ∃ l : X →ₗ[ℝ] ℝ, ∀ x, E x →
        CostRep C F δ (∑ i ∈ s, B.coord i x • B i) (l x) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0,fun x _ => ⟨0,0,a.zero,a.zero,by simp,by simp [hz]⟩⟩
    | @insert i s hi ih =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨m,hm⟩ := rep_coordinate a o hd hom (B.coord i)
        (B.coord i).continuous_of_finiteDimensional (B i)
      refine ⟨(2:ℝ) • (m+l),fun x hx => ?_⟩
      rw [sum_insert hi]
      exact rep_add a hd d (hm x hx) (hl x hx)
  obtain ⟨l,hl⟩ := ind univ
  refine ⟨l,fun x hx => ?_⟩
  obtain ⟨p,n,hp,hn,eq,b⟩ := hl x hx
  have h : p-n=x := eq.trans (B.sum_repr x)
  have e := d x n ((a.effects x).mp hx).1 hn
  rw [← sub_eq_iff_eq_add.mp h] at e
  rw [abs_le]
  constructor <;> linarith [abs_le.mp e,le_abs_self (F p),neg_le_abs (F p),
    le_abs_self (F n),neg_le_abs (F n),mul_nonneg hd (norm_nonneg n)]

theorem state_to_cone [FiniteDimensional ℝ X] (a : ConeData C E) (o : OrderUnit C u)
    {K : ℝ} (bound : StateBound E u K) : ConeBound C K := by
  intro F δ hd hom d
  obtain ⟨l,hl⟩ := finite_majorant a o hd hom d
  obtain ⟨τ,hτ⟩ := state_exists a o
  let m := l+τ
  let N := F u + m u
  have p : 0 < N := by
    change 0 < F u + (l u + τ u)
    linarith [hτ.1,(abs_le.mp (hl u (interval_of_unit a o).unit)).1]
  let w := fun x => N⁻¹*(F x + m x)
  have hi : Input E u w (N⁻¹*δ) := by
    have p' := inv_pos.mpr p
    refine ⟨?_,?_,?_⟩
    · intro x hx
      apply mul_nonneg p'.le
      change 0 ≤ F x + (l x + τ x)
      linarith [(abs_le.mp (hl x hx)).1,hτ.2 x hx]
    · change |N⁻¹*N - 1| ≤ _
      rw [inv_mul_cancel₀ p.ne',sub_self,abs_zero]
      exact mul_nonneg p'.le hd
    intro x y hx hy hxy
    have e : w (x+y) - w x - w y = N⁻¹*(F (x+y)-F x-F y) := by
      unfold w
      rw [map_add]
      ring
    rw [e,abs_mul,abs_of_pos p']
    apply mul_le_mul_of_nonneg_left _ p'.le
    exact (d x y ((a.effects _).mp hx).1 ((a.effects _).mp hy).1).trans
      ((mul_le_mul_of_nonneg_left ((a.effects _).mp hxy).2 hd).trans_eq (mul_one δ))
  obtain ⟨ρ,_,hr⟩ := bound w _ hi
  let L := N • ρ - m
  have unit (x : X) (hx : E x) : |F x - L x| ≤ K*δ := by
    have b := mul_le_mul_of_nonneg_left (hr x hx) p.le
    rw [← abs_of_pos p,← abs_mul] at b
    rw [abs_of_pos p,mul_sub,show N*w x = F x + m x by exact mul_inv_cancel_left₀ p.ne' _,
      mul_left_comm N K,mul_inv_cancel_left₀ p.ne'] at b
    change |F x - (N*ρ x - m x)| ≤ _
    rw [show F x - (N*ρ x - m x) = F x + m x - N*ρ x by ring]
    exact b
  refine ⟨L,fun x hx => ?_⟩
  by_cases e : x = 0
  · have hz : F 0 = 0 := by simpa using hom 0 0 le_rfl a.zero
    simp [e,hz]
  have h := norm_pos_iff.mpr e
  have k := unit _ (scaled_member a hx h le_rfl)
  rw [hom _ _ (inv_pos.mpr h).le hx,map_smul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr h)] at k
  exact ((inv_mul_le_iff₀ h).mp k).trans_eq (mul_comm _ _)

theorem algebra_reverse {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Nontrivial A] [FiniteDimensional ℝ A] {K : ℝ}
    (h : StateBound Effect (1 : selfAdjoint A) K) : ConeBound (Positive (A := A)) K := by
  letI : FiniteDimensional ℝ (selfAdjoint A) :=
    FiniteDimensional.of_injective (selfAdjoint.submodule ℝ A).subtype
      (selfAdjoint.submodule ℝ A).subtype_injective
  exact state_to_cone algebra_cone algebra_order_unit h

end Reverse

noncomputable section MatrixBounds
open Trees FiveRays.Bloch
open scoped Matrix.L2OpNorm ComplexOrder Matrix

local instance matrixUnital (n : ℕ) : CStarAlgebra (Mat n) where
  norm_mul_self_le := CStarRing.norm_mul_self_le

theorem restrict_matrix {n : ℕ} {K : ℝ} (h : ConeBound (@psd n) K) :
    ConeBound (Positive (A := Mat n)) K := by
  apply (saIffPositive K).mp
  intro F δ hd hom add
  let G := fun x : Mat n => F (realProjection x)
  have proj (x : Mat n) (hx : psd x) : saCone (realProjection x) := by
    unfold saCone
    rwa [fixed hx]
  have hg (t : ℝ) (x : Mat n) (ht : 0 ≤ t) (hx : psd x) : G (t • x) = t*G x := by
    unfold G
    rw [map_smul,hom _ _ ht (proj x hx)]
  have err (x y : Mat n) (hx : psd x) (hy : psd y) :
      |G (x+y)-G x-G y| ≤ δ*‖x+y‖ := by
    have d := add _ _ (proj _ hx) (proj _ hy)
    unfold G
    rw [map_add]
    have eq : ‖realProjection x + realProjection y‖ = ‖x+y‖ := by
      change ‖(realProjection x).val + (realProjection y).val‖ = _
      rw [fixed hx,fixed hy]
    rwa [eq] at d
  obtain ⟨l,hl⟩ := h G δ hd hg err
  let L : selfAdjoint (Mat n) →ₗ[ℝ] Mat n :=
    { toFun := Subtype.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨l.comp L,fun x hx => ?_⟩
  have d := hl x.val hx
  unfold G at d
  rw [show realProjection x.val = x from Subtype.ext (fixed hx)] at d
  exact d

theorem matrix_two_state :
    StateBound Effect (1 : selfAdjoint (Mat 2)) (4+8*(20009/15027)) :=
  algebra_indirect (by norm_num) (restrict_matrix Two.matrixUpper)

theorem matrix_three_state :
    StateBound Effect (1 : selfAdjoint (Mat 3)) (116/5) := by
  rw [show (116:ℝ)/5 = 4+8*(12/5) by norm_num]
  exact algebra_indirect (by norm_num) matrixThree

theorem matrix_four_state :
    StateBound Effect (1 : selfAdjoint (Mat 4)) (1016/35) := by
  rw [show (1016:ℝ)/35 = 4+8*(219/70) by norm_num]
  exact algebra_indirect (by norm_num) matrixFour

theorem matrix_projection {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 ≤ c)
    (pc : ProjectionBound (Sharp (A := Mat n)) c) :
    StateBound Effect (1 : selfAdjoint (Mat n)) (2*c+6) :=
  algebra_projection_bridge hc pc

theorem matrix_projection_state {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 ≤ c)
    (pc : ∀ (w : selfAdjoint (Mat n) → ℝ) (δ : ℝ), Input Sharp 1 w δ → w 0 = 0 →
      ∃ ρ, IsState Effect (1 : selfAdjoint (Mat n)) ρ ∧
        ∀ x, Sharp x → |w x - ρ x| ≤ c*δ) :
    StateBound Effect (1 : selfAdjoint (Mat n)) (c+4) :=
  projection_state_bridge (interval_of_unit algebra_cone algebra_order_unit) sharp_data hc pc

theorem matrix_reverse {n : ℕ} [NeZero n] {K : ℝ}
    (h : StateBound Effect (1 : selfAdjoint (Mat n)) K) :
    ConeBound (@psd n) K :=
  extendMatrix ((saIffPositive K).mpr (algebra_reverse h))

theorem matrix_state_lower {n : ℕ} [NeZero n] (hn : 2 ≤ n) {K : ℝ}
    (h : StateBound Effect (1 : selfAdjoint (Mat n)) K) : 41/40 ≤ K :=
  matrix_lower_all hn (matrix_reverse h)

end MatrixBounds
end ConeStability.Effects
