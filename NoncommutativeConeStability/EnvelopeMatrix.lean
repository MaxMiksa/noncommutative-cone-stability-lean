import NoncommutativeConeStability.EnvelopeNearPure

noncomputable section
namespace ConeStability.Two.Envelope
open FiveRays.Bloch AxisModel Finset
open scoped Matrix.L2OpNorm ComplexOrder Matrix

variable {F : Square 2 → ℝ} {δ : ℝ}

theorem decodeTrace (X : Square 2) : trace (decode X) = X.trace.re := by
  change trace (unpack X) = _
  rw [tr_eq,unpack_time,Matrix.trace,Fin.sum_univ_two]
  simp only [Matrix.diag_apply,Complex.add_re]
  ring

theorem decodeCone {X : Square 2} (h : psd X) : cone (decode X) :=
  decode_pos (by rw [encode_decode (Matrix.PosSemidef.isHermitian h)]; exact h)

theorem decodeNorm {X : Square 2} (h : psd X) : ‖decode X‖ = ‖X‖ := by
  rw [← encode_norm (decodeCone h),encode_decode (Matrix.PosSemidef.isHermitian h)]

theorem decodeRay {X : Square 2} (h : psd X) (ht : X.trace.re = ‖X‖) :
    Ray (decode X) := by
  have p := positive_norm (decodeCone h)
  rw [decodeNorm h] at p
  have q := decodeTrace X
  rw [tr_eq,ht] at q
  unfold Ray
  rw [vec_norm]
  linarith only [p,q]

theorem projectionNorm {X : Square 2} (h : psd X) (proj : X*X = X)
    (tr : X.trace = 1) : ‖X‖ = 1 := by
  have p : X ≠ 0 := by
    intro e
    simp [e] at tr
  have e : Xᴴ = X := Matrix.PosSemidef.isHermitian h
  have q := Matrix.l2_opNorm_conjTranspose_mul_self X
  rw [e,proj] at q
  nlinarith only [q,norm_pos_iff.mpr p]

private theorem pullback
    (hom : ∀ (r : ℝ) x, 0 ≤ r → psd x → F (r • x) = r * F x)
    (defect : ∀ x y, psd x → psd y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖) :
    let G := fun x => F (encode x)
    (∀ (r : ℝ) x, 0 ≤ r → cone x → G (r • x) = r * G x) ∧
    (∀ x y, cone x → cone y → |G (x+y)-G x-G y| ≤ δ*‖x+y‖) := by
  dsimp only
  constructor
  · intro r x hr hx
    rw [map_smul]
    exact hom _ _ hr (encode_pos hx)
  · intro x y hx hy
    have d := defect _ _ (encode_pos hx) (encode_pos hy)
    rw [← map_add,encode_norm (cone_add hx hy)] at d
    exact d

/-- The approximating functional is on the ambient real matrix space. -/
theorem matrixRayUpper
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → psd x → F (r • x) = r * F x)
    (defect : ∀ x y, psd x → psd y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖) :
    ∃ l : Square 2 →ₗ[ℝ] ℝ, ∀ X, psd X → X.trace.re = ‖X‖ →
      |F X-l X| ≤ 1.3132*δ*‖X‖ := by
  obtain ⟨hg,dg⟩ := pullback hom defect
  obtain ⟨l,hl⟩ := pureUpper (F := fun x => F (encode x)) hd hg dg
  refine ⟨l.comp decode,fun X hx ht => ?_⟩
  have h := hl _ (decodeRay hx ht)
  rw [encode_decode (Matrix.PosSemidef.isHermitian hx),decodeNorm hx] at h
  exact h

theorem matrixPureUpper
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → psd x → F (r • x) = r * F x)
    (defect : ∀ x y, psd x → psd y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖) :
    ∃ l : Square 2 →ₗ[ℝ] ℝ, ∀ X, psd X → X*X = X → X.trace = 1 →
      |F X-l X| ≤ 1.3132*δ := by
  obtain ⟨l,hl⟩ := matrixRayUpper hd hom defect
  refine ⟨l,fun X hx proj tr => ?_⟩
  have n := projectionNorm hx proj tr
  simpa only [n,mul_one] using hl X hx (by rw [tr,n,Complex.one_re])

/-- Uniform distance on trace-one projections only. -/
def pureDistance (f : Square 2 → ℝ) := best fun c =>
  ∃ l : Square 2 →ₗ[ℝ] ℝ, ∀ X, psd X → X*X = X → X.trace = 1 → |f X-l X| ≤ c

/-- The input is still tested on every pair of positive matrices. -/
def pureConstant : ℝ := sSup {d : ℝ | ∃ f : Square 2 → ℝ,
  (∀ (r : ℝ) x, 0 ≤ r → psd x → f (r • x) = r * f x) ∧
  (∀ x y, psd x → psd y → |f (x+y)-f x-f y| ≤ ‖x+y‖) ∧
  d = pureDistance f}

theorem pureConstantUpper : pureConstant ≤ 1.3132 := by
  apply csSup_le
  · refine ⟨pureDistance (fun _ => 0),fun _ => 0,?_,?_,rfl⟩
    · intros; simp
    · intros; simp
  · rintro _ ⟨f,hom,defect,rfl⟩
    apply best_le (by norm_num)
    have h := matrixPureUpper (F := f) (by norm_num : (0:ℝ) ≤ 1) hom
      (by simpa only [one_mul] using defect)
    simpa only [mul_one] using h

theorem matrixNearPure {ι : Type} {v : ι → Square 2}
    (hd : 0 ≤ δ)
    (hom : ∀ (r : ℝ) x, 0 ≤ r → psd x → F (r • x) = r * F x)
    (defect : ∀ x y, psd x → psd y → |F (x+y)-F x-F y| ≤ δ*‖x+y‖)
    (s t : Finset ι) (hv : ∀ i, psd (v i))
    (hs : s.card = 2) (ht : t.card = 3)
    (eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i)
    (mass : 1.99*(∑ i ∈ s, v i).trace.re ≤ (∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) :
    |(∑ i ∈ s, F (v i)) - ∑ i ∈ t, F (v i)| ≤
      1.32*δ*((∑ i ∈ s, ‖v i‖)+(∑ i ∈ t, ‖v i‖)) := by
  obtain ⟨hg,dg⟩ := pullback hom defect
  have n (i) := decodeNorm (hv i)
  have e (i) := encode_decode (Matrix.PosSemidef.isHermitian (hv i))
  have h := nearPure (F := fun x => F (encode x)) hd hg dg s t (v := fun i => decode (v i)) (fun i => decodeCone (hv i)) hs ht
    (by rw [← map_sum,← map_sum,eq])
    (by simpa only [← map_sum,decodeTrace,n] using mass)
  simpa only [n,e] using h

end ConeStability.Two.Envelope
