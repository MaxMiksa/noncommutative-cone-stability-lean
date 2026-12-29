import NoncommutativeConeStability.FlagAvoid

noncomputable section
namespace ConeStability.Flag
open Matrix Finset Wedge Module
open scoped Matrix.L2OpNorm ComplexOrder Matrix
variable {m n k r : ℕ}

theorem signMem {L : Finset (Signs m)} {v : Signs m} (h : v ∈ L) :
    sg v ∈ signSpan L := by
  classical
  exact Submodule.subset_span (show sg v ∈ (↑(L.image sg) : Set (V m)) from
    mem_image_of_mem _ h)

theorem signLe {L : Finset (Signs m)} {U : Space m} :
    signSpan L ≤ U ↔ ∀ v ∈ L, sg v ∈ U := by
  classical
  constructor
  · exact fun h _ hv => h (signMem hv)
  intro h
  rw [signSpan,Submodule.span_le]
  intro v hv
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
  exact h s hs

theorem signMono {L M : Finset (Signs m)} (h : L ⊆ M) : signSpan L ≤ signSpan M :=
  signLe.mpr fun _ hv => signMem (h hv)

structure Prefix (r : ℕ) (P : Set (Signs m)) (L : ℕ → Finset (Signs m)) : Prop where
  size : ∀ i, i ≤ r → (L i).card ≤ i
  dim : ∀ i, i ≤ r → i ≤ finrank ℂ (signSpan (L i))
  nested : ∀ i j, i ≤ j → j ≤ r → L i ⊆ L j
  scope : ∀ i, i ≤ r → ∀ v ∈ L i, v ∈ P

theorem selectSigns (P : Set (Signs m)) (d : r ≤ finrank ℂ (Submodule.span ℂ (sg '' P))) :
    ∃ L, Prefix r P L := by
  classical
  induction r with
  | zero =>
    exact ⟨fun _ => ∅,⟨by simp,fun i hi => hi.trans (Nat.zero_le _),by simp,by simp⟩⟩
  | succ r ih =>
    obtain ⟨L,h⟩ := ih (by omega)
    by_cases full : r+1 ≤ finrank ℂ (signSpan (L r))
    · refine ⟨fun i => L (min i r),⟨fun i _ => (h.size _ (min_le_right _ _)).trans
        (min_le_left _ _),?_,fun i j hij _ => h.nested _ _ (min_le_min_right _ hij)
          (min_le_right _ _),fun i _ => h.scope _ (min_le_right _ _)⟩⟩
      intro i hi
      by_cases e : i ≤ r
      · rw [min_eq_left e]
        exact h.dim i e
      · rw [min_eq_right (by omega : r ≤ i)]
        exact hi.trans full
    have ex : ∃ v ∈ P, sg v ∉ signSpan (L r) := by
      by_contra! z
      apply full
      apply d.trans
      apply Submodule.finrank_mono
      rw [Submodule.span_le]
      rintro _ ⟨v,hv,rfl⟩
      exact z v hv
    obtain ⟨v,hv,out⟩ := ex
    let T := insert v (L r)
    have sub : L r ⊆ T := subset_insert _ _
    have dim : finrank ℂ (signSpan (L r)) < finrank ℂ (signSpan T) := by
      by_contra! c
      have eq := Submodule.eq_of_le_of_finrank_le (signMono sub) c
      apply out
      rw [eq]
      exact signMem (mem_insert_self _ _)
    refine ⟨fun i => if i ≤ r then L i else T,⟨?_,?_,?_,?_⟩⟩
    · intro i hi
      split
      · exact h.size _ (by omega)
      · exact (card_insert_le _ _).trans (by have := h.size r le_rfl; omega)
    · intro i hi
      by_cases a : i ≤ r
      · rw [if_pos a]; exact h.dim _ a
      · rw [if_neg a]
        have := h.dim r le_rfl
        omega
    · intro i j hij hj
      split_ifs with a b
      · exact h.nested _ _ hij b
      · exact (h.nested i r a le_rfl).trans sub
      · omega
      · exact Subset.rfl
    · intro i hi w hw
      split at hw
      · exact h.scope i (by omega) w hw
      · rcases mem_insert.mp hw with e|e
        · exact e.symm ▸ hv
        · exact h.scope r le_rfl w e

def encodeRow (e : Fin m ≃ Paired n k) (t : ℂ) (v : Signs n) : Signs m :=
  by classical exact fun i => decide (row k t v (e i) = -1)

theorem encoded (e : Fin m ≃ Paired n k) {t : ℂ} (ht : t = 1 ∨ t = -1)
    (v : Signs n) (i : Fin m) : sg (encodeRow e t v) i = row k t v (e i) := by
  classical
  rcases rowSigns ht v (e i) with a|a <;> norm_num [sg,encodeRow,a]

theorem rowDimension (e : Fin m ≃ Paired n k) {t : ℂ} (ht : t = 1 ∨ t = -1) :
    finrank ℂ (Submodule.span ℂ (Set.range (row (n := n) k t))) ≤
      finrank ℂ (Submodule.span ℂ (sg '' Set.range (encodeRow e t))) := by
  let f : (Paired n k → ℂ) →ₗ[ℂ] V m :=
    { toFun := fun y i => y (e i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    intro y z h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun h j
  let U := Submodule.span ℂ (Set.range (row (n := n) k t))
  let W := Submodule.span ℂ (sg '' Set.range (encodeRow e t))
  have sub : U ≤ W.comap f := by
    unfold U
    rw [Submodule.span_le]
    rintro _ ⟨v,rfl⟩
    change f (row k t v) ∈ W
    have eq : f (row k t v) = sg (encodeRow e t v) := by
      funext i
      exact (encoded e ht v i).symm
    rw [eq]
    exact Submodule.subset_span ⟨_,⟨v,rfl⟩,rfl⟩
  let g : U →ₗ[ℂ] W := (f.comp U.subtype).codRestrict W (fun y => sub y.property)
  have ig : Function.Injective g := by
    intro a b h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective ig

theorem prefixes (hm : 4*r ≤ m) :
    ∃ (P Q : Set (Signs m)) (L M : ℕ → Finset (Signs m)) (b : ℂ),
      Prefix r P L ∧ Prefix r Q M ∧ ∀ x ∈ P, ∀ y ∈ Q, star (sg x) ⬝ᵥ sg y = b := by
  obtain ⟨n,k,card,_,d,t,c⟩ := pairedFamily hm
  let e : Fin m ≃ Paired n k := Fintype.equivOfCardEq (by rw [Fintype.card_fin,card])
  obtain ⟨L,hL⟩ := selectSigns _ (d.trans (rowDimension e (Or.inl rfl)))
  obtain ⟨M,hM⟩ := selectSigns _ (t.trans (rowDimension e (Or.inr rfl)))
  refine ⟨_,_,L,M,k,hL,hM,?_⟩
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  rw [← c u v]
  apply Fintype.sum_equiv e
  intro i
  simp only [Pi.star_apply,encoded e (Or.inl rfl),encoded e (Or.inr rfl)]

end ConeStability.Flag
