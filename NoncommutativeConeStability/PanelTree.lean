import NoncommutativeConeStability.PanelCode

noncomputable section
namespace ConeStability.Spike.Data

def addVec (x y : L) : L :=
  (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2.1+y.2.2.2.1,x.2.2.2.2+y.2.2.2.2)

theorem point_addVec (x y : L) : point (addVec x y) = point x + point y := by
  funext i
  fin_cases i <;> simp [point,addVec,add_div]

def sameSum (a b c d : Code) : Bool :=
  decide (addVec (vertex a.1) (vertex b.1) = addVec (vertex c.1) (vertex d.1)) &&
  decide (addVec (vertex a.2) (vertex b.2) = addVec (vertex c.2) (vertex d.2))

theorem decode_eq {a b c d : Code} (h : sameSum a b c d = true) :
    decode a + decode b = decode c + decode d := by
  simp only [sameSum, Bool.and_eq_true, decide_eq_true_eq] at h
  apply Prod.ext <;> simp only [decode,Prod.fst_add,Prod.snd_add,← point_addVec,h.1,h.2]

theorem consCloud (v : Code) (s : List Code) :
    cloud (v :: s) = insert (decode v) (cloud s) := by
  ext x
  simp [cloud,or_and_right,exists_or,eq_comm]

def reduce (v w c d : Code) (s : List Code) :=
  c :: d :: s.filter (fun z => z != v && z != w)

theorem divideCloud {v w c d : Code} {s : List Code} (h : sameSum v w c d = true)
    (l : panels.Covered (cloud (v :: reduce v w c d s)))
    (r : panels.Covered (cloud (w :: reduce v w c d s))) :
    panels.Covered (cloud s) := by
  rw [consCloud] at l r
  refine .restrict ?_ (.divide (decode v) (decode w) (Set.Subset.refl _) ?_ l r)
  · rintro x ⟨z,hz,rfl⟩
    by_cases a : z = v
    · exact .inl (by rw [a])
    by_cases b : z = w
    · exact .inr (.inl (by rw [b]))
    exact .inr (.inr ⟨z,by simp [reduce,hz,a,b],rfl⟩)
  rw [decode_eq h,← one_add_one_eq_two]
  exact (Mixture.one (show decode c ∈ cloud (reduce v w c d s) from
    ⟨c,by simp [reduce],rfl⟩)).add (.one ⟨d,by simp [reduce],rfl⟩)

def valid (i q : Nat) : Bool := decide (q = 0 ∨ q ∈ patch i)

theorem lower (i : Fin 339) (q : Nat) (h : valid i q = true) (j : Label) :
    (height q : ℝ)/1000 ≤ panels.form i j (point (vertex q)) := by
  simp only [valid,decide_eq_true_eq] at h
  rcases h with rfl|h
  · have a : vertex 0 = (0,0,0,0,0) := by decide +kernel
    have b : height 0 = 0 := by decide +kernel
    have c : point (vertex 0) = 0 := by rw [a]; funext k; fin_cases k <;> simp [point]
    rw [b,c,map_zero]
    norm_num
  have ok := accepted i j
  simp only [accept, Bool.and_eq_true, good, List.all_eq_true, decide_eq_true_eq] at ok
  exact linear_ge _ _ _ (ok.2 q h)

def fits (i k : Nat) (p : Code) : Bool :=
  valid i p.1 && valid k p.2 && decide (999375 ≤ height p.1 + height p.2)

inductive Tree where
  | done (i k : Nat)
  | fork (v w c d : Code) (left right : Tree)

def Tree.test : Tree → List Code → Bool
  | done i k, s => decide (i < 339) && decide (k < 339) && s.all (fits i k)
  | fork v w c d l r, s =>
    sameSum v w c d && l.test (v :: reduce v w c d s) && r.test (w :: reduce v w c d s)

theorem Tree.sound (t : Tree) (s : List Code) (h : t.test s = true) :
    panels.Covered (cloud s) := by
  induction t generalizing s with
  | done i k =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true] at h
    refine .panel ⟨i,h.1.1⟩ ⟨k,h.1.2⟩ ?_
    rintro x ⟨p,hp,rfl⟩ j l
    have e := h.2 p hp
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at e
    refine le_trans ?_ (add_le_add (lower _ _ e.1.1 j) (lower _ _ e.1.2 l))
    have v : (999375 : ℝ) ≤ height p.1 + (height p.2 : ℝ) := by exact_mod_cast e.2
    unfold gain
    linarith only [v]
  | fork v w c d l r a b =>
    simp only [test,Bool.and_eq_true] at h
    exact divideCloud h.1.1 (a _ h.1.2) (b _ h.2)

end ConeStability.Spike.Data
