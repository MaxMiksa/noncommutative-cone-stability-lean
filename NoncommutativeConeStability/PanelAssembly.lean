import NoncommutativeConeStability.PanelRows0
import NoncommutativeConeStability.PanelRows50
import NoncommutativeConeStability.PanelRows100
import NoncommutativeConeStability.PanelRows150
import NoncommutativeConeStability.PanelRows200
import NoncommutativeConeStability.PanelRows250
import NoncommutativeConeStability.PanelRows300
import NoncommutativeConeStability.PanelOverlap

noncomputable section
namespace ConeStability.Spike.Data

private theorem join {s a b : Nat} (p : (List.range' s a).all rowOK = true)
    (q : (List.range' (s+a) b).all rowOK = true) :
    (List.range' s (a+b)).all rowOK = true := by
  rw [← List.range'_append_1, List.all_append, p, q]
  rfl

theorem verified (i : Fin 339) : rowOK i.val = true := by
  have h : (List.range' 0 339).all rowOK = true :=
    join (s := 0) (a := 10) (b := 329) rows0 (
    join (s := 10) (a := 10) (b := 319) rows10 (
    join (s := 20) (a := 10) (b := 309) rows20 (
    join (s := 30) (a := 10) (b := 299) rows30 (
    join (s := 40) (a := 10) (b := 289) rows40 (
    join (s := 50) (a := 10) (b := 279) rows50 (
    join (s := 60) (a := 10) (b := 269) rows60 (
    join (s := 70) (a := 10) (b := 259) rows70 (
    join (s := 80) (a := 10) (b := 249) rows80 (
    join (s := 90) (a := 10) (b := 239) rows90 (
    join (s := 100) (a := 10) (b := 229) rows100 (
    join (s := 110) (a := 10) (b := 219) rows110 (
    join (s := 120) (a := 10) (b := 209) rows120 (
    join (s := 130) (a := 10) (b := 199) rows130 (
    join (s := 140) (a := 10) (b := 189) rows140 (
    join (s := 150) (a := 10) (b := 179) rows150 (
    join (s := 160) (a := 10) (b := 169) rows160 (
    join (s := 170) (a := 10) (b := 159) rows170 (
    join (s := 180) (a := 10) (b := 149) rows180 (
    join (s := 190) (a := 10) (b := 139) rows190 (
    join (s := 200) (a := 10) (b := 129) rows200 (
    join (s := 210) (a := 10) (b := 119) rows210 (
    join (s := 220) (a := 10) (b := 109) rows220 (
    join (s := 230) (a := 10) (b := 99) rows230 (
    join (s := 240) (a := 10) (b := 89) rows240 (
    join (s := 250) (a := 10) (b := 79) rows250 (
    join (s := 260) (a := 10) (b := 69) rows260 (
    join (s := 270) (a := 10) (b := 59) rows270 (
    join (s := 280) (a := 10) (b := 49) rows280 (
    join (s := 290) (a := 10) (b := 39) rows290 (
    join (s := 300) (a := 10) (b := 29) rows300 (
    join (s := 310) (a := 10) (b := 19) rows310 (
    join (s := 320) (a := 10) (b := 9) rows320 (
    rows330)))))))))))))))))))))))))))))))))
  exact List.all_eq_true.mp h _ (by simp [i.isLt])

theorem validated (i : Fin 339) :
    accept i (cap i) 35710 = true ∧
    (∀ j ∈ (row i).1, j < 661 ∧ accept i (sep j) 749910 = true) ∧
    (∀ j ∈ (row i).2, j < 661 ∧ accept i (opposite (sep j)) 749910 = true) := by
  simpa only [rowOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
    using verified i

abbrev Label := Option (Bool × Fin 661)

def coeff (i : Fin 339) : Label → L
  | none => cap i
  | some (true,j) => if j.val ∈ (row i).1 then sep j else cap i
  | some (false,j) => if j.val ∈ (row i).2 then opposite (sep j) else cap i

theorem accepted (i : Fin 339) (j : Label) :
    accept i (coeff i j) 749910 = true := by
  obtain ⟨a,b,c⟩ := validated i
  have x : accept i (cap i) 749910 = true := by
    simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at a ⊢
    exact ⟨a.1.trans (by decide), a.2⟩
  rcases j with _|⟨(_|_),k⟩
  · exact x
  · rw [coeff]
    split
    · exact (c _ ‹_›).2
    · exact x
  · rw [coeff]
    split
    · exact (b _ ‹_›).2
    · exact x

theorem known (i : Fin 339) : row i ∈ Masks.rows := by
  have h : i.val < Masks.rows.length := Masks.length.symm ▸ i.isLt
  rw [row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

def panels : Panels (Fin 339) Label where
  form i j := linear (coeff i j)
  slope i j := by
    have h := accepted i j
    simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa only [Int.cast_ofNat] using linear_bound _ 749910 h.1
  cap i := by
    have h := (validated i).1
    simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨none, ?_⟩
    simpa only [Int.cast_ofNat, coeff] using linear_bound _ 35710 h.1
  separate i k := by
    rcases Masks.shared _ _ (known i) (known k) with ⟨j,a,b⟩ | ⟨j,a,b⟩
    · let t : Fin 661 := ⟨j, ((validated i).2.1 j a).1⟩
      refine ⟨some (true,t), some (false,t), fun m => ?_⟩
      simpa only [coeff, t, if_pos a, if_pos b] using linear_opp (sep j) m
    · let t : Fin 661 := ⟨j, ((validated i).2.2 j a).1⟩
      refine ⟨some (false,t), some (true,t), fun m => ?_⟩
      simpa only [coeff, t, if_pos a, if_pos b, opp_opp] using linear_opp (opposite (sep j)) m

theorem assembled : ∃ P : Panels (Fin 339) Label, ∀ (i : Fin 339) (q : Nat),
    q ∈ patch i.val → ∀ j, (height q : ℝ)/1000 ≤ P.form i j (point (vertex q)) := by
  refine ⟨panels, fun i q h j => ?_⟩
  have ok := accepted i j
  simp only [accept, Bool.and_eq_true, good, List.all_eq_true, decide_eq_true_eq] at ok
  exact linear_ge _ _ _ (ok.2 q h)

end ConeStability.Spike.Data
