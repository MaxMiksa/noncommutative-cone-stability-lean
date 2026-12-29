import NoncommutativeConeStability.CycleThirds

noncomputable section
namespace ConeStability.Diagonal.Cycle
open Finset

variable {a d u v w : V}

private theorem exhaust {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (m : Fin 4) :
    m = i ∨ m = j ∨ m = k ∨ m = l := by
  have h : ({i,j,k,l} : Finset (Fin 4)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [ij,ik,il,jk,jl,kl]
  have p : m ∈ ({i,j,k,l} : Finset (Fin 4)) := h.symm ▸ mem_univ m
  simpa using p

private theorem hot (h : Frame a d u v w) (ha : ‖a‖ ≤ 0.08) {i : Fin 4}
    (e : 1.14 < a i+2/3*d i-u i) :
    1.59 < d i ∧ a i+2/3*d i-v i ≤ 1.054 ∧ a i+2/3*d i-w i ≤ 1.054 ∧
      a i+d i/3-w i ≤ 0.47 := by
  have b : a i+d i = u i+v i+w i := congrFun h.balance i
  have z : 0 ≤ u i := h.first i
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [e,z,b,(coord _ i).trans ha,(coord _ i).trans h.one,
      (coord _ i).trans h.two,(coord _ i).trans h.three]

private theorem missed (h : Frame a d u v w) (bad : ¬ Plan a d u v w) :
    ∃ i, d i < u i ∧ d i < 1 := by
  have ne : ¬ u ≤ d := fun e => bad (.flip (.rotate (.contained e)))
  have x : ¬ ∀ i, u i ≤ d i := ne
  push_neg at x
  obtain ⟨i,hi⟩ := x
  exact ⟨i,hi,hi.trans_le ((coord _ i).trans h.one)⟩

theorem twoHot (h : Frame a d u v w) (ha : ‖a‖ ≤ 0.08)
    (hu : ¬ Mild a d u) (hv : ¬ Mild a d v) : Plan a d u v w := by
  apply Classical.byContradiction
  intro bad
  unfold Mild at hu hv
  push_neg at hu hv
  obtain ⟨i,ei⟩ := hu
  obtain ⟨j,ej⟩ := hv
  obtain ⟨di,vi,wi,fi⟩ := hot h ha ei
  obtain ⟨dj,_,wj,fj⟩ := hot h.swap ha ej
  obtain ⟨k,ek⟩ := peak (a+d) (add_nonneg h.left h.right)
  change a k+d k = _ at ek
  have dk : 2.908 < d k := by linarith only [ek,h.high,(coord _ k).trans ha]
  have top (b c : V) (e : a k+d k = b k+c k+w k) (cb : ‖c‖ ≤ 1) :
      a k+2/3*d k-b k ≤ 1.054 := by
    linarith only [e,dk,(coord _ k).trans cb,(coord _ k).trans h.three]
  have uk := top u v (congrFun h.balance k) h.two
  have vk := top v u (congrFun h.swap.balance k) h.one
  have ij : i ≠ j := by intro e; subst j; linarith only [vi,ej]
  have ik : i ≠ k := by intro e; subst i; linarith only [ei,uk]
  have jk : j ≠ k := by intro e; subst j; linarith only [ej,vk]
  obtain ⟨l,_,dl⟩ := missed h bad
  have il : i ≠ l := by intro e; subst l; linarith only [di,dl]
  have jl : j ≠ l := by intro e; subst l; linarith only [dj,dl]
  have kl : k ≠ l := by intro e; subst l; linarith only [dk,dl]
  have all := exhaust ij ik il jk jl kl
  obtain ⟨m,vm,dm⟩ := missed h.swap (fun e => bad (.swap e))
  have ml : m = l := by
    rcases all m with e|e|e|e
    · subst m; linarith only [di,dm]
    · subst m; linarith only [dj,dm]
    · subst m; linarith only [dk,dm]
    exact e
  subst m
  have el : a l+d l = u l+v l+w l := congrFun h.balance l
  have wl : 0 ≤ w l := h.third l
  have ek' : a k+d k = u k+v k+w k := congrFun h.balance k
  have aux (m : Fin 4) : a m+d m/3-w m ≤ 0.47 ∧
      u m-d m/3 ≤ 0.47 ∧ a m+2/3*d m-w m ≤ 1.054 := by
    rcases all m with rfl|rfl|rfl|rfl
    · exact ⟨fi,by linarith only [di,(coord _ m).trans h.one],wi⟩
    · exact ⟨fj,by linarith only [dj,(coord _ m).trans h.one],wj⟩
    · refine ⟨?_,?_,?_⟩ <;> linarith only [dk,ek',(coord _ m).trans h.one,(coord _ m).trans h.two]
    · have zl : 0 ≤ d m := h.right m
      refine ⟨?_,?_,?_⟩ <;> linarith only [dl,vm,el,wl,zl,(coord _ m).trans ha]
  apply bad
  refine thirds h ha (r := 0.47) (s := 1.054) (t := 1.36)
    (by norm_num) (by norm_num) (by norm_num) (fun m => (aux m).1)
    (fun m => (aux m).2.1) (fun m => (aux m).2.2) ?_ (by norm_num)
  intro m
  have eq : a m+d m = u m+v m+w m := congrFun h.balance m
  have z : 0 ≤ u m := h.first m
  linarith only [z,eq,(coord _ m).trans ha,(coord _ m).trans h.two,(coord _ m).trans h.three]

theorem smallRow (h : Frame a d u v w) (ha : ‖a‖ ≤ 0.08) : Plan a d u v w := by
  by_cases x : Mild a d u
  · by_cases y : Mild a d v
    · exact .rotate (twoMild h.rotate ha y x)
    by_cases z : Mild a d w
    · exact twoMild h ha x z
    exact .rotate (twoHot h.rotate ha y z)
  by_cases y : Mild a d v
  · by_cases z : Mild a d w
    · exact .swap (twoMild h.swap ha y z)
    exact .rotate (.rotate (twoHot h.rotate.rotate ha z x))
  exact twoHot h ha x y

end ConeStability.Diagonal.Cycle
