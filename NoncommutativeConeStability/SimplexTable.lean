import NoncommutativeConeStability.SimplexCertificates

noncomputable section
namespace ConeStability.SimplexFamily

theorem certificateFour : Certified 1 0.487 0.451 1.161030 := by
  refine realize _ (1/2) _ _ _ 1.10242497 1.10242498 0.8270614
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro P n a b d
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [a,b,d]

theorem certificateEight : Certified 2 0.366 0.341 1.181006 := by
  refine realize _ (1/3) _ _ _ 1.23720615 1.23720616 0.8250528
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro P n a b d
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [a,b,d]

theorem certificateSixteen : Certified 3 0.270 0.250 1.192975 := by
  refine realize _ (1/4) _ _ _ 1.31845079 1.3184508 0.8242539
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro P n a b d
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [a,b,d]

theorem certificateThirtyTwo : Certified 4 0.179 0.164 1.200944 := by
  refine realize _ (1/5) _ _ _ 1.37253398 1.37253399 0.8237377
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro P n a b d
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [a,b,d]

theorem certificateSixtyFour : Certified 5 0.050 0.045 1.206631 := by
  refine realize _ (1/6) _ _ _ 1.41101386 1.41101387 0.8233129
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro P n a b d
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [a,b,d]

theorem certificateOneTwentyEight : Certified 6 0 0 1.207106 := by
  refine realize _ (1/7) _ _ _ 1.41421356 1.41421357 0.8273268
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro P n a b d
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [a,b,d]

end ConeStability.SimplexFamily
