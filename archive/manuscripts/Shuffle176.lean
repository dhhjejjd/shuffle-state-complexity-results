import Mathlib.Tactic
namespace Shuffle176
theorem improved_budget (h t w m : ℝ) (ht : 0 ≤ t) (th : t ≤ h)
    (sm : h ≤ 11/48) (st : t ≤ 1/16)
    (tests : m ≥ w-4*(h+t)+16*h*t) :
    3*(h+t)/8-2*h*t+(11/128)*m ≥ (11/128)*w := by
  have a := mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr th)
  have b := mul_nonneg ht (sub_nonneg.mpr sm)
  have c := mul_nonneg ht (sub_nonneg.mpr st)
  nlinarith [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr sm),
    mul_nonneg (show 0 ≤ h by linarith) (sub_nonneg.mpr st)]
end Shuffle176
