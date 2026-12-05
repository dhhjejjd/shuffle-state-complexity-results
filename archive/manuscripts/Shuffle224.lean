import Mathlib.Tactic
namespace Shuffle224
-- h,t are rank defects divided by N, w is the fraction of cells on moved axes.
theorem joint_budget (h t w m : ℝ) (ht : 0 ≤ t) (th : t ≤ h)
    (small : h ≤ 7/36)
    (tests : m ≥ w-4*(h+t)+16*h*t) :
    3*(h+t)/8-2*h*t+(7/96)*m ≥ (7/96)*w := by
  have a := mul_nonneg ht (sub_nonneg.mpr small)
  nlinarith
theorem large_budget (h w : ℝ) (hh : 7/36 ≤ h) (hw : w ≤ 1) :
    3*h/8 ≥ (7/96)*w := by linarith
end Shuffle224
