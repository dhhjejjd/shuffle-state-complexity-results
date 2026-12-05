import Mathlib.Tactic
namespace Shuffle384
theorem combined (q h n L : ℝ) (bound : q ≥ L*n-L^2/4-7*h*n)
    (hq : 0 ≤ q) : 3*h*n/8+q/16 ≥ 3*(L*n-L^2/4)/56 := by
  linarith

theorem pay (x : ℝ) (hx : 0 ≤ x) (b : ℝ) (h : x ≤ b) :
    x*(1-x/4) ≥ x*(1-b/4) := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
end Shuffle384
