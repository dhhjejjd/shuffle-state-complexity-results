import Mathlib.Tactic
namespace Shuffle320
-- h,x are normalized by N. t is the fraction covered by moving axes.
theorem overlap_budget (h t q : ℝ)
    (hc : q ≥ t-7*h+12*h^2) : 3*h/8+q/16 ≥ t/16-1/768 := by
  nlinarith [sq_nonneg (h-1/24)]
end Shuffle320
