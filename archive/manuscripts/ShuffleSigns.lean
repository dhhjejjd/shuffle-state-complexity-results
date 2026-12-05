import Mathlib.Tactic

namespace ShuffleSigns

-- f is the chance of passing the center test, g that of passing the
-- neighbor tests, with the other bits already fixed.
theorem split_bit (f0 f1 g0 g1 : ℝ) (hf : f1 ≤ f0) (hg : g0 ≤ g1) :
    (f0*g0 + f1*g1)/2 ≤ ((f0+f1)/2)*((g0+g1)/2) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg)]

-- Conditional averaging over a fresh center bit. p is the probability
-- (one fourth, or one half if the neighbors coincide) that both are zero.
theorem neighbor_square (p : ℝ) (hp : 1/4 ≤ p) :
    (1-p) + p*(1/2)^2 ≤ 13/16 := by linarith

-- The aggregation of increasing or decreasing events for independent
-- binary coordinates uses the opposite direction under common monotonicity.
theorem same_direction (a b c d : ℝ) (h : b ≤ a) (k : d ≤ c) :
    ((a+b)/2)*((c+d)/2) ≤ (a*c+b*d)/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

end ShuffleSigns
