import Mathlib.Tactic

namespace Shuffle768

-- Normalized dimensions. x is L/N; each bad-axis fraction is at most x/6.
theorem middle_centers (x a b k l : ℝ)
    (hx : 0 ≤ x) (hmax : x ≤ 7/4) (hs : k+l=x)
    (ha : a ≤ x/6) (hb : b ≤ x/6) :
    (1-a)*(1-b) - (1-k)*(1-l) ≥ 5*x/18 := by
  have p : (1-x/6)*(1-x/6) ≤ (1-a)*(1-b) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have z := mul_nonneg hx (show 0 ≤ 7/4-x by linarith)
  have sq := sq_nonneg (k-l)
  rw [← hs] at p z ⊢
  nlinarith

theorem small_centers (x k l : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2)
    (hs : k+l=x) : x-k*l-4*x/9 ≥ 31*x/72 := by
  have z := mul_nonneg hx (show 0 ≤ 1/2-x by linarith)
  rw [← hs] at z ⊢
  nlinarith [sq_nonneg (k-l)]

theorem large_centers (x a b : ℝ) (hm : x ≤ 2) (hx : 0 ≤ x)
    (ha : a ≥ x/3) (hb : b ≥ 1-x/6) : a*b ≥ 2*x/9 := by
  have p := mul_le_mul_of_nonneg_left (show 2/3 ≤ b by linarith) (show 0 ≤ a by linarith)
  linarith
end Shuffle768


