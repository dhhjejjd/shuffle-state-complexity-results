import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

namespace ShuffleBiased

theorem split_weighted (p f₀ f₁ g₀ g₁ : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hf : f₁ ≤ f₀) (hg : g₀ ≤ g₁) :
    (1-p)*f₀*g₀ + p*f₁*g₁ ≤
      ((1-p)*f₀+p*f₁)*((1-p)*g₀+p*g₁) := by
  nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq))
    (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg))]

theorem mask_weighted (p a b : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (hab : a ≤ b) :
    (1-p)*a ≤ (1-p)*((1-p)*a+p*b) := by
  nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sub_nonneg.mpr hab)]

theorem local_square (p t : ℝ) :
    (1-t) + t*(1-p)^2 = 1-(2*p-p^2)*t := by ring

-- At a fixed multiplier y=1+v, the identity holds for polynomials in the
-- input weight. U is the coefficientwise excess of the larger core.
theorem balance_identity {R : Type*} [CommSemiring R] (x v B U : R) :
    (1+(1+v)*(B+U))*(1+(1+v)*(B+x*(1+B))) =
    (1+(1+v)*(B+U+x*(1+(B+U))))*(1+(1+v)*B) + x*(1+v)*v*U := by ring

def Irrelevant {R C : Type*} (u : R → R) (v : C → C) (K : R → C → Prop)
    (i : R) (j : C) : Prop :=
    K i j → (∃ a, u a=i ∧ K a (v j)) ∨ (∃ c, v c=j ∧ K (u i) c)

theorem clean_center {R C : Type*} (u : R → R) (v : C → C)
    (K : R → C → Prop) (i : R) (j : C) (a : u i=i) (b : v j=j) :
    Irrelevant u v K i j := by
  intro h
  exact Or.inl ⟨i,a,b.symm ▸ h⟩

#print axioms split_weighted
#print axioms balance_identity
#print axioms clean_center
end ShuffleBiased
