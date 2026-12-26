module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

public section

/- Exact cancellation in a determinant. C. M. Hong, doi:10.5281/zenodo.25462274. -/
namespace Hong69

theorem signed_primes (ε : Nat.Primes → ℤ) (hε : ∀ p, ε p = 1 ∨ ε p = -1) :
    Irrational (∑' p : Nat.Primes, (ε p : ℝ) / (2^p.val - 1)) :=
  by sorry

theorem distinct_factors :
    Irrational (∑' n : ℕ, ((n+2).primeFactors.card : ℝ) / 2^(n+2)) :=
  by sorry

end Hong69
