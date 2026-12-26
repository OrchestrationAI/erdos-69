module

public import Erdos69

public section

/- Exact cancellation in a determinant. C. M. Hong, doi:10.5281/zenodo.25462274. -/
namespace Hong69

theorem signed_primes (ε : Nat.Primes → ℤ) (hε : ∀ p, ε p = 1 ∨ ε p = -1) :
    Irrational (∑' p : Nat.Primes, (ε p : ℝ) / (2^p.val - 1)) :=
  Erdos69.signed_on_primes ε hε

theorem distinct_factors :
    Irrational (∑' n : ℕ, ((n+2).primeFactors.card : ℝ) / 2^(n+2)) :=
  Erdos69.distinct_prime_factors

end Hong69
