# Erdős 69 · Exact cancellation in a determinant

[Paper and proof archive](https://doi.org/10.5281/zenodo.25462274) · [Problem statement](https://www.erdosproblems.com/69) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

For any choice of signs on the primes, the sum $\sum_p \varepsilon(p)/(2^p-1)$ is irrational. Taking all signs positive gives the unsigned case.

## What to check

Start with `Erdos69.signed_on_primes` in `Erdos69.lean`. The declaration `Erdos69.distinct_prime_factors` gives the equivalent series counting distinct prime factors, starting at 2.

## Reproduce the published proof

Download `Erdos_Problem_69_A_Short_Lean_Verified_Proof_by_Exact_Cancellation_in_a_Determinant_Lean.zip` from [Zenodo](https://zenodo.org/records/25462274) and extract it. With Git and elan installed, enter the `Erdos69_Lean` directory and run

```sh
lake exe cache get
lake build
lake env lean Erdos69.lean
```

The published sources target Lean 4.29.0 and Mathlib v4.29.0. The archive is the reference version for the paper. Any port to a newer toolchain needs its own verification.

## Credits

**Author and contributor** · [C. M. Hong](https://github.com/cm-hong) ([ORCID](https://orcid.org/0009-0008-3012-2822))  
**Research programme** · [OrchestrationAI.com](https://OrchestrationAI.com), Abu Dhabi, UAE  
**Research assistance** · Orchestration AI, Orly AI, Anthropic and OpenAI
