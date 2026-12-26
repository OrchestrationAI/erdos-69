# Erdős 69 · Exact cancellation in a determinant

[Paper and proof archive](https://doi.org/10.5281/zenodo.25462274) · [Problem statement](https://www.erdosproblems.com/69) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

For any choice of signs on the primes, the sum $\sum_p \varepsilon(p)/(2^p-1)$ is irrational. Taking all signs positive gives the unsigned case.

## Check this repository

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Proof source](Erdos69.lean) · [Scope and provenance](formalization.yaml)

With Git, elan and a Linux environment supporting bubblewrap, run the following commands from a fresh clone. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
lake build
lake comparator
```

The repository ports the published development to Lean 4.37.1. The deliberate `sorry` placeholders in the challenge specify the comparison targets. The solution proves those statements from the proof source. Both the signed and the original distinct-prime-factor formulations are comparison targets.

## Published proof guide

Start with `Erdos69.signed_on_primes` in `Erdos69.lean`. The declaration `Erdos69.distinct_prime_factors` gives the equivalent series counting distinct prime factors, starting at 2.

## Reproduce the published proof

Download `Erdos_Problem_69_A_Short_Lean_Verified_Proof_by_Exact_Cancellation_in_a_Determinant_Lean.zip` from [Zenodo](https://zenodo.org/records/25462274) and extract it. With Git and elan installed, enter the `Erdos69_Lean` directory and run

```sh
lake exe cache get
lake build
lake env lean Erdos69.lean
```

The published sources target Lean 4.29.0 and Mathlib v4.29.0. The archive is the reference version for the paper.

## Credits

**Author and contributor** · [C. M. Hong](https://github.com/cm-hong) ([ORCID](https://orcid.org/0009-0008-3012-2822))  
**Research programme** · [OrchestrationAI.com](https://OrchestrationAI.com), Abu Dhabi, UAE  
**Research assistance** · Orchestration AI, Orly AI, Anthropic and OpenAI
