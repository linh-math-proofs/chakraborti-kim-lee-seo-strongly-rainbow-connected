# Strongly rainbow-connected tournament systems without a transversal Hamilton cycle

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

In Section 5 of Hamilton transversals in tournaments (Combinatorica 44(6), 2024; arXiv:2307.00912), Chakraborti, Kim, Lee, and Seo conjectured that every set of $n$ tournaments on $n$ vertices which is strongly rainbow-connected has a transversal Hamilton cycle for every sufficiently large $n$. We disprove this conjecture by showing that for every $n \ge 7$ there exists a strongly rainbow-connected set of $n$ tournaments on $n$ vertices that has no transversal Hamilton cycle. In addition to the self-contained proof below, the main theorem is machine-checked in Lean 4 using only standard axioms (archived at https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected).

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
