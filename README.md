# Project Sentinel: Variance Bifurcations and Exact Gamma-Flip Count Recovery

David Tarkenton · [Preprint, 28 December 2026](https://sharkquant.ai/research/project-sentinel/paper.pdf) · [Interactive figures](https://sharkquant.ai/research/project-sentinel/)

A curve can cross zero twice for every variance in a band except one. At that single variance it can be zero everywhere, with no crossing at all. A dense sample can miss that value. Which variances matter, and how many representatives suffice to recover the set of possible counts?

## The mathematical problem

Fix a bounded open interval $(L,R)$, a signed sum of $n$ Gaussian terms ($n$ may be zero), and a real number $a$ different from zero. Only the final centered term varies with $w>0$:

$$
B(x)=\sum_{i=1}^{n}c_i e^{-(x-\mu_i)^2/(2t_i)},\qquad F(w,x)=B(x)+\frac{a}{\sqrt w} e^{-x^2/(2w)-w/8}.
$$

All coefficients and centers are real and all $t_i>0$. No common sign, distinctness or separation is assumed. A flip is an interior zero where all sufficiently close points on the left have strictly opposite sign to all sufficiently close points on the right. We count distinct spots, not multiplicities. The zero function has no flips.

## Two compared statements

[Challenge.lean](Challenge.lean) is the standalone specification. [Main.lean](Main.lean) supplies both proofs, using the local [lemmas](Lemmas/). The [Comparator configuration](comparator.json) selects exactly these two declarations.

### Theorem 1.1 · `Sentinel.sentinelBifurcation`

An interior event is a positive variance with an interior zero of both the function and its spatial derivative. A boundary event is a positive variance with a zero at an endpoint. Write $E$ for their union. Count variances, not witnesses. An event need not change the count.

* At the center, the test is $0$ in the interval, $B'(0)=0$ and $F(w,0)=0$. Elsewhere an interior event occurs exactly when some nonzero interior $x$ satisfies $aB(x)<0$, $B'(x)\ne0$ and both equations below:

$$
w=-xB(x)/B'(x)>0,\qquad \log(|B(x)|/|a|)+\tfrac12\log w+x^2/(2w)+w/8=0.
$$

* The event set is finite. With $m=n(n+1)/2$ and $Z(j,d)=j+dj(j+1)+(j-1)j(j+1)/3$, its size is at most $7+Z(n,0)+Z(n,1)+2Z(m,3)$. The bound is not claimed optimal.
* Every positive variance has finitely many flips. The counts at two positive variances agree if the entire closed segment between them avoids events.
* In a closed positive band, including a singleton, let $k$ be the number of event variances in the band. Some subset of at most $2k+1$ points realizes precisely the same set of counts as the band. Each variance represents itself or connects to a representative by a closed event-free segment. Retain every event, including any at the band endpoints, and a point in each nonempty gap.

This is an existence theorem, not a certified algorithm for locating events. It gives neither a separation tolerance nor root locations. The question concerns a mathematical family, not observed prices or a trading prediction.

### Theorem 1.2 · `Sentinel.oneLegInteriorSharp`

With one background Gaussian, at most two distinct **interior event variances** are possible. The proof also constructs parameters attaining two. This is not a bound of two on all events or on the number of flips in the general problem.

## Scope and provenance

The accompanying preprint presents a self-posed problem. Priority is unknown. The Wronskian argument uses ideas from prior zero bounds; the contribution being studied is control of the parameter values and the resulting count image. See [formalization.yaml](formalization.yaml) for source relationships and classification. The earlier fixed-sum gamma-flip project is related, not imported.

The Lean zero-budget lemma gives $Z(m,d)$, not the stronger normalized estimate in equation (3.2). The cancellation example in Figure 1 and the stronger arithmetic margins in Table 1 are explanatory rather than compared statements. The sharpness proof checks signs, brackets and attainment.

David Tarkenton is the author and responsible maintainer. AI agents substantially assisted with mathematical development, Lean formalization, exposition, review and packaging. The manuscript underwent automated review and revision. No independent human peer review or line-by-line human proof audit is claimed.

## Reproduce the proof check

Use Linux with the pinned Lean 4.35.0 toolchain, comparator-enabled Lake, matching Lean exporter and auxiliary checkers, and working Bubblewrap user namespaces. The manifest pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run from the repository root:

```sh
set -eu
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
printf '%s\n' 'import Main' '#print axioms Sentinel.sentinelBifurcation' '#print axioms Sentinel.oneLegInteriorSharp' | lake env lean --stdin
lake comparator --paranoid
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the independent Challenge uses `sorry`, for its two proof holes. The Solution does not import Challenge.

### Relationship to the printed source inventory

Section 7 of the PDF records the original development, not this module port. Here the files formerly under `src/` are at the project root. `module`, public imports and an exposed public section were added. Mathematical definitions, theorem statements and proof bodies are unchanged. Line numbers and file hashes consequently differ. These SHA-256 values refer to individual files, not entire dependency trees.

| File | Preprint development | Module port |
|---|---|---|
| Challenge | `56042a616042ea194ac974239e757852fa308f4ba3eb7cae5b3080687c746465` | `84454101b754881176f53973bd5a6f6fd7bd8a6348cc7ae5d1293481ed942a18` |
| Main | `aac708f2530dc29b15768358bf87fb7a781cf8ffe4ecf1f8ed7d366dfbc6d491` | `ad202ac6ea796b0350c8c3d54bbf2bd05044eeadf43acc0a6df60b5741e9e9e4` |

## License

This repository is distributed under [Apache-2.0](LICENSE). The linked manuscript, interactive site and third-party references are not part of this repository and are not relicensed here.
