# A general upper bound for local transversals

**Diego Roldan · Nanø Labs Research**  
Erdős problem 616 · 22 December 2026 · Version 1.0

[Read the research note](Erdos-616.pdf) · [Lean proof](PivotDelayed.lean) · [Comparison](CheckBound.lean) · [Problem statement](https://www.erdosproblems.com/616)

## Result

Suppose every team has $r\ge 3$ members. Whenever a nonempty collection of teams involves at most $3r-3$ people in total, someone belongs to all teams in that collection. How few people can we select to have at least one member of **every** team?

Write $\tau$ for the least size of such a set, a transversal. We prove the upper bound

$$\tau\le \left\lceil \frac{80\,000(r+2)}{400\,001}\right\rceil.$$

This is a **partial result**. The optimal bound in general remains open. The proof covers arbitrary families of finite sets. It also gives an explicit inequality for the finite extremal quantity in the problem catalogue.

## What changes

The proof builds on [Cinna Davis and collaborators](https://itsdavis.com/solved-conjectures/results/erdos-616-local-transversals/linear-errors/). We choose an auxiliary set after observing the response to a previous exchange. This reduces the size needed for the exchange argument. We then apply one incidence estimate to three of the four edges in the final count. The note explains these steps and maps them to the Lean declarations.

[Javi López, Theorem 1](https://github.com/Javilop/erdos-616-local-transversals/blob/23933372551c85b8544211e502f123d793c7d247/paper.tex#L48-L59), gives $\lceil 100\,000(r+2)/500\,001\rceil$ under the same hypothesis. We compare these two particular expressions, including integer rounding. The difference is small.

| Team size $r$ | López, Theorem 1 | This bound |
| ---: | ---: | ---: |
| 1,600,001 | 320,000 | 320,000 |
| 1,600,002 | 320,001 | 320,000 |
| 1,600,003 | 320,001 | 320,001 |

The new expression is never larger. It is strictly smaller for every $r=400\,001j-2$ with integer $j\ge 1$. These numbers are upper bounds. They need not equal the true minimum. The comparison does not address López's separate result under a density assumption or certify his proof.

## Reproduce the proof

Install [Lean via elan](https://lean-lang.org/install/) and Git. From the repository root, run

```sh
lake exe cache get
lake build PivotDelayed
lake env lean CheckBound.lean
```

The first command downloads the mathlib cache. The toolchain is Lean 4.37.1. The manifest pins mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and fixes its dependencies. The final file imports the proof, checks both interfaces and proves the arithmetic comparisons. The commands should exit successfully. No project-specific plugin, private input data or search certificate is needed.

| File | Declaration | Meaning |
| --- | --- | --- |
| [PivotDelayed.lean](PivotDelayed.lean) | `Nano.Delayed.linear_cover` | A transversal for the actual family |
| | `Nano.Delayed.erdos_616_linear` | Bound for the catalogue definition |
| | `Nano.Delayed.erdos_616_second_class` | For $r=5t+2$, at most $t$ points suffice when $t\ge 320\,000$ |
| [CheckBound.lean](CheckBound.lean) | `Nano.Comparison.compare_bounds` | Comparison for every rank |
| | `Nano.Comparison.sharpened` | Strict numerical improvement along an infinite sequence |
| | `Nano.Comparison.second_residue` | Exact thresholds for these two expressions on $5t+2$ |

The `#print axioms` reports use at most `propext`, `Classical.choice` and `Quot.sound`. A successful build checks the formal statements. The interpretation of the problem and the literature comparison remain open to scrutiny.

## Attribution and scope

Diego Roldan initiated and directed this project at Nanø Labs Research. OpenAI Codex developed the mathematical argument, wrote the Lean formalization and drafted the exposition. We make no claim of priority or external peer review.

**Questions or corrections are welcome.** Please [open a public issue](https://github.com/nanolabs-studio/erdos-616-local-transversal-bound/issues/new) and mention @nanolabs-studio. For a proof question, please include the declaration name or page number.

- [P. Erdős, A. Hajnal and Zs. Tuza, *Local constraints ensuring small representing sets*, JCTA 58 (1991), 78–84](https://doi.org/10.1016/0097-3165(91)90074-Q).
- [Cinna Davis and collaborators, *Erdős–Hajnal–Tuza local transversal problem*](https://itsdavis.com/solved-conjectures/results/erdos-616-local-transversals/). We use their methods for lists, comparing rows and exchanging parts. See also [the source revision](https://github.com/1337isnot1337/solved-conjectures/tree/d48bc0af9ccec339e9987e19b061043e41d4bda3).
- [Javi López, *Pair intersections and dense cores in the local transversal problem*, revision 2393337](https://github.com/Javilop/erdos-616-local-transversals/blob/23933372551c85b8544211e502f123d793c7d247/paper.tex). We added the numerical comparison after completing our main proof.
- Four definitions in `Nano.Delayed.FC` are adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/5f895c05f41b1e370046994efbea9156eccb9252/FormalConjecturesForMathlib/Combinatorics/Hypergraph). The source records the changes and retains the copyright notice. The [Apache 2.0 text](Apache-2.0.txt) accompanies those definitions.
