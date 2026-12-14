# Total coloring of multigraphs at large degree and the constant-gap problem

**Peiwei Wu and Qian Peng** · December 14, 2026 · 1.1.0  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Citation metadata](CITATION.cff)

Let $G$ be a finite loopless multigraph. Write $\Delta$ for its maximum degree counting copies, $\mu$ for its maximum edge multiplicity, $\chi'$ for its chromatic index and $\chi''$ for its total chromatic number.

| Theorem | Hypotheses | Conclusion | Proof |
| --- | --- | --- | --- |
| 1 | $\Delta\ge D_*$, arbitrary multiplicity and order | $\chi''\le\Delta+\mu+1$ | Sections 1–10 and 16, Appendix A |
| 2 | $\Delta\ge D_*$ and $\mu\le 2$ | $\chi''\le\Delta+2$, sharp on doubled odd cliques | Sections 17–28 and the auxiliary lemmas of Appendix A |
| 3 | All degrees, including zero | $\chi''\le\max\{\chi',\Delta+C\}$ for an absolute constant $C$ | Sections 11–13 |
| 4 | Fixed integer $M\ge 1$, $\mu\le M$ and $\Delta\ge D_M$ | $\chi''\le\max\{\Delta+3,\chi'+1\}$ | Sections 14–15 |

The first two theorems admit a common absolute threshold. The third gives $\chi''=\chi'$ when $\chi'\ge\Delta+C$, answering the [constant-gap question of Chen and Hao](https://doi.org/10.1016/j.jctb.2022.10.006). The fourth meets the target $\max\{\Delta+2,\chi'+1\}$ when $\chi'\ge\Delta+2$. At multiplicity at most two, Theorem 2 gives equality at $\chi'=\Delta+2$.

The small-degree cases of Vizing’s multigraph conjecture remain open in general, as do the unrestricted bound $\max\{\chi',\Delta+2\}$ and Goldberg’s proposed equality threshold $\Delta+3$.

## Reading the proofs

The multigraph arguments use the published [Goldberg–Seymour edge coloring theorem](https://doi.org/10.1007/s10878-025-01348-6) and its [publisher correction](https://doi.org/10.1007/s10878-025-01372-6). Appendix A gives a self-contained proof for simple graphs and develops the palette and partial coloring lemmas used in the multigraph arguments. The introduction discusses the independent [Chen–Folz–Shan result](https://github.com/Altifina-Dev/total-coloring) and the [Lu–Qiao–Ying weak bound](https://github.com/Conrules/the-asymptotic-proof-of-the-weak-total-coloring-conjecture).

Build the paper from this directory with `tectonic main.tex`. The source includes its bibliography.

## Reproducing the finite checks

Use Python 3.9 or later. The programs use only the standard library. Run either command from this directory.

```sh
python3 -O -I -W error -B verify.py
python3 -O -I -W error -B verify.py --all
```

The default run selects six checks covering explicit colorings, ordered batches, requests, paired changes, triangle repairs and helper matchings. The full run executes all 43 checks in separate interpreters with the same flags. Use `--jobs 1` for a sequential run or `--verbose` to see each program’s counts. A failed check returns a nonzero status. The programs use explicit exceptions, so optimization leaves their checks active.

The programs cover finite examples, selected exhaustive searches and numerical estimates. In particular, the parity tests exhaust loopless maps on two through seven tails, include one map on eight tails, and test every subset of one twelve-switch construction. The final table in the paper describes the scope of these tests. The general existence arguments and the degree thresholds are analytic.
