# The cost of a second path through a positive-dimensional tree

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-12 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/positive-dimensional-tree-choice/tree/8e2d5fa270fe4015cef7603fc721d5d1b88e4997)

[Paper page](https://ghoulrabbit.github.io/positive-dimensional-tree-choice/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Perfect subtrees of equal dimension and the second-path problem

How strong is finding a perfect subtree of the same Hausdorff dimension? What is the cost of a second path through a positive-dimensional binary tree?

For Wang’s Tianyuan Problem 11, one unmarked path costs WKL. Two paths, countably many distinct paths, a perfect subtree and a positive-dimensional perfect subtree have degree Cℕ × WKL. This lower bound survives on perfect null closed sets with local dimension one everywhere and a known point. A supplied exponent and lower bound reduce the positivity task to WKL. In version 2, even a subtree merely required to keep the known dimension one must answer arbitrary simultaneous existential-universal tests. A single subtree preserving every positive power content and measure costs exactly as much. Over RCA₀, exact retention of a given positive bound, optimal retention and dimension preservation are each equivalent to ACA₀.

[Wei Wang, Tianyuan Problem 11](https://arxiv.org/pdf/2507.03972#page=5) · [Pauly and Fouché, flows and dimension](https://doi.org/10.4115/jla.2017.9.c3) · [Chong, Li, Wang and Yang, positive measure](https://arxiv.org/abs/1808.06082) · [Wang, jumps of perfect subtrees](https://arxiv.org/abs/2610.25769)

## 同维完美子树与第二条路径的构造

正维二叉树中找两条不同路径需要多强的公理？原树维数已知为一，构造同维完美子树还要几次极限？

Wei Wang在天元研讨会第 11 题中提出把正测度换成正维数。有限覆盖定义下，三条原理都等价于弱柯尼希引理。统一求解时，找两条不同路径与构造正维完美子树同样难。第二版区分了三个要求。精确保住给定的正容量下界需要一次极限。保住未知最优值需要两次。即使预先给定原树维数为一，只要求完美子树仍有维数一，也需要两次。这个代价足以同时保住每个正指数的豪斯多夫测度和内容。

## Formal verification

The Lean development treats the finite-cut and flow arguments, sparse marked sets, exact and optimal content tests and the full-dimension coding and decoding theorem. The paper gives the interpretations in reverse mathematics and Weihrauch reducibility, the classical measure comparisons and the general rescaling arguments.

Lean 4.19.0 rebuilt all 31 modules in an empty object directory. The verification record reports the axiom dependencies of 271 declarations. [Main file](lean/DimMain.lean) · [Scope and reproduction](lean/README.md)

## Acknowledgment

I thank Astra, an AI assistant from OpenAI, for developing the original sparse coding and flow argument. In this revision Astra distinguished prescribed targets from unknown optima and found the exit code for known dimension. Astra worked out the proofs, checked the literature, wrote and tested the Lean development, and prepared the manuscript.

## Citation

Zirun Nie. The cost of a second path through a positive-dimensional tree. Preprint, version 2, 2026-12-12. https://ghoulrabbit.github.io/positive-dimensional-tree-choice/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/positive-dimensional-tree-choice/tree/8e2d5fa270fe4015cef7603fc721d5d1b88e4997).
