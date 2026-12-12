# Positive-dimensional trees and full-dimensional solutions

A word is a list of Boolean digits with the newest digit at the head. A tree is a predicate on words. Downward closure is required where used. A perfect tree contains the root and every node has an extension with two children. A finite cut may stop at any word, ignore a missing word, or join two cuts one generation lower.

## Main results

- [DimMain.lean](DimMain.lean) includes the statements SecondPath.charge_and_paths, reversal, marked_problem, supplied and optimum. They give the strict rational charges and distinct paths, the finite reversal and its projection, the sparse null example and the two forms of content preservation.
- [DimCompact.lean](DimCompact.lean) and [DimFreeze.lean](DimFreeze.lean) handle the finite-use argument for compact choice and freezing a failed component in simultaneous closed choice. [DimOutput.lean](DimOutput.lean) gives finite input tests and a stable scan of the output paths.
- [DimSelect.lean](DimSelect.lean) proves stabilization of the one-word deletion process. [DimRates.lean](DimRates.lean) proves simultaneous preservation of a family of local values and the periodic obstruction to full dimension.
- [DimExact.lean](DimExact.lean) constructs a decidable tree relative to a bit array with the half-dimensional bound one. Every perfect subtree retaining that bound answers the existential tests. [DimRows.lean](DimRows.lean) gives the corresponding two-quantifier test for an optimal subtree with the prior bound one half.
- [DimDouble.lean](DimDouble.lean) proves SecondPath.Protocol.dimension_reads. For any Boolean table R, the input has a negative presentation, full dimension in the finite-cut sense and zero fair-coin content. Every perfect subtree of full dimension answers all questions of the form ∃ j, ∀ t, R i j t. The only queries in the finite transcript are to the output tree. [DimReader.lean](DimReader.lean) proves that all searches terminate and the answers are forced. [DimSame.lean](DimSame.lean) proves nullity and existence of solutions.

The [paper](../paper.pdf) treats the interpretations in subsystems of second-order arithmetic and Weihrauch reducibility. Those metatheories, the identification with classical Hausdorff measure and dimension, arbitrary-weight projection arguments, and the rescaling of dimension are outside the Lean statement. Local full dimension is tested using exponents 1 − 1/d for d ≥ 2 with the exponent times the word length rounded upward. The half-dimensional tests use downward rounding. Section 10 explains the coding conventions.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 271 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

