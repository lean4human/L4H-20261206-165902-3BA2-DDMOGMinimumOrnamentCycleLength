# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum directed cycle length in an ornament

## Original statement

    Given positive integers $p$ and $s$, determine the smallest common length $L$ for which $p$ vertex-disjoint directed $L$-cycles form an ornament with exactly $s$ attachment vertices on some finite difference distance magic oriented base. Determine whether any positive pair has no feasible length.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, Question 1.10, arXiv:2611.10196v1.

## Definitions and assumptions

    Use $L\ge3$ and the unshifted weighted join of Definitions 1.4–1.5. The base has order $n$ and a bijective difference distance magic labeling by $1,\ldots,n$. The cycle vertices use $n+1,\ldots,n+pL$ bijectively. A cycle vertex has weight equal to its predecessor label minus its successor label. Each nonzero weight attaches to the base vertex labeled by its absolute value. The magnitude must be at most $n$, and at each magnitude the sums of the cycle labels at the two signs must agree. The Lean target tests an explicit bounded search and requires that it return an attained length and exclude every shorter length.
