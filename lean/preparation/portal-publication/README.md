# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Adding one even part to a set of odd parts

## Original statement

    For an allowed set of parts $A\subseteq\mathbb N_{>0}$, let $c_A(i,n)$ be the number of ordered sequences of exactly $i$ parts from $A$ that sum to $n$. Parts may repeat. The empty sequence contributes one composition when $i=n=0$. Define
    \[
    S_{A,0}(n)=\sum_{i=0}^{n}(-1)^i c_A(i,n).
    \]
    For every set $B$ of positive odd integers, does there exist a positive even integer $b$ such that, with $A=B\cup\{b\}$,
    \[
    (-1)^nS_{A,0}(n)\ge 0\qquad\text{for every }n\in\mathbb N\,?
    \]

## Source or original work

    Filip Gawron and Maciej Ulas, Signs behaviour of sums of weighted numbers of compositions, version one of the arXiv preprint, January 30, 2024. Problem Four dot Four on page eleven. Definitions in the Introduction on pages one and two.

## Definitions and assumptions

    Here $\mathbb N=\{0,1,2,\ldots\}$. The set $B$ may be finite or infinite, and may be empty. The same $b$ must work for every $n$.
