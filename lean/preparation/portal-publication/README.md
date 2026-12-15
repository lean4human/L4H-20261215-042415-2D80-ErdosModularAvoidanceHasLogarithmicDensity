# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős Problem 486 on logarithmic density under modular avoidance

## Original statement

    Let $A\subseteq\mathbb{Z}_{>0}$ be a set of moduli. For each $n\in A$, choose a set $X_n\subseteq\mathbb{Z}/n\mathbb{Z}$ of forbidden residue classes. Define the set of surviving positive integers by
    
    $$B=\left\{m\in\mathbb{Z}_{>0}\mid m\bmod n\notin X_n\ \text{for every }n\in A\text{ with }n<m\right\}.$$
    
    Must $B$ have a logarithmic density for every such family? In other words, does the following limit exist in $\mathbb{R}$ as the real cutoff $x$ tends to infinity?
    
    $$\lim_{x\to+\infty}\frac{1}{\log x}\sum_{\substack{m\in B\\m<x}}\frac{1}{m}.$$

## Source or original work

    Paul Erdős, Some unsolved problems, 1961, item 26, printed pages 235–236. The activation rule and density limit appear as equations (I.26.1) and (I.26.2) on page 236. The question is indexed as Erdős Problem 486.

## Definitions and assumptions

    The modulus set $A$ may be finite or infinite. The set $X_n$ may be any subset of the residue ring, including the empty set or the whole ring. The condition for modulus $n$ first applies to positive integers $m$ with $m>n$.
