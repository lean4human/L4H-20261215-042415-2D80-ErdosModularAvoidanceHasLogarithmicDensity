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

    Paul Erdős, Some unsolved problems, 1961, item 26, printed pages 235–236. The activation rule and density limit appear as equations (I.26.1) and (I.26.2) on page 236. The question is indexed as Erdős Problem 486. The inclusive activation condition appears in equation (I.26.1). For equivalence with the strict condition used here, see Remark 1.2 of the fixed Wang paper.

## Definitions and assumptions

    The modulus set $A$ may be finite or infinite. The set $X_n$ may be any subset of the residue ring, including the empty set or the whole ring. The condition for modulus $n$ first applies to positive integers $m$ with $m>n$.
    
    The printed formula (I.26.1) starts applying the modulus at equality. Here the strict convention is used, as in the modern index and the fixed Lean disproof. Remark 1.2 of Wang’s paper proves that the difference of the two survivor sets is a primitive set of logarithmic density zero, so both conventions yield the same density question.

## Source attribution

Authors: Paul Erdős

Location: Some unsolved problems (1961), item 26, printed pp. 235–236. The question and equations (I.26.1) and (I.26.2) are on printed p. 236, PDF p. 16.

Davenport and Erdős proved existence of logarithmic density for the multiples case. The pinned Formal Conjectures entry reports a counterexample to the general question by S. Wang with GPT-5.6 and links two formalizations. Shouqiao Wang provided the counterexample and its Lean formalization.

Previous manuscript commit: `7b9bef40b4dbcf108f65bd04417cc2db70363cc0`

## 中文题名

Erdős 第 486 题的同余规避集对数密度问题

## 中文题面

设 $A\subseteq\mathbb{Z}_{>0}$ 是一组模数。对每个 $n\in A$，任取一组禁止的余数类 $X_n\subseteq\mathbb{Z}/n\mathbb{Z}$。定义仍然保留的正整数所成的集合

$$B=\left\{m\in\mathbb{Z}_{>0}\mid \text{对每个满足 }n<m\text{ 的 }n\in A,\ m\bmod n\notin X_n\right\}.$$

对每组这样的余数集，$B$ 是否都有对数密度？也就是说，当实数截点 $x$ 趋于无穷时，下列极限是否在 $\mathbb{R}$ 中存在？

$$\lim_{x\to+\infty}\frac{1}{\log x}\sum_{\substack{m\in B\\m<x}}\frac{1}{m}.$$

## 中文假设

模数集 $A$ 可以是有限集或无限集。$X_n$ 可以是余数环的任意子集，包括空集和整个余数环。模数 $n$ 的限制只在正整数 $m>n$ 时生效。

原刊式（I.26.1）从待判整数等于模数时开始筛除。这里沿现行索引和固定 Lean 否证采用严格界。Wang 论文注 1.2 证明两种保留集的差集是对数密度为零的本原集，因此两种约定下对数密度的存在性和取值相同。

## 中文来源说明

Paul Erdős，《Some unsolved problems》，1961 年，印刷页 235–236，第 26 问。印刷页 236 的 (I.26.1) 给出同余条件，(I.26.2) 给出对数密度极限。现代索引编号为 Erdős 第 486 题。 式（I.26.1）采用含等号的筛除边界。与本题严格界的等价性见 Wang 固定论文注 1.2。
