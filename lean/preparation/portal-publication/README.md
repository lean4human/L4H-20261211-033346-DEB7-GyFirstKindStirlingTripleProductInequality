# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gy’s first-kind Stirling triple-product conjecture

## Original statement

    Let $c(m,k)$ denote the unsigned Stirling number of the first kind, which counts permutations of $m$ elements with exactly $k$ cycles. Prove that for all integers $n,p,j$ with $1\le j\le p\le n$,
    
    $$
    c(p-1,j-1)\,c(n-1,p-1)\,c(n,j)
    \;\le\;
    c(p,j)\,c(n,p)\,c(n-1,j-1).
    $$

## Source or original work

    René Gy, On Certain Products of Three Stirling Numbers, Integers 26 (2026), A108. DOI 10.5281/zenodo.22082106. Section 2, page 4, second inequality of Conjecture 2.1.

## Definitions and assumptions

    The indices satisfy $1\le j\le p\le n$. For $m,k\in\mathbb N$ (including zero), use the ordinary unsigned Stirling numbers, with the recurrence
    
    $$
    c(0,0)=1,\quad c(0,k+1)=0,\quad c(m+1,0)=0,\quad
    c(m+1,k+1)=c(m,k)+m\,c(m,k+1).
    $$

## Source attribution

Authors: René Gy

Location: Section 2, page 4, second inequality of Conjecture 2.1.

René Gy posed this inequality in Conjecture 2.1. The elementary symmetric polynomial result in Theorem 3.1 yields special cases.

Previous manuscript commit: `3ec8fd62a838acc8a8dddbeff798815668d99406`

## 中文题面

设 $c(m,k)$ 为无符号第一类斯特林数，即 $m$ 个元素的置换中恰好有 $k$ 个循环的置换数。证明对所有满足 $1\le j\le p\le n$ 的整数 $n,p,j$，都有

$$
c(p-1,j-1)\,c(n-1,p-1)\,c(n,j)
\;\le\;
c(p,j)\,c(n,p)\,c(n-1,j-1).
$$

## Mathematical value

As the three indices increase together by one, the first-kind Stirling lower bound for a fixed binomial coefficient is conjectured to be nondecreasing wherever both ratios are defined. This is a concrete case of Gy’s inequalities for products of elementary symmetric polynomials.

## 中文价值说明

当三个指标同时增加一且前后两式的比值都有定义时，猜想断言第一类斯特林数给出的固定二项式系数下界不减。这是 Gy 关于初等对称多项式乘积不等式的一个具体情形。
