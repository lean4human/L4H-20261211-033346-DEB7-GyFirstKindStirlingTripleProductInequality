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
