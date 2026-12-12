# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Unimodality of independent domination polynomials of modular comaximal cores

## Original statement

    For every integer $n\ge 2$, determine whether the independent domination polynomial $D_i(\mathcal G(\mathbb Z/n\mathbb Z);x)$ of the comaximal core is unimodal. Prove or disprove the characterization that it is unimodal exactly when $n=6$ or $n=p^e$ for some prime $p$ and integer $e\ge 1$.
    
    For coefficients $a_d=[x^d]D_i(\mathcal G(\mathbb Z/n\mathbb Z);x)$, unimodality means that some index $m\ge 0$ satisfies
    $$
    a_d\le a_{d+1}\quad(0\le d<m),\qquad a_d\ge a_{d+1}\quad(d\ge m).
    $$
    Every degree contributes to the coefficient sequence, including degrees with zero coefficient.

## Source or original work

    Elham Mehdi-Nezhad, Domination and maximal intersecting families in comaximal graphs of commutative rings, November 2026 preprint. Problem Seven dot Three, the independent domination polynomial and its unimodality.

## Definitions and assumptions

    For $R=\mathbb Z/n\mathbb Z$ with $n\ge 2$, the core $\mathcal G(R)$ is the graph induced on $R\setminus(U(R)\cup J(R))$, where $U(R)$ is the unit group and $J(R)$ is the Jacobson radical. Distinct vertices $a,b$ are adjacent if $Ra+Rb=R$. The coefficient of $x^d$ in $D_i$ counts independent dominating sets of size $d$.
    
    Let $P$ be the set of distinct prime divisors of $n$, and put $j=n/\prod_{p\in P}p$. When $|P|\ge 2$, Theorem 5.5 expresses the polynomial as
    $$
    D_i(\mathcal G(R);x)=\sum_{\mathcal F}x^{\sum_{A\in\mathcal F}w(A)},\qquad
    w(A)=j\prod_{p\in P\setminus A}(p-1),
    $$
    where $\mathcal F$ ranges over the inclusion-maximal pairwise-intersecting families of nonempty proper subsets of $P$. For $|P|=1$ the core has no vertices, and its only independent dominating set is the empty set, giving $D_i=1$. This agrees with the sum over the single empty family.
