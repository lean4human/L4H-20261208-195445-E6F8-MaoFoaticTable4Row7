# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao, Foatic Homomesy, Table 4 row 7 on rotated inverse–inversion

## Original statement

    Write $A(\pi)=[\pi(1)=1]$ and $B(\pi)=[\pi(N)=N]$, where brackets denote integer-valued indicators. The Foata bijection $F$ writes each cycle with its largest element first, orders the cycles by increasing largest element, and erases the parentheses to obtain a permutation in one-line notation. Include singleton cycles. The inverse $F^{-1}$ starts a new cycle at each left-to-right maximum.
    
    In one-line notation let $C$ complement values by $a\mapsto N+1-a$, let $R$ reverse positions, and let $I$ invert the permutation. Put $Q^2=C\circ R$, $D=Q^2\circ I$, and $\tau=I\circ F^{-1}\circ D\circ F$.
    
    Table 4, row 7 proposes the telescoping function $f=A$ with mesicity constant $c=0$. Prove the following pointwise identity for every such $N$ and $\pi$.
    
    $$
    A(\pi)-B(\pi)=A(\pi)-A(\tau(\pi)).
    $$

## Source or original work

    Peter Mao, Foatic Homomesy. arXiv:2610.40882v1, §7, p. 36, Table 4, row 7 (D−I, f = fix₁, c = 0). The caption reports exact checks for N = 4, 5, 6, 7 and also proposes f = −fix_N for this action. [Table 4, row 7](https://arxiv.org/html/2610.40882v1#S7.T4.3.8)

## Definitions and assumptions

    Let $N\ge 1$ be an integer and let $\pi\in S_N$ be a permutation of $\{1,\ldots,N\}$.
