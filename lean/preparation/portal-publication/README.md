# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Van Herstraeten–Cerf–Guha–Gagatsos question on photon-addition majorization with the second mode fixed

## Original statement

    Let $\hat{\sigma}^{k,l}_\lambda$ be the state obtained by adding $k$ photons to the first mode and $l$ photons to the second mode of a two-mode squeezed vacuum, normalizing the resulting pure state, and tracing out the second mode. With $n\in\mathbb{N}$ the Schmidt index, its eigenvalue probabilities are
    
    $$
    \begin{aligned}
    w_n^{k,l}(\lambda)&=\lambda^n\binom{n+k}{k}\binom{n+l}{l},\\
    p_n^{k,l}(\lambda)&=\frac{w_n^{k,l}(\lambda)}{\displaystyle\sum_{m=0}^{\infty}w_m^{k,l}(\lambda)}.
    \end{aligned}
    $$
    
    The authors report numerical evidence for the following comparison. Does it hold for all the indicated parameters?
    
    $$
    \hat{\sigma}^{0,l}_\lambda\succ\hat{\sigma}^{k,l}_\lambda
    \qquad (k,l\in\mathbb{N},\ 0\le\lambda<1).
    $$
    
    Equivalently, for every such choice of parameters, does there exist a matrix $D$ satisfying the column-stochastic conditions below and the following identity?
    
    $$
    p_i^{k,l}(\lambda)=\sum_{j=0}^{\infty}D_{ij}\,p_j^{0,l}(\lambda)
    \qquad (i\in\mathbb{N}).
    $$

## Source or original work

    Zacharie Van Herstraeten, Nicolas J. Cerf, Saikat Guha, and Christos N. Gagatsos, Majorization theoretical approach to entanglement enhancement via local filtration, arXiv:2312.02066v2 (21 January 2026). Section V, p. 11, right column, archived text lines 755–765. In the paragraph following Eq. (29), the authors write “we observe from numerics” and “appears to hold in general” for the comparison after a “fixed photon addition (or subtraction)” on the second mode.

## Definitions and assumptions

    Take $\mathbb{N}=\{0,1,2,\ldots\}$ and $\lambda=\tanh^2 r$ for $r\in[0,\infty)$. Both states use the same $\lambda$ and the same photon count $l$ on the second mode. At $\lambda=0$, both spectra are the point mass at index zero, with $\lambda^0=1$.
    
    Majorization is the probability-vector relation of Section I. With row and column indices in $\mathbb{N}$, a column-stochastic matrix $D$ satisfies
    
    $$
    \begin{aligned}
    D_{ij}&\ge0,\\
    \sum_{i=0}^{\infty}D_{ij}&=1\quad(j\in\mathbb{N}),\\
    \sum_{j=0}^{\infty}D_{ij}&\le1\quad(i\in\mathbb{N}).
    \end{aligned}
    $$
    
    For $0<\lambda<1$, Eqs. (4) and (6) give $\hat{\sigma}^{0,-l}_\lambda\equiv\hat{\sigma}^{0,l}_\lambda$, where $\equiv$ denotes equality of spectra and $-l$ indicates subtraction when $l>0$. At $\lambda=0$, positive photon subtraction annihilates the input vacuum, so the resulting zero vector cannot be normalized.
