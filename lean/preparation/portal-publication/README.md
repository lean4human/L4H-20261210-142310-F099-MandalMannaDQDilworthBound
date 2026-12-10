# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mandal–Manna Conjecture 10.10 on the Dilworth bound for non-local distance signless Laplacian eigenvalues

## Original statement

    For every connected $\mathcal{C}$-graph $G$, every eigenvalue $\theta$ of $D^{Q}(G)$ that is not a local block eigenvalue has $\operatorname{mult}(\theta)\leq\nabla(G)$.

## Source or original work

    Pallabi Manna, Santanu Mandal and Fernando C. Tura, The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix, arXiv:2611.06981v1 (4 November 2026). §10.1, Conjecture 10.10, printed p. 21, repeated in the prove-or-refute clause of Open Problem 14.6, printed p. 23. See Definition 2.3 for the creation sequence, §2 for the matrix, Proposition 10.4 and Theorem 10.5 for the even-length block decomposition, and §6.1 for the vicinal preorder and Dilworth number.

## Definitions and assumptions

    Work with finite simple undirected graphs. In the creation sequence $G=C(\alpha_1,\ldots,\alpha_m)$, let $m\geq1$ and $\alpha_i\in\mathbb Z_{>0}$. Start with $C(\alpha_1)=\overline{K_{\alpha_1}}$. At step $i\geq2$, set $C(\alpha_1,\ldots,\alpha_i)=\overline{C(\alpha_1,\ldots,\alpha_{i-1})\sqcup K_{\alpha_i}}$, where $\sqcup$ denotes disjoint union. Require $G$ to be connected. The one-block connected case is the single vertex.
    
    Let $d_G(u,v)$ denote shortest-path distance, let $D(G)=(d_G(u,v))_{u,v}$, and put $\operatorname{Tr}(u)=\sum_{v\in V(G)}d_G(u,v)$. The distance signless Laplacian is
    $$
    D^{Q}(G)=\operatorname{diag}\bigl((\operatorname{Tr}(u))_{u\in V(G)}\bigr)+D(G).
    $$
    Write $C_i$ for the $i$-th creation block, $\operatorname{Tr}_i$ for its common transmission, and set $c_i=1$ if $m-i$ is odd and $c_i=2$ if $m-i$ is even. The local block eigenvalues are the numerical values $\operatorname{Tr}_i-c_i$ from blocks with $\alpha_i\geq2$. Each such block contributes $\alpha_i-1$ local modes at its value, and every singleton block contributes zero. The quantified eigenvalue $\theta$ lies outside this set. Its algebraic multiplicity is its multiplicity as a root of $\det(xI-D^{Q}(G))$, which at these values equals its multiplicity in the characteristic polynomial of the creation-block quotient.
    
    For the vicinal preorder, $u\preceq v$ means $N_G(u)\subseteq N_G[v]$, where $N_G(u)$ is the open neighborhood and $N_G[v]=N_G(v)\cup\{v\}$ is the closed neighborhood. The Dilworth number $\nabla(G)$ is the minimum number of chains in this preorder covering $V(G)$, equivalently its maximum antichain size.
