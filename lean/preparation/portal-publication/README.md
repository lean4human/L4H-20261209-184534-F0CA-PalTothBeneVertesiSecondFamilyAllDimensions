# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pál–Tóth–Bene–Vértesi’s second family of bound entangled states in every dimension

## Original statement

    Do the data defining the second family $\varrho_{\mathrm{F2}}$ exist for every integer $d\ge 2$? For each such $d$, let $I=\{0,\ldots,d-1\}$. Find real matrices $Q^k\in\mathbb R^{d\times d}$, real vectors $\bar q_m\in\mathbb R^d$, labels $\mu_{ij}\in I$, real coefficients $a_{ij}$ and complex shield vectors $s_m\in\mathbb C^{I\times I}$ satisfying all of the following conditions.
    
    1. $(Q^k)^{\mathsf T}Q^k=I_d$ for every $k\in I$.
    2. $\sum_{k\in I}\bar q_m(k)\bar q_n(k)=\delta_{mn}$ for every $m,n\in I$.
    3. $Q^k_{ij}=a_{ij}\bar q_{\mu_{ij}}(k)$ for every $i,j,k\in I$.
    4. For every $i,j\in I$ with $a_{ij}\ne 0$, one has $a_{ij}^2=d/N_{\mu_{ij}}$, where $N_m=\#\{(i,j)\in I^2:a_{ij}\ne 0,\ \mu_{ij}=m\}$.
    5. $\sum_{i,j\in I}\overline{s_m(i,j)}s_n(i,j)=\delta_{mn}$ for every $m,n\in I$.
    6. The shield vectors satisfy
       $$\left(\sum_{m\in I}s_ms_m^\dagger\right)^\Gamma=\sum_{m\in I}t_mt_m^\dagger,$$
       where $t_m(i,j)=a_{ij}/\sqrt d$ when $a_{ij}\ne 0$ and $\mu_{ij}=m$, and $t_m(i,j)=0$ otherwise.

## Source or original work

    Károly F. Pál, Géza Tóth, Erika Bene and Tamás Vértesi, Bound entangled singlet-like states for quantum metrology, Physical Review Research 3, 023101 (2021), DOI 10.1103/PhysRevResearch.3.023101, arXiv:2002.12409v4. Section V, p. 9, opening paragraph of the right column, beginning “For this family of states we have constructed analytical examples”. Definition 2 and Eqs. (50)–(64) are on pp. 7–8. The introduction on p. 2 restates the existence belief.

## Definitions and assumptions

    Each shield subsystem $A'$ and $B'$ has dimension $d$. The coordinates of $s_m$ and $t_m$ suppress the common factor $|01\rangle_{AB}$ from Eq. (53). Here $a_{ij}$ denotes the paper’s $S_{ij}$, $I_d$ is the identity, $\delta_{mn}$ is the Kronecker delta, and $\dagger$ denotes conjugate transpose. On this shield block, partial transpose on $BB'$ acts on the second shield factor, so $M^\Gamma_{(i,j),(i',j')}=M_{(i,j'),(i',j)}$.
