# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the Chen–Klco one-negative-eigenvalue bound for Hildebrand matrices persist in higher dimensions?

## Original statement

    For two qudits of equal local dimension $d>3$, take a density-matrix spectrum
    $$
    \lambda_1\ge \lambda_2\ge\cdots\ge\lambda_{d^2}\ge 0,\qquad \sum_{k=1}^{d^2}\lambda_k=1.
    $$
    Let $S_+=\{(i,j):1\le i\le j\le d\}$ and $S_-=\{(i,j):1\le i<j\le d\}$. A pair of bijective rank orderings $\sigma_\pm:S_\pm\to\{1,\ldots,|S_\pm|\}$ is admissible if there exist real numbers $x_1>\cdots>x_d>0$ such that
    $$
    \begin{aligned}
    \sigma_+(p)<\sigma_+(q)&\implies x_i x_j\ge x_k x_l
    && (p=(i,j),\ q=(k,l)\in S_+),\\
    \sigma_+(p)<\sigma_+(q)&\implies \sigma_-(p)<\sigma_-(q)
    && (p,q\in S_-).
    \end{aligned}
    $$
    Thus products tied in value may be ordered consistently with these conditions. For each admissible pair form the real symmetric Hildebrand matrix $L$ by
    $$
    L_{ii}=2\lambda_{d^2+1-\sigma_+(i,i)},\qquad
    L_{ij}=L_{ji}=\lambda_{d^2+1-\sigma_+(i,j)}-\lambda_{\sigma_-(i,j)}\quad(i<j).
    $$
    Chen and Klco prove in Theorem II.2 that for $d=3$ the two such matrices have at most one negative eigenvalue each. Is the following assertion true for all higher local dimensions?
    
    For every integer $d>3$, every spectrum as above, and every admissible pair $(\sigma_+,\sigma_-)$, the number of strictly negative eigenvalues of $L$, counted with multiplicity, is at most one.

## Source or original work

    Matthew Chen and Natalie Klco, Susceptibility of qudit-qudit entanglement to quantum noise: insights from the negativity rank, arXiv:2610.10820v1 (7 October 2026). §V, Discussion, printed and PDF p. 16, right column, paragraph beginning “Given the multifaceted value of the analytic APPT purity bound”. The question concerns the persistence of the rank bound of Theorem II.2 for d > 3.

## Definitions and assumptions

    The local dimensions are both $d$ and $d$ is an integer greater than $3$. The spectrum is nonincreasing, nonnegative and sums to one. It ranges over all density-matrix spectra, including spectra of states outside the absolutely PPT (APPT) set. Ordering compatibility uses weak inequalities between products and a strictly decreasing positive witness vector. The matrix $L$ is real symmetric, so its eigenvalues can equivalently be counted using its complex Hermitian realization.
