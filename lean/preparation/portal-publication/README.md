# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimal probability of direct four-copy universal entanglement concentration

## Original statement

    Alice and Bob share four identical copies of an arbitrary normalized pure two-qubit state $\lvert\psi\rangle=\sum_{i,j=0}^{1}C_{ij}\lvert i\rangle_A\lvert j\rangle_B$. They must fix their protocol without knowing the amplitudes or Schmidt bases. They may process all four copies jointly within each laboratory by local operations and classical communication. On success the output must be the Bell state $\lvert\phi^+\rangle=(\lvert00\rangle+\lvert11\rangle)/\sqrt{2}$.
    
    Write $\rho=\lvert\psi\rangle\langle\psi\rvert$. A protocol $P$ has completely positive, trace-nonincreasing success and failure maps whose sum is trace preserving. Its success map $\mathcal E_P$ is universal and conclusive if, for every normalized pure input, 
    $$
    \langle\phi^+\rvert\mathcal E_P(\rho^{\otimes4})\lvert\phi^+\rangle
    =\operatorname{Tr}\!\bigl(\mathcal E_P(\rho^{\otimes4})\bigr)
    =:p_P(C).
    $$
    Determine the exact pointwise optimal success probability over all such protocols and settle whether one fixed protocol attains it on every input, as required by Definition Two.
    
    For a simultaneously attaining protocol, express the answer by finding the exact coefficients $a,b$ in $a d+b d^2$, where $d=\lvert\det C\rvert^2$ is the product of the two squared Schmidt coefficients. Establish both the upper bound for every competing universal protocol and equality for one universal protocol on every normalized input.

## Source or original work

    Alexandre C. Orthey, Jr., Aby Philip, Tulja Varun Kondra and Alexander Streltsov, Optimality of universal conclusive entanglement concentration protocols, Physical Review A, volume 113, article 062404, 2026. arXiv version dated June 3, 2026. The four-copy question appears on page one in the Introduction. The definitions are on page two. The concluding remarks on page six specify direct processing as a direction for future work.

## Definitions and assumptions

    The input family consists of all normalized pure two-qubit states and includes product states. The success probability can be zero. Every history declared successful contributes to the total, and the allowed local instruments may depend on all earlier classical outcomes.
    
    The Lean model uses countable outcome histories of arbitrary finite length. It allows protocols of unbounded depth with probability-one termination. The local completeness conditions split the current effect on the measuring party's side at every step. The global completeness condition sums the effects of all terminal histories to the identity.
    
    The coefficient form for a simultaneous optimum follows from invariance under local unitaries. On Schmidt-form inputs, a fixed protocol has a degree-four homogeneous probability polynomial in the squared Schmidt coefficients after averaging the relative phase. Invariance makes that polynomial symmetric, and it vanishes on product inputs. On normalized inputs it is therefore a linear combination of $d$ and $d^2$.
