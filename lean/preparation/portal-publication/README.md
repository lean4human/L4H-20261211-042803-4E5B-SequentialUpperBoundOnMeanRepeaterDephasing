# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sequential upper bound on mean dephasing for an earliest-swapping repeater

## Original statement

    For each integer $n>8$, let $N_1,\ldots,N_n$ be independent geometric numbers of attempts with success probability $p_n$, counting the successful attempt. Thus $\Pr(N_i=k)=p_n(1-p_n)^{k-1}$ for $k=1,2,\ldots$.
    
    In the parallel scheme, start with the ready times $(N_1,\ldots,N_n)$. At each step choose an adjacent pair $(a,b)$ with the least value of $\max(a,b)$ among the current adjacent pairs. Charge $|a-b|$ and replace the pair by $\max(a,b)$. Continue until a single entry remains, and let $\widetilde D_n$ be the sum of the charges. The selection among ties can depend on the ready times.
    
    In the fully sequential scheme, generate segments from left to right and swap immediately upon each new success after the first one. Its total dephasing is $D_n^{\mathrm{seq}}=\sum_{i=2}^n N_i$, with mean $(n-1)/p_n$.
    
    The extrapolation in the mean-dephasing row of Table Four asserts that for every such $n$ and every choice among ties, the parallel mean is finite and
    $$
    \mathbb E[\widetilde D_n]<\mathbb E[D_n^{\mathrm{seq}}]=\frac{n-1}{p_n}.
    $$

## Source or original work

    Lars Kamin, Evgeny Shchukin, Frank Schmidt, and Peter van Loock, Exact rate analysis for quantum repeaters with imperfect memories and entanglement swapping as soon as possible, arXiv preprint, first version, 2022. The authors extrapolate the comparison after Table Three on page thirty and use it in Table Four.

## Definitions and assumptions

    Use the common model of Tables Three and Four. The total distance is $L=800\,\mathrm{km}$, the segments have equal length $L_0=L/n$, the attenuation length is $L_{\mathrm{att}}=22\,\mathrm{km}$, and $p_{\mathrm{link}}=F_0=1$. Swapping is deterministic, and the memories have no storage cut-off. Measure total dephasing in the elementary time steps used in the two tables. The per-attempt success probability is $p_n=p_{\mathrm{link}}\exp(-L_0/L_{\mathrm{att}})=\exp\!\left(-\frac{800}{22n}\right)$.
