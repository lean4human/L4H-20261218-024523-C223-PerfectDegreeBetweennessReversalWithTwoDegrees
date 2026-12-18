# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Simultaneous Kendall and Spearman reversal of degree and betweenness with two vertex degrees

## Original statement

    Does there exist a finite connected simple unweighted graph with exactly two distinct vertex degrees in which Kendall's $\tau_b$ and Spearman's $\rho$ between vertex degree and unnormalized geodesic betweenness are both $-1$?
    
    Equivalently, does there exist such a graph in which degree $d$ and betweenness $B$ have the same two tie classes in reverse order? The frozen proposition asks for a graph satisfying
    $$d(u)\le d(v)\quad\Longleftrightarrow\quad B(v)\le B(u)\qquad (u,v\in V).$$
    The rest of Problem 4 asks for the minimum vertex count and the minimum cycle rank at each fixed number of distinct degrees. These are separate objectives, and their minimizers may differ.

## Source or original work

    Mostafa Mohamed Samy Mostafa, A Cyclomatic Phase Transition for Degree–Betweenness Rank Inversion in Connected Graphs, arXiv:2612.25511v1 (2026). Section 6, Problem 4, final question on two distinct degrees, p. 13. The statistics are defined in Section 2.1, p. 4.

## Definitions and assumptions

    Let $G=(V,E)$ be a finite connected simple unweighted graph. For distinct $s,t\in V$, let $\sigma_{st}$ count shortest paths from $s$ to $t$ and let $\sigma_{st}(v)$ count those passing through $v$ internally. The unnormalized score is
    $$B(v)=\sum_{\substack{\{s,t\}\subseteq V\setminus\{v\}\\|\{s,t\}|=2}}\frac{\sigma_{st}(v)}{\sigma_{st}}.$$
    Connectivity ensures $\sigma_{st}>0$ for each summand. Both correlations are defined when the two scores are nonconstant. Kendall's $\tau_b$ adjusts the concordant-minus-discordant count for ties in each score. Spearman's $\rho$ is the Pearson correlation of the two ascending midrank vectors, with average ranks within each tie class.
