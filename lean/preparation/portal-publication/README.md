# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Diametral Fiedler extrema in positively weighted spinal trees (Pineda Montoya et al., Question 9.1)

## Original statement

    Let $T=(V,E)$ be a finite tree with at least two vertices. A spine is a diametral path containing every vertex of degree at least three. A tree with a spine is called spinal.
    
    For positive edge weights $w$, give $T$ the weighted combinatorial Laplacian
    $$
    (L_wu)(v)=\sum_{z:\{v,z\}\in E} w_{\{v,z\}}\bigl(u(v)-u(z)\bigr).
    $$
    A Fiedler vector is any nonzero real eigenvector for the smallest positive eigenvalue of $L_w$.
    
    Does every Fiedler vector $u$ of every spinal tree with arbitrary positive edge weights satisfy
    $$
    d_T(x,y)=\operatorname{diam}(T)
    $$
    for every global maximum vertex $x$ and every global minimum vertex $y$ of $u$? Does the same assertion hold at least when the weights are constant along each pendant path attached to a spine?

## Source or original work

    Santiago Pineda Montoya, Edisson Gallego González, Jaiberth Porras Barrera, Johan Heriberto Rúa Muñoz, When the branches fit inside the diameter: extremal entries of Fiedler vectors on trees, arXiv:2612.02764v1 (1 December 2026), DOI 10.48550/arXiv.2612.02764. §9, p. 17, Question 9.1 (both weighting regimes). Theorem A and Definition 1.1 appear in §1.2, p. 2.

## Definitions and assumptions

    Distances and diameter count edges of the underlying tree. The Laplacian uses counting measure on the vertices, and each undirected edge has a single positive real weight. In the restricted case, there must be a spine such that on each pendant path attached to it all edges have the same weight, including the edge from the root on the spine. Different pendant paths may have different weights, and the weights on the spine can vary.
