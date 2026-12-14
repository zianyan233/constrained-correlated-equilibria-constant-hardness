# Constant-Accuracy Hardness of Constrained Correlated Equilibria

This preprint answers the constant-approximation question in [Bernasconi, Castiglioni, Celli and Farina, NeurIPS 2025, §3.2, p. 8](https://arxiv.org/pdf/2506.01899v2#page=8). It proves PPAD-hardness for finding constrained CCE and constrained CE with two actions, at most two cost constraints per player, and fixed positive incentive error and safety slack. This is a hardness result in a bounded-degree graphical encoding, not a new PPAD membership proof.

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean core](lean/EdgeCopyTransfer.lean)

The Lean module checks local signed mass and degree-three arithmetic bounds and the final scalar error transfer. The distributional reduction, its representation, and the complexity-theoretic implications are paper proofs, not Lean theorems. The exact Python fixtures test payoff transfer on fixed rational mixtures, not PPAD-hardness.

```sh
python3 -I verification/exact.py
cd lean
lake update
lake exe cache get
lake env lean -j1 -DwarningAsError=true EdgeCopyTransfer.lean
```

AI assistance was used in developing, drafting, and internally reviewing the work. Internal review is not external peer review.
