# A square root saving for coloring complete geometric graphs

## Original statement

For each $n$, there exists a sufficient palette of at most $n-\sqrt{n/12}$ colors.

## Source or original work

Bose, Hurtado, Rivera-Campo and Wood prove the bound for partitions into plane trees. TOPP records the resulting coloring bound in the 2010 entry.

## Definitions and assumptions

The points are distinct and no three are collinear. Join all pairs by straight segments. Two distinct edges cross if their open segments meet. A valid coloring assigns different colors to crossing edges. A palette suffices if every such point set admits a valid coloring from it.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Edge-Coloring Geometric Graphs

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000075

File SHA-256: 7e68fbe1f6fede3b53020390f54a40191053ce69245aea4b32b127fde2ef7fd1

Problem 75, Partial and Related Results, square root saving

The best upper bound is in~\cite{bhrw-pcggp-06}:
$n - \sqrt{n/12}$.
