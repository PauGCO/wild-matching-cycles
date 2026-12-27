# The induction for every smaller length at least ten

Read [Direct.lean](../src/Direct.lean) from the bottom. The whole proof of the formula proceeds by strong induction on $s+t$. The branches with $s\le 9$ have their own base cases. There is no intervening table for any $s\ge10$.

## Why the extremal choice helps

Write $F$ for the answer in the README. Given $s\ge10$, let $n=F(s,t)$ and $m=t-1$. Force a red $s$-cycle or a blue $m$-cycle on the largest even initial segment. Its size is at least the threshold at lengths $s,m$ in whichever order they occur. This is the arithmetic statement `blue_near`. All its vertices have partners. Thus under the assumption that neither target cycle exists there is an eligible blue ring, meaning an $m$-cycle all of whose vertices have partners somewhere on the board.

A contact is a blue edge from an outsider to a ring vertex. It can be wild. Take the maximum contact count $D$ over **all pairs consisting of an eligible ring and an outsider**. The set is nonempty and the counts belong to $[0,m]$. The lemma `maximum` returns the upper bound, a ring, an outsider and $D$ distinct contacts. The upper bound can be reused after a change of ring whenever the new ring is eligible. A bound referring only to the initial ring would need separate justification after that change.

## Parameters and reductions

Put $k=n-m$, $d=s-2k$ and $u=m-k-2d$. Here $k$ counts outsiders. At $s=t=3j$ we have $k=j+1$, $d=j-2$ and $u=2$. In all other cases $k=\lceil s/3\rceil$. This distinction is essential for the common argument. The structure `Shape` stores the elementary inequalities needed for the extension, which are discharged in `step` from $10\le s\le t$.

| Branch | Construction |
|---|---|
| $D\le d$ | Use the sparse construction, a short red path with alternating closure, or a tight maximum. See `low`. |
| $D>d$ and $2D+d+2\le m$, $D+k+d\le m$ | There is room for the direct path construction of `tight_middle`. |
| Remaining cases with $u\ge3$ | `longRing` sorts the geometry by $u$ and the difference $D-d$. |
| Remaining cases with $u\le2$ | `shortRing` first tries to trim the maximum. At $u=2$ it uses the appropriate boundary construction. The final unhandled range satisfies `Finish.Window`, so `extension` applies. |

The sparse branch uses the degree bound on the chosen ring. The stronger bound over every eligible ring is passed to the arguments which need it, including `trim_peak`. The contradictions all produce the same red length $2k+d=s$.

## A former obstruction in three lines of arithmetic

At $(10,10)$ we have $m=9$, $n=13$, $k=4$, $d=2$, $u=1$. Consecutive contacts would permit immediate insertion, so $D\le4$.

* For $D\le2$ apply `low`.
* For $D=3$, $2D+d+1=9=m=3D$ and $k=D+1$. This is precisely the trim condition.
* For $D=4$ the trim condition fails. The inequality $m+2>3D$ also fails. With $d=2$ this gives `penultimate_ring`.

There is no classification of contact triples here. The earlier 41 templates and five exceptional triples do not appear in the proof. Other lengths use exactly the same dispatch. The long local construction is described in the proof guide on pages 4–14.

## What this does and does not remove

The induction still depends on the smaller rows. Explicit finite color splits survive there, including the bases at $(9,9)$ and $(9,10)$. The theorem for $s\ge10$ has no additional search over colorings of boards at specific lengths. This distinction matters when discussing whether the *whole* proof is search-free.
