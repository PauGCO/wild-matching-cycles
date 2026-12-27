# Extending the local argument to four outsiders

The local extension theorem starts with a blue cycle on $m$ vertices, $k$ outsiders and a maximum outside blue degree $D$ into the cycle. The target red length is $2k+d$. The new argument allows $k=4$ and retains all other hypotheses in `Window`.

## Where the old bound mattered

Let $N$ be the number of exceptional outsiders and let $M$ count the anchors whose matched partners lie outside the available part of the ring. Write $u$ for the parity of the board and $\alpha$ for the total length of the two attachment lists. There are $k-N>0$ ordinary outsiders. An ordinary outsider is rich if it has at least $w+1$ red neighbors in the available part of the ring.

The argument in `Scene.second` uses the existence of a rich outsider only after the short construction has failed, and only if either $M=N$ and $u=0$, or $N+u=2$.

Suppose that no ordinary outsider is rich. A paired ordinary outsider cannot have an ordinary partner, because one member of such a pair must be rich. The counting bound in `weakCovered` now gives

$$
0 < k-N \le N-M+u.
$$

This rules out $M=N$ and $u=0$. In the other branch $N+u=2$, so

$$
4 \le k \le 2N-M+u=4-u-M.
$$

Thus every inequality is an equality, and $k=4$, $N=2$, $M=u=0$.

## The missing contradiction

The short construction succeeds whenever $(k-N)+1\le g+\alpha$. Its failure in the equality case gives $3>g+\alpha$. Since $g\ge1$, we have $\alpha<2$. The attachment rule `ChoiceQ.firstDirect` then makes the first list empty. By `ChoiceQ.backL`, the first anchor's mate would occur in that list if it were in the available ring. It must therefore lie outside, and this anchor contributes to $M$. This contradicts $M=0$.

The proof changes when the rich outsider is requested. The attachment information is already available at that point. The contradiction removes the reason for requiring five outsiders.

## Applications

The following parameter choices fit the same extension theorem. They are illustrative, since Direct.shortRing checks the general inequalities in Lean. The ring length is $t-1$ and the board size is $m+k$.

| $(s,t)$ | $m$ | $k$ | $d$ | $D$ | $g$ | $w$ | $u$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| (11,11) | 10 | 4 | 3 | 4 | 1 | 2 | 0 |
| (12,13) | 12 | 4 | 4 | 5 | 1 | 2 | 0 |
| (12,14) | 13 | 4 | 4 | 5 | 1 | 3 | 1 |
| (14,14) | 13 | 5 | 4 | 5 | 1 | 3 | 0 |

The last row already satisfied the five-outsider bound. The proof of the local theorem depends only on local lemmas. Its place in the induction is explained in [DIRECT.md](DIRECT.md).
