# A shared extension for red cycles of lengths four and five

The main lemmas are `WildCycles.Short.extend` and `WildCycles.Short.row` in
[Common.lean](../src/Common.lean). They remove all the exceptional proofs
for $(4,6)$ and $(5,t)$ with $6\le t\le9$. Only targets with $t\le5$ are
needed to start these two rows.

## The setup

Let $m=t-1\ge5$. There is a blue $m$-cycle on the fully matched prefix
of a board with $m+2$ vertices, and the two outsiders are $x,y$. Assume
there is neither a blue $(m+1)$-cycle nor a red cycle of the required length.
A contact of an outsider is a ring vertex joined to it in blue. Contacts
cannot be consecutive. The successors of its contacts, together with the
outsider itself, induce a red clique with no blue edges. A blue edge in
that clique would extend the ring by one vertex. Consequently the number
of contacts is at most two for red length four and at most three for red
length five.

## Excluding three contacts for red length five

Suppose $x$ has three contacts with successors $a,b,c$. The other outsider
$y$ cannot see two of $a,b,c$ in red. For example, edges $ya,yb$ would
give the cycle $y,a,x,c,b,y$. Whenever $y$ misses a successor in red,
the mate of that successor lies on the ring. It cannot be $x$ because
the successor has no blue link to $x$. It cannot be $y$ because a wild
edge is also red.

If $ya$ is red, then $yb,yc$ are blue. The mates $b',c'$ of $b,c$ are
two further blue neighbors of $y$, since a red $yb'$ gives
$y,a,x,b,b',y$ and likewise for $c'$. This makes four contacts.
If $y$ misses all three successors in red, its blue budget is exhausted.
The mates of $a,b$ are then red neighbors of $y$, giving the cycle
$y,a',a,b,b',y$. In both cases the five-cycle argument uses the same
successor and matching lemmas as the six-cycle row, now parameterized
by the forbidden red length.

## The two common red neighbors

Each outsider now has at most two contacts. For $m\ge6$ at least two
ring vertices are red neighbors of both. For $m=5$ choose $x$ from the
fully matched prefix of size six. Its mate lies on the ring and is a
blue contact available in red as well. Hence $x$ misses at most one
ring vertex in red, and the same lower bound of two common neighbors
follows. These two common neighbors immediately give a red four-cycle.

For a five-cycle, call $ab$ usable if $xa,ab,by$ are all red and $a,b$
are on the ring. Every common red neighbor must be an endpoint of every
usable edge, since otherwise $x,a,b,y,u,x$ is a red five-cycle. An
oriented wild edge is usable by `choose_pair`. In fact, of the $m$
possible starting vertices at most two are ruled out by $x$'s blue
contacts and at most two by $y$'s. A vertex matched to $x$ or $y$ is
already counted among these exclusions. Thus the two common red
neighbors form that same wild pair, and no purely red edge can be usable.

Suppose $x$ has two contacts. The red-only chord between their successors
cannot be usable. Both of these successors must therefore be blue contacts
of $y$. Interchanging $x,y$ gives the reverse implication. The union of
the contact sets is nonempty and closed under taking the next ring
vertex, yet it has at most four elements on a ring of at least five.
This is impossible. Each outsider has at most one contact, leaving at
least three common red neighbors. Choose one outside the usable wild edge
to finish. The formal proof uses `sparse_ring` for this last step.

## The remaining small paired bases

[PairBases.lean](../src/PairBases.lean) uses permutations and reversals of
whole matched pairs. For $(5,5)$ the alternating hexagon has ordinary links
$12,34,50$. Two share a color. A rotation by whole pairs, and possibly a
color swap, puts them in the standard positions $12,34$.

For both $(6,6)$ and $(6,7)$ use the color with target six as blue.
Either a blue six-cycle exists or there is a red path through three
matched pairs. To see the first ordinary red link, inspect $05,24,13$.
If none is red then $1,0,5,4,2,3,1$ is blue. Normalize a red link to
$12$ and inspect $05,07,34,36$. Each red outcome lengthens the path
through three pairs after relabeling. If all four are blue then
$3,4,5,0,7,6,3$ is blue. The normalized path case is then proved for
each target, first handling a path through four pairs and then the path
through three. These final lemmas still use finite color splits and
exhibit every cycle or relabeling explicitly.
