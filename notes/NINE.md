# Closing the nine-cycle row at eleven

[RowNine.lean](../src/RowNine.lean) uses two base cases and one extension for every $t\ge11$. The detailed proof is in [Next.lean](../src/Next.lean). Neither of the previous tables for $(9,11)$ and $(9,12)$ is required.

Take a blue ring of length $m=t-1$ on a board of order $m+3$. All ring vertices have partners. Suppose there is no blue cycle of length $m+1$ and no red cycle of length nine. Let $x$ have a largest set $S$ of blue contacts on this ring, with size $D$. Write $A=S^+$ for their successors and $V$ for the rest of the ring. The three outsiders are $x,y,z$. A wild edge is counted as a contact and is also usable in red.

## 1. Three contacts

The sparse argument suffices for $D\le2$, and for $D=3$ once $m\ge12$. At $m=10,11$, [TightLocalXI.lean](../src/TightLocalXI.lean) separates the construction of a four-vertex red path $P=abcd$ on the ring from the argument closing it. The endpoints have red edges to distinct outsiders, say $xa,dy$. The remaining set $U$ has at least six positions. Each outsider misses at most three red neighbours on the ring.

In [Splice.lean](../src/Splice.lean), join an auxiliary pair of outsiders when they share a red neighbour in $U$. If $x,z$ and $z,y$ can use distinct shared neighbours $p,q$, take $x,a,b,c,d,y,q,z,p,x$. Two observations handle the other possibilities.

* If a pair has no common red neighbour in $U$, their red neighbourhoods there must be complementary triples. Both see all four path vertices in red. If the third outsider meets both triples, use it in the middle. Otherwise one outsider is isolated.
* If the two choices both give the same position, another position is shared by some pair. Indeed on five other positions each outsider has at least two red neighbours. A new shared neighbour for $x,y$ lets us exchange the middle outsider when $z$ sees at least one endpoint in red. If $z$ misses both endpoints then $z$ misses at most one position in $U$, so $x,z$ have at least two choices directly.

For the isolated case, suppose $z$ shares no red neighbour with either $x$ or $y$ in $U$. Then $x,y$ see the same triple in red and $z$ sees its complement. All blue spokes are accounted for and are blue-only. Hence all outsiders see all of $P$ in red and every ring vertex's partner lies on the ring.

Choose a member $q$ of the first triple with mate $q'$ outside $\{b,c\}$ and another member $r$ distinct from $q,q'$. If $zq'$ is red, take a three-vertex subpath $uvw$ of $P$ avoiding $q'$. The cycle is $x,q,q',z,u,v,w,y,r,x$. Otherwise $q'$ lies in the first triple. The cycle is $x,q,q',y,a,b,z,c,d,x$. See [Isolated.lean](../src/Isolated.lean).

## 2. A common neighbour without an extra position

The lemma `meet` in [Overlap.lean](../src/Overlap.lean) is valid for any $D$ with $2D<m$. Suppose $y$ sees an anchor in $A$ in blue. The two-outsider insertion rule forces $y$ to see every second successor in $S^{++}$ in red. These positions lie in $V$. If a distinct outsider $z$ shares no red neighbour with $y$ there, it sees all of $S^{++}$ in blue.

Apply the same insertion rule with $y,z$ in the two roles. If $y$ saw any $j\in S$ in blue, the chosen anchor of $y$ and $j$ would be contacts of $y$ whose successor and second successor respectively are contacts of $z$, impossible. Thus $y$ sees all of $S$ in red, so $z$ sees all of $S$ in blue too. The degree bound forces $S^{++}=S$. The nonempty union $S\cup S^+$ is closed under the cyclic successor. It would contain all $m$ positions but has size at most $2D<m$.

## 3. Four contacts and a spare position

When $D=4$, remove $A$ and one specified position. If the remaining positions contain no shared red neighbour of any two outsiders, every such position sees at least two of the three outsiders in blue. Consecutive remaining positions would share a blue outsider, which could be inserted. Hence $2(m-5)\le m$. Since $m\ge10$, equality holds and the five positions alternate.

The contacts in $S$ lie among the alternating positions because their successors are excluded. Rotate the single gap to position 8. The hub sees $0,2,4,6$ in blue, and the other outsiders both see 8 in blue. They see the odd positions in red by the two-outsider rule and the prohibition on consecutive contacts. The four-contact argument in [FAN.md](FAN.md) now gives a contradiction. This proves `spare` in [Decagon.lean](../src/Decagon.lean).

## 4. Five or more contacts

At $m=10$ five contacts must alternate. The five-contact argument of [FAN.md](FAN.md) excludes this case. For $D=5$ on longer rings, $m-D\ge6$ gives room for `case4`. For larger degrees the existing path constructions apply. The concluding case analysis is in `large_three`, `one_case` and [NextCases.lean](../src/NextCases.lean).

The two fan proofs still construct short cycles explicitly. The removed step is the enumeration of lists of contact masks and triples of masks. The two starting cases of the induction still use finite color splits.
