# The alternating fan in the ten-cycle

The proof of `Fan.impossible` in `FanFive.lean` uses only the blue ten-cycle, all five blue edges
from 10 to the even positions, and the matching and cycle constraints of
`Panel 10`. It allows both colors on a matched edge. We do not assume that
10 or 12 has a mate.

Write E and O for the even and odd ring positions. The hub is 10. Either of
11 and 12 will be denoted by y. Suppose there is no red nine-cycle or blue
eleven-cycle.

## Two restrictions from the blue cycle

The odd positions together with 10 form a red-only clique. Moreover, y
cannot have blue neighbors on both sides of the ring. To see the two
claims, rotate any chosen odd position to 1, keeping the parity classes.

* A blue edge 1–10 permits insertion into 1–2. A blue edge from 1 to an
  odd j greater than 1 gives the blue cycle following 0, 1, then j down to
  2, then 10, then j+1 up to 9, then 0. An empty final segment is allowed.
* If y sees 1 and an even e in blue, the cases e = 0, 2 again permit
  insertion. For e at least 4, take 0, 1, y, then e down to 2, then 10,
  then e+2 up to 9, and return to 0. Only e+1 is omitted from the ring.

The Lean lemma `Fan.around` uses the even rotations and lists the paths at
each of these short distances. It does not branch on any extra edge colors.

## Two red cycles suffice

The five odd positions have five distinct mates among E, 11 and 12. At
least two mates k and l are even. Call their paired odd positions i and j.
If y has any blue neighbor in O, then every edge from y to E is red.
Write c, d and f for the other three odd positions. The red nine-cycle

$$i,k,y,l,j,c,d,10,f,i$$

is impossible. Thus neither 11 nor 12 is blue-adjacent to any odd position.
The five odd mates now exhaust E.

Take any even e with odd mate i. If e–y is red, let z be the other outsider
among 11 and 12. Write j, c, d and f for the other four odd positions. We
obtain the red nine-cycle

$$i,e,y,j,c,z,d,10,f,i.$$

Consequently both 11 and 12 are blue-adjacent to every even position.

Finally 11 has a mate. Its mate cannot be odd, and every even already has
one. The only remaining possibilities are 10 and 12. In either case,
traverse the blue path 0 through 8, then the mate, then 11 and return to
0. This is a blue eleven-cycle.

The two red cycles use only five odd vertices, the indicated matching
edges, and the forced red adjacencies. No enumeration of mates or search
over colorings is needed.

## The four-contact residual

The related lemma `fanFour` treats the remaining configuration with
contacts 0, 2, 4 and 6, a red spoke 10–8, and red spokes from 11 and 12 to
all five odd positions. The red edges can still be wild.

The blue ten-cycle and the four contacts force the edges 1–3, 3–5, 5–7,
1–10 and 3–10 to be red. A blue choice for any of these edges gives a
blue eleven-cycle by insertion or reversal. These five edges and the
known red spokes give a red path of length seven from 10 to each of
1, 3, 5, 7, 9, 11 and 12, avoiding 8. For example, the path to 1 is

$$10,3,5,7,11,9,12,1.$$

Thus 8 has no red edge to any of the seven endpoints. All seven edges are
blue. In this enlarged blue graph, every pair of distinct odd positions,
and every pair consisting of an odd position and any of 10, 11 and 12, are
the endpoints of a blue path of length ten. The proof in `FanFour.lean`
lists the paths explicitly. Each of these pairs must therefore be
nonblue. Now 8 cannot be an odd vertex's mate because the edge would
have to be red too. The five odd positions have only 0, 2, 4 and 6 left
for their distinct mates, which is impossible.
