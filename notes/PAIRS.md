# Using symmetries of matched pairs

Label the matched pairs (0,1), (2,3), and so on. When the board is odd, leave the last vertex unmatched. Permuting these pairs and independently reversing any of them preserves both colors on every wild edge. For a fixed number of vertices, a single argument for a labeled path can therefore be transported to every embedding of the same kind.

## Which paths matter

Traverse a matched pair, use one ordinary edge to enter the next pair, and traverse that pair. Continue through distinct pairs. Requiring all ordinary steps to be red makes the entire path red, since the intervening matched edges may be red too. The analogous blue path uses exactly the same convention. A path through five pairs uses ten vertices and four ordinary edges.

The proof of `Five.fivePairs` in `FivePairs.lean` establishes that among six pairs one can always find such a path on five pairs in one color. It does this by a finite sequence of color choices with explicit paths, without assuming the absence of cycles. The cases (9,9) and (9,10) then share this lemma.

- For (9,9) the two colors are interchangeable, so one normalized configuration suffices as the starting point.
- For (9,10) swapping colors also swaps the target lengths. Both orientations are proved, handling six pairs before five. No interchange of lengths is implicit.
- For (8,9) there are five pairs and one unmatched vertex. The proof uses both orientations and a configuration with the unmatched vertex inserted between the second and third pair. The permutation always fixes that vertex.

## Checking a relabeling

In `OffsetPerm.lean`, `renFor` takes a permutation and an inverse encoded in base 16. The least significant digit is the image of vertex zero. The finite checks establish the bound, the left inverse and preservation of pair blocks in both directions. The operation `PairMap.game` transports the coloring. The lemma `PairMap.pull` transports a cycle back and proves injectivity in the original labels.

The symmetry arguments reduce the number of branches. They still use finite case splits. The certified conclusions are unchanged.
