# Construction complexity

The construction uses a perfect-matching decision oracle satisfying
[`MatchingOracleFamilyCorrect`](../MMN/CandidateSearch.lean#L20). Each query decides
whether the graph induced by the supplied active vertices has a perfect matching
([`MatchingOracleCorrect`](../MMN/MatchingQuery.lean#L39)). Lean establishes the
bounds on `calls`; the following analysis uses a sequential bit-cost model.

## Notation and query size

Let `N = k+n` be the input order, where `n` counts internal vertices in Lean.
Put `M = N+k+1` in original coordinates and `M = N+2k+1` for a specified
translated state. The exact state budget is

$$
L(k,r)=\sum_{j=0}^{\min(k,r+2)}\binom{k}{j}.
$$

For [`constructOriginal`](../MMN/Construction.lean#L110), $r$ bounds $|X|$
over feasible states $X$. For
[`constructTranslated`](../MMN/Construction.lean#L170) with a supplied feasible
state $Y$, $r$ bounds $|X\triangle Y|$. In the original-coordinate algorithm,
$Y$ is a maximum-cardinality feasible state of the input, when one exists; in the translated algorithm it is supplied and
the maximum-cardinality search runs on the flipped graph. Both normalize
by $Y$, so the normalized graph $K$ satisfies

$$
\mathrm{Feasible}(K,X)\iff\mathrm{Feasible}(G,X\triangle Y).
$$

The state cap [`StateCap`](../MMN/CandidateSearch.lean#L24) bounds $|A|$
for feasible states of the form $A\triangle Z$ in $K$. A comparison with
center $Z$ enumerates these states up to the cutoff $\min(k,r+2)$.
Taking $Z=Y$ compares the original states $A$; taking $Z=\varnothing$
compares the translated states $A$ in $K$. The initial state search is
specified by [`findInitialState_spec`](../MMN/InitialState.lean#L110).
[`stateBudget_eq_sum`](../MMN/StateSearch.lean#L369),
[`stateBudget_le_exponential`](../MMN/StateSearch.lean#L373) and
[`stateBudget_le_polynomial`](../MMN/StateSearch.lean#L378) establish the sum
and its bounds $2^k$ and $2k^{r+2}$ (the latter for $k\geq 2$).

Initialization tests at most `k+1` padded graphs, with at most `N+k` vertices
(or `N+2k` after translation). Saturation, bypass and barrier tests preserve
or decrease ambient order; successful root replacements and pair deletions
remove at least two internal vertices. The final terminal
flip adds at most `k` vertices and makes no queries. Thus every query has order at most `M`.

## Matching-query budget

Let $a$ be the order of the graph at the start of a reduction round and put
$L=L(k,r)$. The bound [`roundBudget`](../MMN/ConstructionRound.lean#L47) has
five terms:

| Operation | Query bound |
| --- | ---: |
| Extract an internal matching | $a^2$ |
| Saturate edges by bounded state comparison | $2a^2L$ |
| Count bypass repairs of stored witnesses | $a^2$ |
| Complete the graph on one infeasible state | $a^2$ |
| Materialize and compare root candidates | $a(a+2L)$ |

Their sum is at most $4(a+1)^2(L+1)$
([`roundBudget_le`](../MMN/ConstructionCost.lean#L41)). In either construction,
$a+1\leq M$ and there are at most $M$ rounds. Initialization is bounded
by [`initializationBudget`](../MMN/Construction.lean#L119), which is at most
$M+M^2$ in the corresponding coordinates. Consequently, since $M\geq1$,

$$
Q\leq M+M^2+4M^3(L+1)\leq6M^3(L+1).
$$

The two end-to-end bounds are
[`constructionBudget_cubic_coefficient`](../MMN/ConstructionCost.lean#L123)
and [`constructTranslated_cubic_queries`](../MMN/ConstructionCost.lean#L129).

## Time

Store edges as lists of ordered vertex pairs, with `O(log(M+1))`-bit vertex
labels. For a simple-graph input, the initial list has `O(N²)` records.
Saturation inserts at most `O(M²)` edges per round; materialized graphs have
at most `M²` records. For an input list of arbitrary length `E`, preprocessing
with [`canonicalEdgeList`](../MMN/ConstructionCost.lean#L82) preserves the graph
and takes `O(M²(E+1))` record comparisons. The bounds below use the simple-graph
encoding (or apply after this preprocessing).

| Function | Iterations and local work |
| --- | --- |
| `findInitialState` | At most `k+1` padded trials and `O(M²)` partner trials |
| `flipEdgeListLabels` | At most `k` flips per direction; `O(M²)` adjacency tests per flip |
| `extractMatching` | `O(M²)` partner trials per reduction round |
| `pairingOfPartner` | `O(M)` representative tests, sorting and finite indexing |
| `saturate` | `O(M²)` candidates; at most `2L-1` comparison-tree nodes per candidate, each with at most two matching queries |
| `scanMatchedPairs` | `O(M³)` crossing checks: `O(M)` pairs and `O(M²)` rejections per pair |
| `searchRepairs` | `O(M²)` bypass tests; `O(M²)` vertex pairs per materialization |
| `completeNonmatching` | `O(M²)` edge candidates, each with one active-set decision |
| `universalOn`, `completedRootCandidates` | `O(M²)` adjacency/filter entries; closed blocks found by finite scans |
| `searchRootCandidates` | `O(M)` candidates; `O(M)` neighbor decisions, `O(M²)` materialized pairs and at most `2L-1` comparison nodes each |
| `deleteInternalPair` | At most one per round; compact induced graph materialization |
| `runReduction` | At most `n+k+1 ≤ M` rounds |

Membership, insertion and deletion use linear scans; set operations and
sorting may use quadratic scans. Relabeling uses sorted lists and finite
searches. A partner function is a chain of at most `M` pair overrides,
so lookup costs `O(M)` comparisons.

Graph materialization visits `O(M²)` vertex pairs, using adjacency and
finite-set scans and relabeling. Once the endpoints of a matched pair are
computed, each crossing check uses a constant number of adjacency tests on an
edge list of length `O(M²)`. The `O(M³)` crossing checks therefore cost
`O(M^5 log(M+1))` bit operations per round. Computing the endpoints for all
pairs requires `O(M)` finite-index lookups.

For the other local iterations, a graph has at most $O(M^2)$ edge records
and a vertex set has at most $M$ members. Scanning an edge list takes
$O(M^2\log(M+1))$ bit operations, and a quadratic scan of a
vertex set has the same order of cost. Materializing a graph repeats
adjacency, membership, and index lookups over at most $M^2$ ordered pairs.
The finite indexing operations can use sorted vertex lists, and partner
lookups can scan at most $M$ overrides. These scans, list construction and counter updates fit within
$O(M^8)$ bit operations per local iteration, apart from matching decisions.

The remaining work in a reduction round comprises `O(M²(L+1))` iterations.
Including the crossing checks, the ordinary work per round is
`O(M^10(L+1))` bit operations. There are
at most `M` rounds. Initialization and terminal flips take at most
`O(M³)` such iterations in total.

The total ordinary work is thus $O(M^{11}(L+1))$. Since $L\leq2^k$,
the query counters have $O(M)$ bits. If one matching query, including
induced-graph conversion, costs $P(M)$ bit operations, the query budget
above gives a total time of

$$
O\bigl(M^3(L+1)(M^8+P(M))\bigr).
$$

Edmonds's deterministic polynomial-time maximum-matching algorithm supplies
such a polynomial `P`. Since `M=O(N+1)` and `L≥1`, the bound is
`L(N+1)^{O(1)}`, and in particular `2^k(N+1)^{O(1)}`.

## Space

A graph has `O(M²)` records; rejection tables have at most `O(M²)` states of
size at most `k`, and root candidates have at most `M` blocks of size at most
`M`. State search enumerates states on demand, using depth-first recursion of
depth at most `k`, storing the current subset and search results.
Saturation and completion have stack depth `O(M²)`;
root and repair searches and the reduction loop have depth `O(M)`.
Each frame retains a polynomial-size graph, state, table, or index list,
together with counters of $O(M)$ bits. Multiplying the polynomial frame
size by the polynomial stack depth gives polynomial space for the
construction itself. With a polynomial-space matching solver, the total
space is polynomial as well.

The bit-cost and space estimates above use the stated representation and
cost model; the Lean specifications establish correctness, output size, and
matching-query bounds.

## Reference

J. Edmonds, *Paths, Trees, and Flowers*, Canadian Journal of Mathematics 17
(1965), 449–467. [doi:10.4153/CJM-1965-045-4](https://doi.org/10.4153/CJM-1965-045-4).
