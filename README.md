# Polynomial-Size Matching-Mimicking Networks

This repository contains the paper *Polynomial-Size Matching-Mimicking Networks* and its accompanying Lean 4 formalization.

[Paper (PDF)](paper/Polynomial-Size-Matching-Mimicking-Networks.pdf) · [LaTeX source](paper/main.tex) · [SIAM LaTeX macros](https://epubs.siam.org/journal-authors)

Given a graph $G$ with a labeled terminal set $T$ and internal vertex set $I$,
a terminal state $X\subseteq T$ is feasible if $G[I\cup X]$ admits a perfect
matching. Two graphs on the same labeled terminal set are equivalent if they
have the same feasible states. A matching-mimicking network for $G$ is an
equivalent graph, possibly with fewer internal vertices.

## Main results

The [graph model](MMN/Definitions.lean) uses the vertex type
[`Vertex k n = Fin k ⊕ Fin n`](MMN/Definitions.lean#L26), with $k$ terminals
and $n$ internal vertices. The predicates are
[`Feasible`](MMN/Definitions.lean#L34) and
[`Equivalent`](MMN/Definitions.lean#L40).

Write $d(k)=\binom{5k}{2}+3k$ for the single-state repair bound and

$$
B(k)=\begin{cases}
1,&k=0,\\
2k+2\binom{k}{2}d(k),&k\geq 1.
\end{cases}
$$

These are [`repairBound`](MMN/Definitions.lean#L20) and
[`vertexBound`](MMN/Definitions.lean#L22), respectively. The main theorems are
in [MainTheorems.lean](MMN/MainTheorems.lean), in the namespace `MMN`.

| Paper result | Lean theorem |
| --- | --- |
| Theorem 1.1: an equivalent graph of total order at most $B(k)=O(k^4)$ | [`quartic_exists`](MMN/MainTheorems.lean#L26) |
| Theorem 1.2: bipartite inputs requiring mimicking graphs of total order $\Omega(k^2)$ | [`quadratic_lower_bound`](MMN/MainTheorems.lean#L32) |
| Theorem 1.3: construction with $2^k(N+1)^{O(1)}$ matching queries | [`construct_single_exponential`](MMN/MainTheorems.lean#L39) |
| Theorem 1.3: construction with $L(k,r)(N+1)^{O(1)}$ matching queries | [`construct_parameter_sensitive`](MMN/MainTheorems.lean#L49), [`construct_parameter_sensitive_translated`](MMN/MainTheorems.lean#L59) |

For Theorem 1.2, let $m=\lfloor k/4\rfloor$ with $k\geq4$. The stated
lower bound on the total order is $\max(0,m^2-2m)+k-4m$; the maximum
expresses natural-number subtraction in Lean. The mimicking graph may be
any finite simple graph. Since it has exactly $k$ terminals, a quadratic
lower bound on its total order also gives a quadratic lower bound on its
internal order.

The construction takes an [`EdgeListGraph`](MMN/EdgeListGraph.lean#L16)
and a perfect-matching decision oracle satisfying
[`MatchingOracleFamilyCorrect`](MMN/CandidateSearch.lean#L20).
Lean proves equivalence, the output bound $B(k)$, and explicit bounds on
counted matching queries. With input order $N=k+n$, the state budget is

$$
L(k,r)=\sum_{j=0}^{\min(k,r+2)}\binom{k}{j}.
$$

In original coordinates, $r$ bounds $|X|$ over feasible states $X$;
in coordinates translated by a supplied feasible state $Y$, it bounds
$|X\triangle Y|$. The [construction complexity analysis](Verification/COST_MODEL.md)
derives the corresponding running times and polynomial space from the query
bounds and the ordinary operations of the algorithm.

## Proof roadmap

### Upper bound

1. **Normalization and extremality.** An empty feasible-state family is
   represented by isolated terminals and one isolated internal vertex.
   Otherwise, flipping a feasible state translates the state family by
   symmetric difference, so the internal vertices of the normalized graph
   admit a perfect matching ([`exists_flipTerminals`](MMN/Normalization.lean#L295)).
   Choose an equivalent graph of minimum internal order and then maximum
   edge count ([`exists_extremal`](MMN/Extremal.lean#L24)). Every missing edge
   creates a new feasible state. Each internal matched pair must have a
   missing cross edge, since otherwise its endpoints could be deleted
   ([`exists_smaller_of_cross_present`](MMN/RepairWitness.lean#L21)).
2. **Counting repair witnesses.** Clone all internal matched pairs and
   eliminate the original internal vertices in the generic Tutte matrix
   ([CloneAll.lean](MMN/CloneAll.lean)). In the common residual, the repairs
   of an infeasible even state are represented by skew-coordinate evaluations;
   the representing matrix is a skew outer-product difference of rank at most two
   ([RepairBorder.lean](MMN/RepairBorder.lean)). States with no repairer
   contribute the zero matrix. The space of skew-symmetric matrices on
   $k$ coordinates has dimension $\binom{k}{2}$ over the Tutte field.
   If each such state has at most $d(k)$ bypass repairers, the number $p$ of
   internal matched pairs is at most $\binom{k}{2}d(k)$
   ([UniformRepair.lean](MMN/UniformRepair.lean),
   [`pairing_le_of_witnesses`](MMN/NormalizedCounting.lean#L92)).
3. **Bounding the repairers of a state.** A Tutte barrier for an infeasible
   even state separates the regular terminal-free odd blocks with one
   crossing edge of the fixed matching from the other cases. The barrier
   budget leaves at most $2k$ unreserved internal barrier vertices
   ([`actual_single_cross_budget`](MMN/ActualBarrierBudget.lean#L43)).
   The remaining boundary has size at most $5k$: at most $k$ terminals,
   $2k$ unreserved barrier vertices and $2k$ external partners
   ([`actual_boundary_budget`](MMN/ActualBoundary.lean#L25)). Two-stage Schur
   elimination selects at most $\binom{5k}{2}$ regular-block contributions
   while preserving the boundary residual
   ([PaddedSelection.lean](MMN/PaddedSelection.lean),
   [ActualPadded.lean](MMN/ActualPadded.lean)). A corresponding fiber quotient
   preserves every state. Extremality forces each omitted regular block to be
   a singleton ([ActualCollapse.lean](MMN/ActualCollapse.lean)), giving
   [`regular_compression_bound`](MMN/Complete.lean#L115).
   Together with the barrier charging argument, this yields the repair bound
   $d(k)=\binom{5k}{2}+3k$
   ([`bypass_repair_le_of_barrier`](MMN/RepairCountBridge.lean#L70),
   [`bypass_repair_bound`](MMN/Complete.lean#L128)).

For $k>0$, the extremal normalized graph has at most
$2\binom{k}{2}d(k)$ internal vertices.
Undoing the terminal flip introduces at most $k$ additional internal vertices,
giving $B(k)$ including the terminals. For $k=0$, the single possible state
is represented by zero or one isolated internal vertex. The general theorem is
[`mmn`](MMN/Complete.lean#L131).

### Lower bound

1. **Grid instance.** [GridInput.lean](MMN/GridInput.lean) constructs a
   bipartite graph with $4m$ terminal labels and $2m+2m^2$ internal vertices.
   All feasible states have size $2m$. Its state family encodes single
   exchanges of source and sink labels, forbids a double exchange in one
   cell, and admits simultaneous demands on rectangles of at most two rows
   and two columns.
2. **Slot system and cuts.** In any mimicker, a maximum-cardinality feasible
   state omitting at least two terminals yields a tight odd barrier
   ([TightTerminalBarrier.lean](MMN/TightTerminalBarrier.lean)). Its slot
   system characterizes the feasible states of that cardinality
   ([BarrierSlots.lean](MMN/BarrierSlots.lean)). Reindexing by the separator
   $B$ together with the omitted vertices of a fixed feasible base state $Y$
   gives a reflexive relation on $Q=B\cup\mathrm{omittedVertices}(Y)$
   ([HallExchange.lean](MMN/HallExchange.lean)). The forbidden double exchange
   produces a separating vertex in $Q$ for each cell.
3. **Distinct cuts.** Feasible rectangle demands give disjoint exchange routes
   through the cuts of distinct cells ([ExchangeRoutes.lean](MMN/ExchangeRoutes.lean),
   [GridExchange.lean](MMN/GridExchange.lean)). Thus the mimicker contains at
   least $m^2$ vertices ([`gridInput_mimicker_card`](MMN/QuadraticLowerBound.lean#L129)).
   Padding by $k-4m$ isolated terminals gives total order at least
   $m^2+k-4m$ ([`quadraticLowerBound_bipartite_padded`](MMN/QuadraticLowerBound.lean#L357)).
   In particular, its internal order is at least $\max(0,m^2-4m)$.
   The stated paper bound follows in
   [`quadraticLowerBound_paper`](MMN/QuadraticLowerBound.lean#L387).

### Construction

1. **Find a feasible state.** Padding by $q$ vertices adjacent only to
   terminals tests for a state of size $k-q$. Matching extraction by
   self-reduction then returns a maximum-cardinality feasible state, or the
   search certifies that the state family is empty
   ([`findInitialState_spec`](MMN/InitialState.lean#L110)). Normalize by a
   feasible state $Y$.
2. **Bounded comparisons.** For a nonempty feasible-state family, adding a
   single edge increases the maximum feasible-state size by at most two
   ([`feasible_card_le_of_one_edge`](MMN/StateGrowth.lean#L289)). Thus in
   the chosen coordinates, a cap of $r$ on feasible states permits saturation
   by comparing states up to size $\min(k,r+2)$. Valid root replacements
   can only lose feasible states, so bounded comparison also suffices for these
   candidates ([`compareGraphs_exact`](MMN/CandidateSearch.lean#L57)).
3. **Reduce.** Each round saturates the graph, records witnesses for missing
   edges, and scans the internal matched pairs. A pair with no rejected
   cross edge can be deleted. Otherwise the counting theorem guarantees a
   witness with more than $d(k)$ repairers if the graph is oversized.
   Completing the graph temporarily on that infeasible state exposes the
   barrier blocks ([BarrierSearch.lean](MMN/BarrierSearch.lean)); testing
   single-block root replacements gives an equivalent graph with at least
   two fewer internal vertices
   ([`reduceLarge_spec`](MMN/ConstructionRound.lean#L57)).
   [`reduceNormalized_spec`](MMN/ConstructionLoop.lean#L104) iterates this step.
4. **Return to the original graph.** The final flip restores the original
   terminal coordinates. The specifications are
   [`constructOriginal_spec`](MMN/Construction.lean#L124) and
   [`constructTranslated_spec`](MMN/Construction.lean#L180).
   [`stateBudget_eq_sum`](MMN/StateSearch.lean#L369) identifies the state
   budget with its binomial sum; the query bounds are assembled in
   [ConstructionCost.lean](MMN/ConstructionCost.lean).

## Build and verify

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.8 or later.
The Lean toolchain and Mathlib revision are pinned in `lean-toolchain` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

For a clean build with statement and axiom checks:

```sh
python3 Verification/verify.py --fresh --mathlib-cache
```

Use `python` on Windows. The declarations in [CoreAudit.lean](CoreAudit.lean)
depend only on `propext`, `Classical.choice` and `Quot.sound`.
[CI](.github/workflows/verify.yml) runs the verification; local logs are written to
`Verification/LocalLogs/`.

## License

The Lean code is licensed under the [Apache License 2.0](LICENSE). Copyright in the paper remains with the author.

## Acknowledgment

ChatGPT assisted with the design of the Lean code.
