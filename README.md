# Envy-free cake cutting

This project formalizes a variant of the Aziz–Mackenzie protocol in Algolean's Robertson–Webb query language.
The mathematical specification follows [version 13 of the paper](https://arxiv.org/html/1604.03655v13).
The [authors' Lean development](https://github.com/SimonWMackenzie/aziz-mackenzie-bounded-lean)
provides theorem statements and boundary cases for comparison.

If you find any mistakes, feel free to create a github issue. I am testing how reliably I can formalize quickly in a lightweight framework. Since the robertson-webb query model is technically uncomputable (both mark and eval work on real numbers), this might be a good case for lightweight formalization. 

Start with [AzizMackenzie.lean](Envyfreecakecutting/AzizMackenzie.lean) for the algorithm,
both query bounds and its correctness theorem. Import `Envyfreecakecutting.AzizMackenzie` to use them.

## Where to read the protocols

Each `Program.lean` groups the Robertson–Webb programs for one topic. The companion
modules prove correctness and query costs. Import `Envyfreecakecutting` for the full public API.

| Topic | Programs | Verification |
| --- | --- | --- |
| Interval cut | [cutWithin](Envyfreecakecutting/IntervalCut/Program.lean) | [Verification](Envyfreecakecutting/IntervalCut/Verification.lean) |
| Cut-and-choose | [choose and cutAndChoose](Envyfreecakecutting/CutAndChoose/Program.lean) | [Protocol](Envyfreecakecutting/CutAndChoose/Protocol.lean) |
| Disconnected residue | [initCache, splitPrefix and refreshCache](Envyfreecakecutting/Residue/Program.lean) | [SplitPrefix](Envyfreecakecutting/Residue/SplitPrefix.lean), [Cache](Envyfreecakecutting/Residue/Cache.lean) |
| Equal division | [equalPieces and equalPiecesFromScratch](Envyfreecakecutting/EqualPieces/Program.lean) | [Verification](Envyfreecakecutting/EqualPieces/Verification.lean) |
| One-agent SubCore | [oneAgent](Envyfreecakecutting/SubCore/Program.lean) | [Verification](Envyfreecakecutting/SubCore/Verification.lean) |
| Two-agent root SubCore | [run](Envyfreecakecutting/SubCore/TwoAgent/Program.lean) | [Verification](Envyfreecakecutting/SubCore/TwoAgent/Verification.lean) |
| Recursive SubCore | [root and run](Envyfreecakecutting/SubCore/Recursive/Program.lean) | [Correctness](Envyfreecakecutting/SubCore/Recursive/Correctness.lean), [Physical preferences](Envyfreecakecutting/SubCore/Recursive/Call.lean), [Complexity](Envyfreecakecutting/SubCore/Recursive/Complexity.lean) |
| Core | [run](Envyfreecakecutting/Core/Program.lean) | [Verification](Envyfreecakecutting/Core/Verification.lean), [Complexity](Envyfreecakecutting/Core/Complexity.lean) |
| Core sweep | [iterate and run](Envyfreecakecutting/Core/Sweep/Program.lean) | [Verification](Envyfreecakecutting/Core/Sweep/Verification.lean), [Complexity](Envyfreecakecutting/Core/Sweep/Complexity.lean) |
| Saved rounds and bounded extraction | [prepare](Envyfreecakecutting/Extraction/Loop/Preparation.lean) | [Verification](Envyfreecakecutting/Extraction/Loop/PreparationVerification.lean), [Complexity](Envyfreecakecutting/Extraction/Loop/Complexity.lean) |
| GoLeft exchanges | [run](Envyfreecakecutting/GoLeft/Program.lean) | [Verification](Envyfreecakecutting/GoLeft/Verification.lean), [Complexity](Envyfreecakecutting/GoLeft/Complexity.lean) |
| Separation before recursion | [run](Envyfreecakecutting/Main/Separation/Program.lean) | [Verification](Envyfreecakecutting/Main/Separation/Verification.lean) |
| Recursive Main | [azizMackenzie](Envyfreecakecutting/AzizMackenzie.lean), [divide](Envyfreecakecutting/Main/Program.lean) | [Verification](Envyfreecakecutting/Main/Verification.lean), [Complexity](Envyfreecakecutting/Main/Complexity.lean), [Corollaries](Envyfreecakecutting/Main/Guarantees.lean) |
| Connected candidate intervals | [candidates](Envyfreecakecutting/ConnectedPieces/Program.lean) | [Verification](Envyfreecakecutting/ConnectedPieces/Verification.lean), [Complexity](Envyfreecakecutting/ConnectedPieces/Complexity.lean) |
| ConnectedPieces round | [run](Envyfreecakecutting/ConnectedPieces/Round/Program.lean) | [Verification](Envyfreecakecutting/ConnectedPieces/Round/Verification.lean), [Complexity](Envyfreecakecutting/ConnectedPieces/Round/Complexity.lean) |
| ConnectedPieces protocol | [iterate and run](Envyfreecakecutting/ConnectedPieces/Loop/Program.lean) | [Verification](Envyfreecakecutting/ConnectedPieces/Loop/Verification.lean), [Complexity](Envyfreecakecutting/ConnectedPieces/Loop/Complexity.lean) |

## Main theorem

[azizMackenzie_spec](Envyfreecakecutting/AzizMackenzie.lean) proves that for every positive
`n` and every profile of finite valuations that vanish on individual points, every legal
execution of `azizMackenzie n` returns a complete envy-free allocation. The shares are measurable
and pairwise disjoint, including their endpoints.
[azizMackenzie_queries](Envyfreecakecutting/AzizMackenzie.lean) bounds the sum of evaluations
and marks by `n ^ (n ^ (n ^ (n ^ (n ^ n))))`.

[Runs](Envyfreecakecutting/Execution/Legal.lean) follows the actual program one question at
a time. Each evaluation adds one to `evals`. Each mark adds one to `marks` and may return any
endpoint attaining the requested value. When a target is unattainable, the reply is 1.
The same question may receive different correct answers on different occasions.
`runs_default` proves that Algolean's interpreter gives a legal execution.

### Why the query bound is smaller here

[azizMackenzie_queries_cubic](Envyfreecakecutting/AzizMackenzie.lean) proves that for
$n$ people, the total number of queries in any legal execution is at most

$$
n^{5n^2(20n+1)} = n^{100n^3+5n^2}.
$$

We count every request to value an interval or mark where a given value is reached,
including the initial measurements. Calculations with answers already received are free.

For $n \ge 5$, [Aziz and Mackenzie, §3.2](https://arxiv.org/html/1604.03655v13) use
$B = n^{n^{n^{n^n}}}$ to determine how many turns a cutter takes to shrink the leftover cake.
For the **whole division**, their Proof 4.11 gives an upper bound of $B^4$ queries and
Theorem 4.10 states the looser bound $n^B$. Our bound is smaller than $B$ itself.
The authors explicitly say they did not optimize their parameters. Two choices explain the difference.

#### We record fewer rounds for later exchanges

In one round, a cutter divides the remaining cake into $n$ pieces they value equally.
Everyone receives a share. To prepare for exchanges, people may mark strips of leftover
cake to add to each share. Two rounds **match** if, for each original recipient, the
same people marked strips in the same order.

The paper records $C' = n^C$ rounds to find $C = n^{n^n}$ matches. Its exchange procedure,
[GoLeft](Envyfreecakecutting/GoLeft/Program.lean), then selects just $D$ of those matches.
The authors already show in Proof 4.7 why the following number suffices.

$$
D = \prod_{j=1}^{n-1} \bigl((n-j+1)(nj+1)\bigr)^n \le n^{3n(n-1)}.
$$

Adding strip number $j$ leaves one round out of every $(n-j+1)(nj+1)$ for future
exchanges. Each of the $n$ shares reaches position $j$ at most once.

We aim directly for $D$ matches. Each share has at most $n-1$ places for strips, each
with a name or a blank. Across all shares there are at most $(n+1)^{n(n-1)}$ patterns.
The [number of rounds we record](Envyfreecakecutting/Extraction/Loop/Preparation.lean)
is $R = (n+1)^{n(n-1)}D$. If every pattern occurred fewer than $D$ times, there would
be fewer than $R$ rounds.

#### We use fewer turns to shrink the leftover cake

Each round gives away at least two whole pieces. In the cutter's eyes, this removes at
least $2/n$ of the remaining value. An attempt to prepare exchanges involves at most
$M = Rn(n-1)$ strips. This lets us replace $B$ with a shorter
[series of cutter turns](Envyfreecakecutting/Extraction/Bounds.lean) of length

$$
b = n(n^2+2M).
$$

The [proof of shrinkage](Envyfreecakecutting/Core/Sweep/Shrinkage.lean) shows that after
$b$ turns as cutter, a person values the leftover cake at most $f$ times as much as at the start, where

$$
f = \left(\frac{n-2}{n}\right)^b \le \frac{1}{n^2+2M}.
$$

This gives two guarantees. The proof uses $n^2 f \le 1$ to handle disputes over strips,
which can force another attempt. Since $Mf \le 1/2$, each person values all the strips
accepted in one attempt at most half as much as the cake left at the start of that attempt.

#### How the costs add up

Let $H = n^{5n^2}$. The formula for $R$ and the inequality $n+1 \le n^2$ give $R \le H$.
One round also costs at most $H$ queries. Smaller groups reuse the interval values
already measured. If each smaller division needs at most $H^k$ queries, the
[recursive estimate](Envyfreecakecutting/Main/Bounds.lean) allows $H^{k+20}$ for the
current division, including retries and up to $n(n-1)+2$ smaller divisions.
Each recursive call involves fewer people. Allowing $n$ levels and counting the initial
measurements gives $H^{20n+1}$ queries.

For $n \ge 5$, we have $100n^3+5n^2 \le 105n^3 < n^6 \le n^{n^n} = C$.
Our total query bound is therefore below even the number of rounds the paper records,
$C' = n^C < B$. For five people, the paper specifies $5^{5^{3125}}$ recorded rounds.
We record about $4.88 \times 10^{47}$ rounds and bound the whole division by $5^{12625}$ queries.

This comparison concerns the upper bounds for these two variants. It does not show
that ours asks fewer questions on every input. [Georgy Sokolov (2023)](https://arxiv.org/abs/2306.03854)
already obtained an upper bound of $n^{8n^2(1+o(1))}$ for a modified protocol.
That bound grows more slowly than ours.

## Milestones

1. **One interval.** Implemented in [Basic.lean](Envyfreecakecutting/Basic.lean) and
   [IntervalCut/Verification.lean](Envyfreecakecutting/IntervalCut/Verification.lean). Prove adjacent-interval additivity,
   continuity and divisibility. Implement a bounded cut and prove its value and exact query cost.
2. **Pieces, replies and small protocols.** An ordered residue is a finite list of physical
   intervals with explicit endpoint ownership. A split returns two ordered lists whose sets
   partition the input. Summing a valid cache evaluates the residue. Cutting at a cumulative
   component value uses no queries, and cutting inside a component uses one mark.
   [Residue/SplitPrefix.lean](Envyfreecakecutting/Residue/SplitPrefix.lean)
   Initializing an agent's row costs one evaluation per component. Refreshing the row after
   a split costs one evaluation for a subdivided component and zero for a boundary cut.
   Both resulting lists can use the refreshed row. [Residue/Cache.lean](Envyfreecakecutting/Residue/Cache.lean)
   Core's equal-division step now produces a verified partition on `Fin n` for every positive
   `n`. Zero-value inputs are partitioned by physical length. The two-agent interval
   case is verified in [CutAndChoose/Protocol.lean](Envyfreecakecutting/CutAndChoose/Protocol.lean).
   The shares partition the input interval and satisfy `EF` even on ties or zero-valued inputs.
   The protocol uses three evaluations and at most one mark.
3. **SubCore and Core (§3.1).** One-agent SubCore selects an available label from the agent's
   cache without queries. Its selected suffix meets every attainable physical or symbolic benchmark.
   Inherited rational coordinates resolve physical ties, then the least label resolves a remaining tie.
   The recursive program retains all suffix keys and cached interval values through child calls.
   [Recursive correctness](Envyfreecakecutting/SubCore/Recursive/Correctness.lean) proves that
   SubCore succeeds with feasible inherited benchmarks. At the root, distinct observed agents
   and enough labels suffice when the input pieces are ordered and their cached values are correct.
   Each participant meets its benchmark and weakly prefers its award both to every other award
   and to every unallocated input piece. A nonempty call awards a whole available suffix.
   [Query complexity](Envyfreecakecutting/SubCore/Recursive/Complexity.lean) bounds the
   evaluations and marks of the same program.
   Core gives the unused whole piece to the cutter. Its shares are envy-free and, together
   with the ordered residue, partition the input. The returned cache is correct on that residue
   for every agent. The query bound includes equal division, cache updates and recursive SubCore.
   One turn as cutter for each agent gives a proportional, envy-free partial allocation of
   the whole cake. The sweep counts initial measurements and charges one Core bound per turn.
   The total is at most `n³ (n²)ⁿ` primitive queries. For ConnectedPieces, an unassigned agent
   can cut `n` disjoint connected candidates of the required value. SubCore offers portions of those
   candidates. The cutter takes a whole piece, and the other agents keep or replace their holdings.
   The round returns an ordered layout and cache that any remaining unassigned agent can use.
   After a single pass, every agent holds a connected piece worth at least `1/(3n)` of the
   whole cake in their original valuation, and the partial allocation is envy-free. With
   `k = n + markBound n (n - 1)`, the full protocol uses at most `n * (1 + (n + 1) * k)`
   queries, including the initial measurements. A single agent receives the whole cake for free.
4. **Domination and recursion (§§3.2–3.6).** An envy-free division of the residue among
   a dominated group preserves envy-freeness for everyone. [Domination](Envyfreecakecutting/Allocation/Domination.lean)
   With at least two agents, a cutter who takes `k` turns values the final residue at most at
   `((n - 2) / n)^k` times its initial value, including when other agents cut between those turns.
   [Core shrinkage](Envyfreecakecutting/Core/Sweep/Shrinkage.lean)
   Core computes each agent's bonus over another agent from the recorded award values.
   If a bonus from any round covers the final residue in that agent's valuation, the agent
   dominates the other in the accumulated allocation. [Core bonuses](Envyfreecakecutting/Core/Sweep/Bonus.lean)
   A sweep can keep selected rounds, numbered from one, with their awards and recorded values.
   Looking up a kept round recovers its Core result. Saving it costs no extra queries.
   [Saved rounds](Envyfreecakecutting/Core/Sweep/Snapshots/Verification.lean)
   [Extraction](Envyfreecakecutting/Extraction/AttemptVerification.lean) uses these rounds to
   mark strips. A disputed strip triggers Discrepancy, which either finds two nonempty groups
   or identifies a saved bonus that is now large enough to retry.
   [GoLeft](Envyfreecakecutting/GoLeft/Program.lean) selects matching rounds and exchanges awards.
   A [successful extraction](Envyfreecakecutting/Extraction/Ready.lean) accounts for every strip
   and bounds the value that attaching strips can add to a rival's award.
   The [extraction loop](Envyfreecakecutting/Extraction/Loop/Verification.lean) clears intermediate
   bonuses and bounds the number of retries. [GoLeft](Envyfreecakecutting/GoLeft/Verification.lean)
   preserves disjointness through every exchange. Given a correct division routine for smaller
   groups, [Main's separation step](Envyfreecakecutting/Main/Separation/Verification.lean)
   returns either two groups with separate pieces or a group whose members are all dominated
   by every outsider on the remaining cake.
5. **Main and its bound (§4).** [azizMackenzie](Envyfreecakecutting/AzizMackenzie.lean) divides
   the whole cake for any positive number of agents. One agent receives everything for free.
   With two agents, Core awards both pieces whole. For three or more agents, Main calls
   separation and recursively divides the remaining pieces. A subgroup keeps its own cache
   rows and uses an embedding into the original agent type for every query.
   [Correctness](Envyfreecakecutting/Main/Verification.lean) proves complete coverage,
   pairwise disjointness and envy-freeness under Algolean's interpreter.
   [Query complexity](Envyfreecakecutting/Main/Complexity.lean) bounds evaluations and marks
   by a recurrence on the number of participants. The [closed bound](Envyfreecakecutting/Main/Bounds.lean)
   holds for every legal choice of mark.

## Proof API

`Value[a, p]` and `Complexity[a, p]` use Algolean's interpreter. The three-argument forms
`Value[a, tape, p]` and `Complexity[a, tape, p]` use a list of proposed marks. This list
exists only in the proof. [Runs.replay](Envyfreecakecutting/Execution/Legal.lean) shows
that every legal execution has such a list. The empty list recovers Algolean's interpreter.

Use `simp` to normalize observed values and costs (for example `intervalValue_self`,
`intervalValue_add_intervalValue`, `cutWithin_zero` and `time_cutWithin`). With feasibility
hypotheses, `intervalValue_eval_cutWithin` rewrites a returned prefix value to its target.
`grind` can infer endpoint membership from a cut evaluation and an ordered input interval.
Invoke `exists_intervalValue_eq` explicitly when a proof needs a witness. This keeps witness
generation out of downstream automation.

## GitHub configuration

To set up your new GitHub repository, follow these steps:

* Under your repository name, click **Settings**.
* In the **Actions** section of the sidebar, click "General".
* Check the box **Allow GitHub Actions to create and approve pull requests**.
* Click the **Pages** section of the settings sidebar.
* In the **Source** dropdown menu, select "GitHub Actions".

After following the steps above, you can remove this section from the README file.
