# Envy-free cake cutting

This project formalizes the Aziz–Mackenzie protocol in Algolean's Robertson–Webb query language.
The mathematical specification follows [version 13 of the paper](https://arxiv.org/html/1604.03655v13).
The [authors' Lean development](https://github.com/SimonWMackenzie/aziz-mackenzie-bounded-lean)
provides theorem statements and boundary cases for comparison.

## Target theorem

For each positive `n`, construct a single `Prog (RobertsonWebbQuery (Fin n))` returning shares.
The program receives its information about agents through queries. For every profile of finite
valuations on `UnitI` that vanish on singletons, prove that every legal execution returns
pairwise disjoint, measurable shares covering the entire cake and satisfying Algolean's `EF`.
Bound the sum of `RWCosts.evals` and `RWCosts.marks` by `n ^ (n ^ (n ^ (n ^ (n ^ n))))`.
Algolean's `Alloc` supplies measurability and `Alloc.IsComplete` supplies coverage. Pairwise
disjointness is a separate obligation, including at the endpoints.

## Milestones

1. **One interval.** Implemented in [Basic.lean](Envyfreecakecutting/Basic.lean) and
   [IntervalCut.lean](Envyfreecakecutting/IntervalCut.lean). Prove adjacent-interval additivity,
   continuity and divisibility. Implement a bounded cut and prove its value and exact query cost.
2. **Pieces, replies and small protocols.** Encode a finite subdivision of the physical cake with
   an explicit owner for each boundary point. Interpret holdings and residue as disjoint sets.
   Compile evaluation and cutting on an ordered, disconnected residue to raw interval queries.
   Maintain the paper's table of agent values on elementary intervals, charging its initialization
   and updates. Give `Prog` a relational interpretation allowing any legal reply at each query and
   recover `Prog.eval` and `Prog.time` for the supplied interpreter. The two-agent interval
   case is verified in [CutAndChoose/Protocol.lean](Envyfreecakecutting/CutAndChoose/Protocol.lean).
   The shares partition the input interval and satisfy `EF` even on ties or zero-valued inputs.
   The protocol uses three evaluations and at most one mark.
3. **SubCore and Core (§3.1).** Implement benchmark-preserving trims and the persistent symbolic
   tie history. Prove SubCore's neat allocation contract, including an available untrimmed piece.
   Derive Core's envy-freeness, whole shares, residue invariant and recurrence for primitive
   queries. Use repeated Core and ConnectedPieces to prove the two partial-allocation theorems
   with the published `n³ (n²)ⁿ` bound.
4. **Domination and recursion (§§3.2–3.6).** Prove that allocating a residue to a dominated
   group preserves envy-freeness. Formalize snapshots, extraction, Discrepancy and GoLeft.
   Each routine must account for every allocated or returned piece. Prove the progress statement
   that yields a proper agent subset and bound the queries used to reach it.
5. **Main and its bound (§4).** Supply verified protocols for the one- through four-agent base
   cases, including the four-agent protocol called by Main. Compose the routines by induction
   on agent count. Solve the cost recurrences separately and apply them to the cost of the same
   program whose allocation was proved correct.

## Proof API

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
