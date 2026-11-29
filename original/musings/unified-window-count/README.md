# Exact window counting for residue-affine tables

A table of modulus `M > 0` acts on the natural numbers. Its row at residue
`r` halts, returns a constant, or sends `Mq + r` to `a*q + c` for positive
`a` and nonnegative `c`. The seed and target windows are closed. Time zero
exists even on a halting row. Attempting a step on that row ends the orbit.

`exactCount` counts seeds whose iterate exists in the target at the specified
time. `byTimeCount` credits a seed at its first visit by the deadline.
`windowCounting` identifies each executable result with its brute-force
filter cardinality and bounds the state keys at each layer.

A state describes seeds `M*Q*h + u` with current values `M*P*h + C`.
The state carries `P`, `Q`, `C`, a half-open interval of eligible `h`, and
a multiplicity. The row is determined by `C % M`. On a positive-slope row,
the reduced form of `a*P/M` is `P'/g`. For each `v < g` the transition
substitutes `h = g*h' + v`. This multiplies `Q` by `g` and adds `a*P*v`
to the new representative. With `g = 1` this takes a single deterministic
step. Equal keys add their multiplicities. A constant row sends every
remaining parameter in a state to the same orbit. The by-time counter
removes the target preimage before it advances the remaining parameters.

Along a live prefix with slope products `S_i`, `Q_t` is the lcm of the
reduced denominators through time `t` and `P_t = Q_t*S_t`.
`Unified.frontier_period_product` proves these identities for every
stored state by tracing its live row coefficients and representative seed
through the digit splits. It also identifies the represented orbit as
`M*P_t*h + C` and bounds `C < (M+t*D)*P_t`.
`Unified.normalized_unrolling` gives the rational unrolling identity.
The state proof transports inherited cuts directly. At the current layer a
cut is of the form `ceil((Z-c)/(M*k))`, clamped at zero, where
`Z` is one of the four window endpoints with upper endpoints incremented.
The invariant `c < k*(M+t*D)` puts the cut in a short range below the
corresponding cut with `c = 0`. Here `D` is the largest nonhalting quotient-row
offset, which bounds the positive part of `c-(a/M)*r`.

Let `W` be the modulus times the product of the live row coefficients and
`s(t) = (t*W+1)^ω(W)`, where `ω(W)` counts distinct prime divisors.
The periods, numerators, and inherited-cut scales divide `W^t`, which has
at most `s(t)` divisors. Let `R_t` be the largest numerator immediately
after any digit exposure through layer `t`, with default 1. Every state
follows a deterministic excursion from its last exposure or time zero.
At that origin the representative is below `R_t*(M+t*D)`. The resulting
bound, independent of the seed upper endpoint, is

```text
(t+1) * R_t * (M+t*D) * s(t)^2 * (4*s(t)*(t*D+2))^2.
```

A state produces at most `2*M` nonempty candidates per layer. The merge
sort orders the keys, then one pass adds the weights of equal keys. Each
period and numerator divides `W^t`, the representative has the displayed
linear bound in the numerator, and the weights are bounded by the seed
population. These give `R_T` times polynomial bit time in the unary horizon
and the binary window endpoints for a fixed table. The counters never
evaluate the exposure limit.

For reciprocal slopes `1/d`, every live numerator is one. For powers of
one integer base with maximum absolute row exponent `K`, every exposure
resets the numerator to one, and the proof gives the landed one-base bound

```text
(t+1) * (t*K+1) * (M+t*D) * (4*(2*t*K+1)*(t*D+2))^2.
```

`tests/LandedOneBase.lean` maps the landed table and each of its frontier
keys into the unified model. It recovers the landed state bound by retaining
its age and anchor and using the unified period and cut bounds. The
projection can identify keys that have the same current cursor and
interval. The proof also shows that both executable counts agree.

The open counting case with an expanding prime against a distinct dividing
prime is outside the formalization's polynomial bounds. This includes
shortcut Collatz's `3/2` row, the BB(5) `5/3` return map, and the original
six-row map with multiplication by 11.

The argument is from the private Round 10b note. The running-minimum,
half-open cuts, and first-visit conventions come from Rounds 9b and 9c
and the landed one-base entry. Kontorovich and Sinai's Structure Theorem
1.2 and Stérin's Theorem 8 give progression descriptions for prescribed
trajectories in Collatz-type settings. Endrullis, Grabmayer and Hendriks
study ordered multiplicative computation in FRACTRAN. Bazille et al.
study bounded-time reachability for piecewise-affine systems with the map
supplied as input.

[Kontorovich–Sinai](https://arxiv.org/abs/math/0601622) ·
[Stérin](https://arxiv.org/abs/1907.00775) ·
[Endrullis–Grabmayer–Hendriks](https://arxiv.org/abs/0903.4366) ·
[Bazille et al.](https://arxiv.org/abs/1601.05353)

With Lean 4.33.0 and the locked Mathlib dependencies available, run
`lake build`, `lake env lean AxiomAudit.lean`, and
`python3 tests/crosscheck.py`. In the math repository, run
`lake --no-cache env python3 tests/check_landed.py` to check the corollary
against the sources in the pinned one-base bundle. The Challenge imports only Mathlib and
contains the executable definitions inline. The same definitions live in
`Unified/Model.lean` for the separate Solution build.
