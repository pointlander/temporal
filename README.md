# temporal

A Lean 4 proof that quantum time uncertainty is uncertainty in the order of events.

A clock that resolves time to accuracy `Δt` carries an energy uncertainty (Mandelstam–Tamm). That energy, through the weak-field Einstein equation, shifts the metric that decides which of two events is earlier. The shift is at least `(tₚ / Δt)²`, and it is of order one when `Δt` reaches the Planck time.

## What Lean checks

`G`, `ℏ`, and `c` are positive rationals. The Planck time is carried as its square

```text
tₚ² = G ℏ / c⁵
```

so the argument stays inside `Rat`. Lean checks the inequality. Two physical laws are hypotheses on `Timing`:

- Mandelstam–Tamm: `ΔE Δt ≥ ℏ / 2`
- The region that fixes causal order is at most one light-travel distance, `L ≤ c Δt`

The metric shift is the weak-field Einstein equation, `|δg₀₀| = 2 G ΔE / (c⁴ L)`.

## Theorems

All of these are in `Temporal/Order.lean`, namespace `Temporal.Timing`.

| Theorem | Statement |
| --- | --- |
| `metricShift_ge_planck_ratio` | `\|δg₀₀\| ≥ tₚ² / Δt²` |
| `metricShift_eq_of_saturated` | At the Mandelstam floor and `L = c Δt`, `\|δg₀₀\| = tₚ² / Δt²` |
| `null_on_the_planck_scale` | With those equalities and `Δt² = tₚ²`, the coordinate-time separation is null |
| `timeJitter_ge_planck` | The jitter in the time separation is at least `tₚ² / Δt` |
| `resolution_ge_planck` | A jitter that still fits inside the timing resolution forces `Δt² ≥ tₚ²` |
| `order_indefinite_of_sub_planck` | If `Δt² ≤ tₚ²`, then `\|δg₀₀\| ≥ 1`, so the order of the two events is indefinite |
| `clock_order_ambiguous` | If `Δt² ≤ tₚ²`, the jitter is at least `Δt`, so that separation is compatible with both orders |
| `both_orders` | Any separation within `Δt` reaches both signs inside the jitter window |
| `order_reverses_below_planck` | If `Δt² < tₚ²`, the clock's own jitter window runs below zero and above zero |
| `clock_interval_not_timelike` | If `Δt² ≤ tₚ²`, then `g₀₀ Δt² ≥ 0`, so the coordinate-time separation is not timelike |
| `interval_spacelike_below_planck` | If `Δt² < tₚ²`, then `g₀₀ Δt² > 0`, so the coordinate-time separation is spacelike |
| `timelike_timing_above_planck` | If `tₚ² < Δt²`, some clock spread over one light-travel distance stays timelike and keeps one order |
| `tight_timing_reverses_above_planck` | If `tₚ² < Δt²`, the Mandelstam energy packed into `L = c tₚ² / (2 Δt)` makes the separation spacelike and the order window cross zero |
| `orders_split_above_planck` | If `tₚ² < Δt²`, one Mandelstam energy is a legal timing at both radii: timelike with one order when spread over `c Δt`, and spacelike with a crossing window at `L = c tₚ² / (2 Δt)` |
| `null_timing_above_planck` | If `tₚ² < Δt²`, the Mandelstam energy localized at `L = c tₚ² / Δt` is a legal timing whose separation is null and whose jitter window touches zero |
| `orders_trichotomy_above_planck` | If `tₚ² < Δt²`, one Mandelstam energy is a legal timing at three ordered radii `c tₚ² / (2 Δt)`, `c tₚ² / Δt`, and `c Δt`: spacelike with a crossing window, null with a window that touches zero, and timelike with one order |
| `saturated_order_by_radius` | On the Mandelstam floor, `L Δt` against `c tₚ²` decides the character: spacelike with a crossing window inside, null with a window that touches zero on the boundary, and timelike with one order outside |
| `order_indefinite_inside_boundary` | If `L Δt ≤ c tₚ²`, every timing has a non-timelike separation and jitter at least `Δt`, with no Mandelstam-floor hypothesis |
| `order_reverses_inside_boundary` | If `L Δt < c tₚ²`, every timing is spacelike and its order window crosses zero, with no Mandelstam-floor hypothesis |
| `excess_energy_reverses_on_boundary` | If `L Δt = c tₚ²` and `ΔE Δt > ℏ / 2`, the separation is spacelike and the order window crosses zero |
| `excess_energy_reverses_outside` | If `tₚ² < Δt²`, the timing at `L = c Δt` with `ΔE = c⁵ Δt / G` lies outside the null boundary and above the Mandelstam floor, and its separation is spacelike with a crossing window |
| `order_by_energy` | For every timing, `2 G ΔE` against `c⁴ L` decides the character: timelike with one order below, null with a window that touches zero at equality, and spacelike with a crossing window above |
| `sub_planck_exceeds_energy_threshold` | If `Δt² < tₚ²`, every timing has `c⁴ L < 2 G ΔE`, so it lies strictly above the threshold in `order_by_energy` |
| `sub_planck_meets_energy_threshold` | If `Δt² ≤ tₚ²`, every timing has `c⁴ L ≤ 2 G ΔE`, so it lies on or above that threshold |
| `saturated_spread_below_threshold` | If `tₚ² < Δt²`, a Mandelstam-floor timing spread over `L = c Δt` has `2 G ΔE < c⁴ L`, so it lies strictly below that threshold |
| `saturated_planck_on_threshold` | If `Δt² = tₚ²`, a Mandelstam-floor timing spread over `L = c Δt` has `2 G ΔE = c⁴ L`, so it lies on that threshold |
| `saturated_spread_order_by_planck` | For a Mandelstam-floor timing spread over `L = c Δt`, `Δt²` against `tₚ²` decides the order: spacelike with a crossing window below, null with a window that touches zero at equality, and timelike with one order above |
| `saturated_spread_order_iff_planck` | For that same clock, `Δt²` against `tₚ²` is equivalent to the gravitational order: spacelike with a crossing window, null with a window that touches zero, or timelike with one order |
| `distortion_bridges_scales` | For a Mandelstam-floor timing spread over `L = c Δt`, the gravitational `g₀₀` equals `-(1 - tₚ²/Δt²)`: positive below the Planck time, zero at it, and negative above it |
| `order_by_distortion` | For every timing, `\|δg₀₀\|` against 1 decides the sign of `g₀₀`, the sign of `Δt − Δτ`, and whether the order is indefinite |
| `interval_splits` | The same Mandelstam energy at two radii makes the separation non-timelike nearby and timelike farther out |
| `superposition_exists` | For every positive timing, some Mandelstam source at two radii realizes both causal characters |
| `branch_orders_differ` | The nearer branch is null and the farther branch is timelike, so the events have no single order |
| `order_window_splits` | The nearer jitter touches zero and the farther jitter stays positive, so only the nearer window meets both orders |
| `order_reversal_splits` | Inside the boundary the nearer window contains both orders, while the farther window stays positive |
| `reversal_is_spacelike` | The branch with both orders is spacelike, and the branch with one order is timelike |

## Build

The toolchain is Lean `v4.37.1` (`lean-toolchain`). [elan](https://github.com/leanprover/elan) installs it. There is no Mathlib dependency.

```sh
lake build
```
