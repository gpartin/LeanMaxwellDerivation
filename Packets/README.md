# Finite light packets

**MAX-PACKETS**. [MaxwellPackets.lightBand](MaxwellPackets.lean) specializes the [native packet update](https://github.com/gpartin/LeanLorentzInvariance/blob/30e72d0c6faf72ab2dbebbf6e42c11bc5113acc3/LeanLorentz/NativePacketEvolution.lean) and [band estimate](https://github.com/gpartin/LeanLorentzInvariance/blob/30e72d0c6faf72ab2dbebbf6e42c11bc5113acc3/LeanLorentz/PacketBand.lean) to the free scalar light branch. Each mode must satisfy the centered dispersion relation with positive time step, phase in [0,1] and each momentum component bounded in magnitude by a radius at most 1/2.

The two conclusions concern the centered mode sum and the error of a phase sum with the same frequencies. The spatial phases are inputs of the second conclusion. The separate vector result below tests the native fields directly.

Lorentz imports the Maxwell base. This downstream package selects the current parent for that dependency. The base stays independent of Lorentz.

## Vector packets and the nonlinear test

For any finite list of the prepared transverse modes, `readout` takes the real time difference and spatial curl **after** adding the complex χ waves with real coefficients. It proves convergence at common integer samples approaching the same physical point and time. `four` differentiates the resulting fields along actual coordinate lines. Both divergences vanish and both curl equations hold, including the factor 12. Different directions and frequencies are allowed.

The superposed readout describes a free native solution only if the sum obeys both field laws. With Ψ zero, `packetStep` gives the spring recurrence. The well contributes a radial force proportional to (ρ − 361)⁵χ. By varying the full action, `compatible` proves an exact criterion for these sums. At every site and every middle layer, the squared norm ρ of the **sum**, including interference, must be 361 or zero. The first supplied layer is never a middle layer. A zero field has zero radial force.

For example, take one x-directed wave polarized along y and one y-directed wave polarized along z. Their independent wave numbers need no matching. `pairDensity` gives 361(p² + q²). `crossing` applies with p = 3/5 and q = 4/5, while `doubleRejected` excludes two full amplitudes p = q = 1. These are initial coefficients. There is no runtime normalization. This classifies finite sums in this family.

## Infinite series

`Series.samples` bounds each native coordinate by 19 times the absolute
coefficient. For absolutely summable real amplitudes, `Series.step` commutes
the spring recurrence with the sum. `Series.compatible` gives the same
necessary and sufficient nonlinear density criterion as for finite packets.
The criterion applies to the combined state, including interference.

Two limits require separate checks. `Series.readout` uses Mathlib's
dominated convergence theorem for series to pass from component readings
to the measured time and face differences. It requires an eventual summable
majorant on the weighted differences. `Series.four` uses Mathlib's
`hasDerivAt_tsum` under the stated `Regular` bounds to prove all four
vacuum equations. Summable amplitudes alone do not supply those bounds.

## Live medium

`Wave.Live.response` projects the action variation onto each real chi
coordinate. The load relative to the spring contains the local Psi density,
the sixth-power well derivative and the reciprocal exterior-area term.
With matching initial real layers, vanishing net projected load is necessary
and sufficient for equality of the entire real history. Equality of selected
differences alone is weaker.

`Live.propagate` bounds the error at every layer by a local recurrence
from launch and load bounds. For an envelope at most r on one sampling
window of spacing e, the absolute time and curl errors are at most 38 r/e
and 4 r/e respectively. `Series.inMedium` passes both measured limits to
a coupled history if r/e tends to zero. This sufficient test discards
cancellation and can grow rapidly. It does not prove small loading in any
particular material, source laws, or a material clock.

## What changes when two waves cross?

[Balance](MaxwellPackets/Balance.lean) proves local identities for the
combined signal. `work` accounts for the change in two-layer spring energy
with a bond flux and a signed load term. `transport` accounts for the
translation current. The spatial difference relating it to centered
momentum appears in `centered`. Opposite bonds cancel exactly. For the
summable packet reference, `packet` gives both identities without a source.
For a coupled real chi component, `coupled` supplies the load from the action.
The two-layer energy is scaled by tick squared and pairs successive bond
differences. The single-carrier limit uses a separate diagnostic measured
with forward kinetic energy and instantaneous spring energy.

The test in `crossed` launches two unit-wave-number modes. The x-directed
mode has y polarization and amplitude 3/5. The y-directed mode has x
polarization and amplitude 4/5. Both use cosine profiles. Their native
coordinates are orthogonal, so the combined chi density stays at 361
and the exact free update holds. Their magnetic readings point in opposite
directions.

At the origin and the common quarter-phase shift, the two-quadrature
Maxwell energy is 2252.64. The scaled native site diagnostic tends to
4332. The gap is exactly 51984/25, or 48 percent of the native value.
The limit keeps the site and layer fixed as the spacing tends to zero.
This is a difference between local measurements. It does not measure energy
lost during propagation. Spatial averaging would require a separate proof.

The disagreement extends to direction. With w the positive frequency of
either mode, the native centered x momentum divided by spacing squared
tends to 9 w × 361 / 25. The two Maxwell readings give −3 w × 361 / 25.
This sign reversal concerns the x component at the chosen phases. Neither
quantity is a trajectory or a group velocity.

## Verification

The root verification command runs this package after the existing checks. To check the packet library alone from this directory with Lean 4.36.0, run

```sh
lake build MaxwellPackets MaxwellPackets.Balance
lake env lean Audit.lean
```

The parent path is local to this checkout. External dependencies are pinned in [lake-manifest.json](lake-manifest.json). The package shares the parent's package download directory. Existing workspace overrides can point to matching local dependency checkouts. Keep them outside Git. [Audit.lean](Audit.lean) checks the declared results and the axiom dependencies of every compiled declaration in both modules. The only permitted foundations are propext, Classical.choice and Quot.sound.
