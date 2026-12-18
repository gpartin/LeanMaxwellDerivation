# Finite light packets

**MAX-PACKETS**. [MaxwellPackets.lightBand](MaxwellPackets.lean) specializes the [native packet update](https://github.com/gpartin/LeanLorentzInvariance/blob/30e72d0c6faf72ab2dbebbf6e42c11bc5113acc3/LeanLorentz/NativePacketEvolution.lean) and [band estimate](https://github.com/gpartin/LeanLorentzInvariance/blob/30e72d0c6faf72ab2dbebbf6e42c11bc5113acc3/LeanLorentz/PacketBand.lean) to the free scalar light branch. Each mode must satisfy the centered dispersion relation with positive time step, phase in [0,1] and each momentum component bounded in magnitude by a radius at most 1/2.

The two conclusions concern the centered mode sum and the error of a phase sum with the same frequencies. The spatial phases are inputs of the second conclusion. The separate vector result below tests the native fields directly.

Lorentz imports the Maxwell base. This downstream package selects the current parent for that dependency. The base stays independent of Lorentz.

## Vector packets and the nonlinear test

For any finite list of the prepared transverse modes, `readout` takes the real time difference and spatial curl **after** adding the complex χ waves with real coefficients. It proves convergence at common integer samples approaching the same physical point and time. `four` differentiates the resulting fields along actual coordinate lines. Both divergences vanish and both curl equations hold, including the factor 12. Different directions and frequencies are allowed.

The superposed readout describes a free native solution only if the sum obeys both field laws. With Ψ zero, `packetStep` gives the spring recurrence. The well contributes a radial force proportional to (ρ − 361)⁵χ. By varying the full action, `compatible` proves an exact criterion for these sums. At every site and every middle layer, the squared norm ρ of the **sum**, including interference, must be 361 or zero. The first supplied layer is never a middle layer. A zero field has zero radial force.

For example, take one x-directed wave polarized along y and one y-directed wave polarized along z. Their independent wave numbers need no matching. `pairDensity` gives 361(p² + q²). `crossing` applies with p = 3/5 and q = 4/5, while `doubleRejected` excludes two full amplitudes p = q = 1. These are initial coefficients. There is no runtime normalization. This classifies finite sums in this family. Infinite spectra, matter coupling and general varying backgrounds require separate results.

## Verification

The root verification command runs this package after the existing checks. To check the packet library alone from this directory with Lean 4.36.0, run

```sh
lake build MaxwellPackets
lake env lean Audit.lean
```

The parent path is local to this checkout. External dependencies are pinned in [lake-manifest.json](lake-manifest.json). The package shares the parent's package download directory. Existing workspace overrides can point to matching local dependency checkouts. Keep them outside Git. [Audit.lean](Audit.lean) checks the declared results and the axiom dependencies of every compiled declaration in the new module. The only permitted foundations are propext, Classical.choice and Quot.sound.
