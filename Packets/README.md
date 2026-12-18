# Finite scalar light packets

**MAX-PACKETS**. [MaxwellPackets.lightBand](MaxwellPackets.lean) specializes the [native packet update](https://github.com/gpartin/LeanLorentzInvariance/blob/30e72d0c6faf72ab2dbebbf6e42c11bc5113acc3/LeanLorentz/NativePacketEvolution.lean) and [band estimate](https://github.com/gpartin/LeanLorentzInvariance/blob/30e72d0c6faf72ab2dbebbf6e42c11bc5113acc3/LeanLorentz/PacketBand.lean) to the free scalar light branch. Each mode must satisfy the centered dispersion relation with positive time step, phase in [0,1] and each momentum component bounded in magnitude by a radius at most 1/2.

The two conclusions concern the centered mode sum and the error of a phase sum with the same frequencies. The spatial phases are inputs of the second conclusion. Deriving the two vector readouts from the summed state and checking all constraints remains open. No nonlinear superposition claim follows.

Lorentz imports the Maxwell base. This downstream package selects the current parent for that dependency. The base stays independent of Lorentz.

## Verification

The root verification command runs this package after the existing checks. To check the packet library alone from this directory with Lean 4.36.0, run

```sh
lake build MaxwellPackets
lake env lean Audit.lean
```

The parent path is local to this checkout. External dependencies are pinned in [lake-manifest.json](lake-manifest.json). The package shares the parent's package download directory. Existing workspace overrides can point to matching local dependency checkouts. Keep them outside Git. [Audit.lean](Audit.lean) checks the declared results and the axiom dependencies of every compiled declaration in the new module. The only permitted foundations are propext, Classical.choice and Quot.sound.
