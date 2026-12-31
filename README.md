# LeanMaxwellDerivation

## Research paper

Greg D. Partin (2026). *Source-free Maxwell waves and nonlinear packet compatibility from a two-field C19 lattice action: A machine-checked derivation of optical transport and its local energy limits*, version 1.0. [PDF](paper/C19-Maxwell-Preprint-v1.pdf) · [LaTeX source](paper/C19-Maxwell-Preprint-v1.tex). Zenodo. [DOI 10.5281/zenodo.25642124](https://doi.org/10.5281/zenodo.25642124).

The paper documents the seven headline declarations in the verified [C19 Maxwell project](https://github.com/LeanPool/lean-pool/blob/main/LeanPool/projects/c19-maxwell.yaml) at source commit `880d86a25bf6af6e7746e4ba72f451f371d12b4a`, accepted in [PR #1396](https://github.com/LeanPool/lean-pool/pull/1396) and [PR #1443](https://github.com/LeanPool/lean-pool/pull/1443). It separates the prepared-wave results, packet compatibility and crossing energy diagnostic from universal nonlinear or experimental claims.

The manuscript and LaTeX source carry their [paper-specific license](paper/NOTICE.md), separate from the MIT code license.

[Three-dimensional radiation](RADIATION.md) extends the axial result to every
nonzero wave vector. Start with LeanEinstein.Wave.every_wavevector in
LeanMaxwellDerivation/Radiation.lean. The new prepared vacuum family has
linear, circular and elliptical real-face polarizations. Its continuum fields
obey all four vacuum Maxwell equations and local energy and momentum
conservation. The two quadratures together recover the scaled native energy and [centered momentum density](LeanMaxwellDerivation/CenteredMomentum.lean) of the exact carrier. The comparison uses both quadratures. A general nonlinear momentum conservation law remains open.

[Selection](LeanMaxwellDerivation/Selection.lean) compares two polarizations with equal energy and momentum but opposite signed electric readouts. [Medium](LeanMaxwellDerivation/Medium.lean) proves a restriction on adding matter. Keeping the **complete** vacuum chi wave unchanged for three consecutive layers forces any bounded middle-layer Psi field to vanish. A different chi wave could still give the same observed transverse signal.

## Packets and live media

The [packet library](Packets/MaxwellPackets.lean) proves the four continuum equations for finite transverse sums and classifies which of these sums satisfy the native nonlinear update. It also bounds scalar phase error.
For summable amplitudes the same density criterion applies to infinite sums.
The continuum equations require control of the derivatives, and the sampled
readouts require control of the tails of the differences.

[Response](LeanMaxwellDerivation/Response.lean) derives how a live medium
changes each real chi component from the two launch layers onward. A detector
can be compared with an infinite reference packet when the local error bound
shrinks faster than the sampling scale. [Assumptions, dependencies and verification](Packets/README.md).

## Original axial wave

This project also retains the axial corkscrew wave and its measured Maxwell limit.
The carrier proof uses the freely evolving C19 state. The approved probe
specifies which component and orientation an observer reads. The native
dispersion and its small-wavenumber derivative precede the continuum result.

Import `LeanMaxwellDerivation`. In
`LeanEinstein.Stage2.CorkscrewMaxwell`, start with `propagating_family`,
`measured_fields` and `continuum_maxwell`. These results cover the specified
family and readout. General sources, interactions and arbitrary backgrounds
are outside this claim.

[Crossing test](Packets/MaxwellPackets/Balance.lean) gives a freely evolving
two-mode example where the single-wave energy and momentum identifications
fail locally. The two magnetic readings partially cancel. The spring
balance laws retain the interference terms.

The base library depends only on C19Core. The downstream packet package also imports the pinned Lorentz work. The base proof statements retain their original namespaces.

## Reusable balance package

`LeanMaxwellDerivation/BalancePackage.lean` packages the existing prepared-wave
results into one interface containing nonnegative energy, the energy-momentum
relation, directed Poynting transport, normal stress, and signed polarization
handedness. It is still a prepared single-carrier theorem: nonlinear
superposition and propagation through arbitrary populated backgrounds remain
separate gates.

## Reproduce

Install elan and Python 3.10 or later. From the repository root run

```sh
lake exe cache get
python verify.py
```

Lean 4.37.0 and Mathlib revision
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a` are pinned.
The verifier builds every local module, checks module coverage and inspects
compiled declarations for dependencies outside propext, Classical.choice
and Quot.sound. Older imports can produce module-system style warnings.

[Sources and original license notices](NOTICE.md). The audit is adapted
from [LeanDirac.EnvironmentAudit](https://github.com/gpartin/LeanDiracDerivation/blob/b8e8807cbb5661446389094e208c5684befb2c74/LeanDirac/EnvironmentAudit.lean).

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
