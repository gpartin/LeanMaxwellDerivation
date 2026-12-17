# LeanMaxwellDerivation

This project owns the axial corkscrew wave and its measured Maxwell limit.
The carrier proof uses the freely evolving C19 state. The approved probe
specifies which component and orientation an observer reads. The native
dispersion and its small-wavenumber derivative precede the continuum result.

Import `LeanMaxwellDerivation`. In
`LeanEinstein.Stage2.CorkscrewMaxwell`, start with `propagating_family`,
`measured_fields` and `continuum_maxwell`. These results cover the specified
family and readout. General sources, interactions and arbitrary backgrounds
are outside this claim.

The only project dependency is C19Core. Integration with other sectors belongs
in C19FieldSectors. The proof statements retain their original namespaces.

## Reproduce

Install elan and Python 3.10 or later. From the repository root run

```sh
lake exe cache get
python verify.py
```

Lean 4.36.0 and Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned.
The verifier builds every local module, checks module coverage and inspects
compiled declarations for dependencies outside propext, Classical.choice
and Quot.sound. Older imports can produce module-system style warnings.

[Sources and original license notices](NOTICE.md). The audit is adapted
from [LeanDirac.EnvironmentAudit](https://github.com/gpartin/LeanDiracDerivation/blob/b8e8807cbb5661446389094e208c5684befb2c74/LeanDirac/EnvironmentAudit.lean).
