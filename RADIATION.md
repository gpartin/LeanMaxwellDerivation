# Source-free electromagnetic transport in three dimensions

For every nonzero real wave vector, the unchanged V3.7 action admits a freely evolving vacuum family whose measured fields converge to polarized Maxwell waves. The family supports local conservation of energy and all three components of momentum. The limiting speed is √12 in lattice units. This is a statement about prepared plane waves. Choosing a transverse preparation is part of the construction.

Start with [every_wavevector and polarized_radiation](LeanMaxwellDerivation/Radiation.lean) in the LeanEinstein.Wave namespace. They supply a nonzero electric reading and the fields, measurements and conservation statements for **one and the same preparation**. No simulation, fitting, independent electromagnetic degree of freedom or post-step adjustment enters the proof.

## Governing equations and provenance

The proof imports C19Core at 256162ba4119650411258c4776638458ad21a481. It uses the pinned Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Both site fields are complex triples. Write a star for componentwise conjugation. The cross product in the force summary uses the ordinary three-vector identification of exterior area.

```text
χ₀ = 19, B = 1, κ = 19
Sᵢ = |χᵢ|² + |Ψᵢ|²
Wᵢ = χᵢ × Ψᵢ
Gᵢ = Σₙ wₙ (Wᵢ − Wᵢ₊ₙ)
Hᵢ = Σₙ wₙ (χᵢ − χᵢ₊ₙ)

Ψ̈ᵢ = −Sᵢ Ψᵢ − (2/χ₀²)(Gᵢ × χᵢ*)
χ̈ᵢ = −[|Ψᵢ|² + 3(|χᵢ|² − χ₀²)⁵/χ₀⁸] χᵢ
      − (2/χ₀²)(Ψᵢ* × Gᵢ) − 2Hᵢ

qᵢⁿ⁺¹ = 2qᵢⁿ − qᵢⁿ⁻¹ + h² aᵢ(qⁿ)
```

The kinetic normalization B above is distinct from the magnetic field below. All 18 outgoing offsets enter with face weight 2 and edge weight 1. The well is the sixth power of the density departure divided by 4χ₀⁸. The local Ψ terms are |χ|²|Ψ|²/2 and |Ψ|⁴/4. Each directed area and spring term uses wₙ/(2χ₀²) and wₙ/2 respectively. Lean checks the incident Euler variation in all complex components with h = 1/19. The proof uses a synchronous update.

The Paper 45 v40.5 reference file SHA-256 digests are

```text
framework_lock_v40_5.json   aa0c54a4adb7a4cc34732a7f4ed6f0c84dc24c1792cdfc629b66cb1da963bc76
LFM_CURRENT_FRAMEWORK_V40_5.md   57b5efb0c7a2121d3c7c0f8bdf1db5f8d5d82b0e47b166c90dded42c4a61cb33
```

## 1. Exact field history

Choose a unit propagation direction d and positive wavenumber r, so k = r d. [Polarization](LeanMaxwellDerivation/Polarization.lean) constructs an oriented perpendicular frame X,Y for every d. For signed semiaxes a,b with a² + b² ≤ 361, let u = aX, v = bY and w = √(361 − a² − b²) d.

```text
A(θ) = w + u cos θ + v sin θ
T(θ) = −u sin θ + v cos θ
Ψ = 0
χ = A(θ) − i T(θ)
θ = ε k·site − layer × phaseStep(k, ε)
```

The real and imaginary oscillations keep the total squared χ magnitude exactly 361. This cancels the radial force without suppressing the dynamics. The directed spring supplies the remaining acceleration. A real ellipse of varying radius alone would not give that cancellation. This is a new family within the existing complex field space. The older real, axial circular solution remains available unchanged.

[Carrier](LeanMaxwellDerivation/Carrier.lean) pairs reverse bonds and verifies both native Euler equations for all sites and layers. [Dispersion](LeanMaxwellDerivation/Dispersion.lean) uses the C19Core Fourier symbol σ(p) = Σₙ wₙ |1 − exp(i p·n)|². The exact phase advance satisfies

```text
2(1 − cos phaseStep) = h² σ(εk)
lim phaseStep/(εh) = Ω = √12 |k|
```

The upper bound σ ≤ 96 keeps the branch real. The spatial remainder bound gives the same limiting speed for every fixed direction. The finite-spacing dispersion retains the directional dependence of the cubic stencil. Large spatial wave numbers can alias on a fixed lattice.

## 2. From observations to Maxwell

[Readout](LeanMaxwellDerivation/Readout.lean) uses the real χ components in an aligned face frame. E is the negative forward time difference divided by εh. B is the curl using three forward spatial differences divided by ε. [Sampling](LeanMaxwellDerivation/Sampling.lean) constructs integer samples approaching any point x and time t ≥ 0. It proves convergence for any such sequences with ε tending to zero from above. No phase locked detector or exact fractional site is assumed.

At θ = k·x − Ωt the limits are E = ΩT and B = k × T. [Vacuum](LeanMaxwellDerivation/Vacuum.lean) proves both divergences vanish, ∂ₜB = −curl E and ∂ₜE = 12 curl B. The measured fields are transverse and perpendicular. The older axial theorem additionally proves exact staggered equations for its specific launch. The new arbitrary-direction Maxwell statement is a continuum result.

Project E onto X and Y. The resulting coordinates are −Ωa sin θ and Ωb cos θ. For a > 0, zero b gives a line, equal absolute semiaxes give a circle, and unequal nonzero absolute semiaxes give an ellipse. The determinant of two quarter-phase readings is Ω²ab. Reversing b reverses the hand with increasing phase. For example, a = 2 and b = 0, 2, −2 or 1 give four distinct preparations in every direction.

## 3. Energy, momentum and what the detector misses

[Transport](LeanMaxwellDerivation/Transport.lean) uses vacuum units with electric coefficient one. Define the local energy uₑ, momentum g, energy flux S and momentum flux Π by

```text
uₑ = (|E|² + 12|B|²)/2
g = E × B
S = 12g
Πᵢⱼ = uₑ δᵢⱼ − EᵢEⱼ − 12 BᵢBⱼ
```

The field formulas imply equal electric and magnetic energy, uₑ² = 12|g|², S = √12 uₑ d, g = uₑ d/√12 and Πd = uₑ d. The local conservation laws are ∂ₜuₑ + div S = 0 and ∂ₜgᵢ + div Πᵢ = 0. These are densities and fluxes of the measured fields. Radiation pressure on a material wall would require an interaction model.

[NativeEnergy](LeanMaxwellDerivation/NativeEnergy.lean) checks the full complex carrier independently. At each site and layer the forward kinetic diagnostic and the site's share of directed spring energy are both σ(εk)(a²+b²)/2. All local and area contributions vanish on this preparation. The sum divided by ε² tends to

```text
Ω²(a² + b²) = uₑ(θ) + uₑ(θ − π/2).
```

Thus the real detector generally sees only part of the native energy. The two signals are quadratures of a single χ field. This proof does not identify the measured momentum with a general native Noether charge, establish a conserved Hamiltonian for arbitrary discrete trajectories, or fix SI units.

## Scope and credit

The derivation extends the axial wave work by G. D. Partin with AI-assisted formalization. It reuses the C19Core geometry, symbol remainder bounds and reciprocal variation. See [the original source notices](NOTICE.md). Transverse initial data and a face readout are specified. There is no proof of unique mode selection, charged matter coupling, arbitrary packet superposition or general Maxwell evolution on varying backgrounds. Public catalog revisions are separate from the local extensions below.

## Finite packet results

[MaxwellPackets.lightBand](Packets/README.md) applies the centered recurrence and phase estimate to a finite scalar mode sum. The original preparation and its vector readout remain unchanged. The same package now treats finite vector sums separately.

## Vector packets and the nonlinear test

For any finite list of the prepared transverse modes, `readout` takes the real time difference and spatial curl **after** adding the complex χ waves with real coefficients. It proves convergence at common integer samples approaching the same physical point and time. `four` differentiates the resulting fields along actual coordinate lines. Both divergences vanish and both curl equations hold, including the factor 12. Different directions and frequencies are allowed.

The superposed readout describes a free native solution only if the sum obeys both field laws. With Ψ zero, `packetStep` gives the spring recurrence. The well contributes a radial force proportional to (ρ − 361)⁵χ. By varying the full action, `compatible` proves an exact criterion for these sums. At every site and every middle layer, the squared norm ρ of the **sum**, including interference, must be 361 or zero. The first supplied layer is never a middle layer. A zero field has zero radial force.

For example, take one x-directed wave polarized along y and one y-directed wave polarized along z. Their independent wave numbers need no matching. `pairDensity` gives 361(p² + q²). `crossing` applies with p = 3/5 and q = 4/5, while `doubleRejected` excludes two full amplitudes p = q = 1. These are initial coefficients. There is no runtime normalization. This classifies finite sums in this family. Infinite spectra, matter coupling and general varying backgrounds require separate results.

## Centered momentum of a single carrier

[CenteredMomentum](LeanMaxwellDerivation/CenteredMomentum.lean) uses native chi samples. Pair the centered time difference with the negative centered difference along each axis using the real inner product. The four squared chords in `nativeMomentum` implement this pairing. For the exact carrier the result in component j is

```text
P_j = strength * sin(phaseStep) / tick * sin(e k_j)
```

Here e is the refinement parameter. The energy from NativeEnergy and this momentum density are independent of center and layer for this family. After dividing each by e squared and taking e to zero, `joint_limit` recovers the sum of the Maxwell densities at two phases separated by a quarter cycle. The observation locations and layers may vary with refinement. The finite expression retains the lattice sine factors.

This argument makes no identification with total momentum of an infinite plane wave. It does not prove a local momentum flux law for an arbitrary nonlinear history, a unique Noether current, or conservation for interfering packets.

## What the measurements distinguish

[Selection](LeanMaxwellDerivation/Selection.lean) compares two exact preparations with equal nonzero wavevector, equal bias and opposite handedness. All site energies and all three centered momentum components agree. The signed area spanned by two electric readings a quarter cycle apart in the same oriented frame has opposite signs. This is an ambiguity in the energy and momentum data. The two initial states differ.

## What adding matter must change

[Medium](LeanMaxwellDerivation/Medium.lean) tests the full freely evolving pair against a radial chi variation. The resulting `radial_response` retains the direct spring, flat well, local Psi density and the signed area contribution from the directed bonds. If the complete chi field agrees everywhere with the vacuum carrier for three successive layers, the spring accounts for the whole centered difference and the well vanishes. At the middle layer the remaining balance is

```text
361 density(Psi_i) + (2/361) areaLoad_i = 0.
```

A single site's signed area load could be negative. For the whole infinite lattice let M be the finite supremum of Psi density. The complex area identity bounds each squared area by 361 M. The C19 weights sum to 24, so the load at every site is at least -24 times 361 M. The balance now bounds every density by 48 M / 361. Taking the supremum forces M = 0 even when no site attains it.

Thus `unchanged_carrier` rules out superposing bounded nonzero Psi on this exact three-layer chi history. The theorem permits another medium with changed chi and the same optical readout. It gives no general obstruction to light traveling through matter.
