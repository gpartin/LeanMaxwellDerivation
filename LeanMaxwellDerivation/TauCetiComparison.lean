/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import LeanMaxwellDerivation.Maxwell
import TauCeti.Geometry.Variational.MaxwellSymbol

/-! The independently defined Maxwell polynomial symbol is evaluated on the
actual native axial wave profile. The spatially uniform longitudinal bias is
removed by subtraction; neither a transverse projection of arbitrary data nor
a new gauge degree of freedom in the nonlinear action is asserted. -/

namespace LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison
noncomputable section
open Stage1Native Stage1Native.SharedAction Corkscrew
open Matrix MvPolynomial

/-- The spatial potential is the varying part of the exact native face profile;
the constant longitudinal component is a background, not a wave amplitude. -/
def potentialProfile (p : ApprovedLight.Probe) (θ : ℝ) : Fin 3 → ℝ :=
  ![profile p 0 θ, profile p 1 θ, profile p 2 θ - profile p 2 0]

theorem potentialProfile_longitudinal (p : ApprovedLight.Probe) (θ : ℝ) :
    potentialProfile p θ 2 = 0 := by
  simp [potentialProfile, profile, Corkscrew.field]

theorem potentialProfile_deriv (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) :
    HasDerivAt (fun x => potentialProfile p x j) (tangent p j θ) θ := by
  fin_cases j
  · simpa [potentialProfile, profile, tangent, Corkscrew.field,
      -Complex.ofReal_cos] using Real.hasDerivAt_cos θ
  · simpa [potentialProfile, profile, tangent, Corkscrew.field,
      -Complex.ofReal_sin] using (Real.hasDerivAt_sin θ).const_mul p.hand
  · simpa [potentialProfile, profile, tangent, Corkscrew.field] using
      hasDerivAt_const θ (0 : ℝ)

/-- The macroscopic phase is obtained from the native centered dispersion slope. -/
def phase (k t z : ℝ) : ℝ := k * z - Real.sqrt 12 * k * t

def potential (p : ApprovedLight.Probe) (k t z : ℝ) : Fin 3 → ℝ :=
  potentialProfile p (phase k t z)

theorem potential_time_deriv (p : ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3) :
    HasDerivAt (fun s => potential p k s z j) (-electricField p k t z j) t := by
  have hl := ((hasDerivAt_id' t).const_mul (Real.sqrt 12 * k)).const_sub (k * z)
  have hp := (potentialProfile_deriv p j (phase k t z)).comp t hl
  convert hp using 1 <;> simp [potential, phase, electricField, Function.comp_def] <;> ring

theorem potential_axial_deriv (p : ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3) :
    HasDerivAt (fun s => potential p k t s j) (k * tangent p j (phase k t z)) z := by
  have hl := ((hasDerivAt_id' z).const_mul k).sub_const (Real.sqrt 12 * k * t)
  have hp := (potentialProfile_deriv p j (phase k t z)).comp z hl
  convert hp using 1 <;> simp [potential, phase, Function.comp_def] <;> ring

theorem potential_observations (p : ApprovedLight.Probe) (k t z : ℝ) :
    (∀ j, -deriv (fun s => potential p k s z j) t = electricField p k t z j) ∧
      axialCurl (potential p k t) z = magneticField p k t z := by
  constructor
  · intro j
    rw [(potential_time_deriv p k t z j).deriv, neg_neg]
  · have hd (j : Fin 3) : deriv (fun s => potential p k t s j) z =
        k * tangent p j (phase k t z) := (potential_axial_deriv p k t z j).deriv
    funext j
    fin_cases j <;> simp [axialCurl, magneticField, hd, phase]

/-- Metric diagonal in the native spatial and temporal units. -/
def inverseMetric : Fin 4 → ℝ := ![1, -12, -12, -12]

/-- These coefficients are the derivatives of the actual phase. -/
def covector (k : ℝ) : Fin 4 → ℝ := ![-Real.sqrt 12 * k, 0, 0, k]

theorem phase_covector_time (k t z : ℝ) :
    HasDerivAt (fun s => phase k s z) (covector k 0) t := by
  simpa [phase, covector, neg_mul] using
    ((hasDerivAt_id' t).const_mul (Real.sqrt 12 * k)).const_sub (k * z)

theorem phase_covector_axial (k t z : ℝ) :
    HasDerivAt (fun s => phase k t s) (covector k 3) z := by
  simpa [phase, covector] using
    ((hasDerivAt_id' z).const_mul k).sub_const (Real.sqrt 12 * k * t)

/-- Temporal gauge for the prepared profile; the spatial slots are the actual
native potential, not independent fitted polarization parameters. -/
def nativeAmplitude (p : ApprovedLight.Probe) (k t z : ℝ) : Fin 4 → ℝ :=
  ![0, potential p k t z 0, potential p k t z 1, potential p k t z 2]

theorem nativeAmplitude_longitudinal (p : ApprovedLight.Probe) (k t z : ℝ) :
    nativeAmplitude p k t z 3 = 0 := by
  simp [nativeAmplitude, potential, potentialProfile_longitudinal]

theorem symbol_null (k : ℝ) :
    MvPolynomial.eval (covector k) (TauCeti.waveSymbol inverseMetric) = 0 := by
  simp [TauCeti.waveSymbol, inverseMetric, covector, Fin.sum_univ_four]
  have hs : (Real.sqrt 12) ^ 2 = (12 : ℝ) := Real.sq_sqrt (by norm_num)
  have h := congrArg (fun r : ℝ => r * k ^ 2) hs
  nlinarith [h]

theorem symbol_transverse (p : ApprovedLight.Probe) (k t z : ℝ) :
    MvPolynomial.eval (covector k)
      ((X : Fin 4 → MvPolynomial (Fin 4) ℝ) ⬝ᵥ
        (fun i => C (nativeAmplitude p k t z i))) = 0 := by
  simp [dotProduct, Fin.sum_univ_four, covector, nativeAmplitude,
    potential, potentialProfile_longitudinal]

/-- Actual imported polynomial matrix, evaluated at the native mode covector. -/
def residual (k : ℝ) (a : Fin 4 → MvPolynomial (Fin 4) ℝ) : Fin 4 → ℝ :=
  fun i => MvPolynomial.eval (covector k) ((TauCeti.maxwellSymbol inverseMetric *ᵥ a) i)

theorem native_symbol_kernel (p : ApprovedLight.Probe) (k t z : ℝ) :
    residual k (fun i => C (nativeAmplitude p k t z i)) = 0 := by
  funext i
  unfold residual
  rw [TauCeti.maxwellSymbol_mulVec]
  change MvPolynomial.eval (covector k)
    (TauCeti.waveSymbol inverseMetric * C (nativeAmplitude p k t z i) -
      ((X : Fin 4 → MvPolynomial (Fin 4) ℝ) ⬝ᵥ
        (fun j => C (nativeAmplitude p k t z j))) * TauCeti.raisedCovector inverseMetric i) = 0
  rw [map_sub, map_mul, map_mul, symbol_null, symbol_transverse]
  simp

/-- The imported symbol's gauge kernel acts on this particular evaluated
native representative. This does not introduce an off-shell gauge symmetry
of the underlying nonlinear lattice. -/
theorem native_symbol_gauge_shift (p : ApprovedLight.Probe) (k t z r : ℝ) :
    residual k ((fun i => C (nativeAmplitude p k t z i)) +
      (C r : MvPolynomial (Fin 4) ℝ) • TauCeti.raisedCovector inverseMetric) = 0 := by
  unfold residual
  rw [Matrix.mulVec_add, Matrix.mulVec_smul,
    TauCeti.maxwellSymbol_mulVec_raisedCovector, smul_zero, add_zero]
  exact native_symbol_kernel p k t z

/-- The independent left-symbol identity also annihilates the imported
operator for all polynomial amplitudes, at these native metric coefficients.
It is the comparison operator's identity, not a native local gauge law. -/
theorem comparison_noether_identity :
    (X : Fin 4 → MvPolynomial (Fin 4) ℝ) ᵥ* TauCeti.maxwellSymbol inverseMetric = 0 :=
  TauCeti.X_vecMul_maxwellSymbol inverseMetric

/-- Nonzero potential and independently observed electric field on the same
prepared right-handed mode (unit axial wave number at phase zero). -/
theorem native_symbol_nonzero :
    nativeAmplitude ApprovedLight.Probe.right 1 0 0 1 = 1 ∧
      0 < electricField ApprovedLight.Probe.right 1 0 0 1 := by
  constructor
  · simp [nativeAmplitude, potential, potentialProfile, phase, profile, Corkscrew.field]
  · simp [electricField, tangent, ApprovedLight.Probe.hand, ApprovedLight.Probe.rightHand]

/-- The native history, its face-difference limits, its potential derivatives,
and the independently evaluated symbol refer to one and the same prepared
axial family. There is no assertion of arbitrary interacting covariance. -/
theorem native_history_to_independent_symbol (p : ApprovedLight.Probe) (k t z : ℝ) :
    Stage1.FreelyEvolves h (Corkscrew.history 1 p.hand (Real.sqrt 360) k (phaseAdvance k)) ∧
      (∀ j, MeasuredFields p k t z j) ∧
      (∀ j, -deriv (fun s => potential p k s z j) t = electricField p k t z j) ∧
      axialCurl (potential p k t) z = magneticField p k t z ∧
      residual k (fun i => C (nativeAmplitude p k t z i)) = 0 := by
  exact ⟨propagating_family k p, measured_fields p k t z,
    (potential_observations p k t z).1, (potential_observations p k t z).2,
    native_symbol_kernel p k t z⟩

end
end LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison
