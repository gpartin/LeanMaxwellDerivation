/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/

import Mathlib.Util.AssertNoSorry
import LeanMaxwellDerivation
import LeanMaxwellDerivation.ApprovedLight
import LeanMaxwellDerivation.Corkscrew
import LeanMaxwellDerivation.Maxwell
import LeanMaxwellDerivation.BalancePackage

open Lean Meta Elab Command

private meta def allowedFoundationAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

run_cmd do
  let expected : List String := ["LeanMaxwellDerivation",
    "LeanMaxwellDerivation.ApprovedLight",
    "LeanMaxwellDerivation.Corkscrew",
    "LeanMaxwellDerivation.Maxwell",
    "LeanMaxwellDerivation.PhyslibComparison",
    "LeanMaxwellDerivation.TauCetiComparison",
    "LeanMaxwellDerivation.Carrier",
    "LeanMaxwellDerivation.CenteredMomentum",
    "LeanMaxwellDerivation.Dispersion",
    "LeanMaxwellDerivation.Medium",
    "LeanMaxwellDerivation.Response",
    "LeanMaxwellDerivation.Selection",
    "LeanMaxwellDerivation.NativeEnergy",
    "LeanMaxwellDerivation.Polarization",
    "LeanMaxwellDerivation.Radiation",
    "LeanMaxwellDerivation.Sampling",
    "LeanMaxwellDerivation.Readout",
    "LeanMaxwellDerivation.Transport",
    "LeanMaxwellDerivation.BalancePackage",
    "LeanMaxwellDerivation.Vacuum"]
  let env ← getEnv
  for m in expected do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "missing module {m}"
  for h : moduleIdx in *...env.header.moduleNames.size do
    let moduleName := env.header.moduleNames[moduleIdx]
    if expected.contains moduleName.toString then
      logInfo m!"LeanMaxwellDerivation_AUDITED_MODULE {moduleName}"
      let moduleData := env.header.moduleData[moduleIdx]!
      for h : declarationIdx in *...moduleData.constNames.size do
        let name := moduleData.constNames[declarationIdx]
        let some _info := env.find? name |
          throwError "production declaration missing from environment: {name}"
        let axioms ← Lean.collectAxioms name
        if axioms.contains name then
          throwError "custom axiom declaration in production module: {name}"
        if axioms.contains ``sorryAx then
          throwError "production declaration contains sorry: {name}"
        for axiomName in axioms do
          unless allowedFoundationAxiom axiomName do
            throwError
              "production declaration {name} depends on nonstandard axiom: {axiomName}"
  logInfo "LeanMaxwellDerivation_ENVIRONMENT_AUDIT_PASS"

#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.measured_fields
#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.continuum_maxwell
#print axioms LeanEinstein.Wave.native_wave
#print axioms LeanEinstein.Wave.action_to_maxwell
#print axioms LeanEinstein.Wave.polarized_radiation
#print axioms LeanEinstein.Wave.handedness
#print axioms LeanEinstein.Wave.directed_transport
#print axioms LeanEinstein.Wave.poynting_law
#print axioms LeanEinstein.Wave.momentum_law
#print axioms LeanEinstein.Wave.energy_limit
#print axioms LeanEinstein.Wave.every_wavevector
#print axioms LeanEinstein.Wave.samples_exist
#print axioms LeanEinstein.Wave.sampled_electric
#print axioms LeanEinstein.Wave.sampled_magnetic

#print axioms LeanEinstein.Wave.centered_invariant
#print axioms LeanEinstein.Wave.joint_limit
#print axioms LeanEinstein.Wave.hands_unselected
#print axioms LeanEinstein.Wave.radial_response
#print axioms LeanEinstein.Wave.unchanged_carrier
#print axioms LeanEinstein.Wave.Live.response
#print axioms LeanEinstein.Wave.Live.transfer
#print axioms LeanEinstein.Wave.Live.unchanged
#print axioms LeanEinstein.Wave.Live.propagate
#print axioms LeanEinstein.Wave.Live.observe

#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.PhyslibComparison.native_vacuum_equations
#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.PhyslibComparison.potential_recovers_fields

#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.PhyslibComparison.external_vacuum_extremum
#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.PhyslibComparison.imported_maxwell_laws

#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.PhyslibComparison.nonzero_external_wave

#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.native_history_to_independent_symbol
#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.native_symbol_gauge_shift
#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.native_symbol_nonzero

#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.trial_symbol_iff_vacuum_laws
#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.trial_offshell_nonzero
#print axioms LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.native_symbol_implies_four_laws
