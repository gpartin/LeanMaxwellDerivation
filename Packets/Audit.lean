import MaxwellPackets

#check MaxwellPackets.lightBand
#print axioms MaxwellPackets.lightBand

#check MaxwellPackets.packetStep
#print axioms MaxwellPackets.packetStep
#check MaxwellPackets.native
#print axioms MaxwellPackets.native
#check MaxwellPackets.readout
#print axioms MaxwellPackets.readout
#check MaxwellPackets.four
#print axioms MaxwellPackets.four
#check MaxwellPackets.densityTest
#print axioms MaxwellPackets.densityTest
#check MaxwellPackets.compatible
#print axioms MaxwellPackets.compatible
#check MaxwellPackets.pairDensity
#print axioms MaxwellPackets.pairDensity
#check MaxwellPackets.crossing
#print axioms MaxwellPackets.crossing
#check MaxwellPackets.doubleRejected
#print axioms MaxwellPackets.doubleRejected

#check MaxwellPackets.densityOfStep
#print axioms MaxwellPackets.densityOfStep
#check MaxwellPackets.Series.samples
#print axioms MaxwellPackets.Series.samples
#check MaxwellPackets.Series.step
#print axioms MaxwellPackets.Series.step
#check MaxwellPackets.Series.compatible
#print axioms MaxwellPackets.Series.compatible
#check MaxwellPackets.Series.signals
#print axioms MaxwellPackets.Series.signals
#check MaxwellPackets.Series.readout
#print axioms MaxwellPackets.Series.readout
#check MaxwellPackets.Series.derivatives
#print axioms MaxwellPackets.Series.derivatives
#check MaxwellPackets.Series.four
#print axioms MaxwellPackets.Series.four

#check MaxwellPackets.Series.inMedium
#print axioms MaxwellPackets.Series.inMedium

-- Audit every declaration in the downstream module, including unused helpers.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let idx := env.header.moduleNames.idxOf `MaxwellPackets
  if idx >= env.header.moduleNames.size then throwError "Missing packet module"
  let names := env.header.moduleData[idx]!.constNames
  if names.isEmpty then throwError "Empty packet module"
  for name in names do
    let some info := env.find? name | throwError "Missing declaration {name}"
    if let .axiomInfo _ := info then throwError "Declared axiom {name}"
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Forbidden dependency {ax} in {name}"
  logInfo m!"MaxwellPackets audited {names.size} declarations"
