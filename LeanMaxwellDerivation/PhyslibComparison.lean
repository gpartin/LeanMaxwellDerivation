/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import LeanMaxwellDerivation.Maxwell
import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations

noncomputable section
namespace LeanEinstein.Stage2.CorkscrewMaxwell.PhyslibComparison
open Electromagnetism ElectromagneticPotential ContDiff

/-- The native electric and magnetic observations on Physlib's actual time and
space types: no Maxwell equation is taken as a hypothesis. -/
def electric (p : ApprovedLight.Probe) (k : ℝ) (t : Time) (x : Space) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (electricField p k t.val (x 2))
def magnetic (p : ApprovedLight.Probe) (k : ℝ) (t : Time) (x : Space) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (magneticField p k t.val (x 2))

private theorem nativeE_smooth (p : ApprovedLight.Probe) (k : ℝ) (j : Fin 3)
    (n : WithTop ℕ∞) : ContDiff ℝ n (fun q : ℝ × ℝ => electricField p k q.1 q.2 j) := by
  fin_cases j <;> simp [electricField, tangent] <;> fun_prop
private theorem nativeB_smooth (p : ApprovedLight.Probe) (k : ℝ) (j : Fin 3)
    (n : WithTop ℕ∞) : ContDiff ℝ n (fun q : ℝ × ℝ => magneticField p k q.1 q.2 j) := by
  fin_cases j <;> simp [magneticField, tangent] <;> fun_prop

private theorem lift_smooth {f : ℝ → ℝ → Fin 3 → ℝ} {n : WithTop ℕ∞}
    (hf : ∀ j, ContDiff ℝ n (fun q : ℝ × ℝ => f q.1 q.2 j)) :
    ContDiff ℝ n (fun q : Time × Space => WithLp.toLp 2 (f q.1.val (q.2 2))) := by
  apply contDiff_euclidean.mpr
  intro j
  change ContDiff ℝ n (fun q : Time × Space => f q.1.val (q.2 2) j)
  have ht : ContDiff ℝ n (fun q : Time × Space => q.1.val) :=
    Time.val_contDiff.comp contDiff_fst
  have hx : ContDiff ℝ n (fun q : Time × Space => q.2 2) := by
    simp only [← Space.coord_apply, ← Space.coordCLM_apply]
    fun_prop
  exact (hf j).comp (ht.prodMk hx)

theorem electric_smooth (p : ApprovedLight.Probe) (k : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (Function.uncurry (electric p k)) :=
  lift_smooth (nativeE_smooth p k · n)
theorem magnetic_smooth (p : ApprovedLight.Probe) (k : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (Function.uncurry (magnetic p k)) :=
  lift_smooth (nativeB_smooth p k · n)

/-- Pullback of the external spatial derivative along the actual third
coordinate. The transverse derivatives vanish because of the native axial
preparation, not as additional differential-equation assumptions. -/
private theorem axial_deriv (f : ℝ → ℝ) (hf : Differentiable ℝ f) (x : Space) (i : Fin 3) :
    Space.deriv i (fun y => f (y 2)) x = if i = 2 then deriv f (x 2) else 0 := by
  have hcoord : Differentiable ℝ (fun y : Space => y 2) := by
    simp only [← Space.coord_apply, ← Space.coordCLM_apply]
    fun_prop
  have hd := (hf (x 2)).hasDerivAt.comp_hasFDerivAt x (hcoord x).hasFDerivAt
  rw [Space.deriv_eq]
  change fderiv ℝ (f ∘ (fun y : Space => y 2)) x (Space.basis i) = _
  rw [hd.fderiv]
  change deriv f (x 2) * (fderiv ℝ (fun y : Space => y 2) x (Space.basis i)) = _
  rw [← Space.deriv_eq, Space.deriv_component]
  split <;> simp_all

private theorem axial_div (f : ℝ → Fin 3 → ℝ)
    (hf : ∀ j, Differentiable ℝ (fun z => f z j)) (x : Space) :
    Space.div (fun y => WithLp.toLp 2 (f (y 2))) x = deriv (fun z => f z 2) (x 2) := by
  have H (i j : Fin 3) := axial_deriv (fun z => f z j) (hf j) x i
  simp only [Space.div, Fin.sum_univ_three]
  change Space.deriv 0 (fun y => f (y 2) 0) x + Space.deriv 1 (fun y => f (y 2) 1) x +
    Space.deriv 2 (fun y => f (y 2) 2) x = _
  rw [H 0 0, H 1 1, H 2 2]
  norm_num

private theorem axial_curl (f : ℝ → Fin 3 → ℝ)
    (hf : ∀ j, Differentiable ℝ (fun z => f z j)) (x : Space) (j : Fin 3) :
    Space.curl (fun y => WithLp.toLp 2 (f (y 2))) x j = axialCurl f (x 2) j := by
  have H (i j : Fin 3) := axial_deriv (fun z => f z j) (hf j) x i
  fin_cases j
  · change Space.deriv 1 (fun y => f (y 2) 2) x - Space.deriv 2 (fun y => f (y 2) 1) x = -deriv (fun z => f z 1) (x 2)
    rw [H 1 2, H 2 1]
    norm_num
  · change Space.deriv 2 (fun y => f (y 2) 0) x - Space.deriv 0 (fun y => f (y 2) 2) x = deriv (fun z => f z 0) (x 2)
    rw [H 2 0, H 0 2]
    norm_num
  · change Space.deriv 0 (fun y => f (y 2) 1) x - Space.deriv 1 (fun y => f (y 2) 0) x = 0
    rw [H 0 1, H 1 0]
    norm_num

private theorem time_deriv (f : ℝ → Fin 3 → ℝ)
    (hf : ∀ j, Differentiable ℝ (fun z => f z j)) (t : Time) (j : Fin 3) :
    Time.deriv (fun s => WithLp.toLp 2 (f s.val)) t j = deriv (fun s => f s j) t.val := by
  have hd : Differentiable ℝ (fun s : Time => WithLp.toLp 2 (f s.val)) := by
    apply differentiable_euclidean.mpr
    intro a
    exact (hf a).comp ((Time.val_contDiff (n := 1)).differentiable (by norm_num))
  rw [← Time.deriv_euclid hd]
  apply Time.deriv_eq_of_hasDerivAt
  exact (hf j t.val).hasDerivAt

private theorem Espace (p : ApprovedLight.Probe) (k t : ℝ) (j : Fin 3) :
    Differentiable ℝ (fun z => electricField p k t z j) := by
  fin_cases j <;> simp [electricField, tangent] <;> fun_prop
private theorem Bspace (p : ApprovedLight.Probe) (k t : ℝ) (j : Fin 3) :
    Differentiable ℝ (fun z => magneticField p k t z j) := by
  fin_cases j <;> simp [magneticField, tangent] <;> fun_prop
private theorem Etime (p : ApprovedLight.Probe) (k z : ℝ) (j : Fin 3) :
    Differentiable ℝ (fun t => electricField p k t z j) := by
  fin_cases j <;> simp [electricField, tangent] <;> fun_prop
private theorem Btime (p : ApprovedLight.Probe) (k z : ℝ) (j : Fin 3) :
    Differentiable ℝ (fun t => magneticField p k t z j) := by
  fin_cases j <;> simp [magneticField, tangent] <;> fun_prop

/-- Actual imported three-dimensional vacuum differential operators, applied
to fields obtained by the native face limits. The speed squared is twelve. -/
theorem native_vacuum_equations (p : ApprovedLight.Probe) (k : ℝ) (t : Time) (x : Space) :
    Space.div (electric p k t) x = 0 ∧
    Space.div (magnetic p k t) x = 0 ∧
    Space.curl (electric p k t) x = -Time.deriv (fun s => magnetic p k s x) t ∧
    Time.deriv (fun s => electric p k s x) t = (12 : ℝ) • Space.curl (magnetic p k t) x := by
  obtain ⟨hE, hB, hF, hA⟩ := continuum_maxwell p k t.val (x 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (axial_div _ (Espace p k t.val) x).trans hE
  · exact (axial_div _ (Bspace p k t.val) x).trans hB
  · ext j
    change Space.curl (electric p k t) x j = -Time.deriv (fun s => magnetic p k s x) t j
    change Space.curl (fun y => WithLp.toLp 2 (electricField p k t.val (y 2))) x j =
      -Time.deriv (fun s => WithLp.toLp 2 (magneticField p k s.val (x 2))) t j
    rw [axial_curl _ (Espace p k t.val), time_deriv _ (Btime p k (x 2))]
    linarith [hF j]
  · ext j
    change Time.deriv (fun s => electric p k s x) t j = 12 * Space.curl (magnetic p k t) x j
    change Time.deriv (fun s => WithLp.toLp 2 (electricField p k s.val (x 2))) t j =
      12 * Space.curl (fun y => WithLp.toLp 2 (magneticField p k t.val (y 2))) x j
    rw [time_deriv _ (Etime p k (x 2)), axial_curl _ (Bspace p k t.val)]
    exact hA j

/-- Physlib's independently implemented electromagnetic potential from field
observations recovers both native readings, using its own integrability results. -/
def externalPotential (c : SpeedOfLight) (p : ApprovedLight.Probe) (k : ℝ) :
    ElectromagneticPotential 3 := ofElectromagneticField c (electric p k) (magnetic p k)

/-- The spatial slice is smooth directly by the component formula, avoiding
unfolding the full uncurried potential during elaboration. -/
theorem magnetic_slice_smooth (p : ApprovedLight.Probe) (k : ℝ) (t : Time) :
    ContDiff ℝ 1 (magnetic p k t) := by
  apply contDiff_euclidean.mpr
  intro j
  change ContDiff ℝ 1 (fun x : Space => magneticField p k t.val (x 2) j)
  have hx : ContDiff ℝ 1 (fun x : Space => x 2) := by
    simp only [← Space.coord_apply, ← Space.coordCLM_apply]
    fun_prop
  have hf : ContDiff ℝ 1 (fun z => magneticField p k t.val z j) := by
    fin_cases j <;> simp [magneticField, tangent] <;> fun_prop
  exact hf.comp hx

set_option maxHeartbeats 1200000 in
theorem potential_recovers_fields (c : SpeedOfLight) (p : ApprovedLight.Probe) (k : ℝ) :
    (externalPotential c p k).electricField c = electric p k ∧
    (externalPotential c p k).magneticField c = magnetic p k := by
  have hd : ∀ t, Space.div (magnetic p k t) = 0 := fun t => funext fun x =>
    (native_vacuum_equations p k t x).2.1
  have hf : ∀ t x, Space.curl (electric p k t) x = -Time.deriv (fun s => magnetic p k s x) t :=
    fun t x => (native_vacuum_equations p k t x).2.2.1
  constructor
  · exact ofElectromagneticField_electricField _ _ (electric_smooth p k 1)
      (magnetic_smooth p k 2) hd hf
  · exact ofElectromagneticField_magneticField (c := c) (electric p k) (magnetic p k)
      (magnetic_slice_smooth p k) hd

/-- In native continuum units the speed squared is twelve. Setting permeability
one fixes the unit convention; the permittivity then follows from that speed.
No electromagnetic field equation is imposed by this choice. -/
def vacuum : FreeSpace := ⟨1/12, 1, by norm_num, by norm_num⟩

theorem vacuum_speed_sq : (vacuum.c : ℝ) ^ 2 = 12 := by
  rw [FreeSpace.c_sq]
  norm_num [vacuum]

theorem potential_smooth (c : SpeedOfLight) (p : ApprovedLight.Probe) (k : ℝ) :
    ContDiff ℝ ∞ (externalPotential c p k) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_ofElectromagneticField c _ _ (electric_smooth p k n) (magnetic_smooth p k n)

/-- The reconstructed native pair is an extremum of Physlib's independent
Maxwell Lagrangian with zero current. This is its actual covariant target,
not merely the native transcription of four equations. -/
theorem external_vacuum_extremum (p : ApprovedLight.Probe) (k : ℝ) :
    IsExtrema vacuum (externalPotential vacuum.c p k) (0 : LorentzCurrentDensity 3) := by
  have hs := potential_smooth vacuum.c p k
  rw [isExtrema_iff_gauss_ampere_magneticFieldMatrix hs 0 contDiff_const]
  intro t x
  obtain ⟨he, hb⟩ := potential_recovers_fields vacuum.c p k
  obtain ⟨hd, _, _, ha⟩ := native_vacuum_equations p k t x
  refine ⟨?_, ?_⟩
  · rw [he, LorentzCurrentDensity.chargeDensity_zero]
    simpa using hd
  · intro j
    rw [← magneticField_curl_eq_magneticFieldMatrix _ (hs.of_le ENat.LEInfty.out),
      he, hb, LorentzCurrentDensity.currentDensity_zero]
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) ha
    change Time.deriv (fun s => electric p k s x) t j =
      12 * Space.curl (magnetic p k t) x j at hj
    simp [vacuum, hj]

/-- The recovered independent Lagrangian extremum produces the four Physlib
Maxwell theorems through their proven implication, with the original field
readout recovered exactly. -/
theorem imported_maxwell_laws (p : ApprovedLight.Probe) (k : ℝ) (t : Time) (x : Space) :
    let A := externalPotential vacuum.c p k
    Space.div (A.electricField vacuum.c t) x = 0 ∧
    Space.div (A.magneticField vacuum.c t) x = 0 ∧
    Space.curl (A.electricField vacuum.c t) x = -Time.deriv (fun s => A.magneticField vacuum.c s x) t ∧
    Space.curl (A.magneticField vacuum.c t) x =
      ((1/12 : ℝ)) • Time.deriv (fun s => A.electricField vacuum.c s x) t := by
  dsimp only
  have hs := potential_smooth vacuum.c p k
  have hJ : ContDiff ℝ ∞ (0 : LorentzCurrentDensity 3) := contDiff_const
  have h := external_vacuum_extremum p k
  have hE := ThreeDimension.gaussLawElectric _ 0 t x h hs hJ
  have hB := ThreeDimension.gaussLawMagnetic (𝓕 := vacuum) _ t x hs
  have hF := ThreeDimension.faradayLaw (𝓕 := vacuum) _ t x hs
  have hA := ThreeDimension.ampereLaw _ 0 t x h hs hJ
  refine ⟨?_, hB, hF, ?_⟩
  · simpa using hE
  · simpa [vacuum] using hA

/-- A prepared right-handed native wave gives a strictly nonzero field in the
actual imported potential: this rules out a zero-solution-only comparison. -/
theorem nonzero_external_wave :
    0 < (externalPotential vacuum.c ApprovedLight.Probe.right 1).electricField vacuum.c
      (⟨0⟩ : Time) (⟨fun _ => 0⟩ : Space) 1 := by
  rw [(potential_recovers_fields vacuum.c ApprovedLight.Probe.right 1).1]
  change 0 < electricField ApprovedLight.Probe.right 1 0 0 1
  simp [electricField, tangent, ApprovedLight.Probe.hand, ApprovedLight.Probe.rightHand]
  positivity

end LeanEinstein.Stage2.CorkscrewMaxwell.PhyslibComparison
