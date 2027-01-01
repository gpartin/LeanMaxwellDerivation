/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LeanMaxwellDerivation.Maxwell
public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations

@[expose] public section
noncomputable section
namespace LeanEinstein.Stage2.CorkscrewMaxwell.PhyslibComparison
open Electromagnetism ElectromagneticPotential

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
  rw [Space.deriv_eq, hd.fderiv]
  change deriv f (x 2) * (fderiv ℝ (fun y : Space => y 2) x (Space.basis i)) = _
  rw [← Space.deriv_eq, Space.deriv_component]
  split <;> simp_all

private theorem axial_div (f : ℝ → Fin 3 → ℝ)
    (hf : ∀ j, Differentiable ℝ (fun z => f z j)) (x : Space) :
    Space.div (fun y => WithLp.toLp 2 (f (y 2))) x = deriv (fun z => f z 2) (x 2) := by
  simp [Space.div, Fin.sum_univ_three, axial_deriv, hf]

private theorem axial_curl (f : ℝ → Fin 3 → ℝ)
    (hf : ∀ j, Differentiable ℝ (fun z => f z j)) (x : Space) (j : Fin 3) :
    Space.curl (fun y => WithLp.toLp 2 (f (y 2))) x j = axialCurl f (x 2) j := by
  fin_cases j <;> simp [Space.curl, axialCurl, axial_deriv, hf]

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
    rw [electric, axial_curl _ (Espace p k t.val), magnetic, time_deriv _ (Btime p k (x 2))]
    linarith [hF j]
  · ext j
    change Time.deriv (fun s => electric p k s x) t j = 12 * Space.curl (magnetic p k t) x j
    rw [electric, time_deriv _ (Etime p k (x 2)), magnetic, axial_curl _ (Bspace p k t.val)]
    exact hA j

/-- Physlib's independently implemented electromagnetic potential from field
observations recovers both native readings, using its own integrability results. -/
def externalPotential (c : SpeedOfLight) (p : ApprovedLight.Probe) (k : ℝ) :
    ElectromagneticPotential 3 := ofElectromagneticField c (electric p k) (magnetic p k)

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
  · apply ofElectromagneticField_magneticField _ _ _ hd
    intro t
    exact (magnetic_smooth p k 1).comp (contDiff_const.prodMk contDiff_id)

end LeanEinstein.Stage2.CorkscrewMaxwell.PhyslibComparison
