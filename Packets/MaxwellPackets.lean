import LeanMaxwellDerivation.Vacuum
import LeanMaxwellDerivation.Sampling
import LeanLorentz.NativePacketEvolution

open LeanLorentz

namespace MaxwellPackets
/-- The scalar light branch obeys the centered packet recurrence. For the
same list of frequencies the phase sum has a small-band error estimate.
This does not assert nonlinear superposition of the vector readouts. -/
theorem lightBand {I : Type*} [Fintype I] (k : I → LeanDirac.LatticeMomentum)
    (phase theta : I → ℝ) (a : I → ℂ) (n : ℤ) (x : LeanDirac.InfiniteCubicSite)
    (dt radius t : ℝ) (hdt : 0 < dt) (hr : 0 ≤ radius) (hsmall : 2*radius ≤ 1)
    (hband : ∀ i j, |k i j| ≤ radius) (htheta : ∀ i, 0 ≤ theta i ∧ theta i ≤ 1)
    (hphase : ∀ i, 2*(1-Real.cos (theta i)) = dt^2 * branchNativeSq .light (k i)) :
    ((∑ j, nativeModeHistory (k j) (theta j) (a j) (n+1) x) =
        2*(∑ j, nativeModeHistory (k j) (theta j) (a j) n x) -
        (∑ j, nativeModeHistory (k j) (theta j) (a j) (n-1) x) -
        (dt^2 : ℝ)*nativeBranchOperator .light
          (fun y => ∑ j, nativeModeHistory (k j) (theta j) (a j) n y) x) ∧
    ‖phasePacket a phase (fun i => theta i/dt) t -
      phasePacket a phase (fun i => Real.sqrt (branchContinuumSq .light (k i))) t‖ ≤
        |t| * ∑ i, ‖a i‖ * branchFreqBound dt (theta i) radius :=
  ⟨native_packet_history_step .light k dt theta a n x hphase,
    propagating_packet_bound .light k phase theta a dt radius t hdt hr hsmall hband htheta hphase⟩
end MaxwellPackets

namespace MaxwellPackets
noncomputable section
open LeanEinstein LeanEinstein.Wave Filter Topology
open Stage1Native Stage1Native.SharedAction

variable {I : Type} [Fintype I] {k : I → V} (m : (r : I) → Mode (k r)) (a : I → ℝ)

/-- Add amplitudes in the original state before measuring either field. -/
def total (e : ℝ) (n : ℕ) : State CubicSite :=
  ⟨fun _ => c3Zero, fun i j => ∑ r, (a r : ℂ) * (history (m r) e n).chi i j⟩

theorem packetStep (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :
    (total m a e (n+2)).chi i j - 2*(total m a e (n+1)).chi i j + (total m a e n).chi i j =
    ((-(2*tick^2):ℝ):ℂ) * scalarC19Laplacian infiniteGeometry
      (fun l => (total m a e (n+1)).chi l j) i := by
  simp only [total, scalarC19Laplacian, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := congrArg (fun z : ℂ => (a r : ℂ) * z) (recurrence (m r) e n i j)
  dsimp only [scalarC19Laplacian] at h
  simp only [Finset.mul_sum] at h
  refine Eq.trans ?_ (h.trans ?_)
  · ring
  exact Finset.sum_congr rfl fun d _ => by ring

theorem native (e : ℝ) (hd : ∀ n i, density ((total m a e n).chi i) = 361) :
    Stage1.FreelyEvolves tick (total m a e) := by
  exact vacuum_euler _ _ (fun _ _ => rfl) hd (packetStep m a e)

def field (f : I → ℝ → V) (x : V) (t : ℝ) : V :=
  fun j => ∑ r, a r * f r (phase (k r) x t) j

def electricAt := field (k := k) a (fun r => electric (m r))
def magneticAt := field (k := k) a (fun r => magnetic (m r))

def measuredE (e : ℝ) (n : ℕ) (i : CubicSite) (j : Fin 3) :=
  -(((total m a e (n+1)).chi i j).re - ((total m a e n).chi i j).re) / (e*tick)

def measuredFace (e : ℝ) (n : ℕ) (i : CubicSite) (b j : Fin 3) :=
  (((total m a e n).chi (Stage2.CorkscrewMaxwell.shift i b 1) j).re -
    ((total m a e n).chi i j).re) / e

theorem readout {x : V} {t : ℝ} (s : Samples x t) (j : Fin 3) :
    Tendsto (fun l => measuredE m a (s.e l) (s.layer l) (s.site l) j)
      atTop (𝓝 (electricAt m a x t j)) ∧
    Tendsto (fun l => spin (measuredFace m a (s.e l) (s.layer l) (s.site l)) j)
      atTop (𝓝 (magneticAt m a x t j)) := by
  constructor
  · apply (tendsto_finsetSum Finset.univ (fun r _ =>
      (sampled_electric s (m r) j).const_mul (a r))).congr'
    refine Eventually.of_forall fun l => ?_
    simp only [measuredE, total, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by unfold timeSignal; ring
  · apply (tendsto_finsetSum Finset.univ (fun r _ =>
      (sampled_magnetic s (m r) j).const_mul (a r))).congr'
    refine Eventually.of_forall fun l => ?_
    fin_cases j <;>
      simp [spin, measuredFace, total, Complex.re_sum, ← Finset.sum_sub_distrib,
        Finset.sum_div] <;>
      exact Finset.sum_congr rfl fun r _ => by unfold spatialSignal; ring

/-- Derivatives on physical coordinate lines, taken after summing the modes. -/
def grad (F : V → ℝ → V) (x : V) (t : ℝ) (b j : Fin 3) :=
  deriv (fun h => F (fun l => x l + if l = b then h else 0) t j) 0

def rate (F : V → ℝ → V) (x : V) (t : ℝ) (j : Fin 3) :=
  deriv (fun h => F x (t+h) j) 0

def trace3 (g : Fin 3 → V) := g 0 0 + g 1 1 + g 2 2

private theorem lines (f : I → ℝ → V) (x : V) (t : ℝ)
    (hf : ∀ r θ j, DifferentiableAt ℝ (fun y => f r y j) θ) :
    (∀ b j, grad (field (k := k) a f) x t b j =
      ∑ r, a r * gradient (k r) (f r) (phase (k r) x t) b j) ∧
    (∀ j, rate (field (k := k) a f) x t j =
      ∑ r, a r * dt (k r) (f r) (phase (k r) x t) j) := by
  have go (d : I → ℝ) (j : Fin 3) : deriv (fun h : ℝ =>
      ∑ r, a r * f r (phase (k r) x t + h * d r) j) 0 =
      ∑ r, a r * partialAt (fun y => f r y j) (phase (k r) x t) (d r) := by
    have hh (r : I) : DifferentiableAt ℝ
        (fun h => f r (phase (k r) x t + h * d r) j) 0 :=
      (hf r _ j).comp 0 (by fun_prop : DifferentiableAt ℝ
        (fun h : ℝ => phase (k r) x t + h * d r) 0)
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (fun r _ => (hh r).hasDerivAt.const_mul (a r))).deriv
  constructor
  · intro b j
    simp only [grad, field, fun r h => (phase_lines (k r) x t h b).1]
    exact go (fun r => k r b) j
  · intro j
    simp only [rate, field, fun r h => (phase_lines (k r) x t h 0).2]
    exact go (fun r => -freq (k r)) j

/-- Four continuum vacuum equations for arbitrary finite real linear combinations.
No common propagation axis or common frequency is assumed. -/
theorem four (x : V) (t : ℝ) :
    trace3 (grad (electricAt m a) x t) = 0 ∧
    trace3 (grad (magneticAt m a) x t) = 0 ∧
    (∀ j, rate (magneticAt m a) x t j = -spin (grad (electricAt m a) x t) j) ∧
    (∀ j, rate (electricAt m a) x t j = 12 * spin (grad (magneticAt m a) x t) j) := by
  obtain ⟨ge,te⟩ := lines (k := k) a (fun r => electric (m r)) x t
    (fun r θ j => (electric_deriv (m r) θ j).differentiableAt)
  obtain ⟨gb,tb⟩ := lines (k := k) a (fun r => magnetic (m r)) x t
    (fun r θ j => (magnetic_deriv (m r) θ j).differentiableAt)
  have hv (r : I) := vacuum (m r) (phase (k r) x t)
  unfold electricAt magneticAt
  refine ⟨?_,?_,?_,?_⟩
  · simp only [trace3, ge, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (hv r).1
  · simp only [trace3, gb, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (hv r).2.1
  · intro j
    rw [tb]
    simp only [fun r => (hv r).2.2.1 j]
    fin_cases j <;> simp [curl, spin, ge, mul_sub, Finset.sum_sub_distrib]
  · intro j
    rw [te]
    simp only [fun r => (hv r).2.2.2 j]
    fin_cases j <;> simp [curl, spin, gb, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_left_comm]

open LeanEinstein.FlatClock (incident)

/-- A necessary radial test at every force-evaluation layer. -/
theorem densityTest (e : ℝ) (free : Stage1.FreelyEvolves tick (total m a e))
    (n : ℕ) (i : CubicSite) :
    density ((total m a e (n+1)).chi i) = 0 ∨ density ((total m a e (n+1)).chi i) = 361 := by
  let q := total m a e
  let u := c3Zero
  let v := (q (n+1)).chi i
  have he := free n
  rw [← show incident 19 = Stage1.incidentPotential infiniteGeometry from funext fun s => funext fun i => funext fun p => funext fun c => Stage1.incident_is_native s i p c] at he
  obtain ⟨g,hg,hbal⟩ := he i u v
  let mid := q (n+1)
  have empty (l) : mid.psi l=c3Zero := rfl
  have wedge0 (l) : wedge (mid.chi l) (mid.psi l)=c3Zero := by
    rw [empty]; funext j; fin_cases j <;> simp [wedge,c3Zero]
  have hd := v37_site_slope 19 mid i u v
  dsimp only at hd
  simp only [wedge0,scalarC19Laplacian,sub_self,mul_zero,Finset.sum_const_zero] at hd
  have wz (x : C3) : c3RealPair (fun _ => 0) x = 0 := by simp [c3RealPair]
  have zz : density c3Zero=0 := by simp [density,c3Zero]
  simp only [wz,empty,zz,c3_real_pair_zero_left,mul_zero,zero_mul,add_zero,zero_add] at hd
  have well := (((density_line_hasDerivAt (mid.chi i) v).sub_const (19^2)).pow 6).div_const (4*19^8)
  have line : c3Line (mid.chi i) v 0=mid.chi i := by funext j; simp [c3Line,c3Add,c3ScaleReal]
  rw [line] at well
  have grad : HasDerivAt (fun t => incident 19 mid i (c3Line (mid.psi i) u t)
      (c3Line (mid.chi i) v t))
      (chiSpatialIncidentVariation infiniteGeometry mid.chi i v +
       6 * (density v - 361)^5 * (2 * density v) / (4*19^8)) 0 := by
    rw [empty]
    convert hd.fun_add well using 1 <;> norm_num [incident,FlatClock.well,v,mid,c3_real_pair_self]
  have gg := grad.unique hg
  have sec : (fun j => (q (n+2)).chi i j-2*(q (n+1)).chi i j+(q n).chi i j) =
      c3ScaleReal (-(2*tick^2)) (fun j => scalarC19Laplacian infiniteGeometry (fun l => mid.chi l j) i) :=
    funext (packetStep m a e n i)
  have zp : (fun j => (q (n+2)).psi i j-2*(q (n+1)).psi i j+(q n).psi i j)=c3Zero := by
    funext j; simp [q,total,c3Zero]
  change c3RealPair (fun j => (q (n+2)).psi i j - 2*(q (n+1)).psi i j + (q n).psi i j) u +
    1*c3RealPair (fun j => (q (n+2)).chi i j - 2*(q (n+1)).chi i j + (q n).chi i j) v + tick^2*g = 0 at hbal
  rw [zp,c3_real_pair_zero_left,sec,c3_real_pair_scale_left,← gg,spring_empty_force_pair] at hbal
  have z : density v * (density v - 361)^5 = 0 := by
    rw [show tick = (1 / 19 : ℝ) from rfl] at hbal
    linear_combination (19^10 / 3) * hbal
  exact (mul_eq_zero.mp z).imp_right fun h => sub_eq_zero.mp (by simpa using h)

-- Adapt the original vacuum_euler argument to permit zero-density nodes.
private theorem radial_euler (q : ℕ → State CubicSite) (h : ℝ)
    (emptyAt : ∀ n i, (q n).psi i = c3Zero)
    (denAt : ∀ n i, density ((q (n+1)).chi i) = 0 ∨ density ((q (n+1)).chi i) = 361)
    (bal : ∀ n i j, (q (n+2)).chi i j - 2*(q (n+1)).chi i j + (q n).chi i j =
      ((-(2*h^2):ℝ):ℂ) * scalarC19Laplacian infiniteGeometry (fun l => (q (n+1)).chi l j) i) :
    Stage1.FreelyEvolves h q := by
  intro n
  rw [← show incident 19 = Stage1.incidentPotential infiniteGeometry from funext fun s => funext fun i => funext fun p => funext fun c => Stage1.incident_is_native s i p c]
  intro i u v
  let mid := q (n+1)
  have den : density (mid.chi i) = 0 ∨ density (mid.chi i) = 361 := denAt n i
  have empty (l) : mid.psi l=c3Zero := emptyAt _ _
  have wedge0 (l) : wedge (mid.chi l) (mid.psi l)=c3Zero := by
    rw [empty]; funext j; fin_cases j <;> simp [wedge,c3Zero]
  have hd := v37_site_slope 19 mid i u v
  dsimp only at hd
  simp only [wedge0,scalarC19Laplacian,sub_self,mul_zero,Finset.sum_const_zero] at hd
  have wz (x : C3) : c3RealPair (fun _ => 0) x = 0 := by simp [c3RealPair]
  have zz : density c3Zero=0 := by simp [density,c3Zero]
  simp only [wz,empty,zz,c3_real_pair_zero_left,mul_zero,zero_mul,add_zero,zero_add] at hd
  have well := (((density_line_hasDerivAt (mid.chi i) v).sub_const (19^2)).pow 6).div_const (4*19^8)
  have line : c3Line (mid.chi i) v 0=mid.chi i := by funext j; simp [c3Line,c3Add,c3ScaleReal]
  rw [line] at well
  refine ⟨chiSpatialIncidentVariation infiniteGeometry mid.chi i v,?_,?_⟩
  · change HasDerivAt (fun t => incident 19 mid i (c3Line (mid.psi i) u t) (c3Line (mid.chi i) v t)) _ 0
    rw [empty]
    rcases den with zero | full
    · have vanish : mid.chi i = c3Zero := by
        funext j
        have sz := (Finset.sum_eq_zero_iff_of_nonneg
          (fun b (_ : b ∈ Finset.univ) => Complex.normSq_nonneg (mid.chi i b))).mp zero j
            (Finset.mem_univ j)
        exact Complex.normSq_eq_zero.mp sz
      rw [vanish, c3_real_pair_zero_left] at well
      rw [vanish] at hd ⊢
      convert hd.fun_add well using 1 <;> norm_num [incident,FlatClock.well]
    · rw [full] at well
      convert hd.fun_add well using 1 <;> norm_num [incident,FlatClock.well]
  · have sec : (fun j => (q (n+2)).chi i j-2*(q (n+1)).chi i j+(q n).chi i j) =
        c3ScaleReal (-(2*h^2)) (fun j => scalarC19Laplacian infiniteGeometry (fun l => mid.chi l j) i) :=
      funext (bal n i)
    rw [sec,c3_real_pair_scale_left,spring_empty_force_pair]
    have zp : (fun j => (q (n+2)).psi i j-2*(q (n+1)).psi i j+(q n).psi i j)=c3Zero := by
      funext j; simp [emptyAt,c3Zero]
    rw [zp,c3_real_pair_zero_left]; ring

/-- Exact classification of free histories among finite transverse sums.
The force only samples the middle of each triple of layers. -/
theorem compatible (e : ℝ) :
    Stage1.FreelyEvolves tick (total m a e) ↔
      ∀ n i, density ((total m a e (n+1)).chi i) = 0 ∨
        density ((total m a e (n+1)).chi i) = 361 :=
  ⟨densityTest m a e, fun h => radial_euler _ _ (fun _ _ => rfl) h (packetStep m a e)⟩

/-- Two independent wave numbers, along x and y with y and z polarizations. -/
def axes (r s : ℝ) : Bool → V
  | false => ![r,0,0]
  | true => ![0,s,0]

def pair (r s : ℝ) : (b : Bool) → Mode (axes r s b)
  | false => ⟨![0,19,0], 0, 0, by simp [axes,inner3], by simp [inner3],
      by simp [inner3], by simp [inner3], by norm_num [inner3]⟩
  | true => ⟨![0,0,19], 0, 0, by simp [axes,inner3], by simp [inner3],
      by simp [inner3], by simp [inner3], by norm_num [inner3]⟩

def weights (p q : ℝ) : Bool → ℝ
  | false => p
  | true => q

theorem pairDensity (r s p q e : ℝ) (n : ℕ) (i : CubicSite) :
    density ((total (pair r s) (weights p q) e n).chi i) = 361 * (p^2 + q^2) := by
  let θ (b : Bool) := LeanDirac.latticePhase (scale e (axes r s b)) i -
    n * phaseStep (axes r s b) e
  have hd : (total (pair r s) (weights p q) e n).chi i =
      fun j => (q : ℂ)*carrier (pair r s true) (θ true) j +
        (p : ℂ)*carrier (pair r s false) (θ false) j := by
    funext j
    simp [total,history,weights,θ,add_comm]
  rw [hd]
  simp [density, Fin.sum_univ_three,Complex.normSq_apply,carrier,profile,tangent,pair]
  linear_combination 361 * q^2 * Real.sin_sq_add_cos_sq (θ true) +
    361 * p^2 * Real.sin_sq_add_cos_sq (θ false)

/-- The condition concerns the initial amplitudes only. No rescaling during evolution. -/
theorem crossing (r s p q : ℝ) (unit : p^2 + q^2 = 1) (e : ℝ) :
    Stage1.FreelyEvolves tick (total (pair r s) (weights p q) e) :=
  native _ _ _ fun n i => by rw [pairDensity, unit, mul_one]

theorem doubleRejected (r s e : ℝ) :
    ¬Stage1.FreelyEvolves tick (total (pair r s) (weights 1 1) e) := by
  intro h
  have z := densityTest _ _ _ h 0 (fun _ => 0)
  norm_num [pairDensity] at z

end
end MaxwellPackets
