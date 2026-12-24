import Init.Data.Rat.Lemmas

/-
Time uncertainty in quantum mechanics is uncertainty in the order of events.

A clock that resolves time to accuracy `Δt` carries an energy uncertainty
(Mandelstam–Tamm). That energy, through the weak-field Einstein equation,
shifts the metric that decides which of two events is earlier. The shift is
at least `(tₚ / Δt)²`, and it is of order one when `Δt` reaches the Planck time.

`G`, `ℏ`, and `c` are positive rationals. The Planck time is carried as its
square `tₚ² = G ℏ / c⁵`, so the argument stays inside `Rat`. Lean checks the
inequality. The two physical laws are the hypotheses on `Timing`.
-/

namespace Temporal

namespace Rat

theorem mul_le_mul_right_iff {a b c : Rat} (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b :=
  ⟨fun h => Rat.le_of_mul_le_mul_right h hc,
   fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)⟩

theorem le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← mul_le_mul_right_iff hc, Rat.div_mul_cancel (Rat.ne_of_gt hc)]

theorem div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  rw [← mul_le_mul_right_iff hb, Rat.div_mul_cancel (Rat.ne_of_gt hb)]

/-- `a ≤ b * c` rearranges to `a / c ≤ b` when `c > 0`. -/
theorem le_mul_iff_div_le {a b c : Rat} (hc : 0 < c) : a ≤ b * c ↔ a / c ≤ b :=
  (div_le_iff hc).symm

theorem div_div_eq_div_mul {a b c : Rat} : (a / b) / c = a / (b * c) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_rev,
    Rat.mul_comm b⁻¹]

theorem one_le_div_iff {a b : Rat} (hb : 0 < b) : 1 ≤ a / b ↔ b ≤ a := by
  rw [le_div_iff hb, Rat.one_mul]

theorem div_le_div_of_le_num {a b c : Rat} (hc : 0 < c) (hab : a ≤ b) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt (Rat.inv_pos.mpr hc))

/-- A larger positive denominator makes the fraction smaller. -/
theorem div_le_div_of_le_den {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≤ c) : a / c ≤ a / b := by
  have hbcpos : 0 < b * c := Rat.mul_pos hb hc
  rw [← mul_le_mul_right_iff hbcpos]
  have h1 : a / c * (b * c) = a * b := by
    calc a / c * (b * c)
        = a * c⁻¹ * (b * c) := by rw [Rat.div_def]
      _ = a * (c⁻¹ * (b * c)) := Rat.mul_assoc a c⁻¹ (b * c)
      _ = a * (c⁻¹ * (c * b)) := by rw [Rat.mul_comm b c]
      _ = a * ((c⁻¹ * c) * b) := by rw [← Rat.mul_assoc c⁻¹ c b]
      _ = a * (1 * b) := by rw [Rat.inv_mul_cancel c (Rat.ne_of_gt hc)]
      _ = a * b := by rw [Rat.one_mul]
  have h2 : a / b * (b * c) = a * c := by
    calc a / b * (b * c)
        = a * b⁻¹ * (b * c) := by rw [Rat.div_def]
      _ = a * (b⁻¹ * (b * c)) := Rat.mul_assoc a b⁻¹ (b * c)
      _ = a * ((b⁻¹ * b) * c) := by rw [← Rat.mul_assoc b⁻¹ b c]
      _ = a * (1 * c) := by rw [Rat.inv_mul_cancel b (Rat.ne_of_gt hb)]
      _ = a * c := by rw [Rat.one_mul]
  rw [h1, h2]
  exact Rat.mul_le_mul_of_nonneg_left hbc ha

theorem sq {a : Rat} : a ^ 2 = a * a := by
  rw [Rat.pow_succ, Rat.pow_one]

theorem div_sq_mul {a d : Rat} (hd : d ≠ 0) : a / (d * d) * d = a / d := by
  calc a / (d * d) * d
      = a * (d * d)⁻¹ * d := by rw [Rat.div_def]
    _ = a * ((d * d)⁻¹ * d) := Rat.mul_assoc a (d * d)⁻¹ d
    _ = a * ((d⁻¹ * d⁻¹) * d) := by rw [Rat.inv_mul_rev]
    _ = a * (d⁻¹ * (d⁻¹ * d)) := by rw [Rat.mul_assoc d⁻¹ d⁻¹ d]
    _ = a * (d⁻¹ * 1) := by rw [Rat.inv_mul_cancel d hd]
    _ = a * d⁻¹ := by rw [Rat.mul_one]
    _ = a / d := by rw [← Rat.div_def]

/-- Cancel the factor two in `2 · (ℏ / (2 Δt))`. -/
theorem mandelstam_cancel {G hbar dt den : Rat} (hdt : dt ≠ 0) :
    2 * G * (hbar / (2 * dt)) / den = G * hbar / (dt * den) := by
  have htwo : (2 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos 1))
  have h2dt : (2 : Rat) * dt ≠ 0 := by
    intro h
    exact hdt ((Rat.mul_eq_zero.mp h).resolve_left htwo)
  have hself : (2 : Rat) / 2 = 1 := by
    rw [Rat.div_def, Rat.mul_inv_cancel (2 : Rat) htwo]
  have hinv : (2 : Rat) * ((2 : Rat) * dt)⁻¹ = dt⁻¹ := by
    rw [← Rat.div_def]
    calc (2 : Rat) / (2 * dt)
        = ((2 : Rat) / 2) / dt := by rw [← div_div_eq_div_mul]
      _ = (1 : Rat) / dt := by rw [hself]
      _ = dt⁻¹ := by rw [Rat.div_def, Rat.one_mul]
  have hstep : (2 : Rat) * (hbar / (2 * dt)) = hbar / dt := by
    calc (2 : Rat) * (hbar / (2 * dt))
        = 2 * (hbar * (2 * dt)⁻¹) := by rw [Rat.div_def]
      _ = (2 * hbar) * (2 * dt)⁻¹ := (Rat.mul_assoc 2 hbar _).symm
      _ = (hbar * 2) * (2 * dt)⁻¹ := by rw [Rat.mul_comm 2 hbar]
      _ = hbar * (2 * (2 * dt)⁻¹) := Rat.mul_assoc hbar 2 _
      _ = hbar * dt⁻¹ := by rw [hinv]
      _ = hbar / dt := by rw [← Rat.div_def]
  have hprod : 2 * G * (hbar / (2 * dt)) = G * hbar / dt := by
    calc 2 * G * (hbar / (2 * dt))
        = G * (2 * (hbar / (2 * dt))) := by rw [Rat.mul_comm 2 G, Rat.mul_assoc]
      _ = G * (hbar / dt) := by rw [hstep]
      _ = G * (hbar * dt⁻¹) := by rw [Rat.div_def]
      _ = (G * hbar) * dt⁻¹ := (Rat.mul_assoc G hbar _).symm
      _ = G * hbar / dt := by rw [← Rat.div_def]
  calc 2 * G * (hbar / (2 * dt)) / den
      = (G * hbar / dt) / den := by rw [hprod]
    _ = G * hbar / (dt * den) := div_div_eq_div_mul

end Rat

/-- Newton's constant, the reduced Planck constant, and the speed of light. -/
structure Constants where
  G : Rat
  hbar : Rat
  c : Rat
  G_pos : 0 < G
  hbar_pos : 0 < hbar
  c_pos : 0 < c

namespace Constants

/-- Square of the Planck time: `tₚ² = G ℏ / c⁵`. -/
def planckTimeSq (K : Constants) : Rat :=
  K.G * K.hbar / K.c ^ 5

theorem planckTimeSq_pos (K : Constants) : 0 < K.planckTimeSq := by
  unfold planckTimeSq
  rw [Rat.div_def]
  exact Rat.mul_pos (Rat.mul_pos K.G_pos K.hbar_pos)
    (Rat.inv_pos.mpr (Rat.pow_pos K.c_pos))

end Constants

/-- Timing of two events to accuracy `Δt`, with energy spread `ΔE`
localized in a region of radius `L`. -/
structure Timing (K : Constants) where
  Δt : Rat
  ΔE : Rat
  L : Rat
  Δt_pos : 0 < Δt
  ΔE_pos : 0 < ΔE
  L_pos : 0 < L
  /-- Mandelstam–Tamm: resolving time to `Δt` costs energy `ΔE Δt ≥ ℏ / 2`. -/
  mandelstam_tamm : K.hbar / 2 ≤ ΔE * Δt
  /-- The region that fixes causal order is at most one light-travel distance. -/
  localization : L ≤ K.c * Δt

namespace Timing

/-- Weak-field Einstein equation: `|δg₀₀| = 2 G ΔE / (c⁴ L)`. -/
def metricShift (K : Constants) (T : Timing K) : Rat :=
  2 * K.G * T.ΔE / (K.c ^ 4 * T.L)

/-- Gravitational jitter in the time separation: `Δτ = |δg₀₀| Δt`. -/
def timeJitter (K : Constants) (T : Timing K) : Rat :=
  T.metricShift K * T.Δt

/-- The order of the two events is indefinite when `|δg₀₀| ≥ 1`. -/
def orderIndefinite (K : Constants) (T : Timing K) : Prop :=
  1 ≤ T.metricShift K

/-- Weak-field time-time component `g₀₀ = -(1 - |δg₀₀|)`.
`|δg₀₀|` is the Schwarzschild factor `Rₛ / L`. -/
def g00 (shift : Rat) : Rat :=
  -(1 - shift)

theorem g00_nonneg_of_shift {shift : Rat} (h : 1 ≤ shift) : 0 ≤ g00 shift := by
  unfold g00
  have hsub : 1 - shift ≤ 0 := by
    rw [Rat.sub_right_le_iff_le_add, Rat.zero_add]
    exact h
  rw [← Rat.neg_zero]
  exact Rat.neg_le_neg hsub

private theorem energy_ge_mandelstam (K : Constants) (T : Timing K) :
    K.hbar / (2 * T.Δt) ≤ T.ΔE := by
  have hhalf : (K.hbar / 2) / T.Δt ≤ T.ΔE :=
    (Rat.le_mul_iff_div_le T.Δt_pos).mp T.mandelstam_tamm
  rw [Rat.div_div_eq_div_mul] at hhalf
  exact hhalf

/-- Spreading the Mandelstam energy over at most one light-travel distance
shifts the metric by at least `(tₚ / Δt)²`. -/
theorem metricShift_ge_planck_ratio (K : Constants) (T : Timing K) :
    K.planckTimeSq / T.Δt ^ 2 ≤ T.metricShift K := by
  have hc4 : 0 < K.c ^ 4 := Rat.pow_pos K.c_pos
  have hc5 : 0 < K.c ^ 5 := Rat.pow_pos K.c_pos
  have hden : 0 < K.c ^ 4 * T.L := Rat.mul_pos hc4 T.L_pos
  have hE := energy_ge_mandelstam K T
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  have hnum : 0 ≤ 2 * K.G := Rat.mul_nonneg (Rat.le_of_lt htwo) (Rat.le_of_lt K.G_pos)
  have hfloor :
      2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) ≤ T.metricShift K := by
    unfold metricShift
    exact Rat.div_le_div_of_le_num hden
      (Rat.mul_le_mul_of_nonneg_left hE hnum)
  have hcancel :
      K.G * K.hbar / (T.Δt * (K.c ^ 4 * T.L))
        = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) :=
    (Rat.mandelstam_cancel (Rat.ne_of_gt T.Δt_pos)).symm
  -- `L ≤ c Δt` enlarges the denominator, so the fraction drops.
  have hden_le : T.Δt * (K.c ^ 4 * T.L) ≤ T.Δt * (K.c ^ 5 * T.Δt) := by
    have hspread : K.c ^ 4 * T.L ≤ K.c ^ 4 * (K.c * T.Δt) :=
      Rat.mul_le_mul_of_nonneg_left T.localization (Rat.le_of_lt hc4)
    have hlight : K.c ^ 4 * (K.c * T.Δt) = K.c ^ 5 * T.Δt := by
      calc K.c ^ 4 * (K.c * T.Δt)
          = (K.c ^ 4 * K.c) * T.Δt := (Rat.mul_assoc _ _ _).symm
        _ = K.c ^ 5 * T.Δt := by rw [← Rat.pow_succ]
    rw [hlight] at hspread
    exact Rat.mul_le_mul_of_nonneg_left hspread (Rat.le_of_lt T.Δt_pos)
  have hden_pos : 0 < T.Δt * (K.c ^ 4 * T.L) := Rat.mul_pos T.Δt_pos hden
  have hden_pos' : 0 < T.Δt * (K.c ^ 5 * T.Δt) :=
    Rat.mul_pos T.Δt_pos (Rat.mul_pos hc5 T.Δt_pos)
  have hnum_nonneg : 0 ≤ K.G * K.hbar :=
    Rat.mul_nonneg (Rat.le_of_lt K.G_pos) (Rat.le_of_lt K.hbar_pos)
  have hspread :
      K.G * K.hbar / (T.Δt * (K.c ^ 5 * T.Δt))
        ≤ K.G * K.hbar / (T.Δt * (K.c ^ 4 * T.L)) :=
    Rat.div_le_div_of_le_den hnum_nonneg hden_pos hden_pos' hden_le
  have hsq : T.Δt * (K.c ^ 5 * T.Δt) = K.c ^ 5 * T.Δt ^ 2 := by
    calc T.Δt * (K.c ^ 5 * T.Δt)
        = (T.Δt * K.c ^ 5) * T.Δt := (Rat.mul_assoc _ _ _).symm
      _ = (K.c ^ 5 * T.Δt) * T.Δt := by rw [Rat.mul_comm T.Δt]
      _ = K.c ^ 5 * (T.Δt * T.Δt) := Rat.mul_assoc _ _ _
      _ = K.c ^ 5 * T.Δt ^ 2 := by rw [← Rat.sq]
  have hplanck :
      K.planckTimeSq / T.Δt ^ 2 = K.G * K.hbar / (K.c ^ 5 * T.Δt ^ 2) := by
    unfold Constants.planckTimeSq
    exact Rat.div_div_eq_div_mul
  have hchain :
      K.planckTimeSq / T.Δt ^ 2
        ≤ 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) := by
    rw [hplanck, ← hsq, ← hcancel]
    exact hspread
  exact Rat.le_trans hchain hfloor

/-- The bound is saturated when the energy is the Mandelstam floor and the
region is exactly one light-travel distance: `|δg₀₀| = tₚ² / Δt²`. -/
theorem metricShift_eq_of_saturated (K : Constants) (T : Timing K)
    (hE : T.ΔE * T.Δt = K.hbar / 2)
    (hL : T.L = K.c * T.Δt) :
    T.metricShift K = K.planckTimeSq / T.Δt ^ 2 := by
  have hdt : T.Δt ≠ 0 := Rat.ne_of_gt T.Δt_pos
  have hEnergy : T.ΔE = K.hbar / (2 * T.Δt) := by
    calc T.ΔE
        = T.ΔE * 1 := (Rat.mul_one _).symm
      _ = T.ΔE * (T.Δt * T.Δt⁻¹) := by rw [Rat.mul_inv_cancel T.Δt hdt]
      _ = T.ΔE * T.Δt * T.Δt⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = (K.hbar / 2) * T.Δt⁻¹ := by rw [hE]
      _ = (K.hbar / 2) / T.Δt := by rw [← Rat.div_def]
      _ = K.hbar / (2 * T.Δt) := Rat.div_div_eq_div_mul
  unfold metricShift
  rw [hEnergy, hL]
  rw [Rat.mandelstam_cancel (G := K.G) (hbar := K.hbar) (dt := T.Δt)
      (den := K.c ^ 4 * (K.c * T.Δt)) hdt]
  have hlight : K.c ^ 4 * (K.c * T.Δt) = K.c ^ 5 * T.Δt := by
    calc K.c ^ 4 * (K.c * T.Δt)
        = (K.c ^ 4 * K.c) * T.Δt := (Rat.mul_assoc _ _ _).symm
      _ = K.c ^ 5 * T.Δt := by rw [← Rat.pow_succ]
  rw [hlight]
  have hsq : T.Δt * (K.c ^ 5 * T.Δt) = K.c ^ 5 * T.Δt ^ 2 := by
    calc T.Δt * (K.c ^ 5 * T.Δt)
        = (T.Δt * K.c ^ 5) * T.Δt := (Rat.mul_assoc _ _ _).symm
      _ = (K.c ^ 5 * T.Δt) * T.Δt := by rw [Rat.mul_comm T.Δt]
      _ = K.c ^ 5 * (T.Δt * T.Δt) := Rat.mul_assoc _ _ _
      _ = K.c ^ 5 * T.Δt ^ 2 := by rw [← Rat.sq]
  rw [hsq]
  unfold Constants.planckTimeSq
  exact Rat.div_div_eq_div_mul.symm

/-- At the Planck time, with both physical hypotheses saturated, the
coordinate-time separation is null: `g₀₀ Δt² = 0`. -/
theorem null_on_the_planck_scale (K : Constants) (T : Timing K)
    (hE : T.ΔE * T.Δt = K.hbar / 2)
    (hL : T.L = K.c * T.Δt)
    (h : T.Δt ^ 2 = K.planckTimeSq) :
    g00 (T.metricShift K) * T.Δt ^ 2 = 0 := by
  have hshift := metricShift_eq_of_saturated K T hE hL
  have hdt2 : T.Δt ^ 2 ≠ 0 := Rat.ne_of_gt (Rat.pow_pos T.Δt_pos)
  have hone : K.planckTimeSq / T.Δt ^ 2 = 1 := by
    rw [← h, Rat.div_def, Rat.mul_inv_cancel _ hdt2]
  have hg : g00 (T.metricShift K) = 0 := by
    unfold g00
    rw [hshift, hone, Rat.sub_self, Rat.neg_zero]
  rw [hg, Rat.zero_mul]

/-- Above the Planck time, the Mandelstam floor spread over one light-travel
distance keeps a single timelike order. -/
theorem timelike_timing_above_planck (K : Constants) (Δt : Rat)
    (hΔ : 0 < Δt) (h : K.planckTimeSq < Δt ^ 2) :
    ∃ T : Timing K, T.Δt = Δt ∧
      g00 (T.metricShift K) * T.Δt ^ 2 < 0 ∧
      0 < T.Δt - T.timeJitter K := by
  have hdt : Δt ≠ 0 := Rat.ne_of_gt hΔ
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  have hEpos : 0 < K.hbar / (2 * Δt) := by
    rw [Rat.div_def]
    exact Rat.mul_pos K.hbar_pos (Rat.inv_pos.mpr (Rat.mul_pos htwo hΔ))
  have hEeq : (K.hbar / (2 * Δt)) * Δt = K.hbar / 2 := by
    calc (K.hbar / (2 * Δt)) * Δt
        = K.hbar * (2 * Δt)⁻¹ * Δt := by rw [Rat.div_def]
      _ = K.hbar * ((2 * Δt)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = K.hbar * ((Δt⁻¹ * (2 : Rat)⁻¹) * Δt) := by rw [Rat.inv_mul_rev]
      _ = K.hbar * (Δt⁻¹ * ((2 : Rat)⁻¹ * Δt)) := by rw [Rat.mul_assoc]
      _ = K.hbar * (Δt⁻¹ * (Δt * (2 : Rat)⁻¹)) := by rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = K.hbar * ((Δt⁻¹ * Δt) * (2 : Rat)⁻¹) := by
          rw [← Rat.mul_assoc Δt⁻¹ Δt ((2 : Rat)⁻¹)]
      _ = K.hbar * (1 * (2 : Rat)⁻¹) := by rw [Rat.inv_mul_cancel Δt hdt]
      _ = K.hbar * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = K.hbar / 2 := by rw [← Rat.div_def]
  let T : Timing K := {
    Δt := Δt
    ΔE := K.hbar / (2 * Δt)
    L := K.c * Δt
    Δt_pos := hΔ
    ΔE_pos := hEpos
    L_pos := Rat.mul_pos K.c_pos hΔ
    mandelstam_tamm := by
      rw [hEeq]
      exact Rat.le_refl
    localization := Rat.le_refl
  }
  have hshift := metricShift_eq_of_saturated K T hEeq rfl
  have hlt : T.metricShift K < 1 := by
    rw [hshift]
    refine (Rat.div_lt_iff (Rat.pow_pos hΔ)).mpr ?_
    rw [Rat.one_mul]
    exact h
  have hinterval : g00 (T.metricShift K) * T.Δt ^ 2 < 0 := by
    have hg : g00 (T.metricShift K) < 0 := by
      unfold g00
      have hpos1 : 0 < 1 - T.metricShift K := (Rat.lt_iff_sub_pos _ _).mp hlt
      simpa [Rat.neg_zero] using Rat.neg_lt_neg hpos1
    simpa [Rat.zero_mul] using Rat.mul_lt_mul_of_pos_right hg (Rat.pow_pos hΔ)
  have hwindow : 0 < T.Δt - T.timeJitter K := by
    unfold timeJitter
    have hjitter : T.metricShift K * T.Δt < T.Δt := by
      simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hlt hΔ
    exact (Rat.lt_iff_sub_pos _ _).mp hjitter
  exact ⟨T, rfl, hinterval, hwindow⟩

/-- The jitter in the time separation is at least `tₚ² / Δt`. -/
theorem timeJitter_ge_planck (K : Constants) (T : Timing K) :
    K.planckTimeSq / T.Δt ≤ T.timeJitter K := by
  unfold timeJitter
  have h := metricShift_ge_planck_ratio K T
  have hmul := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt T.Δt_pos)
  have heq : K.planckTimeSq / T.Δt ^ 2 * T.Δt = K.planckTimeSq / T.Δt := by
    rw [Rat.sq, Rat.div_sq_mul (Rat.ne_of_gt T.Δt_pos)]
  rwa [heq] at hmul

/-- A jitter that still fits inside the timing resolution forces `Δt² ≥ tₚ²`:
the resolution is at least the Planck time. -/
theorem resolution_ge_planck (K : Constants) (T : Timing K)
    (h : T.timeJitter K ≤ T.Δt) :
    K.planckTimeSq ≤ T.Δt ^ 2 := by
  have hle : K.planckTimeSq / T.Δt ≤ T.Δt :=
    Rat.le_trans (timeJitter_ge_planck K T) h
  have hmul : K.planckTimeSq ≤ T.Δt * T.Δt := (Rat.div_le_iff T.Δt_pos).mp hle
  rwa [← Rat.sq] at hmul

/-- Timing finer than the Planck time makes the order of the two events indefinite. -/
theorem order_indefinite_of_sub_planck (K : Constants) (T : Timing K)
    (h : T.Δt ^ 2 ≤ K.planckTimeSq) :
    T.orderIndefinite K := by
  unfold orderIndefinite
  have hdt2 : 0 < T.Δt ^ 2 := Rat.pow_pos T.Δt_pos
  have hone : 1 ≤ K.planckTimeSq / T.Δt ^ 2 := (Rat.one_le_div_iff hdt2).mpr h
  exact Rat.le_trans hone (metricShift_ge_planck_ratio K T)

/-- Below the Planck time the gravitational jitter is at least the timing
resolution, so a nominal separation of size `Δt` is compatible with both orders. -/
theorem clock_order_ambiguous (K : Constants) (T : Timing K)
    (h : T.Δt ^ 2 ≤ K.planckTimeSq) :
    T.Δt ≤ T.timeJitter K := by
  have hshift : 1 ≤ T.metricShift K := by
    simpa [orderIndefinite] using order_indefinite_of_sub_planck K T h
  unfold timeJitter
  have hmul := Rat.mul_le_mul_of_nonneg_right hshift (Rat.le_of_lt T.Δt_pos)
  simpa [Rat.one_mul] using hmul

/-- Any separation the clock cannot tell from `Δt` reaches both signs inside
the jitter window: one side puts the first event earlier, the other later. -/
theorem both_orders (K : Constants) (T : Timing K)
    (h : T.Δt ^ 2 ≤ K.planckTimeSq) (τ : Rat)
    (hτ : -T.Δt ≤ τ ∧ τ ≤ T.Δt) :
    τ - T.timeJitter K ≤ 0 ∧ 0 ≤ τ + T.timeJitter K := by
  have hΔ : T.Δt ≤ T.timeJitter K := clock_order_ambiguous K T h
  have hleft : τ - T.timeJitter K ≤ 0 := by
    rw [Rat.sub_right_le_iff_le_add, Rat.zero_add]
    exact Rat.le_trans hτ.2 hΔ
  have hlow : -T.timeJitter K ≤ τ :=
    Rat.le_trans (Rat.neg_le_neg hΔ) hτ.1
  have hright : 0 ≤ τ + T.timeJitter K := by
    have : 0 - T.timeJitter K ≤ τ := by
      rw [Rat.sub_eq_add_neg, Rat.zero_add]
      exact hlow
    exact (Rat.sub_right_le_iff_le_add).mp this
  exact ⟨hleft, hright⟩

/-- Strictly below the Planck time the clock's own jitter reverses the order:
the window around `Δt` runs below zero and above zero. -/
theorem order_reverses_below_planck (K : Constants) (T : Timing K)
    (h : T.Δt ^ 2 < K.planckTimeSq) :
    T.Δt - T.timeJitter K < 0 ∧ 0 < T.Δt + T.timeJitter K := by
  have lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
    have hne : a ≠ c := by
      intro heq
      exact (Rat.not_lt.mpr hbc) (by simpa [heq] using hab)
    exact (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hab) hbc, hne⟩
  have hdt2 : 0 < T.Δt ^ 2 := Rat.pow_pos T.Δt_pos
  have hratio : 1 < K.planckTimeSq / T.Δt ^ 2 := by
    refine (Rat.lt_div_iff hdt2).mpr ?_
    rw [Rat.one_mul]
    exact h
  have hshift : 1 < T.metricShift K :=
    lt_of_lt_of_le hratio (metricShift_ge_planck_ratio K T)
  unfold timeJitter
  have hjitter : T.Δt < T.metricShift K * T.Δt := by
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hshift T.Δt_pos
  have hleft : T.Δt - T.metricShift K * T.Δt < 0 := by
    have heq : T.Δt - T.metricShift K * T.Δt = -(T.metricShift K * T.Δt - T.Δt) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hjitter)
  have hshiftPos : 0 < T.metricShift K :=
    lt_of_lt_of_le (Rat.natCast_pos.mpr (Nat.succ_pos 0)) (Rat.le_of_lt hshift)
  have hjpos : 0 < T.metricShift K * T.Δt := Rat.mul_pos hshiftPos T.Δt_pos
  have hlt2 : T.metricShift K * T.Δt < T.Δt + T.metricShift K * T.Δt := by
    simpa [Rat.zero_add] using
      (Rat.add_lt_add_right (c := T.metricShift K * T.Δt)).mpr T.Δt_pos
  have hright : 0 < T.Δt + T.metricShift K * T.Δt :=
    lt_of_lt_of_le hjpos (Rat.le_of_lt hlt2)
  exact ⟨hleft, hright⟩

/-- Below the Planck time the coordinate-time separation is null or spacelike.
`g₀₀ Δt² ≥ 0`, so it no longer carries an earlier-later order. -/
theorem clock_interval_not_timelike (K : Constants) (T : Timing K)
    (h : T.Δt ^ 2 ≤ K.planckTimeSq) :
    0 ≤ g00 (T.metricShift K) * T.Δt ^ 2 := by
  have hshift : 1 ≤ T.metricShift K := by
    simpa [orderIndefinite] using order_indefinite_of_sub_planck K T h
  exact Rat.mul_nonneg (g00_nonneg_of_shift hshift) (Rat.le_of_lt (Rat.pow_pos T.Δt_pos))

/-- Strictly below the Planck time the coordinate-time separation is spacelike. -/
theorem interval_spacelike_below_planck (K : Constants) (T : Timing K)
    (h : T.Δt ^ 2 < K.planckTimeSq) :
    0 < g00 (T.metricShift K) * T.Δt ^ 2 := by
  have lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
    have hne : a ≠ c := by
      intro heq
      exact (Rat.not_lt.mpr hbc) (by simpa [heq] using hab)
    exact (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hab) hbc, hne⟩
  have hdt2 : 0 < T.Δt ^ 2 := Rat.pow_pos T.Δt_pos
  have hratio : 1 < K.planckTimeSq / T.Δt ^ 2 := by
    refine (Rat.lt_div_iff hdt2).mpr ?_
    rw [Rat.one_mul]
    exact h
  have hshift : 1 < T.metricShift K :=
    lt_of_lt_of_le hratio (metricShift_ge_planck_ratio K T)
  have hsub : 1 - T.metricShift K < 0 := by
    have heq : 1 - T.metricShift K = -(T.metricShift K - 1) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hshift)
  have hg : 0 < g00 (T.metricShift K) := by
    unfold g00
    rw [← Rat.neg_zero]
    exact Rat.neg_lt_neg hsub
  exact Rat.mul_pos hg hdt2

/-- `|δg₀₀| = 2 G ΔE / (c⁴ L)` equals `c tₚ² / (L Δt)` on the Mandelstam floor. -/
private theorem shift_eq_planck_ratio (K : Constants) (ΔE Δt L : Rat)
    (hE : ΔE * Δt = K.hbar / 2) (ht : 0 < Δt) :
    2 * K.G * ΔE / (K.c ^ 4 * L) = K.c * K.planckTimeSq / (L * Δt) := by
  have hdt : Δt ≠ 0 := Rat.ne_of_gt ht
  have hc : K.c ≠ 0 := Rat.ne_of_gt K.c_pos
  have hEnergy : ΔE = K.hbar / (2 * Δt) := by
    calc ΔE
        = ΔE * 1 := (Rat.mul_one _).symm
      _ = ΔE * (Δt * Δt⁻¹) := by rw [Rat.mul_inv_cancel Δt hdt]
      _ = ΔE * Δt * Δt⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = (K.hbar / 2) * Δt⁻¹ := by rw [hE]
      _ = (K.hbar / 2) / Δt := by rw [← Rat.div_def]
      _ = K.hbar / (2 * Δt) := Rat.div_div_eq_div_mul
  have hcdiv : K.c / K.c ^ 5 = (K.c ^ 4)⁻¹ := by
    calc K.c / K.c ^ 5
        = K.c / (K.c ^ 4 * K.c) := by rw [Rat.pow_succ]
      _ = K.c * (K.c ^ 4 * K.c)⁻¹ := by rw [Rat.div_def]
      _ = K.c * (K.c⁻¹ * (K.c ^ 4)⁻¹) := by rw [Rat.inv_mul_rev]
      _ = (K.c * K.c⁻¹) * (K.c ^ 4)⁻¹ := by rw [← Rat.mul_assoc]
      _ = 1 * (K.c ^ 4)⁻¹ := by rw [Rat.mul_inv_cancel K.c hc]
      _ = (K.c ^ 4)⁻¹ := by rw [Rat.one_mul]
  have hcplanck : K.c * K.planckTimeSq = K.G * K.hbar / K.c ^ 4 := by
    unfold Constants.planckTimeSq
    calc K.c * (K.G * K.hbar / K.c ^ 5)
        = K.c * (K.G * K.hbar * (K.c ^ 5)⁻¹) := by rw [Rat.div_def]
      _ = (K.c * (K.G * K.hbar)) * (K.c ^ 5)⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = ((K.G * K.hbar) * K.c) * (K.c ^ 5)⁻¹ := by rw [Rat.mul_comm K.c]
      _ = (K.G * K.hbar) * (K.c * (K.c ^ 5)⁻¹) := Rat.mul_assoc _ _ _
      _ = (K.G * K.hbar) * (K.c / K.c ^ 5) := by rw [← Rat.div_def]
      _ = (K.G * K.hbar) * (K.c ^ 4)⁻¹ := by rw [hcdiv]
      _ = K.G * K.hbar / K.c ^ 4 := by rw [← Rat.div_def]
  rw [hEnergy]
  rw [Rat.mandelstam_cancel (G := K.G) (hbar := K.hbar) (dt := Δt)
      (den := K.c ^ 4 * L) hdt]
  have hden : Δt * (K.c ^ 4 * L) = K.c ^ 4 * (L * Δt) := by
    calc Δt * (K.c ^ 4 * L)
        = (Δt * K.c ^ 4) * L := (Rat.mul_assoc _ _ _).symm
      _ = (K.c ^ 4 * Δt) * L := by rw [Rat.mul_comm Δt]
      _ = K.c ^ 4 * (Δt * L) := Rat.mul_assoc _ _ _
      _ = K.c ^ 4 * (L * Δt) := by rw [Rat.mul_comm Δt]
  rw [hden, Rat.div_div_eq_div_mul.symm, ← hcplanck]

/-- The same Mandelstam energy at two radii puts the coordinate-time separation
on opposite sides of the null boundary. The nearer source makes it null or
spacelike; the farther source keeps it timelike. -/
theorem interval_splits (K : Constants) (ΔE Δt Lnear Lfar : Rat)
    (hE : ΔE * Δt = K.hbar / 2)
    (ht : 0 < Δt) (hnear : 0 < Lnear) (hfar : 0 < Lfar)
    (hclose : Lnear * Δt ≤ K.c * K.planckTimeSq)
    (hdistant : K.c * K.planckTimeSq < Lfar * Δt) :
    0 ≤ g00 (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt ^ 2 ∧
      g00 (2 * K.G * ΔE / (K.c ^ 4 * Lfar)) * Δt ^ 2 < 0 := by
  have hdt2 : 0 < Δt ^ 2 := Rat.pow_pos ht
  have hnearShift : 1 ≤ 2 * K.G * ΔE / (K.c ^ 4 * Lnear) := by
    rw [shift_eq_planck_ratio K ΔE Δt Lnear hE ht]
    exact (Rat.one_le_div_iff (Rat.mul_pos hnear ht)).mpr hclose
  have hnearInterval :
      0 ≤ g00 (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt ^ 2 :=
    Rat.mul_nonneg (g00_nonneg_of_shift hnearShift) (Rat.le_of_lt hdt2)
  have hfarShift : 2 * K.G * ΔE / (K.c ^ 4 * Lfar) < 1 := by
    rw [shift_eq_planck_ratio K ΔE Δt Lfar hE ht]
    refine (Rat.div_lt_iff (Rat.mul_pos hfar ht)).mpr ?_
    rw [Rat.one_mul]
    exact hdistant
  have hfarG : g00 (2 * K.G * ΔE / (K.c ^ 4 * Lfar)) < 0 := by
    unfold g00
    have hpos : 0 < 1 - 2 * K.G * ΔE / (K.c ^ 4 * Lfar) :=
      (Rat.lt_iff_sub_pos _ _).mp hfarShift
    simpa [Rat.neg_zero] using Rat.neg_lt_neg hpos
  have hfarInterval : g00 (2 * K.G * ΔE / (K.c ^ 4 * Lfar)) * Δt ^ 2 < 0 := by
    simpa [Rat.zero_mul] using Rat.mul_lt_mul_of_pos_right hfarG hdt2
  exact ⟨hnearInterval, hfarInterval⟩

/-- A Mandelstam source whose nearer radius sits on the null boundary
`L Δt = c tₚ²` and whose farther radius lies beyond it. -/
private structure PlanckWitness (K : Constants) (Δt : Rat) where
  ΔE : Rat
  Lnear : Rat
  Lfar : Rat
  hE : ΔE * Δt = K.hbar / 2
  hNear : 0 < Lnear
  hFar : 0 < Lfar
  hBoundary : Lnear * Δt = K.c * K.planckTimeSq
  hDistant : K.c * K.planckTimeSq < Lfar * Δt

private def planckWitness (K : Constants) (Δt : Rat) (ht : 0 < Δt) : PlanckWitness K Δt := by
  let ΔE : Rat := K.hbar / (2 * Δt)
  let Lnear : Rat := K.c * K.planckTimeSq / Δt
  let Lfar : Rat := Lnear + 1
  have hdt : Δt ≠ 0 := Rat.ne_of_gt ht
  have hE : ΔE * Δt = K.hbar / 2 := by
    change (K.hbar / (2 * Δt)) * Δt = K.hbar / 2
    calc (K.hbar / (2 * Δt)) * Δt
        = K.hbar * (2 * Δt)⁻¹ * Δt := by rw [Rat.div_def]
      _ = K.hbar * ((2 * Δt)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = K.hbar * ((Δt⁻¹ * (2 : Rat)⁻¹) * Δt) := by rw [Rat.inv_mul_rev]
      _ = K.hbar * (Δt⁻¹ * ((2 : Rat)⁻¹ * Δt)) := by rw [Rat.mul_assoc]
      _ = K.hbar * (Δt⁻¹ * (Δt * (2 : Rat)⁻¹)) := by rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = K.hbar * ((Δt⁻¹ * Δt) * (2 : Rat)⁻¹) := by
          rw [← Rat.mul_assoc Δt⁻¹ Δt ((2 : Rat)⁻¹)]
      _ = K.hbar * (1 * (2 : Rat)⁻¹) := by rw [Rat.inv_mul_cancel Δt hdt]
      _ = K.hbar * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = K.hbar / 2 := by rw [← Rat.div_def]
  have hNear : 0 < Lnear := by
    change 0 < K.c * K.planckTimeSq / Δt
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos K.c_pos K.planckTimeSq_pos) (Rat.inv_pos.mpr ht)
  have hFar : 0 < Lfar := by
    change 0 < K.c * K.planckTimeSq / Δt + 1
    have hm1 : (-1 : Rat) < 0 := by
      rw [← Rat.neg_zero]
      exact Rat.neg_lt_neg (Rat.natCast_pos.mpr (Nat.succ_pos 0))
    have hne : (-1 : Rat) ≠ K.c * K.planckTimeSq / Δt := by
      intro h
      exact (Rat.not_lt.mpr (Rat.le_of_lt hm1)) (by simpa [h] using hNear)
    have hlt : (-1 : Rat) < K.c * K.planckTimeSq / Δt :=
      (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hm1) (Rat.le_of_lt hNear), hne⟩
    simpa [Rat.neg_add_cancel] using (Rat.add_lt_add_right (c := (1 : Rat))).mpr hlt
  have hBoundary : Lnear * Δt = K.c * K.planckTimeSq := by
    change (K.c * K.planckTimeSq / Δt) * Δt = K.c * K.planckTimeSq
    exact Rat.div_mul_cancel hdt
  have hDistant : K.c * K.planckTimeSq < Lfar * Δt := by
    change K.c * K.planckTimeSq < (K.c * K.planckTimeSq / Δt + 1) * Δt
    have hmul : (K.c * K.planckTimeSq / Δt) * Δt = K.c * K.planckTimeSq :=
      Rat.div_mul_cancel hdt
    have hexpand : (K.c * K.planckTimeSq / Δt + 1) * Δt = K.c * K.planckTimeSq + Δt := by
      calc (K.c * K.planckTimeSq / Δt + 1) * Δt
          = (K.c * K.planckTimeSq / Δt) * Δt + 1 * Δt := Rat.add_mul _ _ _
        _ = (K.c * K.planckTimeSq / Δt) * Δt + Δt := by rw [Rat.one_mul]
        _ = K.c * K.planckTimeSq + Δt := by rw [hmul]
    rw [hexpand]
    simpa [Rat.zero_add, Rat.add_comm Δt] using
      (Rat.add_lt_add_right (c := K.c * K.planckTimeSq)).mpr ht
  exact { ΔE, Lnear, Lfar, hE, hNear, hFar, hBoundary, hDistant }

/-- On the boundary `L Δt = c tₚ²` the coordinate-time separation is null. -/
private theorem interval_null_on_boundary (K : Constants) (ΔE Δt L : Rat)
    (hE : ΔE * Δt = K.hbar / 2) (ht : 0 < Δt)
    (hboundary : L * Δt = K.c * K.planckTimeSq) :
    g00 (2 * K.G * ΔE / (K.c ^ 4 * L)) * Δt ^ 2 = 0 := by
  have hshift : 2 * K.G * ΔE / (K.c ^ 4 * L) = 1 := by
    rw [shift_eq_planck_ratio K ΔE Δt L hE ht, hboundary, Rat.div_def]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos))
  rw [hshift]
  unfold g00
  rw [Rat.sub_self, Rat.neg_zero, Rat.zero_mul]

/-- For every positive timing there is a Mandelstam source at two radii that
put the same separation on opposite sides of the null boundary. -/
theorem superposition_exists (K : Constants) (Δt : Rat) (ht : 0 < Δt) :
    ∃ ΔE Lnear Lfar,
      ΔE * Δt = K.hbar / 2 ∧
      0 < Lnear ∧ 0 < Lfar ∧
      0 ≤ g00 (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt ^ 2 ∧
      g00 (2 * K.G * ΔE / (K.c ^ 4 * Lfar)) * Δt ^ 2 < 0 := by
  let W := planckWitness K Δt ht
  have hclose : W.Lnear * Δt ≤ K.c * K.planckTimeSq := by
    rw [W.hBoundary]
    exact Rat.le_refl
  have hsplit := interval_splits K W.ΔE Δt W.Lnear W.Lfar W.hE ht W.hNear W.hFar
    hclose W.hDistant
  exact ⟨W.ΔE, W.Lnear, W.Lfar, W.hE, W.hNear, W.hFar, hsplit.1, hsplit.2⟩

/-- The nearer position leaves the separation null, so the events have no
earlier-later relation. The farther position keeps it timelike, so the
coordinate order is the causal order. -/
theorem branch_orders_differ (K : Constants) (Δt : Rat) (ht : 0 < Δt) :
    ∃ ΔE Lnear Lfar,
      ΔE * Δt = K.hbar / 2 ∧
      g00 (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt ^ 2 = 0 ∧
      g00 (2 * K.G * ΔE / (K.c ^ 4 * Lfar)) * Δt ^ 2 < 0 := by
  let W := planckWitness K Δt ht
  have hnull := interval_null_on_boundary K W.ΔE Δt W.Lnear W.hE ht W.hBoundary
  have hclose : W.Lnear * Δt ≤ K.c * K.planckTimeSq := by
    rw [W.hBoundary]
    exact Rat.le_refl
  have hfar := (interval_splits K W.ΔE Δt W.Lnear W.Lfar W.hE ht W.hNear W.hFar
    hclose W.hDistant).2
  exact ⟨W.ΔE, W.Lnear, W.Lfar, W.hE, hnull, hfar⟩

/-- The nearer jitter reaches exactly back to zero, so the two orders touch.
The farther jitter stays short of `Δt`, so that window keeps a single order. -/
theorem order_window_splits (K : Constants) (Δt : Rat) (ht : 0 < Δt) :
    ∃ ΔE Lnear Lfar,
      ΔE * Δt = K.hbar / 2 ∧
      Δt - (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt = 0 ∧
      0 < Δt - (2 * K.G * ΔE / (K.c ^ 4 * Lfar)) * Δt := by
  let W := planckWitness K Δt ht
  have hnearShift : 2 * K.G * W.ΔE / (K.c ^ 4 * W.Lnear) = 1 := by
    rw [shift_eq_planck_ratio K W.ΔE Δt W.Lnear W.hE ht, W.hBoundary, Rat.div_def]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos))
  have hnear : Δt - (2 * K.G * W.ΔE / (K.c ^ 4 * W.Lnear)) * Δt = 0 := by
    rw [hnearShift, Rat.one_mul, Rat.sub_self]
  have hfarShift : 2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar) < 1 := by
    rw [shift_eq_planck_ratio K W.ΔE Δt W.Lfar W.hE ht]
    refine (Rat.div_lt_iff (Rat.mul_pos W.hFar ht)).mpr ?_
    rw [Rat.one_mul]
    exact W.hDistant
  have hfarJitter : (2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar)) * Δt < Δt := by
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hfarShift ht
  have hfar : 0 < Δt - (2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar)) * Δt :=
    (Rat.lt_iff_sub_pos _ _).mp hfarJitter
  exact ⟨W.ΔE, W.Lnear, W.Lfar, W.hE, hnear, hfar⟩

/-- Half the boundary radius makes the nearer window contain both orders.
The farther window stays positive and keeps a single order. -/
theorem order_reversal_splits (K : Constants) (Δt : Rat) (ht : 0 < Δt) :
    ∃ ΔE Lnear Lfar,
      ΔE * Δt = K.hbar / 2 ∧
      Δt - (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt < 0 ∧
      0 < Δt + (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt ∧
      0 < Δt - (2 * K.G * ΔE / (K.c ^ 4 * Lfar)) * Δt := by
  let W := planckWitness K Δt ht
  let Lnear : Rat := W.Lnear / 2
  have hden : Lnear * Δt = K.c * K.planckTimeSq / 2 := by
    change (W.Lnear / 2) * Δt = K.c * K.planckTimeSq / 2
    calc (W.Lnear / 2) * Δt
        = W.Lnear * (2 : Rat)⁻¹ * Δt := by rw [Rat.div_def]
      _ = W.Lnear * ((2 : Rat)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = W.Lnear * (Δt * (2 : Rat)⁻¹) := by rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = (W.Lnear * Δt) * (2 : Rat)⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = (K.c * K.planckTimeSq) * (2 : Rat)⁻¹ := by rw [W.hBoundary]
      _ = K.c * K.planckTimeSq / 2 := by rw [← Rat.div_def]
  have ha : K.c * K.planckTimeSq ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos)
  have hinv : (K.c * K.planckTimeSq / 2)⁻¹ = (2 : Rat) * (K.c * K.planckTimeSq)⁻¹ := by
    rw [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have hnearShift : 2 * K.G * W.ΔE / (K.c ^ 4 * Lnear) = 2 := by
    rw [shift_eq_planck_ratio K W.ΔE Δt Lnear W.hE ht, hden]
    calc K.c * K.planckTimeSq / (K.c * K.planckTimeSq / 2)
        = (K.c * K.planckTimeSq) * (K.c * K.planckTimeSq / 2)⁻¹ := by rw [Rat.div_def]
      _ = (K.c * K.planckTimeSq) * ((2 : Rat) * (K.c * K.planckTimeSq)⁻¹) := by rw [hinv]
      _ = ((K.c * K.planckTimeSq) * (2 : Rat)) * (K.c * K.planckTimeSq)⁻¹ :=
          (Rat.mul_assoc _ _ _).symm
      _ = ((2 : Rat) * (K.c * K.planckTimeSq)) * (K.c * K.planckTimeSq)⁻¹ := by
          rw [Rat.mul_comm (K.c * K.planckTimeSq)]
      _ = (2 : Rat) * ((K.c * K.planckTimeSq) * (K.c * K.planckTimeSq)⁻¹) := Rat.mul_assoc _ _ _
      _ = (2 : Rat) * 1 := by rw [Rat.mul_inv_cancel _ ha]
      _ = 2 := by rw [Rat.mul_one]
  have hjitter : (2 * K.G * W.ΔE / (K.c ^ 4 * Lnear)) * Δt = (2 : Rat) * Δt := by
    rw [hnearShift]
  have hltJitter : Δt < (2 : Rat) * Δt := by
    have hone : (1 : Rat) < 2 := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self 1)
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone ht
  have hneg : Δt - (2 * K.G * W.ΔE / (K.c ^ 4 * Lnear)) * Δt < 0 := by
    rw [hjitter]
    have heq : Δt - (2 : Rat) * Δt = -((2 : Rat) * Δt - Δt) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
  have hpos : 0 < Δt + (2 * K.G * W.ΔE / (K.c ^ 4 * Lnear)) * Δt := by
    rw [hjitter]
    have hpos2 : 0 < (2 : Rat) * Δt :=
      Rat.mul_pos (Rat.natCast_pos.mpr (Nat.succ_pos 1)) ht
    have hlt2 : (2 : Rat) * Δt < Δt + (2 : Rat) * Δt := by
      simpa [Rat.zero_add] using (Rat.add_lt_add_right (c := (2 : Rat) * Δt)).mpr ht
    have hne : (0 : Rat) ≠ Δt + (2 : Rat) * Δt := by
      intro h
      exact (Rat.not_lt.mpr (Rat.le_of_lt hpos2)) (by simpa [h] using hlt2)
    exact (Rat.lt_iff_le_and_ne).mpr
      ⟨Rat.le_trans (Rat.le_of_lt hpos2) (Rat.le_of_lt hlt2), hne⟩
  have hfarShift : 2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar) < 1 := by
    rw [shift_eq_planck_ratio K W.ΔE Δt W.Lfar W.hE ht]
    refine (Rat.div_lt_iff (Rat.mul_pos W.hFar ht)).mpr ?_
    rw [Rat.one_mul]
    exact W.hDistant
  have hfarJitter : (2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar)) * Δt < Δt := by
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hfarShift ht
  have hfar : 0 < Δt - (2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar)) * Δt :=
    (Rat.lt_iff_sub_pos _ _).mp hfarJitter
  exact ⟨W.ΔE, Lnear, W.Lfar, W.hE, hneg, hpos, hfar⟩

/-- The branch whose order window contains both signs is spacelike.
The branch whose window keeps one order is timelike. -/
theorem reversal_is_spacelike (K : Constants) (Δt : Rat) (ht : 0 < Δt) :
    ∃ ΔE Lnear Lfar,
      ΔE * Δt = K.hbar / 2 ∧
      Δt - (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt < 0 ∧
      0 < Δt + (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt ∧
      0 < g00 (2 * K.G * ΔE / (K.c ^ 4 * Lnear)) * Δt ^ 2 ∧
      0 < Δt - (2 * K.G * ΔE / (K.c ^ 4 * Lfar)) * Δt ∧
      g00 (2 * K.G * ΔE / (K.c ^ 4 * Lfar)) * Δt ^ 2 < 0 := by
  let W := planckWitness K Δt ht
  let Lnear : Rat := W.Lnear / 2
  have hden : Lnear * Δt = K.c * K.planckTimeSq / 2 := by
    change (W.Lnear / 2) * Δt = K.c * K.planckTimeSq / 2
    calc (W.Lnear / 2) * Δt
        = W.Lnear * (2 : Rat)⁻¹ * Δt := by rw [Rat.div_def]
      _ = W.Lnear * ((2 : Rat)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = W.Lnear * (Δt * (2 : Rat)⁻¹) := by rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = (W.Lnear * Δt) * (2 : Rat)⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = (K.c * K.planckTimeSq) * (2 : Rat)⁻¹ := by rw [W.hBoundary]
      _ = K.c * K.planckTimeSq / 2 := by rw [← Rat.div_def]
  have ha : K.c * K.planckTimeSq ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos)
  have hinv : (K.c * K.planckTimeSq / 2)⁻¹ = (2 : Rat) * (K.c * K.planckTimeSq)⁻¹ := by
    rw [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have hnearShift : 2 * K.G * W.ΔE / (K.c ^ 4 * Lnear) = 2 := by
    rw [shift_eq_planck_ratio K W.ΔE Δt Lnear W.hE ht, hden]
    calc K.c * K.planckTimeSq / (K.c * K.planckTimeSq / 2)
        = (K.c * K.planckTimeSq) * (K.c * K.planckTimeSq / 2)⁻¹ := by rw [Rat.div_def]
      _ = (K.c * K.planckTimeSq) * ((2 : Rat) * (K.c * K.planckTimeSq)⁻¹) := by rw [hinv]
      _ = ((K.c * K.planckTimeSq) * (2 : Rat)) * (K.c * K.planckTimeSq)⁻¹ :=
          (Rat.mul_assoc _ _ _).symm
      _ = ((2 : Rat) * (K.c * K.planckTimeSq)) * (K.c * K.planckTimeSq)⁻¹ := by
          rw [Rat.mul_comm (K.c * K.planckTimeSq)]
      _ = (2 : Rat) * ((K.c * K.planckTimeSq) * (K.c * K.planckTimeSq)⁻¹) := Rat.mul_assoc _ _ _
      _ = (2 : Rat) * 1 := by rw [Rat.mul_inv_cancel _ ha]
      _ = 2 := by rw [Rat.mul_one]
  have hjitter : (2 * K.G * W.ΔE / (K.c ^ 4 * Lnear)) * Δt = (2 : Rat) * Δt := by
    rw [hnearShift]
  have hltJitter : Δt < (2 : Rat) * Δt := by
    have hone : (1 : Rat) < 2 := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self 1)
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone ht
  have hneg : Δt - (2 * K.G * W.ΔE / (K.c ^ 4 * Lnear)) * Δt < 0 := by
    rw [hjitter]
    have heq : Δt - (2 : Rat) * Δt = -((2 : Rat) * Δt - Δt) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
  have hpos : 0 < Δt + (2 * K.G * W.ΔE / (K.c ^ 4 * Lnear)) * Δt := by
    rw [hjitter]
    have hpos2 : 0 < (2 : Rat) * Δt :=
      Rat.mul_pos (Rat.natCast_pos.mpr (Nat.succ_pos 1)) ht
    have hlt2 : (2 : Rat) * Δt < Δt + (2 : Rat) * Δt := by
      simpa [Rat.zero_add] using (Rat.add_lt_add_right (c := (2 : Rat) * Δt)).mpr ht
    have hne : (0 : Rat) ≠ Δt + (2 : Rat) * Δt := by
      intro h
      exact (Rat.not_lt.mpr (Rat.le_of_lt hpos2)) (by simpa [h] using hlt2)
    exact (Rat.lt_iff_le_and_ne).mpr
      ⟨Rat.le_trans (Rat.le_of_lt hpos2) (Rat.le_of_lt hlt2), hne⟩
  have hnearSpace : 0 < g00 (2 * K.G * W.ΔE / (K.c ^ 4 * Lnear)) * Δt ^ 2 := by
    have hone : (1 : Rat) < 2 := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self 1)
    have hsub : (1 : Rat) - 2 < 0 := by
      have heq : (1 : Rat) - 2 = -((2 : Rat) - 1) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq, ← Rat.neg_zero]
      exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hone)
    have hg : 0 < g00 (2 * K.G * W.ΔE / (K.c ^ 4 * Lnear)) := by
      unfold g00
      rw [hnearShift, ← Rat.neg_zero]
      exact Rat.neg_lt_neg hsub
    exact Rat.mul_pos hg (Rat.pow_pos ht)
  have hfarShift : 2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar) < 1 := by
    rw [shift_eq_planck_ratio K W.ΔE Δt W.Lfar W.hE ht]
    refine (Rat.div_lt_iff (Rat.mul_pos W.hFar ht)).mpr ?_
    rw [Rat.one_mul]
    exact W.hDistant
  have hfarJitter : (2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar)) * Δt < Δt := by
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hfarShift ht
  have hfar : 0 < Δt - (2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar)) * Δt :=
    (Rat.lt_iff_sub_pos _ _).mp hfarJitter
  have hfarTime : g00 (2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar)) * Δt ^ 2 < 0 := by
    have hg : g00 (2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar)) < 0 := by
      unfold g00
      have hpos1 : 0 < 1 - 2 * K.G * W.ΔE / (K.c ^ 4 * W.Lfar) :=
        (Rat.lt_iff_sub_pos _ _).mp hfarShift
      simpa [Rat.neg_zero] using Rat.neg_lt_neg hpos1
    simpa [Rat.zero_mul] using Rat.mul_lt_mul_of_pos_right hg (Rat.pow_pos ht)
  exact ⟨W.ΔE, Lnear, W.Lfar, W.hE, hneg, hpos, hnearSpace, hfar, hfarTime⟩

/-- Above the Planck time, the Mandelstam energy packed into half the
null-boundary radius is still a legal timing, and its order window crosses zero. -/
theorem tight_timing_reverses_above_planck (K : Constants) (Δt : Rat)
    (hΔ : 0 < Δt) (h : K.planckTimeSq < Δt ^ 2) :
    ∃ T : Timing K, T.Δt = Δt ∧
      0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧
      T.Δt - T.timeJitter K < 0 := by
  have lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
    have hne : a ≠ c := by
      intro heq
      exact (Rat.not_lt.mpr hbc) (by simpa [heq] using hab)
    exact (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hab) hbc, hne⟩
  have hdt : Δt ≠ 0 := Rat.ne_of_gt hΔ
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  let ΔE : Rat := K.hbar / (2 * Δt)
  let L : Rat := K.c * K.planckTimeSq / (2 * Δt)
  have hEpos : 0 < ΔE := by
    change 0 < K.hbar / (2 * Δt)
    rw [Rat.div_def]
    exact Rat.mul_pos K.hbar_pos (Rat.inv_pos.mpr (Rat.mul_pos htwo hΔ))
  have hLpos : 0 < L := by
    change 0 < K.c * K.planckTimeSq / (2 * Δt)
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos K.c_pos K.planckTimeSq_pos)
      (Rat.inv_pos.mpr (Rat.mul_pos htwo hΔ))
  have hEeq : ΔE * Δt = K.hbar / 2 := by
    change (K.hbar / (2 * Δt)) * Δt = K.hbar / 2
    calc (K.hbar / (2 * Δt)) * Δt
        = K.hbar * (2 * Δt)⁻¹ * Δt := by rw [Rat.div_def]
      _ = K.hbar * ((2 * Δt)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = K.hbar * ((Δt⁻¹ * (2 : Rat)⁻¹) * Δt) := by rw [Rat.inv_mul_rev]
      _ = K.hbar * (Δt⁻¹ * ((2 : Rat)⁻¹ * Δt)) := by rw [Rat.mul_assoc]
      _ = K.hbar * (Δt⁻¹ * (Δt * (2 : Rat)⁻¹)) := by rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = K.hbar * ((Δt⁻¹ * Δt) * (2 : Rat)⁻¹) := by
          rw [← Rat.mul_assoc Δt⁻¹ Δt ((2 : Rat)⁻¹)]
      _ = K.hbar * (1 * (2 : Rat)⁻¹) := by rw [Rat.inv_mul_cancel Δt hdt]
      _ = K.hbar * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = K.hbar / 2 := by rw [← Rat.div_def]
  have hsq : 0 < Δt ^ 2 := Rat.pow_pos hΔ
  have hone : (1 : Rat) < 2 := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self 1)
  have htwoSq : Δt ^ 2 < (2 : Rat) * Δt ^ 2 := by
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone hsq
  have hplanck : K.planckTimeSq < (2 : Rat) * Δt ^ 2 :=
    lt_of_lt_of_le h (Rat.le_of_lt htwoSq)
  have hfrac : K.planckTimeSq / (2 * Δt) ≤ Δt := by
    refine (Rat.div_le_iff (Rat.mul_pos htwo hΔ)).mpr ?_
    have heq : Δt * (2 * Δt) = (2 : Rat) * Δt ^ 2 := by
      calc Δt * (2 * Δt)
          = (Δt * 2) * Δt := (Rat.mul_assoc _ _ _).symm
        _ = (2 * Δt) * Δt := by rw [Rat.mul_comm Δt (2 : Rat)]
        _ = 2 * (Δt * Δt) := Rat.mul_assoc _ _ _
        _ = 2 * Δt ^ 2 := by rw [← Rat.sq]
    rw [heq]
    exact Rat.le_of_lt hplanck
  have hloc : L ≤ K.c * Δt := by
    change K.c * K.planckTimeSq / (2 * Δt) ≤ K.c * Δt
    have heq : K.c * K.planckTimeSq / (2 * Δt)
        = K.c * (K.planckTimeSq / (2 * Δt)) := by
      calc K.c * K.planckTimeSq / (2 * Δt)
          = (K.c * K.planckTimeSq) * (2 * Δt)⁻¹ := by rw [Rat.div_def]
        _ = K.c * (K.planckTimeSq * (2 * Δt)⁻¹) := Rat.mul_assoc _ _ _
        _ = K.c * (K.planckTimeSq / (2 * Δt)) := by rw [← Rat.div_def]
    rw [heq]
    exact Rat.mul_le_mul_of_nonneg_left hfrac (Rat.le_of_lt K.c_pos)
  have hden : L * Δt = K.c * K.planckTimeSq / 2 := by
    change (K.c * K.planckTimeSq / (2 * Δt)) * Δt = K.c * K.planckTimeSq / 2
    calc (K.c * K.planckTimeSq / (2 * Δt)) * Δt
        = (K.c * K.planckTimeSq) * (2 * Δt)⁻¹ * Δt := by rw [Rat.div_def]
      _ = (K.c * K.planckTimeSq) * ((2 * Δt)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = (K.c * K.planckTimeSq) * ((Δt⁻¹ * (2 : Rat)⁻¹) * Δt) := by rw [Rat.inv_mul_rev]
      _ = (K.c * K.planckTimeSq) * (Δt⁻¹ * ((2 : Rat)⁻¹ * Δt)) := by
          rw [Rat.mul_assoc Δt⁻¹ ((2 : Rat)⁻¹) Δt]
      _ = (K.c * K.planckTimeSq) * (Δt⁻¹ * (Δt * (2 : Rat)⁻¹)) := by
          rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = (K.c * K.planckTimeSq) * ((Δt⁻¹ * Δt) * (2 : Rat)⁻¹) := by
          rw [← Rat.mul_assoc Δt⁻¹ Δt ((2 : Rat)⁻¹)]
      _ = (K.c * K.planckTimeSq) * (1 * (2 : Rat)⁻¹) := by rw [Rat.inv_mul_cancel Δt hdt]
      _ = (K.c * K.planckTimeSq) * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = K.c * K.planckTimeSq / 2 := by rw [← Rat.div_def]
  have ha : K.c * K.planckTimeSq ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos)
  have hinv : (K.c * K.planckTimeSq / 2)⁻¹ = (2 : Rat) * (K.c * K.planckTimeSq)⁻¹ := by
    rw [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have hraw : 2 * K.G * ΔE / (K.c ^ 4 * L) = 2 := by
    rw [shift_eq_planck_ratio K ΔE Δt L hEeq hΔ, hden]
    calc K.c * K.planckTimeSq / (K.c * K.planckTimeSq / 2)
        = (K.c * K.planckTimeSq) * (K.c * K.planckTimeSq / 2)⁻¹ := by rw [Rat.div_def]
      _ = (K.c * K.planckTimeSq) * ((2 : Rat) * (K.c * K.planckTimeSq)⁻¹) := by rw [hinv]
      _ = ((K.c * K.planckTimeSq) * (2 : Rat)) * (K.c * K.planckTimeSq)⁻¹ :=
          (Rat.mul_assoc _ _ _).symm
      _ = ((2 : Rat) * (K.c * K.planckTimeSq)) * (K.c * K.planckTimeSq)⁻¹ := by
          rw [Rat.mul_comm (K.c * K.planckTimeSq)]
      _ = (2 : Rat) * ((K.c * K.planckTimeSq) * (K.c * K.planckTimeSq)⁻¹) := Rat.mul_assoc _ _ _
      _ = (2 : Rat) * 1 := by rw [Rat.mul_inv_cancel _ ha]
      _ = 2 := by rw [Rat.mul_one]
  let T : Timing K := {
    Δt := Δt
    ΔE := ΔE
    L := L
    Δt_pos := hΔ
    ΔE_pos := hEpos
    L_pos := hLpos
    mandelstam_tamm := by
      rw [hEeq]
      exact Rat.le_refl
    localization := hloc
  }
  have hshift : T.metricShift K = 2 := by
    unfold metricShift
    exact hraw
  have hspace : 0 < g00 (T.metricShift K) * T.Δt ^ 2 := by
    have hsub : (1 : Rat) - 2 < 0 := by
      have heq : (1 : Rat) - 2 = -((2 : Rat) - 1) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq, ← Rat.neg_zero]
      exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hone)
    have hg : 0 < g00 (T.metricShift K) := by
      unfold g00
      rw [hshift, ← Rat.neg_zero]
      exact Rat.neg_lt_neg hsub
    exact Rat.mul_pos hg (Rat.pow_pos hΔ)
  have hrev : T.Δt - T.timeJitter K < 0 := by
    unfold timeJitter
    rw [hshift]
    have hltJitter : Δt < (2 : Rat) * Δt := by
      simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone hΔ
    have heq : Δt - (2 : Rat) * Δt = -((2 : Rat) * Δt - Δt) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
  exact ⟨T, rfl, hspace, hrev⟩

/-- Above the Planck time one Mandelstam energy is a legal timing at two radii.
Spread over one light-travel distance it stays timelike with one order. Packed
into half the null-boundary radius, the separation is spacelike and the window
crosses zero. -/
theorem orders_split_above_planck (K : Constants) (Δt : Rat)
    (hΔ : 0 < Δt) (h : K.planckTimeSq < Δt ^ 2) :
    ∃ Tspread Ttight : Timing K,
      Tspread.Δt = Δt ∧ Ttight.Δt = Δt ∧
      Tspread.ΔE = Ttight.ΔE ∧
      g00 (Tspread.metricShift K) * Tspread.Δt ^ 2 < 0 ∧
      0 < Tspread.Δt - Tspread.timeJitter K ∧
      0 < g00 (Ttight.metricShift K) * Ttight.Δt ^ 2 ∧
      Ttight.Δt - Ttight.timeJitter K < 0 := by
  have lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
    have hne : a ≠ c := by
      intro heq
      exact (Rat.not_lt.mpr hbc) (by simpa [heq] using hab)
    exact (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hab) hbc, hne⟩
  have hdt : Δt ≠ 0 := Rat.ne_of_gt hΔ
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  let ΔE : Rat := K.hbar / (2 * Δt)
  have hEpos : 0 < ΔE := by
    change 0 < K.hbar / (2 * Δt)
    rw [Rat.div_def]
    exact Rat.mul_pos K.hbar_pos (Rat.inv_pos.mpr (Rat.mul_pos htwo hΔ))
  have hEeq : ΔE * Δt = K.hbar / 2 := by
    change (K.hbar / (2 * Δt)) * Δt = K.hbar / 2
    calc (K.hbar / (2 * Δt)) * Δt
        = K.hbar * (2 * Δt)⁻¹ * Δt := by rw [Rat.div_def]
      _ = K.hbar * ((2 * Δt)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = K.hbar * ((Δt⁻¹ * (2 : Rat)⁻¹) * Δt) := by rw [Rat.inv_mul_rev]
      _ = K.hbar * (Δt⁻¹ * ((2 : Rat)⁻¹ * Δt)) := by rw [Rat.mul_assoc]
      _ = K.hbar * (Δt⁻¹ * (Δt * (2 : Rat)⁻¹)) := by rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = K.hbar * ((Δt⁻¹ * Δt) * (2 : Rat)⁻¹) := by
          rw [← Rat.mul_assoc Δt⁻¹ Δt ((2 : Rat)⁻¹)]
      _ = K.hbar * (1 * (2 : Rat)⁻¹) := by rw [Rat.inv_mul_cancel Δt hdt]
      _ = K.hbar * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = K.hbar / 2 := by rw [← Rat.div_def]
  let Tspread : Timing K := {
    Δt := Δt
    ΔE := ΔE
    L := K.c * Δt
    Δt_pos := hΔ
    ΔE_pos := hEpos
    L_pos := Rat.mul_pos K.c_pos hΔ
    mandelstam_tamm := by
      rw [hEeq]
      exact Rat.le_refl
    localization := Rat.le_refl
  }
  have hshiftSpread := metricShift_eq_of_saturated K Tspread hEeq rfl
  have hltSpread : Tspread.metricShift K < 1 := by
    rw [hshiftSpread]
    refine (Rat.div_lt_iff (Rat.pow_pos hΔ)).mpr ?_
    rw [Rat.one_mul]
    exact h
  have hinterval : g00 (Tspread.metricShift K) * Tspread.Δt ^ 2 < 0 := by
    have hg : g00 (Tspread.metricShift K) < 0 := by
      unfold g00
      have hpos1 : 0 < 1 - Tspread.metricShift K := (Rat.lt_iff_sub_pos _ _).mp hltSpread
      simpa [Rat.neg_zero] using Rat.neg_lt_neg hpos1
    simpa [Rat.zero_mul] using Rat.mul_lt_mul_of_pos_right hg (Rat.pow_pos hΔ)
  have hwindow : 0 < Tspread.Δt - Tspread.timeJitter K := by
    unfold timeJitter
    have hjitter : Tspread.metricShift K * Tspread.Δt < Tspread.Δt := by
      simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hltSpread hΔ
    exact (Rat.lt_iff_sub_pos _ _).mp hjitter
  let L : Rat := K.c * K.planckTimeSq / (2 * Δt)
  have hLpos : 0 < L := by
    change 0 < K.c * K.planckTimeSq / (2 * Δt)
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos K.c_pos K.planckTimeSq_pos)
      (Rat.inv_pos.mpr (Rat.mul_pos htwo hΔ))
  have hsq : 0 < Δt ^ 2 := Rat.pow_pos hΔ
  have hone : (1 : Rat) < 2 := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self 1)
  have htwoSq : Δt ^ 2 < (2 : Rat) * Δt ^ 2 := by
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone hsq
  have hplanck : K.planckTimeSq < (2 : Rat) * Δt ^ 2 :=
    lt_of_lt_of_le h (Rat.le_of_lt htwoSq)
  have hfrac : K.planckTimeSq / (2 * Δt) ≤ Δt := by
    refine (Rat.div_le_iff (Rat.mul_pos htwo hΔ)).mpr ?_
    have heq : Δt * (2 * Δt) = (2 : Rat) * Δt ^ 2 := by
      calc Δt * (2 * Δt)
          = (Δt * 2) * Δt := (Rat.mul_assoc _ _ _).symm
        _ = (2 * Δt) * Δt := by rw [Rat.mul_comm Δt (2 : Rat)]
        _ = 2 * (Δt * Δt) := Rat.mul_assoc _ _ _
        _ = 2 * Δt ^ 2 := by rw [← Rat.sq]
    rw [heq]
    exact Rat.le_of_lt hplanck
  have hloc : L ≤ K.c * Δt := by
    change K.c * K.planckTimeSq / (2 * Δt) ≤ K.c * Δt
    have heq : K.c * K.planckTimeSq / (2 * Δt)
        = K.c * (K.planckTimeSq / (2 * Δt)) := by
      calc K.c * K.planckTimeSq / (2 * Δt)
          = (K.c * K.planckTimeSq) * (2 * Δt)⁻¹ := by rw [Rat.div_def]
        _ = K.c * (K.planckTimeSq * (2 * Δt)⁻¹) := Rat.mul_assoc _ _ _
        _ = K.c * (K.planckTimeSq / (2 * Δt)) := by rw [← Rat.div_def]
    rw [heq]
    exact Rat.mul_le_mul_of_nonneg_left hfrac (Rat.le_of_lt K.c_pos)
  have hden : L * Δt = K.c * K.planckTimeSq / 2 := by
    change (K.c * K.planckTimeSq / (2 * Δt)) * Δt = K.c * K.planckTimeSq / 2
    calc (K.c * K.planckTimeSq / (2 * Δt)) * Δt
        = (K.c * K.planckTimeSq) * (2 * Δt)⁻¹ * Δt := by rw [Rat.div_def]
      _ = (K.c * K.planckTimeSq) * ((2 * Δt)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = (K.c * K.planckTimeSq) * ((Δt⁻¹ * (2 : Rat)⁻¹) * Δt) := by rw [Rat.inv_mul_rev]
      _ = (K.c * K.planckTimeSq) * (Δt⁻¹ * ((2 : Rat)⁻¹ * Δt)) := by
          rw [Rat.mul_assoc Δt⁻¹ ((2 : Rat)⁻¹) Δt]
      _ = (K.c * K.planckTimeSq) * (Δt⁻¹ * (Δt * (2 : Rat)⁻¹)) := by
          rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = (K.c * K.planckTimeSq) * ((Δt⁻¹ * Δt) * (2 : Rat)⁻¹) := by
          rw [← Rat.mul_assoc Δt⁻¹ Δt ((2 : Rat)⁻¹)]
      _ = (K.c * K.planckTimeSq) * (1 * (2 : Rat)⁻¹) := by rw [Rat.inv_mul_cancel Δt hdt]
      _ = (K.c * K.planckTimeSq) * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = K.c * K.planckTimeSq / 2 := by rw [← Rat.div_def]
  have ha : K.c * K.planckTimeSq ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos)
  have hinv : (K.c * K.planckTimeSq / 2)⁻¹ = (2 : Rat) * (K.c * K.planckTimeSq)⁻¹ := by
    rw [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have hraw : 2 * K.G * ΔE / (K.c ^ 4 * L) = 2 := by
    rw [shift_eq_planck_ratio K ΔE Δt L hEeq hΔ, hden]
    calc K.c * K.planckTimeSq / (K.c * K.planckTimeSq / 2)
        = (K.c * K.planckTimeSq) * (K.c * K.planckTimeSq / 2)⁻¹ := by rw [Rat.div_def]
      _ = (K.c * K.planckTimeSq) * ((2 : Rat) * (K.c * K.planckTimeSq)⁻¹) := by rw [hinv]
      _ = ((K.c * K.planckTimeSq) * (2 : Rat)) * (K.c * K.planckTimeSq)⁻¹ :=
          (Rat.mul_assoc _ _ _).symm
      _ = ((2 : Rat) * (K.c * K.planckTimeSq)) * (K.c * K.planckTimeSq)⁻¹ := by
          rw [Rat.mul_comm (K.c * K.planckTimeSq)]
      _ = (2 : Rat) * ((K.c * K.planckTimeSq) * (K.c * K.planckTimeSq)⁻¹) := Rat.mul_assoc _ _ _
      _ = (2 : Rat) * 1 := by rw [Rat.mul_inv_cancel _ ha]
      _ = 2 := by rw [Rat.mul_one]
  let Ttight : Timing K := {
    Δt := Δt
    ΔE := ΔE
    L := L
    Δt_pos := hΔ
    ΔE_pos := hEpos
    L_pos := hLpos
    mandelstam_tamm := by
      rw [hEeq]
      exact Rat.le_refl
    localization := hloc
  }
  have hshiftTight : Ttight.metricShift K = 2 := by
    unfold metricShift
    exact hraw
  have hspace : 0 < g00 (Ttight.metricShift K) * Ttight.Δt ^ 2 := by
    have hsub : (1 : Rat) - 2 < 0 := by
      have heq : (1 : Rat) - 2 = -((2 : Rat) - 1) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq, ← Rat.neg_zero]
      exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hone)
    have hg : 0 < g00 (Ttight.metricShift K) := by
      unfold g00
      rw [hshiftTight, ← Rat.neg_zero]
      exact Rat.neg_lt_neg hsub
    exact Rat.mul_pos hg (Rat.pow_pos hΔ)
  have hrev : Ttight.Δt - Ttight.timeJitter K < 0 := by
    unfold timeJitter
    rw [hshiftTight]
    have hltJitter : Δt < (2 : Rat) * Δt := by
      simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone hΔ
    have heq : Δt - (2 : Rat) * Δt = -((2 : Rat) * Δt - Δt) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
  exact ⟨Tspread, Ttight, rfl, rfl, rfl, hinterval, hwindow, hspace, hrev⟩

/-- Above the Planck time the Mandelstam energy localized on the null boundary
is a legal timing: the separation is null and the jitter window touches zero. -/
theorem null_timing_above_planck (K : Constants) (Δt : Rat)
    (hΔ : 0 < Δt) (h : K.planckTimeSq < Δt ^ 2) :
    ∃ T : Timing K, T.Δt = Δt ∧
      g00 (T.metricShift K) * T.Δt ^ 2 = 0 ∧
      T.Δt - T.timeJitter K = 0 := by
  have hdt : Δt ≠ 0 := Rat.ne_of_gt hΔ
  let ΔE : Rat := K.hbar / (2 * Δt)
  let L : Rat := K.c * K.planckTimeSq / Δt
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  have hEpos : 0 < ΔE := by
    change 0 < K.hbar / (2 * Δt)
    rw [Rat.div_def]
    exact Rat.mul_pos K.hbar_pos (Rat.inv_pos.mpr (Rat.mul_pos htwo hΔ))
  have hLpos : 0 < L := by
    change 0 < K.c * K.planckTimeSq / Δt
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos K.c_pos K.planckTimeSq_pos) (Rat.inv_pos.mpr hΔ)
  have hEeq : ΔE * Δt = K.hbar / 2 := by
    change (K.hbar / (2 * Δt)) * Δt = K.hbar / 2
    calc (K.hbar / (2 * Δt)) * Δt
        = K.hbar * (2 * Δt)⁻¹ * Δt := by rw [Rat.div_def]
      _ = K.hbar * ((2 * Δt)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = K.hbar * ((Δt⁻¹ * (2 : Rat)⁻¹) * Δt) := by rw [Rat.inv_mul_rev]
      _ = K.hbar * (Δt⁻¹ * ((2 : Rat)⁻¹ * Δt)) := by rw [Rat.mul_assoc]
      _ = K.hbar * (Δt⁻¹ * (Δt * (2 : Rat)⁻¹)) := by rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = K.hbar * ((Δt⁻¹ * Δt) * (2 : Rat)⁻¹) := by
          rw [← Rat.mul_assoc Δt⁻¹ Δt ((2 : Rat)⁻¹)]
      _ = K.hbar * (1 * (2 : Rat)⁻¹) := by rw [Rat.inv_mul_cancel Δt hdt]
      _ = K.hbar * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = K.hbar / 2 := by rw [← Rat.div_def]
  have hfrac : K.planckTimeSq / Δt ≤ Δt := by
    refine (Rat.div_le_iff hΔ).mpr ?_
    rw [← Rat.sq]
    exact Rat.le_of_lt h
  have hloc : L ≤ K.c * Δt := by
    change K.c * K.planckTimeSq / Δt ≤ K.c * Δt
    have heq : K.c * K.planckTimeSq / Δt = K.c * (K.planckTimeSq / Δt) := by
      calc K.c * K.planckTimeSq / Δt
          = (K.c * K.planckTimeSq) * Δt⁻¹ := by rw [Rat.div_def]
        _ = K.c * (K.planckTimeSq * Δt⁻¹) := Rat.mul_assoc _ _ _
        _ = K.c * (K.planckTimeSq / Δt) := by rw [← Rat.div_def]
    rw [heq]
    exact Rat.mul_le_mul_of_nonneg_left hfrac (Rat.le_of_lt K.c_pos)
  have hboundary : L * Δt = K.c * K.planckTimeSq := by
    change (K.c * K.planckTimeSq / Δt) * Δt = K.c * K.planckTimeSq
    exact Rat.div_mul_cancel hdt
  let T : Timing K := {
    Δt := Δt
    ΔE := ΔE
    L := L
    Δt_pos := hΔ
    ΔE_pos := hEpos
    L_pos := hLpos
    mandelstam_tamm := by
      rw [hEeq]
      exact Rat.le_refl
    localization := hloc
  }
  have hshift : T.metricShift K = 1 := by
    unfold metricShift
    rw [shift_eq_planck_ratio K ΔE Δt L hEeq hΔ, hboundary, Rat.div_def]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos))
  have hnull : g00 (T.metricShift K) * T.Δt ^ 2 = 0 := by
    rw [hshift]
    unfold g00
    rw [Rat.sub_self, Rat.neg_zero, Rat.zero_mul]
  have htouch : T.Δt - T.timeJitter K = 0 := by
    unfold timeJitter
    rw [hshift, Rat.one_mul, Rat.sub_self]
  exact ⟨T, rfl, hnull, htouch⟩

/-- Above the Planck time one Mandelstam energy is a legal timing at three
ordered radii. The tight radius is spacelike and its window crosses zero, the
middle radius is null and its window touches zero, and the spread radius is
timelike and its window stays positive. -/
theorem orders_trichotomy_above_planck (K : Constants) (Δt : Rat)
    (hΔ : 0 < Δt) (h : K.planckTimeSq < Δt ^ 2) :
    ∃ Tspread Tnull Ttight : Timing K,
      Tspread.Δt = Δt ∧ Tnull.Δt = Δt ∧ Ttight.Δt = Δt ∧
      Tspread.ΔE = Tnull.ΔE ∧ Tnull.ΔE = Ttight.ΔE ∧
      Ttight.L < Tnull.L ∧ Tnull.L < Tspread.L ∧
      g00 (Tspread.metricShift K) * Tspread.Δt ^ 2 < 0 ∧
      0 < Tspread.Δt - Tspread.timeJitter K ∧
      g00 (Tnull.metricShift K) * Tnull.Δt ^ 2 = 0 ∧
      Tnull.Δt - Tnull.timeJitter K = 0 ∧
      0 < g00 (Ttight.metricShift K) * Ttight.Δt ^ 2 ∧
      Ttight.Δt - Ttight.timeJitter K < 0 := by
  have lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
    have hne : a ≠ c := by
      intro heq
      exact (Rat.not_lt.mpr hbc) (by simpa [heq] using hab)
    exact (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hab) hbc, hne⟩
  have hdt : Δt ≠ 0 := Rat.ne_of_gt hΔ
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  have hone : (1 : Rat) < 2 := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self 1)
  let ΔE : Rat := K.hbar / (2 * Δt)
  have hEpos : 0 < ΔE := by
    change 0 < K.hbar / (2 * Δt)
    rw [Rat.div_def]
    exact Rat.mul_pos K.hbar_pos (Rat.inv_pos.mpr (Rat.mul_pos htwo hΔ))
  have hEeq : ΔE * Δt = K.hbar / 2 := by
    change (K.hbar / (2 * Δt)) * Δt = K.hbar / 2
    calc (K.hbar / (2 * Δt)) * Δt
        = K.hbar * (2 * Δt)⁻¹ * Δt := by rw [Rat.div_def]
      _ = K.hbar * ((2 * Δt)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = K.hbar * ((Δt⁻¹ * (2 : Rat)⁻¹) * Δt) := by rw [Rat.inv_mul_rev]
      _ = K.hbar * (Δt⁻¹ * ((2 : Rat)⁻¹ * Δt)) := by rw [Rat.mul_assoc]
      _ = K.hbar * (Δt⁻¹ * (Δt * (2 : Rat)⁻¹)) := by rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = K.hbar * ((Δt⁻¹ * Δt) * (2 : Rat)⁻¹) := by
          rw [← Rat.mul_assoc Δt⁻¹ Δt ((2 : Rat)⁻¹)]
      _ = K.hbar * (1 * (2 : Rat)⁻¹) := by rw [Rat.inv_mul_cancel Δt hdt]
      _ = K.hbar * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = K.hbar / 2 := by rw [← Rat.div_def]
  let Tspread : Timing K := {
    Δt := Δt
    ΔE := ΔE
    L := K.c * Δt
    Δt_pos := hΔ
    ΔE_pos := hEpos
    L_pos := Rat.mul_pos K.c_pos hΔ
    mandelstam_tamm := by
      rw [hEeq]
      exact Rat.le_refl
    localization := Rat.le_refl
  }
  have hshiftSpread := metricShift_eq_of_saturated K Tspread hEeq rfl
  have hltSpread : Tspread.metricShift K < 1 := by
    rw [hshiftSpread]
    refine (Rat.div_lt_iff (Rat.pow_pos hΔ)).mpr ?_
    rw [Rat.one_mul]
    exact h
  have hinterval : g00 (Tspread.metricShift K) * Tspread.Δt ^ 2 < 0 := by
    have hg : g00 (Tspread.metricShift K) < 0 := by
      unfold g00
      have hpos1 : 0 < 1 - Tspread.metricShift K := (Rat.lt_iff_sub_pos _ _).mp hltSpread
      simpa [Rat.neg_zero] using Rat.neg_lt_neg hpos1
    simpa [Rat.zero_mul] using Rat.mul_lt_mul_of_pos_right hg (Rat.pow_pos hΔ)
  have hwindow : 0 < Tspread.Δt - Tspread.timeJitter K := by
    unfold timeJitter
    have hjitter : Tspread.metricShift K * Tspread.Δt < Tspread.Δt := by
      simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hltSpread hΔ
    exact (Rat.lt_iff_sub_pos _ _).mp hjitter
  let Lnull : Rat := K.c * K.planckTimeSq / Δt
  have hLposNull : 0 < Lnull := by
    change 0 < K.c * K.planckTimeSq / Δt
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos K.c_pos K.planckTimeSq_pos) (Rat.inv_pos.mpr hΔ)
  have hfracNull : K.planckTimeSq / Δt ≤ Δt := by
    refine (Rat.div_le_iff hΔ).mpr ?_
    rw [← Rat.sq]
    exact Rat.le_of_lt h
  have hlocNull : Lnull ≤ K.c * Δt := by
    change K.c * K.planckTimeSq / Δt ≤ K.c * Δt
    have heq : K.c * K.planckTimeSq / Δt = K.c * (K.planckTimeSq / Δt) := by
      calc K.c * K.planckTimeSq / Δt
          = (K.c * K.planckTimeSq) * Δt⁻¹ := by rw [Rat.div_def]
        _ = K.c * (K.planckTimeSq * Δt⁻¹) := Rat.mul_assoc _ _ _
        _ = K.c * (K.planckTimeSq / Δt) := by rw [← Rat.div_def]
    rw [heq]
    exact Rat.mul_le_mul_of_nonneg_left hfracNull (Rat.le_of_lt K.c_pos)
  have hboundary : Lnull * Δt = K.c * K.planckTimeSq := by
    change (K.c * K.planckTimeSq / Δt) * Δt = K.c * K.planckTimeSq
    exact Rat.div_mul_cancel hdt
  let Tnull : Timing K := {
    Δt := Δt
    ΔE := ΔE
    L := Lnull
    Δt_pos := hΔ
    ΔE_pos := hEpos
    L_pos := hLposNull
    mandelstam_tamm := by
      rw [hEeq]
      exact Rat.le_refl
    localization := hlocNull
  }
  have hshiftNull : Tnull.metricShift K = 1 := by
    unfold metricShift
    rw [shift_eq_planck_ratio K ΔE Δt Lnull hEeq hΔ, hboundary, Rat.div_def]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos))
  have hnull : g00 (Tnull.metricShift K) * Tnull.Δt ^ 2 = 0 := by
    rw [hshiftNull]
    unfold g00
    rw [Rat.sub_self, Rat.neg_zero, Rat.zero_mul]
  have htouch : Tnull.Δt - Tnull.timeJitter K = 0 := by
    unfold timeJitter
    rw [hshiftNull, Rat.one_mul, Rat.sub_self]
  let Ltight : Rat := K.c * K.planckTimeSq / (2 * Δt)
  have hLposTight : 0 < Ltight := by
    change 0 < K.c * K.planckTimeSq / (2 * Δt)
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos K.c_pos K.planckTimeSq_pos)
      (Rat.inv_pos.mpr (Rat.mul_pos htwo hΔ))
  have hsq : 0 < Δt ^ 2 := Rat.pow_pos hΔ
  have htwoSq : Δt ^ 2 < (2 : Rat) * Δt ^ 2 := by
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone hsq
  have hplanck : K.planckTimeSq < (2 : Rat) * Δt ^ 2 :=
    lt_of_lt_of_le h (Rat.le_of_lt htwoSq)
  have hfracTight : K.planckTimeSq / (2 * Δt) ≤ Δt := by
    refine (Rat.div_le_iff (Rat.mul_pos htwo hΔ)).mpr ?_
    have heq : Δt * (2 * Δt) = (2 : Rat) * Δt ^ 2 := by
      calc Δt * (2 * Δt)
          = (Δt * 2) * Δt := (Rat.mul_assoc _ _ _).symm
        _ = (2 * Δt) * Δt := by rw [Rat.mul_comm Δt (2 : Rat)]
        _ = 2 * (Δt * Δt) := Rat.mul_assoc _ _ _
        _ = 2 * Δt ^ 2 := by rw [← Rat.sq]
    rw [heq]
    exact Rat.le_of_lt hplanck
  have hlocTight : Ltight ≤ K.c * Δt := by
    change K.c * K.planckTimeSq / (2 * Δt) ≤ K.c * Δt
    have heq : K.c * K.planckTimeSq / (2 * Δt)
        = K.c * (K.planckTimeSq / (2 * Δt)) := by
      calc K.c * K.planckTimeSq / (2 * Δt)
          = (K.c * K.planckTimeSq) * (2 * Δt)⁻¹ := by rw [Rat.div_def]
        _ = K.c * (K.planckTimeSq * (2 * Δt)⁻¹) := Rat.mul_assoc _ _ _
        _ = K.c * (K.planckTimeSq / (2 * Δt)) := by rw [← Rat.div_def]
    rw [heq]
    exact Rat.mul_le_mul_of_nonneg_left hfracTight (Rat.le_of_lt K.c_pos)
  have hden : Ltight * Δt = K.c * K.planckTimeSq / 2 := by
    change (K.c * K.planckTimeSq / (2 * Δt)) * Δt = K.c * K.planckTimeSq / 2
    calc (K.c * K.planckTimeSq / (2 * Δt)) * Δt
        = (K.c * K.planckTimeSq) * (2 * Δt)⁻¹ * Δt := by rw [Rat.div_def]
      _ = (K.c * K.planckTimeSq) * ((2 * Δt)⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = (K.c * K.planckTimeSq) * ((Δt⁻¹ * (2 : Rat)⁻¹) * Δt) := by rw [Rat.inv_mul_rev]
      _ = (K.c * K.planckTimeSq) * (Δt⁻¹ * ((2 : Rat)⁻¹ * Δt)) := by
          rw [Rat.mul_assoc Δt⁻¹ ((2 : Rat)⁻¹) Δt]
      _ = (K.c * K.planckTimeSq) * (Δt⁻¹ * (Δt * (2 : Rat)⁻¹)) := by
          rw [Rat.mul_comm ((2 : Rat)⁻¹) Δt]
      _ = (K.c * K.planckTimeSq) * ((Δt⁻¹ * Δt) * (2 : Rat)⁻¹) := by
          rw [← Rat.mul_assoc Δt⁻¹ Δt ((2 : Rat)⁻¹)]
      _ = (K.c * K.planckTimeSq) * (1 * (2 : Rat)⁻¹) := by rw [Rat.inv_mul_cancel Δt hdt]
      _ = (K.c * K.planckTimeSq) * (2 : Rat)⁻¹ := by rw [Rat.one_mul]
      _ = K.c * K.planckTimeSq / 2 := by rw [← Rat.div_def]
  have ha : K.c * K.planckTimeSq ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos)
  have hinv : (K.c * K.planckTimeSq / 2)⁻¹ = (2 : Rat) * (K.c * K.planckTimeSq)⁻¹ := by
    rw [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  have hraw : 2 * K.G * ΔE / (K.c ^ 4 * Ltight) = 2 := by
    rw [shift_eq_planck_ratio K ΔE Δt Ltight hEeq hΔ, hden]
    calc K.c * K.planckTimeSq / (K.c * K.planckTimeSq / 2)
        = (K.c * K.planckTimeSq) * (K.c * K.planckTimeSq / 2)⁻¹ := by rw [Rat.div_def]
      _ = (K.c * K.planckTimeSq) * ((2 : Rat) * (K.c * K.planckTimeSq)⁻¹) := by rw [hinv]
      _ = ((K.c * K.planckTimeSq) * (2 : Rat)) * (K.c * K.planckTimeSq)⁻¹ :=
          (Rat.mul_assoc _ _ _).symm
      _ = ((2 : Rat) * (K.c * K.planckTimeSq)) * (K.c * K.planckTimeSq)⁻¹ := by
          rw [Rat.mul_comm (K.c * K.planckTimeSq)]
      _ = (2 : Rat) * ((K.c * K.planckTimeSq) * (K.c * K.planckTimeSq)⁻¹) := Rat.mul_assoc _ _ _
      _ = (2 : Rat) * 1 := by rw [Rat.mul_inv_cancel _ ha]
      _ = 2 := by rw [Rat.mul_one]
  let Ttight : Timing K := {
    Δt := Δt
    ΔE := ΔE
    L := Ltight
    Δt_pos := hΔ
    ΔE_pos := hEpos
    L_pos := hLposTight
    mandelstam_tamm := by
      rw [hEeq]
      exact Rat.le_refl
    localization := hlocTight
  }
  have hshiftTight : Ttight.metricShift K = 2 := by
    unfold metricShift
    exact hraw
  have hspace : 0 < g00 (Ttight.metricShift K) * Ttight.Δt ^ 2 := by
    have hsub : (1 : Rat) - 2 < 0 := by
      have heq : (1 : Rat) - 2 = -((2 : Rat) - 1) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq, ← Rat.neg_zero]
      exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hone)
    have hg : 0 < g00 (Ttight.metricShift K) := by
      unfold g00
      rw [hshiftTight, ← Rat.neg_zero]
      exact Rat.neg_lt_neg hsub
    exact Rat.mul_pos hg (Rat.pow_pos hΔ)
  have hrev : Ttight.Δt - Ttight.timeJitter K < 0 := by
    unfold timeJitter
    rw [hshiftTight]
    have hltJitter : Δt < (2 : Rat) * Δt := by
      simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone hΔ
    have heq : Δt - (2 : Rat) * Δt = -((2 : Rat) * Δt - Δt) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
  have hltTight : Ttight.L < Tnull.L := by
    change K.c * K.planckTimeSq / (2 * Δt) < K.c * K.planckTimeSq / Δt
    refine (Rat.div_lt_iff (Rat.mul_pos htwo hΔ)).mpr ?_
    have heq : (K.c * K.planckTimeSq / Δt) * (2 * Δt) = (2 : Rat) * (K.c * K.planckTimeSq) := by
      calc (K.c * K.planckTimeSq / Δt) * (2 * Δt)
          = (K.c * K.planckTimeSq) * Δt⁻¹ * (2 * Δt) := by rw [Rat.div_def]
        _ = (K.c * K.planckTimeSq) * (Δt⁻¹ * (2 * Δt)) := Rat.mul_assoc _ _ _
        _ = (K.c * K.planckTimeSq) * (Δt⁻¹ * (Δt * 2)) := by rw [Rat.mul_comm (2 : Rat) Δt]
        _ = (K.c * K.planckTimeSq) * ((Δt⁻¹ * Δt) * 2) := by
            rw [← Rat.mul_assoc Δt⁻¹ Δt (2 : Rat)]
        _ = (K.c * K.planckTimeSq) * (1 * 2) := by rw [Rat.inv_mul_cancel Δt hdt]
        _ = (K.c * K.planckTimeSq) * 2 := by rw [Rat.one_mul]
        _ = 2 * (K.c * K.planckTimeSq) := by rw [Rat.mul_comm]
    rw [heq]
    have hpos : 0 < K.c * K.planckTimeSq := Rat.mul_pos K.c_pos K.planckTimeSq_pos
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone hpos
  have hltNull : Tnull.L < Tspread.L := by
    change K.c * K.planckTimeSq / Δt < K.c * Δt
    refine (Rat.div_lt_iff hΔ).mpr ?_
    have heq : (K.c * Δt) * Δt = K.c * Δt ^ 2 := by
      calc (K.c * Δt) * Δt
          = K.c * (Δt * Δt) := Rat.mul_assoc _ _ _
        _ = K.c * Δt ^ 2 := by rw [← Rat.sq]
    rw [heq]
    have hleft : K.c * K.planckTimeSq = K.planckTimeSq * K.c := Rat.mul_comm _ _
    have hright : K.c * Δt ^ 2 = Δt ^ 2 * K.c := Rat.mul_comm _ _
    rw [hleft, hright]
    exact Rat.mul_lt_mul_of_pos_right h K.c_pos
  exact ⟨Tspread, Tnull, Ttight, rfl, rfl, rfl, rfl, rfl, hltTight, hltNull,
    hinterval, hwindow, hnull, htouch, hspace, hrev⟩

/-- On the Mandelstam floor the causal character is the comparison of `L Δt`
with `c tₚ²`. Inside that boundary the separation is spacelike and the window
crosses zero; on it the separation is null and the window touches zero; outside
it the separation is timelike and the window stays positive. -/
theorem saturated_order_by_radius (K : Constants) (T : Timing K)
    (hE : T.ΔE * T.Δt = K.hbar / 2) :
    (T.L * T.Δt < K.c * K.planckTimeSq →
      0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧
        T.Δt - T.timeJitter K < 0) ∧
    (T.L * T.Δt = K.c * K.planckTimeSq →
      g00 (T.metricShift K) * T.Δt ^ 2 = 0 ∧
        T.Δt - T.timeJitter K = 0) ∧
    (K.c * K.planckTimeSq < T.L * T.Δt →
      g00 (T.metricShift K) * T.Δt ^ 2 < 0 ∧
        0 < T.Δt - T.timeJitter K) := by
  have hshift : T.metricShift K = K.c * K.planckTimeSq / (T.L * T.Δt) := by
    unfold metricShift
    exact shift_eq_planck_ratio K T.ΔE T.Δt T.L hE T.Δt_pos
  have hden : 0 < T.L * T.Δt := Rat.mul_pos T.L_pos T.Δt_pos
  have hdt2 : 0 < T.Δt ^ 2 := Rat.pow_pos T.Δt_pos
  have hin : T.L * T.Δt < K.c * K.planckTimeSq →
      0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧ T.Δt - T.timeJitter K < 0 := by
    intro hIn
    have hlt : 1 < T.metricShift K := by
      rw [hshift]
      refine (Rat.lt_div_iff hden).mpr ?_
      rw [Rat.one_mul]
      exact hIn
    have hspace : 0 < g00 (T.metricShift K) * T.Δt ^ 2 := by
      have hsub : 1 - T.metricShift K < 0 := by
        have hpos : 0 < T.metricShift K - 1 := (Rat.lt_iff_sub_pos _ _).mp hlt
        have heq : 1 - T.metricShift K = -(T.metricShift K - 1) := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
        rw [heq, ← Rat.neg_zero]
        exact Rat.neg_lt_neg hpos
      have hg : 0 < g00 (T.metricShift K) := by
        unfold g00
        rw [← Rat.neg_zero]
        exact Rat.neg_lt_neg hsub
      exact Rat.mul_pos hg hdt2
    have hrev : T.Δt - T.timeJitter K < 0 := by
      unfold timeJitter
      have hltJitter : T.Δt < T.metricShift K * T.Δt := by
        simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hlt T.Δt_pos
      have heq : T.Δt - T.metricShift K * T.Δt
          = -(T.metricShift K * T.Δt - T.Δt) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq, ← Rat.neg_zero]
      exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
    exact ⟨hspace, hrev⟩
  have hon : T.L * T.Δt = K.c * K.planckTimeSq →
      g00 (T.metricShift K) * T.Δt ^ 2 = 0 ∧ T.Δt - T.timeJitter K = 0 := by
    intro hOn
    have hshift1 : T.metricShift K = 1 := by
      rw [hshift, hOn, Rat.div_def]
      exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos))
    have hnull : g00 (T.metricShift K) * T.Δt ^ 2 = 0 := by
      rw [hshift1]
      unfold g00
      rw [Rat.sub_self, Rat.neg_zero, Rat.zero_mul]
    have htouch : T.Δt - T.timeJitter K = 0 := by
      unfold timeJitter
      rw [hshift1, Rat.one_mul, Rat.sub_self]
    exact ⟨hnull, htouch⟩
  have hout : K.c * K.planckTimeSq < T.L * T.Δt →
      g00 (T.metricShift K) * T.Δt ^ 2 < 0 ∧ 0 < T.Δt - T.timeJitter K := by
    intro hOut
    have hlt : T.metricShift K < 1 := by
      rw [hshift]
      refine (Rat.div_lt_iff hden).mpr ?_
      rw [Rat.one_mul]
      exact hOut
    have hinterval : g00 (T.metricShift K) * T.Δt ^ 2 < 0 := by
      have hg : g00 (T.metricShift K) < 0 := by
        unfold g00
        have hpos1 : 0 < 1 - T.metricShift K := (Rat.lt_iff_sub_pos _ _).mp hlt
        simpa [Rat.neg_zero] using Rat.neg_lt_neg hpos1
      simpa [Rat.zero_mul] using Rat.mul_lt_mul_of_pos_right hg hdt2
    have hwindow : 0 < T.Δt - T.timeJitter K := by
      unfold timeJitter
      have hjitter : T.metricShift K * T.Δt < T.Δt := by
        simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hlt T.Δt_pos
      exact (Rat.lt_iff_sub_pos _ _).mp hjitter
    exact ⟨hinterval, hwindow⟩
  exact ⟨hin, hon, hout⟩

/-- Inside or on the null boundary `L Δt ≤ c tₚ²`, every timing has an
indefinite order. The separation is not timelike and the jitter is at least
`Δt`, with no Mandelstam-floor hypothesis. -/
theorem order_indefinite_inside_boundary (K : Constants) (T : Timing K)
    (h : T.L * T.Δt ≤ K.c * K.planckTimeSq) :
    0 ≤ g00 (T.metricShift K) * T.Δt ^ 2 ∧
      T.Δt ≤ T.timeJitter K := by
  have hc4 : 0 < K.c ^ 4 := Rat.pow_pos K.c_pos
  have hdenPos : 0 < K.c ^ 4 * T.L := Rat.mul_pos hc4 T.L_pos
  have hE := energy_ge_mandelstam K T
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  have hnum : 0 ≤ 2 * K.G := Rat.mul_nonneg (Rat.le_of_lt htwo) (Rat.le_of_lt K.G_pos)
  have hfloor :
      2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) ≤ T.metricShift K := by
    unfold metricShift
    exact Rat.div_le_div_of_le_num hdenPos
      (Rat.mul_le_mul_of_nonneg_left hE hnum)
  have hcancel :
      K.G * K.hbar / (T.Δt * (K.c ^ 4 * T.L))
        = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) :=
    (Rat.mandelstam_cancel (Rat.ne_of_gt T.Δt_pos)).symm
  have hc : K.c ≠ 0 := Rat.ne_of_gt K.c_pos
  have hcdiv : K.c / K.c ^ 5 = (K.c ^ 4)⁻¹ := by
    calc K.c / K.c ^ 5
        = K.c / (K.c ^ 4 * K.c) := by rw [Rat.pow_succ]
      _ = K.c * (K.c ^ 4 * K.c)⁻¹ := by rw [Rat.div_def]
      _ = K.c * (K.c⁻¹ * (K.c ^ 4)⁻¹) := by rw [Rat.inv_mul_rev]
      _ = (K.c * K.c⁻¹) * (K.c ^ 4)⁻¹ := by rw [← Rat.mul_assoc]
      _ = 1 * (K.c ^ 4)⁻¹ := by rw [Rat.mul_inv_cancel K.c hc]
      _ = (K.c ^ 4)⁻¹ := by rw [Rat.one_mul]
  have hcplanck : K.c * K.planckTimeSq = K.G * K.hbar / K.c ^ 4 := by
    unfold Constants.planckTimeSq
    calc K.c * (K.G * K.hbar / K.c ^ 5)
        = K.c * (K.G * K.hbar * (K.c ^ 5)⁻¹) := by rw [Rat.div_def]
      _ = (K.c * (K.G * K.hbar)) * (K.c ^ 5)⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = ((K.G * K.hbar) * K.c) * (K.c ^ 5)⁻¹ := by rw [Rat.mul_comm K.c]
      _ = (K.G * K.hbar) * (K.c * (K.c ^ 5)⁻¹) := Rat.mul_assoc _ _ _
      _ = (K.G * K.hbar) * (K.c / K.c ^ 5) := by rw [← Rat.div_def]
      _ = (K.G * K.hbar) * (K.c ^ 4)⁻¹ := by rw [hcdiv]
      _ = K.G * K.hbar / K.c ^ 4 := by rw [← Rat.div_def]
  have hdenEq : T.Δt * (K.c ^ 4 * T.L) = K.c ^ 4 * (T.L * T.Δt) := by
    calc T.Δt * (K.c ^ 4 * T.L)
        = (T.Δt * K.c ^ 4) * T.L := (Rat.mul_assoc _ _ _).symm
      _ = (K.c ^ 4 * T.Δt) * T.L := by rw [Rat.mul_comm T.Δt (K.c ^ 4)]
      _ = K.c ^ 4 * (T.Δt * T.L) := Rat.mul_assoc _ _ _
      _ = K.c ^ 4 * (T.L * T.Δt) := by rw [Rat.mul_comm T.Δt T.L]
  have hratio :
      K.c * K.planckTimeSq / (T.L * T.Δt)
        = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) := by
    calc K.c * K.planckTimeSq / (T.L * T.Δt)
        = (K.G * K.hbar / K.c ^ 4) / (T.L * T.Δt) := by rw [hcplanck]
      _ = K.G * K.hbar / (K.c ^ 4 * (T.L * T.Δt)) := Rat.div_div_eq_div_mul
      _ = K.G * K.hbar / (T.Δt * (K.c ^ 4 * T.L)) := by rw [← hdenEq]
      _ = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) := hcancel
  have hge : K.c * K.planckTimeSq / (T.L * T.Δt) ≤ T.metricShift K := by
    rw [hratio]
    exact hfloor
  have hone : 1 ≤ K.c * K.planckTimeSq / (T.L * T.Δt) :=
    (Rat.one_le_div_iff (Rat.mul_pos T.L_pos T.Δt_pos)).mpr h
  have hshift : 1 ≤ T.metricShift K := Rat.le_trans hone hge
  have hinterval :
      0 ≤ g00 (T.metricShift K) * T.Δt ^ 2 :=
    Rat.mul_nonneg (g00_nonneg_of_shift hshift) (Rat.le_of_lt (Rat.pow_pos T.Δt_pos))
  have hjitter : T.Δt ≤ T.timeJitter K := by
    unfold timeJitter
    have hmul := Rat.mul_le_mul_of_nonneg_right hshift (Rat.le_of_lt T.Δt_pos)
    simpa [Rat.one_mul] using hmul
  exact ⟨hinterval, hjitter⟩

/-- Strictly inside the null boundary `L Δt < c tₚ²`, every timing reverses.
The separation is spacelike and the window around `Δt` crosses zero, with no
Mandelstam-floor hypothesis. -/
theorem order_reverses_inside_boundary (K : Constants) (T : Timing K)
    (h : T.L * T.Δt < K.c * K.planckTimeSq) :
    0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧
      T.Δt - T.timeJitter K < 0 := by
  have lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
    have hne : a ≠ c := by
      intro heq
      exact (Rat.not_lt.mpr hbc) (by simpa [heq] using hab)
    exact (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hab) hbc, hne⟩
  have hc4 : 0 < K.c ^ 4 := Rat.pow_pos K.c_pos
  have hdenPos : 0 < K.c ^ 4 * T.L := Rat.mul_pos hc4 T.L_pos
  have hE := energy_ge_mandelstam K T
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  have hnum : 0 ≤ 2 * K.G := Rat.mul_nonneg (Rat.le_of_lt htwo) (Rat.le_of_lt K.G_pos)
  have hfloor :
      2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) ≤ T.metricShift K := by
    unfold metricShift
    exact Rat.div_le_div_of_le_num hdenPos
      (Rat.mul_le_mul_of_nonneg_left hE hnum)
  have hcancel :
      K.G * K.hbar / (T.Δt * (K.c ^ 4 * T.L))
        = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) :=
    (Rat.mandelstam_cancel (Rat.ne_of_gt T.Δt_pos)).symm
  have hc : K.c ≠ 0 := Rat.ne_of_gt K.c_pos
  have hcdiv : K.c / K.c ^ 5 = (K.c ^ 4)⁻¹ := by
    calc K.c / K.c ^ 5
        = K.c / (K.c ^ 4 * K.c) := by rw [Rat.pow_succ]
      _ = K.c * (K.c ^ 4 * K.c)⁻¹ := by rw [Rat.div_def]
      _ = K.c * (K.c⁻¹ * (K.c ^ 4)⁻¹) := by rw [Rat.inv_mul_rev]
      _ = (K.c * K.c⁻¹) * (K.c ^ 4)⁻¹ := by rw [← Rat.mul_assoc]
      _ = 1 * (K.c ^ 4)⁻¹ := by rw [Rat.mul_inv_cancel K.c hc]
      _ = (K.c ^ 4)⁻¹ := by rw [Rat.one_mul]
  have hcplanck : K.c * K.planckTimeSq = K.G * K.hbar / K.c ^ 4 := by
    unfold Constants.planckTimeSq
    calc K.c * (K.G * K.hbar / K.c ^ 5)
        = K.c * (K.G * K.hbar * (K.c ^ 5)⁻¹) := by rw [Rat.div_def]
      _ = (K.c * (K.G * K.hbar)) * (K.c ^ 5)⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = ((K.G * K.hbar) * K.c) * (K.c ^ 5)⁻¹ := by rw [Rat.mul_comm K.c]
      _ = (K.G * K.hbar) * (K.c * (K.c ^ 5)⁻¹) := Rat.mul_assoc _ _ _
      _ = (K.G * K.hbar) * (K.c / K.c ^ 5) := by rw [← Rat.div_def]
      _ = (K.G * K.hbar) * (K.c ^ 4)⁻¹ := by rw [hcdiv]
      _ = K.G * K.hbar / K.c ^ 4 := by rw [← Rat.div_def]
  have hdenEq : T.Δt * (K.c ^ 4 * T.L) = K.c ^ 4 * (T.L * T.Δt) := by
    calc T.Δt * (K.c ^ 4 * T.L)
        = (T.Δt * K.c ^ 4) * T.L := (Rat.mul_assoc _ _ _).symm
      _ = (K.c ^ 4 * T.Δt) * T.L := by rw [Rat.mul_comm T.Δt (K.c ^ 4)]
      _ = K.c ^ 4 * (T.Δt * T.L) := Rat.mul_assoc _ _ _
      _ = K.c ^ 4 * (T.L * T.Δt) := by rw [Rat.mul_comm T.Δt T.L]
  have hratioEq :
      K.c * K.planckTimeSq / (T.L * T.Δt)
        = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) := by
    calc K.c * K.planckTimeSq / (T.L * T.Δt)
        = (K.G * K.hbar / K.c ^ 4) / (T.L * T.Δt) := by rw [hcplanck]
      _ = K.G * K.hbar / (K.c ^ 4 * (T.L * T.Δt)) := Rat.div_div_eq_div_mul
      _ = K.G * K.hbar / (T.Δt * (K.c ^ 4 * T.L)) := by rw [← hdenEq]
      _ = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) := hcancel
  have hge : K.c * K.planckTimeSq / (T.L * T.Δt) ≤ T.metricShift K := by
    rw [hratioEq]
    exact hfloor
  have hratio : 1 < K.c * K.planckTimeSq / (T.L * T.Δt) := by
    refine (Rat.lt_div_iff (Rat.mul_pos T.L_pos T.Δt_pos)).mpr ?_
    rw [Rat.one_mul]
    exact h
  have hshift : 1 < T.metricShift K := lt_of_lt_of_le hratio hge
  have hspace : 0 < g00 (T.metricShift K) * T.Δt ^ 2 := by
    have hsub : 1 - T.metricShift K < 0 := by
      have hpos : 0 < T.metricShift K - 1 := (Rat.lt_iff_sub_pos _ _).mp hshift
      have heq : 1 - T.metricShift K = -(T.metricShift K - 1) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq, ← Rat.neg_zero]
      exact Rat.neg_lt_neg hpos
    have hg : 0 < g00 (T.metricShift K) := by
      unfold g00
      rw [← Rat.neg_zero]
      exact Rat.neg_lt_neg hsub
    exact Rat.mul_pos hg (Rat.pow_pos T.Δt_pos)
  have hrev : T.Δt - T.timeJitter K < 0 := by
    unfold timeJitter
    have hltJitter : T.Δt < T.metricShift K * T.Δt := by
      simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hshift T.Δt_pos
    have heq : T.Δt - T.metricShift K * T.Δt
        = -(T.metricShift K * T.Δt - T.Δt) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
  exact ⟨hspace, hrev⟩

/-- On the null boundary `L Δt = c tₚ²`, energy strictly above the Mandelstam
floor reverses the order. The separation is spacelike and the window around
`Δt` crosses zero. -/
theorem excess_energy_reverses_on_boundary (K : Constants) (T : Timing K)
    (hL : T.L * T.Δt = K.c * K.planckTimeSq)
    (hE : K.hbar / 2 < T.ΔE * T.Δt) :
    0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧
      T.Δt - T.timeJitter K < 0 := by
  have hc4 : 0 < K.c ^ 4 := Rat.pow_pos K.c_pos
  have hdenPos : 0 < K.c ^ 4 * T.L := Rat.mul_pos hc4 T.L_pos
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  have hfloorE : K.hbar / (2 * T.Δt) < T.ΔE := by
    rw [← Rat.div_div_eq_div_mul]
    exact (Rat.div_lt_iff T.Δt_pos).mpr hE
  have hnumLt : 2 * K.G * (K.hbar / (2 * T.Δt)) < 2 * K.G * T.ΔE :=
    Rat.mul_lt_mul_of_pos_left hfloorE (Rat.mul_pos htwo K.G_pos)
  have hshiftLt :
      2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L)
        < 2 * K.G * T.ΔE / (K.c ^ 4 * T.L) := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_lt_mul_of_pos_right hnumLt (Rat.inv_pos.mpr hdenPos)
  have hcancel :
      K.G * K.hbar / (T.Δt * (K.c ^ 4 * T.L))
        = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) :=
    (Rat.mandelstam_cancel (Rat.ne_of_gt T.Δt_pos)).symm
  have hc : K.c ≠ 0 := Rat.ne_of_gt K.c_pos
  have hcdiv : K.c / K.c ^ 5 = (K.c ^ 4)⁻¹ := by
    calc K.c / K.c ^ 5
        = K.c / (K.c ^ 4 * K.c) := by rw [Rat.pow_succ]
      _ = K.c * (K.c ^ 4 * K.c)⁻¹ := by rw [Rat.div_def]
      _ = K.c * (K.c⁻¹ * (K.c ^ 4)⁻¹) := by rw [Rat.inv_mul_rev]
      _ = (K.c * K.c⁻¹) * (K.c ^ 4)⁻¹ := by rw [← Rat.mul_assoc]
      _ = 1 * (K.c ^ 4)⁻¹ := by rw [Rat.mul_inv_cancel K.c hc]
      _ = (K.c ^ 4)⁻¹ := by rw [Rat.one_mul]
  have hcplanck : K.c * K.planckTimeSq = K.G * K.hbar / K.c ^ 4 := by
    unfold Constants.planckTimeSq
    calc K.c * (K.G * K.hbar / K.c ^ 5)
        = K.c * (K.G * K.hbar * (K.c ^ 5)⁻¹) := by rw [Rat.div_def]
      _ = (K.c * (K.G * K.hbar)) * (K.c ^ 5)⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = ((K.G * K.hbar) * K.c) * (K.c ^ 5)⁻¹ := by rw [Rat.mul_comm K.c]
      _ = (K.G * K.hbar) * (K.c * (K.c ^ 5)⁻¹) := Rat.mul_assoc _ _ _
      _ = (K.G * K.hbar) * (K.c / K.c ^ 5) := by rw [← Rat.div_def]
      _ = (K.G * K.hbar) * (K.c ^ 4)⁻¹ := by rw [hcdiv]
      _ = K.G * K.hbar / K.c ^ 4 := by rw [← Rat.div_def]
  have hdenEq : T.Δt * (K.c ^ 4 * T.L) = K.c ^ 4 * (T.L * T.Δt) := by
    calc T.Δt * (K.c ^ 4 * T.L)
        = (T.Δt * K.c ^ 4) * T.L := (Rat.mul_assoc _ _ _).symm
      _ = (K.c ^ 4 * T.Δt) * T.L := by rw [Rat.mul_comm T.Δt (K.c ^ 4)]
      _ = K.c ^ 4 * (T.Δt * T.L) := Rat.mul_assoc _ _ _
      _ = K.c ^ 4 * (T.L * T.Δt) := by rw [Rat.mul_comm T.Δt T.L]
  have hratioEq :
      K.c * K.planckTimeSq / (T.L * T.Δt)
        = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) := by
    calc K.c * K.planckTimeSq / (T.L * T.Δt)
        = (K.G * K.hbar / K.c ^ 4) / (T.L * T.Δt) := by rw [hcplanck]
      _ = K.G * K.hbar / (K.c ^ 4 * (T.L * T.Δt)) := Rat.div_div_eq_div_mul
      _ = K.G * K.hbar / (T.Δt * (K.c ^ 4 * T.L)) := by rw [← hdenEq]
      _ = 2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) := hcancel
  have hone : K.c * K.planckTimeSq / (T.L * T.Δt) = 1 := by
    rw [hL, Rat.div_def]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos K.c_pos K.planckTimeSq_pos))
  have hfloor1 :
      2 * K.G * (K.hbar / (2 * T.Δt)) / (K.c ^ 4 * T.L) = 1 := by
    rw [← hratioEq, hone]
  have hshift : 1 < T.metricShift K := by
    unfold metricShift
    rw [← hfloor1]
    exact hshiftLt
  have hspace : 0 < g00 (T.metricShift K) * T.Δt ^ 2 := by
    have hsub : 1 - T.metricShift K < 0 := by
      have hpos : 0 < T.metricShift K - 1 := (Rat.lt_iff_sub_pos _ _).mp hshift
      have heq : 1 - T.metricShift K = -(T.metricShift K - 1) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq, ← Rat.neg_zero]
      exact Rat.neg_lt_neg hpos
    have hg : 0 < g00 (T.metricShift K) := by
      unfold g00
      rw [← Rat.neg_zero]
      exact Rat.neg_lt_neg hsub
    exact Rat.mul_pos hg (Rat.pow_pos T.Δt_pos)
  have hrev : T.Δt - T.timeJitter K < 0 := by
    unfold timeJitter
    have hltJitter : T.Δt < T.metricShift K * T.Δt := by
      simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hshift T.Δt_pos
    have heq : T.Δt - T.metricShift K * T.Δt
        = -(T.metricShift K * T.Δt - T.Δt) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
  exact ⟨hspace, hrev⟩

/-- Above the Planck time, enough energy at the widest legal radius reverses
the order. That radius lies outside the null boundary and the energy lies above
the Mandelstam floor, but the separation is spacelike and the window crosses zero. -/
theorem excess_energy_reverses_outside (K : Constants) (Δt : Rat)
    (hΔ : 0 < Δt) (h : K.planckTimeSq < Δt ^ 2) :
    ∃ T : Timing K, T.Δt = Δt ∧
      T.L = K.c * Δt ∧
      K.c * K.planckTimeSq < T.L * T.Δt ∧
      K.hbar / 2 < T.ΔE * T.Δt ∧
      0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧
      T.Δt - T.timeJitter K < 0 := by
  have lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
    have hne : a ≠ c := by
      intro heq
      exact (Rat.not_lt.mpr hbc) (by simpa [heq] using hab)
    exact (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hab) hbc, hne⟩
  have htwo : 0 < (2 : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos 1)
  have hone : (1 : Rat) < 2 := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self 1)
  let ΔE : Rat := K.c ^ 5 * Δt / K.G
  let L : Rat := K.c * Δt
  have hEpos : 0 < ΔE := by
    change 0 < K.c ^ 5 * Δt / K.G
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos (Rat.pow_pos K.c_pos) hΔ) (Rat.inv_pos.mpr K.G_pos)
  have hsq : 0 < Δt ^ 2 := Rat.pow_pos hΔ
  have htwoSq : Δt ^ 2 < (2 : Rat) * Δt ^ 2 := by
    simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone hsq
  have hplanck : K.planckTimeSq < (2 : Rat) * Δt ^ 2 :=
    lt_of_lt_of_le h (Rat.le_of_lt htwoSq)
  have hpc : K.planckTimeSq * K.c ^ 5 = K.G * K.hbar := by
    unfold Constants.planckTimeSq
    exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos K.c_pos))
  have hscaled : K.G * K.hbar < (2 : Rat) * (K.c ^ 5 * Δt ^ 2) := by
    have hmul : K.planckTimeSq * K.c ^ 5 < ((2 : Rat) * Δt ^ 2) * K.c ^ 5 :=
      Rat.mul_lt_mul_of_pos_right hplanck (Rat.pow_pos K.c_pos)
    have hrhs : ((2 : Rat) * Δt ^ 2) * K.c ^ 5 = (2 : Rat) * (K.c ^ 5 * Δt ^ 2) := by
      calc ((2 : Rat) * Δt ^ 2) * K.c ^ 5
          = (2 : Rat) * (Δt ^ 2 * K.c ^ 5) := Rat.mul_assoc _ _ _
        _ = (2 : Rat) * (K.c ^ 5 * Δt ^ 2) := by rw [Rat.mul_comm (Δt ^ 2) (K.c ^ 5)]
    rw [hpc, hrhs] at hmul
    exact hmul
  have hdiv : K.G * K.hbar / 2 < (2 : Rat) * (K.c ^ 5 * Δt ^ 2) / 2 := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_lt_mul_of_pos_right hscaled (Rat.inv_pos.mpr htwo)
  have hcancel2 : (2 : Rat) * (K.c ^ 5 * Δt ^ 2) / 2 = K.c ^ 5 * Δt ^ 2 := by
    calc (2 : Rat) * (K.c ^ 5 * Δt ^ 2) / 2
        = ((2 : Rat) * (K.c ^ 5 * Δt ^ 2)) * (2 : Rat)⁻¹ := by rw [Rat.div_def]
      _ = ((K.c ^ 5 * Δt ^ 2) * (2 : Rat)) * (2 : Rat)⁻¹ := by
          rw [Rat.mul_comm (2 : Rat) (K.c ^ 5 * Δt ^ 2)]
      _ = (K.c ^ 5 * Δt ^ 2) * ((2 : Rat) * (2 : Rat)⁻¹) := Rat.mul_assoc _ _ _
      _ = (K.c ^ 5 * Δt ^ 2) * 1 := by
          rw [Rat.mul_inv_cancel (2 : Rat) (Rat.ne_of_gt htwo)]
      _ = K.c ^ 5 * Δt ^ 2 := by rw [Rat.mul_one]
  have hhalf : (K.hbar / 2) * K.G = K.G * K.hbar / 2 := by
    calc (K.hbar / 2) * K.G
        = (K.hbar * (2 : Rat)⁻¹) * K.G := by rw [Rat.div_def]
      _ = K.hbar * ((2 : Rat)⁻¹ * K.G) := Rat.mul_assoc _ _ _
      _ = K.hbar * (K.G * (2 : Rat)⁻¹) := by rw [Rat.mul_comm ((2 : Rat)⁻¹) K.G]
      _ = (K.hbar * K.G) * (2 : Rat)⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = (K.G * K.hbar) * (2 : Rat)⁻¹ := by rw [Rat.mul_comm K.hbar K.G]
      _ = K.G * K.hbar / 2 := by rw [← Rat.div_def]
  have hlt : K.hbar / 2 < K.c ^ 5 * Δt ^ 2 / K.G := by
    refine (Rat.lt_div_iff K.G_pos).mpr ?_
    rw [hcancel2] at hdiv
    rw [← hhalf] at hdiv
    exact hdiv
  have hprod : (K.c ^ 5 * Δt / K.G) * Δt = K.c ^ 5 * Δt ^ 2 / K.G := by
    calc (K.c ^ 5 * Δt / K.G) * Δt
        = ((K.c ^ 5 * Δt) * K.G⁻¹) * Δt := by rw [Rat.div_def]
      _ = (K.c ^ 5 * Δt) * (K.G⁻¹ * Δt) := Rat.mul_assoc _ _ _
      _ = (K.c ^ 5 * Δt) * (Δt * K.G⁻¹) := by rw [Rat.mul_comm K.G⁻¹ Δt]
      _ = ((K.c ^ 5 * Δt) * Δt) * K.G⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = (K.c ^ 5 * (Δt * Δt)) * K.G⁻¹ := by rw [Rat.mul_assoc (K.c ^ 5) Δt Δt]
      _ = (K.c ^ 5 * Δt ^ 2) * K.G⁻¹ := by rw [← Rat.sq]
      _ = K.c ^ 5 * Δt ^ 2 / K.G := by rw [← Rat.div_def]
  have hpre : K.hbar / 2 < ΔE * Δt := by
    change K.hbar / 2 < (K.c ^ 5 * Δt / K.G) * Δt
    rw [hprod]
    exact hlt
  have houtside : K.c * K.planckTimeSq < L * Δt := by
    change K.c * K.planckTimeSq < (K.c * Δt) * Δt
    have heq : (K.c * Δt) * Δt = K.c * Δt ^ 2 := by
      calc (K.c * Δt) * Δt
          = K.c * (Δt * Δt) := Rat.mul_assoc _ _ _
        _ = K.c * Δt ^ 2 := by rw [← Rat.sq]
    rw [heq]
    have hleft : K.c * K.planckTimeSq = K.planckTimeSq * K.c := Rat.mul_comm _ _
    have hright : K.c * Δt ^ 2 = Δt ^ 2 * K.c := Rat.mul_comm _ _
    rw [hleft, hright]
    exact Rat.mul_lt_mul_of_pos_right h K.c_pos
  have hG : K.G * (K.c ^ 5 * Δt / K.G) = K.c ^ 5 * Δt := by
    calc K.G * (K.c ^ 5 * Δt / K.G)
        = K.G * ((K.c ^ 5 * Δt) * K.G⁻¹) := by rw [Rat.div_def]
      _ = (K.G * (K.c ^ 5 * Δt)) * K.G⁻¹ := (Rat.mul_assoc _ _ _).symm
      _ = ((K.c ^ 5 * Δt) * K.G) * K.G⁻¹ := by rw [Rat.mul_comm K.G (K.c ^ 5 * Δt)]
      _ = (K.c ^ 5 * Δt) * (K.G * K.G⁻¹) := Rat.mul_assoc _ _ _
      _ = (K.c ^ 5 * Δt) * 1 := by rw [Rat.mul_inv_cancel K.G (Rat.ne_of_gt K.G_pos)]
      _ = K.c ^ 5 * Δt := by rw [Rat.mul_one]
  have hden : K.c ^ 4 * (K.c * Δt) = K.c ^ 5 * Δt := by
    calc K.c ^ 4 * (K.c * Δt)
        = (K.c ^ 4 * K.c) * Δt := (Rat.mul_assoc _ _ _).symm
      _ = K.c ^ 5 * Δt := by rw [← Rat.pow_succ]
  have ha : K.c ^ 5 * Δt ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos (Rat.pow_pos K.c_pos) hΔ)
  have hraw : 2 * K.G * ΔE / (K.c ^ 4 * L) = 2 := by
    change 2 * K.G * (K.c ^ 5 * Δt / K.G) / (K.c ^ 4 * (K.c * Δt)) = 2
    have hnum : 2 * K.G * (K.c ^ 5 * Δt / K.G) = 2 * (K.c ^ 5 * Δt) := by
      calc 2 * K.G * (K.c ^ 5 * Δt / K.G)
          = 2 * (K.G * (K.c ^ 5 * Δt / K.G)) := Rat.mul_assoc _ _ _
        _ = 2 * (K.c ^ 5 * Δt) := by rw [hG]
    rw [hnum, hden]
    calc (2 : Rat) * (K.c ^ 5 * Δt) / (K.c ^ 5 * Δt)
        = ((2 : Rat) * (K.c ^ 5 * Δt)) * (K.c ^ 5 * Δt)⁻¹ := by rw [Rat.div_def]
      _ = (2 : Rat) * ((K.c ^ 5 * Δt) * (K.c ^ 5 * Δt)⁻¹) := Rat.mul_assoc _ _ _
      _ = (2 : Rat) * 1 := by rw [Rat.mul_inv_cancel _ ha]
      _ = 2 := by rw [Rat.mul_one]
  let T : Timing K := {
    Δt := Δt
    ΔE := ΔE
    L := L
    Δt_pos := hΔ
    ΔE_pos := hEpos
    L_pos := Rat.mul_pos K.c_pos hΔ
    mandelstam_tamm := Rat.le_of_lt hpre
    localization := Rat.le_refl
  }
  have hshift : T.metricShift K = 2 := by
    unfold metricShift
    exact hraw
  have hspace : 0 < g00 (T.metricShift K) * T.Δt ^ 2 := by
    have hsub : (1 : Rat) - 2 < 0 := by
      have heq : (1 : Rat) - 2 = -((2 : Rat) - 1) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq, ← Rat.neg_zero]
      exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hone)
    have hg : 0 < g00 (T.metricShift K) := by
      unfold g00
      rw [hshift, ← Rat.neg_zero]
      exact Rat.neg_lt_neg hsub
    exact Rat.mul_pos hg (Rat.pow_pos hΔ)
  have hrev : T.Δt - T.timeJitter K < 0 := by
    unfold timeJitter
    rw [hshift]
    have hltJitter : Δt < (2 : Rat) * Δt := by
      simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hone hΔ
    have heq : Δt - (2 : Rat) * Δt = -((2 : Rat) * Δt - Δt) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [heq, ← Rat.neg_zero]
    exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
  exact ⟨T, rfl, rfl, houtside, hpre, hspace, hrev⟩

/-- For every timing the causal character is the comparison of `2 G ΔE` with
`c⁴ L`. Below that threshold the separation is timelike and the window stays
positive; on it the separation is null and the window touches zero; above it
the separation is spacelike and the window crosses zero. -/
theorem order_by_energy (K : Constants) (T : Timing K) :
    (2 * K.G * T.ΔE < K.c ^ 4 * T.L →
      g00 (T.metricShift K) * T.Δt ^ 2 < 0 ∧
        0 < T.Δt - T.timeJitter K) ∧
    (2 * K.G * T.ΔE = K.c ^ 4 * T.L →
      g00 (T.metricShift K) * T.Δt ^ 2 = 0 ∧
        T.Δt - T.timeJitter K = 0) ∧
    (K.c ^ 4 * T.L < 2 * K.G * T.ΔE →
      0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧
        T.Δt - T.timeJitter K < 0) := by
  have hshift : T.metricShift K = 2 * K.G * T.ΔE / (K.c ^ 4 * T.L) := rfl
  have hden : 0 < K.c ^ 4 * T.L := Rat.mul_pos (Rat.pow_pos K.c_pos) T.L_pos
  have hdt2 : 0 < T.Δt ^ 2 := Rat.pow_pos T.Δt_pos
  have hlow : 2 * K.G * T.ΔE < K.c ^ 4 * T.L →
      g00 (T.metricShift K) * T.Δt ^ 2 < 0 ∧ 0 < T.Δt - T.timeJitter K := by
    intro hLow
    have hlt : T.metricShift K < 1 := by
      rw [hshift]
      refine (Rat.div_lt_iff hden).mpr ?_
      rw [Rat.one_mul]
      exact hLow
    have hinterval : g00 (T.metricShift K) * T.Δt ^ 2 < 0 := by
      have hg : g00 (T.metricShift K) < 0 := by
        unfold g00
        have hpos1 : 0 < 1 - T.metricShift K := (Rat.lt_iff_sub_pos _ _).mp hlt
        simpa [Rat.neg_zero] using Rat.neg_lt_neg hpos1
      simpa [Rat.zero_mul] using Rat.mul_lt_mul_of_pos_right hg hdt2
    have hwindow : 0 < T.Δt - T.timeJitter K := by
      unfold timeJitter
      have hjitter : T.metricShift K * T.Δt < T.Δt := by
        simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hlt T.Δt_pos
      exact (Rat.lt_iff_sub_pos _ _).mp hjitter
    exact ⟨hinterval, hwindow⟩
  have hon : 2 * K.G * T.ΔE = K.c ^ 4 * T.L →
      g00 (T.metricShift K) * T.Δt ^ 2 = 0 ∧ T.Δt - T.timeJitter K = 0 := by
    intro hOn
    have hshift1 : T.metricShift K = 1 := by
      rw [hshift, hOn, Rat.div_def]
      exact Rat.mul_inv_cancel _ (Rat.ne_of_gt hden)
    have hnull : g00 (T.metricShift K) * T.Δt ^ 2 = 0 := by
      rw [hshift1]
      unfold g00
      rw [Rat.sub_self, Rat.neg_zero, Rat.zero_mul]
    have htouch : T.Δt - T.timeJitter K = 0 := by
      unfold timeJitter
      rw [hshift1, Rat.one_mul, Rat.sub_self]
    exact ⟨hnull, htouch⟩
  have hhigh : K.c ^ 4 * T.L < 2 * K.G * T.ΔE →
      0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧ T.Δt - T.timeJitter K < 0 := by
    intro hHigh
    have hlt : 1 < T.metricShift K := by
      rw [hshift]
      refine (Rat.lt_div_iff hden).mpr ?_
      rw [Rat.one_mul]
      exact hHigh
    have hspace : 0 < g00 (T.metricShift K) * T.Δt ^ 2 := by
      have hsub : 1 - T.metricShift K < 0 := by
        have hpos : 0 < T.metricShift K - 1 := (Rat.lt_iff_sub_pos _ _).mp hlt
        have heq : 1 - T.metricShift K = -(T.metricShift K - 1) := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
        rw [heq, ← Rat.neg_zero]
        exact Rat.neg_lt_neg hpos
      have hg : 0 < g00 (T.metricShift K) := by
        unfold g00
        rw [← Rat.neg_zero]
        exact Rat.neg_lt_neg hsub
      exact Rat.mul_pos hg hdt2
    have hrev : T.Δt - T.timeJitter K < 0 := by
      unfold timeJitter
      have hltJitter : T.Δt < T.metricShift K * T.Δt := by
        simpa [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right hlt T.Δt_pos
      have heq : T.Δt - T.metricShift K * T.Δt
          = -(T.metricShift K * T.Δt - T.Δt) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq, ← Rat.neg_zero]
      exact Rat.neg_lt_neg ((Rat.lt_iff_sub_pos _ _).mp hltJitter)
    exact ⟨hspace, hrev⟩
  exact ⟨hlow, hon, hhigh⟩

/-- Below the Planck time every timing lies strictly above the energy
threshold `2 G ΔE = c⁴ L`. The floor shift is already greater than 1, and
extra energy only increases it. -/
theorem sub_planck_exceeds_energy_threshold (K : Constants) (T : Timing K)
    (h : T.Δt ^ 2 < K.planckTimeSq) :
    K.c ^ 4 * T.L < 2 * K.G * T.ΔE := by
  have lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
    have hne : a ≠ c := by
      intro heq
      exact (Rat.not_lt.mpr hbc) (by simpa [heq] using hab)
    exact (Rat.lt_iff_le_and_ne).mpr ⟨Rat.le_trans (Rat.le_of_lt hab) hbc, hne⟩
  have hdt2 : 0 < T.Δt ^ 2 := Rat.pow_pos T.Δt_pos
  have hratio : 1 < K.planckTimeSq / T.Δt ^ 2 := by
    refine (Rat.lt_div_iff hdt2).mpr ?_
    rw [Rat.one_mul]
    exact h
  have hshift : 1 < T.metricShift K :=
    lt_of_lt_of_le hratio (metricShift_ge_planck_ratio K T)
  have hden : 0 < K.c ^ 4 * T.L := Rat.mul_pos (Rat.pow_pos K.c_pos) T.L_pos
  unfold metricShift at hshift
  have hlt : 1 * (K.c ^ 4 * T.L) < 2 * K.G * T.ΔE :=
    (Rat.lt_div_iff hden).mp hshift
  simpa [Rat.one_mul] using hlt

/-- Above the Planck time, a Mandelstam-floor timing spread over one
light-travel distance lies strictly below the energy threshold `2 G ΔE = c⁴ L`. -/
theorem saturated_spread_below_threshold (K : Constants) (T : Timing K)
    (hE : T.ΔE * T.Δt = K.hbar / 2)
    (hL : T.L = K.c * T.Δt)
    (h : K.planckTimeSq < T.Δt ^ 2) :
    2 * K.G * T.ΔE < K.c ^ 4 * T.L := by
  have hshift := metricShift_eq_of_saturated K T hE hL
  have hdt2 : 0 < T.Δt ^ 2 := Rat.pow_pos T.Δt_pos
  have hratio : K.planckTimeSq / T.Δt ^ 2 < 1 := by
    refine (Rat.div_lt_iff hdt2).mpr ?_
    rw [Rat.one_mul]
    exact h
  have hlt : T.metricShift K < 1 := by
    rw [hshift]
    exact hratio
  have hden : 0 < K.c ^ 4 * T.L := Rat.mul_pos (Rat.pow_pos K.c_pos) T.L_pos
  unfold metricShift at hlt
  have hcmp : 2 * K.G * T.ΔE < 1 * (K.c ^ 4 * T.L) :=
    (Rat.div_lt_iff hden).mp hlt
  simpa [Rat.one_mul] using hcmp

/-- At the Planck time, a Mandelstam-floor timing spread over one light-travel
distance lies on the energy threshold `2 G ΔE = c⁴ L`. -/
theorem saturated_planck_on_threshold (K : Constants) (T : Timing K)
    (hE : T.ΔE * T.Δt = K.hbar / 2)
    (hL : T.L = K.c * T.Δt)
    (h : T.Δt ^ 2 = K.planckTimeSq) :
    2 * K.G * T.ΔE = K.c ^ 4 * T.L := by
  have hshift := metricShift_eq_of_saturated K T hE hL
  have hdt2 : T.Δt ^ 2 ≠ 0 := Rat.ne_of_gt (Rat.pow_pos T.Δt_pos)
  have hone : K.planckTimeSq / T.Δt ^ 2 = 1 := by
    rw [← h, Rat.div_def, Rat.mul_inv_cancel _ hdt2]
  have heq : 2 * K.G * T.ΔE / (K.c ^ 4 * T.L) = 1 := by
    simpa [metricShift] using hshift.trans hone
  have hden : K.c ^ 4 * T.L ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos (Rat.pow_pos K.c_pos) T.L_pos)
  calc 2 * K.G * T.ΔE
      = 2 * K.G * T.ΔE * 1 := (Rat.mul_one _).symm
    _ = 2 * K.G * T.ΔE * ((K.c ^ 4 * T.L)⁻¹ * (K.c ^ 4 * T.L)) := by
        rw [Rat.inv_mul_cancel (K.c ^ 4 * T.L) hden]
    _ = (2 * K.G * T.ΔE * (K.c ^ 4 * T.L)⁻¹) * (K.c ^ 4 * T.L) :=
        (Rat.mul_assoc _ _ _).symm
    _ = (2 * K.G * T.ΔE / (K.c ^ 4 * T.L)) * (K.c ^ 4 * T.L) := by rw [← Rat.div_def]
    _ = 1 * (K.c ^ 4 * T.L) := by rw [heq]
    _ = K.c ^ 4 * T.L := by rw [Rat.one_mul]

/-- When `Δt²` is at most the Planck time, every timing is on or above the
energy threshold: `c⁴ L ≤ 2 G ΔE`. -/
theorem sub_planck_meets_energy_threshold (K : Constants) (T : Timing K)
    (h : T.Δt ^ 2 ≤ K.planckTimeSq) :
    K.c ^ 4 * T.L ≤ 2 * K.G * T.ΔE := by
  have hshift : 1 ≤ T.metricShift K := by
    simpa [orderIndefinite] using order_indefinite_of_sub_planck K T h
  have hden : 0 < K.c ^ 4 * T.L := Rat.mul_pos (Rat.pow_pos K.c_pos) T.L_pos
  unfold metricShift at hshift
  exact (Rat.one_le_div_iff hden).mp hshift

/-- For a Mandelstam-floor timing spread over one light-travel distance, the
order is the comparison of `Δt²` with `tₚ²`. -/
theorem saturated_spread_order_by_planck (K : Constants) (T : Timing K)
    (hE : T.ΔE * T.Δt = K.hbar / 2)
    (hL : T.L = K.c * T.Δt) :
    (T.Δt ^ 2 < K.planckTimeSq →
      0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧
        T.Δt - T.timeJitter K < 0) ∧
    (T.Δt ^ 2 = K.planckTimeSq →
      g00 (T.metricShift K) * T.Δt ^ 2 = 0 ∧
        T.Δt - T.timeJitter K = 0) ∧
    (K.planckTimeSq < T.Δt ^ 2 →
      g00 (T.metricShift K) * T.Δt ^ 2 < 0 ∧
        0 < T.Δt - T.timeJitter K) := by
  have horder := order_by_energy K T
  exact ⟨
    fun h => horder.2.2 (sub_planck_exceeds_energy_threshold K T h),
    fun h => horder.2.1 (saturated_planck_on_threshold K T hE hL h),
    fun h => horder.1 (saturated_spread_below_threshold K T hE hL h)⟩

/-- For the Mandelstam floor spread over one light-travel distance, the quantum
comparison of the timing with the Planck time is the same criterion as the
gravitational order. -/
theorem saturated_spread_order_iff_planck (K : Constants) (T : Timing K)
    (hE : T.ΔE * T.Δt = K.hbar / 2)
    (hL : T.L = K.c * T.Δt) :
    (T.Δt ^ 2 < K.planckTimeSq ↔
      0 < g00 (T.metricShift K) * T.Δt ^ 2 ∧
        T.Δt - T.timeJitter K < 0) ∧
    (T.Δt ^ 2 = K.planckTimeSq ↔
      g00 (T.metricShift K) * T.Δt ^ 2 = 0 ∧
        T.Δt - T.timeJitter K = 0) ∧
    (K.planckTimeSq < T.Δt ^ 2 ↔
      g00 (T.metricShift K) * T.Δt ^ 2 < 0 ∧
        0 < T.Δt - T.timeJitter K) := by
  have hfwd := saturated_spread_order_by_planck K T hE hL
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · exact hfwd.1
    · intro hrev
      rcases @Rat.le_total (T.Δt ^ 2) K.planckTimeSq with hle | hge
      · rcases (Rat.le_iff_lt_or_eq).mp hle with hlt | heq
        · exact hlt
        · have hnull := hfwd.2.1 heq
          have hpos := hrev.1
          rw [hnull.1] at hpos
          exact False.elim (Rat.lt_irrefl hpos)
      · rcases (Rat.le_iff_lt_or_eq).mp hge with hgt | heq
        · have htime := hfwd.2.2 hgt
          exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt htime.1)) hrev.1)
        · have hnull := hfwd.2.1 heq.symm
          have hpos := hrev.1
          rw [hnull.1] at hpos
          exact False.elim (Rat.lt_irrefl hpos)
  · constructor
    · exact hfwd.2.1
    · intro hnull
      rcases @Rat.le_total (T.Δt ^ 2) K.planckTimeSq with hle | hge
      · rcases (Rat.le_iff_lt_or_eq).mp hle with hlt | heq
        · have hrev := hfwd.1 hlt
          have hpos := hrev.1
          rw [hnull.1] at hpos
          exact False.elim (Rat.lt_irrefl hpos)
        · exact heq
      · rcases (Rat.le_iff_lt_or_eq).mp hge with hgt | heq
        · have htime := hfwd.2.2 hgt
          have hlt := htime.1
          rw [hnull.1] at hlt
          exact False.elim (Rat.lt_irrefl hlt)
        · exact heq.symm
  · constructor
    · exact hfwd.2.2
    · intro htime
      rcases @Rat.le_total (T.Δt ^ 2) K.planckTimeSq with hle | hge
      · rcases (Rat.le_iff_lt_or_eq).mp hle with hlt | heq
        · have hrev := hfwd.1 hlt
          exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt htime.1)) hrev.1)
        · have hnull := hfwd.2.1 heq
          have hlt := htime.1
          rw [hnull.1] at hlt
          exact False.elim (Rat.lt_irrefl hlt)
      · rcases (Rat.le_iff_lt_or_eq).mp hge with hgt | heq
        · exact hgt
        · have hnull := hfwd.2.1 heq.symm
          have hlt := htime.1
          rw [hnull.1] at hlt
          exact False.elim (Rat.lt_irrefl hlt)

/-- A Mandelstam-floor timing spread over one light-travel distance distorts
spacetime by one factor. The gravitational `g₀₀` equals `-(1 - tₚ²/Δt²)`, so
the distortion read from the quantum timing and the distortion in the metric
are the same quantity. It is positive below the Planck time, zero at it, and
negative above it. -/
theorem distortion_bridges_scales (K : Constants) (T : Timing K)
    (hE : T.ΔE * T.Δt = K.hbar / 2)
    (hL : T.L = K.c * T.Δt) :
    g00 (T.metricShift K) = -(1 - K.planckTimeSq / T.Δt ^ 2) ∧
    (T.Δt ^ 2 < K.planckTimeSq → 0 < g00 (T.metricShift K)) ∧
    (T.Δt ^ 2 = K.planckTimeSq → g00 (T.metricShift K) = 0) ∧
    (K.planckTimeSq < T.Δt ^ 2 → g00 (T.metricShift K) < 0) := by
  have hshift := metricShift_eq_of_saturated K T hE hL
  have heq : g00 (T.metricShift K) = -(1 - K.planckTimeSq / T.Δt ^ 2) := by
    unfold g00
    rw [hshift]
  have hfwd := saturated_spread_order_by_planck K T hE hL
  have hdt2 : 0 < T.Δt ^ 2 := Rat.pow_pos T.Δt_pos
  have hdt2ne : T.Δt ^ 2 ≠ 0 := Rat.ne_of_gt hdt2
  have hbelow : T.Δt ^ 2 < K.planckTimeSq → 0 < g00 (T.metricShift K) := by
    intro h
    have hpos : 0 < g00 (T.metricShift K) * T.Δt ^ 2 := (hfwd.1 h).1
    rw [← Rat.zero_mul (T.Δt ^ 2)] at hpos
    exact (Rat.mul_lt_mul_right hdt2).mp hpos
  have hon : T.Δt ^ 2 = K.planckTimeSq → g00 (T.metricShift K) = 0 := by
    intro h
    have hzero : g00 (T.metricShift K) * T.Δt ^ 2 = 0 := (hfwd.2.1 h).1
    rcases (Rat.mul_eq_zero).mp hzero with hg | hdt
    · exact hg
    · exact False.elim (hdt2ne hdt)
  have habove : K.planckTimeSq < T.Δt ^ 2 → g00 (T.metricShift K) < 0 := by
    intro h
    have hneg : g00 (T.metricShift K) * T.Δt ^ 2 < 0 := (hfwd.2.2 h).1
    rw [← Rat.zero_mul (T.Δt ^ 2)] at hneg
    exact (Rat.mul_lt_mul_right hdt2).mp hneg
  exact ⟨heq, hbelow, hon, habove⟩

/-- For every timing the distortion `|δg₀₀|` is the whole model. Comparing it
with 1 decides the sign of `g₀₀`, the sign of `Δt − Δτ`, and whether the order
is indefinite. -/
theorem order_by_distortion (K : Constants) (T : Timing K) :
    (T.metricShift K < 1 ↔
      g00 (T.metricShift K) < 0 ∧
        0 < T.Δt - T.timeJitter K ∧
        ¬ T.orderIndefinite K) ∧
    (T.metricShift K = 1 ↔
      g00 (T.metricShift K) = 0 ∧
        T.Δt - T.timeJitter K = 0 ∧
        T.orderIndefinite K) ∧
    (1 < T.metricShift K ↔
      0 < g00 (T.metricShift K) ∧
        T.Δt - T.timeJitter K < 0 ∧
        T.orderIndefinite K) := by
  have hg_neg : g00 (T.metricShift K) < 0 ↔ T.metricShift K < 1 := by
    unfold g00
    rw [Rat.neg_sub, Rat.sub_lt_iff, Rat.zero_add]
  have hg_zero : g00 (T.metricShift K) = 0 ↔ T.metricShift K = 1 := by
    unfold g00
    rw [Rat.neg_sub]
    constructor
    · intro h
      have hsum := congrArg (· + 1) h
      simpa [Rat.sub_add_cancel, Rat.zero_add] using hsum
    · intro h
      rw [h, Rat.sub_self]
  have hg_pos : 0 < g00 (T.metricShift K) ↔ 1 < T.metricShift K := by
    unfold g00
    rw [Rat.neg_sub]
    exact (Rat.lt_iff_sub_pos 1 (T.metricShift K)).symm
  have hwindow_pos : 0 < T.Δt - T.timeJitter K ↔ T.metricShift K < 1 := by
    unfold timeJitter
    have hsub : 0 < T.Δt - T.metricShift K * T.Δt ↔ T.metricShift K * T.Δt < T.Δt :=
      (Rat.lt_iff_sub_pos (T.metricShift K * T.Δt) T.Δt).symm
    have hone : T.metricShift K * T.Δt < T.Δt ↔ T.metricShift K * T.Δt < 1 * T.Δt := by
      rw [Rat.one_mul]
    have hmul : T.metricShift K * T.Δt < 1 * T.Δt ↔ T.metricShift K < 1 :=
      Rat.mul_lt_mul_right T.Δt_pos
    exact (hsub.trans hone).trans hmul
  have hmul_eq : T.metricShift K * T.Δt = 1 * T.Δt ↔ T.metricShift K = 1 := by
    have h1 : T.metricShift K * T.Δt = 1 * T.Δt ↔
        T.metricShift K * T.Δt ≤ 1 * T.Δt ∧ 1 * T.Δt ≤ T.metricShift K * T.Δt :=
      Rat.le_antisymm_iff
    have h2 : T.metricShift K * T.Δt ≤ 1 * T.Δt ∧ 1 * T.Δt ≤ T.metricShift K * T.Δt ↔
        T.metricShift K ≤ 1 ∧ 1 ≤ T.metricShift K := by
      rw [Rat.mul_le_mul_right_iff T.Δt_pos, Rat.mul_le_mul_right_iff T.Δt_pos]
    have h3 : T.metricShift K ≤ 1 ∧ 1 ≤ T.metricShift K ↔ T.metricShift K = 1 :=
      Rat.le_antisymm_iff.symm
    exact (h1.trans h2).trans h3
  have hwindow_eq : T.Δt - T.timeJitter K = 0 ↔ T.metricShift K = 1 := by
    unfold timeJitter
    have hdiff : T.Δt - T.metricShift K * T.Δt = 0 ↔ T.Δt = T.metricShift K * T.Δt := by
      constructor
      · intro h
        have hsum := congrArg (· + T.metricShift K * T.Δt) h
        simpa [Rat.sub_add_cancel, Rat.zero_add] using hsum
      · intro h
        rw [← h, Rat.sub_self]
    have hcancel : T.Δt = T.metricShift K * T.Δt ↔ T.metricShift K = 1 := by
      have hflip : T.Δt = T.metricShift K * T.Δt ↔ T.metricShift K * T.Δt = 1 * T.Δt := by
        rw [Rat.one_mul]
        exact Iff.intro Eq.symm Eq.symm
      exact hflip.trans hmul_eq
    exact hdiff.trans hcancel
  have hwindow_neg : T.Δt - T.timeJitter K < 0 ↔ 1 < T.metricShift K := by
    unfold timeJitter
    have hsub : T.Δt - T.metricShift K * T.Δt < 0 ↔ T.Δt < T.metricShift K * T.Δt := by
      rw [Rat.sub_lt_iff, Rat.zero_add]
    have hone : T.Δt < T.metricShift K * T.Δt ↔ 1 * T.Δt < T.metricShift K * T.Δt := by
      rw [Rat.one_mul]
    have hmul : 1 * T.Δt < T.metricShift K * T.Δt ↔ 1 < T.metricShift K :=
      Rat.mul_lt_mul_right T.Δt_pos
    exact (hsub.trans hone).trans hmul
  have hdefinite : ¬ T.orderIndefinite K ↔ T.metricShift K < 1 := by
    unfold orderIndefinite
    exact Rat.not_le
  have hindef : T.orderIndefinite K ↔ 1 ≤ T.metricShift K := by
    unfold orderIndefinite
    exact Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨hg_neg.mpr h, hwindow_pos.mpr h, hdefinite.mpr h⟩
    · intro h
      exact hg_neg.mp h.1
  · constructor
    · intro h
      exact ⟨hg_zero.mpr h, hwindow_eq.mpr h, hindef.mpr (h.symm ▸ Rat.le_refl)⟩
    · intro h
      exact hg_zero.mp h.1
  · constructor
    · intro h
      exact ⟨hg_pos.mpr h, hwindow_neg.mpr h, hindef.mpr (Rat.le_of_lt h)⟩
    · intro h
      exact hg_pos.mp h.1

end Timing

end Temporal
