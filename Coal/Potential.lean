module

public import Coal.Reversible

/-!
One opinion of the voter model.  Let `B` be the set of places that do *not* hold the opinion, `q` its
mass and `T` a bound for all mean round trips `m x y + m y x`.  The potential is

  `pot B = (∑ x ∈ B, pi x * E_pi H_x - (1 / q) * ∑ x y ∈ B, pi x * pi y * m x y) / 2 - T * q * log q`.

The first part is the electrical energy of the paper, `E(eta_A) / (2 * (1 - pi A))`, written with mean
hitting times only.  If one place changes its opinion, `pot` changes by at most its slope times the
mass of the place, because `pot` is concave along the way.  The slopes add up to a drift of at most
`-(1 - q)`, the mass of the opinion.
-/

@[expose] public section

open Finset

namespace Coal

/-! ### Two bounds for the logarithm -/

theorem log_lower {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : s + s ^ 2 / 2 ≤ -Real.log (1 - s) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have h2 := sum_le_hasSum (range 2) (fun n _ => by positivity) h
  norm_num [sum_range_succ] at h2
  linarith

theorem log_upper {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    -Real.log (1 - s) ≤ s + s ^ 2 / 2 + s ^ 3 / (3 * (1 - s)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have h2 := (hasSum_nat_add_iff' 2).2 h
  have h3 := (hasSum_geometric_of_lt_one h0 h1).mul_left (s ^ 3 / 3)
  have h4 : -Real.log (1 - s) - ∑ i ∈ range 2, s ^ (i + 1) / ((i : ℝ) + 1) ≤
      s ^ 3 / 3 * (1 - s)⁻¹ := by
    refine hasSum_le (fun n => ?_) h2 h3
    have e : s ^ 3 / 3 * s ^ n = s ^ (n + 2 + 1) / 3 := by ring
    rw [e]
    push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  norm_num [sum_range_succ] at h4
  have e : s ^ 3 / (3 * (1 - s)) = s ^ 3 / 3 * (1 - s)⁻¹ := by
    rw [← div_div, div_eq_mul_inv]
  rw [e]
  linarith

/-- The part of the potential that is not linear is concave: it lies below its tangent. -/
theorem curve {a b Z T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) (hZa : Z ≤ a ^ 2 * T)
    (hZb : Z ≤ b ^ 2 * T) : Z / 2 * ((b - a) ^ 2 / (b * a ^ 2)) ≤
      T * (b * Real.log b - a * Real.log a - (b - a) * (1 + Real.log a)) := by
  rcases le_or_gt a b with hab | hab
  · set s := 1 - a / b with hs
    have h1 : 0 ≤ s := by
      rw [hs, sub_nonneg, div_le_one hb]
      exact hab
    have h2 : s < 1 := by
      have := div_pos ha hb
      rw [hs]
      linarith
    have h3 := log_lower h1 h2
    have e1 : 1 - s = a / b := by rw [hs]; ring
    have e2 : b - a = b * s := by rw [hs]; field_simp
    rw [e1, Real.log_div ha.ne' hb.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hb.le
    have h5 : b * s ^ 2 / 2 ≤ b * Real.log b - a * Real.log a - (b - a) * (1 + Real.log a) := by
      have : (b - a) * (1 + Real.log a) = b * s + b * Real.log a - a * Real.log a := by
        rw [← e2]; ring
      rw [this]
      linarith
    calc Z / 2 * ((b - a) ^ 2 / (b * a ^ 2))
        ≤ a ^ 2 * T / 2 * ((b - a) ^ 2 / (b * a ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T * (b * s ^ 2 / 2) := by
          rw [e2]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hT
  · set s := 1 - b / a with hs
    have h1 : 0 ≤ s := by
      rw [hs, sub_nonneg, div_le_one ha]
      exact hab.le
    have h2 : s < 1 := by
      have := div_pos hb ha
      rw [hs]
      linarith
    have h3 := log_upper h1 h2
    have e1 : 1 - s = b / a := by rw [hs]; ring
    have e2 : b = a * (1 - s) := by rw [e1]; field_simp
    rw [e1, Real.log_div hb.ne' ha.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hb.le
    have e3 : b * (s + s ^ 2 / 2 + s ^ 3 / (3 * (b / a))) = b * s + b * s ^ 2 / 2 + a * s ^ 3 / 3 := by
      field_simp
    rw [e3] at h4
    have h5 : b * s ^ 2 / 2 ≤ b * Real.log b - a * Real.log a - (b - a) * (1 + Real.log a) := by
      have e4 : b * Real.log b - a * Real.log a - (b - a) * (1 + Real.log a) =
          a * s + b * (Real.log b - Real.log a) := by
        have : b - a = -(a * s) := by rw [e2]; ring
        have h6 : (b - a) * (1 + Real.log a) = -(a * s) + (b - a) * Real.log a := by
          rw [mul_add, mul_one, this]
        rw [h6]
        ring
      rw [e4]
      have h7 : b * s + b * s ^ 2 / 2 + a * s ^ 3 / 3 + b * s ^ 2 / 2 ≤ a * s := by
        have h8 : 0 ≤ a * s ^ 3 := by positivity
        have h9 : b * s + b * s ^ 2 / 2 + a * s ^ 3 / 3 + b * s ^ 2 / 2 =
            a * s - 2 / 3 * (a * s ^ 3) := by
          rw [e2]
          ring
        linarith
      linarith
    calc Z / 2 * ((b - a) ^ 2 / (b * a ^ 2))
        ≤ b ^ 2 * T / 2 * ((b - a) ^ 2 / (b * a ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T * (b * s ^ 2 / 2) := by
          have : b - a = -(a * s) := by rw [e2]; ring
          rw [this]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hT

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] (C : Rev V) (m : V → V → ℝ) (T : ℝ)

/-! ### The potential -/

/-- The mass of `B` under the reversible law. -/
noncomputable def mass (B : Finset V) : ℝ := ∑ x ∈ B, C.pi x

/-- `∑ x ∈ B, pi x * E_pi H_x`. -/
noncomputable def farIn (B : Finset V) : ℝ := ∑ x ∈ B, C.pi x * C.far m x

/-- The mean hitting times inside `B`. -/
noncomputable def within (B : Finset V) : ℝ := ∑ x ∈ B, ∑ y ∈ B, C.pi x * C.pi y * m x y

/-- The potential of an opinion that is held by all places outside `B`. -/
noncomputable def pot (B : Finset V) : ℝ :=
  (C.farIn m B - C.within m B / C.mass B) / 2 - T * (C.mass B * Real.log (C.mass B))

/-- Round trips between `v` and the places in `B`. -/
noncomputable def trips (B : Finset V) (v : V) : ℝ := ∑ x ∈ B, C.pi x * (m x v + m v x)

/-- The slope of the potential when `B` gains or loses mass at `v`. -/
noncomputable def slope (B : Finset V) (v : V) : ℝ :=
  C.far m v / 2 + (C.within m B - C.mass B * C.trips m B v) / (2 * C.mass B ^ 2) -
    T * (1 + Real.log (C.mass B))

variable {C m T}

omit [DecidableEq V] in
theorem mass_nonneg (B : Finset V) : 0 ≤ C.mass B := sum_nonneg fun x _ => (C.pi_pos x).le

omit [DecidableEq V] in
theorem mass_pos {B : Finset V} (hB : B.Nonempty) : 0 < C.mass B := sum_pos (fun x _ => C.pi_pos x) hB

omit [DecidableEq V] in
theorem mass_le_one (B : Finset V) : C.mass B ≤ 1 := by
  rw [← C.pi_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun x _ _ => (C.pi_pos x).le

theorem mass_insert {B : Finset V} {v : V} (hv : v ∉ B) :
    C.mass (insert v B) = C.pi v + C.mass B := sum_insert hv

theorem farIn_insert {B : Finset V} {v : V} (hv : v ∉ B) :
    C.farIn m (insert v B) = C.pi v * C.far m v + C.farIn m B := sum_insert hv

theorem within_insert (hd : ∀ z, m z z = 0) {B : Finset V} {v : V} (hv : v ∉ B) :
    C.within m (insert v B) = C.within m B + C.pi v * C.trips m B v := by
  unfold within trips
  rw [sum_insert hv]
  simp only [sum_insert hv, hd, mul_zero, zero_add, sum_add_distrib]
  have h1 : ∑ x ∈ B, C.pi x * C.pi v * m x v + ∑ y ∈ B, C.pi v * C.pi y * m v y =
      C.pi v * ∑ x ∈ B, C.pi x * (m x v + m v x) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  linarith

omit [DecidableEq V] in
theorem within_nonneg (h0 : ∀ x z, 0 ≤ m x z) (B : Finset V) : 0 ≤ C.within m B :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_pos (C.pi_pos x) (C.pi_pos y)).le (h0 x y)

omit [DecidableEq V] in
theorem trips_le (hT : ∀ x y, m x y + m y x ≤ T) (B : Finset V) (v : V) :
    C.trips m B v ≤ C.mass B * T := by
  unfold trips mass
  rw [sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hT x v) (C.pi_pos x).le

omit [DecidableEq V] in
/-- What the paper calls `E(zeta)`: it is at most the square of the mass times `T`. -/
theorem gap_le (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T) (B : Finset V) (v : V) :
    C.mass B * C.trips m B v - C.within m B ≤ C.mass B ^ 2 * T := by
  have h1 := mul_le_mul_of_nonneg_left (trips_le (C := C) hT B v) (mass_nonneg (C := C) B)
  have h2 := within_nonneg (C := C) h0 B
  nlinarith

/-- **`B` gains a place**: the potential changes by at most the slope times the mass. -/
theorem pot_insert (hm : C.IsHit m) (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T)
    {B : Finset V} (hB : B.Nonempty) {v : V} (hv : v ∉ B) :
    C.pot m T (insert v B) - C.pot m T B ≤ C.pi v * C.slope m T B v := by
  have hT0 : 0 ≤ T := by have := hT v v; rw [hm.diag] at this; linarith
  have hq := mass_pos (C := C) hB
  have hp := C.pi_pos v
  have hZ := gap_le (C := C) h0 hT B v
  unfold pot slope
  rw [mass_insert hv, farIn_insert hv, within_insert hm.diag hv]
  set q := C.mass B
  set p := C.pi v
  set W := C.within m B
  set w := C.trips m B v
  have hZb : q * w - W ≤ (p + q) ^ 2 * T := hZ.trans (mul_le_mul_of_nonneg_right (by nlinarith) hT0)
  have h := curve hq (show 0 < p + q by linarith) hT0 hZ hZb
  have e1 : p + q - q = p := by ring
  have e2 : (q * w - W) / 2 * (p ^ 2 / ((p + q) * q ^ 2)) =
      (W / q - (W + p * w) / (p + q)) / 2 - p * ((W - q * w) / (2 * q ^ 2)) := by
    field_simp
    ring
  rw [e1, e2] at h
  have e3 : (p * C.far m v + C.farIn m B - (W + p * w) / (p + q)) / 2 - (C.farIn m B - W / q) / 2 =
      (W / q - (W + p * w) / (p + q)) / 2 + p * C.far m v / 2 := by ring
  have e4 : p * (C.far m v / 2 + (W - q * w) / (2 * q ^ 2) - T * (1 + Real.log q)) =
      p * C.far m v / 2 + p * ((W - q * w) / (2 * q ^ 2)) - T * (p * (1 + Real.log q)) := by ring
  rw [e4]
  have e5 : T * ((p + q) * Real.log (p + q) - q * Real.log q - p * (1 + Real.log q)) =
      T * ((p + q) * Real.log (p + q)) - T * (q * Real.log q) - T * (p * (1 + Real.log q)) := by ring
  rw [e5] at h
  linarith

/-- **`B` loses a place.** -/
theorem pot_erase (hm : C.IsHit m) (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T)
    {B : Finset V} {v : V} (hv : v ∈ B) :
    C.pot m T (B.erase v) - C.pot m T B ≤ -(C.pi v * C.slope m T B v) := by
  have hT0 : 0 ≤ T := by have := hT v v; rw [hm.diag] at this; linarith
  have hp := C.pi_pos v
  obtain ⟨B', hv', rfl⟩ : ∃ B', v ∉ B' ∧ B = insert v B' :=
    ⟨B.erase v, notMem_erase v B, (insert_erase hv).symm⟩
  rw [erase_insert hv']
  have ht : C.trips m (insert v B') v = C.trips m B' v := by
    unfold trips
    rw [sum_insert hv', hm.diag]
    ring
  rcases B'.eq_empty_or_nonempty with rfl | hB'
  · have e : C.trips m ∅ v = 0 := by simp [trips]
    have e0 : C.mass ∅ = 0 := by simp [mass]
    have e1 : C.farIn m ∅ = 0 := by simp [farIn]
    have e2 : C.within m ∅ = 0 := by simp [within]
    unfold pot slope
    rw [ht, mass_insert hv', farIn_insert hv', within_insert hm.diag hv', e, e0, e1, e2]
    simp only [add_zero, mul_zero, sub_zero, zero_div, zero_mul]
    have : 0 ≤ T * C.pi v := mul_nonneg hT0 hp.le
    linarith
  · have hq' := mass_pos (C := C) hB'
    have hZ := gap_le (C := C) h0 hT B' v
    unfold pot slope
    rw [ht, mass_insert hv', farIn_insert hv', within_insert hm.diag hv']
    set q' := C.mass B'
    set p := C.pi v
    set W' := C.within m B'
    set w := C.trips m B' v
    have e0 : (p + q') * w - (W' + p * w) = q' * w - W' := by ring
    have hZa : (p + q') * w - (W' + p * w) ≤ (p + q') ^ 2 * T := by
      rw [e0]
      exact hZ.trans (mul_le_mul_of_nonneg_right (by nlinarith) hT0)
    have h := curve (show 0 < p + q' by linarith) hq' hT0 hZa (by rw [e0]; exact hZ)
    have e1 : q' - (p + q') = -p := by ring
    have e2 : ((p + q') * w - (W' + p * w)) / 2 * ((-p) ^ 2 / (q' * (p + q') ^ 2)) =
        ((W' + p * w) / (p + q') - W' / q') / 2 +
          p * ((W' + p * w - (p + q') * w) / (2 * (p + q') ^ 2)) := by
      field_simp
      ring
    rw [e1, e2] at h
    have e4 : p * (C.far m v / 2 + (W' + p * w - (p + q') * w) / (2 * (p + q') ^ 2) -
        T * (1 + Real.log (p + q'))) = p * C.far m v / 2 +
          p * ((W' + p * w - (p + q') * w) / (2 * (p + q') ^ 2)) -
            T * (p * (1 + Real.log (p + q'))) := by ring
    rw [e4]
    have e5 : T * (q' * Real.log q' - (p + q') * Real.log (p + q') -
        -p * (1 + Real.log (p + q'))) = T * (q' * Real.log q') -
          T * ((p + q') * Real.log (p + q')) + T * (p * (1 + Real.log (p + q'))) := by ring
    rw [e5] at h
    linarith

/-! ### The electrical part -/

/-- The mean hitting times of the places in `B`, with a minus sign.  Up to a constant this is the
voltage when `B` is charged. -/
noncomputable def volt (C : Rev V) (m : V → V → ℝ) (B : Finset V) (x : V) : ℝ :=
  -∑ y ∈ B, C.pi y * m x y

theorem L_volt (hm : C.IsHit m) (B : Finset V) (x : V) :
    C.L (C.volt m B) x = (if x ∈ B then 1 else 0) - C.mass B := by
  have h1 : C.L (C.volt m B) x = -∑ z ∈ B, C.pi z * C.L (fun y => m y z) x := by
    unfold L
    simp only [mul_sum]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold volt
    rw [neg_sub_neg, ← sum_sub_distrib, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun z _ => by ring
  have h2 : ∀ z, C.pi z * C.L (fun y => m y z) x = C.pi z - if x = z then 1 else 0 := by
    intro z
    have := C.pi_pos z
    rw [hm.L_eq]
    field_simp
  rw [h1]
  simp only [h2, sum_sub_distrib, sum_ite_eq]
  unfold mass
  ring

/-- The mean of `f` over `B`, not divided by the mass. -/
theorem E_ind (f : V → ℝ) (B : Finset V) :
    C.E (fun x => f x * if x ∈ B then 1 else 0) = ∑ x ∈ B, C.pi x * f x := by
  unfold E
  simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

omit [DecidableEq V] in
theorem E_volt (B : Finset V) : C.E (C.volt m B) = -C.farIn m B := by
  unfold E volt farIn far E
  simp only [mul_neg, sum_neg_distrib, mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- The energy is not negative. -/
theorem within_le (hm : C.IsHit m) (B : Finset V) : C.within m B ≤ C.mass B * C.farIn m B := by
  have h := C.form_nonneg (C.volt m B)
  have e : (fun x => C.volt m B x * C.L (C.volt m B) x) = fun x =>
      C.volt m B x * (if x ∈ B then 1 else 0) - C.mass B * C.volt m B x := by
    funext x
    rw [L_volt hm]
    ring
  rw [e, C.E_sub, C.E_smul, E_ind, show C.E (fun x => C.volt m B x) = C.E (C.volt m B) from rfl,
    E_volt] at h
  have h2 : ∑ x ∈ B, C.pi x * C.volt m B x = -C.within m B := by
    unfold volt within
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_neg, mul_sum]
    congr 1
    exact sum_congr rfl fun y _ => by ring
  rw [h2] at h
  linarith

theorem pot_nonneg (hm : C.IsHit m) (hT0 : 0 ≤ T) (B : Finset V) : 0 ≤ C.pot m T B := by
  unfold pot
  have h1 := mass_nonneg (C := C) B
  have h2 := mass_le_one (C := C) B
  have h3 : C.mass B * Real.log (C.mass B) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1 (Real.log_nonpos h1 h2)
  have h4 : C.within m B / C.mass B ≤ C.farIn m B := by
    rcases h1.eq_or_lt with h | h
    · have hB : B = ∅ := by
        by_contra hne
        exact (mass_pos (C := C) (ne_empty_iff_nonempty.1 hne)).ne h
      subst hB
      simp [within, farIn]
    · rw [div_le_iff₀ h, mul_comm]
      exact within_le hm B
  have h5 := mul_nonpos_of_nonneg_of_nonpos hT0 h3
  linarith

/-- The mean time from a random place to `v`, compared with the mean time in the other direction. -/
theorem far_sub (hm : C.IsHit m) (x v : V) : C.far m x - m v x = C.far m v - m x v := by
  have h1 := hm.form_eq v fun y => m y x
  have h2 := hm.form_eq x fun y => m y v
  have h3 := C.form_symm (fun y => m y x) fun y => m y v
  unfold far
  linarith

/-- The slope is the voltage, up to a factor and a constant. -/
theorem slope_eq (hm : C.IsHit m) {B : Finset V} (hB : B.Nonempty) (v : V) :
    C.slope m T B v = (C.mass B)⁻¹ * C.volt m B v + (C.farIn m B / (2 * C.mass B) +
      C.within m B / (2 * C.mass B ^ 2) - T * (1 + Real.log (C.mass B))) := by
  have hq := mass_pos (C := C) hB
  have h1 : C.trips m B v = C.mass B * C.far m v - C.farIn m B - 2 * C.volt m B v := by
    unfold trips mass farIn volt
    rw [sum_mul, mul_neg, sub_neg_eq_add, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have := far_sub hm x v
    have e : m x v = C.far m v - C.far m x + m v x := by linarith
    rw [e]
    ring
  unfold slope
  rw [h1]
  field_simp
  ring

/-- **The drift.**  The place `v` takes the opinion of `y` at rate `q v y`.  The potential then
decreases, on average, at a rate that is at least the mass of the places that hold the opinion. -/
theorem pot_drift (hm : C.IsHit m) (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T)
    {B : Finset V} (hB : B.Nonempty) :
    ∑ v, ∑ y, C.q v y * (C.pot m T (if y ∈ B then insert v B else B.erase v) - C.pot m T B) ≤
      -(1 - C.mass B) := by
  set ind : V → ℝ := fun x => if x ∈ B then 1 else 0 with hind
  have hq := mass_pos (C := C) hB
  have h1 : ∀ v y, C.q v y * (C.pot m T (if y ∈ B then insert v B else B.erase v) - C.pot m T B) ≤
      C.pi v * (C.slope m T B v * -(C.q v y * (ind v - ind y))) := by
    intro v y
    have key : C.pot m T (if y ∈ B then insert v B else B.erase v) - C.pot m T B ≤
        C.pi v * C.slope m T B v * (ind y - ind v) := by
      by_cases hy : y ∈ B <;> by_cases hv : v ∈ B
      · simp [hind, hy, hv]
      · simp only [hind, hy, hv, ite_true, ite_false, sub_zero, mul_one]
        exact pot_insert hm h0 hT hB hv
      · simp only [hind, hy, hv, ite_true, ite_false, zero_sub, mul_neg, mul_one]
        exact pot_erase hm h0 hT hv
      · simp [hind, hy, hv]
    calc _ ≤ C.q v y * (C.pi v * C.slope m T B v * (ind y - ind v)) :=
          mul_le_mul_of_nonneg_left key (C.q_nonneg v y)
      _ = _ := by ring
  have h2 : ∑ v, ∑ y, C.pi v * (C.slope m T B v * -(C.q v y * (ind v - ind y))) =
      -C.E (fun v => C.slope m T B v * C.L ind v) := by
    unfold E L
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    beta_reduce
    rw [mul_sum, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by ring
  have h3 : C.L (C.slope m T B) = fun v => (C.mass B)⁻¹ * (ind v - C.mass B) := by
    funext v
    have e : C.slope m T B = fun v => (C.mass B)⁻¹ * C.volt m B v + (C.farIn m B / (2 * C.mass B) +
      C.within m B / (2 * C.mass B ^ 2) - T * (1 + Real.log (C.mass B))) := by
      funext v
      exact slope_eq hm hB v
    rw [e, C.L_add, C.L_smul, show C.L (fun y => C.volt m B y) v = C.L (C.volt m B) v from rfl,
      L_volt hm]
    simp [L, hind]
  have h4 : C.E (fun v => C.slope m T B v * C.L ind v) = 1 - C.mass B := by
    rw [C.form_symm, h3]
    have e : (fun x => ind x * ((C.mass B)⁻¹ * (ind x - C.mass B))) = fun x =>
        ((C.mass B)⁻¹ * (1 - C.mass B)) * if x ∈ B then 1 else 0 := by
      funext x
      simp only [hind]
      split_ifs <;> ring
    rw [e, E_ind, ← sum_mul]
    change C.mass B * _ = _
    field_simp
  calc _ ≤ ∑ v, ∑ y, C.pi v * (C.slope m T B v * -(C.q v y * (ind v - ind y))) :=
        sum_le_sum fun v _ => sum_le_sum fun y _ => h1 v y
    _ = _ := by rw [h2, h4]

/-! ### The potential at the start -/

/-- The electrical part, for any set: at most `p ^ 2 * q ^ 2 * T`, where `q` is the mass of `B` and
`p = 1 - q`. -/
theorem energy_le (hm : C.IsHit m) (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T)
    (B : Finset V) : C.mass B * C.farIn m B - C.within m B ≤
      (1 - C.mass B) ^ 2 * C.mass B ^ 2 * T := by
  set q := C.mass B with hq
  have hp : C.mass Bᶜ = 1 - q := by
    have : C.mass B + C.mass Bᶜ = 1 := by
      unfold mass
      rw [sum_add_sum_compl, C.pi_sum]
    linarith
  -- the mean times from `Bᶜ` to `B`, and from `B` to `Bᶜ`
  set X := ∑ x ∈ Bᶜ, ∑ y ∈ B, C.pi x * C.pi y * m x y with hX
  set Y := ∑ x ∈ B, ∑ y ∈ Bᶜ, C.pi x * C.pi y * m x y with hY
  have h1 : C.farIn m B = C.within m B + X := by
    have e : C.farIn m B = ∑ x, ∑ y ∈ B, C.pi x * C.pi y * m x y := by
      unfold farIn far E
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e, ← sum_add_sum_compl B]
    rfl
  have h2 : ∀ A : Finset V, C.within m A + ∑ x ∈ A, ∑ y ∈ Aᶜ, C.pi x * C.pi y * m x y =
      C.mass A * C.kemeny m := by
    intro A
    unfold within mass
    rw [← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_add_sum_compl, ← hm.kemeny_eq x, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have h3 := h2 B
  have h4 := h2 Bᶜ
  rw [compl_compl, hp] at h4
  have h5 : X + Y ≤ (1 - q) * q * T := by
    have e : Y = ∑ x ∈ Bᶜ, ∑ y ∈ B, C.pi x * C.pi y * m y x := by
      rw [hY, sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e, hX, ← sum_add_distrib, ← hp, hq]
    unfold mass
    rw [sum_mul_sum, sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib, sum_mul]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hT x y) (mul_pos (C.pi_pos x) (C.pi_pos y)).le
  have h6 := within_nonneg (C := C) h0 B
  have h7 := within_nonneg (C := C) h0 Bᶜ
  have h8 : 0 ≤ q := mass_nonneg B
  have h9 : q ≤ 1 := mass_le_one B
  have e : q * C.farIn m B - C.within m B =
      (1 - q) * q * (X + Y) - (1 - q) ^ 2 * C.within m B - q ^ 2 * C.within m Bᶜ := by
    rw [h1]
    have e1 : Y = q * C.kemeny m - C.within m B := by linarith
    have e2 : X = (1 - q) * C.kemeny m - C.within m Bᶜ := by linarith
    rw [e1, e2]
    ring
  rw [e]
  have h10 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (sub_nonneg.2 h9) h8)
  have h11 := mul_nonneg (sq_nonneg (1 - q)) h6
  have h12 := mul_nonneg (sq_nonneg q) h7
  calc _ ≤ (1 - q) * q * ((1 - q) * q * T) := by linarith
    _ = _ := by ring

/-- **The potential of an opinion with mass `p`** is at most `(p - 2 / 3 * p ^ 3) * T`. -/
theorem pot_le (hm : C.IsHit m) (h0 : ∀ x z, 0 ≤ m x z) (hT : ∀ x y, m x y + m y x ≤ T)
    (hT0 : 0 ≤ T) (B : Finset V) : C.pot m T B ≤
      ((1 - C.mass B) - 2 / 3 * (1 - C.mass B) ^ 3) * T := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have e : C.pot m T ∅ = 0 := by simp [pot, mass, farIn, within]
    have e1 : C.mass ∅ = 0 := by simp [mass]
    rw [e, e1]
    linarith
  · have hq := mass_pos (C := C) hB
    have h1 := energy_le hm h0 hT B
    have h2 := mass_le_one (C := C) B
    have h3 := log_upper (sub_nonneg.2 h2) (by linarith : 1 - C.mass B < 1)
    unfold pot
    set q := C.mass B
    have e1 : 1 - (1 - q) = q := by ring
    rw [e1] at h3
    have h4 : (C.farIn m B - C.within m B / q) / 2 ≤ T * ((1 - q) ^ 2 * q / 2) := by
      have e2 : (C.farIn m B - C.within m B / q) / 2 = (q * C.farIn m B - C.within m B) / (2 * q) := by
        field_simp
      rw [e2, div_le_iff₀ (by linarith)]
      calc _ ≤ _ := h1
        _ = _ := by ring
    have h5 : q * -Real.log q ≤ q * ((1 - q) + (1 - q) ^ 2 / 2) + (1 - q) ^ 3 / 3 := by
      calc _ ≤ q * ((1 - q) + (1 - q) ^ 2 / 2 + (1 - q) ^ 3 / (3 * q)) :=
            mul_le_mul_of_nonneg_left h3 hq.le
        _ = _ := by field_simp
    have h6 := mul_le_mul_of_nonneg_left h5 hT0
    calc _ = (C.farIn m B - C.within m B / q) / 2 + T * (q * -Real.log q) := by ring
      _ ≤ T * ((1 - q) ^ 2 * q / 2) + T * (q * ((1 - q) + (1 - q) ^ 2 / 2) + (1 - q) ^ 3 / 3) :=
          add_le_add h4 h6
      _ = _ := by ring

end Rev

end Coal
