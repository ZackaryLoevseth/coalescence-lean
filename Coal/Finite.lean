import Coal.Theorem

/-!
Checks of the definitions.  For an irreducible chain the mean hitting times are finite, and they are
the unique solution of the first-step equations.  Kemeny's constant is finite, and it does not depend
on the starting place.
-/

open MeasureTheory Finset Function
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Rev V}

/-- The walk can go from every place to every other place. -/
def Rev.Irreducible (C : Rev V) : Prop := ∀ x y, Relation.ReflTransGen (fun a b => 0 < C.q a b) x y

omit [DecidableEq V] in
/-- Minimum principle: a function that is superharmonic away from `z` has its minimum at `z`. -/
theorem nonneg_of_L (hC : C.Irreducible) {g : V → ℝ} {z : V} (hg : ∀ x, x ≠ z → 0 ≤ C.L g x)
    (hz : 0 ≤ g z) (x : V) : 0 ≤ g x := by
  obtain ⟨w, -, hw⟩ := exists_min_image univ g ⟨x, mem_univ x⟩
  refine le_trans ?_ (hw x (mem_univ x))
  by_contra hneg
  have hneg' : g w < 0 := not_le.1 hneg
  have h1 : ∀ y, Relation.ReflTransGen (fun a b => 0 < C.q a b) w y → g y = g w := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail a b _ hab ih =>
      have haz : a ≠ z := by
        rintro rfl
        linarith
      have h2 : ∀ y ∈ (univ : Finset V), C.q a y * (g a - g y) ≤ 0 := fun y _ =>
        mul_nonpos_of_nonneg_of_nonpos (C.q_nonneg a y) (by linarith [hw y (mem_univ y)])
      have h3 : ∑ y, C.q a y * (g a - g y) = 0 := le_antisymm (sum_nonpos h2) (hg a haz)
      have h4 := (sum_eq_zero_iff_of_nonpos h2).1 h3 b (mem_univ b)
      have h5 := (mul_eq_zero.1 h4).resolve_left hab.ne'
      linarith
  have := h1 z (hC w z)
  linarith

theorem Rev.IsHit.nonneg {m : V → V → ℝ} (hm : C.IsHit m) (hC : C.Irreducible) (x z : V) :
    0 ≤ m x z :=
  nonneg_of_L hC (g := fun y => m y z) (z := z)
    (fun x hx => by rw [hm.step x z hx]; exact zero_le_one) (hm.diag z).ge x

/-- The first-step equations have at most one solution. -/
theorem Rev.IsHit.unique {m m' : V → V → ℝ} (hm : C.IsHit m) (hm' : C.IsHit m')
    (hC : C.Irreducible) : m = m' := by
  have key : ∀ {m m' : V → V → ℝ}, C.IsHit m → C.IsHit m' → ∀ x z, m x z ≤ m' x z := by
    intro m m' hm hm' x z
    have h1 := nonneg_of_L hC (g := fun y => m' y z + (-1) * m y z) (z := z) (fun x hx => by
      rw [C.L_add, C.L_smul, hm.step x z hx, hm'.step x z hx]
      norm_num) (by rw [hm.diag, hm'.diag]; norm_num) x
    linarith
  funext x z
  exact le_antisymm (key hm hm' x z) (key hm' hm x z)

/-- The first-step equations have a solution. -/
theorem exists_isHit (hC : C.Irreducible) : ∃ m, C.IsHit m := by
  have h1 : ∀ z, ∃ f : V → ℝ, f z = 0 ∧ ∀ x, x ≠ z → C.L f x = 1 := by
    intro z
    let Φ : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
      { toFun := fun f x => if x = z then f z else C.L f x
        map_add' := fun f g => by
          funext x
          have := C.L_add f g x
          simp only [Pi.add_apply]
          split_ifs
          · rfl
          · exact this
        map_smul' := fun c f => by
          funext x
          have := C.L_smul c f x
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs
          · rfl
          · exact this }
    have hΦ : ∀ f x, Φ f x = if x = z then f z else C.L f x := fun _ _ => rfl
    have hinj : Injective Φ := by
      refine (injective_iff_map_eq_zero Φ).2 fun f hf => ?_
      have h2 : ∀ x, (if x = z then f z else C.L f x) = 0 := fun x => by
        rw [← hΦ, hf]
        rfl
      have h3 : f z = 0 := by simpa using h2 z
      have h4 : ∀ x, x ≠ z → C.L f x = 0 := fun x hx => by simpa [hx] using h2 x
      funext x
      have h5 := nonneg_of_L hC (g := f) (z := z) (fun x hx => (h4 x hx).ge) h3.ge x
      have h6 := nonneg_of_L hC (g := fun y => (-1) * f y) (z := z)
        (fun x hx => by rw [C.L_smul, h4 x hx, mul_zero]) (by rw [h3, mul_zero]) x
      rw [Pi.zero_apply]
      linarith
    obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.1 hinj fun x => if x = z then 0 else 1
    have h2 : ∀ x, (if x = z then f z else C.L f x) = if x = z then 0 else 1 := fun x => by
      rw [← hΦ, hf]
    exact ⟨f, by simpa using h2 z, fun x hx => by simpa [hx] using h2 x⟩
  choose f hf0 hf1 using h1
  exact ⟨fun x z => f z x, fun z => hf0 z, fun x z hxz => hf1 z x hxz⟩

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- **The mean hitting times of the process solve the first-step equations**, for an irreducible
chain. -/
theorem meanHit_walk (hC : C.Irreducible) {m : V → V → ℝ} (hm : C.IsHit m) (x z : V) :
    meanHit (walkRate C) {z} x = ENNReal.ofReal (m x z) := by
  have hpart : ∀ N x z, part (walkRate C) {z} N x ≤ ENNReal.ofReal (m x z) := by
    intro N
    induction N with
    | zero =>
      intro x z
      rw [part_zero]
      exact zero_le
    | succ N ih =>
      intro x z
      by_cases hxz : x = z
      · rw [part_of_mem (A := {z}) hxz]
        exact zero_le
      · have h1 := hm.step x z hxz
        have h2 : C.L (fun y => m y z) x = C.out x * m x z - ∑ y, C.q x y * m y z := by
          unfold Rev.L Rev.out
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun y _ => by ring
        have h3 : 0 ≤ ∑ y, C.q x y * m y z :=
          sum_nonneg fun y _ => mul_nonneg (C.q_nonneg x y) (hm.nonneg hC y z)
        have h0 : 0 < C.out x := by
          rcases (Rev.out_nonneg (C := C) x).eq_or_lt with h | h
          · rw [h2, ← h] at h1
            linarith
          · exact h
        have hne : walkRate C x Set.univ ≠ 0 := by
          rw [walkRate_univ]
          exact (ENNReal.ofReal_pos.2 h0).ne'
        rw [part_succ (A := {z}) hxz, lintegral_jump hne, lintegral_walkRate, walkRate_univ]
        have h4 : ∑ y, ENNReal.ofReal (C.q x y) * part (walkRate C) {z} N y ≤
            ENNReal.ofReal (∑ y, C.q x y * m y z) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (C.q_nonneg x y) (hm.nonneg hC y z)]
          refine sum_le_sum fun y _ => ?_
          rw [ENNReal.ofReal_mul (C.q_nonneg x y)]
          exact mul_le_mul_right (ih y z) _
        have h5 : m x z = (C.out x)⁻¹ + (C.out x)⁻¹ * ∑ y, C.q x y * m y z := by
          rw [h2] at h1
          field_simp
          linarith
        rw [h5, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos h0]
        exact add_le_add_right (mul_le_mul_right h4 _) _
  have hle : ∀ x z, before₁ C x z ≤ ENNReal.ofReal (m x z) := by
    intro x z
    unfold before₁
    rw [mean_spent_eq_iSup (walk_ne_top C)]
    exact iSup_le fun N => hpart N x z
  have hfin : ∀ x z, before₁ C x z ≠ ∞ := fun x z => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle x z)
  have h1 := (isHit hfin).unique hm hC
  have h2 := congrFun (congrFun h1 x) z
  rw [meanHit_eq (walk_ne_top C) (hfin x z), ← h2]
  exact (ENNReal.ofReal_toReal (hfin x z)).symm

/-- For an irreducible chain Kemeny's constant is finite. -/
theorem kemenyTime_lt_top (hC : C.Irreducible) : kemenyTime C < ∞ := by
  obtain ⟨m, hm⟩ := exists_isHit hC
  unfold kemenyTime
  refine ENNReal.sum_lt_top.2 fun x _ => ENNReal.sum_lt_top.2 fun z _ => ?_
  rw [meanHit_walk hC hm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- For an irreducible chain the mean coalescence time is finite. -/
theorem mergeTime_lt_top (hC : C.Irreducible) (A : Finset V) : mergeTime C A < ∞ :=
  (mergeTime_le C A).trans_lt (ENNReal.mul_lt_top (by norm_num) (kemenyTime_lt_top hC))

/-- Kemeny's constant is the mean time to a random place from *any* starting place `x`. -/
theorem kemenyTime_eq (hC : C.Irreducible) (x : V) :
    kemenyTime C = ∑ z, ENNReal.ofReal (C.pi z) * meanHit (walkRate C) {z} x := by
  obtain ⟨m, hm⟩ := exists_isHit hC
  have h0 : ∀ x z, 0 ≤ m x z := hm.nonneg hC
  have h1 : kemenyTime C = ENNReal.ofReal (C.kemeny m) := by
    unfold kemenyTime Rev.kemeny
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => sum_nonneg fun z _ =>
      mul_nonneg (mul_pos (C.pi_pos x) (C.pi_pos z)).le (h0 x z)]
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ =>
      mul_nonneg (mul_pos (C.pi_pos x) (C.pi_pos z)).le (h0 x z)]
    refine sum_congr rfl fun z _ => ?_
    rw [meanHit_walk hC hm, ENNReal.ofReal_mul (mul_pos (C.pi_pos x) (C.pi_pos z)).le]
  rw [h1, ← hm.kemeny_eq x, ENNReal.ofReal_sum_of_nonneg fun z _ =>
    mul_nonneg (C.pi_pos z).le (h0 x z)]
  refine sum_congr rfl fun z _ => ?_
  rw [meanHit_walk hC hm, ENNReal.ofReal_mul (C.pi_pos z).le]

end Coal
