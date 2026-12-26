module

public import Coal.Reversible

/-!
The operator `D b f = L f + b f / h` ("walk, and die at `x` at rate `b / h x`"), the minimum
principle for it, and its inverse, the Green operator, with a positive symmetric kernel that is at
most `min (c b x) (c b y)`, where `c b x = h x - 1 + 2 / b`.
-/

@[expose] public section

open Finset

namespace Coal

namespace Rev

variable {V : Type*} [Fintype V] [DecidableEq V] (C : Rev V) (h : V → ℝ)

/-- Walk with generator `-L` and die at `x` at rate `b / h x`. -/
noncomputable def D (b : ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := C.L f x + b * (f x / h x)
  map_add' f g := by
    funext x
    have := C.L_add f g x
    simp only [Pi.add_apply]
    rw [show C.L (f + g) x = C.L (fun y => f y + g y) x from rfl, this]
    ring
  map_smul' c f := by
    funext x
    have := C.L_smul c f x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show C.L (c • f) x = C.L (fun y => c * f y) x from rfl, this]
    ring

/-- The Green operator, the inverse of `D b`. -/
noncomputable def R (b : ℝ) : (V → ℝ) → V → ℝ := Function.invFun (C.D h b)

/-- The Green kernel with pole `y`. -/
noncomputable def rho (b : ℝ) (y : V) : V → ℝ := C.R h b fun x => (if x = y then 1 else 0) / C.pi y

variable {C h} {b : ℝ}

theorem D_apply (f : V → ℝ) (x : V) : C.D h b f x = C.L f x + b * (f x / h x) := rfl

/-- **Minimum principle.** -/
theorem nonneg_of_D (hb : 0 < b) (hh : ∀ x, 0 < h x) {f : V → ℝ} (hf : ∀ x, 0 ≤ C.D h b f x) (x : V) :
    0 ≤ f x := by
  obtain ⟨z, -, hz⟩ := exists_min_image univ f ⟨x, mem_univ x⟩
  by_contra hx
  have h1 : f z < 0 := lt_of_le_of_lt (hz x (mem_univ x)) (not_le.1 hx)
  have h2 := hf z
  rw [D_apply] at h2
  have h3 : C.L f z ≤ 0 := sum_nonpos fun y _ =>
    mul_nonpos_of_nonneg_of_nonpos (C.q_nonneg z y) (by linarith [hz y (mem_univ y)])
  have h4 : b * (f z / h z) < 0 := mul_neg_of_pos_of_neg hb (div_neg_of_neg_of_pos h1 (hh z))
  linarith

theorem D_le_imp (hb : 0 < b) (hh : ∀ x, 0 < h x) {f g : V → ℝ}
    (hfg : ∀ x, C.D h b f x ≤ C.D h b g x) (x : V) : f x ≤ g x := by
  have := nonneg_of_D (C := C) hb hh (f := g - f) (fun x => by
    rw [map_sub, Pi.sub_apply]
    linarith [hfg x]) x
  rw [Pi.sub_apply] at this
  linarith

theorem D_injective (hb : 0 < b) (hh : ∀ x, 0 < h x) : Function.Injective (C.D h b) := by
  intro f g hfg
  funext x
  exact le_antisymm (D_le_imp hb hh (fun x => (congrFun hfg x).le) x)
    (D_le_imp hb hh (fun x => (congrFun hfg x).ge) x)

theorem D_R (hb : 0 < b) (hh : ∀ x, 0 < h x) (g : V → ℝ) : C.D h b (C.R h b g) = g :=
  Function.rightInverse_invFun
    (LinearMap.injective_iff_surjective.1 (D_injective hb hh)) g

theorem R_nonneg (hb : 0 < b) (hh : ∀ x, 0 < h x) {g : V → ℝ} (hg : ∀ x, 0 ≤ g x) (x : V) :
    0 ≤ C.R h b g x :=
  nonneg_of_D hb hh (fun x => by rw [D_R hb hh]; exact hg x) x

theorem R_add (hb : 0 < b) (hh : ∀ x, 0 < h x) (f g : V → ℝ) :
    C.R h b (f + g) = C.R h b f + C.R h b g := by
  apply D_injective (C := C) hb hh
  rw [map_add, D_R hb hh, D_R hb hh, D_R hb hh]

theorem form_D (f g : V → ℝ) : C.E (fun x => f x * C.D h b g x) =
    C.E (fun x => f x * C.L g x) + b * C.E (fun x => f x * g x / h x) := by
  rw [← C.E_smul, ← C.E_add]
  congr 1
  funext x
  rw [D_apply]
  ring

theorem form_D_symm (f g : V → ℝ) :
    C.E (fun x => f x * C.D h b g x) = C.E (fun x => g x * C.D h b f x) := by
  rw [form_D, form_D, C.form_symm]
  congr 3
  funext x
  ring

theorem D_rho (hb : 0 < b) (hh : ∀ x, 0 < h x) (y : V) :
    C.D h b (C.rho h b y) = fun x => (if x = y then 1 else 0) / C.pi y := D_R hb hh _

theorem form_rho (hb : 0 < b) (hh : ∀ x, 0 < h x) (f : V → ℝ) (y : V) :
    C.E (fun x => f x * C.D h b (C.rho h b y) x) = f y := by
  rw [D_rho hb hh]
  unfold E
  rw [sum_eq_single y]
  · have := C.pi_pos y
    simp only [ite_true]
    field_simp
  · intro x _ hx
    simp [hx]
  · simp

theorem rho_symm (hb : 0 < b) (hh : ∀ x, 0 < h x) (x y : V) : C.rho h b y x = C.rho h b x y := by
  rw [← form_rho hb hh (C.rho h b y) x, form_D_symm, form_rho hb hh]

theorem rho_nonneg (hb : 0 < b) (hh : ∀ x, 0 < h x) (x y : V) : 0 ≤ C.rho h b y x :=
  R_nonneg hb hh (fun x => div_nonneg (by split_ifs <;> norm_num) (C.pi_pos y).le) x

/-- The Green operator is integration against the kernel. -/
theorem R_eq (hb : 0 < b) (hh : ∀ x, 0 < h x) (g : V → ℝ) (x : V) :
    C.R h b g x = ∑ y, C.pi y * (C.rho h b x y * g y) := by
  have h1 := form_rho (C := C) hb hh (C.R h b g) x
  rw [form_D_symm, D_R hb hh] at h1
  exact h1.symm

theorem rho_le_diag (hb : 0 < b) (hh : ∀ x, 0 < h x) (x y : V) : C.rho h b y x ≤ C.rho h b y y := by
  obtain ⟨z, -, hz⟩ := exists_max_image univ (C.rho h b y) ⟨x, mem_univ x⟩
  refine (hz x (mem_univ x)).trans ?_
  by_cases hzy : z = y
  · rw [hzy]
  · have h1 := congrFun (D_rho (C := C) hb hh y) z
    simp only [hzy, ite_false, zero_div] at h1
    rw [D_apply] at h1
    have h2 : 0 ≤ C.L (C.rho h b y) z := sum_nonneg fun w _ =>
      mul_nonneg (C.q_nonneg z w) (by linarith [hz w (mem_univ w)])
    have h3 : C.rho h b y z / h z ≤ 0 := by nlinarith
    have h4 : C.rho h b y z ≤ 0 := by
      have := (div_le_iff₀ (hh z)).1 h3
      linarith
    exact h4.trans (rho_nonneg hb hh y y)

omit [DecidableEq V] in
theorem Good.pos (hg : C.Good h) (x : V) : 0 < h x := lt_of_lt_of_le one_pos (hg.one_le x)

theorem Good.rho_diag_le (hg : C.Good h) (hb : 0 < b) (y : V) :
    C.rho h b y y ≤ h y - 1 + 2 / b := by
  have hh := hg.pos
  have h1 := hg.eval b hb (C.rho h b y) y
  have h2 := form_rho (C := C) hb hh (C.rho h b y) y
  rw [form_D] at h2
  have h3 : (fun x => C.rho h b y x * C.rho h b y x / h x) =
      fun x => C.rho h b y x ^ 2 / h x := by
    funext x
    ring
  rw [h3] at h2
  rw [h2] at h1
  rcases (rho_nonneg (C := C) hb hh y y).eq_or_lt with h4 | h4
  · rw [← h4]
    have h5 := hg.one_le y
    have h6 : 0 < 2 / b := by positivity
    linarith
  · nlinarith

theorem Good.rho_le_right (hg : C.Good h) (hb : 0 < b) (x y : V) :
    C.rho h b x y ≤ h y - 1 + 2 / b := by
  rw [← rho_symm hb hg.pos]
  exact (rho_le_diag hb hg.pos x y).trans (hg.rho_diag_le hb y)

theorem Good.rho_le_left (hg : C.Good h) (hb : 0 < b) (x y : V) :
    C.rho h b x y ≤ h x - 1 + 2 / b :=
  (rho_le_diag hb hg.pos y x).trans (hg.rho_diag_le hb x)

/-- With one hunter the mean lifetime is at most `3`. -/
theorem Good.R_one_le (hg : C.Good h) (x : V) : C.R h 1 (fun _ => 1) x ≤ 3 := by
  rw [R_eq one_pos hg.pos]
  have h1 : C.E (fun y => h y + 1) = 3 := by
    rw [C.E_add, hg.mean, C.E_const]
    norm_num
  rw [← h1]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (C.pi_pos y).le
  have := hg.rho_le_right one_pos x y
  linarith

theorem Good.one_le_R_one (hg : C.Good h) (x : V) : 1 ≤ C.R h 1 (fun _ => 1) x := by
  refine D_le_imp (C := C) one_pos hg.pos (f := fun _ => 1) (fun z => ?_) x
  rw [D_R one_pos hg.pos, D_apply]
  have h1 : C.L (fun _ => 1) z = 0 := by simp [L]
  rw [h1, zero_add, one_mul, div_le_one (hg.pos z)]
  exact hg.one_le z

end Rev

end Coal
