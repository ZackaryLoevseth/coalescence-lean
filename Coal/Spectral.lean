module

public import Coal.AnyTwo
public import Coal.MicchelliWilloughby

/-!
**Two independent walks from any two places meet within `3 / 2` of Kemeny's constant**, in the mean:
the ladder of laws is built from the eigenvalues of the generator, with the theorem of Micchelli and
Willoughby, and the mean time down the ladder is Kemeny's constant.
-/

@[expose] public section

open MeasureTheory Finset Function Matrix Polynomial
open scoped ENNReal

namespace Coal

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Rev

variable {C : Rev V} {m M : V → V → ℝ}

/-- The square root of the reversible law. -/
noncomputable def root (C : Rev V) (x : V) : ℝ := √(C.pi x)

omit [DecidableEq V] in
theorem root_pos (C : Rev V) (x : V) : 0 < C.root x := Real.sqrt_pos.2 (C.pi_pos x)

omit [DecidableEq V] in
theorem root_mul_self (C : Rev V) (x : V) : C.root x * C.root x = C.pi x :=
  Real.mul_self_sqrt (C.pi_pos x).le

/-- The generator, made symmetric. -/
noncomputable def symGen (C : Rev V) : Matrix V V ℝ := fun x y =>
  C.root x * (C.q x y - if x = y then ∑ z, C.q x z else 0) / C.root y

theorem symGen_symm (C : Rev V) : C.symGen.IsHermitian := by
  ext x y
  change C.symGen y x = C.symGen x y
  unfold symGen
  by_cases h : x = y
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sub_zero, sub_zero,
      div_eq_div_iff (C.root_pos x).ne' (C.root_pos y).ne']
    have h1 := C.rev x y
    rw [← C.root_mul_self x, ← C.root_mul_self y] at h1
    linarith

theorem symGen_nonneg (C : Rev V) (x y : V) (h : x ≠ y) : 0 ≤ C.symGen x y := by
  unfold symGen
  rw [ite_eq_right h, sub_zero]
  exact div_nonneg (mul_nonneg (C.root_pos x).le (C.q_nonneg x y)) (C.root_pos y).le

/-- The matrix acts as the generator does. -/
theorem symGen_mulVec (C : Rev V) (f : V → ℝ) (x : V) :
    (C.symGen *ᵥ fun y => C.root y * f y) x = -(C.root x * C.L f x) := by
  unfold symGen L mulVec dotProduct
  have h1 : ∀ y, C.root x * (C.q x y - if x = y then ∑ z, C.q x z else 0) / C.root y *
      (C.root y * f y) = C.root x * (C.q x y * f y) -
        C.root x * (if x = y then (∑ z, C.q x z) * f y else 0) := by
    intro y
    have h2 := (C.root_pos y).ne'
    have h3 : ∀ c : ℝ, C.root x * c / C.root y * (C.root y * f y) = C.root x * (c * f y) := by
      intro c
      field_simp
    rw [h3]
    split_ifs <;> ring
  rw [sum_congr rfl fun y _ => h1 y, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq,
    ite_eq_left (mem_univ x), sum_mul]
  simp only [mul_sub, sum_sub_distrib]
  ring

theorem symGen_root (C : Rev V) : C.symGen *ᵥ C.root = 0 := by
  have h : C.root = fun y => C.root y * (fun _ => (1 : ℝ)) y := by
    funext y
    simp
  rw [h]
  funext x
  rw [C.symGen_mulVec]
  simp [L]

omit [DecidableEq V] in
theorem root_dot_root (C : Rev V) : C.root ⬝ᵥ C.root = 1 := by
  simp only [dotProduct, C.root_mul_self, C.pi_sum]

theorem dot_symGen (C : Rev V) (u w : V → ℝ) : u ⬝ᵥ C.symGen *ᵥ w = C.symGen *ᵥ u ⬝ᵥ w := by
  have h : C.symGenᵀ = C.symGen := C.symGen_symm
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

/-- The kernel of the inverse, made symmetric. -/
noncomputable def symGreen (C : Rev V) (m : V → V → ℝ) : Matrix V V ℝ := fun x y =>
  C.root x * C.green m x y * C.root y

/-- What the kernel does with an eigenvector. -/
theorem IsHit.eigen_symGreen (hm : C.IsHit m) {a : V → ℝ} {t : ℝ} (ha : C.symGen *ᵥ a = t • a)
    (z : V) : t * (C.symGreen m *ᵥ a) z = -a z + C.root ⬝ᵥ a * C.root z := by
  have h1 : (C.symGreen m *ᵥ a) z = (fun x => C.root x * (C.root z * C.green m x z)) ⬝ᵥ a := by
    unfold symGreen mulVec dotProduct
    refine sum_congr rfl fun x _ => ?_
    beta_reduce
    rw [hm.green_symm z x]
    ring
  have h2 : (fun x => C.root x * (C.root z * C.green m x z)) ⬝ᵥ C.symGen *ᵥ a =
      -a z + C.root ⬝ᵥ a * C.root z := by
    rw [C.dot_symGen]
    unfold dotProduct
    have h3 : ∀ x, (C.symGen *ᵥ fun x => C.root x * (C.root z * C.green m x z)) x * a x =
        C.root z * (C.root x * a x) -
          (if x = z then C.root x * C.root z / C.pi z * a x else 0) := by
      intro x
      rw [C.symGen_mulVec, C.L_smul, hm.L_green]
      split_ifs <;> ring
    simp only [h3, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
    rw [C.root_mul_self, div_self (C.pi_pos z).ne']
    ring
  rw [h1, ← h2, ha, dotProduct_smul, smul_eq_mul]

/-- **The ladder of a chain.**  Its rates are the eigenvalues of minus the generator other than `0`,
and the mean time down the ladder is Kemeny's constant. -/
theorem IsHit.exists_ladder (hm : C.IsHit m) :
    ∃ N r μ, C.Ladder N r μ ∧ ∑ j ∈ range N, 1 / r j = C.kemeny m := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := C.pi_sum
    simp at this
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N + 1 := ⟨Fintype.card V - 1, by
    have := Fintype.card_pos (α := V)
    omega⟩
  let e : Fin (N + 1) ≃ V := (Fintype.equivFinOfCardEq hN).symm
  obtain ⟨t, a, htm, hc, ha, hao, hac⟩ := MicchelliWilloughby.exists_eigen e C.symGen_symm
  set s := C.root with hs
  -- eigenvectors and the root of the law
  have h0 : ∀ i : Fin (N + 1), t i * s ⬝ᵥ a i = 0 := by
    intro i
    have h1 : s ⬝ᵥ C.symGen *ᵥ a i = 0 := by
      rw [C.dot_symGen, C.symGen_root, zero_dotProduct]
    rwa [ha, dotProduct_smul, smul_eq_mul] at h1
  have hzero : ∀ i : Fin (N + 1), t i = 0 → a i = (s ⬝ᵥ a i) • s := by
    intro i hi
    funext z
    have h1 := hm.eigen_symGreen (ha i) z
    rw [hi, zero_mul] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    linarith
  have hnonpos : ∀ i : Fin (N + 1), t i ≤ 0 := by
    intro i
    have h1 : a i ⬝ᵥ C.symGen *ᵥ a i = t i := by
      rw [ha, dotProduct_smul, hao, ite_eq_left rfl, smul_eq_mul, mul_one]
    have h2 : a i = fun y => C.root y * (a i y / C.root y) := by
      funext y
      field_simp [(C.root_pos y).ne']
    have h3 : a i ⬝ᵥ C.symGen *ᵥ a i =
        -C.E fun y => a i y / C.root y * C.L (fun y => a i y / C.root y) y := by
      conv_lhs => rw [h2]
      unfold dotProduct E
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [C.symGen_mulVec, ← C.root_mul_self x]
      ring
    have h4 := C.form_nonneg fun y => a i y / C.root y
    rw [← h1, h3]
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (N + 1), t i = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := C.root_dot_root
    rw [hac] at h1
    have h2 : ∀ i, a i ⬝ᵥ C.root = 0 := by
      intro i
      rw [dotProduct_comm]
      exact (mul_eq_zero.1 (h0 i)).resolve_left (hcon i)
    simp [h2] at h1
  have huniq : ∀ i j : Fin (N + 1), t i = 0 → t j = 0 → i = j := by
    intro i j hi hj
    by_contra hij
    have h1 := hao i j
    rw [ite_eq_right hij, hzero i hi, hzero j hj, smul_dotProduct, dotProduct_smul, C.root_dot_root,
      smul_eq_mul, smul_eq_mul, mul_one] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 := hao i i
      rw [hzero i hi, h2, zero_smul, zero_dotProduct, ite_eq_left rfl] at h3
      exact one_ne_zero h3.symm
    · have h3 := hao j j
      rw [hzero j hj, h2, zero_smul, zero_dotProduct, ite_eq_left rfl] at h3
      exact one_ne_zero h3.symm
  have htN : t N = 0 := by
    have h1 := htm i₀ N (by omega) (by omega)
    have h2 := hnonpos (Fin.last N)
    rw [Fin.val_last] at h2
    linarith
  have hneg : ∀ i < N, t i < 0 := by
    intro i hi
    refine lt_of_le_of_ne (hnonpos ⟨i, by omega⟩) fun h => ?_
    have := huniq ⟨i, by omega⟩ (Fin.last N) h htN
    rw [Fin.ext_iff, Fin.val_last] at this
    change i = N at this
    omega
  -- the products
  set P : ℕ → Matrix V V ℝ :=
    fun j => aeval C.symGen (∏ i ∈ range j, (X - Polynomial.C (t i))) with hP
  have hP0 : P 0 = 1 := by
    simp only [hP]
    rw [range_zero, prod_empty, map_one]
  have hPs : ∀ j, P (j + 1) = P j * (C.symGen - t j • (1 : Matrix V V ℝ)) := by
    intro j
    simp only [hP]
    rw [prod_range_succ, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hPpos : ∀ j ≤ N + 1, ∀ x u, 0 ≤ P j x u := fun j hj x u =>
    MicchelliWilloughby.nonneg C.symGen_symm C.symGen_nonneg
      (fun i j h1 h2 => htm i j h1 (hN ▸ h2)) (by rw [hN]; exact hc) (hN ▸ hj) x u
  have hPend : P N * C.symGen = 0 := by
    have h1 : P (N + 1) = 0 := by
      simp only [hP]
      rw [← hc, aeval_self_charpoly]
    rw [hPs, htN, zero_smul, sub_zero] at h1
    exact h1
  have key : ∀ j x (f : V → ℝ), ∑ u, P (j + 1) x u * (s u * f u) =
      ∑ z, P j x z * (s z * (-C.L f z - t j * f z)) := by
    intro j x f
    have h1 : (P (j + 1) *ᵥ fun u => s u * f u) x =
        (P j *ᵥ ((C.symGen - t j • (1 : Matrix V V ℝ)) *ᵥ fun u => s u * f u)) x := by
      rw [hPs, mulVec_mulVec]
    have h2 : ((C.symGen - t j • (1 : Matrix V V ℝ)) *ᵥ fun u => s u * f u) =
        fun z => s z * (-C.L f z - t j * f z) := by
      funext z
      rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, C.symGen_mulVec, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [h2] at h1
    exact h1
  set c : ℕ → ℝ := fun j => ∏ i ∈ range j, (-1 / t i) with hcdef
  have hcs : ∀ j, c (j + 1) = c j * (-1 / t j) := fun j => prod_range_succ _ _
  have hcpos : ∀ j ≤ N, 0 < c j := fun j hj => prod_pos fun i hi =>
    div_pos_of_neg_of_neg (by norm_num) (hneg i (by have := mem_range.1 hi; omega))
  set μ : ℕ → V → V → ℝ := fun k x u => c (N - k) * (P (N - k) x u * (s u / s x)) with hμ
  set r : ℕ → ℝ := fun k => -t (N - 1 - k) with hr
  have hspos : ∀ x, 0 < s x := C.root_pos
  have htop : ∀ x u, μ N x u = if u = x then 1 else 0 := by
    intro x u
    simp only [hμ, Nat.sub_self, hP0, hcdef, range_zero, prod_empty, one_mul, Matrix.one_apply]
    by_cases h : u = x
    · subst h
      rw [ite_eq_left rfl, one_mul, div_self (hspos u).ne']
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul]
  have hsum' : ∀ k x (f : V → ℝ), ∑ u, μ k x u * f u =
      c (N - k) / s x * ∑ u, P (N - k) x u * (s u * f u) := by
    intro k x f
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hμ]
    ring
  have hstep : ∀ k < N, ∀ x f, ∑ u, μ (k + 1) x u * C.L f u =
      r k * (∑ u, μ (k + 1) x u * f u - ∑ u, μ k x u * f u) := by
    intro k hk x f
    obtain ⟨j, hj⟩ : ∃ j, N = k + 1 + j := ⟨N - (k + 1), by omega⟩
    have e1 : N - k = j + 1 := by omega
    have e2 : N - (k + 1) = j := by omega
    have e3 : N - 1 - k = j := by omega
    have htj : t j ≠ 0 := (hneg j (by omega)).ne
    rw [hsum', hsum', hsum', e1, e2, key, hcs]
    simp only [hr, e3]
    have h1 : ∑ z, P j x z * (s z * (-C.L f z - t j * f z)) =
        -∑ z, P j x z * (s z * C.L f z) - t j * ∑ z, P j x z * (s z * f z) := by
      rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by ring
    rw [h1]
    have := (hspos x).ne'
    field_simp
    ring
  have hone : ∀ j ≤ N, ∀ x, ∑ u, μ (N - j) x u = 1 := by
    intro j hj x
    induction j with
    | zero => simp [htop]
    | succ j ih =>
      have h1 := hstep (N - (j + 1)) (by omega) x fun _ => 1
      have h2 : N - (j + 1) + 1 = N - j := by omega
      have h3 : C.L (fun _ => (1 : ℝ)) = fun _ => 0 := by
        funext y
        simp [L]
      rw [h2, h3] at h1
      simp only [mul_zero, sum_const_zero, mul_one] at h1
      rw [ih (by omega)] at h1
      have h4 : r (N - (j + 1)) ≠ 0 := by
        simp only [hr]
        exact neg_ne_zero.2 (hneg _ (by omega)).ne
      rcases mul_eq_zero.1 h1.symm with h5 | h5
      · exact absurd h5 h4
      · linarith
  have hsum1 : ∀ k ≤ N, ∀ x, ∑ u, μ k x u = 1 := by
    intro k hk x
    have := hone (N - k) (by omega) x
    rwa [show N - (N - k) = k by omega] at this
  have hbot : ∀ x u, μ 0 x u = C.pi u := by
    intro x u
    have h1 : ∑ z, μ 0 x z * C.L (fun a => C.green m a u) z = 0 := by
      rw [hsum']
      have h2 : ∑ z, P (N - 0) x z * (s z * C.L (fun a => C.green m a u) z) =
          -(P N *ᵥ (C.symGen *ᵥ fun z => s z * C.green m z u)) x := by
        have h3 : (C.symGen *ᵥ fun z => s z * C.green m z u) =
            fun z => -(s z * C.L (fun a => C.green m a u) z) :=
          funext fun z => C.symGen_mulVec (fun a => C.green m a u) z
        rw [h3, Nat.sub_zero]
        unfold mulVec dotProduct
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun z _ => by ring
      rw [h2, mulVec_mulVec, hPend, zero_mulVec, Pi.zero_apply, neg_zero, mul_zero]
    have h4 : ∑ z, μ 0 x z * C.L (fun a => C.green m a u) z = μ 0 x u / C.pi u - 1 := by
      simp only [hm.L_green, mul_sub, mul_one, sum_sub_distrib, hsum1 0 (Nat.zero_le _) x]
      rw [sum_eq_single u]
      · rw [ite_eq_left rfl]
        ring
      · intro z _ hz
        rw [ite_eq_right hz, zero_div, mul_zero]
      · exact fun h => absurd (mem_univ u) h
    rw [h4, sub_eq_zero, div_eq_one_iff_eq (C.pi_pos u).ne'] at h1
    exact h1
  refine ⟨N, r, μ, ⟨?_, ?_, hsum1, hbot, htop, hstep⟩, ?_⟩
  · intro k hk
    simp only [hr]
    have := hneg (N - 1 - k) (by omega)
    linarith
  · intro k _ x u
    exact mul_nonneg (hcpos _ (Nat.sub_le _ _)).le (mul_nonneg (hPpos _ (by omega) x u)
      (div_pos (hspos u) (hspos x)).le)
  -- the trace of the kernel
  · have h1 : ∑ j ∈ range N, 1 / r j = ∑ i ∈ range N, 1 / -t i :=
      sum_range_reflect (fun i => 1 / -t i) N
    have h2 : ∑ i, a i ⬝ᵥ C.symGreen m *ᵥ a i = ∑ x, C.symGreen m x x := by
      have h3 : ∀ x z, ∑ i, a i x * a i z = if x = z then 1 else 0 := by
        intro x z
        have h4 := hac (Pi.single x 1) (Pi.single z 1)
        simp only [dotProduct_single, mul_one] at h4
        rw [← h4, Pi.single_apply]
        simp only [eq_comm]
      unfold mulVec dotProduct
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      have h5 : ∀ z, ∑ i, a i x * (C.symGreen m x z * a i z) =
          C.symGreen m x z * if x = z then 1 else 0 := by
        intro z
        rw [← h3, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      simp only [h5, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    have h6 : ∀ i : Fin N, a i.castSucc ⬝ᵥ C.symGreen m *ᵥ a i.castSucc = 1 / -t i := by
      intro i
      have hti : t i ≠ 0 := (hneg i i.isLt).ne
      have h7 : s ⬝ᵥ a i.castSucc = 0 := (mul_eq_zero.1 (h0 i.castSucc)).resolve_left hti
      have h8 : C.symGreen m *ᵥ a i.castSucc = (1 / -t i) • a i.castSucc := by
        funext z
        have h9 := hm.eigen_symGreen (ha i.castSucc) z
        rw [h7, zero_mul, add_zero, Fin.val_castSucc] at h9
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, one_mul, eq_div_iff (neg_ne_zero.2 hti)]
        linarith
      rw [h8, dotProduct_smul, hao, ite_eq_left rfl, smul_eq_mul, mul_one]
    have h10 : a (Fin.last N) ⬝ᵥ C.symGreen m *ᵥ a (Fin.last N) = 0 := by
      have h11 : C.symGreen m *ᵥ s = 0 := by
        funext z
        have h12 : (C.symGreen m *ᵥ s) z = s z * C.E fun x => C.green m x z := by
          unfold symGreen mulVec dotProduct E
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          beta_reduce
          rw [hm.green_symm z x, ← C.root_mul_self x]
          ring
        rw [h12, C.E_green, mul_zero, Pi.zero_apply]
      rw [hzero (Fin.last N) (by rw [Fin.val_last]; exact htN), mulVec_smul, h11, smul_zero,
        dotProduct_zero]
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun i => 1 / -t i), ← sum_congr rfl fun i _ => h6 i]
    have h13 := Fin.sum_univ_castSucc fun i => a i ⬝ᵥ C.symGreen m *ᵥ a i
    rw [h10, add_zero, h2] at h13
    rw [← h13]
    unfold symGreen kemeny
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [hm.green_diag, mul_right_comm, C.root_mul_self]
    unfold far E
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring

/-- Two walks from any two places meet, in the mean, within `3 / 2` of Kemeny's constant. -/
theorem IsMeet.le_kemeny (hM : C.IsMeet M) (hm : C.IsHit m) (x y : V) :
    M x y ≤ 3 / 2 * C.kemeny m := by
  obtain ⟨N, r, μ, hl, hr⟩ := hm.exists_ladder
  exact hl.meet_le hM hm hr.le x y

end Rev

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- **Two walks from any two places.**  For every finite reversible chain, the mean time until two
independent walks meet, one started at `x` and the other at `y`, is at most `3 / 2` of Kemeny's
constant. -/
theorem mergeTime_pair_le_half (C : Rev V) (x y : V) :
    mergeTime C {x, y} ≤ 3 / 2 * kemenyTime C := by
  by_cases h : kemenyTime C = ∞
  · rw [h, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hC := irreducible_of_kemeny h
  obtain ⟨m, hm⟩ := exists_isHit hC
  have h1 := (isMeet hC).le_kemeny hm x y
  rw [kemenyTime_eq_ofReal hm hC, show (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) by
    rw [ENNReal.ofReal_div_of_pos two_pos]
    norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_toReal (mergeTime_lt_top hC {x, y}).ne]
  exact ENNReal.ofReal_le_ofReal h1

end Coal
