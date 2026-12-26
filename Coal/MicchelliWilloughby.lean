module

public import Mathlib

/-!
# A theorem of Micchelli and Willoughby

Let `A` be a symmetric matrix with nonnegative entries and with eigenvalues `θ 0 ≤ θ 1 ≤ ⋯`.  Then
all entries of `(A - θ 0) (A - θ 1) ⋯ (A - θ (k - 1))` are nonnegative, for every `k` up to the size
of `A`.

(C. A. Micchelli and R. A. Willoughby, *On functions which preserve the class of Stieltjes
matrices*, Linear Algebra Appl. 23 (1979), Theorem 3.2.)

The proof is by induction on the size.  One row and the same column are taken out, the remaining
matrix `B` has eigenvalues `ν 0 ≤ ν 1 ≤ ⋯` with `ν i ≤ θ (i + 1)`, and the entries in the column
that was taken out are written with divided differences of products of factors `X - ν i`.  The
interlacing of the eigenvalues is proved here too.
-/

@[expose] public section

open Polynomial Finset

namespace MicchelliWilloughby

/-! ### Divided differences -/

/-- The divided difference of `f` at the roots of the monic polynomial `P`: the coefficient of the
power `deg P - 1` in the remainder of `f` modulo `P`. -/
noncomputable def dd (P f : ℝ[X]) : ℝ := (f %ₘ P).coeff (P.natDegree - 1)

theorem dd_add (P f g : ℝ[X]) : dd P (f + g) = dd P f + dd P g := by
  simp [dd, add_modByMonic]

theorem dd_C_mul (P : ℝ[X]) (c : ℝ) (f : ℝ[X]) : dd P (C c * f) = c * dd P f := by
  rw [← smul_eq_C_mul]
  simp [dd, smul_modByMonic]

theorem dd_zero (P : ℝ[X]) : dd P 0 = 0 := by simp [dd]

theorem dd_sum {ι : Type*} (P : ℝ[X]) (s : Finset ι) (f : ι → ℝ[X]) :
    dd P (∑ i ∈ s, f i) = ∑ i ∈ s, dd P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dd_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, dd_add, ih]

theorem dd_one_left (f : ℝ[X]) : dd 1 f = 0 := by simp [dd]

theorem dd_mul_self {P : ℝ[X]} (hP : P.Monic) (g : ℝ[X]) : dd P (P * g) = 0 := by
  have h : P * g %ₘ P = 0 := (modByMonic_eq_zero_iff_dvd hP).2 (dvd_mul_right P g)
  simp [dd, h]

theorem dd_mul {P : ℝ[X]} (hP : P.Monic) (z : ℝ) (f : ℝ[X]) :
    dd ((X - C z) * P) ((X - C z) * f) = dd P f := by
  have hz : (X - C z : ℝ[X]).Monic := monic_X_sub_C z
  have hd : ((X - C z) * P).natDegree = P.natDegree + 1 := by
    rw [hz.natDegree_mul hP, natDegree_X_sub_C, add_comm]
  have h1 : (X - C z) * f %ₘ ((X - C z) * P) = (X - C z) * (f %ₘ P) := by
    refine (div_modByMonic_unique (f /ₘ P) _ (hz.mul hP) ⟨?_, ?_⟩).2
    · linear_combination (X - C z) * modByMonic_add_div f P
    · rw [degree_mul, degree_mul]
      by_cases h0 : f %ₘ P = 0
      · rw [h0, degree_zero, WithBot.add_bot, bot_lt_iff_ne_bot]
        rw [← degree_mul]
        exact degree_ne_bot.2 (hz.mul hP).ne_zero
      · have h2 := degree_modByMonic_lt f hP
        rw [degree_X_sub_C, degree_eq_natDegree h0, degree_eq_natDegree hP.ne_zero] at *
        norm_cast at *
        omega
  unfold dd
  rw [h1, hd, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · rw [hP.natDegree_eq_zero.1 h0]
    simp
  · obtain ⟨l, hl⟩ : ∃ l, P.natDegree = l + 1 := ⟨P.natDegree - 1, by omega⟩
    have h3 : (f %ₘ P).coeff (l + 1) = 0 := by
      refine coeff_eq_zero_of_degree_lt ?_
      have h2 := degree_modByMonic_lt f hP
      rwa [degree_eq_natDegree hP.ne_zero, hl] at h2
    rw [hl, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, h3, mul_zero, sub_zero]
    simp

theorem dd_step {P : ℝ[X]} (hP : P.Monic) (z w : ℝ) (f : ℝ[X]) :
    dd (P * (X - C z)) (f * (X - C w)) = (z - w) * dd (P * (X - C z)) f + dd P f := by
  have h1 : f * (X - C w) = C (z - w) * f + (X - C z) * f := by
    rw [C_sub]
    ring
  rw [h1, dd_add, dd_C_mul, mul_comm P, dd_mul hP]

theorem dd_one_nonneg {P : ℝ[X]} (hP : P.Monic) : 0 ≤ dd P 1 := by
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · rw [hP.natDegree_eq_zero.1 h0, dd_one_left]
  · have h1 : (1 : ℝ[X]) %ₘ P = 1 := by
      rw [modByMonic_eq_self_iff hP, degree_one, degree_eq_natDegree hP.ne_zero]
      exact_mod_cast h0
    unfold dd
    rw [h1, coeff_one]
    split_ifs <;> norm_num

theorem monic_prod (θ : ℕ → ℝ) (s : Finset ℕ) : (∏ i ∈ s, (X - C (θ i))).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (θ i)

/-- The divided differences that occur below are nonnegative. -/
theorem dd_nonneg {θ ν : ℕ → ℝ} {n : ℕ} (hθ : ∀ i j, i ≤ j → j ≤ n → θ i ≤ θ j)
    (h : ∀ i < n, ν i ≤ θ (i + 1)) (k : ℕ) {j i : ℕ} (hji : j ≤ i) :
    ∀ e, i ≤ e → e ≤ n →
      0 ≤ dd (∏ m ∈ Ico k (e + 1), (X - C (θ m))) (∏ m ∈ Ico j i, (X - C (ν m))) := by
  induction i, hji using Nat.le_induction with
  | base =>
    intro e _ _
    rw [Ico_self, prod_empty]
    exact dd_one_nonneg (monic_prod θ _)
  | succ i hji ih =>
    intro e hie hen
    rcases lt_or_ge e k with hek | hke
    · rw [Ico_eq_empty (by omega), prod_empty, dd_one_left]
    · obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have h1 := ih (e + 1) (by omega) hen
      have h2 := ih e (by omega) (by omega)
      rw [prod_Ico_succ_top hke] at h1 ⊢
      rw [prod_Ico_succ_top hji, dd_step (monic_prod θ _)]
      have h3 : 0 ≤ θ (e + 1) - ν i :=
        sub_nonneg.2 ((h i (by omega)).trans (hθ _ _ (by omega) hen))
      exact add_nonneg (mul_nonneg h3 h1) h2

/-! ### One row and column taken out -/

open Matrix

variable {n : ℕ}

/-- The matrix that is left without row and column `v`. -/
abbrev rest (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  A.submatrix v.succAbove v.succAbove

/-- The column `v` of the adjugate of `X - A`. -/
noncomputable def adjCol (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v x : Fin (n + 1)) : ℝ[X] :=
  (charmatrix A).adjugate x v

theorem adjCol_self (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1)) :
    adjCol A v v = (rest A v).charpoly := by
  unfold adjCol
  rw [adjugate_fin_succ_eq_det_submatrix, Even.neg_one_pow ⟨(v : ℕ), rfl⟩, one_mul, charpoly]
  congr 1
  ext i j
  simp only [submatrix_apply, charmatrix_apply, diagonal_apply, Fin.succAbove_right_inj]

/-- The defining equations of the column. -/
theorem X_mul_adjCol (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v x : Fin (n + 1)) :
    X * adjCol A v x = ∑ z, C (A x z) * adjCol A v z + A.charpoly * C (if x = v then 1 else 0) := by
  have h := congrFun (congrFun (mul_adjugate (charmatrix A)) x) v
  rw [Matrix.mul_apply] at h
  simp only [charmatrix_apply, sub_mul, sum_sub_distrib, diagonal_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  change X * adjCol A v x - ∑ z, C (A x z) * adjCol A v z = A.charpoly * _ at h
  rw [sub_eq_iff_eq_add'] at h
  rw [h]
  split_ifs <;> simp

/-- The vectors `(B - ν 0) ⋯ (B - ν (j - 1)) b`. -/
noncomputable def chainVec (B : Matrix (Fin n) (Fin n) ℝ) (ν : ℕ → ℝ) (b : Fin n → ℝ) (j : ℕ) :
    Fin n → ℝ :=
  aeval B (∏ i ∈ range j, (X - C (ν i))) *ᵥ b

theorem chainVec_succ (B : Matrix (Fin n) (Fin n) ℝ) (ν : ℕ → ℝ) (b : Fin n → ℝ) (j : ℕ)
    (y : Fin n) :
    ∑ z, B y z * chainVec B ν b j z = chainVec B ν b (j + 1) y + ν j * chainVec B ν b j y := by
  have h : B *ᵥ chainVec B ν b j = chainVec B ν b (j + 1) + ν j • chainVec B ν b j := by
    unfold chainVec
    rw [prod_range_succ, mul_comm (∏ i ∈ range j, (X - C (ν i))), map_mul, map_sub, aeval_X,
      aeval_C, sub_mul, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_add_cancel]
  exact congrFun h y

/-- The other entries of the column. -/
theorem adjCol_succAbove (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1)) {ν : ℕ → ℝ}
    (hν : (rest A v).charpoly = ∏ i ∈ range n, (X - C (ν i))) (y : Fin n) :
    adjCol A v (v.succAbove y) = ∑ j ∈ range n, (∏ i ∈ Ico (j + 1) n, (X - C (ν i))) *
      C (chainVec (rest A v) ν (fun z => A (v.succAbove z) v) j y) := by
  set B := rest A v with hB
  set b : Fin n → ℝ := fun z => A (v.succAbove z) v with hb
  set r : ℕ → ℝ[X] := fun j => ∏ i ∈ Ico j n, (X - C (ν i)) with hr
  set w : Fin n → ℝ[X] := fun y => ∑ j ∈ range n, r (j + 1) * C (chainVec B ν b j y) with hw
  have hB0 : chainVec B ν b n = 0 := by
    unfold chainVec
    rw [← hν, aeval_self_charpoly, zero_mulVec]
  have h1 : ∀ y, X * w y = ∑ z, C (B y z) * w z + B.charpoly * C (b y) := by
    intro y
    have e1 : ∑ z, C (B y z) * w z = ∑ j ∈ range n, r (j + 1) *
        (C (chainVec B ν b (j + 1) y) + C (ν j) * C (chainVec B ν b j y)) := by
      simp only [hw, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← C_mul, ← C_add, ← chainVec_succ, map_sum, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [C_mul]
      ring
    have e2 : X * w y - ∑ z, C (B y z) * w z = ∑ j ∈ range n,
        (r j * C (chainVec B ν b j y) - r (j + 1) * C (chainVec B ν b (j + 1) y)) := by
      rw [e1, hw, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      have : r j = (X - C (ν j)) * r (j + 1) := by
        simp only [hr]
        rw [prod_eq_prod_Ico_succ_bot (mem_range.1 hj)]
      rw [this]
      ring
    rw [sum_range_sub', hB0] at e2
    have e3 : r 0 = B.charpoly := by
      rw [hν, hr, range_eq_Ico]
    have e4 : chainVec B ν b 0 = b := by
      unfold chainVec
      rw [range_zero, prod_empty, map_one, one_mulVec]
    rw [e3, e4, Pi.zero_apply, C_0, mul_zero, sub_zero, sub_eq_iff_eq_add'] at e2
    exact e2
  have h2 : ∀ y, X * adjCol A v (v.succAbove y) =
      ∑ z, C (B y z) * adjCol A v (v.succAbove z) + B.charpoly * C (b y) := by
    intro y
    rw [X_mul_adjCol, Fin.sum_univ_succAbove _ v, adjCol_self, ite_eq_right (Fin.succAbove_ne v y),
      C_0, mul_zero, add_zero, add_comm]
    simp only [hB, hb, submatrix_apply]
    ring
  have h3 : (charmatrix B) *ᵥ (fun y => adjCol A v (v.succAbove y) - w y) = 0 := by
    ext1 y
    rw [mulVec, dotProduct, Pi.zero_apply]
    simp only [charmatrix_apply, sub_mul, sum_sub_distrib, diagonal_apply, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, mul_sub]
    rw [h1, h2]
    ring
  have h4 := eq_zero_of_mulVec_eq_zero (M := charmatrix B) (by
    change B.charpoly ≠ 0
    exact (charpoly_monic B).ne_zero) h3
  exact sub_eq_zero.1 (congrFun h4 y)

/-- The entries of the products in the column `v` are divided differences. -/
theorem aeval_apply_eq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1)) {θ ν : ℕ → ℝ}
    (hθ : A.charpoly = ∏ i ∈ range (n + 1), (X - C (θ i)))
    (hν : (rest A v).charpoly = ∏ i ∈ range n, (X - C (ν i))) {k : ℕ} (hk : k ≤ n + 1)
    (x : Fin (n + 1)) : aeval A (∏ i ∈ range k, (X - C (θ i))) x v =
      dd (∏ i ∈ Ico k (n + 1), (X - C (θ i))) (adjCol A v x) := by
  induction k generalizing x with
  | zero =>
    have hd : (∏ i ∈ Ico 0 (n + 1), (X - C (θ i))) = A.charpoly := by rw [hθ, range_eq_Ico]
    rw [range_zero, prod_empty, map_one, hd]
    have hdeg : A.charpoly.degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [charpoly_degree_eq_dim, Fintype.card_fin]
    have hnat : A.charpoly.natDegree = n + 1 := natDegree_eq_of_degree_eq_some hdeg
    unfold dd
    rw [hnat, Nat.add_sub_cancel]
    rcases Fin.eq_self_or_eq_succAbove v x with rfl | ⟨y, rfl⟩
    · rw [adjCol_self]
      have h1 : (rest A x).charpoly.degree = (n : WithBot ℕ) := by
        rw [charpoly_degree_eq_dim, Fintype.card_fin]
      rw [(modByMonic_eq_self_iff (charpoly_monic A)).2 (by
        rw [h1, hdeg]
        exact_mod_cast Nat.lt_succ_self n), one_apply_eq]
      have h2 := charpoly_monic (rest A x)
      rw [Monic, leadingCoeff, natDegree_eq_of_degree_eq_some h1] at h2
      exact h2.symm
    · rw [one_apply_ne (Fin.succAbove_ne v y), adjCol_succAbove A v hν]
      have h1 : (∑ j ∈ range n, (∏ i ∈ Ico (j + 1) n, (X - C (ν i))) *
          C (chainVec (rest A v) ν (fun z => A (v.succAbove z) v) j y)).degree <
            (n : WithBot ℕ) := by
        refine (degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj => ?_
        refine (degree_mul_le _ _).trans_lt ?_
        have e1 : (∏ i ∈ Ico (j + 1) n, (X - C (ν i))).degree =
            ((n - (j + 1) : ℕ) : WithBot ℕ) := by
          rw [degree_prod]
          simp
        rw [e1]
        have e2 := degree_C_le (a := chainVec (rest A v) ν (fun z => A (v.succAbove z) v) j y)
        calc _ ≤ ((n - (j + 1) : ℕ) : WithBot ℕ) + 0 := by gcongr
          _ < _ := by
            rw [add_zero]
            have := mem_range.1 hj
            exact (Nat.cast_lt (α := WithBot ℕ)).2 (by omega)
      rw [(modByMonic_eq_self_iff (charpoly_monic A)).2 (h1.trans (by
        rw [hdeg]
        exact_mod_cast Nat.lt_succ_self n))]
      exact (coeff_eq_zero_of_degree_lt h1).symm
  | succ k ih =>
    have hk' : k < n + 1 := hk
    have hP := prod_eq_prod_Ico_succ_bot hk' fun i => (X - C (θ i) : ℝ[X])
    have h1 : dd (∏ i ∈ Ico k (n + 1), (X - C (θ i))) ((X - C (θ k)) * adjCol A v x) =
        dd (∏ i ∈ Ico (k + 1) (n + 1), (X - C (θ i))) (adjCol A v x) := by
      rw [hP]
      exact dd_mul (monic_prod θ _) _ _
    have h2 : dd (∏ i ∈ Ico k (n + 1), (X - C (θ i)))
        (A.charpoly * C (if x = v then 1 else 0)) = 0 := by
      have : A.charpoly = (∏ i ∈ Ico k (n + 1), (X - C (θ i))) * ∏ i ∈ range k, (X - C (θ i)) := by
        rw [hθ, mul_comm, prod_range_mul_prod_Ico _ hk'.le]
      rw [this, mul_assoc]
      exact dd_mul_self (monic_prod θ _) _
    rw [← h1, sub_mul, X_mul_adjCol, sub_eq_add_neg, ← neg_mul, ← C_neg, dd_add, dd_add, dd_sum, h2,
      dd_C_mul, add_zero]
    simp only [dd_C_mul, ← ih hk'.le]
    rw [prod_range_succ, mul_comm (∏ i ∈ range k, (X - C (θ i))), map_mul, map_sub, aeval_X,
      aeval_C, sub_mul, Matrix.sub_apply, Matrix.mul_apply, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **The induction step**: the column `v` is nonnegative if the same holds without row and column
`v`, and the eigenvalues lie as they should. -/
theorem column_nonneg (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1)) {θ ν : ℕ → ℝ}
    (h0 : ∀ x, x ≠ v → 0 ≤ A x v)
    (hθ : A.charpoly = ∏ i ∈ range (n + 1), (X - C (θ i)))
    (hθm : ∀ i j, i ≤ j → j ≤ n → θ i ≤ θ j)
    (hν : (rest A v).charpoly = ∏ i ∈ range n, (X - C (ν i)))
    (hνθ : ∀ i < n, ν i ≤ θ (i + 1))
    (ih : ∀ k ≤ n, ∀ x y, 0 ≤ aeval (rest A v) (∏ i ∈ range k, (X - C (ν i))) x y)
    {k : ℕ} (hk : k ≤ n + 1) (x : Fin (n + 1)) :
    0 ≤ aeval A (∏ i ∈ range k, (X - C (θ i))) x v := by
  rw [aeval_apply_eq A v hθ hν hk]
  rcases Fin.eq_self_or_eq_succAbove v x with rfl | ⟨y, rfl⟩
  · rw [adjCol_self, hν, range_eq_Ico]
    exact dd_nonneg hθm hνθ k (Nat.zero_le n) n le_rfl le_rfl
  · rw [adjCol_succAbove A v hν, dd_sum]
    refine sum_nonneg fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [mul_comm, dd_C_mul]
    refine mul_nonneg ?_ (dd_nonneg hθm hνθ k hj' n le_rfl le_rfl)
    unfold chainVec mulVec dotProduct
    exact sum_nonneg fun z _ => mul_nonneg (ih j hj'.le y z) (h0 _ (Fin.succAbove_ne v z))

/-! ### Eigenvalues in increasing order -/

/-- A symmetric matrix has an orthonormal basis of eigenvectors, numbered so that the eigenvalues
increase. -/
theorem exists_eigen {V : Type*} [Fintype V] [DecidableEq V] (e : Fin n ≃ V) {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    ∃ (θ : ℕ → ℝ) (a : Fin n → V → ℝ), (∀ i j, i ≤ j → j < n → θ i ≤ θ j) ∧
      A.charpoly = ∏ i ∈ range n, (X - C (θ i)) ∧ (∀ i, A *ᵥ a i = θ i • a i) ∧
      (∀ i j, a i ⬝ᵥ a j = if i = j then 1 else 0) ∧
      ∀ x y : V → ℝ, x ⬝ᵥ y = ∑ i, a i ⬝ᵥ x * a i ⬝ᵥ y := by
  set σ : Fin n ≃ V := (Tuple.sort (hA.eigenvalues ∘ e)).trans e with hσ
  have hm : Monotone (hA.eigenvalues ∘ σ) := Tuple.monotone_sort (hA.eigenvalues ∘ e)
  refine ⟨fun i => if h : i < n then hA.eigenvalues (σ ⟨i, h⟩) else 0,
    fun i => ⇑(hA.eigenvectorBasis (σ i)), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    beta_reduce
    rw [dite_eq_left hj, dite_eq_left (lt_of_le_of_lt hij hj)]
    exact hm (Fin.mk_le_mk.2 hij)
  · rw [prod_range, hA.charpoly_eq, ← Equiv.prod_comp σ]
    refine prod_congr rfl fun i _ => ?_
    beta_reduce
    rw [dite_eq_left i.isLt]
    rfl
  · intro i
    beta_reduce
    rw [hA.mulVec_eigenvectorBasis, dite_eq_left i.isLt]
  · intro i j
    have h := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal (σ i) (σ j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simp only [star_trivial, EmbeddingLike.apply_eq_iff_eq] at h
    exact h
  · intro x y
    have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [dotProduct_comm x y, ← h, ← Equiv.sum_comp σ]
    refine sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm y]

/-- The eigenvalues in increasing order are determined by the characteristic polynomial. -/
theorem eq_of_prod_eq {θ θ' : ℕ → ℝ} (h : ∀ i j, i ≤ j → j < n → θ i ≤ θ j)
    (h' : ∀ i j, i ≤ j → j < n → θ' i ≤ θ' j)
    (he : ∏ i ∈ range n, (X - C (θ i)) = ∏ i ∈ range n, (X - C (θ' i))) {i : ℕ} (hi : i < n) :
    θ i = θ' i := by
  have hr : ∀ η : ℕ → ℝ, (∏ i ∈ range n, (X - C (η i))).roots = Multiset.map η (range n).val := by
    intro η
    have := roots_multiset_prod_X_sub_C (Multiset.map η (range n).val)
    rwa [Multiset.map_map] at this
  have h1 : Multiset.map θ (range n).val = Multiset.map θ' (range n).val := by
    rw [← hr, ← hr, he]
  have h2 : ((List.range n).map θ).Perm ((List.range n).map θ') := Multiset.coe_eq_coe.1 h1
  have hs : ∀ η : ℕ → ℝ, (∀ i j, i ≤ j → j < n → η i ≤ η j) → ((List.range n).map η).SortedLE := by
    intro η hη
    rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b _ hb hab
    exact hη a b hab.le (List.mem_range.1 hb)
  have h3 := h2.eq_of_sortedLE (hs θ h) (hs θ' h')
  have h4 := congrArg (fun l => l[i]?) h3
  simpa [hi] using h4

/-- **Interlacing**: when a row and the same column are taken out of a symmetric matrix, the
eigenvalue with the number `i` is at most the eigenvalue of the full matrix with the number
`i + 1`. -/
theorem interlace {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsHermitian) (v : Fin (n + 1))
    {θ ν : ℕ → ℝ} {a : Fin (n + 1) → Fin (n + 1) → ℝ} {b : Fin n → Fin n → ℝ}
    (hθ : ∀ i j, i ≤ j → j < n + 1 → θ i ≤ θ j) (hν : ∀ i j, i ≤ j → j < n → ν i ≤ ν j)
    (ha : ∀ i, A *ᵥ a i = θ i • a i) (hb : ∀ i, rest A v *ᵥ b i = ν i • b i)
    (hao : ∀ i j, a i ⬝ᵥ a j = if i = j then 1 else 0)
    (hac : ∀ x y : Fin (n + 1) → ℝ, x ⬝ᵥ y = ∑ i, a i ⬝ᵥ x * a i ⬝ᵥ y)
    (hbc : ∀ x y : Fin n → ℝ, x ⬝ᵥ y = ∑ i, b i ⬝ᵥ x * b i ⬝ᵥ y) {i : ℕ} (hi : i < n) :
    ν i ≤ θ (i + 1) := by
  have hle : i + 2 ≤ n + 1 := by omega
  -- a combination of the first `i + 2` eigenvectors of `A` with `i + 1` zeros
  let g : (Fin (i + 2) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    Fintype.linearCombination ℝ fun l : Fin (i + 2) => a (l.castLE hle)
  let e : Fin i → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := fun j =>
    { toFun := fun x => b (j.castLE hi.le) ⬝ᵥ fun y => x (v.succAbove y)
      map_add' := fun x y => by
        simp only [dotProduct, Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c x => by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun y _ => by ring }
  let f : (Fin (i + 2) → ℝ) →ₗ[ℝ] ℝ × (Fin i → ℝ) :=
    LinearMap.prod (LinearMap.proj v ∘ₗ g) (LinearMap.pi fun j => e j ∘ₗ g)
  have hker : LinearMap.ker f ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hc
  have hx0 : g c v = 0 := congrArg Prod.fst hc
  have hy0 : ∀ j : Fin i, b (j.castLE hi.le) ⬝ᵥ (fun y => g c (v.succAbove y)) = 0 := fun j =>
    congrFun (congrArg Prod.snd hc) j
  set x := g c with hx
  set y : Fin n → ℝ := fun y => x (v.succAbove y) with hy
  have hxs : x = ∑ l : Fin (i + 2), c l • a (l.castLE hle) := Fintype.linearCombination_apply ..
  -- its coordinates
  have hax : ∀ l : Fin (n + 1), a l ⬝ᵥ x = if h : (l : ℕ) < i + 2 then c ⟨l, h⟩ else 0 := by
    intro l
    rw [hxs, dotProduct_sum]
    simp only [dotProduct_smul, hao, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [sum_eq_single ⟨l, h⟩]
      · exact ite_eq_left rfl
      · intro m _ hm
        have hne : l ≠ m.castLE hle := fun h' => hm (Fin.ext (congrArg Fin.val h').symm)
        exact ite_eq_right hne
      · exact fun h' => absurd (mem_univ _) h'
    · refine sum_eq_zero fun m _ => ite_eq_right fun h' => h ?_
      rw [h']
      exact m.isLt
  have hsymm : ∀ u w : Fin (n + 1) → ℝ, u ⬝ᵥ A *ᵥ w = A *ᵥ u ⬝ᵥ w := by
    intro u w
    rw [dotProduct_mulVec, ← mulVec_transpose]
    congr 2
  have hBh : (rest A v).IsHermitian := hA.submatrix _
  have hsymmB : ∀ u w : Fin n → ℝ, u ⬝ᵥ rest A v *ᵥ w = rest A v *ᵥ u ⬝ᵥ w := by
    intro u w
    rw [dotProduct_mulVec, ← mulVec_transpose]
    congr 2
  have hxx : 0 < x ⬝ᵥ x := by
    rw [hac]
    obtain ⟨l, hl⟩ : ∃ l, c l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hc0 (funext hcon)
    refine sum_pos' (fun m _ => mul_self_nonneg _) ⟨l.castLE hle, mem_univ _, ?_⟩
    rw [hax]
    have : ((l.castLE hle : Fin (n + 1)) : ℕ) < i + 2 := l.isLt
    rw [dite_eq_left this]
    exact mul_self_pos.2 hl
  have h1 : x ⬝ᵥ A *ᵥ x ≤ θ (i + 1) * x ⬝ᵥ x := by
    rw [hac x (A *ᵥ x), hac x x, mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [hsymm, ha, smul_dotProduct, smul_eq_mul]
    by_cases h : (l : ℕ) < i + 2
    · have := hθ l (i + 1) (by omega) (by omega)
      nlinarith [mul_self_nonneg (a l ⬝ᵥ x)]
    · rw [hax, dite_eq_right h]
      simp
  have h2 : x ⬝ᵥ x = y ⬝ᵥ y := by
    rw [dotProduct, Fin.sum_univ_succAbove _ v, hx0, mul_zero, zero_add]
    rfl
  have h3 : x ⬝ᵥ A *ᵥ x = y ⬝ᵥ rest A v *ᵥ y := by
    rw [dotProduct, Fin.sum_univ_succAbove _ v, hx0, zero_mul, zero_add]
    refine sum_congr rfl fun z _ => ?_
    rw [mulVec, dotProduct, Fin.sum_univ_succAbove _ v, hx0, mul_zero, zero_add]
    rfl
  have h4 : ν i * y ⬝ᵥ y ≤ y ⬝ᵥ rest A v *ᵥ y := by
    rw [hbc y (rest A v *ᵥ y), hbc y y, mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [hsymmB, hb, smul_dotProduct, smul_eq_mul]
    by_cases h : (l : ℕ) < i
    · have := hy0 ⟨l, h⟩
      have e1 : (⟨l, h⟩ : Fin i).castLE hi.le = l := rfl
      rw [e1] at this
      rw [this]
      simp
    · have := hν i l (by omega) l.isLt
      nlinarith [mul_self_nonneg (b l ⬝ᵥ y)]
  rw [← h3, ← h2] at h4
  exact le_of_mul_le_mul_right (h4.trans h1) hxx

/-! ### The theorem -/

theorem nonneg_fin (n : ℕ) : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (θ : ℕ → ℝ), A.IsHermitian →
    (∀ x y, x ≠ y → 0 ≤ A x y) → (∀ i j, i ≤ j → j < n → θ i ≤ θ j) →
    A.charpoly = ∏ i ∈ range n, (X - C (θ i)) →
    ∀ k ≤ n, ∀ x y, 0 ≤ aeval A (∏ i ∈ range k, (X - C (θ i))) x y := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ x => x.elim0
  | succ n ih =>
    intro A θ hA h0 hθ hc k hk x v
    obtain ⟨θ', a, hθ', hc', ha, hao, hac⟩ := exists_eigen (Equiv.refl _) hA
    have hB : (rest A v).IsHermitian := hA.submatrix _
    obtain ⟨ν, b, hν, hcν, hb, -, hbc⟩ := exists_eigen (Equiv.refl _) hB
    refine column_nonneg A v (fun x hx => h0 x v hx) hc (fun i j hij hj => hθ i j hij (by omega))
      hcν (fun i hi => ?_) (ih _ ν hB (fun x y hxy => h0 _ _ ?_) hν hcν) hk x
    · rw [eq_of_prod_eq hθ hθ' (hc.symm.trans hc') (by omega : i + 1 < n + 1)]
      exact interlace hA v hθ' hν ha hb hao hac hbc hi
    · exact fun h => hxy (Fin.succAbove_right_injective h)

/-- **Micchelli and Willoughby**, in a form where the diagonal entries may have any sign. -/
theorem nonneg {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (h0 : ∀ x y, x ≠ y → 0 ≤ A x y) {θ : ℕ → ℝ}
    (hθ : ∀ i j, i ≤ j → j < Fintype.card V → θ i ≤ θ j)
    (hc : A.charpoly = ∏ i ∈ range (Fintype.card V), (X - C (θ i))) {k : ℕ}
    (hk : k ≤ Fintype.card V) (x y : V) :
    0 ≤ aeval A (∏ i ∈ range k, (X - C (θ i))) x y := by
  let e := Fintype.equivFin V
  have h := nonneg_fin (Fintype.card V) (reindex e e A) θ (hA.submatrix _)
    (fun x y hxy => h0 _ _ fun h => hxy (e.symm.injective h)) hθ
    ((charpoly_reindex e A).trans hc) k hk (e x) (e y)
  have h1 : aeval (reindex e e A) (∏ i ∈ range k, (X - C (θ i))) =
      reindex e e (aeval A (∏ i ∈ range k, (X - C (θ i)))) :=
    aeval_algHom_apply (reindexAlgEquiv ℝ ℝ e) A _
  rw [h1] at h
  simpa using h

/-- **Theorem of Micchelli and Willoughby.**  Let `A` be a symmetric matrix with nonnegative entries
and with eigenvalues `θ 0 ≤ θ 1 ≤ ⋯ ≤ θ (n - 1)`.  Then for `k ≤ n` all entries of the product
`(A - θ 0) (A - θ 1) ⋯ (A - θ (k - 1))` are nonnegative.  The hypothesis on the characteristic
polynomial says that `θ` lists the eigenvalues, each as often as its multiplicity. -/
theorem micchelli_willoughby {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (h0 : ∀ x y, 0 ≤ A x y) {θ : Fin (Fintype.card V) → ℝ} (hθ : Monotone θ)
    (hc : A.charpoly = ∏ i, (X - C (θ i))) (k : ℕ) (hk : k ≤ Fintype.card V) (x y : V) :
    0 ≤ (List.ofFn fun i : Fin k => A - θ (i.castLE hk) • (1 : Matrix V V ℝ)).prod x y := by
  let η : ℕ → ℝ := fun i => if h : i < Fintype.card V then θ ⟨i, h⟩ else 0
  have hη : ∀ i : Fin (Fintype.card V), η i = θ i := fun i => dite_eq_left i.isLt
  have h := nonneg (A := A) hA (fun x y _ => h0 x y) (θ := η)
    (fun i j hij hj => by
      simp only [η]
      rw [dite_eq_left hj, dite_eq_left (lt_of_le_of_lt hij hj)]
      exact hθ (Fin.mk_le_mk.2 hij))
    (by
      rw [hc, prod_range]
      exact prod_congr rfl fun i _ => by rw [hη]) hk x y
  have h1 : (List.ofFn fun i : Fin k => A - θ (i.castLE hk) • (1 : Matrix V V ℝ)).prod =
      aeval A (∏ i ∈ range k, (X - C (η i))) := by
    rw [prod_range, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    have := hη (i.castLE hk)
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [← this]
    rfl
  rw [h1]
  exact h

end MicchelliWilloughby
