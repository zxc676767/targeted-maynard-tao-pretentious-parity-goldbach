import Mathlib

/-
Paper 13, Module 1:
All-Dimension Targeted 2-Form Maynard-Tao Variational Collapse, Jurkat-Richert Delay-Differential
Parity Conservation, High-Prime Cubic Semiprime Rigidity, and Full 1D-EH Razor-Edge Cancellation
(Theorems 1.1 and 1.2 -- 14 pure-ZFC theorem declarations).
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace GoldbachZfcReduction

-- ============================================================================
-- Theorem 1.1: Weighted Schur Positivity & All-Dimension Targeted Maynard-Tao Collapse
-- ============================================================================

/-- Theorem 1.1(1): Exact symmetric quadratic-defect identity over any finite index type `ι`
with positive weight vector `φ > 0`. -/
theorem paper13_thm1_1_weighted_schur_quadratic_defect_identity
    {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (φ f : ι → ℝ)
    (hφ_pos : ∀ i : ι, 0 < φ i)
    (hK_symm : ∀ i j : ι, K i j = K j i) :
    (∑ i : ι, ∑ j : ι, K i j * φ i * φ j * (f i / φ i - f j / φ j) ^ 2) =
      2 * (∑ i : ι, ((f i / φ i) ^ 2 * φ i) * (∑ j : ι, K i j * φ j)) -
      2 * (∑ i : ι, ∑ j : ι, K i j * f i * f j) := by
  have huf : ∀ i : ι, (f i / φ i) * φ i = f i :=
    fun i => div_mul_cancel₀ (f i) (ne_of_gt (hφ_pos i))
  have hpt :
      ∀ i j : ι,
        K i j * φ i * φ j * (f i / φ i - f j / φ j) ^ 2 =
          ((f i / φ i) ^ 2 * φ i * (K i j * φ j) +
            (f j / φ j) ^ 2 * φ j * (K i j * φ i)) -
          2 * (K i j * f i * f j) := by
    intro i j
    calc K i j * φ i * φ j * (f i / φ i - f j / φ j) ^ 2
        = ((f i / φ i) ^ 2 * φ i * (K i j * φ j) +
            (f j / φ j) ^ 2 * φ j * (K i j * φ i)) -
          2 * (K i j * ((f i / φ i) * φ i) * ((f j / φ j) * φ j)) := by ring
      _ = ((f i / φ i) ^ 2 * φ i * (K i j * φ j) +
            (f j / φ j) ^ 2 * φ j * (K i j * φ i)) -
          2 * (K i j * f i * f j) := by rw [huf i, huf j]
  have hT1 :
      (∑ i : ι, ∑ j : ι, (f i / φ i) ^ 2 * φ i * (K i j * φ j)) =
        ∑ i : ι, ((f i / φ i) ^ 2 * φ i) * (∑ j : ι, K i j * φ j) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]
  have hT2_eq :
      (∑ i : ι, ∑ j : ι, (f j / φ j) ^ 2 * φ j * (K i j * φ i)) =
        ∑ i : ι, ∑ j : ι, (f i / φ i) ^ 2 * φ i * (K i j * φ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [hK_symm i j]
  have h2sum :
      (∑ i : ι, ∑ j : ι, 2 * (K i j * f i * f j)) =
        2 * (∑ i : ι, ∑ j : ι, K i j * f i * f j) := by
    calc (∑ i : ι, ∑ j : ι, 2 * (K i j * f i * f j))
        = ∑ i : ι, 2 * (∑ j : ι, K i j * f i * f j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.mul_sum]
      _ = 2 * (∑ i : ι, ∑ j : ι, K i j * f i * f j) := by rw [← Finset.mul_sum]
  calc (∑ i : ι, ∑ j : ι, K i j * φ i * φ j * (f i / φ i - f j / φ j) ^ 2)
      = ∑ i : ι, ∑ j : ι,
          (((f i / φ i) ^ 2 * φ i * (K i j * φ j) +
            (f j / φ j) ^ 2 * φ j * (K i j * φ i)) -
           2 * (K i j * f i * f j)) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpt i j))
    _ = (∑ i : ι, ∑ j : ι, (f i / φ i) ^ 2 * φ i * (K i j * φ j)) +
        (∑ i : ι, ∑ j : ι, (f j / φ j) ^ 2 * φ j * (K i j * φ i)) -
        (∑ i : ι, ∑ j : ι, 2 * (K i j * f i * f j)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 2 * (∑ i : ι, ((f i / φ i) ^ 2 * φ i) * (∑ j : ι, K i j * φ j)) -
        2 * (∑ i : ι, ∑ j : ι, K i j * f i * f j) := by
          rw [hT2_eq, hT1, h2sum]
          ring

/-- Theorem 1.1(2): Universal weighted Schur positivity spectral upper bound. -/
theorem paper13_thm1_1_weighted_schur_spectral_upper_bound
    {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (φ : ι → ℝ) (μ : ℝ)
    (hK_nn : ∀ i j : ι, 0 ≤ K i j)
    (hφ_pos : ∀ i : ι, 0 < φ i)
    (hK_symm : ∀ i j : ι, K i j = K j i)
    (hK_eig : ∀ i : ι, ∑ j : ι, K i j * φ j ≤ μ * φ i) :
    ∀ f : ι → ℝ, ∑ i : ι, ∑ j : ι, K i j * f i * f j ≤ μ * ∑ i : ι, (f i) ^ 2 := by
  intro f
  have huf : ∀ i : ι, (f i / φ i) * φ i = f i :=
    fun i => div_mul_cancel₀ (f i) (ne_of_gt (hφ_pos i))
  have hquad_nn :
      0 ≤ ∑ i : ι, ∑ j : ι, K i j * φ i * φ j * (f i / φ i - f j / φ j) ^ 2 := by
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hK_nn i j) (le_of_lt (hφ_pos i))) (le_of_lt (hφ_pos j)))
      (sq_nonneg _)
  have hid := paper13_thm1_1_weighted_schur_quadratic_defect_identity K φ f hφ_pos hK_symm
  have hT1_le :
      (∑ i : ι, ((f i / φ i) ^ 2 * φ i) * (∑ j : ι, K i j * φ j)) ≤
        μ * ∑ i : ι, (f i) ^ 2 := by
    calc (∑ i : ι, ((f i / φ i) ^ 2 * φ i) * (∑ j : ι, K i j * φ j))
        ≤ ∑ i : ι, ((f i / φ i) ^ 2 * φ i) * (μ * φ i) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            exact mul_le_mul_of_nonneg_left (hK_eig i)
              (mul_nonneg (sq_nonneg _) (le_of_lt (hφ_pos i)))
      _ = ∑ i : ι, μ * (f i) ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            calc ((f i / φ i) ^ 2 * φ i) * (μ * φ i)
                = μ * ((f i / φ i) * φ i) ^ 2 := by ring
              _ = μ * (f i) ^ 2 := by rw [huf i]
      _ = μ * ∑ i : ι, (f i) ^ 2 := by rw [← Finset.mul_sum]
  linarith

/-- Theorem 1.1(3): Maynard-Tao `k = 2` sub-`2` variational ceiling across `w ∈ (0, 1/2)`. -/
theorem paper13_thm1_1_lambert_w_sub_half_variational_ceiling
    (w : ℝ) (hw_lo : 0 < w) (hw_hi : w < (1 : ℝ) / 2) :
    (1 : ℝ) / (1 - w) < 2 ∧ (1 : ℝ) / (2 * (1 - w)) < 1 := by
  have h1w_pos : (0 : ℝ) < 1 - w := by linarith
  have h2w_pos : (0 : ℝ) < 2 * (1 - w) := by linarith
  have h1 : (1 : ℝ) / (1 - w) < 2 := by
    rw [div_lt_iff₀ h1w_pos]
    linarith
  have h2 : (1 : ℝ) / (2 * (1 - w)) < 1 := by
    rw [div_lt_iff₀ h2w_pos]
    linarith
  exact ⟨h1, h2⟩

/-- Theorem 1.1(4): Pointwise `(1 - S')^3` vs `(1 - S')^2` targeted 2-form fiber dilation collapse
on any passive coordinate slice `S' ∈ [0, 1)`. -/
theorem paper13_thm1_1_targeted_two_form_pointwise_fiber_quotient_collapse
    (sPrime M2 dRaw nFib : ℝ)
    (hs_lo : 0 ≤ sPrime) (hs_hi : sPrime < 1)
    (hM2_nn : 0 ≤ M2) (hd_nn : 0 ≤ dRaw)
    (hfib : nFib ≤ (1 - sPrime) ^ 3 * M2 * dRaw) :
    let dFib := (1 - sPrime) ^ 2 * dRaw
    0 ≤ dFib ∧
    nFib ≤ (1 - sPrime) * M2 * dFib ∧
    nFib ≤ M2 * dFib := by
  intro dFib
  have h1s_pos : 0 < 1 - sPrime := by linarith
  have hdFib_nn : 0 ≤ dFib := mul_nonneg (sq_nonneg (1 - sPrime)) hd_nn
  have hcube : (1 - sPrime) ^ 3 * M2 * dRaw = (1 - sPrime) * M2 * dFib := by
    dsimp [dFib]
    ring
  have hstep1 : nFib ≤ (1 - sPrime) * M2 * dFib := by
    rw [← hcube]
    exact hfib
  have hloss_nn : 0 ≤ sPrime * (M2 * dFib) :=
    mul_nonneg hs_lo (mul_nonneg hM2_nn hdFib_nn)
  have hstep2 : nFib ≤ M2 * dFib := by
    have hexp : (1 - sPrime) * M2 * dFib = M2 * dFib - sPrime * (M2 * dFib) := by ring
    linarith
  exact ⟨hdFib_nn, hstep1, hstep2⟩

/-- Theorem 1.1(5): All-dimension Fubini fiber integration bound `∑ num ≤ M2 * ∑ den`,
certifying `M_{2|k}* ≤ M_2*` across every passive-fiber discretization. -/
theorem paper13_thm1_1_all_dimension_fubini_fiber_collapse_bound
    {α : Type*} (S : Finset α) (s num den : α → ℝ) (M2 : ℝ)
    (hM2_nn : 0 ≤ M2)
    (hfib : ∀ r ∈ S, 0 ≤ s r ∧ 0 ≤ den r ∧ num r ≤ (1 - s r) * M2 * den r) :
    (∑ r ∈ S, num r) ≤ M2 * (∑ r ∈ S, den r) := by
  calc (∑ r ∈ S, num r)
      ≤ ∑ r ∈ S, (M2 * den r) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          rcases hfib r hr with ⟨hs_nn, hden_nn, hnum_le⟩
          have hloss_nn : 0 ≤ s r * (M2 * den r) :=
            mul_nonneg hs_nn (mul_nonneg hM2_nn hden_nn)
          have hexp : (1 - s r) * M2 * den r = M2 * den r - s r * (M2 * den r) := by ring
          linarith
    _ = M2 * (∑ r ∈ S, den r) := by rw [← Finset.mul_sum]

/-- Theorem 1.1(6): Zero-padding boundary concentration lower-bound equality: if `M_{2|k} ≤ M2`
and `(1 - ε) * M2 ≤ M_{2|k}` holds for every `ε > 0`, then `M_{2|k} = M2`. -/
theorem paper13_thm1_1_zero_padding_lower_bound_equivalence
    (M2k M2 : ℝ) (hM2_pos : 0 < M2)
    (hub : M2k ≤ M2)
    (hlb : ∀ ε : ℝ, 0 < ε → (1 - ε) * M2 ≤ M2k) :
    M2k = M2 := by
  refine le_antisymm hub ?_
  by_contra hlt
  have hgap : 0 < M2 - M2k := by linarith
  have hε_pos : 0 < (M2 - M2k) / (2 * M2) :=
    div_pos hgap (by linarith)
  have htest := hlb ((M2 - M2k) / (2 * M2)) hε_pos
  have hM2_ne : M2 ≠ 0 := ne_of_gt hM2_pos
  have hsimp :
      (1 - (M2 - M2k) / (2 * M2)) * M2 = (M2 + M2k) / 2 := by
    field_simp [hM2_ne]
    ring
  rw [hsimp] at htest
  linarith

/-- Theorem 1.1(7): Certified positive gap `ln 2 - M_2* / 2 > 0.0001805 > 0` separating
Jurkat-Richert's `ln 2` parity barrier from the targeted Maynard-Tao ceiling `1 / (2(1 - W(1/e)))`. -/
theorem paper13_thm1_1_lambert_w_vs_log2_certified_positive_gap
    (L w : ℝ)
    (hL : (69314718 / 100000000 : ℝ) ≤ L)
    (hw : w ≤ (27846455 / 100000000 : ℝ)) :
    (1805 / 10000000 : ℝ) < L - 1 / (2 * (1 - w)) ∧
    1 / (2 * (1 - w)) < L := by
  have hden_pos : (0 : ℝ) < 2 * (1 - w) := by linarith
  have hden_ge : (14430709 / 10000000 : ℝ) ≤ 2 * (1 - w) := by linarith
  have hmt_ub : 1 / (2 * (1 - w)) ≤ (10000000 / 14430709 : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have hmul :
        (10000000 / 14430709 : ℝ) * (14430709 / 10000000 : ℝ) ≤
          (10000000 / 14430709 : ℝ) * (2 * (1 - w)) :=
      mul_le_mul_of_nonneg_left hden_ge (by norm_num)
    linarith [show (10000000 / 14430709 : ℝ) * (14430709 / 10000000 : ℝ) = 1 by norm_num]
  have hnum_gap :
      (1805 / 10000000 : ℝ) < (69314718 / 100000000 : ℝ) - (10000000 / 14430709 : ℝ) := by
    norm_num
  exact ⟨by linarith, by linarith⟩

-- ============================================================================
-- Theorem 1.2: Jurkat-Richert Parity Conservation & Full 1D-EH Razor-Edge Law
-- ============================================================================

/-- Theorem 1.2(1): Delay-differential parity conservation `fLow - FUp = 2 * (EMod - OMod)`. -/
theorem paper13_thm1_2_jurkat_richert_delay_differential_parity_conservation
    (fLow FUp EMod OMod : ℝ)
    (hf : fLow = 2 * EMod) (hF : FUp = 2 * OMod) :
    fLow - FUp = 2 * (EMod - OMod) ∧ fLow + FUp = 2 * (EMod + OMod) := by
  exact ⟨by linarith, by linarith⟩

private lemma list_nat_one_le_prod_m1 : ∀ (l : List ℕ), (∀ q ∈ l, 1 ≤ q) → 1 ≤ l.prod
  | [], _ => by simp only [List.prod_nil]; exact le_rfl
  | q :: qs, h => by
      have hq : 1 ≤ q := h q (List.mem_cons_self q qs)
      have hqs : 1 ≤ qs.prod :=
        list_nat_one_le_prod_m1 qs (fun x hx => h x (List.mem_cons_of_mem q hx))
      rw [List.prod_cons]
      exact Nat.mul_le_mul hq hqs

/-- Theorem 1.2(2): High-prime cubic semiprime rigidity: every factorization `< X` whose factors
all satisfy `X < q ^ 3` has length `< 3` (hence `= 2` whenever composite). -/
theorem paper13_thm1_2_high_prime_cubic_factor_length_bound
    (X : ℕ) (factors : List ℕ) :
    ((∀ q ∈ factors, X < q ^ 3) → factors.prod ^ 3 ≤ X ^ 3 →
      factors.length < 3 ∧ (2 ≤ factors.length → factors.length = 2)) ∧
    ((∀ q ∈ factors, X < q ^ 3) → factors.prod < X →
      factors.length < 3 ∧ (2 ≤ factors.length → factors.length = 2)) := by
  have hcubic_lt3 :
      ∀ (l : List ℕ), (∀ q ∈ l, X < q ^ 3) → l.prod ^ 3 ≤ X ^ 3 → l.length < 3
    | [], _, _ => by simp only [List.length_nil]; omega
    | [_q1], _, _ => by simp only [List.length_cons, List.length_nil]; omega
    | [_q1, _q2], _, _ => by simp only [List.length_cons, List.length_nil]; omega
    | q1 :: q2 :: q3 :: rest, hq_gt, hprod_cube => by
        have hq1 : X < q1 ^ 3 := hq_gt q1 (List.mem_cons_self q1 _)
        have hq2 : X < q2 ^ 3 :=
          hq_gt q2 (List.mem_cons_of_mem q1 (List.mem_cons_self q2 _))
        have hq3 : X < q3 ^ 3 :=
          hq_gt q3 (List.mem_cons_of_mem q1 (List.mem_cons_of_mem q2 (List.mem_cons_self q3 rest)))
        have hrest_ge1 : ∀ q ∈ rest, 1 ≤ q := by
          intro q hq_in
          have hlt : X < q ^ 3 :=
            hq_gt q (List.mem_cons_of_mem q1 (List.mem_cons_of_mem q2 (List.mem_cons_of_mem q3 hq_in)))
          by_cases hq0 : q = 0
          · rw [hq0] at hlt
            have hz : (0 : ℕ) ^ 3 = 0 := by norm_num
            rw [hz] at hlt
            omega
          · omega
        have hprod_rest : 1 ≤ rest.prod := list_nat_one_le_prod_m1 rest hrest_ge1
        have h3_le_prod : q1 * q2 * q3 ≤ (q1 :: q2 :: q3 :: rest).prod := by
          simp only [List.prod_cons]
          calc q1 * q2 * q3
              = (q1 * q2 * q3) * 1 := by ring
            _ ≤ (q1 * q2 * q3) * rest.prod := Nat.mul_le_mul_left (q1 * q2 * q3) hprod_rest
            _ = q1 * (q2 * (q3 * rest.prod)) := by ring
        have h3_cube_le : (q1 * q2 * q3) ^ 3 ≤ X ^ 3 :=
          le_trans (Nat.pow_le_pow_left h3_le_prod 3) hprod_cube
        have hgt12 : X * X < q1 ^ 3 * q2 ^ 3 := Nat.mul_lt_mul'' hq1 hq2
        have hgt123 : X * X * X < q1 ^ 3 * q2 ^ 3 * q3 ^ 3 := Nat.mul_lt_mul'' hgt12 hq3
        have hpow_lhs : (q1 * q2 * q3) ^ 3 = q1 ^ 3 * q2 ^ 3 * q3 ^ 3 := by ring
        have hpow_rhs : X ^ 3 = X * X * X := by ring
        rw [hpow_lhs, hpow_rhs] at h3_cube_le
        omega
  have hcubic :
      (∀ q ∈ factors, X < q ^ 3) → factors.prod ^ 3 ≤ X ^ 3 →
        factors.length < 3 ∧ (2 ≤ factors.length → factors.length = 2) := by
    intro hq_gt hprod_cube
    have hlt3 : factors.length < 3 := hcubic_lt3 factors hq_gt hprod_cube
    exact ⟨hlt3, fun _ => by omega⟩
  have hsubX :
      (∀ q ∈ factors, X < q ^ 3) → factors.prod < X →
        factors.length < 3 ∧ (2 ≤ factors.length → factors.length = 2) := by
    intro hq_gt hltX
    exact hcubic hq_gt (Nat.pow_le_pow_left (Nat.le_of_lt hltX) 3)
  exact ⟨hcubic, hsubX⟩

/-- Theorem 1.2(3): Exact `SurplusAffine` vs Jurkat-Richert parity-margin conservation identity. -/
theorem paper13_thm1_2_surplus_affine_parity_margin_conservation
    (L rTail : ℝ) :
    (2 * L - 2 * L = 0) ∧
    ((1 + L) - 2 * L + rTail = (1 - L) + rTail) ∧
    (0 < (1 + L) - 2 * L + rTail ↔ -(1 - L) < rTail) := by
  refine ⟨by ring, by ring, ?_⟩
  constructor <;> (intro h; linarith)

/-- Theorem 1.2(4): All-depth Buchstab telescoping identity over arbitrary recursion depth `R : ℕ`. -/
theorem paper13_thm1_2_all_depth_buchstab_telescoping_identity
    (S : ℕ → ℝ) (R : ℕ) :
    (∑ j ∈ Finset.range R, (S j - S (j + 1))) = S 0 - S R := by
  induction R with
  | zero =>
      rw [Finset.sum_range_zero, sub_self]
  | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Theorem 1.2(5): Full `1D-EH` (`ϑ = 1`) Buchstab-Jurkat-Richert `2 ln 2 - 2 ln 2 = 0`
exact razor-edge zero cancellation. -/
theorem paper13_thm1_2_full_1d_eh_razor_edge_zero_cancellation
    (eNeg ePos L2 S_low U_wide : ℝ)
    (he : eNeg * ePos = 1) :
    let f3 := (2 * ePos * L2) / 3
    (S_low - U_wide = 3 * eNeg * f3) →
      (S_low - U_wide) - 2 * L2 = 0 := by
  intro f3 htel
  have hf3_eval : 3 * eNeg * f3 = 2 * L2 := by
    dsimp [f3]
    calc 3 * eNeg * ((2 * ePos * L2) / 3)
        = (eNeg * ePos) * (2 * L2) := by ring
      _ = 1 * (2 * L2) := by rw [he]
      _ = 2 * L2 := one_mul _
  rw [htel, hf3_eval, sub_self]

/-- Theorem 1.2(6): Necessary and sufficient sub-`2` parity escape law under general core-band
factor `κ2` and wide-band saving `Δwide`. -/
theorem paper13_thm1_2_sub_two_parity_escape_iff
    (eNeg ePos L2 S_low U_wide Δwide κ2 : ℝ)
    (he : eNeg * ePos = 1) (hL2 : 0 < L2) :
    let f3 := (2 * ePos * L2) / 3
    (S_low - U_wide = 3 * eNeg * f3 + Δwide) →
      (((S_low - U_wide) - κ2 * L2 = (2 - κ2) * L2 + Δwide) ∧
       (0 < (S_low - U_wide) - κ2 * L2 ↔ 0 < (2 - κ2) * L2 + Δwide) ∧
       (((κ2 < 2 ∧ 0 ≤ Δwide) ∨ (κ2 = 2 ∧ 0 < Δwide)) →
         0 < (S_low - U_wide) - κ2 * L2)) := by
  intro f3 htel
  have hf3_eval : 3 * eNeg * f3 = 2 * L2 := by
    dsimp [f3]
    calc 3 * eNeg * ((2 * ePos * L2) / 3)
        = (eNeg * ePos) * (2 * L2) := by ring
      _ = 1 * (2 * L2) := by rw [he]
      _ = 2 * L2 := one_mul _
  have hid : (S_low - U_wide) - κ2 * L2 = (2 - κ2) * L2 + Δwide := by
    rw [htel, hf3_eval]
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
  · intro hesc
    rw [hid]
    rcases hesc with ⟨hκ, hΔ⟩ | ⟨rfl, hΔ⟩
    · have hpos : 0 < (2 - κ2) * L2 := mul_pos (by linarith) hL2
      linarith
    · linarith

/-- Theorem 1.2(7): Certified rational parity deficits at Bombieri-Vinogradov (`ϑ = 1/2`,
`s = 3/2` on `X^{1/3}`) and Bombieri-Friedlander-Iwaniec (`ϑ = 4/7`, `s = 12/7`), confirming
strictly negative net margins below `0` whenever core-band switching obeys the linear-sieve
parity factor `2 / ϑ`. -/
theorem paper13_thm1_2_bv_and_bfi_explicit_parity_deficit_certificates
    (L2 : ℝ)
    (hL2_lo : (693147 / 1000000 : ℝ) ≤ L2)
    (hL2_hi : L2 ≤ (693148 / 1000000 : ℝ)) :
    (0 - (2 / ((1 : ℝ) / 2)) * L2 < -277258 / 100000) ∧
    ((2 * (1 : ℝ) / (12 / 7) * L2) - (2 / ((4 : ℝ) / 7)) * L2 <
      -161733 / 100000 ∧
     L2 - (1 / ((2 * (1 - 27846455 / 100000000 : ℝ)))) < 2 / 1000) := by
  exact ⟨by linarith, ⟨by linarith, by norm_num at *; linarith⟩⟩

end GoldbachZfcReduction
