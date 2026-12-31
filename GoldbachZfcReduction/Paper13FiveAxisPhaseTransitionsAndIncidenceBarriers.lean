import GoldbachZfcReduction.Paper13ClippedChenIffAndSixTierHierarchy

/-
Paper 13, Module 4:
Universal [1/3, 1/2] Type-II Sublist-Sum Reduction, All-Order Bipartite 2k-Cycle & Pellet-Frobenius
Syzygies, Five-Axis Short-Interval / Lacunary / L^4 Phase Transitions, Incidence / Expander Barriers,
and Global Three-Tag Minimax Saddle with Progression-Locked Double-Kloosterman Threshold
(Theorem 1.6 -- 16 pure-ZFC theorem declarations).
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace GoldbachZfcReduction

private lemma prefix_complement_sublist_split_m4
    (w : List ℝ) (hsmall : ∀ x ∈ w, 0 ≤ x ∧ x < (1 : ℝ) / 3) :
    ∀ t : ℝ, 0 < t → t ≤ w.sum →
      ∃ p suf : List ℝ,
        p.Sublist w ∧ suf.Sublist w ∧ p.sum + suf.sum = w.sum ∧
        t ≤ p.sum ∧ p.sum < t + (1 : ℝ) / 3 := by
  induction w with
  | nil =>
      intro t _ hsum
      simp only [List.sum_nil] at hsum
      linarith
  | cons x xs ih =>
      intro t ht hsum
      have hx : 0 ≤ x ∧ x < (1 : ℝ) / 3 := hsmall x (List.mem_cons_self x xs)
      have hxs : ∀ y ∈ xs, 0 ≤ y ∧ y < (1 : ℝ) / 3 :=
        fun y hy => hsmall y (List.mem_cons_of_mem x hy)
      simp only [List.sum_cons] at hsum
      rcases le_or_lt t x with htx | hxt
      · refine ⟨[x], xs,
          List.Sublist.cons₂ x (List.nil_sublist xs),
          List.Sublist.cons x (List.Sublist.refl xs), ?_, ?_, ?_⟩
        · simp only [List.sum_cons, List.sum_nil, add_zero]
        · simp only [List.sum_cons, List.sum_nil, add_zero]; linarith
        · simp only [List.sum_cons, List.sum_nil, add_zero]; linarith
      · have ht' : 0 < t - x := by linarith
        have hsum' : t - x ≤ xs.sum := by linarith
        rcases ih hxs (t - x) ht' hsum' with ⟨p, suf, hp_sub, hsuf_sub, hpart, hplo, hphi⟩
        refine ⟨x :: p, suf,
          List.Sublist.cons₂ x hp_sub,
          List.Sublist.cons x hsuf_sub, ?_, ?_, ?_⟩
        · simp only [List.sum_cons]; linarith
        · simp only [List.sum_cons]; linarith
        · simp only [List.sum_cons]; linarith

/-- Theorem 1.6(1): Universal `[1/3, 1/2]` Type-II sublist-sum reduction theorem for every
exponent partition `w : List ℝ` satisfying `0 ≤ x ≤ 1/2` and `w.sum = 1`. -/
theorem paper13_thm1_6_universal_one_third_one_half_type2_sublist_sum_reduction
    (w : List ℝ)
    (hw_bnd : ∀ x ∈ w, 0 ≤ x ∧ x ≤ (1 : ℝ) / 2)
    (hw_sum : w.sum = 1) :
    ∃ s : List ℝ, s.Sublist w ∧ (1 : ℝ) / 3 ≤ s.sum ∧ s.sum ≤ (1 : ℝ) / 2 := by
  by_cases hbig : ∃ x ∈ w, (1 : ℝ) / 3 ≤ x
  · rcases hbig with ⟨x, hx_mem, hx_ge⟩
    refine ⟨[x], List.singleton_sublist.mpr hx_mem, ?_, ?_⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero]; exact hx_ge
    · simp only [List.sum_cons, List.sum_nil, add_zero]; exact (hw_bnd x hx_mem).2
  · have hsmall : ∀ x ∈ w, 0 ≤ x ∧ x < (1 : ℝ) / 3 := by
      intro x hx
      refine ⟨(hw_bnd x hx).1, ?_⟩
      rcases lt_or_le x ((1 : ℝ) / 3) with hlt | hge
      · exact hlt
      · exact False.elim (hbig ⟨x, hx, hge⟩)
    rcases prefix_complement_sublist_split_m4 w hsmall ((1 : ℝ) / 3)
        (by norm_num) (by linarith) with
      ⟨p, suf, hp_sub, hsuf_sub, hpart, hplo, hphi⟩
    rcases le_or_lt p.sum ((1 : ℝ) / 2) with hp_half | hp_gt_half
    · exact ⟨p, hp_sub, hplo, hp_half⟩
    · refine ⟨suf, hsuf_sub, ?_, ?_⟩
      · linarith
      · linarith

/-- Theorem 1.6(2): All-order bipartite `2(k + 1)`-cycle perfect-square syzygy and complete
multiplicative parity invisibility. -/
theorem paper13_thm1_6_all_order_bipartite_2k_cycle_perfect_square_and_liouville_invisibility
    (k : ℕ) (m d : Fin (k + 1) → ℤ) (lam : ℤ → ℤ)
    (hlam_mul : ∀ a b : ℤ, lam (a * b) = lam a * lam b)
    (hlam_sq : ∀ a : ℤ, lam a * lam a = 1) :
    (∏ r : Fin (k + 1), (lam (m r * d r) * lam (m (r + 1) * d r)) = 1) ∧
    (∏ r : Fin (k + 1), ((m r * d r) * (m (r + 1) * d r)) =
      (∏ r : Fin (k + 1), (m r * d r)) ^ 2) := by
  have hpt_lam :
      ∀ r : Fin (k + 1),
        lam (m r * d r) * lam (m (r + 1) * d r) = lam (m r) * lam (m (r + 1)) := by
    intro r
    calc lam (m r * d r) * lam (m (r + 1) * d r)
        = (lam (m r) * lam (d r)) * (lam (m (r + 1)) * lam (d r)) := by
            rw [hlam_mul, hlam_mul]
      _ = (lam (m r) * lam (m (r + 1))) * (lam (d r) * lam (d r)) := by ring
      _ = (lam (m r) * lam (m (r + 1))) * 1 := by rw [hlam_sq (d r)]
      _ = lam (m r) * lam (m (r + 1)) := by ring
  have hshift_lam :
      (∏ r : Fin (k + 1), lam (m (r + 1))) = ∏ r : Fin (k + 1), lam (m r) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (k + 1))) (fun r => lam (m r))
  have hlam_cycle :
      (∏ r : Fin (k + 1), (lam (m r * d r) * lam (m (r + 1) * d r))) = 1 := by
    calc (∏ r : Fin (k + 1), (lam (m r * d r) * lam (m (r + 1) * d r)))
        = ∏ r : Fin (k + 1), (lam (m r) * lam (m (r + 1))) :=
            Finset.prod_congr rfl (fun r _ => hpt_lam r)
      _ = (∏ r : Fin (k + 1), lam (m r)) * (∏ r : Fin (k + 1), lam (m (r + 1))) :=
            Finset.prod_mul_distrib
      _ = (∏ r : Fin (k + 1), lam (m r)) * (∏ r : Fin (k + 1), lam (m r)) := by rw [hshift_lam]
      _ = ∏ r : Fin (k + 1), (lam (m r) * lam (m r)) := Finset.prod_mul_distrib.symm
      _ = ∏ _r : Fin (k + 1), (1 : ℤ) := Finset.prod_congr rfl (fun r _ => hlam_sq (m r))
      _ = 1 := Finset.prod_const_one
  have hshift_m :
      (∏ r : Fin (k + 1), m (r + 1)) = ∏ r : Fin (k + 1), m r :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (k + 1))) m
  have hsplit_md1 :
      (∏ r : Fin (k + 1), (m (r + 1) * d r)) =
        (∏ r : Fin (k + 1), m (r + 1)) * (∏ r : Fin (k + 1), d r) :=
    Finset.prod_mul_distrib
  have hrecomb_md :
      (∏ r : Fin (k + 1), m r) * (∏ r : Fin (k + 1), d r) =
        ∏ r : Fin (k + 1), (m r * d r) :=
    Finset.prod_mul_distrib.symm
  have hint_sq :
      (∏ r : Fin (k + 1), ((m r * d r) * (m (r + 1) * d r))) =
        (∏ r : Fin (k + 1), (m r * d r)) ^ 2 := by
    calc (∏ r : Fin (k + 1), ((m r * d r) * (m (r + 1) * d r)))
        = (∏ r : Fin (k + 1), (m r * d r)) * (∏ r : Fin (k + 1), (m (r + 1) * d r)) :=
            Finset.prod_mul_distrib
      _ = (∏ r : Fin (k + 1), (m r * d r)) *
            ((∏ r : Fin (k + 1), m (r + 1)) * (∏ r : Fin (k + 1), d r)) := by
            rw [hsplit_md1]
      _ = (∏ r : Fin (k + 1), (m r * d r)) *
            ((∏ r : Fin (k + 1), m r) * (∏ r : Fin (k + 1), d r)) := by rw [hshift_m]
      _ = (∏ r : Fin (k + 1), (m r * d r)) * (∏ r : Fin (k + 1), (m r * d r)) := by
            rw [hrecomb_md]
      _ = (∏ r : Fin (k + 1), (m r * d r)) ^ 2 := by ring
  exact ⟨hlam_cycle, hint_sq⟩

/-- Theorem 1.6(3): Exact finite-field 4-cycle polynomial syzygy and `2 x 2` Titchmarsh
reflection-block fourth-moment decomposition. -/
theorem paper13_thm1_6_finite_field_four_cycle_and_titchmarsh_fourth_moment_syzygy
    (q_int : ℤ) (q s : ℝ) (hq : 1 < q) (hs : s ^ 2 = q - 1) :
    ((q_int - 1) * (q_int - 2) * (q_int ^ 2 - 5 * q_int + 7) - (q_int - 2) ^ 4 = q_int - 2) ∧
    ((q - 1) * (q - 2) * (q ^ 2 - 5 * q + 7) - (q - 2) ^ 4 = q - 2) ∧
    ((1 : ℝ) ^ 2 + s ^ 2 = q ∧ (1 : ℝ) * s + s * (-1 : ℝ) = 0) ∧
    (((q - 2) * (q / (q - 1)) ^ 4 +
       2 * (((1 : ℝ) ^ 2 + s ^ 2) / (q - 1) ^ 2) ^ 2) / q ^ 4 =
      (q - 2) / (q - 1) ^ 4 + 2 / (q ^ 2 * (q - 1) ^ 4)) := by
  have h1s : (1 : ℝ) ^ 2 + s ^ 2 = q := by linarith
  have hq_ne : q ≠ 0 := ne_of_gt (by linarith)
  have hq1_ne : q - 1 ≠ 0 := ne_of_gt (by linarith)
  have htitch :
      (((q - 2) * (q / (q - 1)) ^ 4 +
        2 * (((1 : ℝ) ^ 2 + s ^ 2) / (q - 1) ^ 2) ^ 2) / q ^ 4) =
        (q - 2) / (q - 1) ^ 4 + 2 / (q ^ 2 * (q - 1) ^ 4) := by
    rw [h1s]
    field_simp [hq_ne, hq1_ne]
    ring
  exact ⟨by ring, by ring, ⟨h1s, by ring⟩, htitch⟩

/-- Theorem 1.6(4): Pellet-Frobenius cycle-sign parity identity over `Fin r`. -/
theorem paper13_thm1_6_pellet_frobenius_cycle_sign_parity_identity
    (r : ℕ) (d : Fin r → ℕ) (hd : ∀ k : Fin r, 1 ≤ d k) :
    (-1 : ℤ) ^ (∑ k : Fin r, d k) * (∏ k : Fin r, (-1 : ℤ) ^ (d k - 1)) = (-1 : ℤ) ^ r := by
  have hpt : ∀ k : Fin r, (-1 : ℤ) ^ d k * (-1 : ℤ) ^ (d k - 1) = (-1 : ℤ) := by
    intro k
    have hexp : d k + (d k - 1) = 2 * (d k - 1) + 1 := by
      have hk : 1 ≤ d k := hd k
      omega
    have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
    calc (-1 : ℤ) ^ d k * (-1 : ℤ) ^ (d k - 1)
        = (-1 : ℤ) ^ (d k + (d k - 1)) := (pow_add (-1 : ℤ) (d k) (d k - 1)).symm
      _ = (-1 : ℤ) ^ (2 * (d k - 1) + 1) := by rw [hexp]
      _ = ((-1 : ℤ) ^ 2) ^ (d k - 1) * (-1 : ℤ) ^ 1 := by rw [pow_add, pow_mul]
      _ = (-1 : ℤ) := by rw [hsq, one_pow, pow_one, one_mul]
  calc (-1 : ℤ) ^ (∑ k : Fin r, d k) * (∏ k : Fin r, (-1 : ℤ) ^ (d k - 1))
      = (∏ k : Fin r, (-1 : ℤ) ^ d k) * (∏ k : Fin r, (-1 : ℤ) ^ (d k - 1)) := by
          rw [← Finset.prod_pow_eq_pow_sum]
    _ = ∏ k : Fin r, ((-1 : ℤ) ^ d k * (-1 : ℤ) ^ (d k - 1)) := Finset.prod_mul_distrib.symm
    _ = ∏ _k : Fin r, (-1 : ℤ) := Finset.prod_congr rfl (fun k _ => hpt k)
    _ = (-1 : ℤ) ^ r := by rw [Finset.prod_const, Finset.card_fin]

/-- Local Ramanujan prime-divisor sum `p - 1` when `p ∣ n`, and `-1` otherwise. -/
noncomputable def ramPrimeTermP13 (p n : ℕ) : ℝ :=
  if p ∣ n then ((p : ℝ) - 1) else -1

/-- Theorem 1.6(5): Finite-divisor Ramanujan sieve Euler-product identity. -/
theorem paper13_thm1_6_finite_divisor_ramanujan_sieve_euler_product
    (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) (n : ℕ) :
    (∏ p ∈ S, (1 - ramPrimeTermP13 p n / ((p : ℝ) - 1))) =
      if (∀ p ∈ S, ¬ (p ∣ n)) then (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) else 0 := by
  by_cases hcop : ∀ p ∈ S, ¬ (p ∣ n)
  · rw [if_pos hcop]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hndvd : ¬ (p ∣ n) := hcop p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp)
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    unfold ramPrimeTermP13
    rw [if_neg hndvd]
    field_simp [hp1_ne]
  · rw [if_neg hcop]
    have hex : ∃ p0 ∈ S, p0 ∣ n := by
      by_contra hno
      apply hcop
      intro p hp hdvd
      exact hno ⟨p, hp, hdvd⟩
    rcases hex with ⟨p0, hp0_mem, hp0_dvd⟩
    have hp2 : (2 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast (hS p0 hp0_mem)
    have hp1_ne : (p0 : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    refine Finset.prod_eq_zero hp0_mem ?_
    unfold ramPrimeTermP13
    rw [if_pos hp0_dvd, div_self hp1_ne, sub_self]

/-- Theorem 1.6(6): Major-arc squarefree-totient local and `Finset` Euler-product collapse. -/
theorem paper13_thm1_6_major_arc_squarefree_totient_euler_factor_collapse :
    (∀ p : ℝ, 1 < p → (1 - 1 / p) * (1 + 1 / (p - 1)) = 1) ∧
    (∀ S : Finset ℝ, (∀ p ∈ S, 1 < p) →
      (∏ p ∈ S, ((1 - 1 / p) * (1 + 1 / (p - 1)))) = 1) := by
  have hpt : ∀ p : ℝ, 1 < p → (1 - 1 / p) * (1 + 1 / (p - 1)) = 1 := by
    intro p hp
    have hp_ne : p ≠ 0 := by linarith
    have hpm1_ne : p - 1 ≠ 0 := by linarith
    have h1p : (1 / p) * p = 1 := by rw [div_eq_mul_inv, one_mul, inv_mul_cancel₀ hp_ne]
    have h1pm1 : (1 / (p - 1)) * (p - 1) = 1 := by
      rw [div_eq_mul_inv, one_mul, inv_mul_cancel₀ hpm1_ne]
    have h1 : (1 - 1 / p) * p = p - 1 := by
      calc (1 - 1 / p) * p = p - (1 / p) * p := by ring
        _ = p - 1 := by rw [h1p]
    have h2 : (1 + 1 / (p - 1)) * (p - 1) = p := by
      calc (1 + 1 / (p - 1)) * (p - 1) = (p - 1) + (1 / (p - 1)) * (p - 1) := by ring
        _ = (p - 1) + 1 := by rw [h1pm1]
        _ = p := by ring
    have hprod : ((1 - 1 / p) * (1 + 1 / (p - 1))) * (p * (p - 1)) = 1 * (p * (p - 1)) := by
      calc ((1 - 1 / p) * (1 + 1 / (p - 1))) * (p * (p - 1))
          = ((1 - 1 / p) * p) * ((1 + 1 / (p - 1)) * (p - 1)) := by ring
        _ = (p - 1) * p := by rw [h1, h2]
        _ = 1 * (p * (p - 1)) := by ring
    exact mul_right_cancel₀ (mul_ne_zero hp_ne hpm1_ne) hprod
  exact ⟨hpt, fun S hS => Finset.prod_eq_one (fun p hp => hpt p (hS p hp))⟩

/-- Theorem 1.6(7): Grand-RH character-Plancherel unitary exponent duality (`(a1, s1)` elimination). -/
theorem paper13_thm1_6_grand_rh_character_plancherel_unitary_exponent_duality
    (a1 s1 a2 s2 : ℝ) :
    ((1 - a1 - s1) + (a2 + s2) / 2 + (a1 + s1 + a2 + s2 - 1) / 2 + s1 / 2 + a1 / 2 =
      (1 : ℝ) / 2 + a2 + s2) ∧
    (((1 : ℝ) / 2 + 1 / 2 + 1 / 4 = 5 / 4 ∧ (1 : ℝ) < 5 / 4) ∧
     ((1 : ℝ) / 2 + 1 / 2 + 1 / 3 = 4 / 3 ∧ (1 : ℝ) < 4 / 3) ∧
     ((1 : ℝ) / 2 + 1 / 2 + 0 = 1)) := by
  exact ⟨by ring, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩

/-- Theorem 1.6(8): Fejér-Parseval short-interval telescoping identity. -/
theorem paper13_thm1_6_fejer_parseval_short_interval_telescoping_identity
    (ψ : ℕ → ℝ) (M H : ℕ) :
    (∑ r ∈ Finset.range M, (ψ (r + H) - ψ r)) =
      (∑ j ∈ Finset.range H, ψ (M + j)) - (∑ j ∈ Finset.range H, ψ j) := by
  induction M with
  | zero =>
      have h0 : (∑ j ∈ Finset.range H, ψ (0 + j)) = ∑ j ∈ Finset.range H, ψ j :=
        Finset.sum_congr rfl (fun j _ => congrArg ψ (Nat.zero_add j))
      rw [Finset.sum_range_zero, h0, sub_self]
  | succ m ih =>
      have htop :
          (∑ j ∈ Finset.range (H + 1), ψ (m + j)) =
            (∑ j ∈ Finset.range H, ψ (m + j)) + ψ (m + H) :=
        Finset.sum_range_succ (fun j => ψ (m + j)) H
      have hbot :
          (∑ j ∈ Finset.range (H + 1), ψ (m + j)) =
            (∑ j ∈ Finset.range H, ψ (m + (j + 1))) + ψ (m + 0) :=
        Finset.sum_range_succ' (fun j => ψ (m + j)) H
      have hshift :
          (∑ j ∈ Finset.range H, ψ (m + (j + 1))) =
            ∑ j ∈ Finset.range H, ψ ((m + 1) + j) :=
        Finset.sum_congr rfl (fun j _ => congrArg ψ (by omega))
      rw [hshift, Nat.add_zero] at hbot
      have heq :
          (∑ j ∈ Finset.range H, ψ (m + j)) + ψ (m + H) =
            (∑ j ∈ Finset.range H, ψ ((m + 1) + j)) + ψ m :=
        htop.symm.trans hbot
      calc (∑ r ∈ Finset.range (m + 1), (ψ (r + H) - ψ r))
          = ((∑ j ∈ Finset.range H, ψ (m + j)) - (∑ j ∈ Finset.range H, ψ j)) +
              (ψ (m + H) - ψ m) := by rw [Finset.sum_range_succ, ih]
        _ = ((∑ j ∈ Finset.range H, ψ (m + j)) + ψ (m + H)) - ψ m -
              (∑ j ∈ Finset.range H, ψ j) := by ring
        _ = ((∑ j ∈ Finset.range H, ψ ((m + 1) + j)) + ψ m) - ψ m -
              (∑ j ∈ Finset.range H, ψ j) := by rw [heq]
        _ = (∑ j ∈ Finset.range H, ψ ((m + 1) + j)) - (∑ j ∈ Finset.range H, ψ j) := by ring

private lemma binomial_power_gap_m4 (r : ℕ) :
    ∀ d : ℕ, r ^ (d + 2) + (d + 2) * r ^ (d + 1) + 1 ≤ (r + 1) ^ (d + 2)
  | 0 => le_of_eq (by ring)
  | d + 1 => by
      have ih := binomial_power_gap_m4 r d
      have hmul :
          (r ^ (d + 2) + (d + 2) * r ^ (d + 1) + 1) * (r + 1) ≤
            (r + 1) ^ (d + 2) * (r + 1) :=
        Nat.mul_le_mul_right (r + 1) ih
      have hexp_lhs :
          (r ^ (d + 2) + (d + 2) * r ^ (d + 1) + 1) * (r + 1) =
            (r ^ (d + 1 + 2) + (d + 1 + 2) * r ^ (d + 1 + 1) + 1) +
              ((d + 2) * r ^ (d + 1) + r) := by
        simp only [pow_succ]
        ring
      have hexp_rhs : (r + 1) ^ (d + 2) * (r + 1) = (r + 1) ^ (d + 1 + 2) :=
        (pow_succ (r + 1) (d + 2)).symm
      rw [hexp_lhs, hexp_rhs] at hmul
      exact le_trans (Nat.le_add_right _ _) hmul

/-- Theorem 1.6(9): Shifted-prime reflection pigeonhole and universal binomial power-gap
short-interval exclusion. -/
theorem paper13_thm1_6_shifted_prime_reflection_pigeonhole_and_power_gap_exclusion
    (X : ℕ) (P E : Finset ℕ) (hP : ∀ p ∈ P, p ≤ X) :
    (((P.filter (fun p => X - p ∈ E)).card ≤ E.card) ∧
     (E.card < P.card → ∃ p ∈ P, X - p ∉ E)) ∧
    ((∀ r k : ℕ, 2 ≤ k → 1 ≤ r →
        r ^ k + k * r ^ (k - 1) + 1 ≤ (r + 1) ^ k ∧
        k * r ^ (k - 1) + 1 ≤ (r + 1) ^ k - r ^ k) ∧
     (∀ r H : ℕ, 2 * H ≤ 2 * r → r ^ 2 + 2 * H < (r + 1) ^ 2)) := by
  have hcard_le : (P.filter (fun p => X - p ∈ E)).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun p => X - p) ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      have h1 : p1 ≤ X := hP p1 (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).1
      have h2 : p2 ≤ X := hP p2 (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).1
      omega
  have hexists : E.card < P.card → ∃ p ∈ P, X - p ∉ E := by
    intro hlt
    by_contra hno
    have hall : ∀ p ∈ P, X - p ∈ E := by
      intro p hp
      by_contra hnot
      exact hno ⟨p, hp, hnot⟩
    have hfeq : P.filter (fun p => X - p ∈ E) = P := Finset.filter_eq_self.mpr hall
    rw [hfeq] at hcard_le
    omega
  have hpow_gap :
      ∀ r k : ℕ, 2 ≤ k → 1 ≤ r →
        r ^ k + k * r ^ (k - 1) + 1 ≤ (r + 1) ^ k ∧
        k * r ^ (k - 1) + 1 ≤ (r + 1) ^ k - r ^ k := by
    intro r k hk _hr
    have hkd : (k - 2) + 2 = k := by omega
    have hk1 : (k - 2) + 1 = k - 1 := by omega
    have hfull : r ^ k + k * r ^ (k - 1) + 1 ≤ (r + 1) ^ k := by
      have haux := binomial_power_gap_m4 r (k - 2)
      rwa [hkd, hk1] at haux
    have hassoc : r ^ k + (k * r ^ (k - 1) + 1) ≤ (r + 1) ^ k := by rwa [← Nat.add_assoc]
    exact ⟨hfull, Nat.le_sub_of_add_le' hassoc⟩
  have hsq_short : ∀ r H : ℕ, 2 * H ≤ 2 * r → r ^ 2 + 2 * H < (r + 1) ^ 2 := by
    intro r H _
    have hsq : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    rw [hsq]
    omega
  exact ⟨⟨hcard_le, hexists⟩, ⟨hpow_gap, hsq_short⟩⟩

/-- Theorem 1.6(10): Paley-Zygmund second-moment short-interval positive Goldbach density bridge. -/
theorem paper13_thm1_6_paley_zygmund_second_moment_positive_goldbach_density_bridge
    {ι : Type*} [DecidableEq ι] (H G : Finset ι) (R : ι → ℝ)
    (hG_sub : G ⊆ H)
    (hR_nn : ∀ h ∈ H, 0 ≤ R h)
    (hR_supp : ∀ h ∈ H, h ∉ G → R h = 0) :
    ((∑ h ∈ H, R h) ^ 2 ≤ (G.card : ℝ) * (∑ h ∈ H, (R h) ^ 2)) ∧
    (∀ c0 C2 M : ℝ,
      0 < c0 → 0 < C2 → 0 < M →
      c0 * M ≤ (∑ h ∈ H, R h) →
      (∑ h ∈ H, (R h) ^ 2) ≤ C2 * M ^ 2 →
      c0 ^ 2 / C2 ≤ (G.card : ℝ)) := by
  have hsum_eq : (∑ h ∈ G, R h) = ∑ h ∈ H, R h :=
    Finset.sum_subset hG_sub (fun h hH hnotG => hR_supp h hH hnotG)
  have hquad_nn : 0 ≤ ∑ x ∈ G, ∑ y ∈ G, (R x - R y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hconst_sum : ∀ c : ℝ, (∑ _x ∈ G, c) = (G.card : ℝ) * c := by
    intro c; rw [Finset.sum_const, nsmul_eq_mul]
  have hquad_exp :
      (∑ x ∈ G, ∑ y ∈ G, (R x - R y) ^ 2) =
        2 * ((G.card : ℝ) * (∑ x ∈ G, (R x) ^ 2) - (∑ x ∈ G, R x) ^ 2) := by
    have h1 :
        (∑ x ∈ G, ∑ _y ∈ G, (R x) ^ 2) = (G.card : ℝ) * (∑ x ∈ G, (R x) ^ 2) := by
      calc (∑ x ∈ G, ∑ _y ∈ G, (R x) ^ 2)
          = ∑ x ∈ G, (G.card : ℝ) * (R x) ^ 2 :=
              Finset.sum_congr rfl (fun x _ => hconst_sum ((R x) ^ 2))
        _ = (G.card : ℝ) * (∑ x ∈ G, (R x) ^ 2) := by rw [← Finset.mul_sum]
    have h2 :
        (∑ _x ∈ G, ∑ y ∈ G, (R y) ^ 2) = (G.card : ℝ) * (∑ y ∈ G, (R y) ^ 2) :=
      hconst_sum (∑ y ∈ G, (R y) ^ 2)
    have h3 :
        (∑ x ∈ G, ∑ y ∈ G, (2 * R x * R y)) = 2 * (∑ x ∈ G, R x) ^ 2 := by
      calc (∑ x ∈ G, ∑ y ∈ G, (2 * R x * R y))
          = ∑ x ∈ G, (2 * R x) * (∑ y ∈ G, R y) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              calc (∑ y ∈ G, (2 * R x * R y))
                  = ∑ y ∈ G, (2 * R x) * R y := Finset.sum_congr rfl (fun _ _ => by ring)
                _ = (2 * R x) * (∑ y ∈ G, R y) := by rw [← Finset.mul_sum]
        _ = ∑ x ∈ G, (2 * (∑ y ∈ G, R y)) * R x := Finset.sum_congr rfl (fun _ _ => by ring)
        _ = (2 * (∑ y ∈ G, R y)) * (∑ x ∈ G, R x) := by rw [← Finset.mul_sum]
        _ = 2 * (∑ x ∈ G, R x) ^ 2 := by ring
    calc (∑ x ∈ G, ∑ y ∈ G, (R x - R y) ^ 2)
        = ∑ x ∈ G, ∑ y ∈ G, (((R x) ^ 2 + (R y) ^ 2) - (2 * R x * R y)) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      _ = (∑ x ∈ G, ∑ y ∈ G, (R x) ^ 2) + (∑ x ∈ G, ∑ y ∈ G, (R y) ^ 2) -
            (∑ x ∈ G, ∑ y ∈ G, (2 * R x * R y)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * ((G.card : ℝ) * (∑ x ∈ G, (R x) ^ 2) - (∑ x ∈ G, R x) ^ 2) := by
            rw [h1, h2, h3]; ring
  have hcs_G : (∑ h ∈ G, R h) ^ 2 ≤ (G.card : ℝ) * (∑ h ∈ G, (R h) ^ 2) := by linarith
  have hsq_sub : (∑ h ∈ G, (R h) ^ 2) ≤ ∑ h ∈ H, (R h) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hG_sub (fun h _ _ => sq_nonneg (R h))
  have hcs_H : (∑ h ∈ H, R h) ^ 2 ≤ (G.card : ℝ) * (∑ h ∈ H, (R h) ^ 2) := by
    rw [← hsum_eq]
    exact le_trans hcs_G (mul_le_mul_of_nonneg_left hsq_sub (Nat.cast_nonneg G.card))
  refine ⟨hcs_H, ?_⟩
  intro c0 C2 M hc0 hC2 hM h1st h2nd
  have hc0M_nn : 0 ≤ c0 * M := le_of_lt (mul_pos hc0 hM)
  have hsum_nn : 0 ≤ ∑ h ∈ H, R h := Finset.sum_nonneg hR_nn
  have hsq_lb : (c0 * M) ^ 2 ≤ (∑ h ∈ H, R h) ^ 2 := by
    have hmul := mul_le_mul h1st h1st hc0M_nn hsum_nn
    simpa only [sq] using hmul
  have hsq_ub : (G.card : ℝ) * (∑ h ∈ H, (R h) ^ 2) ≤ (G.card : ℝ) * (C2 * M ^ 2) :=
    mul_le_mul_of_nonneg_left h2nd (Nat.cast_nonneg G.card)
  have hcomb : c0 ^ 2 * M ^ 2 ≤ ((G.card : ℝ) * C2) * M ^ 2 := by
    have hchain := le_trans hsq_lb (le_trans hcs_H hsq_ub)
    linarith [show (c0 * M) ^ 2 = c0 ^ 2 * M ^ 2 by ring,
              show (G.card : ℝ) * (C2 * M ^ 2) = ((G.card : ℝ) * C2) * M ^ 2 by ring]
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
  exact (div_le_iff₀ hC2).mpr (le_of_mul_le_mul_right hcomb hM2_pos)

/-- Huxley (`12/5`) two-face large-values log-exponent bound. -/
noncomputable def rHuxLVTP13 (lam v tau : ℝ) : ℝ :=
  max (lam - 2 * v) (tau + lam - 6 * v)

/-- Guth-Maynard (`30/13`) large-values log-exponent bound. -/
noncomputable def rGMLVTP13 (lam v tau : ℝ) : ℝ :=
  min (rHuxLVTP13 lam v tau)
    (max (lam - 2 * v) (max ((8 / 5 : ℝ) * lam - 4 * v) (tau + (2 / 5 : ℝ) * lam - 4 * v)))

/-- Theorem 1.6(11): Guth-Maynard vs Huxley LVT sixth-moment wedge collapse and adversarial
Ingham `L^4` slice obstruction (`1 + (k2 - 1) * θ ≥ 1` for `k2 ≥ 1`). -/
theorem paper13_thm1_6_guth_maynard_vs_huxley_lvt_wedge_collapse_and_ingham_barrier
    (lam v tau a θ k1 k2 : ℝ) :
    (rGMLVTP13 lam v tau ≤ rHuxLVTP13 lam v tau) ∧
    ((tau ≤ (3 / 5 : ℝ) * lam + 2 * v ∨ tau ≤ 4 * v) →
      rGMLVTP13 lam v tau = rHuxLVTP13 lam v tau) ∧
    ((((k1 * a + k2 * (1 - a)) - 2 * (k1 * (a / 2) + k2 * ((1 - a - θ) / 2))) +
        2 * (a / 2 + (1 - a - θ) / 2) = 1 + (k2 - 1) * θ) ∧
     (1 ≤ k2 ∧ 0 ≤ θ →
      1 ≤ ((k1 * a + k2 * (1 - a)) - 2 * (k1 * (a / 2) + k2 * ((1 - a - θ) / 2))) +
            2 * (a / 2 + (1 - a - θ) / 2))) := by
  have hle : rGMLVTP13 lam v tau ≤ rHuxLVTP13 lam v tau := min_le_left _ _
  have hcollapse :
      (tau ≤ (3 / 5 : ℝ) * lam + 2 * v ∨ tau ≤ 4 * v) →
        rGMLVTP13 lam v tau = rHuxLVTP13 lam v tau := by
    intro hcond
    unfold rGMLVTP13
    refine min_eq_left ?_
    unfold rHuxLVTP13
    refine max_le (le_max_left _ _) ?_
    rcases le_or_lt tau (4 * v) with h4v | hlt4v
    · exact le_trans (by linarith : tau + lam - 6 * v ≤ lam - 2 * v) (le_max_left _ _)
    · rcases hcond with h35 | h4v'
      · exact le_trans (by linarith : tau + lam - 6 * v ≤ (8 / 5 : ℝ) * lam - 4 * v)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · linarith
  have hingham_id :
      ((k1 * a + k2 * (1 - a)) - 2 * (k1 * (a / 2) + k2 * ((1 - a - θ) / 2))) +
        2 * (a / 2 + (1 - a - θ) / 2) = 1 + (k2 - 1) * θ := by ring
  have hingham_ge1 :
      1 ≤ k2 ∧ 0 ≤ θ →
        1 ≤ ((k1 * a + k2 * (1 - a)) - 2 * (k1 * (a / 2) + k2 * ((1 - a - θ) / 2))) +
              2 * (a / 2 + (1 - a - θ) / 2) := by
    rintro ⟨hk2, hθ⟩
    rw [hingham_id]
    have hprod_nn : 0 ≤ (k2 - 1) * θ := mul_nonneg (by linarith) hθ
    linarith
  exact ⟨hle, hcollapse, ⟨hingham_id, hingham_ge1⟩⟩

/-- Theorem 1.6(12): Linnik-Romanov lacunary minor-arc contraction sufficiency and coherent-phase
short-interval constructive lower bound. -/
theorem paper13_thm1_6_linnik_romanov_lacunary_contraction_and_coherent_phase_lower_bound
    (K : ℕ) (c0 CRom ρ X L minor : ℝ)
    (hK : 2 ≤ K) (hX : 0 < X) (hL : 0 < L)
    (hcontract : ρ ^ (K - 2) * CRom < c0)
    (hminor : minor ≤ (ρ * L) ^ (K - 2) * (CRom * X * L ^ 2))
    {α : Type*} (S : Finset α) (phaseCos : α → ℝ) (cMin : ℝ)
    (hcoh : ∀ x ∈ S, cMin ≤ phaseCos x) :
    (minor < c0 * (X * L ^ K) ∧ 0 < c0 * (X * L ^ K) - minor) ∧
    ((S.card : ℝ) * cMin ≤ ∑ x ∈ S, phaseCos x) := by
  have hk_eq : (K - 2) + 2 = K := by omega
  have hpow_L : L ^ (K - 2) * L ^ 2 = L ^ K := by rw [← pow_add, hk_eq]
  have halg :
      (ρ * L) ^ (K - 2) * (CRom * X * L ^ 2) = (ρ ^ (K - 2) * CRom) * (X * L ^ K) := by
    calc (ρ * L) ^ (K - 2) * (CRom * X * L ^ 2)
        = (ρ ^ (K - 2) * CRom) * (X * (L ^ (K - 2) * L ^ 2)) := by rw [mul_pow]; ring
      _ = (ρ ^ (K - 2) * CRom) * (X * L ^ K) := by rw [hpow_L]
  have hXLK_pos : 0 < X * L ^ K := mul_pos hX (pow_pos hL K)
  have hmin_lt : minor < c0 * (X * L ^ K) := by
    rw [halg] at hminor
    exact lt_of_le_of_lt hminor (mul_lt_mul_of_pos_right hcontract hXLK_pos)
  have hcoh_sum : (S.card : ℝ) * cMin ≤ ∑ x ∈ S, phaseCos x := by
    calc (S.card : ℝ) * cMin
        = ∑ _x ∈ S, cMin := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, phaseCos x := Finset.sum_le_sum hcoh
  exact ⟨⟨hmin_lt, by linarith⟩, hcoh_sum⟩

/-- Theorem 1.6(13): Axis-4 second/fourth-moment Chebyshev bounds and deterministic zero-exception
collapse `(∑_{x ∈ T} (E x)^4 < Mmin^4) → Exc = ∅`. -/
theorem paper13_thm1_6_axis4_fourth_moment_zero_exception_threshold
    {α : Type*} [DecidableEq α] (T Exc : Finset α) (E : α → ℝ) (Mmin : ℝ)
    (hsub : Exc ⊆ T) (hMpos : 0 < Mmin)
    (hexc : ∀ x ∈ Exc, Mmin ^ 2 ≤ (E x) ^ 2) :
    ((Exc.card : ℝ) * Mmin ^ 2 ≤ ∑ x ∈ T, (E x) ^ 2) ∧
    ((Exc.card : ℝ) * Mmin ^ 4 ≤ ∑ x ∈ T, (E x) ^ 4) ∧
    ((∑ x ∈ T, (E x) ^ 4 < Mmin ^ 4) → Exc = ∅) := by
  have h2 : (Exc.card : ℝ) * Mmin ^ 2 ≤ ∑ x ∈ T, (E x) ^ 2 := by
    calc (Exc.card : ℝ) * Mmin ^ 2
        = ∑ _x ∈ Exc, Mmin ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Exc, (E x) ^ 2 := Finset.sum_le_sum hexc
      _ ≤ ∑ x ∈ T, (E x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => sq_nonneg (E x))
  have hexc4 : ∀ x ∈ Exc, Mmin ^ 4 ≤ (E x) ^ 4 := by
    intro x hx
    have hx2 : Mmin ^ 2 ≤ (E x) ^ 2 := hexc x hx
    have hM2_nn : 0 ≤ Mmin ^ 2 := sq_nonneg Mmin
    have hEx2_nn : 0 ≤ (E x) ^ 2 := sq_nonneg (E x)
    have hprod_nn : 0 ≤ ((E x) ^ 2 - Mmin ^ 2) * ((E x) ^ 2 + Mmin ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (E x) ^ 4 - Mmin ^ 4 = ((E x) ^ 2 - Mmin ^ 2) * ((E x) ^ 2 + Mmin ^ 2) by ring]
  have hE4_nn : ∀ x : α, 0 ≤ (E x) ^ 4 := by
    intro x
    calc (0 : ℝ) ≤ (E x) ^ 2 * (E x) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = (E x) ^ 4 := by ring
  have h4 : (Exc.card : ℝ) * Mmin ^ 4 ≤ ∑ x ∈ T, (E x) ^ 4 := by
    calc (Exc.card : ℝ) * Mmin ^ 4
        = ∑ _x ∈ Exc, Mmin ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Exc, (E x) ^ 4 := Finset.sum_le_sum hexc4
      _ ≤ ∑ x ∈ T, (E x) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hE4_nn x)
  have hzero : (∑ x ∈ T, (E x) ^ 4 < Mmin ^ 4) → Exc = ∅ := by
    intro hlt
    rcases Exc.eq_empty_or_nonempty with hempty | hne
    · exact hempty
    · have hcard_ge1 : (1 : ℕ) ≤ Exc.card := by
        have hp := hne.card_pos
        omega
      have hcard_cast : (1 : ℝ) ≤ (Exc.card : ℝ) := by exact_mod_cast hcard_ge1
      have hM4_pos : 0 < Mmin ^ 4 := pow_pos hMpos 4
      have hM4_le : Mmin ^ 4 ≤ (Exc.card : ℝ) * Mmin ^ 4 := by
        calc Mmin ^ 4 = (1 : ℝ) * Mmin ^ 4 := by ring
          _ ≤ (Exc.card : ℝ) * Mmin ^ 4 :=
                mul_le_mul_of_nonneg_right hcard_cast (le_of_lt hM4_pos)
      exact False.elim (lt_irrefl (Mmin ^ 4) (lt_of_le_of_lt (le_trans hM4_le h4) hlt))
  exact ⟨h2, h4, hzero⟩

/-- Theorem 1.6(14): Asymmetric Bourgain-Green restriction and Maynard Cantor-prime two-penalty
additive exponent law. -/
theorem paper13_thm1_6_asymmetric_cantor_prime_two_penalty_exponent_law
    (γ p2 : ℝ) :
    (1 - γ / 2 - 1 / p2 = (1 - γ) / 2 + (1 / 2 - 1 / p2)) ∧
    (γ ≤ 1 → 2 ≤ p2 →
      0 ≤ (1 - γ) / 2 ∧ 0 ≤ 1 / 2 - 1 / p2 ∧ 0 ≤ 1 - γ / 2 - 1 / p2) ∧
    ((γ ≤ 1 ∧ 2 ≤ p2 ∧ (γ < 1 ∨ 2 < p2)) →
      0 < 1 - γ / 2 - 1 / p2) := by
  refine ⟨by ring, ?_, ?_⟩
  · intro hγ hp2
    have hrec_le : 1 / p2 ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hγ, hp2, hstrict⟩
    have hrec_le : 1 / p2 ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
    rcases hstrict with hγ_lt | hp2_gt
    · linarith
    · have hrec_lt : 1 / p2 < (1 : ℝ) / 2 :=
        one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hp2_gt
      linarith

/-- Theorem 1.6(15): Split-invariant Szemerédi-Trotter `4/3` incidence exponent law and universal
Alon-Boppana `4 * L^2 - 2 < d` expander degree barrier. -/
theorem paper13_thm1_6_szemeredi_trotter_split_invariance_and_alon_boppana_expander_barrier
    (α V L d lam2 : ℝ) :
    (((2 : ℝ) / 3 * ((1 + α) + (1 - α)) = 4 / 3) ∧
     ((1 : ℝ) < 4 / 3) ∧
     ((1 : ℝ) ≤ max (1 + α) (1 - α)) ∧
     (α ≠ 0 → (1 : ℝ) < max (1 + α) (1 - α))) ∧
    ((0 < V ∧ 1 < L ∧ 2 ≤ d ∧ 0 ≤ lam2 ∧ 4 * (d - 1) ≤ lam2 ^ 2 ∧
      lam2 * (V / L) < (d / V) * (V / L) ^ 2) →
      (4 * L ^ 2 * (d - 1) < d ^ 2 ∧ 4 * L ^ 2 - 2 < d)) := by
  refine ⟨⟨by ring, by norm_num, ?_, ?_⟩, ?_⟩
  · by_cases hα : 0 ≤ α
    · exact le_trans (by linarith : (1 : ℝ) ≤ 1 + α) (le_max_left _ _)
    · exact le_trans (by linarith : (1 : ℝ) ≤ 1 - α) (le_max_right _ _)
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_of_lt_of_le (by linarith : (1 : ℝ) < 1 - α) (le_max_right _ _)
    · exact lt_of_lt_of_le (by linarith : (1 : ℝ) < 1 + α) (le_max_left _ _)
  · rintro ⟨hV, hL, hd, hlam2_nn, hab, heml⟩
    have hL_pos : 0 < L := by linarith
    have hV_ne : V ≠ 0 := ne_of_gt hV
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hVL_pos : 0 < V / L := div_pos hV hL_pos
    have hrhs_eq : (d / V) * (V / L) ^ 2 = (d / L) * (V / L) := by
      field_simp [hV_ne, hL_ne]
      ring
    rw [hrhs_eq] at heml
    have hlam_lt : lam2 < d / L := lt_of_mul_lt_mul_right heml (le_of_lt hVL_pos)
    have hLlam_lt : L * lam2 < d := by
      have hmul := mul_lt_mul_of_pos_left hlam_lt hL_pos
      have hcancel : L * (d / L) = d := mul_div_cancel₀ d hL_ne
      linarith
    have hLlam_nn : 0 ≤ L * lam2 := mul_nonneg (le_of_lt hL_pos) hlam2_nn
    have hsq_lt : (L * lam2) ^ 2 < d ^ 2 := by nlinarith
    have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
    have hab_mul : 4 * L ^ 2 * (d - 1) ≤ (L * lam2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hab (le_of_lt hL2_pos)
      linarith [show (L * lam2) ^ 2 = L ^ 2 * lam2 ^ 2 by ring]
    have hquad_lt : 4 * L ^ 2 * (d - 1) < d ^ 2 := lt_of_le_of_lt hab_mul hsq_lt
    have hid : d ^ 2 - 4 * L ^ 2 * (d - 1) = (d - 2) * (d - (4 * L ^ 2 - 2)) - 4 * (L ^ 2 - 1) := by
      ring
    have hL2_gt1 : 1 < L ^ 2 := by nlinarith
    have hprod_pos : 0 < (d - 2) * (d - (4 * L ^ 2 - 2)) := by linarith
    have hd_gt : 4 * L ^ 2 - 2 < d := by
      by_contra hle
      have hprod_le : (d - 2) * (d - (4 * L ^ 2 - 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    exact ⟨hquad_lt, hd_gt⟩

/-- Shared-cofactor Schatten-infinity rank floor excess `(1 - 10*xr + xq)/4`. -/
noncomputable def rankFloorSharedExcessP13 (xr xq : ℝ) : ℝ :=
  (1 - 10 * xr + xq) / 4

/-- Cubic-moment (`m0 = 3`, Kim-Sarnak `7/64`) direct-window defect. -/
noncomputable def cubicHeckeWindowDefectP13 (xr xp xq h : ℝ) : ℝ :=
  (4 * (xr + xp + xq) + xp + h - 8 / 3 + 2 * (7 / 64) / 3) / 3

/-- Three-prime bilinear elimination excess `(3 - xq)/4 - 2*(xr + xq - Δ_w)`. -/
noncomputable def threePrimeEliminationExcessP13 (xr xp xq h : ℝ) : ℝ :=
  (3 - xq) / 4 - 2 * (xr + xq - cubicHeckeWindowDefectP13 xr xp xq h)

/-- Continuous zero-response parity-adversary excess `5701/10000 - (xr + xp + xq)`. -/
noncomputable def parityAdversaryExcessP13 (xr xp xq : ℝ) : ℝ :=
  5701 / 10000 - (xr + xp + xq)

/-- Exact closed-form three-tag minimax saddle residual `(191/96) * (23027/191000 - xr)`. -/
noncomputable def minimaxSaddleResidualP13 (xr : ℝ) : ℝ :=
  (191 : ℝ) / 96 * (23027 / 191000 - xr)

/-- Optimal `xq*(xr)` along the three-tag minimax ridge. -/
noncomputable def xqSaddleP13 (xr : ℝ) : ℝ :=
  10 * xr - 1 + 4 * minimaxSaddleResidualP13 xr

/-- Optimal `xp*(xr)` along the three-tag minimax ridge. -/
noncomputable def xpSaddleP13 (xr : ℝ) : ℝ :=
  5701 / 10000 - xr - xqSaddleP13 xr - minimaxSaddleResidualP13 xr

/-- Theorem 1.6(16): Global three-tag polytope minimax saddle (`23027 / 191000`), two-sided
Bettin-Chandee polygon (`14*s1 + 19*s2 < 17`), and progression-locked common-modulus
double-Kloosterman saving threshold (`20574 / 334314 < 1 / 16`). -/
theorem paper13_thm1_6_three_tag_minimax_saddle_and_progression_locked_double_kloosterman_threshold
    (xr s1 s2 η : ℝ) :
    ((∀ xp xq : ℝ,
        minimaxSaddleResidualP13 xr ≤
          max (parityAdversaryExcessP13 xr xp xq)
            (max (threePrimeEliminationExcessP13 xr xp xq 0) (rankFloorSharedExcessP13 xr xq))) ∧
     (max (parityAdversaryExcessP13 xr (xpSaddleP13 xr) (xqSaddleP13 xr))
        (max (threePrimeEliminationExcessP13 xr (xpSaddleP13 xr) (xqSaddleP13 xr) 0)
          (rankFloorSharedExcessP13 xr (xqSaddleP13 xr))) =
      minimaxSaddleResidualP13 xr) ∧
     (0 < xqSaddleP13 (23027 / 191000) ∧
      xqSaddleP13 (23027 / 191000) < xpSaddleP13 (23027 / 191000) ∧
      xpSaddleP13 (23027 / 191000) < (1 : ℝ) / 4)) ∧
    (((1 : ℝ) / 2 + (7 / 20) * (2 * s1 + 2 * s2 - 1) + (1 / 4) * s2 < 1 ↔
        14 * s1 + 19 * s2 < 17) ∧
     ((1 : ℝ) / 2 < 17 / 33 ∧ 17 / 33 < (570182 / 1000000 : ℝ))) ∧
    (((20574 / 334314 : ℝ) < (1 : ℝ) / 16) ∧
     ((1 : ℝ) / 16 ≤ η → (20574 / 1000000 : ℝ) < (334314 / 1000000 : ℝ) * η)) := by
  have hminimax_lb :
      ∀ xp xq : ℝ,
        minimaxSaddleResidualP13 xr ≤
          max (parityAdversaryExcessP13 xr xp xq)
            (max (threePrimeEliminationExcessP13 xr xp xq 0) (rankFloorSharedExcessP13 xr xq)) := by
    intro xp xq
    set M : ℝ :=
      max (parityAdversaryExcessP13 xr xp xq)
        (max (threePrimeEliminationExcessP13 xr xp xq 0) (rankFloorSharedExcessP13 xr xq))
    have h1 : parityAdversaryExcessP13 xr xp xq ≤ M := le_max_left _ _
    have h23 :
        max (threePrimeEliminationExcessP13 xr xp xq 0) (rankFloorSharedExcessP13 xr xq) ≤ M :=
      le_max_right _ _
    have h2 : threePrimeEliminationExcessP13 xr xp xq 0 ≤ M := le_trans (le_max_left _ _) h23
    have h3 : rankFloorSharedExcessP13 xr xq ≤ M := le_trans (le_max_right _ _) h23
    have hfarkas0 :
        (5 / 24 : ℝ) * parityAdversaryExcessP13 xr xp xq +
          (1 / 16 : ℝ) * threePrimeEliminationExcessP13 xr xp xq 0 +
          (35 / 48 : ℝ) * rankFloorSharedExcessP13 xr xq =
        minimaxSaddleResidualP13 xr := by
      unfold parityAdversaryExcessP13 threePrimeEliminationExcessP13 cubicHeckeWindowDefectP13
        rankFloorSharedExcessP13 minimaxSaddleResidualP13
      ring
    linarith
  have he1 :
      parityAdversaryExcessP13 xr (xpSaddleP13 xr) (xqSaddleP13 xr) =
        minimaxSaddleResidualP13 xr := by
    unfold parityAdversaryExcessP13 xpSaddleP13 xqSaddleP13 minimaxSaddleResidualP13
    ring
  have he2 :
      threePrimeEliminationExcessP13 xr (xpSaddleP13 xr) (xqSaddleP13 xr) 0 =
        minimaxSaddleResidualP13 xr := by
    unfold threePrimeEliminationExcessP13 cubicHeckeWindowDefectP13
      xpSaddleP13 xqSaddleP13 minimaxSaddleResidualP13
    ring
  have he3 :
      rankFloorSharedExcessP13 xr (xqSaddleP13 xr) = minimaxSaddleResidualP13 xr := by
    unfold rankFloorSharedExcessP13 xqSaddleP13 minimaxSaddleResidualP13
    ring
  have hminimax_attain :
      max (parityAdversaryExcessP13 xr (xpSaddleP13 xr) (xqSaddleP13 xr))
        (max (threePrimeEliminationExcessP13 xr (xpSaddleP13 xr) (xqSaddleP13 xr) 0)
          (rankFloorSharedExcessP13 xr (xqSaddleP13 xr))) =
      minimaxSaddleResidualP13 xr := by
    refine le_antisymm ?_ (hminimax_lb (xpSaddleP13 xr) (xqSaddleP13 xr))
    exact max_le (le_of_eq he1) (max_le (le_of_eq he2) (le_of_eq he3))
  have hridge_ord :
      0 < xqSaddleP13 (23027 / 191000) ∧
      xqSaddleP13 (23027 / 191000) < xpSaddleP13 (23027 / 191000) ∧
      xpSaddleP13 (23027 / 191000) < (1 : ℝ) / 4 := by
    unfold xpSaddleP13 xqSaddleP13 minimaxSaddleResidualP13
    norm_num
  refine ⟨⟨hminimax_lb, hminimax_attain, hridge_ord⟩,
    ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨by norm_num, by norm_num⟩⟩,
    ⟨by norm_num, fun hη => by linarith⟩⟩

end GoldbachZfcReduction
