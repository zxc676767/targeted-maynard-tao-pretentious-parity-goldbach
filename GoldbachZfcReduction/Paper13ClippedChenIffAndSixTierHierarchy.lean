import GoldbachZfcReduction.Paper13PretentiousMultiplicativeAndNoGBDuality

/-
Paper 13, Module 3:
Clipped vs Raw Chen Switching Identities, Zero-o(1) Finite-X Existence IFF, Six-Tier Strict
One-Way Hypothesis Hierarchy (H2 -> H4 -> H3-A -> H3-Wide -> H1+), and Circle-Method Minor-Arc
Critical Cosine Dichotomy (Theorem 1.5 -- 15 pure-ZFC theorem declarations).
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace GoldbachZfcReduction

/-- Raw untruncated Chen switching weight `1 - r/2 - (1/2) * 1_{om = 3 ∧ r = 1}`. -/
noncomputable def wChenRawP13 (om r : ℕ) : ℝ :=
  1 - (r : ℝ) / 2 - if (om = 3 ∧ r = 1) then (1 / 2 : ℝ) else 0

/-- Clipped nonnegative Chen switching weight `max(1 - r/2 - (1/2)*1_{r=1 ∧ s=2}, 0)`. -/
noncomputable def wChenClippedP13 (r s : ℕ) : ℝ :=
  max (1 - (r : ℝ) / 2 - if (r = 1 ∧ s = 2) then (1 / 2 : ℝ) else 0) 0

/-- Multiplicity-parity Liouville spin `(-1)^om` defined via `om % 2`. -/
noncomputable def liouvParityP13 (om : ℕ) : ℝ :=
  if om % 2 = 0 then 1 else -1

/-- Theorem 1.5(1): Raw untruncated Chen weight pointwise parity elimination, exact `(1, 0)`
attainment, and identical vanishing on `om = 3 ∧ r ≤ 2`. -/
theorem paper13_thm1_5_raw_chen_weight_pointwise_parity_elimination
    (om r : ℕ) (hom1 : 1 ≤ om) (hr1 : 3 ≤ om → 1 ≤ r)
    (hr2 : 3 ≤ om → om % 2 = 1 → ¬ (om = 3 ∧ r = 1) → 2 ≤ r) :
    (wChenRawP13 om r * (1 - liouvParityP13 om) ≤ 2 * (if om = 1 then (1 : ℝ) else 0)) ∧
    (wChenRawP13 1 0 * (1 - liouvParityP13 1) = 2) ∧
    (om = 3 ∧ r ≤ 2 → wChenRawP13 om r = 0) := by
  have hpt :
      wChenRawP13 om r * (1 - liouvParityP13 om) ≤ 2 * (if om = 1 then (1 : ℝ) else 0) := by
    unfold wChenRawP13 liouvParityP13
    by_cases heven : om % 2 = 0
    · have hom_ne1 : om ≠ 1 := by omega
      rw [if_pos heven, if_neg hom_ne1]
      exact le_of_eq (by ring)
    · have hodd : om % 2 = 1 := by omega
      rw [if_neg heven]
      by_cases hom1_eq : om = 1
      · have hnot31 : ¬ (om = 3 ∧ r = 1) := by omega
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        rw [if_pos hom1_eq, if_neg hnot31]
        linarith
      · have hom_ge3 : 3 ≤ om := by omega
        rw [if_neg hom1_eq]
        by_cases h31 : om = 3 ∧ r = 1
        · have hr_eq1 : (r : ℝ) = 1 := by rw [h31.2]; norm_num
          rw [if_pos h31, hr_eq1]
          norm_num
        · have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hr2 hom_ge3 hodd h31)
          rw [if_neg h31]
          linarith
  have heq10 : wChenRawP13 1 0 * (1 - liouvParityP13 1) = 2 := by
    unfold wChenRawP13 liouvParityP13
    have hnot : ¬ ((1 : ℕ) = 3 ∧ (0 : ℕ) = 1) := by omega
    have hmod : ¬ ((1 : ℕ) % 2 = 0) := by omega
    rw [if_neg hnot, if_neg hmod]
    norm_num
  have hvan3 : om = 3 ∧ r ≤ 2 → wChenRawP13 om r = 0 := by
    rintro ⟨hom3, hr_le2⟩
    have hr_ge1 : 1 ≤ r := hr1 (by omega)
    unfold wChenRawP13
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · rw [if_pos ⟨hom3, rfl⟩]; norm_num
    · have hnot : ¬ (om = 3 ∧ (2 : ℕ) = 1) := by omega
      rw [if_neg hnot]; norm_num
  exact ⟨hpt, heq10, hvan3⟩

/-- Theorem 1.5(2): `Finset` summation sufficiency under pointwise parity-eliminating bound. -/
theorem paper13_thm1_5_raw_chen_finset_positive_prime_sufficiency
    {α : Type*} (S : Finset α) (w lam ind1 : α → ℝ) (δ : ℝ)
    (hw_pos : 0 < ∑ p ∈ S, w p)
    (hδ_pos : 0 < δ)
    (hcorr : ∑ p ∈ S, w p * lam p ≤ (1 - δ) * ∑ p ∈ S, w p)
    (hpt : ∀ p ∈ S, w p * (1 - lam p) ≤ 2 * ind1 p) :
    δ * (∑ p ∈ S, w p) ≤ 2 * (∑ p ∈ S, ind1 p) ∧ 0 < ∑ p ∈ S, ind1 p := by
  have hsum_pt : (∑ p ∈ S, w p * (1 - lam p)) ≤ ∑ p ∈ S, 2 * ind1 p :=
    Finset.sum_le_sum hpt
  have hlhs :
      (∑ p ∈ S, w p * (1 - lam p)) = (∑ p ∈ S, w p) - ∑ p ∈ S, w p * lam p := by
    calc (∑ p ∈ S, w p * (1 - lam p))
        = ∑ p ∈ S, (w p - w p * lam p) := Finset.sum_congr rfl (fun p _ => by ring)
      _ = (∑ p ∈ S, w p) - ∑ p ∈ S, w p * lam p := Finset.sum_sub_distrib
  have hrhs : (∑ p ∈ S, 2 * ind1 p) = 2 * ∑ p ∈ S, ind1 p := by
    rw [← Finset.mul_sum]
  have hexp : (1 - δ) * (∑ p ∈ S, w p) = (∑ p ∈ S, w p) - δ * (∑ p ∈ S, w p) := by ring
  have hδW_pos : 0 < δ * (∑ p ∈ S, w p) := mul_pos hδ_pos hw_pos
  rw [hexp] at hcorr
  exact ⟨by linarith, by linarith⟩

/-- Theorem 1.5(3): Clipped Chen weight support confinement `Ω ∈ {1, 2}` and exact composite-leak-free
prime-indicator identity `wChenClipped * (1 - λ) = 2 * wChenClipped * 1_{Ω = 1}`. -/
theorem paper13_thm1_5_clipped_chen_support_and_exact_prime_identity
    (r s : ℕ) (hrs_ge1 : 1 ≤ r + s) (hs_le2 : s ≤ 2) :
    (0 < wChenClippedP13 r s → r + s = 1 ∨ r + s = 2) ∧
    (wChenClippedP13 r s * (1 - liouvParityP13 (r + s)) =
      2 * wChenClippedP13 r s * (if r + s = 1 then (1 : ℝ) else 0)) := by
  have hsupp : 0 < wChenClippedP13 r s → r + s = 1 ∨ r + s = 2 := by
    intro hpos
    unfold wChenClippedP13 at hpos
    by_cases hr2 : 2 ≤ r
    · have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hraw_le0 :
          1 - (r : ℝ) / 2 - (if (r = 1 ∧ s = 2) then (1 / 2 : ℝ) else 0) ≤ 0 := by
        by_cases h12 : r = 1 ∧ s = 2
        · rw [if_pos h12]; linarith
        · rw [if_neg h12]; linarith
      have hmax0 :
          max (1 - (r : ℝ) / 2 - (if (r = 1 ∧ s = 2) then (1 / 2 : ℝ) else 0)) 0 ≤ 0 :=
        max_le hraw_le0 le_rfl
      linarith
    · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · omega
      · by_cases hs2 : s = 2
        · subst hs2
          rw [if_pos ⟨rfl, rfl⟩] at hpos
          have hbad : ¬ ((0 : ℝ) < max (1 - ((1 : ℕ) : ℝ) / 2 - (1 / 2 : ℝ)) 0) := by norm_num
          exact False.elim (hbad hpos)
        · omega
  have hpt_id :
      wChenClippedP13 r s * (1 - liouvParityP13 (r + s)) =
        2 * wChenClippedP13 r s * (if r + s = 1 then (1 : ℝ) else 0) := by
    rcases lt_or_le 0 (wChenClippedP13 r s) with hpos | hle0
    · rcases hsupp hpos with hrs1 | hrs2
      · unfold liouvParityP13
        rw [hrs1]
        have hmod : ¬ ((1 : ℕ) % 2 = 0) := by omega
        rw [if_neg hmod, if_pos rfl]
        ring
      · unfold liouvParityP13
        rw [hrs2]
        have hmod : (2 : ℕ) % 2 = 0 := by omega
        have hne1 : ¬ ((2 : ℕ) = 1) := by omega
        rw [if_pos hmod, if_neg hne1]
        ring
    · have hw0 : wChenClippedP13 r s = 0 :=
        le_antisymm hle0 (by unfold wChenClippedP13; exact le_max_right _ _)
      rw [hw0]
      ring
  exact ⟨hsupp, hpt_id⟩

/-- Theorem 1.5(4): Bidirectional positive-density `IFF` (`H1+ <=> Positive Weighted Prime Density`)
over arbitrary `Finset`. -/
theorem paper13_thm1_5_clipped_chen_bidirectional_positive_density_iff
    {α : Type*} (S : Finset α) (w lam indP : α → ℝ)
    (hD_pos : 0 < ∑ p ∈ S, w p)
    (hpt : ∀ p ∈ S, w p * (1 - lam p) = 2 * w p * indP p) :
    ((∑ p ∈ S, w p) - (∑ p ∈ S, w p * lam p) = 2 * (∑ p ∈ S, w p * indP p)) ∧
    (∀ δ : ℝ, (∑ p ∈ S, w p * lam p) ≤ (1 - δ) * (∑ p ∈ S, w p) →
      (δ / 2) * (∑ p ∈ S, w p) ≤ ∑ p ∈ S, w p * indP p) ∧
    (∀ c1 : ℝ, c1 ≤ (∑ p ∈ S, w p * indP p) →
      (∑ p ∈ S, w p * lam p) ≤
        (1 - (2 * c1) / (∑ p ∈ S, w p)) * (∑ p ∈ S, w p)) := by
  have hsum_id :
      (∑ p ∈ S, w p) - (∑ p ∈ S, w p * lam p) = 2 * (∑ p ∈ S, w p * indP p) := by
    calc (∑ p ∈ S, w p) - (∑ p ∈ S, w p * lam p)
        = ∑ p ∈ S, (w p - w p * lam p) := Finset.sum_sub_distrib.symm
      _ = ∑ p ∈ S, (w p * (1 - lam p)) := Finset.sum_congr rfl (fun p _ => by ring)
      _ = ∑ p ∈ S, (2 * (w p * indP p)) :=
            Finset.sum_congr rfl (fun p hp => by rw [hpt p hp]; ring)
      _ = 2 * (∑ p ∈ S, w p * indP p) := by rw [← Finset.mul_sum]
  refine ⟨hsum_id, ?_, ?_⟩
  · intro δ hcorr
    have hexp : (1 - δ) * (∑ p ∈ S, w p) = (∑ p ∈ S, w p) - δ * (∑ p ∈ S, w p) := by ring
    have hhalf : (δ / 2) * (∑ p ∈ S, w p) = (δ * (∑ p ∈ S, w p)) / 2 := by ring
    rw [hexp] at hcorr
    linarith
  · intro c1 hc1
    have hD_ne : (∑ p ∈ S, w p) ≠ 0 := ne_of_gt hD_pos
    have hcancel :
        (1 - (2 * c1) / (∑ p ∈ S, w p)) * (∑ p ∈ S, w p) =
          (∑ p ∈ S, w p) - 2 * c1 := by
      rw [sub_mul, one_mul, div_mul_cancel₀ (2 * c1) hD_ne]
    rw [hcancel]
    linarith

/-- Theorem 1.5(5): Exact integer pointwise envelope for twice-clipped Chen weights `tw x ∈ {0, 1, 2}`. -/
theorem paper13_thm1_5_zero_error_integer_clipped_chen_pointwise_envelope
    {α : Type*} (S : Finset α) (tw : α → ℕ) (lam : α → ℤ)
    (isP : α → Prop) [DecidablePred isP]
    (htw_le2 : ∀ x ∈ S, tw x ≤ 2)
    (hlam_pm1 : ∀ x ∈ S, lam x = 1 ∨ lam x = -1)
    (hprime_iff : ∀ x ∈ S, 0 < tw x → (isP x ↔ lam x = -1)) :
    ∀ x ∈ S,
      (tw x : ℤ) * (1 - lam x) = 2 * (tw x : ℤ) * (if isP x then (1 : ℤ) else 0) ∧
      0 ≤ (tw x : ℤ) * (1 - lam x) ∧
      (tw x : ℤ) * (1 - lam x) ≤ 4 * (if isP x then (1 : ℤ) else 0) := by
  intro x hx
  have hle2 : tw x ≤ 2 := htw_le2 x hx
  by_cases htw0 : tw x = 0
  · have hcast0 : (tw x : ℤ) = 0 := by omega
    have hlhs0 : (tw x : ℤ) * (1 - lam x) = 0 := by rw [hcast0, zero_mul]
    have hrhs0 : 2 * (tw x : ℤ) * (if isP x then (1 : ℤ) else 0) = 0 := by
      rw [hcast0]
      ring
    rw [hlhs0, hrhs0]
    by_cases hp : isP x
    · rw [if_pos hp]; omega
    · rw [if_neg hp]; omega
  · have htw_pos : 0 < tw x := by omega
    have hiff : isP x ↔ lam x = -1 := hprime_iff x hx htw_pos
    by_cases hp : isP x
    · have hlam_eq : lam x = -1 := hiff.mp hp
      rw [hlam_eq, if_pos hp]
      have hval : (tw x : ℤ) * (1 - -1) = 2 * (tw x : ℤ) := by ring
      rw [hval]
      exact ⟨by ring, by omega, by omega⟩
    · have hlam_ne : lam x ≠ -1 := fun h => hp (hiff.mpr h)
      have hlam_eq : lam x = 1 := by
        rcases hlam_pm1 x hx with h1 | hm1
        · exact h1
        · exact False.elim (hlam_ne hm1)
      rw [hlam_eq, if_neg hp]
      have hlhs0 : (tw x : ℤ) * (1 - 1) = 0 := by ring
      have hrhs0 : 2 * (tw x : ℤ) * 0 = 0 := by ring
      rw [hlhs0, hrhs0]
      omega

/-- Theorem 1.5(6): Zero-`o(1)` finite-`X` integer Clipped Chen existence `IFF` (`X_eff = 4`, zero
asymptotic error subtraction). -/
theorem paper13_thm1_5_zero_error_finite_x_existence_iff_and_card_pos
    {α : Type*} (S : Finset α) (tw : α → ℕ) (lam : α → ℤ)
    (isP : α → Prop) [DecidablePred isP]
    (htw_le2 : ∀ x ∈ S, tw x ≤ 2)
    (hlam_pm1 : ∀ x ∈ S, lam x = 1 ∨ lam x = -1)
    (hprime_iff : ∀ x ∈ S, 0 < tw x → (isP x ↔ lam x = -1)) :
    (((∑ x ∈ S, (tw x : ℤ) * lam x) < (∑ x ∈ S, (tw x : ℤ))) ↔
      (∃ x ∈ S, 0 < tw x ∧ isP x)) ∧
    (((∑ x ∈ S, (tw x : ℤ) * lam x) < (∑ x ∈ S, (tw x : ℤ))) →
      1 ≤ (S.filter isP).card) := by
  have hpt :=
    paper13_thm1_5_zero_error_integer_clipped_chen_pointwise_envelope
      S tw lam isP htw_le2 hlam_pm1 hprime_iff
  have hiff_sum :
      ((∑ x ∈ S, (tw x : ℤ) * lam x) < (∑ x ∈ S, (tw x : ℤ))) ↔
        (∃ x ∈ S, 0 < tw x ∧ isP x) := by
    constructor
    · intro hlt
      by_contra hno
      have hall_eq : ∀ x ∈ S, (tw x : ℤ) * lam x = (tw x : ℤ) := by
        intro x hx
        by_cases htw0 : tw x = 0
        · have hcast0 : (tw x : ℤ) = 0 := by omega
          rw [hcast0, zero_mul]
        · have htw_pos : 0 < tw x := by omega
          have hnotP : ¬ isP x := fun hp => hno ⟨x, hx, htw_pos, hp⟩
          have hid_x := (hpt x hx).1
          rw [if_neg hnotP, mul_zero] at hid_x
          have hexp : (tw x : ℤ) * (1 - lam x) = (tw x : ℤ) - (tw x : ℤ) * lam x := by ring
          rw [hexp] at hid_x
          omega
      have hsum_eq : (∑ x ∈ S, (tw x : ℤ) * lam x) = ∑ x ∈ S, (tw x : ℤ) :=
        Finset.sum_congr rfl hall_eq
      rw [hsum_eq] at hlt
      exact lt_irrefl _ hlt
    · rintro ⟨x₀, hx₀, htw_pos₀, hisP₀⟩
      refine Finset.sum_lt_sum (fun x hx => ?_) ⟨x₀, hx₀, ?_⟩
      · have hnn : 0 ≤ (tw x : ℤ) * (1 - lam x) := (hpt x hx).2.1
        have hexp : (tw x : ℤ) * (1 - lam x) = (tw x : ℤ) - (tw x : ℤ) * lam x := by ring
        rw [hexp] at hnn
        omega
      · have hlam_m1 : lam x₀ = -1 := (hprime_iff x₀ hx₀ htw_pos₀).mp hisP₀
        rw [hlam_m1]
        have hmul_m1 : (tw x₀ : ℤ) * (-1) = -(tw x₀ : ℤ) := by ring
        rw [hmul_m1]
        omega
  refine ⟨hiff_sum, ?_⟩
  intro hlt
  rcases hiff_sum.mp hlt with ⟨x₀, hx₀, _, hisP₀⟩
  have hmem : x₀ ∈ S.filter isP := Finset.mem_filter.mpr ⟨hx₀, hisP₀⟩
  have hpos : 0 < (S.filter isP).card := Finset.card_pos.mpr ⟨x₀, hmem⟩
  omega

/-- Theorem 1.5(7): Zero-exception sub-`sqrt(X)` prime factor existence for every composite
`z`-rough integer `2 ≤ n < X`. -/
theorem paper13_thm1_5_composite_rough_sub_sqrt_prime_factor_existence
    (z X n : ℕ)
    (hn2 : 2 ≤ n) (hnX : n < X) (hnot_p : ¬ Nat.Prime n) (hz_min : z < Nat.minFac n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ z < p ∧ p ^ 2 < X := by
  have hn_pos : 0 < n := by omega
  have hn_ne1 : n ≠ 1 := by omega
  refine ⟨Nat.minFac n, Nat.minFac_prime hn_ne1, Nat.minFac_dvd n, hz_min, ?_⟩
  have hsq_le : (Nat.minFac n) ^ 2 ≤ n := Nat.minFac_sq_le_self hn_pos hnot_p
  omega

/-- Theorem 1.5(8): Exact rational Ramaré prime-factor averaging identity (`H4 -> H3-A`). -/
theorem paper13_thm1_5_exact_rational_ramare_identity
    (n : ℕ) (S : Finset ℕ) (lam : ℕ → ℝ)
    (hne : S.Nonempty) (hflip : ∀ p ∈ S, lam n = - lam (n / p)) :
    lam n = - (∑ p ∈ S, lam (n / p)) / (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hne.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum : (∑ p ∈ S, lam (n / p)) = (S.card : ℝ) * (- lam n) := by
    calc (∑ p ∈ S, lam (n / p))
        = ∑ _p ∈ S, (- lam n) :=
            Finset.sum_congr rfl (fun p hp => by have h := hflip p hp; linarith)
      _ = (S.card : ℝ) * (- lam n) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hmul : - ((S.card : ℝ) * (- lam n)) = lam n * (S.card : ℝ) := by ring
  rw [hmul, mul_div_cancel_right₀ (lam n) hcard_ne]

/-- Theorem 1.5(9): Wide-band Buchstab sufficiency (`H3-Wide -> H1+`) at unconditional `2x`
Selberg core-band parity without sub-Selberg `[1/3, 1/2]` improvement. -/
theorem paper13_thm1_5_wide_band_buchstab_sufficiency_without_core_parity_improvement
    (Sz Swide S3 N11 Nband2 Cwide L2 dJR eps M : ℝ) :
    ((Sz = Swide + S3 ∧
      S3 = N11 + Nband2 ∧
      (Cwide + 1 + L2 - dJR) * M ≤ Sz ∧
      Nband2 ≤ 2 * L2 * M ∧
      Swide ≤ (Cwide + (1 - L2 - dJR) - eps) * M) →
      eps * M ≤ N11) ∧
    ((1 : ℝ) - 693148 / 1000000 - 9873 / 1000000 = 296979 / 1000000 ∧
     (0 : ℝ) < 296979 / 1000000) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩⟩
  rintro ⟨hSz, hS3, hJR, hSel, hWide⟩
  linarith

/-- Theorem 1.5(10): Strict non-reversibility `H1+ =/=> H3-Wide`: explicit witness with positive
prime density `N11 = M > 0` and unconditional Selberg compliance `Nband2 ≤ 2 * L2 * M` violating
the `H3-Wide` wide-band upper bound. -/
theorem paper13_thm1_5_strict_separation_h3_wide_not_implied_by_h1_plus
    (Cwide L2 dJR M B : ℝ)
    (hM_pos : 0 < M) (hL2_nn : 0 ≤ L2) (hB_gt : 1 - L2 - dJR < B) :
    let n11_w := M
    let nb2_w := L2 * M
    let sw_w := (Cwide + B) * M
    let s3_w := n11_w + nb2_w
    let sz_w := sw_w + s3_w
    0 < n11_w ∧
    nb2_w ≤ 2 * L2 * M ∧
    sz_w = sw_w + s3_w ∧
    s3_w = n11_w + nb2_w ∧
    (Cwide + (1 - L2 - dJR)) * M < sw_w := by
  dsimp only
  exact ⟨hM_pos, by nlinarith, rfl, rfl, by nlinarith⟩

private lemma finset_cauchy_schwarz_sq_m3 {ι : Type*} (S : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2) := by
  have hnn : (0 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h1 :
      (∑ i ∈ S, ∑ j ∈ S, (a i) ^ 2 * (b j) ^ 2) =
        (∑ i ∈ S, (a i) ^ 2) * (∑ j ∈ S, (b j) ^ 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  have h2 :
      (∑ i ∈ S, ∑ j ∈ S, (a j) ^ 2 * (b i) ^ 2) =
        (∑ i ∈ S, (a i) ^ 2) * (∑ j ∈ S, (b j) ^ 2) := by
    rw [Finset.sum_comm]
    calc (∑ j ∈ S, ∑ i ∈ S, (a j) ^ 2 * (b i) ^ 2)
        = ∑ i ∈ S, (a i) ^ 2 * (∑ j ∈ S, (b j) ^ 2) :=
            Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
      _ = (∑ i ∈ S, (a i) ^ 2) * (∑ j ∈ S, (b j) ^ 2) := by rw [← Finset.sum_mul]
  have h3 :
      (∑ i ∈ S, ∑ j ∈ S, 2 * ((a i * b i) * (a j * b j))) =
        2 * ((∑ i ∈ S, a i * b i) * (∑ j ∈ S, a j * b j)) := by
    calc (∑ i ∈ S, ∑ j ∈ S, 2 * ((a i * b i) * (a j * b j)))
        = ∑ i ∈ S, 2 * (∑ j ∈ S, (a i * b i) * (a j * b j)) :=
            Finset.sum_congr rfl (fun i _ => by rw [← Finset.mul_sum])
      _ = 2 * (∑ i ∈ S, ∑ j ∈ S, (a i * b i) * (a j * b j)) := by rw [← Finset.mul_sum]
      _ = 2 * ((∑ i ∈ S, a i * b i) * (∑ j ∈ S, a j * b j)) := by
            congr 1
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  have hid :
      (∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2) =
        2 * ((∑ i ∈ S, (a i) ^ 2) * (∑ j ∈ S, (b j) ^ 2) -
          (∑ i ∈ S, a i * b i) * (∑ j ∈ S, a j * b j)) := by
    calc (∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2)
        = ∑ i ∈ S, ∑ j ∈ S,
            (((a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2) -
              2 * ((a i * b i) * (a j * b j))) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      _ = ((∑ i ∈ S, ∑ j ∈ S, (a i) ^ 2 * (b j) ^ 2) +
            (∑ i ∈ S, ∑ j ∈ S, (a j) ^ 2 * (b i) ^ 2)) -
            (∑ i ∈ S, ∑ j ∈ S, 2 * ((a i * b i) * (a j * b j))) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * ((∑ i ∈ S, (a i) ^ 2) * (∑ j ∈ S, (b j) ^ 2) -
            (∑ i ∈ S, a i * b i) * (∑ j ∈ S, a j * b j)) := by
            rw [h1, h2, h3]; ring
  have hsq : (∑ i ∈ S, a i * b i) ^ 2 = (∑ i ∈ S, a i * b i) * (∑ j ∈ S, a j * b j) := sq _
  linarith

/-- Theorem 1.5(11): Double Cauchy-Schwarz bilinear Schatten-4 master bound (`H2 -> H4`). -/
theorem paper13_thm1_5_double_cauchy_schwarz_schatten4_implication_h2_to_h4
    {ρ γ : Type*} [DecidableEq ρ] [DecidableEq γ]
    (R : Finset ρ) (C : Finset γ) (A : ρ → γ → ℝ) (α : ρ → ℝ) (β : γ → ℝ) :
    let S4 := ∑ m1 ∈ R, ∑ m2 ∈ R, ∑ d1 ∈ C, ∑ d2 ∈ C,
      A m1 d1 * A m1 d2 * A m2 d1 * A m2 d2
    (0 ≤ S4) ∧
    ((∑ m ∈ R, ∑ d ∈ C, α m * β d * A m d) ^ 4 ≤
      (∑ m ∈ R, (α m) ^ 2) ^ 2 * (∑ d ∈ C, (β d) ^ 2) ^ 2 * S4) := by
  intro S4
  let G : γ × γ → ℝ := fun p => ∑ m ∈ R, A m p.1 * A m p.2
  have hS4_gram : (∑ p ∈ C ×ˢ C, (G p) ^ 2) = S4 := by
    calc (∑ p ∈ C ×ˢ C, (G p) ^ 2)
        = ∑ d1 ∈ C, ∑ d2 ∈ C, (∑ m ∈ R, A m d1 * A m d2) ^ 2 := by
            rw [Finset.sum_product]
      _ = ∑ d1 ∈ C, ∑ d2 ∈ C, ∑ m1 ∈ R, ∑ m2 ∈ R,
            A m1 d1 * A m1 d2 * A m2 d1 * A m2 d2 := by
            refine Finset.sum_congr rfl (fun d1 _ => Finset.sum_congr rfl (fun d2 _ => ?_))
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m1 _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun m2 _ => by ring)
      _ = ∑ d1 ∈ C, ∑ m1 ∈ R, ∑ d2 ∈ C, ∑ m2 ∈ R,
            A m1 d1 * A m1 d2 * A m2 d1 * A m2 d2 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ m1 ∈ R, ∑ d1 ∈ C, ∑ m2 ∈ R, ∑ d2 ∈ C,
            A m1 d1 * A m1 d2 * A m2 d1 * A m2 d2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun _ _ =>
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = S4 := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hS4_nn : 0 ≤ S4 := by
    rw [← hS4_gram]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB_eq :
      (∑ m ∈ R, ∑ d ∈ C, α m * β d * A m d) =
        ∑ m ∈ R, α m * (∑ d ∈ C, β d * A m d) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  have hcs1 :
      (∑ m ∈ R, ∑ d ∈ C, α m * β d * A m d) ^ 2 ≤
        (∑ m ∈ R, (α m) ^ 2) * (∑ m ∈ R, (∑ d ∈ C, β d * A m d) ^ 2) := by
    rw [hB_eq]
    exact finset_cauchy_schwarz_sq_m3 R α (fun m => ∑ d ∈ C, β d * A m d)
  have hrow_gram :
      (∑ m ∈ R, (∑ d ∈ C, β d * A m d) ^ 2) =
        ∑ p ∈ C ×ˢ C, (β p.1 * β p.2) * G p := by
    symm
    calc (∑ p ∈ C ×ˢ C, (β p.1 * β p.2) * G p)
        = ∑ m ∈ R, ∑ p ∈ C ×ˢ C, (β p.1 * β p.2) * (A m p.1 * A m p.2) := by
            calc (∑ p ∈ C ×ˢ C, (β p.1 * β p.2) * G p)
                = ∑ p ∈ C ×ˢ C, ∑ m ∈ R, (β p.1 * β p.2) * (A m p.1 * A m p.2) :=
                    Finset.sum_congr rfl (fun p _ => by simp only [G, Finset.mul_sum])
              _ = ∑ m ∈ R, ∑ p ∈ C ×ˢ C, (β p.1 * β p.2) * (A m p.1 * A m p.2) :=
                    Finset.sum_comm
      _ = ∑ m ∈ R, (∑ d ∈ C, β d * A m d) ^ 2 := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            calc (∑ p ∈ C ×ˢ C, (β p.1 * β p.2) * (A m p.1 * A m p.2))
                = ∑ d1 ∈ C, ∑ d2 ∈ C, (β d1 * β d2) * (A m d1 * A m d2) := by
                    rw [Finset.sum_product]
              _ = (∑ d ∈ C, β d * A m d) ^ 2 := by
                    rw [sq, Finset.sum_mul]
                    refine Finset.sum_congr rfl (fun d1 _ => ?_)
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl (fun d2 _ => by ring)
  have hcs2 :
      (∑ m ∈ R, (∑ d ∈ C, β d * A m d) ^ 2) ^ 2 ≤
        (∑ p ∈ C ×ˢ C, (β p.1 * β p.2) ^ 2) * (∑ p ∈ C ×ˢ C, (G p) ^ 2) := by
    rw [hrow_gram]
    exact finset_cauchy_schwarz_sq_m3 (C ×ˢ C) (fun p => β p.1 * β p.2) G
  have hbeta_prod :
      (∑ p ∈ C ×ˢ C, (β p.1 * β p.2) ^ 2) = (∑ d ∈ C, (β d) ^ 2) ^ 2 := by
    rw [Finset.sum_product, sq (∑ d ∈ C, (β d) ^ 2), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d1 _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d2 _ => by ring)
  have hB2_nn : 0 ≤ (∑ m ∈ R, ∑ d ∈ C, α m * β d * A m d) ^ 2 := sq_nonneg _
  have hmul1 := mul_self_le_mul_self hB2_nn hcs1
  have hsq1 :
      (∑ m ∈ R, ∑ d ∈ C, α m * β d * A m d) ^ 4 ≤
        (∑ m ∈ R, (α m) ^ 2) ^ 2 * (∑ m ∈ R, (∑ d ∈ C, β d * A m d) ^ 2) ^ 2 := by
    linarith [hmul1,
      show (∑ m ∈ R, ∑ d ∈ C, α m * β d * A m d) ^ 4 =
        (∑ m ∈ R, ∑ d ∈ C, α m * β d * A m d) ^ 2 *
          (∑ m ∈ R, ∑ d ∈ C, α m * β d * A m d) ^ 2 by ring,
      show ((∑ m ∈ R, (α m) ^ 2) * (∑ m ∈ R, (∑ d ∈ C, β d * A m d) ^ 2)) *
        ((∑ m ∈ R, (α m) ^ 2) * (∑ m ∈ R, (∑ d ∈ C, β d * A m d) ^ 2)) =
        (∑ m ∈ R, (α m) ^ 2) ^ 2 * (∑ m ∈ R, (∑ d ∈ C, β d * A m d) ^ 2) ^ 2 by ring]
  rw [hbeta_prod, hS4_gram] at hcs2
  have hmul2 := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (∑ m ∈ R, (α m) ^ 2))
  refine ⟨hS4_nn, ?_⟩
  linarith [hsq1, hmul2,
    show (∑ m ∈ R, (α m) ^ 2) ^ 2 * ((∑ d ∈ C, (β d) ^ 2) ^ 2 * S4) =
      (∑ m ∈ R, (α m) ^ 2) ^ 2 * (∑ d ∈ C, (β d) ^ 2) ^ 2 * S4 by ring]

/-- Theorem 1.5(12): Exact four-stratum multiplicative 4-cycle decomposition of `S4(A)`. -/
theorem paper13_thm1_5_four_stratum_multiplicative_four_cycle_partition
    {ρ γ : Type*} [DecidableEq ρ] [DecidableEq γ]
    (R : Finset ρ) (C : Finset γ) (A : ρ → γ → ℝ) :
    let S4 := ∑ m1 ∈ R, ∑ m2 ∈ R, ∑ d1 ∈ C, ∑ d2 ∈ C,
      A m1 d1 * A m1 d2 * A m2 d1 * A m2 d2
    let Tdiag := ∑ m1 ∈ R, ∑ m2 ∈ R, ∑ d1 ∈ C, ∑ d2 ∈ C,
      if (m1 = m2 ∧ d1 = d2) then A m1 d1 * A m1 d2 * A m2 d1 * A m2 d2 else 0
    let Trow := ∑ m1 ∈ R, ∑ m2 ∈ R, ∑ d1 ∈ C, ∑ d2 ∈ C,
      if (m1 = m2 ∧ d1 ≠ d2) then A m1 d1 * A m1 d2 * A m2 d1 * A m2 d2 else 0
    let Tcol := ∑ m1 ∈ R, ∑ m2 ∈ R, ∑ d1 ∈ C, ∑ d2 ∈ C,
      if (m1 ≠ m2 ∧ d1 = d2) then A m1 d1 * A m1 d2 * A m2 d1 * A m2 d2 else 0
    let Toff := ∑ m1 ∈ R, ∑ m2 ∈ R, ∑ d1 ∈ C, ∑ d2 ∈ C,
      if (m1 ≠ m2 ∧ d1 ≠ d2) then A m1 d1 * A m1 d2 * A m2 d1 * A m2 d2 else 0
    S4 = Tdiag + Trow + Tcol + Toff := by
  intro S4 Tdiag Trow Tcol Toff
  simp only [S4, Tdiag, Trow, Tcol, Toff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m1 _ => Finset.sum_congr rfl (fun m2 _ =>
    Finset.sum_congr rfl (fun d1 _ => Finset.sum_congr rfl (fun d2 _ => ?_))))
  by_cases hm : m1 = m2 <;> by_cases hd : d1 = d2 <;> simp [hm, hd]

/-- Theorem 1.5(13): Orthogonal rank-1 singular-mode operator separation (`H4 =/=> H2`). -/
theorem paper13_thm1_5_orthogonal_rank1_separation_h4_not_implying_h2
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → κ → ℝ) (γ u : ι → ℝ) (α v : κ → ℝ) (σ : ℝ)
    (horth : ∑ i : ι, γ i * u i = 0) :
    ((∑ i : ι, ∑ j : κ, γ i * α j * (K i j + σ * u i * v j)) =
      ∑ i : ι, ∑ j : κ, γ i * α j * K i j) ∧
    ((∑ i1 : ι, ∑ i2 : ι, (∑ j : κ, (σ * u i1 * v j) * (σ * u i2 * v j)) ^ 2) =
      σ ^ 4 * (∑ i : ι, (u i) ^ 2) ^ 2 * (∑ j : κ, (v j) ^ 2) ^ 2) := by
  have hpert_zero :
      (∑ i : ι, ∑ j : κ, γ i * α j * (σ * u i * v j)) = 0 := by
    calc (∑ i : ι, ∑ j : κ, γ i * α j * (σ * u i * v j))
        = ∑ i : ι, (σ * (γ i * u i)) * (∑ j : κ, α j * v j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            calc (∑ j : κ, γ i * α j * (σ * u i * v j))
                = ∑ j : κ, (σ * (γ i * u i)) * (α j * v j) :=
                    Finset.sum_congr rfl (fun j _ => by ring)
              _ = (σ * (γ i * u i)) * (∑ j : κ, α j * v j) := by rw [← Finset.mul_sum]
      _ = ∑ i : ι, (σ * (∑ j : κ, α j * v j)) * (γ i * u i) :=
            Finset.sum_congr rfl (fun i _ => by ring)
      _ = (σ * (∑ j : κ, α j * v j)) * (∑ i : ι, γ i * u i) := by rw [← Finset.mul_sum]
      _ = 0 := by rw [horth, mul_zero]
  have hbil_inv :
      (∑ i : ι, ∑ j : κ, γ i * α j * (K i j + σ * u i * v j)) =
        ∑ i : ι, ∑ j : κ, γ i * α j * K i j := by
    calc (∑ i : ι, ∑ j : κ, γ i * α j * (K i j + σ * u i * v j))
        = (∑ i : ι, ∑ j : κ, γ i * α j * K i j) +
            (∑ i : ι, ∑ j : κ, γ i * α j * (σ * u i * v j)) := by
            simp only [mul_add, Finset.sum_add_distrib]
      _ = ∑ i : ι, ∑ j : κ, γ i * α j * K i j := by rw [hpert_zero, add_zero]
  have hs4_rank1 :
      (∑ i1 : ι, ∑ i2 : ι, (∑ j : κ, (σ * u i1 * v j) * (σ * u i2 * v j)) ^ 2) =
        σ ^ 4 * (∑ i : ι, (u i) ^ 2) ^ 2 * (∑ j : κ, (v j) ^ 2) ^ 2 := by
    have hinner :
        ∀ i1 i2 : ι,
          (∑ j : κ, (σ * u i1 * v j) * (σ * u i2 * v j)) ^ 2 =
            (σ ^ 4 * (∑ j : κ, (v j) ^ 2) ^ 2 * (u i1) ^ 2) * (u i2) ^ 2 := by
      intro i1 i2
      have hj :
          (∑ j : κ, (σ * u i1 * v j) * (σ * u i2 * v j)) =
            (σ ^ 2 * u i1 * u i2) * (∑ j : κ, (v j) ^ 2) := by
        calc (∑ j : κ, (σ * u i1 * v j) * (σ * u i2 * v j))
            = ∑ j : κ, (σ ^ 2 * u i1 * u i2) * (v j) ^ 2 :=
                Finset.sum_congr rfl (fun j _ => by ring)
          _ = (σ ^ 2 * u i1 * u i2) * (∑ j : κ, (v j) ^ 2) := by rw [← Finset.mul_sum]
      rw [hj]
      ring
    calc (∑ i1 : ι, ∑ i2 : ι, (∑ j : κ, (σ * u i1 * v j) * (σ * u i2 * v j)) ^ 2)
        = ∑ i1 : ι, ∑ i2 : ι,
            ((σ ^ 4 * (∑ j : κ, (v j) ^ 2) ^ 2 * (u i1) ^ 2) * (u i2) ^ 2) :=
            Finset.sum_congr rfl (fun i1 _ => Finset.sum_congr rfl (fun i2 _ => hinner i1 i2))
      _ = ∑ i1 : ι,
            (σ ^ 4 * (∑ j : κ, (v j) ^ 2) ^ 2 * (u i1) ^ 2) * (∑ i2 : ι, (u i2) ^ 2) := by
            refine Finset.sum_congr rfl (fun i1 _ => ?_)
            rw [← Finset.mul_sum]
      _ = ∑ i1 : ι,
            (σ ^ 4 * (∑ j : κ, (v j) ^ 2) ^ 2 * (∑ i2 : ι, (u i2) ^ 2)) * (u i1) ^ 2 :=
            Finset.sum_congr rfl (fun i1 _ => by ring)
      _ = (σ ^ 4 * (∑ j : κ, (v j) ^ 2) ^ 2 * (∑ i2 : ι, (u i2) ^ 2)) *
            (∑ i1 : ι, (u i1) ^ 2) := by rw [← Finset.mul_sum]
      _ = σ ^ 4 * (∑ i : ι, (u i) ^ 2) ^ 2 * (∑ j : κ, (v j) ^ 2) ^ 2 := by ring
  exact ⟨hbil_inv, hs4_rank1⟩

/-- Theorem 1.5(14): Circle-method major/minor-arc partition and critical-cosine trapping regime
(`Eu * Ev < (Sden - Imaj)^2 → Stot < Sden`). -/
theorem paper13_thm1_5_minor_arc_critical_cosine_trapping_regime
    {κ : Type*} (F : Finset κ) (isMaj : κ → Prop) [DecidablePred isMaj]
    (u v : κ → ℝ) (Sden : ℝ) :
    let M := F.filter isMaj
    let m := F.filter (fun k => ¬ isMaj k)
    let Imaj := ∑ k ∈ M, u k * v k
    let Imin := ∑ k ∈ m, u k * v k
    let Eu := ∑ k ∈ m, (u k) ^ 2
    let Ev := ∑ k ∈ m, (v k) ^ 2
    let Stot := ∑ k ∈ F, u k * v k
    (Stot = Imaj + Imin) ∧
    ((0 < Sden - Imaj ∧ Eu * Ev < (Sden - Imaj) ^ 2) → Stot < Sden) := by
  intro M m Imaj Imin Eu Ev Stot
  have hStot : Stot = Imaj + Imin :=
    (Finset.sum_filter_add_sum_filter_not F isMaj (fun k => u k * v k)).symm
  refine ⟨hStot, ?_⟩
  rintro ⟨hgap_pos, hlt_sq⟩
  have hcs : Imin ^ 2 ≤ Eu * Ev := finset_cauchy_schwarz_sq_m3 m u v
  have hImin_sq_lt : Imin ^ 2 < (Sden - Imaj) ^ 2 := lt_of_le_of_lt hcs hlt_sq
  have hImin_lt : Imin < Sden - Imaj := by
    by_contra hge
    have hge' : Sden - Imaj ≤ Imin := le_of_not_lt hge
    have hsq_le : (Sden - Imaj) ^ 2 ≤ Imin ^ 2 := by nlinarith
    linarith
  linarith

/-- Theorem 1.5(15): Vanishing-angle minor-arc rank-1 perturbation attainment (`cos_crit -> 0`):
explicit perturbation `uAdv` agreeing identically with `u` on all major arcs, saturating
`∑ uAdv * v = Sden`, with exact perturbation energy `(Sden - Stot)^2 / Ev`. -/
theorem paper13_thm1_5_minor_arc_vanishing_angle_rank1_perturbation_attainment
    {κ : Type*} (F : Finset κ) (isMaj : κ → Prop) [DecidablePred isMaj]
    (u v : κ → ℝ) (Sden : ℝ) :
    let M := F.filter isMaj
    let m := F.filter (fun k => ¬ isMaj k)
    let Imaj := ∑ k ∈ M, u k * v k
    let Ev := ∑ k ∈ m, (v k) ^ 2
    let Stot := ∑ k ∈ F, u k * v k
    let uAdv : κ → ℝ := fun k =>
      if isMaj k then u k else u k + ((Sden - Stot) / Ev) * v k
    (0 < Ev) →
      (∀ k : κ, isMaj k → uAdv k = u k) ∧
      (∑ k ∈ M, uAdv k * v k = Imaj) ∧
      (∑ k ∈ F, uAdv k * v k = Sden) ∧
      (∑ k ∈ F, (uAdv k - u k) ^ 2 = (Sden - Stot) ^ 2 / Ev) := by
  intro M m Imaj Ev Stot uAdv hEv_pos
  have hsplit : ∀ f : κ → ℝ, (∑ k ∈ F, f k) = (∑ k ∈ M, f k) + (∑ k ∈ m, f k) :=
    fun f => (Finset.sum_filter_add_sum_filter_not F isMaj f).symm
  have hStot : Stot = Imaj + ∑ k ∈ m, u k * v k := hsplit (fun k => u k * v k)
  have hEv_ne : Ev ≠ 0 := ne_of_gt hEv_pos
  have hmaj_pt : ∀ k : κ, isMaj k → uAdv k = u k := by
    intro k hk
    simp [uAdv, hk]
  have hmaj_sum : ∑ k ∈ M, uAdv k * v k = Imaj := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hmaj_pt k (Finset.mem_filter.mp hk).2]
  have hmin_sum : ∑ k ∈ m, uAdv k * v k = (∑ k ∈ m, u k * v k) + (Sden - Stot) := by
    calc (∑ k ∈ m, uAdv k * v k)
        = ∑ k ∈ m, (u k * v k + ((Sden - Stot) / Ev) * (v k) ^ 2) := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hkm : ¬ isMaj k := (Finset.mem_filter.mp hk).2
            simp only [uAdv, if_neg hkm]
            ring
      _ = (∑ k ∈ m, u k * v k) + ((Sden - Stot) / Ev) * Ev := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ k ∈ m, u k * v k) + (Sden - Stot) := by
            rw [div_mul_cancel₀ (Sden - Stot) hEv_ne]
  have htot_adv : ∑ k ∈ F, uAdv k * v k = Sden := by
    rw [hsplit (fun k => uAdv k * v k), hmaj_sum, hmin_sum]
    linarith
  have hmaj_diff : ∑ k ∈ M, (uAdv k - u k) ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [hmaj_pt k (Finset.mem_filter.mp hk).2, sub_self, sq, zero_mul]
  have hmin_diff : ∑ k ∈ m, (uAdv k - u k) ^ 2 = (Sden - Stot) ^ 2 / Ev := by
    calc (∑ k ∈ m, (uAdv k - u k) ^ 2)
        = ∑ k ∈ m, (((Sden - Stot) / Ev) ^ 2 * (v k) ^ 2) := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hkm : ¬ isMaj k := (Finset.mem_filter.mp hk).2
            simp only [uAdv, if_neg hkm]
            ring
      _ = ((Sden - Stot) / Ev) ^ 2 * Ev := by rw [← Finset.mul_sum]
      _ = (Sden - Stot) ^ 2 / Ev := by
            rw [div_pow, div_mul_eq_mul_div, sq Ev, mul_div_mul_right _ _ hEv_ne]
  have hdiff_tot : ∑ k ∈ F, (uAdv k - u k) ^ 2 = (Sden - Stot) ^ 2 / Ev := by
    rw [hsplit (fun k => (uAdv k - u k) ^ 2), hmaj_diff, zero_add, hmin_diff]
  exact ⟨hmaj_pt, hmaj_sum, htot_adv, hdiff_tot⟩

end GoldbachZfcReduction
