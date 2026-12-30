import Mathlib

namespace OddLollipopMinimax

noncomputable section

/-- Radical `d = √(4m² - 1)` governing the odd cycle `C_{2m+1}`. -/
def d_odd (m : ℕ) : ℝ := Real.sqrt (4 * (m : ℝ) ^ 2 - 1)

/-- Cycle effective half-height for odd cycle `C_{2m+1}`. -/
def h_odd (m : ℕ) : ℝ := (1 + d_odd m) / 2

/-- Optimal far-edge conductance ratio `z = (d - 1) / 2` for `C_{2m+1}`. -/
def z_odd (m : ℕ) : ℝ := (d_odd m - 1) / 2

/-- Unified cycle effective half-height `h(L)` for `L ≥ 3`. -/
def h_cycle (L : ℕ) : ℝ :=
  if L % 2 = 0 then ((L / 2 : ℕ) : ℝ) else h_odd ((L - 1) / 2)

lemma four_sq_sub_one_pos (m : ℕ) (hm : 1 ≤ m) : (0 : ℝ) < 4 * (m : ℝ) ^ 2 - 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

lemma d_odd_sq (m : ℕ) (hm : 1 ≤ m) : (d_odd m) ^ 2 = 4 * (m : ℝ) ^ 2 - 1 := by
  rw [d_odd]
  exact Real.sq_sqrt (le_of_lt (four_sq_sub_one_pos m hm))

lemma d_odd_gt_three_halves (m : ℕ) (hm : 1 ≤ m) : (3 / 2 : ℝ) < d_odd m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd2 : (d_odd m) ^ 2 = 4 * (m : ℝ) ^ 2 - 1 := d_odd_sq m hm
  have hd0 : 0 ≤ d_odd m := Real.sqrt_nonneg _
  nlinarith

lemma d_odd_gt_one (m : ℕ) (hm : 1 ≤ m) : 1 < d_odd m := by
  linarith [d_odd_gt_three_halves m hm]

lemma z_odd_pos (m : ℕ) (hm : 1 ≤ m) : 0 < z_odd m := by
  rw [z_odd]
  linarith [d_odd_gt_one m hm]

lemma h_odd_pos (m : ℕ) (hm : 1 ≤ m) : 0 < h_odd m := by
  rw [h_odd]
  linarith [d_odd_gt_one m hm]

lemma h_odd_gt_one (m : ℕ) (hm : 1 ≤ m) : 1 < h_odd m := by
  rw [h_odd]
  linarith [d_odd_gt_three_halves m hm]

lemma four_z_odd_gt_one (m : ℕ) (hm : 1 ≤ m) : 1 < 4 * z_odd m := by
  rw [z_odd]
  linarith [d_odd_gt_three_halves m hm]

lemma inv_four_z_odd_lt_one (m : ℕ) (hm : 1 ≤ m) : 1 / (4 * z_odd m) < 1 := by
  rw [div_lt_one (by linarith [four_z_odd_gt_one m hm])]
  exact four_z_odd_gt_one m hm

lemma h_odd_bounds (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) < h_odd m ∧ h_odd m < (m : ℝ) + 1 / 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd2 : (d_odd m) ^ 2 = 4 * (m : ℝ) ^ 2 - 1 := d_odd_sq m hm
  have hd0 : 0 ≤ d_odd m := Real.sqrt_nonneg _
  have hlo : 2 * (m : ℝ) - 1 < d_odd m := by nlinarith
  have hhi : d_odd m < 2 * (m : ℝ) := by nlinarith
  rw [h_odd]
  constructor <;> linarith

lemma h_odd_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : h_odd m ≤ h_odd n := by
  rw [h_odd, h_odd, d_odd, d_odd]
  have hmnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hle : 4 * (m : ℝ) ^ 2 - 1 ≤ 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
  have hs := Real.sqrt_le_sqrt hle
  linarith

lemma h_cycle_ge_h3 (L : ℕ) (hL : 3 ≤ L) : h_odd 1 ≤ h_cycle L := by
  rw [h_cycle]
  by_cases hev : L % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hL4 : 4 ≤ L := by omega
    have hdiv : (2 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by
      have : 2 ≤ L / 2 := by omega
      exact_mod_cast this
    have h1 := (h_odd_bounds 1 (le_refl 1)).2
    linarith
  · simp only [hev, ↓reduceIte]
    apply h_odd_mono (le_refl 1)
    omega

lemma h_cycle_gt_one (L : ℕ) (hL : 3 ≤ L) : 1 < h_cycle L := by
  have h1 := h_odd_gt_one 1 (le_refl 1)
  have h2 := h_cycle_ge_h3 L hL
  linarith

/-- Exact algebraic identity isolating the quadratic-surd minimizer `1 + 2z = √(4m² - 1)`. -/
theorem odd_cycle_surd_minimax_identity (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (hz : 0 < z) :
    ((2 * (m : ℝ) ^ 2 + z) * (1 + z)) / (1 + 2 * z) - (h_odd m) ^ 2 =
      (1 + 2 * z - d_odd m) ^ 2 / (4 * (1 + 2 * z)) := by
  have hd2 : (d_odd m) ^ 2 = 4 * (m : ℝ) ^ 2 - 1 := d_odd_sq m hm
  have hm_eq : 4 * (m : ℝ) ^ 2 = (d_odd m) ^ 2 + 1 := by linarith
  have hden : (1 + 2 * z) ≠ 0 := by linarith
  rw [h_odd]
  field_simp
  calc
    (2 ^ 2 * (2 * (m : ℝ) ^ 2 + z) * (1 + z) - (1 + 2 * z) * (1 + d_odd m) ^ 2) * 4
        = (2 * (4 * (m : ℝ) ^ 2) * (1 + z) + 4 * z * (1 + z) - (1 + 2 * z) * (1 + d_odd m) ^ 2) * 4 := by
          ring
    _ = (2 * ((d_odd m) ^ 2 + 1) * (1 + z) + 4 * z * (1 + z) - (1 + 2 * z) * (1 + d_odd m) ^ 2) * 4 := by
          rw [hm_eq]
    _ = 2 ^ 2 * (1 + 2 * z - d_odd m) ^ 2 := by ring

theorem odd_cycle_surd_minimax_ineq (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (hz : 0 < z) :
    (h_odd m) ^ 2 ≤ ((2 * (m : ℝ) ^ 2 + z) * (1 + z)) / (1 + 2 * z) := by
  have hid := odd_cycle_surd_minimax_identity m hm z hz
  have hnonneg : 0 ≤ (1 + 2 * z - d_odd m) ^ 2 / (4 * (1 + 2 * z)) := by positivity
  linarith

theorem odd_cycle_surd_minimax_eq_iff (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (hz : 0 < z) :
    ((2 * (m : ℝ) ^ 2 + z) * (1 + z)) / (1 + 2 * z) = (h_odd m) ^ 2 ↔ z = z_odd m := by
  have hid := odd_cycle_surd_minimax_identity m hm z hz
  have hden : (4 * (1 + 2 * z)) ≠ 0 := by linarith
  constructor
  · intro heq
    have hzero : (1 + 2 * z - d_odd m) ^ 2 / (4 * (1 + 2 * z)) = 0 := by linarith
    rw [div_eq_zero_iff] at hzero
    rcases hzero with hsq | hbad
    · have hlin : 1 + 2 * z - d_odd m = 0 := sq_eq_zero_iff.mp hsq
      rw [z_odd]
      linarith
    · exact absurd hbad hden
  · intro hz_eq
    have hlin : 1 + 2 * z - d_odd m = 0 := by
      rw [hz_eq, z_odd]
      ring
    rw [hlin, zero_pow (by norm_num), zero_div] at hid
    linarith

end

end OddLollipopMinimax
